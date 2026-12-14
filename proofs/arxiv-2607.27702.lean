import OMAStatements.S_arxiv_2607_27702
-- Credit: @hjamet
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2607.27702.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2607.27702.R2.H2.lean
noncomputable section
open PowerSeries.HasSubst renaming of_constantCoeff_zero'->Z0,of_constantCoeff_zero->Z1
open PowerSeries renaming constantCoeff_subst_eq_zero->Z2,coe_substAlgHom->Z4,subst_comp_subst_apply->Z5,subst->Z7,map->Z8,mk->Z9,HasSubst->Za
open MvPowerSeries renaming constantCoeff->Zb,HasSubst->Zc,subst->Zd,coeff->Ze,map->Zf,X->Zg
open MvPolynomial renaming induction_on->Zh,ringHom_ext->Zi,eval₂Hom_X'->Zj,eval₂_add->Zk,eval₂_mul->Zl,eval₂_C->Zm,eval₂_X->Zn,eval₂Hom->Zo,eval₂->Zq,aeval->Zr,eval->Zs,coeff->Zt,monomial->Zu,map->Zv,X->Zw,C->Zx
open Polynomial renaming coeff_eq_zero_of_natDegree_lt->Zy,coeff_C_mul_X_pow->Zz,natDegree_mul->ZA,natDegree_pow->ZB,derivative->ZC,eval₂RingHom->ZD,aeval->ZE,eval->ZF,X->ZG,C->ZH
open Ideal.Quotient renaming lift_mk->ZI,lift->ZJ,mk->ZK
open Ideal renaming mem_span_singleton->ZL,span->ZM
open Algebra renaming adjoin->ZN
open Function renaming Injective->ZO
open Subsingleton renaming elim->ZP
open ZMod renaming castHom->ZQ
open Finset renaming sum_congr->ZR,sum_eq_zero->ZS
open Nat renaming strong_induction_on->ZT,pow_le_pow_right->ZU
open Subtype renaming ext->ZV
open _root_ renaming PowerSeries->ZW,MvPowerSeries->ZY,MvPolynomial->ZZ,Polynomial->Y0,algebraMap->Y1,CommRing->Y2,congrArg->Y3,le_trans->Y4,map_mul->Y5,map_add->Y6,map_pow->Y7,map_sub->Y8,map_neg->Y9,map_zero->Ya,map_one->Yb,map_sum->Yc,map_ofNat->Yd,map_natCast->Ye,mul_zero->Yf,zero_mul->Yg,mul_one->Yh,one_mul->Yi,mul_assoc->Yj,mul_comm->Yk,add_zero->Yl,zero_add->Ym,pow_succ->Yn,pow_one->Yo,pow_zero->Yp,IsUnit->Yq,IsDomain->Yr,FractionRing->Ys
namespace Na
open PowerSeries OMA.S_arxiv_2607_27702
private lemma p_0 (f : ZW ℚ) :
   (∀ n : ℕ,∃ z : ℤ,coeff n f=(z : ℚ))↔f∈(Z8 (Int.castRingHom ℚ)).range:=by
 classical
 constructor
 . intro h
   choose z hz using h
   refine ⟨Z9 z,?_⟩;ext n;simpa using (hz n).symm
 . rintro ⟨g,rfl⟩ n
   exact ⟨coeff n g,by simp⟩
private lemma p_1 (m : ℕ) :
  macMahonVariable m∈(Z8 (Int.castRingHom ℚ)).range:=by
 apply (p_0 _).mp;intro n;refine ⟨((if m ∣ n then n/m else 0 : ℕ) : ℤ),?_⟩;simp only[macMahonVariable,coeff_mk];split_ifs <;> simp only[Int.cast_natCast,Nat.cast_zero,Int.cast_zero]
private lemma p_2 (k : ℕ) :
  macMahon k∈(Z8 (Int.castRingHom ℚ)).range:=by
 apply (p_0 _).mp;intro n;let I:=(Z8 (Int.castRingHom ℚ)).range
 have h : (∑ s∈(Finset.Icc 1 n).powersetCard k,∏ m∈s,macMahonVariable m)∈I :=
  I.sum_mem (fun s _=>I.prod_mem (fun m _=>p_1 m))
 simpa only [macMahon,coeff_mk] using (p_0 _).mpr h n
def H1 : Prop :=
 ∀ f : ZW ℚ,f∈ZN ℚ {eisenstein 3 240,eisenstein 5 (-504)} ->
  (∀ n : ℕ,∃ z : ℤ,coeff n f=(z:ℚ)) ->
  f∈Subring.closure (Set.range fun r : ℕ=>macMahon (r+1))
def H2 : Prop :=
 ∀ f : ZW ℚ,
  f∈ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} ↔
   ∃ y∈ZN ℚ {eisenstein 3 240,eisenstein 5 (-504)},
   ∃ g∈Subring.closure (Set.range fun r : ℕ=>macMahon (r+1)),f=y+g
lemma main : H1→H2→∀ f : ZW ℚ,
    f∈Subring.closure (Set.range (fun r : ℕ=>macMahon (r+1))) ↔
     f∈ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} ∧
      ∀ n : ℕ,∃ z : ℤ,PowerSeries.coeff n f=(z : ℚ):=by
 intro classicalSector decomposition f;let G:=Subring.closure (Set.range fun r : ℕ=>macMahon (r+1))
 let I:=(Z8 (Int.castRingHom ℚ)).range
 have qa : G≤ I:=Subring.closure_le.mpr (by rintro _ ⟨r,rfl⟩;exact p_2 _)
 constructor
 . intro hg
   exact ⟨(decomposition f).mpr ⟨0,zero_mem _,f,hg,by simp⟩,(p_0 _).mpr (qa hg)⟩
 . rintro ⟨hQ,hi⟩
   obtain ⟨y,hy,g,hg,rfl⟩:=(decomposition f).mp hQ
   have qb : y∈I:=by
    simpa using I.sub_mem ((p_0 _).mp hi) (qa hg)
   exact G.add_mem (classicalSector y hy ((p_0 _).mpr qb)) hg
end Na
section
namespace Nf
open PowerSeries OMA.S_arxiv_2607_27702
lemma _ds (n : ℕ) :
  coeff n (macMahon 1)=∑ d∈n.divisors,(d:ℚ):=by
 classical
 simp only[macMahon,coeff_mk,Finset.powersetCard_one,Finset.sum_map,Function.Embedding.coeFn_mk,
  Finset.prod_singleton,Yc,macMahonVariable]
 rw[<- Finset.sum_filter]
 have hs : (Finset.Icc 1 n).filter (fun i=>i ∣ n)=n.divisors:=by
  ext i;simp only[Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors];constructor
  . rintro ⟨⟨h,h'⟩,hd⟩
    exact ⟨hd,by omega⟩
  . rintro ⟨hd,hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.le_of_dvd (by omega) hd⟩,hd⟩
 rw[hs,Nat.sum_div_divisors]
lemma _ef : C (24:ℚ)*macMahon 1=1-eisenstein 1 (-24):=by
 ext n;rw[coeff_C_mul,_ds,Y8]
 by_cases hn : n=0
 . subst n
   simp[eisenstein]
 . simp[eisenstein,hn,coeff_one]
lemma _eg : macMahon 1 ∈
  ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}:=by
 let M:=ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
 have he : eisenstein 1 (-24)∈M:=Algebra.subset_adjoin (by simp)
 have h:=M.smul_mem (M.sub_mem M.one_mem he) (1/24:ℚ);change (1/24:ℚ) • (1-eisenstein 1 (-24))∈M at h;rw[<- _ef] at h
 convert h using 1
 rw[Algebra.smul_def];change macMahon 1=C (1/24:ℚ)*(C (24:ℚ)*macMahon 1);rw[<- Yj,<- Y5];norm_num
end Nf
end
section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace Nh
def v : ZW ℚ:=X*(invOneSubPow ℚ 2).val
lemma _fK (n : ℕ) : coeff n v=n:=by
 cases n with
 | zero=>simp[v]
 | succ n =>
  rw[v,coeff_succ_X_mul,invOneSubPow_val_succ_eq_mk_add_choose];simp[Nat.add_comm]
lemma _eZ (m : ℕ) (hm : m≠0) : macMahonVariable m=expand m hm v:=by
 ext n;simp only[macMahonVariable,coeff_mk,coeff_expand,_fK]
lemma _g5 (k : ℕ) : v^k=X^k*(invOneSubPow ℚ (2*k)).val:=by
 induction k with
 | zero=>simp[invOneSubPow_zero]
 | succ k ih =>
  rw[Yn,ih,Nat.mul_succ,invOneSubPow_add,Units.val_mul,Yn,v];ring
lemma _c9 (r n : ℕ) :
   coeff n (v^(r+1))=((n+r).choose (2*r+1):ℚ):=by
 rw[_g5,coeff_X_pow_mul']
 have he : 2*(r+1)=(2*r+1)+1:=by omega
 rw[he,invOneSubPow_val_succ_eq_mk_add_choose];split_ifs with h
 . rw[coeff_mk]
   congr 2;omega
 . simp[Nat.choose_eq_zero_of_lt (show n+r < 2*r+1 by omega)]
end Nh
end
section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace Nk
def _gP (s : Finset ℕ) (r : ℕ) : ZW ℚ :=
 ∑ t∈s.powersetCard r,∏ i∈t,macMahonVariable i
lemma _fp (s : Finset ℕ) : _gP s 0=1:=by simp[_gP]
private lemma p_3 {j i : ℕ} {t : Finset ℕ} (hi : i∈t) (hj : j < i) :
  coeff j (∏ m∈t,macMahonVariable m)=0:=by
 rw[<- mul_prod_erase _ _ hi,coeff_mul];apply sum_eq_zero;intro p hp;have e:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 have qa : p.1 < i:=by omega
 simp[macMahonVariable,Nat.div_eq_of_lt qa]
lemma _eY {j n : ℕ} (h : j≤n) (r : ℕ) :
   coeff j (_gP (Icc 1 n) r)=coeff j (macMahon r):=by
 simp only[_gP,macMahon,coeff_mk,Yc];symm;refine sum_subset ?_ ?_
 . intro t ht
   obtain ⟨hs,hr⟩:=mem_powersetCard.mp ht;exact mem_powersetCard.mpr ⟨fun x hx=>Icc_subset_Icc_right h (hs hx),hr⟩
 . intro t ht hj
   have ⟨hs,hr⟩:=mem_powersetCard.mp ht;have qa : ¬ t ⊆ Icc 1 j:=fun h'=>hj (mem_powersetCard.mpr ⟨h',hr⟩)
   obtain ⟨i,hit,hij⟩:=Finset.not_subset.mp qa;have hi:=mem_Icc.mp (hs hit)
   exact p_3 hit (by simp only[mem_Icc,not_and] at hij;exact lt_of_not_ge (hij hi.1))
def _hP (n : ℕ) (a b : ZW ℚ) : Prop:=∀ j≤n,coeff j a=coeff j b
lemma _fE {n} {a b c d : ZW ℚ} (ha : _hP n a b) (hc : _hP n c d) :
  _hP n (a*c) (b*d):=by
 intro j hj;simp only[coeff_mul];apply sum_congr rfl;intro p hp;have he:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 rw[ha _ (by omega),hc _ (by omega)]
def ps (k : ℕ) : ZW ℚ :=
 Z9 fun n=>coeff n (∑ i∈Icc 1 n,(macMahonVariable i)^k)
end Nk
end
section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace Nh
section
lemma _ei (r n : ℕ) :
   (2*(r:ℚ)+2)*(2*r+3)*((n+r+1).choose (2*r+3):ℚ) =
    ((n:ℚ)^2 - ((r:ℚ)+1)^2)*((n+r).choose (2*r+1):ℚ):=by
 by_cases h : r+1≤n
 . have qa:=Nat.descFactorial_eq_factorial_mul_choose (n+r+1) (2*r+3)
   have qb:=Nat.descFactorial_eq_factorial_mul_choose (n+r) (2*r+1)
   rw[Nat.succ_descFactorial_succ,Nat.descFactorial_succ,qb,
    Nat.factorial_succ (2*r+2),Nat.factorial_succ (2*r+1)] at qa
   have hh : (n+r+1:ℚ)*(↑(n+r-(2*r+1):ℕ)*(((2*r+1).factorial:ℚ)*((n+r).choose (2*r+1):ℚ))) =
    (2*r+3)*((2*r+2)*((2*r+1).factorial:ℚ))*((n+r+1).choose (2*r+3):ℚ):=by exact_mod_cast qa
   rw[Nat.cast_sub (by omega)] at hh
   push_cast at hh;apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2*r+1)) : ((2*r+1).factorial:ℚ)≠0);linear_combination -hh
 . simp[Nat.choose_eq_zero_of_lt (show n+r+1<2*r+3 by omega),
    Nat.choose_eq_zero_of_lt (show n+r<2*r+1 by omega)]
lemma _dP (r : ℕ) : ∃ P : Y0 ℚ,∀ n : ℕ,
  ((n+r).choose (2*r+1):ℚ)=n*P.eval ((n:ℚ)^2):=by
 induction r with
 | zero=>exact ⟨1,fun n=>by simp⟩
 | succ r ih =>
  obtain ⟨P,hP⟩:=ih
  refine ⟨ZH (((2*(r:ℚ)+2)*(2*r+3))⁻¹) *
   (ZG - ZH ((r+1:ℚ)^2))*P,?_⟩
  intro n;simp only[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X];have h:=_ei r n;rw[hP n] at h;change ((n+r+1).choose (2*r+3):ℚ)=_
  field_simp
  linear_combination h
lemma _cp (r : ℕ) : ∃ (s : Finset ℕ) (a : ℕ→ℚ),∀ n : ℕ,
  ((n+r).choose (2*r+1):ℚ)=∑ j∈s,(a j)*(n:ℚ)^(2*j+1):=by
 obtain ⟨P,hP⟩:=_dP r;refine ⟨P.support,P.coeff,fun n=>?_⟩
 rw[hP,Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum];apply sum_congr rfl;intro j hj;rw[Yn (n:ℚ) (2*j),pow_mul];ring
end
end Nh
end
section
section
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups
namespace Nj
def _ev : ZZ (Fin 2) ℂ →ₐ[ℂ] DirectSum ℤ (ModularForm 𝒮ℒ) :=
 Zr ![DirectSum.of (ModularForm 𝒮ℒ) 4 E₄,DirectSum.of (ModularForm 𝒮ℒ) 6 E₆]
@[simp]
lemma _cd : _ev (Zw 0)=DirectSum.of (ModularForm 𝒮ℒ) 4 E₄ :=
 MvPolynomial.aeval_X _ 0
@[simp]
lemma _c0 : _ev (Zw 1)=DirectSum.of (ModularForm 𝒮ℒ) 6 E₆ :=
 MvPolynomial.aeval_X _ 1
private def p_4 : ZZ (Fin 2) ℂ :=
 (1 / 1728 : ℂ) • (Zw 0^3 - Zw 1^2)
private lemma _a0 : _ev p_4 =
  DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant:=by
 simp[p_4,discriminant_eq_E₄_cube_sub_E₆_sq_graded]
private lemma p_5 : DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant ∈
  _ev.range :=
 ⟨p_4,_a0⟩
private lemma p_6 {k : ℕ} (hk : Even k) (h2 : k≠2) :
  ∃ m : ModularForm 𝒮ℒ k,DirectSum.of _ _ m∈_ev.range/\(qExpansion 1 m).coeff 0=1:=by
 rw[Nat.even_iff] at hk
 obtain ⟨a,b,hab⟩ : ∃ a b : ℕ,4*a+6*b=k:=⟨k / 4 - k % 4 / 2,k % 4 / 2,by lia⟩
 have h : DirectSum.of _ (k : ℤ) (_ev (.X 0^a*.X 1^b) k) =
   _ev (.X 0^a*.X 1^b):=by
  rw[Y5,Y7,Y7,_cd,_c0,DirectSum.ofPow,
   DirectSum.ofPow,DirectSum.of_mul_of,show (k : ℤ)=a • 4+b • 6 by lia,
   DirectSum.of_eq_same]
 refine ⟨_ev (.X 0^a*.X 1^b) k,h.symm ▸ ⟨_,rfl⟩,?_⟩;rw[<- qExpansionRingHom_apply one_pos one_mem_strictPeriods_SL,h]
 simpa using
  congr($(E_qExpansion_coeff_zero _ ⟨2,rfl⟩)^a*$(E_qExpansion_coeff_zero _ ⟨3,rfl⟩)^b)
private lemma p_7 {k : ℤ} (f : CuspForm 𝒮ℒ k) :
  DirectSum.of (ModularForm 𝒮ℒ) k (f : ModularForm 𝒮ℒ k) =
   DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant*DirectSum.of (ModularForm 𝒮ℒ) (k-12) (CuspForm.discriminantEquiv f):=by
 rw[DirectSum.of_mul_of]
 have he : 12+(k-12)=k:=by omega
 have congrWeight {a b : ℤ} (hab : a=b) (u : ModularForm 𝒮ℒ a) (v : ModularForm 𝒮ℒ b)
   (hval : ∀ z,u z=v z) : DirectSum.of (ModularForm 𝒮ℒ) a u=DirectSum.of _ b v:=by
  subst b;exact Y3 _ (DFunLike.ext _ _ hval)
 apply congrWeight he.symm;exact fun z=>(ModularForm.discriminant_mul_discriminantEquiv_apply f z).symm
private lemma p_8 (k : ℤ) (f : ModularForm 𝒮ℒ k) :
  DirectSum.of _ k f∈_ev.range:=by
 induction k using Int.strongRec (m:=0) with
 | lt k hk=>simp[rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hk) f]
 | ge k hk ih =>
  lift k to ℕ using hk
  by_cases hodd : Odd k
  . simp[levelOne_odd_weight_eq_zero hodd.natCast f]
  obtain rfl | h2:=eq_or_ne k 2
  . simp[rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]
  obtain ⟨m,hm,hm1⟩:=p_6 (Nat.not_odd_iff_even.mp hodd) h2;obtain ⟨g,hg⟩:=sub_smul_isCuspForm f m hm1
  rw[<- sub_add_cancel f ((qExpansion 1 f).coeff 0 • m),<- hg,Y6,DirectSum.of_smul,
    CuspForm.toModularFormₗ_eq_coe,p_7]
  exact add_mem (mul_mem p_5 (ih _ (by lia) _)) (Subalgebra.smul_mem _ hm _)
lemma _bf : Function.Surjective _ev:=fun x ↦
 _ev.mem_range.mp <| DirectSum.induction_on x (zero_mem _) p_8
  fun _ _ ↦ add_mem
end Nj
end
end
section
open PowerSeries
namespace Ng
section
private def p_9 (L : ℂ →ₗ[ℚ] ℚ) (s : ZW ℂ) : ZW ℚ :=
 Z9 fun n=>L (coeff n s)
private lemma _gX (L : ℂ →ₗ[ℚ] ℚ) (s : ZW ℂ) (h : ZW ℚ) :
  p_9 L (s*map (Y1 ℚ ℂ) h)=p_9 L s*h:=by
 ext n;simp only[p_9,coeff_mk,coeff_mul,Yc,coeff_map];apply ZR rfl;intro p hp;rw[Yk,<- Algebra.smul_def,L.map_smul];simp[Yk]
lemma _fL {f a b : ZW ℚ} (P : ZZ (Fin 2) ℂ)
  (hP : (Zr ![map (Y1 ℚ ℂ) a,map (Y1 ℚ ℂ) b]) P =
   map (Y1 ℚ ℂ) f) : f∈ZN ℚ {a,b}:=by
 let I:=Algebra.linearMap ℚ ℂ;obtain ⟨L,hL⟩:=I.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (Rat.cast_injective (α:=ℂ)))
 have z0 : p_9 L (map (Y1 ℚ ℂ) f)=f:=by
  ext n;simp only[p_9,coeff_mk,coeff_map];exact LinearMap.congr_fun hL (coeff n f)
 have hmem (p : ZZ (Fin 2) ℂ) :
   p_9 L ((Zr ![map (Y1 ℚ ℂ) a,map (Y1 ℚ ℂ) b]) p)
     ∈ ZN ℚ {a,b}:=by
  induction p using Zh with
  | C c =>
   rw[MvPolynomial.aeval_C]
   have eq : p_9 L (Y1 ℂ (ZW ℂ) c)=C (L c):=by
     ext n;rw[p_9,coeff_mk];change L (coeff n (C c))=coeff n (C (L c))
     by_cases hn : n=0 <;> simp[coeff_C,hn]
   rw[eq];exact (ZN ℚ {a,b}).algebraMap_mem (L c)
  | add p q hp hq =>
   rw[Y6]
   have eq (x y) : p_9 L (x+y)=p_9 L x+p_9 L y:=by ext;simp[p_9]
   rw[eq];exact add_mem hp hq
  | mul_X p i hp =>
   rw[Y5,MvPolynomial.aeval_X];fin_cases i
   . change p_9 L (_*map (Y1 ℚ ℂ) a)∈_
     rw[_gX]
     exact mul_mem hp (Algebra.subset_adjoin (by simp))
   . change p_9 L (_*map (Y1 ℚ ℂ) b)∈_
     rw[_gX]
     exact mul_mem hp (Algebra.subset_adjoin (by simp))
 simpa only [hP,z0] using hmem P
end
end Ng
end
section
open Nf
open PowerSeries UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups
open OMA.S_arxiv_2607_27702
namespace Nj
section
private def _hN : DirectSum ℤ (ModularForm 𝒮ℒ) →ₐ[ℂ] ZW ℂ :=
 { qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL with
   commutes':=by
    intro c;change qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL ((Y1 ℂ _) c)=_;rw[Algebra.algebraMap_eq_smul_one,DirectSum.one_def,<- DirectSum.of_smul,qExpansionRingHom_apply];change qExpansion 1 (c • (1 : ModularForm 𝒮ℒ 0))=_
    rw[ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,ModularForm.qExpansion_one,
     Algebra.algebraMap_eq_smul_one] }
private lemma _gY : map (Y1 ℚ ℂ) (eisenstein 3 240)=qExpansion 1 E₄:=by
 ext m
 rw[coeff_map,eisenstein,coeff_mk,E_qExpansion_coeff (k:=4) (by decide) ⟨2,rfl⟩]
 by_cases hm : m=0 <;> norm_num [hm,show bernoulli 4=-1/30 by decide +kernel,ArithmeticFunction.sigma_apply]
private lemma _gZ : map (Y1 ℚ ℂ) (eisenstein 5 (-504))=qExpansion 1 E₆:=by
 ext m
 rw[coeff_map,eisenstein,coeff_mk,E_qExpansion_coeff (k:=6) (by decide) ⟨3,rfl⟩]
 by_cases hm : m=0 <;> norm_num [hm,show bernoulli 6=1/42 by decide +kernel,ArithmeticFunction.sigma_apply]
private lemma _ha : _hN.comp _ev =
  (Zr ![map (Y1 ℚ ℂ) (eisenstein 3 240),map (Y1 ℚ ℂ) (eisenstein 5 (-504))]):=by
 ext i : 1;fin_cases i <;> simp[_gY,_gZ,_hN,_ev]
lemma _ek {k : ℤ} (F : ModularForm 𝒮ℒ k) (g : ZW ℚ)
  (hg : map (Y1 ℚ ℂ) g=qExpansion 1 F) :
  g∈ZN ℚ {eisenstein 3 240,eisenstein 5 (-504)}:=by
 obtain ⟨P,hP⟩:=_bf (DirectSum.of _ k F);apply Ng._fL P;rw[<- _ha,AlgHom.comp_apply,hP,hg];exact qExpansionRingHom_apply one_pos one_mem_strictPeriods_SL k F
def moment (j : ℕ) : ZW ℚ :=
 Z9 fun m=>∑ d∈m.divisors,(d:ℚ)^j
lemma _dQ (j : ℕ) : moment (2*j+1) ∈
  ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}:=by
 let M:=ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
 cases j with
 | zero =>
  have he : moment 1=macMahon 1:=by ext n;simp[moment,_ds]
  simpa[he] using _eg
 | succ j =>
  let k:=2*(j+1)+2;let c:=-(2*(k:ℚ)/bernoulli k)
  have hk : 3≤k:=by dsimp[k];omega
  have qa : Even k:=⟨j+2,by dsimp[k];omega⟩
  have qb : bernoulli k≠0:=by
   intro hzero
   have he : 2*(j+2)=k:=by dsimp[k];omega
   have hz:=riemannZeta_two_mul_nat (k:=j+2) (by omega)
   have hn : riemannZeta (2*((j+2:ℕ):ℂ))≠0:=riemannZeta_ne_zero_of_one_lt_re (by simp;nlinarith [Nat.cast_nonneg (α:=ℝ) j])
   apply hn
   simpa[he,hzero] using hz
  have hc : c≠0:=by dsimp[c];exact neg_ne_zero.mpr (div_ne_zero (by positivity) qb)
  have hq : map (Y1 ℚ ℂ) (1+C c*moment (k-1))=qExpansion 1 (E hk):=by
   ext m;rw[coeff_map,Y6,coeff_C_mul,moment,coeff_mk,E_qExpansion_coeff hk qa m]
   by_cases hm : m=0
   . simp[hm]
   . simp[hm,coeff_one,c,ArithmeticFunction.sigma_apply]
  have z0 : ZN ℚ {eisenstein 3 240,eisenstein 5 (-504)}≤ M :=
   Algebra.adjoin_mono (by intro s h;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢;tauto)
  have h:=M.smul_mem (M.sub_mem (z0 (_ek (E hk) _ hq)) M.one_mem) c⁻¹;change _∈M
  have he : 2*(j+1)+1=k-1:=by dsimp[k]
  rw[he]
  convert h using 1
  simp only[add_sub_cancel_left,Algebra.smul_def];change moment (k-1)=C c⁻¹*(C c*moment (k-1));rw[<- Yj,<- Y5,inv_mul_cancel₀ hc,Yb,Yi]
end
end Nj
end
section
namespace Nk
open PowerSeries Finset OMA.S_arxiv_2607_27702
lemma _dY (s : Finset ℕ) (k : ℕ) :
  (k:(ZW ℚ))*_gP s k=(-1)^(k+1) *
   ∑ a∈(antidiagonal k).filter (fun a=>a.1 < k),
    (-1)^a.1*_gP s a.1*∑ i∈s,(macMahonVariable i)^a.2:=by
 classical
 let f (i : s):=macMahonVariable i.val;let ev:=Zr (R:=ℚ) f
 have he (r : ℕ) : ev (MvPolynomial.esymm s ℚ r)=_gP s r:=by
  rw[show ev (MvPolynomial.esymm s ℚ r) =
   ((univ : Finset s).val.map f).esymm r from MvPolynomial.aeval_esymm_eq_multiset_esymm s ℚ r f]
  rw[<- s.attach_eq_univ];change (s.val.attach.map (fun x=>macMahonVariable x.val)).esymm r=_
  rw[Multiset.attach_map_val',Finset.esymm_map_val];rfl
 have hp (r : ℕ) : ev (MvPolynomial.psum s ℚ r)=∑ i∈s,(macMahonVariable i)^r:=by
  simp only[ev,MvPolynomial.psum,Yc,Y7,MvPolynomial.aeval_X];rw[<- s.attach_eq_univ];exact Finset.sum_attach s (fun i : ℕ=>(macMahonVariable i)^r)
 have hn:=Y3 ev (MvPolynomial.mul_esymm_eq_sum s ℚ k);simpa only [Y5,Ye,Y7,Y9,Yb,Yc,he,hp] using hn
private lemma _hb {n j : ℕ} (hj : j≤ n) (k : ℕ) (hk : 0 < k) :
  coeff j (∑ i∈Icc 1 n,(macMahonVariable i)^k)=coeff j (ps k):=by
 simp only[ps,coeff_mk,Yc];symm;apply sum_subset (Icc_subset_Icc_right hj);intro i hi hij;have qb:=mem_Icc.mp hi
 have qa : j < i:=by by_contra! hn;exact hij (mem_Icc.mpr ⟨qb.1,hn⟩)
 obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne';rw[Yn,coeff_mul];apply sum_eq_zero;intro p hp;have he:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 have qe : p.2 < i:=by omega
 simp[macMahonVariable,Nat.div_eq_of_lt qe]
private lemma _hc (n : ℕ) (f : (ZW ℚ)) : _hP n f f:=fun _ _=>rfl
private lemma _hd {α : Type*} (s : Finset α) (n : ℕ) (a b : α->(ZW ℚ))
  (h : ∀ i∈s,_hP n (a i) (b i)) :
  _hP n (∑ i∈s,a i) (∑ i∈s,b i):=by
 intro j hj;simp only[Yc];exact sum_congr rfl fun i hi=>h i hi j hj
lemma _dy (k : ℕ) :
  (k:(ZW ℚ))*macMahon k=(-1)^(k+1) *
   ∑ a∈(antidiagonal k).filter (fun a=>a.1 < k),
    (-1)^a.1*macMahon a.1*ps a.2:=by
 ext n;let s:=Icc 1 n;have he (r : ℕ) : _hP n (_gP s r) (macMahon r):=fun _ hj=>_eY hj r
 rw[<- (_fE (_hc n (k:(ZW ℚ))) (he k)) n le_rfl,_dY];refine _fE (_hc n _) (_hd _ _ _ _ ?_) n le_rfl
 rintro ⟨i,j⟩ h
 have hm:=Finset.mem_filter.mp h;have hk:=Finset.HasAntidiagonal.mem_antidiagonal.mp hm.1;have qa:=hm.2;change i<k at qa;change i+j=k at hk
 exact _fE (_fE (_hc n _) (he i)) fun _ hn=>_hb hn j (by omega)
lemma _bw (M : Subalgebra ℚ (ZW ℚ)) (hp : ∀ k : ℕ,0 < k→ps k∈M)
  (r : ℕ) : macMahon r∈M:=by
 induction r using ZT with
 | h k ih =>
  by_cases hk : k=0
  . subst k
    have hz : macMahon 0=1:=by
     ext n;rw[<- _eY (le_refl n),_fp]
    rw[hz];exact M.one_mem
  have z0 : (k:(ZW ℚ))*macMahon k∈M:=by
    rw[_dy];apply M.mul_mem (M.pow_mem (M.neg_mem M.one_mem) _);apply M.sum_mem
    rintro ⟨i,j⟩ h
    obtain ⟨hm,hi⟩:=mem_filter.mp h;have z1:=Finset.HasAntidiagonal.mem_antidiagonal.mp hm;change i<k at hi;change i+j=k at z1
    exact M.mul_mem (M.mul_mem (M.pow_mem (M.neg_mem M.one_mem) _) (ih i hi)) (hp j (by omega))
  have h:=M.mul_mem (M.algebraMap_mem (k:ℚ)⁻¹) z0
  rw[<- Yj,<- Ye (Y1 ℚ (ZW ℚ)) k,<- Y5,
    inv_mul_cancel₀ (by exact_mod_cast hk),Yb,Yi] at h
  exact h
end Nk
end
section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace Nl
private lemma _he (r : ℕ) :
  ∃ (s : Finset ℕ) (a : ℕ→ℚ),
    Nk.ps (r+1)=∑ j∈s,C (a j)*Nj.moment (2*j+1):=by
 obtain ⟨s,a,ha⟩:=Nh._cp r;refine ⟨s,a,?_⟩;ext n;simp only[Nk.ps,coeff_mk,Yc,coeff_C_mul,Nj.moment]
 have hs : (Icc 1 n).filter (fun m=>m∣n)=n.divisors:=by
  ext m;simp only[mem_filter,mem_Icc,Nat.mem_divisors];constructor
  . rintro ⟨⟨h,h'⟩,hd⟩
    exact ⟨hd,by omega⟩
  . rintro ⟨hd,hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.le_of_dvd (by omega) hd⟩,hd⟩
 calc
  _=∑ m∈Icc 1 n,if m ∣ n then (((n/m+r).choose (2*r+1)):ℚ) else 0:=by
    apply sum_congr rfl;intro i hi
    have hn : i≠0:=by have:=(mem_Icc.mp hi).1;omega
    rw[Nh._eZ i hn,<- Y7,coeff_expand,Nh._c9]
  _=∑ d∈n.divisors,((d+r).choose (2*r+1):ℚ):=by
    rw[<- sum_filter,hs];exact Nat.sum_div_divisors n (fun d=>((d+r).choose (2*r+1):ℚ))
  _=_:=by simp_rw[ha,Finset.mul_sum];rw[Finset.sum_comm]
lemma _dU (r : ℕ) : macMahon r ∈
  ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}:=by
 let M:=ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)};apply Nk._bw M _ r;intro k hk;obtain ⟨s,a,hs⟩:=_he (k-1);rw[Nat.sub_add_cancel hk] at hs;rw[hs];exact M.sum_mem (fun j _=>M.mul_mem (M.algebraMap_mem (a j)) (Nj._dQ j))
end Nl
open Nf
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace Nh
lemma _e6 (n : ℕ) : (n:ℚ)^3=n+6*((n+1).choose 3:ℚ):=by
 cases n with
 | zero=>norm_num [Nat.choose]
 | succ n =>
  have h:=Nat.descFactorial_eq_factorial_mul_choose (n+2) 3;norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at h
  have hh : (n:ℚ)*((n+1)*(n+2))=6*((n+2).choose 3:ℚ):=by exact_mod_cast h
  push_cast;linear_combination hh
lemma _eK (n : ℕ) : (n:ℚ)^5=n+30*((n+1).choose 3:ℚ)+120*((n+2).choose 5:ℚ):=by
 have hc:=_e6 n
 cases n with
 | zero=>norm_num [Nat.choose]
 | succ n =>
  cases n with
  | zero=>norm_num [Nat.choose]
  | succ n =>
   have h:=Nat.descFactorial_eq_factorial_mul_choose (n+4) 5;norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at h
   rw[show n+4-3=n+1 by omega,show n+4-2=n+2 by omega] at h
   have hh : (n:ℚ)*((n+1)*((n+2)*((n+3)*(n+4))))=120*((n+4).choose 5:ℚ):=by exact_mod_cast h
   push_cast at hc ⊢;linear_combination 5*hc+hh
end Nh
open PowerSeries Finset OMA.S_arxiv_2607_27702 Nk
namespace Ni
section
def G:=Subring.closure (Set.range fun r : ℕ=>macMahon (r+1))
lemma _fX (k : ℕ) (hk : 0<k) : ps k∈G:=by
 have a0 : macMahon 0=1:=by
  ext n;rw[<- _eY (le_refl n),_fp]
 have am (r : ℕ) : macMahon r∈G:=by
  cases r with
  | zero=>rw[a0];exact G.one_mem
  | succ r=>exact Subring.subset_closure ⟨r,rfl⟩
 induction k using ZT with
 | h k ih =>
  let t:=(antidiagonal k).filter (fun a=>a.1 < k)
  let F (a : ℕ × ℕ):=(-1:ZW ℚ)^a.1*macMahon a.1*ps a.2
  have z2 : ∑ a∈t,F a∈G:=by
   have z3:=G.mul_mem (G.pow_mem (G.neg_mem G.one_mem) (k+1))
    (G.mul_mem (natCast_mem G k) (am k))
   rw[_dy,<- Yj,<- pow_add,Even.neg_one_pow ⟨k+1,rfl⟩,Yi] at z3;exact z3
  have qa : (0,k)∈t:=mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp),hk⟩
  have z0 : ∑ a∈t.erase (0,k),F a∈G:=by
   apply G.sum_mem
   rintro ⟨i,j⟩ hij
   have hh:=mem_erase.mp hij;have z1:=mem_filter.mp hh.2;have he:=Finset.HasAntidiagonal.mem_antidiagonal.mp z1.1;have hl:=z1.2;change i+j=k at he;change i<k at hl
   have hi : i≠0:=by intro e;subst i;simp_all
   exact G.mul_mem (G.mul_mem (G.pow_mem (G.neg_mem G.one_mem) _) (am i)) (ih j (by omega) (by omega))
  have hg:=G.sub_mem z2 z0;rw[sum_erase_eq_sub qa,sub_sub_cancel] at hg
  simpa[F,a0] using hg
def _fO (f : ℕ→ℚ) : ZW ℚ:=Z9 fun n=>∑ d∈n.divisors,f d
lemma _eV (r : ℕ) : ps (r+1) =
  _fO fun d=>((d+r).choose (2*r+1):ℚ):=by
 ext n;simp only[ps,_fO,coeff_mk,Yc]
 have hs : (Icc 1 n).filter (fun m=>m∣n)=n.divisors:=by
  ext m;simp only[mem_filter,mem_Icc,Nat.mem_divisors];constructor
  . rintro ⟨⟨h,h'⟩,hd⟩
    exact ⟨hd,by omega⟩
  . rintro ⟨hd,hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.le_of_dvd (by omega) hd⟩,hd⟩
 calc
  _=∑ m∈Icc 1 n,if m ∣ n then (((n/m+r).choose (2*r+1)):ℚ) else 0:=by
    apply sum_congr rfl;intro i hi
    have hn : i≠0:=by have:=(mem_Icc.mp hi).1;omega
    rw[Nh._eZ i hn,<- Y7,coeff_expand,Nh._c9]
  _=_:=by
    rw[<- sum_filter,hs];exact Nat.sum_div_divisors n (fun d=>((d+r).choose (2*r+1):ℚ))
end
end Ni
open Ni Nk
namespace Nk
private lemma _hf (n k : ℕ) (f : ZW ℚ) :
  coeff n ((k:ZW ℚ)*f)=(k:ℚ)*coeff n f:=by
 rw[<- Ye C k,coeff_C_mul]
private lemma _hg (n k : ℕ) [k.AtLeastTwo] (f : ZW ℚ) :
  coeff n (ofNat(k)*f)=(ofNat(k):ℚ)*coeff n f:=by
 simpa only [Nat.cast_ofNat] using _hf n (ofNat(k)) f
private lemma _hh (n : ℕ) :
  (∑ d∈n.divisors,(d:ℚ)^3)=coeff n (macMahon 1)+6*coeff n (ps 2) ∧
  (∑ d∈n.divisors,(d:ℚ)^5)=coeff n (macMahon 1)+30*coeff n (ps 2)+120*coeff n (ps 3):=by
 rw[show 2=1+1 by decide,_eV 1,_eV 2]
 simp only[_ds,_fO,coeff_mk,Finset.mul_sum,<- Finset.sum_add_distrib];exact ⟨sum_congr rfl (fun d _=>Nh._e6 d),sum_congr rfl (fun d _=>Nh._eK d)⟩
lemma _eN : eisenstein 3 240=1+240*(macMahon 1+6*ps 2):=by
 ext n;rw[Y6,_hg n 240,Y6,_hg n 6,<- (_hh n).1,eisenstein,coeff_mk]
 by_cases hn : n=0 <;> simp[hn,coeff_one]
lemma _fo : eisenstein 5 (-504)=1-504*(macMahon 1+30*ps 2+120*ps 3):=by
 ext n;rw[Y8,_hg n 504,Y6,Y6,_hg n 30,_hg n 120,<- (_hh n).2,eisenstein,coeff_mk]
 by_cases hn : n=0 <;> simp[hn,coeff_one]
end Nk
private lemma _hi :
   ({eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} : Set (ZW ℚ)) ⊆ G:=by
 have g1 : macMahon 1∈G:=Subring.subset_closure ⟨0,rfl⟩
 have qa:=_fX 2 (by decide)
 have qb:=_fX 3 (by decide)
 have qe : (C (24:ℚ) : ZW ℚ)=24:=by norm_cast
 have qf : eisenstein 1 (-24)=1-24*macMahon 1:=by rw[<- qe,_ef];ring
 rintro f (rfl|rfl|rfl)
 . rw[qf]
   exact G.sub_mem G.one_mem (G.mul_mem (ofNat_mem ..) g1)
 . rw[_eN]
   exact G.add_mem G.one_mem (G.mul_mem (ofNat_mem ..) (G.add_mem g1 (G.mul_mem (ofNat_mem ..) qa)))
 . rw[_fo]
   exact G.sub_mem G.one_mem (G.mul_mem (ofNat_mem ..)
    (G.add_mem (G.add_mem g1 (G.mul_mem (ofNat_mem ..) qa)) (G.mul_mem (ofNat_mem ..) qb)))
open PowerSeries
namespace Nd
private lemma _hj {S : Set (ZW ℚ)} {f : ZW ℚ}
  (hf : f∈ZN ℚ S) :
  ∃ n : ℕ,0 < n/\(n : ZW ℚ)*f∈Subring.closure S:=by
 let G:=Subring.closure S
 induction hf using Algebra.adjoin_induction with
 | mem x hx=>exact ⟨1,by decide,by simpa using Subring.subset_closure hx⟩
 | algebraMap q =>
  refine ⟨q.den,q.den_pos,?_⟩
  have h : (q.den : ℚ)*q=q.num:=by rw[Yk,Rat.mul_den_eq_num]
  have e:=Y3 (Y1 ℚ (ZW ℚ)) h;rw[Y5,Ye,map_intCast] at e;rw[e];exact intCast_mem G _
 | add x y hx hy ix iy =>
  obtain ⟨m,hm,hmx⟩:=ix;obtain ⟨n,hn,hny⟩:=iy;refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  convert G.add_mem (G.mul_mem (natCast_mem G n) hmx) (G.mul_mem (natCast_mem G m) hny) using 1
  push_cast;ring
 | mul x y hx hy ix iy =>
  obtain ⟨m,hm,hmx⟩:=ix;obtain ⟨n,hn,hny⟩:=iy;refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  convert G.mul_mem hmx hny using 1
  push_cast;ring
private lemma _hl (M : Subalgebra ℚ (ZW ℚ))
  (G : Subring (ZW ℚ)) (n : ℕ) {S : Set (ZW ℚ)}
  (approx : ∀ x∈S,∃ y∈M,y∈G∧∃ g∈G,x=y+(n : ZW ℚ)*g)
  {f : ZW ℚ} (hf : f∈Subring.closure S) :
  ∃ y∈M,y∈G∧∃ g∈G,f=y+(n : ZW ℚ)*g:=by
 induction hf using Subring.closure_induction with
 | mem x hx=>exact approx x hx
 | zero=>exact ⟨0,M.zero_mem,G.zero_mem,0,G.zero_mem,by simp⟩
 | one=>exact ⟨1,M.one_mem,G.one_mem,0,G.zero_mem,by simp⟩
 | add x y hx hy ix iy =>
  obtain ⟨a,ha,ga,b,hb,rfl⟩:=ix;obtain ⟨c,hc,gc,d,hd,rfl⟩:=iy
  exact ⟨a+c,M.add_mem ha hc,G.add_mem ga gc,b+d,G.add_mem hb hd,by ring⟩
 | neg x hx ix =>
  obtain ⟨a,ha,ga,b,hb,rfl⟩:=ix
  exact ⟨-a,M.neg_mem ha,G.neg_mem ga,-b,G.neg_mem hb,by ring⟩
 | mul x y hx hy ix iy =>
  obtain ⟨a,ha,ga,b,hb,rfl⟩:=ix;obtain ⟨c,hc,gc,d,hd,rfl⟩:=iy
  refine ⟨a*c,M.mul_mem ha hc,G.mul_mem ga gc,a*d+b*c+(n : ZW ℚ)*b*d,?_,by ring⟩
  exact G.add_mem (G.add_mem (G.mul_mem ga hd) (G.mul_mem hb gc))
   (G.mul_mem (G.mul_mem (natCast_mem G n) hb) hd)
lemma _du (M : Subalgebra ℚ (ZW ℚ))
  (G : Subring (ZW ℚ)) (S : Set (ZW ℚ))
  (approx : ∀ n : ℕ,0 < n→∀ x∈S,∃ y∈M,y∈G ∧
   ∃ g∈G,x=y+(n : ZW ℚ)*g)
  {f : ZW ℚ} (hQ : f∈ZN ℚ S) :
  ∃ y∈M,∃ g∈G,f=y+g:=by
 obtain ⟨n,hn,hnf⟩:=_hj hQ;obtain ⟨y,hM,_,g,hg,he⟩:=_hl M G n (approx n hn) hnf
 have z1 : (n : ZW ℚ)*(f-g)=y:=by rw[mul_sub,he];ring
 have qa:=M.smul_mem hM (1/(n : ℚ))
 have z0 : (1/(n : ℚ)) • y=f - g:=by
  rw[<- z1,Algebra.smul_def,<- Yj]
  have qb : Y1 ℚ (ZW ℚ) (1/(n : ℚ))*(n : ZW ℚ)=1:=by
   rw[<- Ye (Y1 ℚ (ZW ℚ)),<- Y5];simp[Nat.ne_of_gt hn]
  rw[qb,Yi]
 rw[z0] at qa
 exact ⟨f-g,qa,g,hg,by ring⟩
end Nd
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace Nc
section
def _eR (r : ℕ) : ℤ :=
 (-1)^r*((2*r+1).choose r : ℤ)*(r+1)
private lemma _hm (r : ℕ) :
  (2*r+1).choose r*(r+1)*r.factorial^2=(2*r+1).factorial:=by
 have h:=Nat.choose_mul_factorial_mul_factorial (n:=2*r+1) (k:=r) (by omega)
 rw[show 2*r+1-r=r+1 by omega,Nat.factorial_succ] at h
 convert h using 1;ring
lemma _dO (r : ℕ) :
  (_eR (r+1):ℚ)*((r:ℚ)+1)^2 =
  -(_eR r:ℚ)*(2*r+2)*(2*r+3):=by
 have a:=_hm r;have b:=_hm (r+1)
 rw[show 2*(r+1)+1=(2*r+2)+1 by omega,Nat.factorial_succ (2*r+2),
  Nat.factorial_succ (2*r+1),<- a,Nat.factorial_succ r] at b
 have b' : ((2*r+3).choose (r+1):ℚ)*(r+2)*(((r:ℚ)+1)*(r.factorial:ℚ))^2 =
   (2*r+3)*(2*r+2)*(((2*r+1).choose r:ℚ)*(r+1)*(r.factorial:ℚ)^2):=by
  rw[<- Yj (2*r+2+1) (2*r+1+1)] at b
  exact_mod_cast b
 unfold _eR
 push_cast;rw[Yn]
 apply mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) :
  (r.factorial:ℚ)^2≠0)
 simp only[show 2*(r+1)+1=2*r+3 by omega]
 linear_combination -(-1:ℚ)^r*b'
lemma _dr (r : ℕ) : ∃ P : Y0 ℚ,∀ n : ℕ,
  (_eR r : ℚ)*((n+r).choose (2*r+1):ℚ) =
   (n:ℚ)+(n:ℚ)^3*P.eval ((n:ℚ)^2):=by
 induction r with
 | zero=>exact ⟨0,fun n=>by simp[_eR]⟩
 | succ r ih =>
  obtain ⟨P,hP⟩:=ih;let c : ℚ:=((r:ℚ)+1)^2;refine ⟨P - ZH c⁻¹*(1+ZG*P),fun n=>?_⟩
  have z0:=Nh._ei r n;have hL:=_dO r;have hn:=hP n
  simp only[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
   Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C]
  have hc : c≠0:=by dsimp[c];positivity
  apply mul_left_cancel₀ hc
  simp only[show n+(r+1)=n+r+1 by omega,show 2*(r+1)+1=2*r+3 by omega]
  calc
   _=((_eR (r+1):ℚ)*((r:ℚ)+1)^2)*((n+r+1).choose (2*r+3):ℚ):=by dsimp[c];ring
   _=-(_eR r:ℚ)*(((2*(r:ℚ)+2)*(2*r+3))*((n+r+1).choose (2*r+3):ℚ)):=by rw[hL];ring
   _=(c-(n:ℚ)^2)*((_eR r:ℚ)*((n+r).choose (2*r+1):ℚ)):=by rw[z0];dsimp[c];ring
   _=_:=by rw[hn];field_simp;ring
end
end Nc
open PowerSeries Finset OMA.S_arxiv_2607_27702
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups
open Nj Ni Nk
namespace Nc
section
abbrev _fI:=ZN ℚ ({eisenstein 3 240,eisenstein 5 (-504)} : Set (ZW ℚ))
lemma _cF (j : ℕ) : moment (2*(j+1)+1)∈_fI:=by
 let M:=_fI;let k:=2*(j+1)+2;let c:=-(2*(k:ℚ)/bernoulli k)
 have hk : 3≤k:=by dsimp[k];omega
 have qa : Even k:=⟨j+2,by dsimp[k];omega⟩
 have qb : bernoulli k≠0:=by
  intro hzero
  have he : 2*(j+2)=k:=by dsimp[k];omega
  have hz:=riemannZeta_two_mul_nat (k:=j+2) (by omega)
  have hn : riemannZeta (2*((j+2:ℕ):ℂ))≠0:=riemannZeta_ne_zero_of_one_lt_re (by simp;nlinarith [Nat.cast_nonneg (α:=ℝ) j])
  apply hn
  simpa[he,hzero] using hz
 have hc : c≠0:=by dsimp[c];exact neg_ne_zero.mpr (div_ne_zero (by positivity) qb)
 have hq : map (Y1 ℚ ℂ) (1+C c*moment (k-1))=qExpansion 1 (E hk):=by
  ext m;rw[coeff_map,Y6,coeff_C_mul,moment,coeff_mk,E_qExpansion_coeff hk qa m]
  by_cases hm : m=0
  . simp[hm]
  . simp[hm,coeff_one,c,ArithmeticFunction.sigma_apply]
 have h:=M.smul_mem (M.sub_mem (_ek (E hk) _ hq) M.one_mem) c⁻¹;change _∈M
 have he : 2*(j+1)+1=k-1:=by dsimp[k]
 rw[he]
 convert h using 1
 simp only[add_sub_cancel_left,Algebra.smul_def];change moment (k-1)=C c⁻¹*(C c*moment (k-1));rw[<- Yj,<- Y5,inv_mul_cancel₀ hc,Yb,Yi]
lemma _cC (P : Y0 ℚ) :
  _fO (fun d=>(d:ℚ)^3*P.eval ((d:ℚ)^2))∈_fI:=by
 have eq : _fO (fun d=>(d:ℚ)^3*P.eval ((d:ℚ)^2)) =
   ∑ j∈P.support,C (P.coeff j)*moment (2*(j+1)+1):=by
  ext n;simp only[_fO,coeff_mk,Yc,coeff_C_mul,moment]
  simp_rw[Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  rw[sum_comm];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro d _
  rw[show 2*(j+1)+1=2*j+3 by omega,pow_add,pow_mul]
  ring
 rw[eq];exact _fI.sum_mem fun j _=>_fI.mul_mem (_fI.algebraMap_mem _) (_cF j)
end
end Nc
open PowerSeries Finset Ni Nk
open OMA.S_arxiv_2607_27702
namespace Nc
section
lemma _c8 (r : ℕ) :
  eisenstein 1 (-24)+24*(_eR r:ZW ℚ)*ps (r+1)∈_fI:=by
 obtain ⟨P,hP⟩:=_dr r;let L:=_fO (fun d=>(d:ℚ)^3*P.eval ((d:ℚ)^2))
 have hL : L∈_fI:=_cC P
 have h : (_eR r : ZW ℚ)*ps (r+1)=macMahon 1+L:=by
  rw[_eV,<- map_intCast (C : ℚ →+* ZW ℚ)];ext n;simp only[coeff_C_mul,Y6,_ds,L,_fO,coeff_mk];rw[Finset.mul_sum,<- Finset.sum_add_distrib];exact sum_congr rfl fun d _=>hP d
 have he:=_ef
 rw[show C (24:ℚ)=(24:ZW ℚ) by norm_cast] at he
 have eq : eisenstein 1 (-24)+24*(_eR r:ZW ℚ)*ps (r+1)=1+24*L:=by
  rw[Yj,h];linear_combination he
 rw[eq];exact _fI.add_mem _fI.one_mem (_fI.mul_mem (ofNat_mem ..) hL)
lemma _bn (m : ℕ) (hm : 0 < m) :
   ∃ y∈_fI,y∈G∧∃ g∈G,
    eisenstein 1 (-24)=y+(m:ZW ℚ)*g:=by
 obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
 let b : ℤ:=(-1)^r*((2*r+1).choose r:ℤ)
 have hp:=_fX (r+1) (by omega)
 have he : eisenstein 1 (-24)∈G:=_hi (by simp)
 have hL : (_eR r:ZW ℚ)=(b:ZW ℚ)*(r+1):=by simp[_eR,b]
 refine ⟨_,_c8 r,G.add_mem he (G.mul_mem (G.mul_mem (ofNat_mem ..)
   (intCast_mem G _)) hp),-(24:ZW ℚ)*(b:ZW ℚ)*ps (r+1),?_,?_⟩
 . exact G.mul_mem (G.mul_mem (G.neg_mem (ofNat_mem ..)) (intCast_mem G _)) hp
 . rw[hL]
   push_cast;ring
end
end Nc
open PowerSeries OMA.S_arxiv_2607_27702 Ni
namespace Nc
section
lemma _bm (f : ZW ℚ) :
   f∈ZN ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} ↔
     ∃ y∈_fI,∃ g∈G,f=y+g:=by
 let S : Set (ZW ℚ):={eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)};let Q:=ZN ℚ S
 have qa : _fI≤ Q:=Algebra.adjoin_mono (by
   intro x hx;simp only[S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
   tauto)
 have qb : G≤ Q.toSubring:=Subring.closure_le.mpr
   (by rintro _ ⟨r,rfl⟩;exact Nl._dU _)
 constructor
 . intro hf
   have z0 : f∈Q:=hf;apply Nd._du _fI G S _ z0;intro m hm x hx;have qe:=_hi hx
   rcases (show x=eisenstein 1 (-24)\/x=eisenstein 3 240\/x=eisenstein 5 (-504) by simpa[S] using hx) with h | h | h
   . subst x;exact _bn m hm
   . subst x;exact ⟨_,Algebra.subset_adjoin (by simp),qe,0,G.zero_mem,by simp⟩
   . subst x;exact ⟨_,Algebra.subset_adjoin (by simp),qe,0,G.zero_mem,by simp⟩
 . rintro ⟨y,hy,g,hg,rfl⟩
   exact Q.add_mem (qa hy) (qb hg)
end
end Nc
namespace Ns
open PowerSeries Finset
section UniversalTate
variable {R : Type*} [Y2 R]
def _gd (a4 a6 : R) : ℕ→R
 | 0=>0
 | 1=>0
 | 2=>0
 | 3=>1
 | n+4 =>
  _gd a4 a6 (n+3)
   - a4*(∑ p∈(antidiagonal (n+3)).attach,
    _gd a4 a6 p.1.1*_gd a4 a6 p.1.2)
   - a6*(∑ i∈(Ico 1 (n+4)).attach,
    _gd a4 a6 i.1*∑ j∈(Ico 1 (n+4 - i.1)).attach,
     _gd a4 a6 j.1*_gd a4 a6 (n+4 - i.1 - j.1))
termination_by k=>k
decreasing_by
 all_goals simp_wf
 all_goals first
  | omega
  | (have:=Finset.HasAntidiagonal.mem_antidiagonal.mp p.2;omega)
  | (have hi:=Finset.mem_Ico.mp i.2;have hj:=Finset.mem_Ico.mp j.2;omega)
  | (have hi:=Finset.mem_Ico.mp i.2;omega)
def _fP (a4 a6 : R) : ZW R :=
 Z9 (_gd a4 a6)
@[simp] lemma _dX (a4 a6 : R) (n : ℕ) :
 coeff n (_fP a4 a6)=_gd a4 a6 n:=coeff_mk n _
lemma _eE (a4 a6 : R) : _gd a4 a6 0=0:=by rw[_gd]
lemma _fc (a4 a6 : R) : _gd a4 a6 1=0:=by rw[_gd]
lemma _fd (a4 a6 : R) : _gd a4 a6 2=0:=by rw[_gd]
lemma _e1 (a4 a6 : R) : _gd a4 a6 3=1:=by rw[_gd]
lemma _dn (a4 a6 : R) (n : ℕ) :
   _gd a4 a6 (n+4) =
    _gd a4 a6 (n+3)
     - a4*(∑ p∈antidiagonal (n+3),_gd a4 a6 p.1*_gd a4 a6 p.2)
     - a6*(∑ i∈Ico 1 (n+4),
       _gd a4 a6 i*∑ j∈Ico 1 (n+4 - i),
        _gd a4 a6 j*_gd a4 a6 (n+4 - i - j)):=by
 rw[_gd];congr 1
 . congr 1
   congr 1;exact Finset.sum_attach (antidiagonal (n+3)) (fun p=>_gd a4 a6 p.1*_gd a4 a6 p.2)
 . congr 1
   have h1 : ∀ i : {x // x∈Ico 1 (n+4)},
     (∑ j∈(Ico 1 (n+4 - i.1)).attach,
      _gd a4 a6 j.1*_gd a4 a6 (n+4 - i.1 - j.1)) =
     ∑ j∈Ico 1 (n+4 - i.1),_gd a4 a6 j*_gd a4 a6 (n+4 - i.1 - j) :=
    fun i=>Finset.sum_attach (Ico 1 (n+4 - i.1))
     (fun j=>_gd a4 a6 j*_gd a4 a6 (n+4 - i.1 - j))
   simp_rw[h1]
   exact Finset.sum_attach (Ico 1 (n+4))
    (fun i=>_gd a4 a6 i*∑ j∈Ico 1 (n+4 - i),
     _gd a4 a6 j*_gd a4 a6 (n+4 - i - j))
lemma _fb {S : Type*} [Y2 S] (f : R →+* S) (a4 a6 : R) (n : ℕ) :
  f (_gd a4 a6 n)=_gd (f a4) (f a6) n:=by
 induction n using ZT with
 | h n ih =>
  match n with
  | 0=>simp[_eE]
  | 1=>simp[_fc]
  | 2=>simp[_fd]
  | 3=>simp[_e1]
  | n+4 =>
   rw[_dn,_dn,Y8,Y8,Y5,Y5,Yc,Yc]
   rw[ih (n+3) (by omega)]
   congr 1
   . congr 1
     congr 1;apply sum_congr rfl;intro p hp;have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
     rw[Y5,ih p.1 (by omega),ih p.2 (by omega)]
   . congr 1
     apply sum_congr rfl;intro i hi;have qa:=mem_Ico.mp hi
     rw[Y5,ih i (by omega),Yc]
     congr 1;apply sum_congr rfl;intro j hj;have qb:=mem_Ico.mp hj
     rw[Y5,ih j (by omega),ih (n+4 - i - j) (by omega)]
lemma _eG {S : Type*} [Y2 S] (f : R →+* S) (a4 a6 : R) :
  Z8 f (_fP a4 a6)=_fP (f a4) (f a6):=by
 ext n;simp[_fb]
private lemma _hn (f : ZW R) (h0 : coeff 0 f=0) (m : ℕ) :
  coeff m (f^3) =
    ∑ i∈Ico 1 m,coeff i f*∑ j∈Ico 1 (m - i),coeff j f*coeff (m - i - j) f:=by
 rw[show f^3=f*(f*f) by ring,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 cases m with
 | zero=>simp[h0]
 | succ m =>
  rw[Finset.sum_range_succ,Finset.sum_range_succ'];simp only[Nat.sub_self,Nat.sub_zero,h0,Yg,Yl]
  have h1 : coeff 0 (f*f)=0:=by simp[coeff_mul,h0]
  rw[h1,Yf,Yl];refine Finset.sum_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
  . intro k hk;simp only[mem_range,mem_Ico] at hk ⊢;omega
  . intro k₁ _ k₂ _ h;omega
  . intro i hi;simp only[mem_Ico] at hi;exact ⟨i - 1,mem_range.mpr (by omega),by omega⟩
  . intro k hk
    simp only[mem_range] at hk;congr 1;rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have z0 : 0 < m+1 - (k+1):=by omega
    obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero z0.ne';rw[hd,Finset.sum_range_succ,Finset.sum_range_succ'];simp only[Nat.sub_self,Nat.sub_zero,h0,Yg,Yf,Yl];refine Finset.sum_bij (fun l _=>l+1) ?_ ?_ ?_ ?_
    . intro l hl;simp only[mem_range,mem_Ico] at hl ⊢;omega
    . intro l₁ _ l₂ _ h;omega
    . intro j hj;simp only[mem_Ico] at hj;exact ⟨j - 1,mem_range.mpr (by omega),by omega⟩
    . intro l hl
      rfl
lemma _ff (a4 a6 : R) :
  _fP a4 a6 =
    X^3+X*_fP a4 a6 - C a4*X*(_fP a4 a6)^2 - C a6*(_fP a4 a6)^3:=by
 ext n
 have h0 : coeff 0 (_fP a4 a6)=0:=by rw[_dX];exact _eE a4 a6
 have h1 : coeff 1 (_fP a4 a6)=0:=by rw[_dX];exact _fc a4 a6
 have h2 : coeff 2 (_fP a4 a6)=0:=by rw[_dX];exact _fd a4 a6
 have qa : ∀ k≤ 5,coeff k ((_fP a4 a6)^2)=0:=by
  intro k hk;rw[sq,coeff_mul];apply sum_eq_zero;intro p hp;have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have : p.1≤ 2\/p.2≤ 2:=by omega
  rcases this with h' | h'
  . interval_cases p.1 <;> simp[h0,h1,h2]
  . interval_cases p.2 <;> simp[h0,h1,h2]
 have qb : ∀ k≤ 8,coeff k ((_fP a4 a6)^3)=0:=by
  intro k hk;rw[Yn,coeff_mul];apply sum_eq_zero;intro p hp;have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h' : p.1≤ 5
  . rw[qa p.1 h',Yg]
  . have : p.2≤ 2:=by omega
    interval_cases p.2 <;> simp[h0,h1,h2]
 match n with
 | 0 =>
  simp only[Y8,Y6,coeff_X_pow,show (0 : ℕ)≠3 by omega,↓reduceIte,Ym,
    coeff_zero_X_mul,Yj,coeff_C_mul,qb 0 (by omega),Yf,sub_zero,h0]
 | 1=>simp[_fc,_eE,qa 0 (by omega),qb 1 (by omega),coeff_X_pow,Yj]
 | 2=>simp[_fd,_fc,qa 1 (by omega),qb 2 (by omega),coeff_X_pow,Yj]
 | 3=>simp[_e1,_fd,qa 2 (by omega),qb 3 (by omega),coeff_X_pow,Yj]
 | n+4 =>
  simp only[Y8,Y6,coeff_X_pow,show n+4≠3 by omega,↓reduceIte,Ym,
    coeff_succ_X_mul,Yj,coeff_C_mul]
  rw[_dX,_dn,sq,coeff_mul,_hn _ h0];simp only[_dX]
def _eT (a4 a6 : R) : ZW R :=
 1 - X+C (2*a4)*X*_fP a4 a6+C (3*a6)*(_fP a4 a6)^2
lemma _aX (a4 a6 : R) : constantCoeff (_eT a4 a6)=1:=by
 have h0 : constantCoeff (_fP a4 a6)=0:=by
  rw[<- coeff_zero_eq_constantCoeff,_dX,_eE]
 simp[_eT,h0]
def _eB (a4 a6 : R) : ZW R :=
 (_eT a4 a6).invOfUnit 1
lemma _aJ (a4 a6 : R) :
  _eT a4 a6*_eB a4 a6=1 :=
 mul_invOfUnit _ _ (by simpa using _aX a4 a6)
lemma _aM (a4 a6 : R) : constantCoeff (_eB a4 a6)=1:=by
 have h:=Y3 constantCoeff (_aJ a4 a6);rw[Y5,_aX,Yi,Yb] at h;exact h
lemma _dS {S : Type*} [Y2 S] (f : R →+* S) (a4 a6 : R) :
  Z8 f (_eT a4 a6)=_eT (f a4) (f a6):=by
 simp[_eT,_eG,Y5,Yd]
lemma _d3 {S : Type*} [Y2 S] (f : R →+* S) (a4 a6 : R) :
  Z8 f (_eB a4 a6)=_eB (f a4) (f a6):=by
 have h : _eT (f a4) (f a6)*Z8 f (_eB a4 a6)=1:=by
  rw[<- _dS,<- Y5,_aJ,Yb]
 calc
  Z8 f (_eB a4 a6)
   = (_eB (f a4) (f a6)*_eT (f a4) (f a6)) *
     Z8 f (_eB a4 a6):=by
    rw[Yk (_eB _ _),_aJ,Yi]
  _=_eB (f a4) (f a6) *
    (_eT (f a4) (f a6)*Z8 f (_eB a4 a6)):=Yj _ _ _
  _=_eB (f a4) (f a6):=by rw[h,Yh]
lemma _a8 (a4 a6 : R) :
  _eT a4 a6*(_fP a4 a6 - X*derivative R (_fP a4 a6)) =
   _fP a4 a6*(X - 2):=by
 set w:=_fP a4 a6;have hw : w=X^3+X*w - C a4*X*w^2 - C a6*w^3:=_ff a4 a6;have qa:=Y3 (derivative R) hw
 simp only[Y8,Y6,Derivation.leibniz,smul_eq_mul,derivative_pow,derivative_X,
  derivative_C,Yf,Yl,Yh,Nat.cast_ofNat] at qa
 have qb : C (2*a4)=2*C a4:=by rw[Y5,Yd]
 have qe : C (3*a6)=3*C a6:=by rw[Y5,Yd]
 have h1 : _eT a4 a6*derivative R w=3*X^2+w - C a4*w^2:=by
  dsimp only[_eT];rw[qb,qe];linear_combination qa
 have h2 : C a4*X*w^2+C a6*w^3 - X^3=-(w*(1 - X)):=by
  linear_combination hw
 have h3 : _eT a4 a6*w=w - X*w+2*C a4*X*w^2+3*C a6*w^3:=by
  dsimp only[_eT];rw[qb,qe];ring
 linear_combination h3 - X*h1+3*h2
lemma _d1 {S : Type*} [Y2 S] (f : R →+* S) (p : ZW R) :
  Z8 f (derivative R p)=derivative S (Z8 f p):=by
 ext n;simp[coeff_derivative,coeff_map]
end UniversalTate
section RatAlgebra
variable {R : Type*} [Y2 R] [Algebra ℚ R]
def _fw (f : ZW R) : ZW R :=
 Z9 fun n =>
  if n=0 then 0 else Y1 ℚ R (n : ℚ)⁻¹*coeff (n - 1) f
@[simp] lemma _bH (f : ZW R) : coeff 0 (_fw f)=0:=by
 simp[_fw]
@[simp] lemma _be (f : ZW R) : constantCoeff (_fw f)=0:=by
 rw[<- coeff_zero_eq_constantCoeff];exact _bH f
lemma _bO (f : ZW R) : derivative R (_fw f)=f:=by
 ext n;rw[coeff_derivative,_fw,coeff_mk];simp only[Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel];rw[mul_right_comm,<- Nat.cast_add_one,<- Ye (Y1 ℚ R),<- Y5]
 have hn : ((n+1 : ℕ) : ℚ)≠0:=by positivity
 rw[inv_mul_cancel₀ hn,Yb,Yi]
lemma _cc {f g : ZW R}
  (h0 : constantCoeff f=constantCoeff g) (hd : derivative R f=derivative R g) : f=g:=by
 ext n
 cases n with
 | zero=>simpa[coeff_zero_eq_constantCoeff] using h0
 | succ n =>
  have h:=Y3 (coeff n) hd;rw[coeff_derivative,coeff_derivative] at h
  have hn : ((n+1 : ℕ) : ℚ)≠0:=by positivity
  have h':=Y3 (fun x=>x*Y1 ℚ R ((n+1 : ℕ) : ℚ)⁻¹) h
  rw[Yj,Yj,<- Nat.cast_add_one,<- Ye (Y1 ℚ R),<- Y5,
   mul_inv_cancel₀ hn,Yb,Yh,Yh] at h'
  exact h'
lemma _dZ {S : Type*} [Y2 S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (f : ZW R) :
   Z8 φ.toRingHom (_fw f)=_fw (Z8 φ.toRingHom f):=by
 ext n;simp only[coeff_map,_fw,coeff_mk];split_ifs with h
 . simp
 . rw[Y5,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,φ.commutes]
def _gQ (a4 a6 : R) : ZW R:=_fw (_eB a4 a6)
lemma _cx (a4 a6 : R) : constantCoeff (_gQ a4 a6)=0 :=
 _be _
lemma _d9 (a4 a6 : R) : coeff 1 (_gQ a4 a6)=1:=by
 simp[_gQ,_fw,coeff_zero_eq_constantCoeff,_aM]
lemma _dv (a4 a6 : R) : derivative R (_gQ a4 a6)=_eB a4 a6 :=
 _bO _
def _gz (R : Type*) [Y2 R] [Algebra ℚ R] : ZW R :=
 _fw ((1+X : ZW R).invOfUnit 1)
lemma _bZ : constantCoeff (_gz R)=0:=_be _
lemma _dH : Za (_gz R) :=
 Z0 _bZ
lemma _dd : (1+X)*derivative R (_gz R)=1:=by
 rw[_gz,_bO]
 exact mul_invOfUnit _ _ (by simp)
lemma _bE (a4 a6 : R) : Yq (coeff 1 (_gQ a4 a6)):=by
 rw[_d9];exact isUnit_one
def _hQ (a4 a6 : R) : ZW R :=
 Z7 (_gz R) ((_gQ a4 a6).substInvOfIsUnit (_bE a4 a6))
lemma _cy (a4 a6 : R) : constantCoeff (_hQ a4 a6)=0 :=
 Z2 _bZ _
  (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
lemma _ea (a4 a6 : R) : Za (_hQ a4 a6) :=
 Z0 (_cy a4 a6)
lemma _d0 (a4 a6 : R) :
  Z7 (_hQ a4 a6) (_gQ a4 a6)=_gz R:=by
 dsimp only[_hQ]
 rw[<- Z5
  (PowerSeries.HasSubst.substInvOfIsUnit _ _) _dH,
  PowerSeries.subst_substInvOfIsUnit_right _ (_cx a4 a6) _,
  PowerSeries.subst_X _dH]
lemma _eI {a4 a6 : R} {z : ZW R}
  (hz0 : constantCoeff z=0)
  (hode : (1+X)*Z7 z (_eB a4 a6)*derivative R z=1) :
  z=_hQ a4 a6:=by
 have hz : Za z:=Z0 hz0
 have z1 : Z7 z (_gQ a4 a6)=_gz R:=by
  apply _cc
  . rw[_bZ]
    exact Z2 hz0 _ (_cx a4 a6)
  . rw[PowerSeries.derivative_subst hz,_dv]
    have h1 : (1+X)*(Z7 z (_eB a4 a6)*derivative R z) =
      (1+X)*derivative R (_gz R):=by
     rw[<- Yj,hode,_dd]
    have z2 : ((1+X : ZW R).invOfUnit 1)*(1+X)=1 :=
     invOfUnit_mul _ _ (by simp)
    calc
     Z7 z (_eB a4 a6)*derivative R z
       = ((1+X : ZW R).invOfUnit 1*(1+X)) *
         (Z7 z (_eB a4 a6)*derivative R z):=by rw[z2,Yi]
     _=(1+X : ZW R).invOfUnit 1 *
        ((1+X)*(Z7 z (_eB a4 a6)*derivative R z)):=Yj _ _ _
     _=(1+X : ZW R).invOfUnit 1*((1+X)*derivative R (_gz R)):=by rw[h1]
     _=((1+X : ZW R).invOfUnit 1*(1+X))*derivative R (_gz R):=(Yj _ _ _).symm
     _=derivative R (_gz R):=by rw[z2,Yi]
 have z0 : Za (_gQ a4 a6) :=
  Z0 (_cx a4 a6)
 calc
  z=Z7 z X:=(PowerSeries.subst_X hz).symm
  _=Z7 z
      (Z7 (_gQ a4 a6)
       ((_gQ a4 a6).substInvOfIsUnit (_bE a4 a6))):=by
      rw[PowerSeries.subst_substInvOfIsUnit_left _ (_cx a4 a6) _]
  _=Z7 (Z7 z (_gQ a4 a6))
      ((_gQ a4 a6).substInvOfIsUnit (_bE a4 a6)) :=
      Z5 z0 hz _
  _=_hQ a4 a6:=by rw[z1];rfl
lemma _fG {S : Type*} [Y2 S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (a4 a6 : R) :
   Z8 φ.toRingHom (_hQ a4 a6)=_hQ (φ a4) (φ a6):=by
 apply _eI
 . rw[<- coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,
    _cy,Ya]
 . have z0 : (1+X)*Z7 (_hQ a4 a6) (_eB a4 a6) *
     derivative R (_hQ a4 a6)=1:=by
    have h:=Y3 (fun p=>(1+X)*derivative R p) (_d0 a4 a6)
    rw[PowerSeries.derivative_subst (_ea a4 a6),_dv,
     _dd,<- Yj] at h
    exact h
   have z1:=Y3 (Z8 φ.toRingHom) z0
   have qa : Z8 φ.toRingHom (Z7 (_hQ a4 a6) (_eB a4 a6)) =
     Z7 (Z8 φ.toRingHom (_hQ a4 a6)) (_eB (φ a4) (φ a6)):=by
    change Z8 φ.toRingHom (Z7 (_hQ a4 a6) (_eB a4 a6)) =
     Z7 (Z8 φ.toRingHom (_hQ a4 a6))
      (_eB (φ.toRingHom a4) (φ.toRingHom a6))
    rw[<- _d3 φ.toRingHom];exact PowerSeries.map_subst (_ea a4 a6) (_eB a4 a6)
   rw[Yb,Y5,Y5,Y6,Yb,map_X,qa,_d1] at z1;exact z1
end RatAlgebra
section UniversalDefs
abbrev _gk:=ZZ (Fin 2) ℚ
abbrev _gm:=ZZ (Fin 2) ℤ
def a4U : _gk:=Zw 0
def a6U : _gk:=Zw 1
def a4Z : _gm:=Zw 0
def a6Z : _gm:=Zw 1
def _gv (n : ℕ) : _gk:=coeff n (_hQ a4U a6U)
def _fT : Subring _gk :=
 Subring.closure ({a4U,a6U} ∪ Set.range _gv)
def a4q : ZW ℚ :=
 C (1 / 48 : ℚ)*(OMA.S_arxiv_2607_27702.eisenstein 3 240 - 1)
def a6q : ZW ℚ :=
 C (1 / 1728 : ℚ) *
  (3*OMA.S_arxiv_2607_27702.eisenstein 3 240 -
   2*OMA.S_arxiv_2607_27702.eisenstein 5 (-504) - 1)
def _gw : _gk →ₐ[ℚ] ZW ℚ :=
 Zr ![a4q,a6q]
@[simp] lemma _fr : _gw a4U=a4q:=MvPolynomial.aeval_X _ 0
@[simp] lemma _fs : _gw a6U=a6q:=MvPolynomial.aeval_X _ 1
lemma _e9 (n : ℕ) : _gw (_gv n)=coeff n (_hQ a4q a6q):=by
 have h:=Y3 (coeff n) (_fG _gw a4U a6U)
 simpa[_gv,coeff_map,_fr,_fs] using h
lemma _eA :
   _gw.range =
     ZN ℚ
       {OMA.S_arxiv_2607_27702.eisenstein 3 240,OMA.S_arxiv_2607_27702.eisenstein 5 (-504)}:=by
 set M:=ZN ℚ
   {OMA.S_arxiv_2607_27702.eisenstein 3 240,OMA.S_arxiv_2607_27702.eisenstein 5 (-504)}
 have qa : OMA.S_arxiv_2607_27702.eisenstein 3 240∈M:=Algebra.subset_adjoin (by simp)
 have qb : OMA.S_arxiv_2607_27702.eisenstein 5 (-504)∈M:=Algebra.subset_adjoin (by simp)
 apply le_antisymm
 . intro f hf
   rw[AlgHom.mem_range] at hf;obtain ⟨p,rfl⟩:=hf
   induction p using Zh with
   | C c =>
     rw[_gw,MvPolynomial.aeval_C];exact M.algebraMap_mem c
   | add p q hp hq =>
     rw[Y6];exact M.add_mem hp hq
   | mul_X p i hp =>
     rw[Y5,_gw,MvPolynomial.aeval_X];fin_cases i
     . refine M.mul_mem hp ?_
       change a4q∈M;exact M.mul_mem (M.algebraMap_mem _) (M.sub_mem qa M.one_mem)
     . refine M.mul_mem hp ?_
       change a6q∈M
       exact M.mul_mem (M.algebraMap_mem _)
        (M.sub_mem (M.sub_mem (M.mul_mem (M.algebraMap_mem 3) qa)
         (M.mul_mem (M.algebraMap_mem 2) qb)) M.one_mem)
 . rw[Algebra.adjoin_le_iff]
   rintro f (rfl | rfl)
   . rw[SetLike.mem_coe,AlgHom.mem_range]
     refine ⟨1+Zx (48 : ℚ)*a4U,?_⟩;simp only[Y6,Yb,Y5,_fr];rw[_gw,MvPolynomial.aeval_C];change 1+C (48 : ℚ)*(C (1 / 48 : ℚ)*(OMA.S_arxiv_2607_27702.eisenstein 3 240 - 1))=_;rw[<- Yj,<- Y5];norm_num
   . rw[SetLike.mem_coe,AlgHom.mem_range]
     refine ⟨1+Zx (72 : ℚ)*a4U - Zx (864 : ℚ)*a6U,?_⟩;simp only[Y8,Y6,Yb,Y5,_fr,_fs];rw[_gw,MvPolynomial.aeval_C,MvPolynomial.aeval_C]
     change 1+C (72 : ℚ)*(C (1 / 48 : ℚ)*(OMA.S_arxiv_2607_27702.eisenstein 3 240 - 1)) -
        C (864 : ℚ)*(C (1 / 1728 : ℚ) *
         (3*OMA.S_arxiv_2607_27702.eisenstein 3 240 -
          2*OMA.S_arxiv_2607_27702.eisenstein 5 (-504) - 1))=_
     have h1 : C (72 : ℚ)*C (1 / 48 : ℚ)=C (3 / 2 : ℚ):=by rw[<- Y5];norm_num
     have h2 : C (864 : ℚ)*C (1 / 1728 : ℚ)=C (1 / 2 : ℚ):=by rw[<- Y5];norm_num
     rw[<- Yj,h1,<- Yj,h2]
     have qe : (C (3 / 2 : ℚ) : ZW ℚ)=(3 : ZW ℚ)*C (1 / 2 : ℚ):=by
       rw[<- Yd C 3,<- Y5];norm_num
     have z0 : (2 : ZW ℚ)*C (1 / 2 : ℚ)=1:=by
       rw[<- Yd C 2,<- Y5];norm_num
     rw[qe];linear_combination (OMA.S_arxiv_2607_27702.eisenstein 5 (-504) - 1)*z0
end UniversalDefs
end Ns
namespace No
open PowerSeries Finset Ns OMA.S_arxiv_2607_27702
section GMem
abbrev G : Subring (ZW ℚ):=Ni.G
abbrev moment:=Nj.moment
abbrev _ba:=@Nk._eY
abbrev _cr:=Nf._ds
private lemma _ho (m : ℕ) (hm : m≠0) :
  macMahonVariable m=expand m hm (X*(invOneSubPow ℚ 2).val) :=
 Nh._eZ m hm
private lemma _hp (r n : ℕ) :
  coeff n ((X*(invOneSubPow ℚ 2).val)^(r+1))=((n+r).choose (2*r+1) : ℚ) :=
 Nh._c9 r n
private lemma _hq (j : ℕ) :
 moment j=Z9 fun n=>∑ d∈n.divisors,(d : ℚ)^j:=rfl
lemma _ee : macMahon 0=1:=by
 ext n;rw[<- Nk._eY (le_refl n) 0,Nk._fp]
lemma _dM (r : ℕ) : macMahon r∈G:=by
 cases r with
 | zero=>rw[_ee];exact G.one_mem
 | succ r=>exact Subring.subset_closure ⟨r,rfl⟩
private lemma _g3 {R : Type*} [Y2 R] (k : ℕ) [k.AtLeastTwo] (n : ℕ)
  (f : ZW R) : coeff n (ofNat(k)*f)=ofNat(k)*coeff n f:=by
 rw[<- Yd C k,coeff_C_mul]
lemma _fk : a4q∈G:=by
 have h : a4q=5*(macMahon 1+6*Nk.ps 2):=by
  rw[a4q,Nk._eN,add_sub_cancel_left]
  rw[show (240 : ZW ℚ)=C 240 from (Yd C 240).symm,
   show (5 : ZW ℚ)=C 5 from (Yd C 5).symm,<- Yj,<- Y5]
  norm_num
 rw[h]
 exact G.mul_mem (ofNat_mem G 5)
  (G.add_mem (_dM 1) (G.mul_mem (ofNat_mem G 6) (Ni._fX 2 (by decide))))
lemma _fl : a6q∈G:=by
 have h : a6q=macMahon 1+20*Nk.ps 2+70*Nk.ps 3:=by
  rw[a6q,Nk._eN,Nk._fo]
  have h1 : 3*(1+240*(macMahon 1+6*Nk.ps 2)) -
    2*(1 - 504*(macMahon 1+30*Nk.ps 2+120*Nk.ps 3)) - 1 =
    C 1728*(macMahon 1+20*Nk.ps 2+70*Nk.ps 3):=by
   rw[Yd];ring
  rw[h1,<- Yj,<- Y5];norm_num
 rw[h]
 exact G.add_mem
  (G.add_mem (_dM 1) (G.mul_mem (ofNat_mem G 20) (Ni._fX 2 (by decide))))
  (G.mul_mem (ofNat_mem G 70) (Ni._fX 3 (by decide)))
def A_G (r : ℕ) : G:=⟨macMahon r,_dM r⟩
def uTG : ZW G:=-X^2*(1+X : ZW G).invOfUnit 1
lemma _cB : constantCoeff uTG=0:=by
 simp[uTG]
def FG : ZW G :=
 Z7 uTG (Z9 A_G)
lemma _db : constantCoeff FG=1:=by
 rw[<- coeff_zero_eq_constantCoeff,FG,PowerSeries.coeff_subst'
   (Z0 _cB)]
 rw[finsum_eq_single _ 0]
 . simp only[coeff_mk,Yp,coeff_zero_eq_constantCoeff,Yb,smul_eq_mul,Yh,
    A_G,_ee]
   exact ZV rfl
 . intro d hd
   obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd;rw[Yn,coeff_zero_eq_constantCoeff,Y5,_cB,Yf,smul_zero]
def LG : ZW G :=
 (1+X)*derivative G FG*FG.invOfUnit 1
def _gn : ZW G :=
 -C (2*A_G 1) - (1+X)*derivative G LG
def _gp : ZW G :=
 C (A_G 1) - (1+X)^2*Z9 (fun n=>(((n+2).choose 2 : ℕ) : G)*coeff (n+2) LG)
lemma _eo : 2*_gp=(1+X)*derivative G _gn - _gn:=by
 have qa : derivative G (derivative G LG) =
   2*Z9 (fun n=>(((n+2).choose 2 : ℕ) : G)*coeff (n+2) LG):=by
  ext n;rw[_g3,coeff_mk,coeff_derivative,coeff_derivative]
  have qb : 2*(n+2).choose 2=(n+2)*(n+1):=by
   have h:=Nat.choose_two_right (n+2)
   rw[show n+2 - 1=n+1 by omega] at h
   have z0 : Even ((n+2)*(n+1)):=by
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    . exact ⟨(k+1)*(2*k+1),by ring⟩
    . exact ⟨(2*k+3)*(k+1),by ring⟩
   rw[h];exact Nat.mul_div_cancel' (even_iff_two_dvd.mp z0)
  have z1 : (2 : G)*(((n+2).choose 2 : ℕ) : G) =
    ((n+2 : ℕ) : G)*((n+1 : ℕ) : G):=by
   simpa only [Nat.cast_mul,Nat.cast_ofNat] using Y3 (Nat.cast : ℕ→G) qb
  have h1 : coeff (n+2) LG*(↑(n+1)+1)*(↑n+1) =
    coeff (n+2) LG*(((n+2 : ℕ) : G)*((n+1 : ℕ) : G)):=by
   push_cast;ring
  rw[h1,<- z1];ring
 have qe : derivative G _gn=-(derivative G LG+(1+X)*derivative G (derivative G LG)):=by
  rw[_gn,Y8,Y9,derivative_C,neg_zero,zero_sub,Derivation.leibniz,
   Y6,derivative_one,derivative_X,Ym,smul_eq_mul,smul_eq_mul,Yh]
  ring
 rw[_gp,qe,qa,_gn]
 have qf : C (2*A_G 1)=2*C (A_G 1):=by rw[Y5,Yd]
 rw[qf];ring
def TXG : ZW G:=1+X+X^2*_gn
def _fV : ZW G:=(1+X)^2 - X^3*_gp
lemma _bK : constantCoeff _fV=1:=by
 simp[_fV]
def zG : ZW G:=X*TXG*_fV.invOfUnit 1
def zq : ZW (ZW ℚ):=Z8 G.subtype zG
lemma _dc : constantCoeff zq=0:=by
 rw[zq,<- coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff];simp[zG]
lemma _dF (n : ℕ) : coeff n zq∈G:=by
 rw[zq,coeff_map];exact (coeff n zG).2
end GMem
section ExpAndMacMahon
lemma _dG {A : Type*} [Y2 A] [Algebra ℚ A] :
  derivative A (exp A)=exp A:=by
 ext n
 rw[coeff_derivative,coeff_exp,coeff_exp,Nat.factorial_succ,Nat.cast_mul,
  one_div,one_div,mul_inv,Y5,mul_right_comm,<- Nat.cast_add_one,
  <- Ye (Y1 ℚ A),<- Y5,
  inv_mul_cancel₀ (by positivity : ((n+1 : ℕ) : ℚ)≠0),Yb,Yi]
lemma _aN {A : Type*} [Y2 A] [Algebra ℚ A] :
  derivative A (evalNegHom (exp A))=-evalNegHom (exp A):=by
 ext n;rw[coeff_derivative,Y9]
 change coeff (n+1) (rescale (-1 : A) (exp A))*((n : A)+1) =
  -coeff n (rescale (-1 : A) (exp A))
 rw[coeff_rescale,coeff_rescale,coeff_exp,coeff_exp,Yn,mul_neg_one,
  Nat.factorial_succ,Nat.cast_mul,one_div,one_div,mul_inv,Y5]
 have z0 : (Y1 ℚ A) ((n+1 : ℕ) : ℚ)⁻¹*((n : A)+1)=1:=by
  rw[<- Nat.cast_add_one,<- Ye (Y1 ℚ A),<- Y5,
   inv_mul_cancel₀ (by positivity : ((n+1 : ℕ) : ℚ)≠0),Yb]
 calc
  -((-1 : A)^n)*((Y1 ℚ A) ((n+1 : ℕ) : ℚ)⁻¹*(Y1 ℚ A) (n.factorial : ℚ)⁻¹) *
    ((n : A)+1)
    = -((-1 : A)^n*(Y1 ℚ A) (n.factorial : ℚ)⁻¹) *
     ((Y1 ℚ A) ((n+1 : ℕ) : ℚ)⁻¹*((n : A)+1)):=by ring
  _=-((-1 : A)^n*(Y1 ℚ A) (n.factorial : ℚ)⁻¹):=by rw[z0,Yh]
lemma _aL {A : Type*} [Y2 A] [Algebra ℚ A] :
  X^2*exp A =
   (exp A - 1)^2*(bernoulliPowerSeries A - X*derivative A (bernoulliPowerSeries A)):=by
 have hb : bernoulliPowerSeries A*(exp A - 1)=X:=bernoulliPowerSeries_mul_exp_sub_one A;have qa:=Y3 (derivative A) hb
 rw[Derivation.leibniz,Y8,_dG,derivative_one,sub_zero,derivative_X,
  smul_eq_mul,smul_eq_mul] at qa
 linear_combination (X*(exp A - 1))*qa - (X*exp A+(exp A - 1))*hb
lemma _aB {A : Type*} [Y2 A] [Algebra ℚ A] (k : ℕ) :
  coeff k (bernoulliPowerSeries A - X*derivative A (bernoulliPowerSeries A)) =
   Y1 ℚ A ((1 - (k : ℚ))*bernoulli k / (k.factorial : ℚ)):=by
 rw[Y8]
 cases k with
 | zero =>
  simp[bernoulliPowerSeries]
 | succ k =>
  rw[coeff_succ_X_mul,coeff_derivative];simp only[bernoulliPowerSeries,coeff_mk];rw[<- Nat.cast_add_one,<- Ye (Y1 ℚ A),<- Y5,<- Y8];congr 1;push_cast;ring
def _g8 (k : ℕ) : ZW ℚ :=
 1 - C (2*(k : ℚ) / bernoulli k)*moment (k - 1)
def Pq : ZW (ZW ℚ) :=
 Z9 fun k =>
  if Even k/\2≤ k then
   C (-(k+1 : ℚ)*bernoulli (k+2) / ((k+2).factorial : ℚ))*_g8 (k+2)
  else 0
private lemma _hr {m : ℕ} (hm : 2≤ m) : bernoulli (2*m)≠0:=by
 intro hzero
 have hz:=riemannZeta_two_mul_nat (k:=m) (by omega)
 have qa : riemannZeta (2*(m : ℂ))≠0 :=
  riemannZeta_ne_zero_of_one_lt_re (by simp;norm_cast;omega)
 apply qa
 simpa[hzero] using hz
def _go : ZW (ZW ℚ):=Z8 G.subtype _gn
def _gq : ZW (ZW ℚ):=Z8 G.subtype _gp
def TXq : ZW (ZW ℚ):=Z8 G.subtype TXG
def _fW : ZW (ZW ℚ):=Z8 G.subtype _fV
def TYq : ZW (ZW ℚ):=-_fW
private lemma _hs {R : Type*} [Y2 R]
  (s : Finset ℕ) (a : ℕ→R) (u : ZW R) :
  ∏ m∈s,(1+C (a m)*u) =
   ∑ r∈range (s.card+1),
    C (∑ t∈s.powersetCard r,∏ m∈t,a m)*u^r:=by
 classical
 rw[Finset.prod_one_add]
 have h1 : ∀ t∈s.powerset,(∏ m∈t,(C (a m)*u))=C (∏ m∈t,a m)*u^t.card:=by
  intro t _;rw[Finset.prod_mul_distrib,map_prod,Finset.prod_const]
 rw[ZR rfl h1]
 have z0 :
   ∑ t∈s.powerset,C (∏ m∈t,a m)*u^t.card =
    ∑ r∈range (s.card+1),
     ∑ t∈s.powerset.filter (fun t=>t.card=r),C (∏ m∈t,a m)*u^t.card:=by
  symm;refine Finset.sum_fiberwise_of_maps_to (fun t ht=>?_) _
  rw[mem_range,Nat.lt_succ_iff];exact Finset.card_le_card (Finset.mem_powerset.mp ht)
 rw[z0];apply sum_congr rfl;intro r _
 have hf : s.powerset.filter (fun t=>t.card=r)=s.powersetCard r:=by
  ext t;simp[Finset.mem_powersetCard]
 rw[hf,Yc,Finset.sum_mul];apply sum_congr rfl;intro t ht;rw[(Finset.mem_powersetCard.mp ht).2]
private lemma _ht {R S : Type*} [Y2 R] [Y2 S] (φ : R →+* S)
  (f : ZW R) (hf : constantCoeff f=1) :
  Z8 φ (f.invOfUnit 1)=(Z8 φ f).invOfUnit 1:=by
 have h1 : Z8 φ f*Z8 φ (f.invOfUnit 1)=1:=by
  rw[<- Y5,mul_invOfUnit _ _ (by simpa using hf),Yb]
 have h2 : Z8 φ f*(Z8 φ f).invOfUnit 1=1 :=
  mul_invOfUnit _ _ (by rw[<- coeff_zero_eq_constantCoeff,coeff_map,
   coeff_zero_eq_constantCoeff,hf,Yb];rfl)
 calc
  Z8 φ (f.invOfUnit 1)
    = ((Z8 φ f).invOfUnit 1*Z8 φ f) *
      Z8 φ (f.invOfUnit 1):=by rw[Yk _ (Z8 φ f),h2,Yi]
  _=(Z8 φ f).invOfUnit 1 *
     (Z8 φ f*Z8 φ (f.invOfUnit 1)):=Yj _ _ _
  _=(Z8 φ f).invOfUnit 1:=by rw[h1,Yh]
private lemma _hu {R : Type*} [Y2 R] {f g : ZW R}
  (hf : constantCoeff f=1) (hg : constantCoeff g=1) :
  derivative R (f*g)*(f*g).invOfUnit 1 =
   derivative R f*f.invOfUnit 1+derivative R g*g.invOfUnit 1:=by
 have qa : constantCoeff (f*g)=1:=by rw[Y5,hf,hg,Yh]
 have z2 : f*f.invOfUnit 1=1:=mul_invOfUnit _ _ (by simpa using hf)
 have z3 : g*g.invOfUnit 1=1:=mul_invOfUnit _ _ (by simpa using hg)
 have z1 : (f*g)*(f*g).invOfUnit 1=1:=mul_invOfUnit _ _ (by simpa using qa)
 have z0 : (f*g).invOfUnit 1=f.invOfUnit 1*g.invOfUnit 1:=by
  have z4 : (f*g)*(f.invOfUnit 1*g.invOfUnit 1)=1:=by
   calc (f*g)*(f.invOfUnit 1*g.invOfUnit 1)
     = (f*f.invOfUnit 1)*(g*g.invOfUnit 1):=by ring
    _=1:=by rw[z2,z3,Yh]
  calc (f*g).invOfUnit 1
    = (f*g).invOfUnit 1*((f*g)*(f.invOfUnit 1*g.invOfUnit 1)):=by rw[z4,Yh]
   _=((f*g)*(f*g).invOfUnit 1)*(f.invOfUnit 1*g.invOfUnit 1):=by ring
   _=f.invOfUnit 1*g.invOfUnit 1:=by rw[z1,Yi]
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,z0]
 calc (f*derivative R g+g*derivative R f)*(f.invOfUnit 1*g.invOfUnit 1)
   = (f*f.invOfUnit 1)*(derivative R g*g.invOfUnit 1) +
     (g*g.invOfUnit 1)*(derivative R f*f.invOfUnit 1):=by ring
  _=derivative R f*f.invOfUnit 1+derivative R g*g.invOfUnit 1:=by
    rw[z2,z3];ring
private lemma _hv {R : Type*} [Y2 R] {ι : Type*} (s : Finset ι)
  (f : ι→ZW R) (hf : ∀ i∈s,constantCoeff (f i)=1) :
  derivative R (∏ i∈s,f i)*(∏ i∈s,f i).invOfUnit 1 =
   ∑ i∈s,derivative R (f i)*(f i).invOfUnit 1:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  have qa : constantCoeff (f a)=1:=hf a (mem_insert_self a s);have qb : ∀ i∈s,constantCoeff (f i)=1:=fun i hi=>hf i (mem_insert_of_mem hi)
  have z0 : constantCoeff (∏ i∈s,f i)=1:=by
   rw[map_prod];exact Finset.prod_eq_one (fun i hi=>qb i hi)
  rw[Finset.prod_insert ha,Finset.sum_insert ha,_hu qa z0,ih qb]
lemma _cQ :
   Z7 (exp (ZW ℚ) - 1) _go =
     Z9 fun k =>
       if Even k/\2≤ k then C (2 / (k.factorial : ℚ))*moment (k+1) else 0:=by
 classical
 ext k N;let I : Ideal (ZW ℚ):=ZM {(X : ZW ℚ)^(N+1)};let QN:=ZW ℚ ⧸ I;let π : ZW ℚ →+* QN:=ZK I;let _ : Algebra ℚ QN:=RingHom.toAlgebra (π.comp C)
 have z8 : ∀ {a : ZW QN} (ha : Za a),
     Z7 a (1 : ZW QN)=1:=by
   intro a ha;rw[<- Z4 ha,Yb]
 have qa : ∀ f g : ZW ℚ,π f=π g→coeff N f=coeff N g:=by
   intro f g hfg;have qj : f - g∈I:=Ideal.Quotient.eq.mp hfg;rw[ZL] at qj;have qk:=(PowerSeries.X_pow_dvd_iff.mp qj) N (Nat.lt_succ_self N);rw[Y8,sub_eq_zero] at qk;exact qk
 have qb : ∀ f g : ZW ℚ,(∀ d≤ N,coeff d f=coeff d g)→π f=π g:=by
   intro f g h;apply Ideal.Quotient.eq.mpr;rw[ZL,PowerSeries.X_pow_dvd_iff];intro d hd;rw[Y8,h d (Nat.lt_succ_iff.mp hd),sub_self]
 let qn : ZW (ZW ℚ) :=
   Z9 fun r =>
     if Even r/\2≤ r then C (2 / (r.factorial : ℚ))*moment (r+1) else 0
 suffices hmap : Z8 π (Z7 (exp (ZW ℚ) - 1) _go) =
     Z8 π qn by
   have hk:=Y3 (coeff k) hmap;simp only[coeff_map] at hk;exact qa _ _ hk
 have z1 : Za (exp (ZW ℚ) - 1) :=
   Z0 (by simp)
 have qo : Z8 π (exp (ZW ℚ))=exp QN:=by
   ext r;simp[coeff_exp,RingHom.algebraMap_toAlgebra]
 have qq : Z8 π (exp (ZW ℚ) - 1)=exp QN - 1:=by
   rw[Y8,qo,Yb]
 have z0 : Za (exp QN - 1) :=
   Z0 (by simp)
 let qr : G →+* QN:=π.comp G.subtype;let qs : ZW QN:=-X^2*(1+X : ZW QN).invOfUnit 1
 have z9 : constantCoeff qs=0:=by simp[qs]
 have z4 : Za qs :=
   Z0 z9
 have qt : Z8 qr FG =
     ∏ m∈Icc 1 N,(1+C (π (macMahonVariable m))*qs):=by
   have qu : Z8 qr uTG=qs:=by
     simp only[uTG,qs,Y5,Y9,Y7,map_X];congr 1
     rw[_ht qr (1+X) (by simp)]
     simp
   have qv : Z8 qr (Z7 uTG (Z9 A_G)) =
       Z7 (Z8 qr uTG) (Z8 qr (Z9 A_G)) :=
     PowerSeries.map_subst (Z0 _cB) _
   rw[FG,qv,qu];rw[_hs]
   have qw : (Icc 1 N).card=N:=by simp
   rw[qw]
   have qx : ∀ r : ℕ,N < r→coeff r (Z8 qr (Z9 A_G))=0:=by
     intro r hr;rw[coeff_map,coeff_mk];change π (macMahon r)=0;apply qb;intro d hd;rw[<- _ba hd r]
     have qy : (Icc 1 N).card < r:=by simp;omega
     simp[Nk._gP,Finset.powersetCard_eq_empty.mpr qy]
   ext n;rw[PowerSeries.coeff_subst' z4,Yc];rw[finsum_eq_sum_of_support_subset _ (s:=range (N+1))]
   . apply sum_congr rfl
     intro r _;rw[coeff_map,coeff_mk,coeff_C_mul,smul_eq_mul];congr 1;change π (macMahon r)=∑ t∈(Icc 1 N).powersetCard r,∏ m∈t,π (macMahonVariable m)
     simp_rw[<- map_prod]
     rw[<- Yc];apply qb;intro d hd;exact (_ba hd r).symm
   . intro r hr
     simp only[Function.mem_support,ne_eq,smul_eq_mul] at hr;rw[Finset.mem_coe,mem_range,Nat.lt_succ_iff]
     by_contra hlt
     push Not at hlt
     exact hr (by rw[qx r hlt,Yg])
 have qz :
     Z8 π (Z7 (exp (ZW ℚ) - 1) _go) =
       -C (2*π (macMahon 1)) -
         derivative QN (derivative QN (Z7 (exp QN - 1) (Z8 qr FG)) *
           (Z7 (exp QN - 1) (Z8 qr FG)).invOfUnit 1):=by
   have q2 : Z8 π _go=Z8 qr _gn:=by
     ext r;simp[_go,qr]
   have q5 : Z8 π (Z7 (exp (ZW ℚ) - 1) _go) =
       Z7 (Z8 π (exp (ZW ℚ) - 1)) (Z8 π _go) :=
     PowerSeries.map_subst z1 _
   rw[q5,qq,q2]
   have q6 : Z8 qr LG =
       (1+X)*derivative QN (Z8 qr FG)*(Z8 qr FG).invOfUnit 1:=by
     rw[LG,Y5,Y5,Y6,Yb,map_X,_d1,
       _ht qr FG _db]
   have q7 : Z8 qr _gn =
       -C (2*π (macMahon 1)) - (1+X)*derivative QN (Z8 qr LG):=by
     rw[_gn,Y8,Y9,map_C,Y5 (Z8 qr),Y6,Yb,map_X,
       _d1,Y5 qr,Yd]
     rfl
   rw[q7,<- Z4 z0,Y8,Y9,
     Y5 (PowerSeries.substAlgHom z0),Y6,Yb,
     PowerSeries.substAlgHom_X,add_sub_cancel,Z4,
     PowerSeries.subst_C]
   have q8 : exp QN*Z7 (exp QN - 1) (derivative QN (Z8 qr LG)) =
       derivative QN (Z7 (exp QN - 1) (Z8 qr LG)):=by
     rw[PowerSeries.derivative_subst z0,Y8,_dG,derivative_one,
       sub_zero,Yk]
   rw[q8];congr 2
   have q9 : constantCoeff (Z8 qr FG)=1:=by
     rw[<- coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,
       _db,Yb]
   have qA : constantCoeff (Z7 (exp QN - 1) (Z8 qr FG))=1:=by
     rw[<- coeff_zero_eq_constantCoeff,PowerSeries.coeff_subst' z0];rw[finsum_eq_single _ 0]
     . simp[coeff_zero_eq_constantCoeff,_db]
     . intro d hd
       obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd;rw[Yn,coeff_zero_eq_constantCoeff,Y5];simp
   have qB :
       Z7 (exp QN - 1) ((Z8 qr FG).invOfUnit 1) =
         (Z7 (exp QN - 1) (Z8 qr FG)).invOfUnit 1:=by
     have h1 : Z7 (exp QN - 1) (Z8 qr FG) *
         Z7 (exp QN - 1) ((Z8 qr FG).invOfUnit 1)=1:=by
       rw[<- PowerSeries.subst_mul z0,
         mul_invOfUnit _ _ (by simpa using q9),z8 z0]
     have h2 : Z7 (exp QN - 1) (Z8 qr FG) *
         (Z7 (exp QN - 1) (Z8 qr FG)).invOfUnit 1=1 :=
       mul_invOfUnit _ _ (by simpa using qA)
     linear_combination
       (Z7 (exp QN - 1) (Z8 qr FG)).invOfUnit 1*h1 -
       Z7 (exp QN - 1) ((Z8 qr FG).invOfUnit 1)*h2
   rw[q6,<- Z4 z0,Y5,Y5,Y6,
     Yb,PowerSeries.substAlgHom_X,add_sub_cancel,Z4,
     qB,PowerSeries.derivative_subst z0,Y8,_dG,
     derivative_one,sub_zero,Yk (exp QN)]
 rw[qz,qt]
 let qC : ℕ→ZW QN:=fun m =>
   Z7 (exp QN - 1) (1+C (π (macMahonVariable m))*qs)
 have z7 :
     (Z7 (exp QN - 1) (∏ m∈Icc 1 N,(1+C (π (macMahonVariable m))*qs)) :
         ZW QN) =
       ∏ m∈Icc 1 N,qC m:=by
   rw[<- Z4 z0,map_prod];simp only[Z4];rfl
 change -C (2*π (macMahon 1)) -
     derivative QN (derivative QN (Z7 (exp QN - 1)
         (∏ m∈Icc 1 N,(1+C (π (macMahonVariable m))*qs)) : ZW QN) *
       (Z7 (exp QN - 1)
         (∏ m∈Icc 1 N,(1+C (π (macMahonVariable m))*qs)) : ZW QN).invOfUnit 1) =
   Z8 π qn
 rw[z7]
 have qD :
     (Z7 (exp QN - 1) qs : ZW QN)=2 - exp QN - evalNegHom (exp QN):=by
   have qE : (Z7 (exp QN - 1) ((1+X : ZW QN).invOfUnit 1) :
       ZW QN)=evalNegHom (exp QN):=by
     have h1 : exp QN*(Z7 (exp QN - 1) ((1+X : ZW QN).invOfUnit 1) :
         ZW QN)=1:=by
       have h:=Y3 (PowerSeries.substAlgHom z0)
         (mul_invOfUnit (1+X : ZW QN) 1 (by simp))
       simp only[Y5,Y6,Yb,PowerSeries.substAlgHom_X,add_sub_cancel,
         Z4] at h
       exact h
     have h2 : exp QN*evalNegHom (exp QN)=1:=exp_mul_exp_neg_eq_one (A:=QN)
     calc (Z7 (exp QN - 1) ((1+X : ZW QN).invOfUnit 1) : ZW QN)
         = (evalNegHom (exp QN)*exp QN) *
             (Z7 (exp QN - 1) ((1+X : ZW QN).invOfUnit 1) : ZW QN):=by
           rw[Yk _ (exp QN),h2,Yi]
       _=evalNegHom (exp QN) *
             (exp QN*(Z7 (exp QN - 1) ((1+X : ZW QN).invOfUnit 1) :
               ZW QN)):=Yj _ _ _
       _=evalNegHom (exp QN):=by rw[h1,Yh]
   rw[<- Z4 z0];dsimp only[qs];rw[Y5,Y9,Y7,PowerSeries.substAlgHom_X,Z4,qE];have qF : exp QN*evalNegHom (exp QN)=1:=exp_mul_exp_neg_eq_one (A:=QN);linear_combination -(exp QN - 2)*qF
 have z5 : ∀ m∈Icc 1 N,constantCoeff (qC m)=1:=by
   intro m _;dsimp only[qC]
   rw[<- Z4 z0,Y6,Yb,Y5,
     Z4,PowerSeries.subst_C,qD]
   have qG : constantCoeff (evalNegHom (exp QN))=1:=by
     change constantCoeff (rescale (-1 : QN) (exp QN))=1
     rw[<- coeff_zero_eq_constantCoeff,coeff_rescale,Yp,Yi,
       coeff_zero_eq_constantCoeff,constantCoeff_exp]
   simp only[Y6,Yb,Y5,Y8,Yd,constantCoeff_exp,qG];ring
 have z6 :
     derivative QN (∏ m∈Icc 1 N,qC m)*MvPowerSeries.invOfUnit (∏ m∈Icc 1 N,qC m) 1 =
       ∑ m∈Icc 1 N,derivative QN (qC m)*(qC m).invOfUnit 1 :=
   _hv (Icc 1 N) qC z5
 rw[z6,Yc]
 have qI : ∀ m∈Icc 1 N,
     -derivative QN (derivative QN (qC m)*(qC m).invOfUnit 1) =
       ∑ j∈Icc 1 N,C ((j : QN)*π (X^(m*j))) *
         ((exp QN)^j+(evalNegHom (exp QN))^j):=by
   intro m hm;have hm1 : 1≤ m:=(mem_Icc.mp hm).1
   have qJ : m≠0:=by omega
   let qm : QN:=π (X^m);let cm : QN:=π (1 - X^m)
   have qK : ∃ cmInv : QN,cm*cmInv=1:=by
     refine ⟨π ((1 - X^m : ZW ℚ).invOfUnit 1),?_⟩
     rw[<- Y5,mul_invOfUnit _ _ (by simp[qJ]),Yb]
   obtain ⟨cmInv,hcmInv⟩:=qK
   have qM : cm^2*π (macMahonVariable m)=qm:=by
     have h1 : (1 - X^m : ZW ℚ)^2*macMahonVariable m=X^m:=by
       rw[_ho m qJ]
       have h2 : (1 - X : ZW ℚ)^2*(X*(invOneSubPow ℚ 2).val)=X:=by
         have hv : ∀ n : ℕ,coeff n (X*(invOneSubPow ℚ 2).val)=(n : ℚ):=by
           intro n
           have:=_hp 0 n
           simpa using this
         ext n
         rw[show (1 - X : ZW ℚ)^2*(X*(invOneSubPow ℚ 2).val) =
             (X*(invOneSubPow ℚ 2).val) - 2*(X*(X*(invOneSubPow ℚ 2).val)) +
               X^2*(X*(invOneSubPow ℚ 2).val) by ring]
         rw[Y6,Y8,_g3,coeff_X_pow_mul',coeff_X]
         match n with
         | 0=>simp[hv 0]
         | 1=>simp[hv 0,hv 1]
         | n+2 =>
           simp only[coeff_succ_X_mul,show 2≤ n+2 by omega,↓reduceIte,
             Nat.add_sub_cancel,show n+2≠1 by omega,hv]
           push_cast;ring
       have qN:=Y3 (expand m qJ) h2
       simpa[Y5,Y7,Y8,Yb,expand_X] using qN
     have qO:=Y3 π h1;simpa only [Y5,Y7 (f:=π) (1 - X^m) 2] using qO
   let fm : ZW QN:=qC m;let qe : ZW QN:=1 - C qm*exp QN;let qf : ZW QN:=1 - C qm*evalNegHom (exp QN)
   have qP : fm=1+C (π (macMahonVariable m))*(2 - exp QN - evalNegHom (exp QN)):=by
     dsimp only[fm,qC]
     rw[<- Z4 z0,Y6,Yb,Y5,
       Z4,PowerSeries.subst_C,qD]
     rfl
   have qQ : C (cm^2)*fm=qe*qf:=by
     rw[qP,mul_add,Yh,<- Yj,<- Y5,qM]
     have qR : cm=1 - qm:=by simp[cm,qm]
     have qS : exp QN*evalNegHom (exp QN)=1:=exp_mul_exp_neg_eq_one (A:=QN);simp only[qe,qf,qR,Y7,Y8,Yb];linear_combination -(C qm^2)*qS
   have qT : qm^(N+1)=0:=by
     rw[show qm^(N+1)=π (X^(m*(N+1))) by simp[qm,pow_mul]]
     apply qb;intro d hd
     rw[coeff_X_pow,if_neg (by nlinarith),Ya]
   let qg : ZW QN:=∑ j∈Icc 1 N,C (qm^j)*(exp QN)^j;let qi : ZW QN:=∑ j∈Icc 1 N,C (qm^j)*(evalNegHom (exp QN))^j
   have qV : ∀ (E : ZW QN),
       (1 - C qm*E)*(∑ j∈Icc 1 N,C (qm^j)*E^j)=C qm*E:=by
     intro E;rw[sub_mul,Yi,Finset.mul_sum]
     have qW :
         ∑ j∈Icc 1 N,C qm*E*(C (qm^j)*E^j) =
           ∑ j∈Icc 2 (N+1),C (qm^j)*E^j:=by
       refine Finset.sum_bij (fun j _=>j+1) ?_ ?_ ?_ ?_
       . intro j hj;simp only[mem_Icc] at hj ⊢;omega
       . intro j₁ _ j₂ _ h;omega
       . intro k hk;simp only[mem_Icc] at hk;exact ⟨k - 1,mem_Icc.mpr (by omega),by omega⟩
       . intro j _
         rw[Yn,Yn,Y5];ring
     rw[qW]
     cases N with
     | zero =>
       simp only[show Icc 1 0=∅ by decide,show Icc 2 1=∅ by decide,Finset.sum_empty,
         sub_zero]
       have : qm=0:=by simpa using qT
       simp[this]
     | succ M =>
       have h1 : ∑ j∈Icc 1 (M+1),C (qm^j)*E^j =
           C qm*E+∑ j∈Icc 2 (M+1),C (qm^j)*E^j:=by
         have : Icc 1 (M+1)=insert 1 (Icc 2 (M+1)):=by
           ext j;simp only[mem_Icc,mem_insert];omega
         rw[this,Finset.sum_insert (by simp)]
         simp
       have h2 : ∑ j∈Icc 2 (M+2),C (qm^j)*E^j =
           (∑ j∈Icc 2 (M+1),C (qm^j)*E^j)+C (qm^(M+2))*E^(M+2):=by
         have : Icc 2 (M+2)=insert (M+2) (Icc 2 (M+1)):=by
           ext j;simp only[mem_Icc,mem_insert];omega
         rw[this,Finset.sum_insert (by simp),add_comm]
       rw[h1,h2,qT,Ya,Yg,Yl];ring
   have qX : derivative QN fm*fm.invOfUnit 1=-qg+qi:=by
     have qY:=Y3 (derivative QN) qQ
     rw[Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul,Yf,Yl,
       Derivation.leibniz,smul_eq_mul,smul_eq_mul] at qY
     have qZ : derivative QN qe=-C qm*exp QN:=by
       simp[qe,Derivation.leibniz,_dG,derivative_C];ring
     have z43 : derivative QN qf=C qm*evalNegHom (exp QN):=by
       simp[qf,Derivation.leibniz,_aN,derivative_C];ring
     rw[qZ,z43] at qY;have z44:=qV (exp QN);have z45:=qV (evalNegHom (exp QN))
     have z54 : C (cm^2)*derivative QN fm=(qe*qf)*(-qg+qi):=by
       calc
         C (cm^2)*derivative QN fm
             = qe*(C qm*evalNegHom (exp QN))+qf*-(C qm*exp QN):=by
               linear_combination qY
         _=qe*(qf*qi)+qf*-(qe*qg):=by
               rw[<- z44,<- z45]
         _=(qe*qf)*(-qg+qi):=by ring
     rw[<- qQ] at z54
     have z61 : C (cmInv^2)*C (cm^2)=(1 : ZW QN):=by
       rw[<- Y5,<- mul_pow,Yk cmInv cm,hcmInv,one_pow,Yb]
     have z55 : derivative QN fm=fm*(-qg+qi):=by
       have h:=Y3 (fun p=>C (cmInv^2)*p) z54
       rw[<- Yj,z61,Yi,<- Yj,<- Yj,z61,Yi] at h;exact h
     have z56 : fm*fm.invOfUnit 1=1 :=
       mul_invOfUnit _ _ (by simpa using z5 m hm)
     calc
       derivative QN fm*fm.invOfUnit 1
           = (fm*(-qg+qi))*fm.invOfUnit 1:=by rw[z55]
       _=(fm*fm.invOfUnit 1)*(-qg+qi):=by ring
       _=-qg+qi:=by rw[z56,Yi]
   rw[qX,Y6,Y9,neg_add,neg_neg]
   have z34 : derivative QN qg =
       ∑ j∈Icc 1 N,C ((j : QN)*qm^j)*(exp QN)^j:=by
     simp only[qg,Yc];apply sum_congr rfl;intro j hj;have hj1 : 1≤ j:=(mem_Icc.mp hj).1
     rw[Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul,Yf,Yl,
       derivative_pow,_dG,Yj,<- Yn,Nat.sub_add_cancel hj1,
       Y5,Ye]
     ring
   have z35 : -derivative QN qi =
       ∑ j∈Icc 1 N,C ((j : QN)*qm^j)*(evalNegHom (exp QN))^j:=by
     simp only[qi,Yc];rw[<- Finset.sum_neg_distrib];apply sum_congr rfl;intro j hj;have hj1 : 1≤ j:=(mem_Icc.mp hj).1
     rw[Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul,Yf,Yl,
       derivative_pow,_aN,Y5,Ye]
     have z62 : (evalNegHom (exp QN))^(j - 1)*evalNegHom (exp QN) =
         (evalNegHom (exp QN))^j:=by
       rw[<- Yn,Nat.sub_add_cancel hj1]
     linear_combination (C (qm^j)*(j : ZW QN))*z62
   rw[z34,z35,<- Finset.sum_add_distrib];apply sum_congr rfl;intro j _
   rw[show qm^j=π (X^(m*j)) by simp[qm,pow_mul]]
   ring
 rw[sub_eq_add_neg,<- Finset.sum_neg_distrib,ZR rfl qI]
 have z46 : 2*π (macMahon 1) =
     ∑ m∈Icc 1 N,∑ j∈Icc 1 N,2*(j : QN)*π (X^(m*j)):=by
   have z47 : π (macMahon 1) =
       ∑ m∈Icc 1 N,∑ j∈Icc 1 N,(j : QN)*π (X^(m*j)):=by
     have z63 : ∀ f : ZW ℚ,
         (∑ m∈Icc 1 N,∑ j∈Icc 1 N,(j : QN)*π (X^(m*j))) =
           π (∑ m∈Icc 1 N,∑ j∈Icc 1 N,C (j : ℚ)*X^(m*j)):=by
       intro _;simp only[Yc,Y5,Ye]
     rw[z63 0];apply qb;intro d hd;rw[_cr,Yc];simp only[Yc,coeff_C_mul,coeff_X_pow]
     cases d with
     | zero =>
       simp only[Nat.divisors_zero,Finset.sum_empty];symm;apply ZS;intro m hm;apply ZS;intro j hj;have hm1:=(mem_Icc.mp hm).1;have hj1:=(mem_Icc.mp hj).1
       rw[if_neg (by nlinarith),Yf]
     | succ d =>
       have z57 :
           ∑ m∈Icc 1 N,∑ j∈Icc 1 N,(j : ℚ)*(if d+1=m*j then 1 else 0) =
             ∑ j∈(d+1).divisors,(j : ℚ):=by
         rw[Finset.sum_comm]
         have hinner : ∀ j∈Icc 1 N,
             (∑ m∈Icc 1 N,(j : ℚ)*(if d+1=m*j then 1 else 0)) =
               if j ∣ (d+1) then (j : ℚ) else 0:=by
           intro j hj;have hj1:=(mem_Icc.mp hj).1
           by_cases hdvd : j ∣ (d+1)
           . rw[if_pos hdvd]
             have hq_mem : (d+1) / j∈Icc 1 N:=by
               rw[mem_Icc]
               refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega),
                Y4 (Nat.div_le_self _ _) hd⟩
             rw[Finset.sum_eq_single ((d+1) / j)]
             . rw[Nat.div_mul_cancel hdvd,if_pos rfl,Yh]
             . intro m _ hne
               rw[if_neg,Yf];intro heq;apply hne
               exact (Nat.div_eq_of_eq_mul_left (by omega) heq).symm
             . intro z65;exact absurd hq_mem z65
           . rw[if_neg hdvd]
             apply ZS;intro m _;rw[if_neg,Yf];intro heq
             exact hdvd ⟨m,by rw[Yk];exact heq⟩
         rw[ZR rfl hinner,<- Finset.sum_filter];congr 1;ext j;simp only[mem_filter,mem_Icc,Nat.mem_divisors];constructor
         . rintro ⟨⟨h1,h2⟩,z64⟩;exact ⟨z64,by omega⟩
         . rintro ⟨z64,_⟩
           exact ⟨⟨Nat.pos_of_dvd_of_pos z64 (by omega),
             Y4 (Nat.le_of_dvd (by omega) z64) hd⟩,z64⟩
       exact z57.symm
   rw[z47,Finset.mul_sum];apply sum_congr rfl;intro m _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;ring
 rw[z46,Yc,<- Finset.sum_neg_distrib,<- Finset.sum_add_distrib];ext r;simp only[Yc,coeff_map,qn,coeff_mk]
 have z48 :
     (∑ m∈Icc 1 N,coeff r
       (-(∑ j∈Icc 1 N,C (2*(j : QN)*π (X^(m*j)))) +
         ∑ j∈Icc 1 N,C ((j : QN)*π (X^(m*j))) *
           ((exp QN)^j+(evalNegHom (exp QN))^j))) =
     ∑ m∈Icc 1 N,∑ j∈Icc 1 N,
       (j : QN)*π (X^(m*j)) *
         (coeff r ((exp QN)^j+(evalNegHom (exp QN))^j) - if r=0 then 2 else 0):=by
   apply sum_congr rfl;intro m _;rw[Y6,Y9,Yc,Yc]
   by_cases hr : r=0
   . subst hr
     simp only[coeff_C,↓reduceIte,coeff_C_mul];rw[<- Finset.sum_neg_distrib,<- Finset.sum_add_distrib];apply sum_congr rfl;intro j _;ring
   . simp only[coeff_C,hr,↓reduceIte,Finset.sum_const_zero,neg_zero,Ym,sub_zero,coeff_C_mul]
 rw[z48]
 have z2 : ∀ j : ℕ,
     coeff r ((exp QN)^j+(evalNegHom (exp QN))^j) - (if r=0 then 2 else 0) =
       if Even r/\2≤ r then
         Y1 ℚ QN (2 / (r.factorial : ℚ))*(j : QN)^r
       else 0:=by
   intro j
   have z3 : ∀ (a : QN) (f : ZW QN) (n : ℕ),
       coeff n (rescale a f)=a^n*coeff n f :=
     fun a f n=>PowerSeries.coeff_rescale f a n
   have z13 : ∀ n : ℕ,
       coeff n (exp QN)=Y1 ℚ QN ((n.factorial : ℚ)⁻¹) :=
     fun n=>by rw[PowerSeries.coeff_exp (A:=QN) n,one_div]
   have z27 : ∀ (a : QN) (n : ℕ),(-a)^n=(-1 : QN)^n*a^n :=
     fun a n=>neg_pow a n
   have he1 : (exp QN)^j=rescale (j : QN) (exp QN):=by
     simpa using exp_pow_eq_rescale_exp (A:=QN) j
   have he2 : (evalNegHom (exp QN))^j=rescale (-(j : QN)) (exp QN):=by
     rw[<- Y7,he1];ext s
     change coeff s (rescale (-1 : QN) (rescale (j : QN) (exp QN))) =
       coeff s (rescale (-(j : QN)) (exp QN))
     rw[z3,z3,z3,z27];ring
   rw[Y6,he1,he2,z3,z3,z13]
   by_cases hr0 : r=0
   . subst hr0;simp;ring
   . simp only[hr0,↓reduceIte,sub_zero]
     rcases Nat.even_or_odd r with hev | hodd
     . have hr2 : 2≤ r:=by
         rcases hev with ⟨t,rfl⟩;omega
       have z36 : (-(j : QN))^r=(j : QN)^r:=hev.neg_pow (j : QN);rw[if_pos ⟨hev,hr2⟩,z36,RingHom.algebraMap_toAlgebra];have z64 : (2 / (r.factorial : ℚ))=(2 : ℚ)*(r.factorial : ℚ)⁻¹:=div_eq_mul_inv _ _;simp only[RingHom.comp_apply,z64,Y5,Yd];ring
     . have z65 : ¬ (Even r/\2≤ r):=fun h=>(Nat.not_even_iff_odd.mpr hodd) h.1
       have z28 : (-(j : QN))^r=-((j : QN)^r):=hodd.neg_pow (j : QN);rw[if_neg z65,z28];ring
 simp_rw[z2]
 split_ifs with hr
 . rw[Y5,show π (C (2 / (r.factorial : ℚ)))=Y1 ℚ QN (2 / (r.factorial : ℚ)) from rfl]
   have z37 :
       (∑ m∈Icc 1 N,∑ j∈Icc 1 N,
         (j : QN)*π (X^(m*j))*(Y1 ℚ QN (2 / (r.factorial : ℚ))*(j : QN)^r)) =
       Y1 ℚ QN (2 / (r.factorial : ℚ)) *
         π (∑ m∈Icc 1 N,∑ j∈Icc 1 N,C ((j : ℚ)^(r+1))*X^(m*j)):=by
     rw[Yc,Finset.mul_sum];apply sum_congr rfl;intro m _;rw[Yc,Finset.mul_sum];apply sum_congr rfl;intro j _
     rw[Y5,Y7 C,Y7,Y7,show π (C (j : ℚ))=(j : QN) by simp,Yn]
     ring
   rw[z37];congr 1;apply qb;intro d hd;rw[_hq,coeff_mk,Yc];simp only[Yc,coeff_C_mul,coeff_X_pow]
   cases d with
   | zero =>
     simp only[Nat.divisors_zero,Finset.sum_empty];apply ZS;intro m hm;apply ZS;intro j hj;have hm1:=(mem_Icc.mp hm).1;have hj1:=(mem_Icc.mp hj).1
     rw[if_neg (by nlinarith),Yf]
   | succ d =>
     rw[Finset.sum_comm]
     have hinner : ∀ j∈Icc 1 N,
         (∑ m∈Icc 1 N,(j : ℚ)^(r+1)*(if d+1=m*j then 1 else 0)) =
           if j ∣ (d+1) then (j : ℚ)^(r+1) else 0:=by
       intro j hj;have hj1:=(mem_Icc.mp hj).1
       by_cases hdvd : j ∣ (d+1)
       . rw[if_pos hdvd]
         have hq_mem : (d+1) / j∈Icc 1 N:=by
           rw[mem_Icc]
           refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega),
             Y4 (Nat.div_le_self _ _) hd⟩
         rw[Finset.sum_eq_single ((d+1) / j)]
         . rw[Nat.div_mul_cancel hdvd,if_pos rfl,Yh]
         . intro m _ hne
           rw[if_neg,Yf];intro heq;apply hne
           exact (Nat.div_eq_of_eq_mul_left (by omega) heq).symm
         . intro z65;exact absurd hq_mem z65
       . rw[if_neg hdvd]
         apply ZS;intro m _;rw[if_neg,Yf];intro heq
         exact hdvd ⟨m,by rw[Yk];exact heq⟩
     rw[ZR rfl hinner,<- Finset.sum_filter];congr 1;ext j;simp only[mem_filter,mem_Icc,Nat.mem_divisors];constructor
     . rintro ⟨⟨h1,h2⟩,z64⟩;exact ⟨z64,by omega⟩
     . rintro ⟨z64,_⟩
       exact ⟨⟨Nat.pos_of_dvd_of_pos z64 (by omega),
         Y4 (Nat.le_of_dvd (by omega) z64) hd⟩,z64⟩
 . simp
lemma _bG :
  X^2*Z7 (exp (ZW ℚ) - 1) TXq +
    C (C (1 / 12 : ℚ))*X^2*(exp (ZW ℚ) - 1)^2 =
    (exp (ZW ℚ) - 1)^2*(X^2*Pq+1):=by
 have z0 : Za (exp (ZW ℚ) - 1) :=
  Z0 (by simp)
 have qa : Z7 (exp (ZW ℚ) - 1) TXq =
    exp (ZW ℚ)+(exp (ZW ℚ) - 1)^2 *
     Z7 (exp (ZW ℚ) - 1) _go:=by
  have z1 : TXq=1+X+X^2*_go:=by
    simp[TXq,TXG,_go]
  rw[z1,PowerSeries.subst_add z0,PowerSeries.subst_add z0,
    PowerSeries.subst_mul z0,PowerSeries.subst_pow z0,
    show Z7 (exp (ZW ℚ) - 1) (1 : ZW (ZW ℚ))=1 by
     rw[show (1 : ZW (ZW ℚ))=C 1 from (Yb C).symm,
      PowerSeries.subst_C];rfl,
    PowerSeries.subst_X z0,add_sub_cancel]
 rw[qa,mul_add,_aL]
 suffices hinner :
    (bernoulliPowerSeries (ZW ℚ) - X*derivative (ZW ℚ) (bernoulliPowerSeries (ZW ℚ))) +
     X^2*Z7 (exp (ZW ℚ) - 1) _go +
     C (C (1 / 12 : ℚ))*X^2 =
    X^2*Pq+1 by
  linear_combination (exp (ZW ℚ) - 1)^2*hinner
 rw[_cQ];ext k : 1
 rw[Y6,Y6,Y6,_aB,coeff_X_pow_mul',
  coeff_X_pow_mul',Yk (C (C (1 / 12 : ℚ))),coeff_X_pow_mul',coeff_one]
 change C ((1 - (k : ℚ))*bernoulli k / (k.factorial : ℚ))+_+_=_
 match k with
 | 0=>simp
 | 1=>simp
 | 2 =>
  simp only[le_refl,↓reduceIte,Nat.sub_self,coeff_mk,show ¬ (2≤ (0 : ℕ)) by omega,
    and_false,Yl,coeff_C,OfNat.ofNat_ne_zero]
  rw[<- Y6,show ((1 - ((2 : ℕ) : ℚ))*bernoulli 2 / ((2 : ℕ).factorial : ℚ)+1 / 12)=0 by
    norm_num [Nat.factorial]]
  simp[Pq]
 | 3 =>
  simp only[show (2 : ℕ)≤ 3 by omega,↓reduceIte,show (3 : ℕ) - 2=1 by omega,coeff_mk,
    show ¬ (2≤ (1 : ℕ)) by omega,and_false,Yl,coeff_C,show (1 : ℕ)≠0 by omega,
    OfNat.ofNat_ne_zero]
  have h3 : bernoulli 3=0:=bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp[h3,Pq]
 | k+4 =>
  simp only[show (2 : ℕ)≤ k+4 by omega,↓reduceIte,show k+4 - 2=k+2 by omega,
    coeff_mk,coeff_C,show k+2≠0 by omega,Yl,show k+4≠0 by omega,Pq,
    show (2 : ℕ)≤ k+2 by omega,and_true]
  rcases Nat.even_or_odd (k+2) with hev | hodd
  . rw[if_pos hev,if_pos hev]
    have z4 : k+2+2 - 1=k+3:=by omega
    have qb : k+2+2=k+4:=by omega
    have qe : k+2+1=k+3:=by omega
    obtain ⟨m,hm⟩:=hev
    have qf : 2≤ m+1:=by omega
    have qg : bernoulli (k+4)≠0:=by
     rw[show k+4=2*(m+1) by omega]
     exact _hr qf
    rw[_g8,qb,z4,qe,mul_sub,Yh,<- Yj,<- Y5]
    have z2 :
      (-(k+3 : ℚ)*bernoulli (k+4) / ((k+4).factorial : ℚ)) *
       (2*((k+4 : ℕ) : ℚ) / bernoulli (k+4)) =
      -(2 / ((k+2).factorial : ℚ)):=by
     have hf : ((k+4).factorial : ℚ)=((k+4 : ℕ) : ℚ)*((k+3 : ℕ) : ℚ)*((k+2).factorial : ℚ):=by
      rw[Nat.factorial_succ (k+3),Nat.factorial_succ (k+2)];push_cast;ring
     have qi : ((k+2).factorial : ℚ)≠0:=by positivity
     have h3 : ((k+3 : ℕ) : ℚ)≠0:=by positivity
     have h4 : ((k+4 : ℕ) : ℚ)≠0:=by positivity
     rw[hf];push_cast at h3 h4 ⊢
     field_simp
    rw[show -(↑(k+2)+1 : ℚ)=-(↑k+3 : ℚ) by push_cast;ring]
    rw[show (-(↑k+3 : ℚ)*bernoulli (k+4)) / ((k+4).factorial : ℚ) *
      (2*((k+4 : ℕ) : ℚ) / bernoulli (k+4))=-(2 / ((k+2).factorial : ℚ)) from z2,
     show C (-(2 / ((k+2).factorial : ℚ)))*moment (k+3) =
      -(C (2 / ((k+2).factorial : ℚ))*moment (k+3)) by rw[Y9,neg_mul],
     sub_neg_eq_add]
    congr 2;push_cast;ring
  . have qj : ¬ Even (k+2):=Nat.not_even_iff_odd.mpr hodd
    rw[if_neg qj,if_neg qj]
    have z3 : Odd (k+4):=by
     obtain ⟨m,hm⟩:=hodd
     exact ⟨m+1,by omega⟩
    have qk : bernoulli (k+4)=0:=bernoulli_eq_zero_of_odd z3 (by omega)
    simp[qk]
end ExpAndMacMahon
section WeierstrassODE
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups Complex Filter
open scoped Topology Nat
def _e0 (f : ℂ→ℂ) : ZW ℂ :=
 Z9 fun n=>iteratedDeriv n f 0 / (n.factorial : ℂ)
private lemma _hw : _e0 (fun _=>(0 : ℂ))=0:=by
 ext n;simp[_e0]
private lemma _hx (c : ℂ) : _e0 (fun _=>c)=C c:=by
 ext n
 cases n with
 | zero=>simp[_e0]
 | succ n=>simp[_e0,iteratedDeriv_const]
private lemma _hy : _e0 (fun z : ℂ=>z)=X:=by
 ext n
 match n with
 | 0=>simp[_e0]
 | 1=>simp[_e0,coeff_X]
 | n+2 =>
  rw[_e0,coeff_mk,coeff_X,if_neg (by omega)]
  have h2 : iteratedDeriv (n+2) (fun z : ℂ=>z) 0=0:=by
   rw[show (fun z : ℂ=>z)=(id : ℂ→ℂ) from rfl,iteratedDeriv_succ',
    show deriv (id : ℂ→ℂ)=fun _=>(1 : ℂ) by ext;simp,
    iteratedDeriv_const,if_neg (by omega)]
  simp[h2]
private lemma _hz {f g : ℂ→ℂ} (h : f =ᶠ[𝓝 0] g) :
  _e0 f=_e0 g:=by
 ext n;simp only[_e0,coeff_mk];rw[h.iteratedDeriv_eq]
private lemma _h0 {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
  _e0 (fun z=>f z+g z)=_e0 f+_e0 g:=by
 ext n;simp only[_e0,coeff_mk,Y6];rw[iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]
private lemma _h1 {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
  _e0 (fun z=>f z - g z)=_e0 f - _e0 g:=by
 ext n;simp only[_e0,coeff_mk,Y8];rw[iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_div]
private lemma _h2 {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
  _e0 (fun z=>f z*g z)=_e0 f*_e0 g:=by
 ext n;simp only[_e0,coeff_mk,coeff_mul]
 rw[iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply sum_congr rfl;intro k hk;have qa : k≤ n:=Nat.lt_succ_iff.mp (mem_range.mp hk);have qb:=Nat.choose_mul_factorial_mul_factorial qa
 have z1 : ((n.choose k : ℕ) : ℂ)*((k.factorial : ℕ) : ℂ)*(((n - k).factorial : ℕ) : ℂ) =
   ((n.factorial : ℕ) : ℂ):=by exact_mod_cast qb
 have qe : ((k.factorial : ℕ) : ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k);have z2 : (((n - k).factorial : ℕ) : ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k));have qf : ((n.factorial : ℕ) : ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n);have z0 : ((n.choose k : ℕ) : ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos qa).ne';rw[<- z1]
 field_simp
private lemma _h3 {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
  _e0 (fun z=>f z^k)=(_e0 f)^k:=by
 induction k with
 | zero=>simpa using _hx 1
 | succ k ih =>
  simp_rw[Yn]
  rw[_h2 (by fun_prop) hf,ih]
def _d5 (τ : ℍ) : PeriodPair where
 ω₁:=(τ : ℂ)
 ω₂:=1
 indep:=by
  rw[Fintype.linearIndependent_iff];intro g hg
  have z0 : (g 0 : ℂ)*(τ : ℂ)+(g 1 : ℂ)*1=0:=by
   simpa[Fin.sum_univ_two,Complex.real_smul] using hg
  have qa:=Y3 Complex.im z0
  simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
   Complex.one_re,Complex.one_im,Yf,Yg,Yl,
   Complex.zero_im] at qa
  have qb : g 0=0:=(mul_eq_zero.mp qa).resolve_right τ.im_pos.ne';have qe:=Y3 Complex.re z0
  simp only[qb,Complex.ofReal_zero,Yg,Ym,Yh,
   Complex.ofReal_re,Complex.zero_re] at qe
  intro i;fin_cases i <;> assumption
private lemma _h4 (τ : ℍ) {k : ℕ} (hk : 3≤ k) (hev : Even k) :
  (_d5 τ).G k =
   -(bernoulli k : ℂ)*(2*Real.pi*Complex.I)^k / (k.factorial : ℂ) *
    ModularForm.E hk τ:=by
 let L:=_d5 τ
 let e : L.lattice ≃ (Fin 2→ℤ) :=
  L.latticeEquivProd.toEquiv.trans (finTwoArrowEquiv ℤ).symm
 have z0 : L.G k=tsum fun v : Fin 2→ℤ=>eisSummand k v τ:=by
  rw[PeriodPair.G,<- e.symm.tsum_eq];apply tsum_congr;intro v
  have hv : (e.symm v).1=(v 0 : ℂ)*(τ : ℂ)+(v 1 : ℂ):=by
   change (L.latticeEquivProd.symm (v 0,v 1)).1=_;rw[L.latticeEquiv_symm_apply];simp[L,_d5]
  rw[hv,eisSummand,zpow_neg,zpow_natCast]
 rw[z0,tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ]
 have hE : ModularForm.E hk τ=(1 / 2 : ℂ)*eisensteinSeries (N:=1) 0 k τ:=by
  change (1 / 2 : ℂ) • eisensteinSeriesSIF (N:=1) 0 k τ=_;rw[eisensteinSeriesSIF_apply 0 k τ,smul_eq_mul]
 obtain ⟨m,hm⟩:=hev
 have z4 : k=2*m:=by omega
 have qa : m≠0:=by omega
 have z2:=riemannZeta_two_mul_nat qa
 have z1 : 2*riemannZeta k =
   -(bernoulli k : ℂ)*(2*Real.pi*Complex.I)^k / (k.factorial : ℂ):=by
  rw[z4,Nat.cast_mul,Nat.cast_ofNat,z2]
  have hI : (2*Real.pi*Complex.I)^(2*m) =
    (-1 : ℂ)^m*(2*Real.pi)^(2*m):=by
   rw[mul_pow,pow_mul Complex.I,Complex.I_sq];ring
  rw[hI,Yn (-1 : ℂ) m]
  have z3 : (2 : ℂ)^(2*m)=2*(2 : ℂ)^(2*m - 1):=by
   rw[<- pow_succ',Nat.sub_add_cancel (by omega)]
  rw[mul_pow (2 : ℂ) (Real.pi : ℂ),z3];ring
 rw[hE];linear_combination (1 / 2 : ℂ)*eisensteinSeries (N:=1) 0 k τ*z1
def _fU (τ : ℍ) : DirectSum ℤ (ModularForm 𝒮ℒ) →+* ℂ :=
 DirectSum.toSemiring
  (fun _ =>
   { toFun:=fun f=>f τ
     map_zero':=rfl
     map_add':=fun _ _=>rfl })
  rfl
  (fun {_ _} _ _=>rfl)
lemma _fq (τ : ℍ) (k : ℤ) (f : ModularForm 𝒮ℒ k) :
  _fU τ (DirectSum.of (ModularForm 𝒮ℒ) k f)=f τ :=
 DirectSum.toSemiring_of _ _ _ _ _
def _g7 (k : ℕ) (hk : 3≤ k) : DirectSum ℤ (ModularForm 𝒮ℒ) :=
 DirectSum.of (ModularForm 𝒮ℒ) k (ModularForm.E hk)
def _g9 : ZW (DirectSum ℤ (ModularForm 𝒮ℒ)) :=
 Z9 fun k =>
  if h : Even k/\2≤ k then
   (-(k+1 : ℂ)*(bernoulli (k+2) : ℂ) / ((k+2).factorial : ℂ)) •
    _g7 (k+2) (by omega)
  else 0
def _f7 (S : ZW (DirectSum ℤ (ModularForm 𝒮ℒ))) : Prop :=
 ∀ (m : ℕ) (k : ℤ),k≠(m : ℤ)->(coeff m S) k=0
private lemma _h5 : _f7 1:=by
 intro m k hk;rw[coeff_one];split_ifs with hm
 . subst hm
   change (DirectSum.of (ModularForm 𝒮ℒ) 0 1) k=0;rw[DirectSum.of_eq_of_ne];omega
 . simp
private lemma _h6 {S T} (hS : _f7 S) (hT : _f7 T) : _f7 (S+T):=by
 intro m k hk;simp[hS m k hk,hT m k hk]
private lemma _h7 {S T} (hS : _f7 S) (hT : _f7 T) : _f7 (S - T):=by
 intro m k hk;simp[hS m k hk,hT m k hk]
private lemma _h8 (k : ℕ) :
  ∃ a : ModularForm 𝒮ℒ 0,
   (k : DirectSum ℤ (ModularForm 𝒮ℒ))=DirectSum.of (ModularForm 𝒮ℒ) 0 a:=by
 have h1 : (1 : DirectSum ℤ (ModularForm 𝒮ℒ))=DirectSum.of (ModularForm 𝒮ℒ) 0 1:=rfl
 induction k with
 | zero=>exact ⟨0,by simp⟩
 | succ k ih =>
  obtain ⟨a,ha⟩:=ih
  exact ⟨a+1,by rw[Nat.cast_succ,ha,h1,<- Y6]⟩
private lemma _h9 (n : ℕ) [n.AtLeastTwo] : _f7 (ofNat(n)):=by
 intro m k hk
 rw[show (ofNat(n) : ZW (DirectSum ℤ (ModularForm 𝒮ℒ)))=C (ofNat(n)) from
   (Yd C n).symm,coeff_C]
 split_ifs with hm
 . subst hm
   obtain ⟨a,ha⟩:=_h8 n;change (n : DirectSum ℤ (ModularForm 𝒮ℒ)) k=0;rw[ha,DirectSum.of_eq_of_ne];omega
 . simp
private lemma _hA {S T} (hS : _f7 S) (hT : _f7 T) : _f7 (S*T):=by
 intro m k hk;rw[coeff_mul,DFinsupp.finsetSum_apply];apply sum_eq_zero;intro p hp;have he:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 have h1 : coeff p.1 S=DirectSum.of (ModularForm 𝒮ℒ) (p.1 : ℤ) ((coeff p.1 S) (p.1 : ℤ)):=by
  ext j : 1
  by_cases hj : j=(p.1 : ℤ)
  . subst hj;simp
  . rw[hS p.1 j hj,DirectSum.of_eq_of_ne _ _ _ hj]
 have h2 : coeff p.2 T=DirectSum.of (ModularForm 𝒮ℒ) (p.2 : ℤ) ((coeff p.2 T) (p.2 : ℤ)):=by
  ext j : 1
  by_cases hj : j=(p.2 : ℤ)
  . subst hj;simp
  . rw[hT p.2 j hj,DirectSum.of_eq_of_ne _ _ _ hj]
 rw[h1,h2,DirectSum.of_mul_of]
 have qa : k≠(p.1 : ℤ)+(p.2 : ℤ):=by omega
 rw[DirectSum.of_eq_of_ne _ _ _ qa]
private lemma _hB {S} (hS : _f7 S) (n : ℕ) : _f7 (S^n):=by
 induction n with
 | zero=>simpa using _h5
 | succ n ih=>rw[Yn];exact _hA ih hS
private lemma _hC : _f7 (X^2*_g9):=by
 intro m k hk;rw[coeff_X_pow_mul'];split_ifs with hm
 . simp only[_g9,coeff_mk]
   split_ifs with hev
   . rw[_g7,<- DirectSum.of_smul,DirectSum.of_eq_of_ne]
     omega
   . simp
 . simp
private lemma _hD :
   _f7 (X^3*derivative (DirectSum ℤ (ModularForm 𝒮ℒ)) _g9):=by
 intro m k hk;rw[coeff_X_pow_mul'];split_ifs with hm
 . rw[coeff_derivative]
   simp only[_g9,coeff_mk];split_ifs with hev
   . obtain ⟨a,ha⟩:=_h8 (m - 3+1)
     have z0 : (↑(m - 3)+1 : DirectSum ℤ (ModularForm 𝒮ℒ)) =
       ((m - 3+1 : ℕ) : DirectSum ℤ (ModularForm 𝒮ℒ)):=by push_cast;rfl
     rw[_g7,<- DirectSum.of_smul,z0,ha,DirectSum.of_mul_of,
      DirectSum.of_eq_of_ne]
     omega
   . simp
 . simp
private lemma _hE (w : ℕ) (F : ModularForm 𝒮ℒ w) (c : ℂ) :
   _f7 (C (c • DirectSum.of (ModularForm 𝒮ℒ) w F)*X^w):=by
 intro m k hk;rw[Yk,coeff_X_pow_mul'];split_ifs with hm
 . rw[coeff_C]
   split_ifs with hm0
   . rw[<- DirectSum.of_smul,DirectSum.of_eq_of_ne]
     omega
   . simp
 . simp
private lemma _hF :
   (X^3*derivative (DirectSum ℤ (ModularForm 𝒮ℒ)) _g9 - 2)^2 -
    4*(X^2*_g9+1)^3 +
    C ((1 / 12 : ℂ) • _g7 4 (by decide))*(X^6*_g9+X^4) -
    C ((1 / 216 : ℂ) • _g7 6 (by decide))*X^6=0:=by
 let R :=
   (X^3*derivative (DirectSum ℤ (ModularForm 𝒮ℒ)) _g9 - 2)^2 -
    4*(X^2*_g9+1)^3 +
    C ((1 / 12 : ℂ) • _g7 4 (by decide))*(X^6*_g9+X^4) -
    C ((1 / 216 : ℂ) • _g7 6 (by decide))*X^6
 have z8 : _f7 R:=by
   have h1:=_hB (_h7 _hD (_h9 2)) 2
   have h2:=_hA (_h9 4)
    (_hB (_h6 _hC _h5) 3)
   have qb : _f7 (C ((1 / 12 : ℂ) • _g7 4 (by decide))*X^4) :=
    _hE 4 (ModularForm.E (by decide)) (1 / 12)
   have h3 : _f7 (C ((1 / 12 : ℂ) • _g7 4 (by decide))*(X^6*_g9+X^4)):=by
    rw[show C ((1 / 12 : ℂ) • _g7 4 (by decide))*(X^6*_g9+X^4) =
       (C ((1 / 12 : ℂ) • _g7 4 (by decide))*X^4)*(X^2*_g9+1) by ring]
    exact _hA qb (_h6 _hC _h5)
   have h4 : _f7 (C ((1 / 216 : ℂ) • _g7 6 (by decide))*X^6) :=
    _hE 6 (ModularForm.E (by decide)) (1 / 216)
   exact _h7 (_h6 (_h7 h1 h2) h3) h4
 have z1 : ∀ τ : ℍ,Z8 (_fU τ) R=0:=by
   intro τ;let L:=_d5 τ
   let F : ℂ→ℂ:=fun z =>
    (L.derivWeierstrassPExcept 0 z*z^3 - 2)^2 -
      4*(L.weierstrassPExcept 0 z*z^2+1)^3 +
      L.g₂*(L.weierstrassPExcept 0 z*z^6+z^4) +
      L.g₃*z^6
   have z9 : F =ᶠ[𝓝 0] fun _=>(0 : ℂ):=by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    dsimp only[F]
    by_cases hz0 : z=0
    . subst hz0;norm_num
    . have qe : z ∉ L.lattice:=by
       intro hmem;exact hz ⟨hmem,hz0⟩
      have hp:=L.weierstrassPExcept_add ⟨0,L.lattice.zero_mem⟩ z;have qf:=L.derivWeierstrassPExcept_sub ⟨0,L.lattice.zero_mem⟩ z
      simp only[sub_zero,zero_pow (by decide : 2≠0),div_zero] at hp qf
      have qg:=L.derivWeierstrassP_sq z qe;rw[<- hp,<- qf] at qg;have qi:=Y3 (fun x=>x*z^6) qg
      field_simp[hz0] at qi
      linear_combination qi
   have qj : AnalyticAt ℂ (L.weierstrassPExcept 0) 0:=L.analyticAt_weierstrassPExcept 0;have qa : AnalyticAt ℂ (L.derivWeierstrassPExcept 0) 0:=L.analyticAt_derivWeierstrassPExcept 0;have qk : AnalyticAt ℂ (fun z : ℂ=>z) 0:=analyticAt_id
   have qn : _e0 F=0:=(_hz z9).trans _hw;let qo : ZW ℂ:=_e0 (L.weierstrassPExcept 0)
   have qq : _e0 (L.derivWeierstrassPExcept 0)=derivative ℂ qo:=by
    ext n;dsimp only[qo]
    rw[_e0,coeff_mk,coeff_derivative,_e0,coeff_mk,
      L.iteratedDeriv_derivWeierstrassPExcept_self 0,
      L.iteratedDeriv_weierstrassPExcept_self 0]
    simp only[Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,PeriodPair.sumInvPow_zero];have qr : ((n.factorial : ℕ) : ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have qs : (((n+1).factorial : ℕ) : ℂ)≠0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n+1))
    have qt : (((n+1).factorial : ℕ) : ℂ)=((n+1 : ℕ) : ℂ)*((n.factorial : ℕ) : ℂ):=by
      rw[Nat.factorial_succ];push_cast;ring
    have qu : (((n+2).factorial : ℕ) : ℂ)=((n+2 : ℕ) : ℂ)*(((n+1).factorial : ℕ) : ℂ):=by
      rw[Nat.factorial_succ];push_cast;ring
    rw[qu,qt];push_cast
    field_simp
   have z3 : _e0 F =
      (derivative ℂ qo*X^3 - 2)^2 -
       4*(qo*X^2+1)^3 +
       C L.g₂*(qo*X^6+X^4) +
       C L.g₃*X^6:=by
    have qv : AnalyticAt ℂ (fun z=>L.derivWeierstrassPExcept 0 z*z^3 - 2) 0:=by fun_prop
    have qw : AnalyticAt ℂ (fun z=>L.weierstrassPExcept 0 z*z^2+1) 0:=by fun_prop
    have qx : AnalyticAt ℂ (fun z=>L.weierstrassPExcept 0 z*z^6+z^4) 0:=by fun_prop
    dsimp only[F]
    rw[_h0 (by fun_prop) (by fun_prop),
      _h0 (by fun_prop) (by fun_prop),
      _h1 (by fun_prop) (by fun_prop),
      _h3 qv 2,_h1 (by fun_prop) analyticAt_const,
      _h2 qa (by fun_prop),_h3 qk 3,_hy,qq,
      _hx,
      _h2 analyticAt_const (by fun_prop),_hx,
      _h3 qw 3,_h0 (by fun_prop) analyticAt_const,
      _h2 qj (by fun_prop),_h3 qk 2,_hy,
      _hx,
      _h2 analyticAt_const qx,_hx,
      _h0 (by fun_prop) (by fun_prop),_h2 qj (by fun_prop),
      _h3 qk 6,_h3 qk 4,_hy,
      _h2 analyticAt_const (by fun_prop),_hx,
      _h3 qk 6,_hy]
    simp[qo,Yd]
   have z0 :
      (X^3*derivative ℂ qo - 2)^2 -
       4*(X^2*qo+1)^3 +
       C L.g₂*(X^6*qo+X^4) +
       C L.g₃*X^6=0:=by
    rw[<- qn,z3];ring
   let c : ℂ:=(2*Real.pi*Complex.I)⁻¹
   have z4 : (2*Real.pi*Complex.I : ℂ)≠0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
   have qy : c*(2*Real.pi*Complex.I)=1:=inv_mul_cancel₀ z4
   have qz : rescale c (X^2*qo)=X^2*Z8 (_fU τ) _g9:=by
    ext n;rw[coeff_rescale,coeff_X_pow_mul',coeff_X_pow_mul'];split_ifs with hn
    . dsimp only[qo]
      rw[_e0,coeff_mk,L.iteratedDeriv_weierstrassPExcept_self 0,
       PeriodPair.sumInvPow_zero,coeff_map,_g9,coeff_mk]
      match hnm : n - 2 with
      | 0 =>
       simp only[↓reduceIte,L.weierstrassPExcept_zero,zero_div,Yf,
         show ¬ (2≤ (0 : ℕ)) by omega,and_false,↓reduceDIte,Ya]
      | 1 =>
       simp only[one_ne_zero,↓reduceIte,
         show ¬ (2≤ (1 : ℕ)) by omega,and_false,↓reduceDIte,Ya]
       have q2 : L.G 3=0:=L.G_eq_zero_of_odd 3 (by decide)
       simp[q2]
      | m+2 =>
       simp only[Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,↓reduceIte,
         show 2≤ m+2 by omega,and_true]
       rcases Nat.even_or_odd (m+2) with hev | hodd
       . rw[dif_pos hev]
         have q5 : Even (m+2+2):=by
          obtain ⟨t,ht⟩:=hev;exact ⟨t+1,by omega⟩
         have q6 : 3≤ m+2+2:=by omega
         have hG:=_h4 τ q6 q5
         have q7 : n=m+2+2:=by omega
         rw[q7,hG]
         have q8 : (((m+2+1).factorial : ℕ) : ℂ) / (((m+2).factorial : ℕ) : ℂ) =
           ((m+2 : ℕ) : ℂ)+1:=by
          rw[Nat.factorial_succ];push_cast
          have q9 : (((m+2).factorial : ℕ) : ℂ)≠0 :=
           Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m+2))
          field_simp
         have qA : c^(m+2+2)*(2*Real.pi*Complex.I)^(m+2+2)=1:=by
          rw[<- mul_pow,qy,one_pow]
         rw[_g7,<- DirectSum.of_smul,_fq]
         change c^(m+2+2)*((((m+2+1).factorial : ℕ) : ℂ) *
           (-(bernoulli (m+2+2) : ℂ)*(2*Real.pi*Complex.I)^(m+2+2) /
            ((m+2+2).factorial : ℂ) *
            ModularForm.E q6 τ) / (((m+2).factorial : ℕ) : ℂ)) =
          (-(↑(m+2)+1)*(bernoulli (m+2+2) : ℂ) / ((m+2+2).factorial : ℂ)) *
           ModularForm.E (by omega : 3≤ m+2+2) τ
         have qB : ModularForm.E q6 τ=ModularForm.E (by omega : 3≤ m+2+2) τ:=rfl
         rw[qB]
         calc
          c^(m+2+2)*((((m+2+1).factorial : ℕ) : ℂ) *
            (-(bernoulli (m+2+2) : ℂ)*(2*Real.pi*Complex.I)^(m+2+2) /
             ((m+2+2).factorial : ℂ) *
             ModularForm.E (by omega : 3≤ m+2+2) τ) / (((m+2).factorial : ℕ) : ℂ))
            = (c^(m+2+2)*(2*Real.pi*Complex.I)^(m+2+2)) *
              ((((m+2+1).factorial : ℕ) : ℂ) / (((m+2).factorial : ℕ) : ℂ)) *
              (-(bernoulli (m+2+2) : ℂ) / ((m+2+2).factorial : ℂ) *
               ModularForm.E (by omega : 3≤ m+2+2) τ):=by ring
          _=1*(((m+2 : ℕ) : ℂ)+1) *
             (-(bernoulli (m+2+2) : ℂ) / ((m+2+2).factorial : ℂ) *
              ModularForm.E (by omega : 3≤ m+2+2) τ):=by rw[qA,q8]
          _=_:=by ring
       . have qC : ¬ Even (m+2):=Nat.not_even_iff_odd.mpr hodd
         rw[dif_neg qC,Ya]
         have qD : Odd (m+2+2):=by
          obtain ⟨t,ht⟩:=hodd;exact ⟨t+1,by omega⟩
         rw[L.G_eq_zero_of_odd _ qD];simp
    . simp
   have z5 : rescale c (X^3*derivative ℂ qo) =
      X^3*derivative ℂ (Z8 (_fU τ) _g9):=by
    have z2 : ∀ S : ZW ℂ,
       X*derivative ℂ (rescale c S)=rescale c (X*derivative ℂ S):=by
      intro S;ext n
      cases n with
      | zero=>simp
      | succ n =>
       simp only[coeff_succ_X_mul,coeff_derivative,coeff_rescale,Yn];ring
    have h1:=Y3 (fun S=>X*derivative ℂ S - 2*S) qz
    have qE : X*derivative ℂ (rescale c (X^2*qo)) - 2*rescale c (X^2*qo) =
       rescale c (X^3*derivative ℂ qo):=by
      rw[z2,show (2 : ZW ℂ)*rescale c (X^2*qo) =
         rescale c (2*(X^2*qo)) by rw[Y5 (rescale c) 2,Yd],<- Y8]
      congr 1;rw[Derivation.leibniz,derivative_pow,derivative_X,smul_eq_mul,smul_eq_mul];norm_num;ring
    have qF : X*derivative ℂ (X^2*Z8 (_fU τ) _g9) -
         2*(X^2*Z8 (_fU τ) _g9) =
       X^3*derivative ℂ (Z8 (_fU τ) _g9):=by
      rw[Derivation.leibniz,derivative_pow,derivative_X,smul_eq_mul,smul_eq_mul];norm_num;ring
    rw[<- qE,<- qF];exact h1
   have qG : L.g₂*c^4=(1 / 12 : ℂ)*ModularForm.E (k:=4) (by decide) τ:=by
    rw[PeriodPair.g₂,_h4 τ (by decide) ⟨2,rfl⟩]
    have qI : (2*Real.pi*Complex.I)^4*c^4=1:=by
      rw[<- mul_pow,Yk,qy,one_pow]
    have qJ : bernoulli 4=-1 / 30:=by decide +kernel
    rw[qJ]
    calc
      60*(-((-1 / 30 : ℚ) : ℂ)*(2*Real.pi*Complex.I)^4 / ((4 : ℕ).factorial : ℂ) *
         ModularForm.E (k:=4) (by decide) τ)*c^4
         = (60*(-((-1 / 30 : ℚ) : ℂ)) / ((4 : ℕ).factorial : ℂ)) *
           ((2*Real.pi*Complex.I)^4*c^4) *
           ModularForm.E (k:=4) (by decide) τ:=by ring
      _=(1 / 12 : ℂ)*ModularForm.E (k:=4) (by decide) τ:=by
          rw[qI];norm_num [Nat.factorial]
   have qK : L.g₃*c^6=-(1 / 216 : ℂ)*ModularForm.E (k:=6) (by decide) τ:=by
    rw[PeriodPair.g₃,_h4 τ (by decide) ⟨3,rfl⟩]
    have qM : (2*Real.pi*Complex.I)^6*c^6=1:=by
      rw[<- mul_pow,Yk,qy,one_pow]
    have qN : bernoulli 6=1 / 42:=by decide +kernel
    rw[qN]
    calc
      140*(-((1 / 42 : ℚ) : ℂ)*(2*Real.pi*Complex.I)^6 / ((6 : ℕ).factorial : ℂ) *
         ModularForm.E (k:=6) (by decide) τ)*c^6
         = (140*(-((1 / 42 : ℚ) : ℂ)) / ((6 : ℕ).factorial : ℂ)) *
           ((2*Real.pi*Complex.I)^6*c^6) *
           ModularForm.E (k:=6) (by decide) τ:=by ring
      _=-(1 / 216 : ℂ)*ModularForm.E (k:=6) (by decide) τ:=by
          rw[qM];norm_num [Nat.factorial]
   have qO : ∀ a : ℂ,rescale c (C a)=C a:=by
    intro a;ext n;cases n <;> simp[coeff_rescale,coeff_C]
   have z6:=Y3 (rescale c) z0
   have qP : rescale c (C L.g₂*X^4) =
      C ((1 / 12 : ℂ)*ModularForm.E (k:=4) (by decide) τ)*X^4:=by
    rw[Y5,Y7,qO,rescale_X,mul_pow,<- Y7,<- Yj,<- Y5,qG]
   have qQ : rescale c (C L.g₃*X^6) =
      C (-(1 / 216 : ℂ)*ModularForm.E (k:=6) (by decide) τ)*X^6:=by
    rw[Y5,Y7,qO,rescale_X,mul_pow,<- Y7,<- Yj,<- Y5,qK]
   have qR : Z8 (_fU τ) R =
      (X^3*derivative ℂ (Z8 (_fU τ) _g9) - 2)^2 -
       4*(X^2*Z8 (_fU τ) _g9+1)^3 +
       C ((1 / 12 : ℂ)*ModularForm.E (k:=4) (by decide) τ) *
         (X^6*Z8 (_fU τ) _g9+X^4) -
       C ((1 / 216 : ℂ)*ModularForm.E (k:=6) (by decide) τ)*X^6:=by
    simp only[R,Y8,Y6,Y5,Y7,Yb,Yd,map_X,map_C,
      _d1,_g7,<- DirectSum.of_smul,_fq]
    have qS : (((1 / 12 : ℂ) • ModularForm.E (k:=4) (by decide)) τ) =
       (1 / 12 : ℂ)*ModularForm.E (k:=4) (by decide) τ:=rfl
    have qT : (((1 / 216 : ℂ) • ModularForm.E (k:=6) (by decide)) τ) =
       (1 / 216 : ℂ)*ModularForm.E (k:=6) (by decide) τ:=rfl
    rw[qS,qT,Y5,Y5]
   rw[qR]
   have z7 :
      (X^3*derivative ℂ (Z8 (_fU τ) _g9) - 2)^2 -
       4*(X^2*Z8 (_fU τ) _g9+1)^3 +
       C ((1 / 12 : ℂ)*ModularForm.E (k:=4) (by decide) τ) *
         (X^6*Z8 (_fU τ) _g9+X^4) -
       C ((1 / 216 : ℂ)*ModularForm.E (k:=6) (by decide) τ)*X^6 =
      rescale c ((X^3*derivative ℂ qo - 2)^2 -
       4*(X^2*qo+1)^3 +
       C L.g₂*(X^6*qo+X^4) +
       C L.g₃*X^6):=by
    have qV : C L.g₂*(X^6*qo+X^4) =
       (C L.g₂*X^4)*(X^2*qo+1):=by ring
    rw[qV]
    simp only[Y8,Y6,Y5,Y7,Yb,Yd,
      z5,qz,qP,qQ]
    rw[Y9];ring
   rw[z7,z6,Ya]
 ext m : 1;change coeff m R=0;ext k : 1
 by_cases hk : k=(m : ℤ)
 . subst hk
   apply DFunLike.ext;intro τ;have qW:=Y3 (coeff m) (z1 τ);rw[coeff_map,Ya] at qW
   have qX : coeff m R=DirectSum.of (ModularForm 𝒮ℒ) (m : ℤ) ((coeff m R) (m : ℤ)):=by
    ext j : 1
    by_cases hj : j=(m : ℤ)
    . subst hj;simp
    . rw[z8 m j hj,DirectSum.of_eq_of_ne _ _ _ hj]
   rw[qX,_fq] at qW;exact qW
 . rw[z8 m k hk]
   rfl
lemma _cm :
  (X^3*derivative (ZW ℚ) Pq - 2)^2 =
    4*(X^2*Pq+1)^3 -
     C (C (1 / 12 : ℚ)*eisenstein 3 240)*(X^6*Pq+X^4) +
     C (C (1 / 216 : ℚ)*eisenstein 5 (-504))*X^6:=by
 let qa : DirectSum ℤ (ModularForm 𝒮ℒ) →+* ZW ℂ :=
  qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL
 let qb : ZW ℚ →+* ZW ℂ:=Z8 (Y1 ℚ ℂ)
 have z3 : ZO qb:=by
  intro f g hfg;ext n;have hn:=Y3 (coeff n) hfg;simp only[qb,coeff_map] at hn;exact Rat.cast_injective hn
 have z4 : ZO (Z8 qb):=by
  intro f g hfg;ext n : 1;have hn:=Y3 (coeff n) hfg;simp only[coeff_map] at hn;exact z3 hn
 have z6 : ∀ (k : ℕ) (hk : 3≤ k) (hev : Even k),
    qa (_g7 k hk)=qb (_g8 k):=by
  intro k hk hev;rw[_g7]
  change qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL
    (DirectSum.of (ModularForm 𝒮ℒ) k (ModularForm.E hk))=_
  rw[qExpansionRingHom_apply one_pos one_mem_strictPeriods_SL];ext m;dsimp only[qb]
  rw[E_qExpansion_coeff hk hev m,coeff_map,_g8,Y8,coeff_one,coeff_C_mul,
    _hq,coeff_mk]
  by_cases hm : m=0
  . simp[hm]
  . simp only[hm,↓reduceIte,zero_sub,Y9,Y5,map_div₀,Yd,
     Ye,Yc,Y7,ArithmeticFunction.sigma_apply,eq_ratCast]
    push_cast;ring
 have z0 : ∀ (c : ℂ) (k : ℤ) (F : ModularForm 𝒮ℒ k),
    qa (c • DirectSum.of (ModularForm 𝒮ℒ) k F)=C c*qa (DirectSum.of (ModularForm 𝒮ℒ) k F):=by
  intro c k F;rw[<- DirectSum.of_smul]
  change qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL (DirectSum.of _ k (c • F)) =
    C c*qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL (DirectSum.of _ k F)
  rw[qExpansionRingHom_apply,qExpansionRingHom_apply]
  have qe : qExpansion 1 (c • F : ModularForm 𝒮ℒ k)=c • qExpansion 1 F :=
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c F
  rw[qe,Algebra.smul_def];rfl
 have z5 : Z8 qa _g9=Z8 qb Pq:=by
  ext k : 1;rw[coeff_map,coeff_map,_g9,Pq,coeff_mk,coeff_mk];split_ifs with h
  . rw[_g7,z0,show DirectSum.of (ModularForm 𝒮ℒ) (↑(k+2)) (ModularForm.E (by omega)) =
      _g7 (k+2) (by omega) from rfl,
     z6 (k+2) (by omega) (by obtain ⟨t,ht⟩:=h.1;exact ⟨t+1,by omega⟩)]
    simp only[qb,Y5,map_C];congr 1;ext n;simp[coeff_C]
  . simp
 have z1 : qb (eisenstein 3 240)=qa (_g7 4 (by decide)):=by
  rw[z6 4 (by decide) ⟨2,rfl⟩]
  congr 1;ext m;rw[eisenstein,coeff_mk,_g8,Y8,coeff_one,coeff_C_mul,_hq,coeff_mk]
  have qf : bernoulli 4=-1 / 30:=by decide +kernel
  by_cases hm : m=0
  . simp[hm]
  . simp only[hm,↓reduceIte,qf]
    norm_num
 have z2 : qb (eisenstein 5 (-504))=qa (_g7 6 (by decide)):=by
  rw[z6 6 (by decide) ⟨3,rfl⟩]
  congr 1;ext m;rw[eisenstein,coeff_mk,_g8,Y8,coeff_one,coeff_C_mul,_hq,coeff_mk]
  have qg : bernoulli 6=1 / 42:=by decide +kernel
  by_cases hm : m=0
  . simp[hm]
  . simp only[hm,↓reduceIte,qg]
    norm_num
 have z7:=Y3 (Z8 qa) _hF
 simp only[Y8,Y6,Y5,Y7,Ya,Yb,Yd,map_X,map_C,
  _d1,z5] at z7
 have z8 : qa ((1 / 12 : ℂ) • _g7 4 (by decide)) =
    qb (C (1 / 12 : ℚ)*eisenstein 3 240):=by
  rw[_g7,z0,show DirectSum.of (ModularForm 𝒮ℒ) _ (ModularForm.E (by decide)) =
    _g7 4 (by decide) from rfl,<- z1,Y5]
  congr 1;ext n;simp[qb,coeff_C]
 have z9 : qa ((1 / 216 : ℂ) • _g7 6 (by decide)) =
    qb (C (1 / 216 : ℚ)*eisenstein 5 (-504)):=by
  rw[_g7,z0,show DirectSum.of (ModularForm 𝒮ℒ) _ (ModularForm.E (by decide)) =
    _g7 6 (by decide) from rfl,<- z2,Y5]
  congr 1;ext n;simp[qb,coeff_C]
 rw[z8,z9] at z7;apply z4;simp only[Y8,Y6,Y5,Y7,Yb,Yd,map_X,map_C,_d1];simp only[Y5] at z7
 exact sub_eq_zero.mp (by linear_combination z7)
end WeierstrassODE
section TateMatch
private lemma _hG {R : Type*} [Y2 R] {k : ℕ} {f g : ZW R}
  (h : X^k*f=X^k*g) : f=g:=by
 ext n;have hn:=Y3 (coeff (n+k)) h
 rw[coeff_X_pow_mul',coeff_X_pow_mul',if_pos (by omega),if_pos (by omega),
  Nat.add_sub_cancel] at hn
 exact hn
private lemma _hH {R : Type*} [Y2 R] [Algebra ℚ R] :
  Z7 (_gz R) (exp R)=1+X:=by
 have z4 : (1+X : ZW R)*(1+X : ZW R).invOfUnit 1=1 :=
  mul_invOfUnit _ _ (by simp)
 have z1 : Z7 (_gz R) (exp R)*(1+X : ZW R).invOfUnit 1=1:=by
  apply _cc
  . have z0 : constantCoeff (Z7 (_gz R) (exp R))=1:=by
     rw[<- coeff_zero_eq_constantCoeff,PowerSeries.coeff_subst' _dH];rw[finsum_eq_single _ 0]
     . simp
     . intro d hd
       obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd;rw[Yn,coeff_zero_eq_constantCoeff,Y5,_bZ,Yf,smul_zero]
    have z2 : constantCoeff ((1+X : ZW R).invOfUnit 1)=1:=by simp
    rw[Y5,z0,z2,Yh,Yb]
  . rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_subst _dH,
     _dG,derivative_one]
    have z3 : (1+X)*derivative R ((1+X : ZW R).invOfUnit 1) =
       -(1+X : ZW R).invOfUnit 1:=by
     have hd:=Y3 (derivative R) z4
     rw[Derivation.leibniz,Y6,derivative_one,derivative_X,Ym,
       smul_eq_mul,smul_eq_mul,Yh] at hd
     linear_combination hd
    have qa:=_dd (R:=R)
    have z5 : (1+X)*(Z7 (_gz R) (exp R) *
       derivative R ((1+X : ZW R).invOfUnit 1) +
       (1+X : ZW R).invOfUnit 1 *
        (Z7 (_gz R) (exp R)*derivative R (_gz R)))=0:=by
     linear_combination Z7 (_gz R) (exp R)*z3 +
       (Z7 (_gz R) (exp R)*(1+X : ZW R).invOfUnit 1)*qa
    have h0:=Y3 (fun p=>(1+X : ZW R).invOfUnit 1*p) z5
    rw[Yf,<- Yj,Yk ((1+X : ZW R).invOfUnit 1),z4,Yi] at h0;exact h0
 calc
  Z7 (_gz R) (exp R)
     = (Z7 (_gz R) (exp R)*(1+X : ZW R).invOfUnit 1)*(1+X):=by
       rw[Yj,Yk ((1+X : ZW R).invOfUnit 1),z4,Yh]
  _=1+X:=by rw[z1,Yi]
private lemma _hI {R : Type*} [Y2 R] [Algebra ℚ R] :
  Z7 (_gz R) (exp R - 1)=X:=by
 rw[PowerSeries.subst_sub _dH,_hH,
  <- Z4 _dH,Yb,add_sub_cancel_left]
private lemma _hJ :
  2*TYq+X*TXq=(1+X)*(X*derivative (ZW ℚ) TXq - 2*TXq):=by
 have hY : 2*_gq=(1+X)*derivative (ZW ℚ) _go - _go:=by
  have h:=Y3 (Z8 G.subtype) _eo;simp only[Y5,Y8,Y6,Yb,map_X,Yd,_d1] at h;exact h
 have qa : TXq=1+X+X^2*_go:=by simp[TXq,TXG,_go]
 have qb : TYq=-(1+X)^2+X^3*_gq:=by
  simp[TYq,_fW,_fV,_gq];ring
 have z0 : derivative (ZW ℚ) TXq =
   1+2*X*_go+X^2*derivative (ZW ℚ) _go:=by
  rw[qa]
  simp only[Y6,derivative_one,derivative_X,Derivation.leibniz,derivative_pow,
   smul_eq_mul,Nat.cast_ofNat,show (2 : ℕ) - 1=1 from rfl,Yo,Yh,Ym]
  ring
 rw[z0,qa,qb];linear_combination X^3*hY
private lemma _hK {R : Type*} [Y2 R]
  (X T TX TY P dP a4 a6 c12 c3 c216 : R)
  (hA : X^6*(2*TY+T*TX)^2=T^6*(X^3*dP - 2)^2)
  (hB : T^6*(X^2*P+1)^3=X^6*(TX+c12*T^2)^3)
  (hC : T^6*(X^6*P+X^4)=X^6*T^4*(TX+c12*T^2))
  (hode6 : T^6*(X^3*dP - 2)^2 =
   T^6*(4*(X^2*P+1)^3 - (4*a4+c12)*(X^6*P+X^4) +
    (-4*a6+c3*a4+c216)*X^6))
  (hCnum1 : 12*c12=1)
  (hscalar1 : 4*(3*c12^2) - c12=0)
  (hscalar2 : 4*c12^3 - c12^2+c216=0)
  (hscalar3 : 4*a4*c12=c3*a4) :
  X^6*(4*(TY^2+T*TX*TY - TX^3+a4*T^4*TX+a6*T^6))=0:=by
 linear_combination hA+hode6+4*hB - (4*a4+c12)*hC +
  X^6*TX^2*T^2*hCnum1+X^6*TX*T^4*hscalar1 +
  X^6*T^6*hscalar2 - X^6*T^6*hscalar3
lemma _c4 :
  TYq^2+X*TXq*TYq=TXq^3 - C a4q*X^4*TXq - C a6q*X^6:=by
 let Tu : ZW (ZW ℚ):=exp (ZW ℚ) - 1
 have qb : Za Tu:=Z0 (by simp[Tu])
 let qe : ZW (ZW ℚ):=Z7 Tu TXq;let qf : ZW (ZW ℚ):=Z7 Tu TYq
 have h1 : X^2*qe+C (C (1 / 12 : ℚ))*X^2*Tu^2=Tu^2*(X^2*Pq+1) :=
  _bG
 have qg : derivative (ZW ℚ) Tu=1+Tu:=by
  dsimp only[Tu];rw[Y8,_dG,derivative_one,sub_zero];ring
 have qi : 2*qf+Tu*qe=(1+Tu)*(Tu*Z7 Tu (derivative (ZW ℚ) TXq) - 2*qe):=by
  have h:=Y3 (PowerSeries.substAlgHom qb) _hJ
  simp only[Y6,Y8,Y5,Yb,Yd,PowerSeries.substAlgHom_X,
   Z4] at h
  exact h
 have qj : derivative (ZW ℚ) qe=(1+Tu)*Z7 Tu (derivative (ZW ℚ) TXq):=by
  rw[PowerSeries.derivative_subst qb,qg,Yk]
 have qa : 2*qf+Tu*qe=Tu*derivative (ZW ℚ) qe - 2*(1+Tu)*qe:=by
  rw[qi,qj];ring
 have qk:=Y3 (derivative (ZW ℚ)) h1
 simp only[Y6,Derivation.leibniz,derivative_pow,derivative_X,derivative_C,
  derivative_one,smul_eq_mul,qg,Yf,Yl,Yh,Nat.cast_ofNat,
  show (2 : ℕ) - 1=1 from rfl,Yo] at qk
 have z0 : X^3*(2*qf+Tu*qe)=Tu^3*(X^3*derivative (ZW ℚ) Pq - 2):=by
  linear_combination X*Tu*qk - 2*(Tu+X*(1+Tu))*h1+X^3*qa
 have qn:=_cm
 have qo : C (1 / 12 : ℚ)*eisenstein 3 240=4*a4q+C (1 / 12 : ℚ):=by
  rw[a4q,<- Yj,show (4 : ZW ℚ)*C (1 / 48 : ℚ)=C (1 / 12 : ℚ) by
   rw[<- Yd C 4,<- Y5];norm_num]
  ring
 have qq : C (1 / 216 : ℚ)*eisenstein 5 (-504) =
   -4*a6q+C (1 / 3 : ℚ)*a4q+C (1 / 216 : ℚ):=by
  rw[a4q,a6q]
  have c1 : (-4 : ZW ℚ)*C (1 / 1728 : ℚ)=C (-1 / 432 : ℚ):=by
   rw[show (-4 : ZW ℚ)=C (-4) by rw[Y9,Yd],<- Y5];norm_num
  have c2 : C (1 / 3 : ℚ)*C (1 / 48 : ℚ)=C (1 / 144 : ℚ):=by
   rw[<- Y5];norm_num
  have c3 : C (-1 / 432 : ℚ)*(3 : ZW ℚ)=-C (1 / 144 : ℚ):=by
   rw[<- Yd C 3,<- Y5,<- Y9];norm_num
  have c4 : C (-1 / 432 : ℚ)*(2 : ZW ℚ)=-C (1 / 216 : ℚ):=by
   rw[<- Yd C 2,<- Y5,<- Y9];norm_num
  have c5 : C (-1 / 432 : ℚ)+C (1 / 144 : ℚ) - C (1 / 216 : ℚ)=0:=by
   rw[<- Y6,<- Y8];norm_num
  rw[show -4*(C (1 / 1728 : ℚ)*(3*eisenstein 3 240 - 2*eisenstein 5 (-504) - 1)) =
    (-4*C (1 / 1728 : ℚ))*(3*eisenstein 3 240 - 2*eisenstein 5 (-504) - 1) by ring,
   c1,<- Yj,c2]
  linear_combination -(eisenstein 3 240)*c3+(eisenstein 5 (-504))*c4+c5
 have z1 :
   X^6*(4*(qf^2+Tu*qe*qf - qe^3+C a4q*Tu^4*qe+C a6q*Tu^6))=0:=by
  have hA : X^6*(2*qf+Tu*qe)^2 =
    Tu^6*(X^3*derivative (ZW ℚ) Pq - 2)^2:=by
   have:=Y3 (·^2) z0
   linear_combination this
  have hB : Tu^6*(X^2*Pq+1)^3 =
    X^6*(qe+C (C (1 / 12 : ℚ))*Tu^2)^3:=by
   have:=Y3 (·^3) h1.symm
   linear_combination this
  have hC : Tu^6*(X^6*Pq+X^4) =
    X^6*Tu^4*(qe+C (C (1 / 12 : ℚ))*Tu^2):=by
   linear_combination -(X^4*Tu^4)*h1
  have qr:=Y3 (fun p=>Tu^6*p) qn
  rw[qo,qq] at qr
  have qs : C (C (1 / 12 : ℚ))^2=C (C (1 / 144 : ℚ)):=by
   rw[<- Y7,<- Y7];norm_num
  have qt : C (C (1 / 12 : ℚ))^3=C (C (1 / 1728 : ℚ)):=by
   rw[<- Y7,<- Y7];norm_num
  have qu : (12 : ZW (ZW ℚ))*C (C (1 / 12 : ℚ))=1:=by
   rw[<- Yd C 12,<- Yd C 12,<- Y5,<- Y5];norm_num
  have z2 : (4 : ZW (ZW ℚ))*(3*C (C (1 / 12 : ℚ))^2) -
    C (C (1 / 12 : ℚ))=0:=by
   rw[qs,<- Yj,show (4 : ZW (ZW ℚ))*3=C (C 12) by
    rw[Yd,Yd];norm_num,<- Y5,<- Y5,<- Y8,<- Y8];norm_num
  have z3 : (4 : ZW (ZW ℚ))*C (C (1 / 12 : ℚ))^3 -
    C (C (1 / 12 : ℚ))^2+C (C (1 / 216 : ℚ))=0:=by
   rw[qt,qs,<- Yd C 4,<- Yd C 4,<- Y5,<- Y5,
    <- Y8,<- Y8,<- Y6,<- Y6];norm_num
  have z4 : (4 : ZW (ZW ℚ))*C a4q*C (C (1 / 12 : ℚ)) =
    C (C (1 / 3 : ℚ))*C a4q:=by
   rw[mul_right_comm];congr 1;rw[<- Yd C 4,<- Yd C 4,<- Y5,<- Y5];norm_num
  simp only[Y6,Y5,Y9,Yd] at qr
  exact _hK X Tu qe qf Pq (derivative (ZW ℚ) Pq) (C a4q) (C a6q)
   (C (C (1 / 12 : ℚ))) (C (C (1 / 3 : ℚ))) (C (C (1 / 216 : ℚ)))
   hA hB hC qr qu z2 z3 z4
 have z5 :
   qf^2+Tu*qe*qf=qe^3 - C a4q*Tu^4*qe - C a6q*Tu^6:=by
  have h4 : 4*(qf^2+Tu*qe*qf - qe^3+C a4q*Tu^4*qe+C a6q*Tu^6)=0 :=
   _hG (by rw[Yf];exact z1)
  have z6 : ∀ p : ZW (ZW ℚ),4*p=0→p=0:=by
   intro p hp;have h0:=Y3 (fun q=>C (C (1 / 4 : ℚ))*q) hp
   rw[Yf,<- Yj,<- Yd C 4,<- Yd C 4,<- Y5,<- Y5] at h0;norm_num at h0;exact h0
  have h0:=z6 _ h4;linear_combination h0
 have z7 : Z7 (_gz (ZW ℚ)) Tu=X :=
  _hI (R:=ZW ℚ)
 have z8 : Z7 (_gz (ZW ℚ)) qe=TXq:=by
  dsimp only[qe]
  rw[Z5 qb _dH,_hI,
   PowerSeries.X_subst]
 have z9 : Z7 (_gz (ZW ℚ)) qf=TYq:=by
  dsimp only[qf]
  rw[Z5 qb _dH,_hI,
   PowerSeries.X_subst]
 have qv:=Y3 (PowerSeries.substAlgHom (_dH (R:=ZW ℚ))) z5
 simp only[Y6,Y8,Y5,Y7,Z4,
  PowerSeries.subst_C,z8,z9,z7] at qv
 exact qv
private lemma _hL {R : Type*} [Y2 R] {a4 a6 : R}
  {z w : ZW R} (hz : constantCoeff z=0) (hw0 : constantCoeff w=0)
  (heq : w=z^3+z*w - C a4*z*w^2 - C a6*w^3) :
  w=Z7 z (_fP a4 a6):=by
 have qa : Za z:=Z0 hz;set w2:=Z7 z (_fP a4 a6)
 have z0 : constantCoeff w2=0:=by
  apply Z2 hz;rw[<- coeff_zero_eq_constantCoeff,_dX,_eE]
 have qb : w2=z^3+z*w2 - C a4*z*w2^2 - C a6*w2^3:=by
  have h:=Y3 (PowerSeries.substAlgHom qa) (_ff a4 a6)
  simp only[Y8,Y6,Y5,Y7,PowerSeries.substAlgHom_X,
   Z4,PowerSeries.subst_C] at h
  exact h
 let u : ZW R:=1 - z+C a4*z*(w+w2)+C a6*(w^2+w*w2+w2^2)
 have qe : constantCoeff u=1:=by simp[u,hz,hw0,z0]
 have z1 : (w - w2)*u=0:=by
  dsimp only[u];linear_combination heq - qb
 have z2 : u*u.invOfUnit 1=1:=mul_invOfUnit _ _ (by simpa using qe)
 have z3 : w - w2=0:=by
  calc w - w2=(w - w2)*(u*u.invOfUnit 1):=by rw[z2,Yh]
   _=((w - w2)*u)*u.invOfUnit 1:=(Yj _ _ _).symm
   _=0:=by rw[z1,Yg]
 exact sub_eq_zero.mp z3
lemma _fh : zq=_hQ a4q a6q:=by
 apply _eI _dc;let qa : ZW (ZW ℚ):=_fW.invOfUnit 1
 have z0 : constantCoeff _fW=1:=by
  rw[_fW,<- coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,
   _bK,Yb]
 have z5 : _fW*qa=1:=mul_invOfUnit _ _ (by simpa using z0)
 have z9 : zq=X*TXq*qa:=by
  rw[zq,zG,Y5,Y5,map_X,_ht G.subtype _fV _bK];rfl
 let wq : ZW (ZW ℚ):=X^3*qa
 have z3 : constantCoeff wq=0:=by simp[wq]
 have z6 : TYq=-_fW:=rfl;have qb:=_c4;rw[z6] at qb
 have qe : wq=zq^3+zq*wq - C a4q*zq*wq^2 - C a6q*wq^3:=by
  rw[z9];dsimp only[wq]
  linear_combination (X^3*qa^3)*qb -
   (X^3*qa*(1+_fW*qa) - X^4*TXq*qa^2)*z5
 have z4 : wq=Z7 zq (_fP a4q a6q) :=
  _hL _dc z3 qe
 have qf : Za zq:=Z0 _dc
 have qg :
   Z7 zq (_eT a4q a6q) *
     (wq*derivative (ZW ℚ) zq - zq*derivative (ZW ℚ) wq) =
    wq*(zq - 2)*derivative (ZW ℚ) zq:=by
  have h:=Y3 (PowerSeries.substAlgHom qf) (_a8 a4q a6q)
  simp only[Y5,Y8,Yd,PowerSeries.substAlgHom_X,
   Z4,<- z4] at h
  have qi : derivative (ZW ℚ) wq =
    Z7 zq (derivative (ZW ℚ) (_fP a4q a6q)) *
     derivative (ZW ℚ) zq:=by
   rw[z4,PowerSeries.derivative_subst qf]
  rw[qi];linear_combination derivative (ZW ℚ) zq*h
 have qj : X^2*zq=TXq*wq:=by
  rw[z9];dsimp only[wq];ring
 have qk:=Y3 (derivative (ZW ℚ)) qj;simp only[Derivation.leibniz,derivative_pow,derivative_X,smul_eq_mul,Nat.cast_ofNat] at qk
 have qn : X^3*(wq*derivative (ZW ℚ) zq - zq*derivative (ZW ℚ) wq) =
   wq^2*(X*derivative (ZW ℚ) TXq - 2*TXq):=by
  linear_combination (X*wq)*qk - (2*wq+X*derivative (ZW ℚ) wq)*qj
 have z7 : (1+X)*(wq*derivative (ZW ℚ) zq - zq*derivative (ZW ℚ) wq) =
   wq*(zq - 2):=by
  apply _hG (k:=3);have qo:=_hJ
  have qq : wq*(2*TYq+X*TXq)=X^3*(zq - 2):=by
   rw[z6]
   have h1 : wq*_fW=X^3:=by dsimp only[wq];rw[Yj,Yk qa,z5,Yh]
   have h2 : wq*TXq=X^2*zq:=by rw[qj,Yk]
   linear_combination -2*h1+X*h2
  calc
   X^3*((1+X)*(wq*derivative (ZW ℚ) zq - zq*derivative (ZW ℚ) wq))
     = (1+X)*(X^3*(wq*derivative (ZW ℚ) zq - zq*derivative (ZW ℚ) wq)):=by ring
   _=wq^2*((1+X)*(X*derivative (ZW ℚ) TXq - 2*TXq)):=by rw[qn];ring
   _=wq*(wq*(2*TYq+X*TXq)):=by rw[<- qo];ring
   _=X^3*(wq*(zq - 2)):=by rw[qq];ring
 have qr : wq*(zq - 2)*((1+X)*derivative (ZW ℚ) zq -
   Z7 zq (_eT a4q a6q))=0:=by
  linear_combination -(1+X)*qg+Z7 zq (_eT a4q a6q)*z7
 have z1 : (zq - 2)*((1+X)*derivative (ZW ℚ) zq -
   Z7 zq (_eT a4q a6q))=0:=by
  apply _hG (k:=3)
  have h1 : _fW*wq=X^3:=by dsimp only[wq];rw[mul_left_comm,z5,Yh]
  rw[Yf,<- h1];linear_combination _fW*qr
 have z8 : ∃ u : ZW (ZW ℚ),u*(zq - 2)=1:=by
  let p : ZW (ZW ℚ):=1 - C (C (1 / 2 : ℚ))*zq
  have qs : constantCoeff p=1:=by simp[p,_dc]
  refine ⟨-C (C (1 / 2 : ℚ))*p.invOfUnit 1,?_⟩
  have qt : -C (C (1 / 2 : ℚ))*(zq - 2)=p:=by
   dsimp only[p]
   have h2 : C (C (1 / 2 : ℚ))*(2 : ZW (ZW ℚ))=1:=by
    rw[<- Yd C 2,<- Yd C 2,<- Y5,<- Y5];norm_num
   linear_combination h2
  calc
   -C (C (1 / 2 : ℚ))*p.invOfUnit 1*(zq - 2)
     = p.invOfUnit 1*(-C (C (1 / 2 : ℚ))*(zq - 2)):=by ring
   _=p.invOfUnit 1*p:=by rw[qt]
   _=1:=invOfUnit_mul _ _ (by simpa using qs)
 obtain ⟨uz2,huz2⟩:=z8
 have z2 : (1+X)*derivative (ZW ℚ) zq =
   Z7 zq (_eT a4q a6q):=by
  have h0:=Y3 (fun p=>uz2*p) z1
  rw[Yf,<- Yj,huz2,Yi] at h0;exact sub_eq_zero.mp h0
 have qu : Z7 zq (_eT a4q a6q) *
   Z7 zq (_eB a4q a6q)=1:=by
  rw[<- PowerSeries.subst_mul qf,_aJ,
   <- Z4 qf,Yb]
 calc
  (1+X)*Z7 zq (_eB a4q a6q)*derivative (ZW ℚ) zq
    = ((1+X)*derivative (ZW ℚ) zq)*Z7 zq (_eB a4q a6q):=by ring
  _=Z7 zq (_eT a4q a6q)*Z7 zq (_eB a4q a6q):=by
     rw[z2]
  _=1:=qu
lemma _bB : ∀ x∈_fT,_gw x∈G:=by
 intro x hx
 induction hx using Subring.closure_induction with
 | mem y hy =>
  rcases hy with (rfl | rfl) | ⟨n,rfl⟩
  . rw[_fr];exact _fk
  . rw[_fs];exact _fl
  . rw[_e9,<- _fh];exact _dF n
 | zero=>rw[Ya];exact G.zero_mem
 | one=>rw[Yb];exact G.one_mem
 | add a b _ _ ha hb=>rw[Y6];exact G.add_mem ha hb
 | neg a _ ha=>rw[Y9];exact G.neg_mem ha
 | mul a b _ _ ha hb=>rw[Y5];exact G.mul_mem ha hb
end TateMatch
end No
end
section Mod2Section
namespace Np
open Ns PowerSeries Finset
open _root_ renaming PowerSeries->Aa,MvPowerSeries->Ab,MvPolynomial->Ac,Polynomial->Ad,CommRing->Ae,List->Af,Finset->Ag,Bool->Ah,congrArg->Ai,map_mul->Aj,map_add->Ak,map_sub->Al,map_pow->Am,map_one->An,map_zero->Ao,map_neg->Ap,map_natCast->Aq,map_ofNat->Ar,map_sum->Au,mul_zero->Av,zero_mul->Aw,add_zero->Ax,zero_add->Ay,mul_one->Az,one_mul->A0,smul_eq_mul->A1,sub_eq_zero->A2,pow_succ->A3,pow_zero->A4,pow_one->A5,pow_mul->A6,mul_assoc->A7,mul_comm->A8,mul_left_comm->A9,sub_self->Ba,eq_of_sub_eq_zero->Bb,zero_pow->Bc,one_pow->Bd,mul_pow->Be,if_neg->Bf,if_pos->Bg,sub_eq_add_neg->Bh,add_pow->Bi,add_pow_char->Bj,le_rfl->Bk,dvd_rfl->Bl,inv_mul_cancel₀->Bm,mul_inv_cancel₀->Bn,finsum_eq_sum_of_support_subset->Bo,smul_zero->Bp,add_comm->Bq,mul_eq_zero->Br
open MvPowerSeries renaming X->Bs,C->Bt,coeff->Bu,constantCoeff->Bv,subst->Bw,map->Bx,HasSubst->Bz,invOfUnit->B0,pderiv->B1,monomial->B2,monomial_pow->B3,monomial_mul_monomial->B4,coeff_monomial->B5,coeff_mul->B6,constantCoeff_X->B7,constantCoeff_map->B8,subst_X->B9,subst_C->Ca,subst_add->Cb,subst_sub->Cc,subst_mul->Cd,subst_pow->Ce,map_X->Cf,map_C->Cg,mul_invOfUnit->Ch,invOfUnit_mul->Ci,coe_substAlgHom->Cj,constantCoeff_subst_eq_zero->Ck,coeff_X->Cl,coeff_C->Cm,coeff_C_mul->Cn,coeff_map->Co,coeff_pderiv->Cp,coeff_zero_eq_constantCoeff->Cq,coeff_subst->Cr,map_subst->Cs,subst_comp_subst_apply->Ct,pderiv_X_self->Cu,pderiv_X_of_ne->Cv,pderiv_C->Cw
open MvPowerSeries.HasSubst renaming zero_X->Cx
open PowerSeries.HasSubst renaming of_constantCoeff_zero'->Cy,of_constantCoeff_zero->Cz,X->C0
open PowerSeries renaming constantCoeff->C1,coeff_zero_eq_constantCoeff->C2,constantCoeff_subst_eq_zero->C3,coe_substAlgHom->C4,subst_comp_subst_apply->C5,subst_zero_of_constantCoeff_zero->C6,constantCoeff_X->C7,map->C8,map_subst->C9,coeff_subst'->Da,coeff_subst->Db,coeff_subst_single->Dc,coeff_subst_X_pow->Dd,coeff_coe_trunc_of_lt->De,coeff_trunc->Df,coeff_C_mul->Dg,coeff_X_pow_self->Dh,coeff_X_pow->Di,coeff_one->Dj,coeff_mk->Dk,coeff_succ_X_mul->Dl,derivative_subst->Dm,substAlgHom->Dn,X_subst->Dp,subst_X->Dq,subst_C->Dr,subst_add->Ds,subst_mul->Dt,subst_pow->Du,HasSubst->Dv,coeff_derivative->Dw,coeff_map->Dx,coeff_mul->Dy,derivative->Dz,mul_invOfUnit->D0,coeff->D1,subst->D2,trunc->D3
open MvPolynomial renaming X->D4,C->D5,coeff->D6,map->D7,eval₂Hom->D8,eval₂Hom_X'->D9,eval₂Hom_C->Ea,eval₂->Eb,aeval->Ec,aeval_X->Ed
open Polynomial renaming X->Ee,C->Ef,derivative->Eg,derivative_mul->Eh,derivative_C->Ei,derivative_X->Ej,eval_add->Ek,eval_sub->El,eval_mul->Em,eval_pow->En,eval_C->Eo,eval_X->Ep,eval_zero->Er,eval_one->Es,eval_ofNat->Et,coeff_coe->Eu
open Finset renaming sum_congr->Ev,sum_eq_single->Ew,sum_eq_zero->Ex,sum_insert->Ey,sum_singleton->Ez,sum_Ico_eq_sum_range->E0,mem_range->E1,mem_Icc->E2_,mem_Ico->E3,mem_erase->E4,add_sum_erase->E5,range->E6
open Finset.HasAntidiagonal renaming antidiagonal->E7,mem_antidiagonal->E8
open Finsupp renaming single->E9,degree->Fa,smul_single->Fb
open List renaming getD_cons_zero->Fc,getD_cons_succ->Fd,getD_eq_getElem?_getD->Fe,getElem?_take_of_lt->Ff,length_cons->Fg,length_nil->Fh,map_cons->Fi
open Derivation renaming leibniz->Fj
open Matrix renaming cons_val_zero->Fk,cons_val_one->Fl
open Bool renaming and_eq_true->Fm
open CharP renaming cast_eq_zero->Fn
open ZMod renaming castHom->Fo
open _root_.Nat renaming cast_add->Fp,cast_one->Fq,sub_self->Fr,cast_ne_zero->Fs
open Ns renaming _eB->Ft,_eT->Fu,_fP->Fv,_ff->Fw,_d3->Fx,_aJ->Fy,_gQ->Fz,_gz->F0,_hQ->F1,_d0->F2,_ea->F4,_cy->F5,_cx->F6,_bZ->F7,_dv->F8,_dd->F9,_d9->Ga,_bE->Gb,_dX->Gc,_eE->Gd,a4U->Gf,a6U->Gg,a4Z->Gh,a6Z->Gi,_gk->Gj,_gm->Gk,_fw->Gl,_gv->Gm
abbrev d2 (i j:ℕ):Fin 2 →₀ ℕ:=E9 0 i+E9 1 j
abbrev M2:=ZY (Fin 2)
section
section
variable {R:Type*} [Y2 R]
lemma _d {σ τ S:Type*} [Finite σ] [Ae S] {a:σ->Ab τ S} (ha0:∀ i,Bv (a i)=0):Bz a:=⟨fun s=>by rw[ha0 s];exact IsNilpotent.zero,fun _=>Set.toFinite _⟩
lemma _C {σ S:Type*} [Ae S] (f:R →+* S) (u:Ab σ R) (hu:Bv u=1):Bx f (u.invOfUnit 1)=(Bx f u).invOfUnit 1:=by
 have qa:Bv (Bx f u)=1:=by rw[B8,hu,An]
 have h1:Bx f u*Bx f (u.invOfUnit 1)=1:=by rw[<- Aj,Ch _ _ (by simpa using hu),An]
 linear_combination (Bx f u).invOfUnit 1*h1-Bx f (u.invOfUnit 1)*Ci (Bx f u) 1 (by simpa using qa)
lemma H3 {S:Type*} [Ae S] (f:R →+* S) (u:Aa R) (hu:C1 u=1):C8 f (u.invOfUnit 1)=(C8 f u).invOfUnit 1:=_C f u hu
lemma _D {σ τ S:Type*} [Ae S] [Algebra R S] {a:σ->Ab τ S} (ha:Bz a) (ha0:∀ i,Bv (a i)=0) (u:Ab σ R) (hu:Bv u=1):Bv (Bw a u)=1:=by have h0:=Ck ha ha0 (by simp[hu]:Bv (u-1)=0);rw[Cc ha,<- Cj ha,An,Cj ha,Al,An] at h0;exact A2.mp h0
lemma _V {σ τ S:Type*} [Ae S] [Algebra R S] {a:σ->Ab τ S} (ha:Bz a) (ha0:∀ i,Bv (a i)=0) (u:Ab σ R) (hu:Bv u=1):Bw a (u.invOfUnit 1)=(Bw a u).invOfUnit 1:=by
 have h1:Bw a u*Bw a (u.invOfUnit 1)=1:=by rw[<- Cd ha,Ch _ _ (by simpa using hu),<- Cj ha,An]
 linear_combination (Bw a u).invOfUnit 1*h1-Bw a (u.invOfUnit 1)*Ci (Bw a u) 1
  (by simpa using _D ha ha0 u hu)
lemma Il {S:Type*} [Ae S] (h:R →+* S) {a:Aa R} (ha:Dv a) (f:Aa R):C8 h (f.subst a)=(C8 h f).subst (C8 h a):=C9 ha f
lemma I4 {σ S:Type*} [Ae S] (h:R →+* S) {a:σ->Aa R} (ha:Bz a) (f:Ab σ R):C8 h (Bw a f)=Bw (fun i=>C8 h (a i)) (Bx h f):=Cs ha f
lemma _c {τ:Type*} (i:τ) (k:ℕ):(E9 i k).degree=k:=by
 change (E9 i k).sum (fun _ n=>n)=k
 simp
lemma _A {τ:Type*} [DecidableEq τ] {e:τ →₀ ℕ} (he:e≠0):0 < e.degree:=by
 change 0 < e.sum (fun _ n=>n);rw[Nat.pos_iff_ne_zero];intro hd0;apply he;ext t
 have b:e t≤ ∑ x∈e.support,e x :=
  if hm:t∈e.support then
   Finset.single_le_sum (f:=fun x=>e x) (fun _ _=>Nat.zero_le _) hm
  else by simp[Finsupp.notMem_support_iff.mp hm]
 change e t≤ e.sum (fun _ n=>n) at b;simp only[Finsupp.coe_zero,Pi.zero_apply];omega
lemma _i {τ:Type*} [DecidableEq τ] {g:Ab τ R} (hg0:Bv g=0):∀ {d:ℕ} {e:τ →₀ ℕ},e.degree < d->Bu e (g^d)=0
|0,_,h=>(Nat.not_lt_zero _ h).elim
|d+1,e,h=>by
 rw[A3,B6];apply Ex;intro p hp;have hsum:p.1+p.2=e:=E8.mp hp
 by_cases hp2:p.2=0
 . rw[hp2,MvPowerSeries.coeff_zero_eq_constantCoeff_apply,hg0,Av]
 . have hpos:0 < p.2.degree:=_A hp2
   have hdeg:p.1.degree+p.2.degree=e.degree:=by rw[<- Ak Fa,hsum]
   rw[_i hg0 (by omega),Aw]
lemma _g {g:Aa R} (hg0:C1 g=0) {d n:ℕ} (hd:n < d):D1 n (g^d)=0:=by
 have b:(E9 () n).degree < d:=by rw[_c];exact hd
 have h:=_i (R:=R) (τ:=Unit) hg0 b;simpa[D1] using h
lemma Iv {τ:Type*} [DecidableEq τ] (i:τ) (p:Ad R) {g:Ab τ R} (hg:Dv g):B1 R i (D2 g (p:Aa R))=D2 g (Dz R (p:Aa R))*B1 R i g:=by rw[PowerSeries.subst_coe hg,PowerSeries.derivative_coe,PowerSeries.subst_coe hg,Derivation.comp_aeval_eq (a:=g) (B1 R i) p,A1]
lemma _f {τ:Type*} [DecidableEq τ] (i:τ) {g:Ab τ R} (hg0:Bv g=0) (f:Aa R):B1 R i (D2 g f)=D2 g (Dz R f)*B1 R i g:=by
 have o:Dv g:=Cz hg0;ext e;set m:=e.degree+2
 have s:Bu (e+E9 i 1) (D2 g f)=Bu (e+E9 i 1)
   (D2 g (D3 (m+1) f:Aa R)):=by
  rw[Db o,Db o];refine finsum_congr fun d=>?_
  by_cases hd:d < m
  . rw[De (by omega)]
  . have b:(e+E9 i 1).degree < d:=by
     rw[Ak Fa,_c];omega
    rw[_i hg0 b,Bp,Bp]
 rw[Cp,s,<- Cp,Iv i _ o,B6,B6];refine Ev rfl fun p hp=>?_
 congr 1;have r:p.1+p.2=e:=E8.mp hp
 have qa:p.1.degree≤ e.degree:=by
  have:p.1.degree+p.2.degree=e.degree:=by rw[<- Ak Fa,r]
  omega
 rw[Db o,Db o];refine finsum_congr fun d=>?_
 by_cases hd:d < m-1
 . rw[Dw,Dw,De (by omega)]
 . have b:p.1.degree < d:=by omega
   rw[_i hg0 b,Bp,Bp]
lemma _b {σ τ:Type*} {a:σ->Ab τ R} (ha:Bz a) {b:Ab σ R} (hb0:Bv b=0) (f:Aa R):Bw a (D2 b f)=D2 (Bw a b) f:=by have hb:Dv b:=Cz hb0;simpa[PowerSeries.subst_def] using Ct hb.const ha f
lemma _2 {τ:Type*} (a4 a6:R) {z w:Ab τ R} (hz:Bv z=0) (hw0:Bv w=0) (heq:w=z^3+z*w-Bt a4*z*w^2-Bt a6*w^3):w=D2 z (Fv a4 a6):=by
 have b:=Cz hz;set w':=D2 z (Fv a4 a6)
 have o:Bv w'=0:=C3 hz _ (by rw[<- C2,Gc,Gd])
 have e:w'=z^3+z*w'-Bt a4*z*w'^2-Bt a6*w'^3:=by have h:=Ai (Dn b) (Fw a4 a6);simp only[Al,Ak,Aj,Am,C4,Dq b,Dr] at h;exact h
 set D:Ab τ R:=1-z+Bt a4*z*(w+w')+Bt a6*(w^2+w*w'+w'^2)
 have r:D*(w-w')=0:=by dsimp[D];linear_combination heq-e
 exact A2.mp (by linear_combination D.invOfUnit 1*r-(w-w')*Ci D 1 (by simp[D,hz,hw0,o]))
lemma J2 {f g:Aa R} (h:X*f=X*g):f=g:=by ext n;have hn:=Ai (D1 (n+1)) h;simpa[Dl] using hn
lemma _X (f:M2 R) (b:ℕ):D1 b (Bw ![0,(X:Aa R)] f)=Bu (E9 1 b) f:=by
 have ha:Bz ![0,(X:Aa R)]:=Cx
 change Bu (E9 () b)
  (Bw ![0,(X:Aa R)] f)=_
 rw[Cr ha,finsum_eq_single _ (E9 1 b)]
 . have e:(E9 (1:Fin 2) b).prod (fun i k=>(![0,(X:Aa R)] i)^k)=(X:Aa R)^b:=by
    rw[Finsupp.prod_single_index (h:=fun i k=>(![0,(X:Aa R)] i)^k) (A4 _)]
    rfl
   rw[e,<- D1,Dh,A1,Az]
 . intro d hd
   by_cases hd0:d 0=0
   . have r:d=E9 1 (d 1):=by
      ext i;fin_cases i
      . simp[hd0]
      . simp
     have s:d 1≠b:=by intro h;apply hd;rw[r,h]
     have e:d.prod (fun i k=>(![0,(X:Aa R)] i)^k)=(X:Aa R)^(d 1):=by
      conv_lhs=>rw[r]
      rw[Finsupp.prod_single_index (h:=fun i k=>(![0,(X:Aa R)] i)^k) (A4 _)]
      rfl
     rw[e,<- D1,Di,Bf s.symm,Bp]
   . have o:(0:Fin 2)∈d.support:=Finsupp.mem_support_iff.mpr hd0
     have e:d.prod (fun i k=>(![0,(X:Aa R)] i)^k)=0:=by rw[Finsupp.prod];apply Finset.prod_eq_zero o;exact Bc hd0
     rw[e,Ao,Bp]
lemma _O {S:Type*} [Ae S] [Algebra ℚ S] {f g:M2 S} (h0:Bw ![0,(X:Aa S)] f=Bw ![0,(X:Aa S)] g) (hd:B1 S 0 f=B1 S 0 g):f=g:=by
 ext e
 have b:e=E9 0 (e 0)+E9 1 (e 1):=by ext i;fin_cases i<;>simp
 cases ha:e 0 with
|zero =>
 rw[b,ha,Finsupp.single_zero,Ay,<- _X,<- _X,h0]
|succ k =>
 set e':Fin 2 →₀ ℕ:=E9 0 k+E9 1 (e 1)
 have b':e'+E9 0 1=e:=by
  ext i;fin_cases i
  . simp[e',ha]
  . simp[e']
 have h:=Ai (Bu e') hd;rw[Cp,Cp,b'] at h
 have o:e' 0=k:=by simp[e']
 rw[o] at h
 have r:((k+1:ℕ):ℚ)≠0:=by positivity
 have h':=Ai (fun x=>x*Y1 ℚ S ((k+1:ℕ):ℚ)⁻¹) h
 rw[A7,A7,<- Nat.cast_add_one,<- Aq (Y1 ℚ S),<- Aj,Bn r,An,Az,Az] at h';exact h'
def _a:Aa R:=-X*(1-X:Aa R).invOfUnit 1
lemma _e:(1-X:Aa R)*_a=-X:=by rw[_a,A9,D0 _ _ (by simp),Az]
lemma _r:C1 (_a (R:=R))=0:=by simp[_a]
lemma _l:Dv (_a (R:=R)):=Cy _r
lemma Jh {S:Type*} [Ae S] (f:R →+* S):C8 f (_a (R:=R))=_a (R:=S):=by rw[_a,_a,Aj,Ap,map_X,H3 f _ (by simp),Al,An,map_X]
lemma Gy:(_a (R:=R)).subst (_a (R:=R))=X:=by
 have h1:(1-_a (R:=R))*(_a (R:=R)).subst _a=-_a:=by have h:=Ai (Dn (_l (R:=R))) (_e (R:=R));simp only[Aj,Al,An,Ap,C4,Dq _l] at h;exact h
 linear_combination (1-X:Aa R)*h1+((_a (R:=R)).subst _a-1)*_e (R:=R)
lemma Hd (a4 a6:R):(Fv a4 a6).subst (_a (R:=R))=-Fv a4 a6*(1-X:Aa R).invOfUnit 1:=by
 set u:Aa R:=(1-X:Aa R).invOfUnit 1;set w:Aa R:=Fv a4 a6;set w':Aa R:=-w*u;have v:(1-X:Aa R)*u=1:=D0 _ _ (by simp);have r:(1-X:Aa R)*_a=-X:=_e
 have qa:(1-X:Aa R)*w'=-w:=by dsimp[w'];linear_combination -w*v
 have b:C1 w=0:=by rw[<- C2,Gc,Gd]
 have b':C1 w'=0:=by simp[w',b]
 have o:(1-X:Aa R)^3*(w'-_a^3-_a*w'+C a4*_a*w'^2+C a6*w'^3)=0:=by have s:=Fw a4 a6;linear_combination ((1-X:Aa R)^2-(1-X)^2*_a+C a4*((1-X)*_a)*((1-X)*w'-w)+C a6*(((1-X)*w')^2-(1-X)*w'*w+w^2))*qa+(-(((1-X)*_a)^2-(1-X)*_a*X+X^2)+(1-X)*w+C a4*w^2)*r-s
 have e:w'-_a^3-_a*w'+C a4*_a*w'^2+C a6*w'^3=0:=by linear_combination u^3*o-(1+(1-X)*u+((1-X)*u)^2)*(w'-_a^3-_a*w'+C a4*_a*w'^2+C a6*w'^3)*v
 symm
 exact _2 (τ:=Unit) a4 a6 _r b'
  (by change w'=_a^3+_a*w'-C a4*_a*w'^2-C a6*w'^3;linear_combination e)
lemma H5:(1-X:Aa R)^2*Dz R (_a (R:=R))=-1:=by have hd:=Ai (Dz R) (_e (R:=R));simp only[Fj,Al,derivative_one,derivative_X,Ap,A1,zero_sub] at hd;linear_combination (1-X:Aa R)*hd+_e (R:=R)
lemma Gs (a4 a6:R):(Ft a4 a6).subst (_a (R:=R))*Dz R (_a (R:=R))=-Ft a4 a6:=by
 set u:Aa R:=(1-X:Aa R).invOfUnit 1;set w:=Fv a4 a6;set e:=w.subst (_a (R:=R));have y:(1-X:Aa R)*u=1:=D0 _ _ (by simp);have s:(1-X:Aa R)*_a=-X:=_e
 have qa:(1-X:Aa R)*e=-w:=by rw[show e=-w*u from Hd a4 a6];linear_combination -w*y
 have o:(Fu a4 a6).subst (_a (R:=R))=1-_a+C (2*a4)*_a*e+C (3*a6)*e^2:=by dsimp[Fu];have hn:=_l (R:=R);rw[<- C4 hn];simp only[Ak,Al,An,Aj,Am,C4,Dq hn,Dr];rfl
 have r:(1-X:Aa R)^2*(Fu a4 a6).subst _a=Fu a4 a6:=by rw[o];dsimp[Fu];linear_combination (-(1-X)+C (2*a4)*((1-X)*e))*s+(C (2*a4)*(-X)+C (3*a6)*((1-X)*e-w))*qa
 have b:(Fu a4 a6).subst (_a (R:=R))*(Ft a4 a6).subst _a=1:=by rw[<- Dt _l,Fy,<- C4 _l,An]
 have hd:(1-X:Aa R)^2*Dz R _a=-1:=H5
 have v:(Fu a4 a6).subst (_a (R:=R))*(-Ft a4 a6)=Dz R _a:=by linear_combination -u^2*(Ft a4 a6*r+Fy a4 a6+hd)-(1+(1-X)*u)*((Fu a4 a6).subst _a*(-Ft a4 a6)-Dz R _a)*y
 linear_combination -(Ft a4 a6).subst _a*v-Ft a4 a6*b
def H8 {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R :=
 let w1:=D2 f (Fv a4 a6);let w2:=D2 g (Fv a4 a6)
 1-f+Bt a4*f*(w1+w2)+Bt a6*(w1^2+w1*w2+w2^2)
def Ii {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R :=
 let w2:=D2 g (Fv a4 a6)
 f^2+f*g+g^2+w2-Bt a4*w2^2
def I1 {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R:=Ii a4 a6 f g*B0 (H8 a4 a6 f g) 1
def J9 {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R:=D2 f (Fv a4 a6)-I1 a4 a6 f g*f
def Ht {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R:=1-Bt a4*I1 a4 a6 f g^2-Bt a6*I1 a4 a6 f g^3
def Ic {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R:=I1 a4 a6 f g-Bt (2*a4)*I1 a4 a6 f g*J9 a4 a6 f g-Bt (3*a6)*I1 a4 a6 f g^2*J9 a4 a6 f g
def Gq {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R:=-f-g-Ic a4 a6 f g*B0 (Ht a4 a6 f g) 1
def G9 {σ:Type*} (a4 a6:R) (f g:Ab σ R):Ab σ R:=D2 (Gq a4 a6 f g) (_a (R:=R))
def _gx (a4 a6:R):Ab (Fin 2) R:=G9 a4 a6 (Bs 0) (Bs 1)
lemma _p (a4 a6:R):C1 (Fv a4 a6)=0:=by rw[<- C2,Gc,Gd]
lemma J1 {σ:Type*} (a4 a6:R) {f g:Ab σ R} (hf:Bv f=0) (hg:Bv g=0):Bv (H8 a4 a6 f g)=1/\Bv (I1 a4 a6 f g)=0/\Bv (J9 a4 a6 f g)=0/\Bv (Ht a4 a6 f g)=1/\Bv (Gq a4 a6 f g)=0/\Bv (G9 a4 a6 f g)=0:=by
 have o:=C3 hf _ (_p a4 a6);have e:=C3 hg _ (_p a4 a6)
 have hl:Bv (I1 a4 a6 f g)=0:=by simp[I1,Ii,hf,hg,e]
 have b:Bv (Gq a4 a6 f g)=0:=by simp[Gq,Ic,hf,hg,hl]
 exact ⟨by simp[H8,hf,o,e],hl,by simp[J9,o,hf],by simp[Ht,hl],b,C3 b _ _r⟩
lemma _1 (a4 a6:R):Bv (H8 a4 a6 (Bs (0:Fin 2)) (Bs 1))=1/\Bv (I1 a4 a6 (Bs (0:Fin 2)) (Bs 1))=0/\Bv (J9 a4 a6 (Bs (0:Fin 2)) (Bs 1))=0/\Bv (Ht a4 a6 (Bs (0:Fin 2)) (Bs 1))=1/\Bv (Gq a4 a6 (Bs (0:Fin 2)) (Bs 1))=0/\Bv (_gx a4 a6)=0:=J1 a4 a6 (B7 (R:=R) (0:Fin 2)) (B7 1)
lemma _fv {S:Type*} [Ae S] (f:R →+* S) (a4 a6:R):Bx f (_gx a4 a6)=_gx (f a4) (f a6):=by
 have u:=_1 a4 a6;set e:M2 R:=Bs 0;set s:M2 R:=Bs 1;set b:M2 S:=Bs 0;set r:M2 S:=Bs 1
 have y:Bx f (D2 e (Fv a4 a6))=D2 b (Fv (f a4) (f a6)):=by rw[C9 (C0 0),_eG,Cf]
 have v:Bx f (D2 s (Fv a4 a6))=D2 r (Fv (f a4) (f a6)):=by rw[C9 (C0 1),_eG,Cf]
 have b3:Bx f (H8 a4 a6 e s)=H8 (f a4) (f a6) b r:=by dsimp[H8];simp only[Ak,Al,An,Aj,Am,e,s,b,r,Cf,Cg];rw[y,v]
 have b2:Bx f (Ii a4 a6 e s)=Ii (f a4) (f a6) b r:=by dsimp[Ii];simp only[Ak,Al,Aj,Am,e,s,b,r,Cf,Cg];rw[v]
 have o:Bx f (I1 a4 a6 e s)=I1 (f a4) (f a6) b r:=by rw[I1,I1,Aj,b2,_C f _ u.1,b3]
 have b1:Bx f (J9 a4 a6 e s)=J9 (f a4) (f a6) b r:=by dsimp[J9];simp only[Al,Aj,o,e,b,Cf];rw[y]
 have b5:Bx f (Ht a4 a6 e s)=Ht (f a4) (f a6) b r:=by simp only[Ht,Al,An,Aj,Am,Cg,o]
 have b4:Bx f (Ic a4 a6 e s)=Ic (f a4) (f a6) b r:=by simp only[Ic,Al,Aj,Am,Cg,Ar,o,b1]
 have b0:Bx f (Gq a4 a6 e s)=Gq (f a4) (f a6) b r:=by rw[Gq,Gq,Al,Al,Ap,Aj,Cf,Cf,b4,_C f _ u.2.2.2.1,b5]
 rw[_gx,_gx,G9,G9,C9 (Cz u.2.2.2.2.1),Jh,b0]
lemma _I (a4 a6:R) {f g:Aa R} (hf:C1 f=0) (hg:C1 g=0):Bw ![f,g] (_gx a4 a6)=G9 a4 a6 f g:=by
 have v:=_1 a4 a6;set u:M2 R:=Bs 0;set s:M2 R:=Bs 1
 have y:∀ i:Fin 2,Bv (![f,g] i)=0:=by intro i;fin_cases i<;>assumption
 have b:=_d y
 have e:Bw ![f,g] u=f:=by simpa[u] using B9 b 0
 have b0:Bw ![f,g] s=g:=by simpa[s] using B9 b 1
 have hC:∀ r:R,Bw ![f,g] (Bt r)=Bt r:=fun r=>Ca r
 have h1:Bw ![f,g] (1:M2 R)=1:=by rw[<- Cj b,An]
 have b2:Bw ![f,g] (D2 u (Fv a4 a6))=D2 f (Fv a4 a6):=by rw[_b b (B7 0),e]
 have b1:Bw ![f,g] (D2 s (Fv a4 a6))=D2 g (Fv a4 a6):=by rw[_b b (B7 1),b0]
 have b6:Bw ![f,g] (H8 a4 a6 u s)=H8 a4 a6 f g:=by simp only[H8,Cb b,Cc b,Cd b,Ce b,h1,e,hC,b2,b1]
 have b5:Bw ![f,g] (Ii a4 a6 u s)=Ii a4 a6 f g:=by simp only[Ii,Cb b,Cc b,Cd b,Ce b,e,b0,hC,b1]
 have o:Bw ![f,g] (I1 a4 a6 u s)=I1 a4 a6 f g:=by rw[I1,I1,Cd b,b5,_V b y _ v.1,b6]
 have b4:Bw ![f,g] (J9 a4 a6 u s)=J9 a4 a6 f g:=by simp only[J9,Cc b,Cd b,b2,o,e]
 have b8:Bw ![f,g] (Ht a4 a6 u s)=Ht a4 a6 f g:=by simp only[Ht,Cc b,Cd b,Ce b,h1,hC,o]
 have b7:Bw ![f,g] (Ic a4 a6 u s)=Ic a4 a6 f g:=by simp only[Ic,Cc b,Cd b,Ce b,hC,o,b4]
 have b3:Bw ![f,g] (Gq a4 a6 u s)=Gq a4 a6 f g:=by rw[Gq,Gq,Cc b,Cc b,<- Cj b,Ap,Cj b,Cd b,e,b0,b7,_V b y _ v.2.2.2.1,b8]
 rw[_gx,G9,G9,_b b v.2.2.2.2.1,b3]
lemma _4 (a4 a6:R):Bw ![0,(X:Aa R)] (_gx a4 a6)=X:=by
 rw[_I a4 a6 (by simp) (by simp)];have b1:=_p a4 a6;have b0:D2 (0:Aa R) (Fv a4 a6)=0:=C6 b1;have y:D2 (X:Aa R) (Fv a4 a6)=Fv a4 a6:=Dp _;set r:Aa R:=1+C a6*Fv a4 a6^2;set ln:Aa R:=X^2+Fv a4 a6-C a4*Fv a4 a6^2
 have b5:H8 a4 a6 (0:Aa R) X=r:=by dsimp[H8,r];rw[b0,y];change 1-0+C a4*0*_+C a6*_=_;ring
 have b4:Ii a4 a6 (0:Aa R) X=ln:=by dsimp[Ii,ln];rw[y];change 0^2+0*X+X^2+_-C a4*_=_;ring
 have b2:r*B0 r 1=1:=Ch r 1 (by change C1 r=1;simp[r,b1]);set b:=I1 a4 a6 (0:Aa R) X;set o:=Ht a4 a6 (0:Aa R) X
 have e:X*b=Fv a4 a6:=by dsimp[b,I1];rw[b5,b4];linear_combination -B0 r 1*(by dsimp[r,ln];linear_combination Fw a4 a6:Fv a4 a6*r=X*ln)+Fv a4 a6*b2
 have v:Bv b=0:=by change C1 b=0;simpa[Dl,C2,Gc,_fc] using Ai (D1 1) e
 have u:X^2*o=b*(1-X:Aa R):=by
  apply J2
  have h1:X*(X^2*o)=X^3-C a4*X*(X*b)^2-C a6*(X*b)^3:=by dsimp[o,Ht];change X*(X^2*(1-C a4*b^2-C a6*b^3))=_;ring
  rw[h1,e];linear_combination -Fw a4 a6-(1-X:Aa R)*e
 have s:Gq a4 a6 (0:Aa R) X=_a:=by
  have b3:o*B0 o 1=1:=Ch o 1 (by dsimp[o,Ht];simp[show Bv (I1 a4 a6 (0:Aa R) X)=0 from v])
  have h2:o*(_a+X)=-b:=by linear_combination (1-X:Aa R).invOfUnit 1*(o*(by linear_combination _e (R:=R):(_a+X:Aa R)*(1-X)=-X^2)-u)-(o*(_a+X)+b)*D0 (1-X:Aa R) 1 (by simp)
  have b6:Ic a4 a6 (0:Aa R) X=b:=by dsimp[Ic,J9];rw[b0];ring
  dsimp[Gq];rw[b6];linear_combination -B0 o 1*h2+(_a+X)*b3
 rw[G9,s,Gy]
lemma _7 (a4 a6:R):Fu a4 a6*Dz R (Fv a4 a6)=3*X^2+Fv a4 a6-C a4*(Fv a4 a6)^2:=by
 set w:=Fv a4 a6;have hw:=Fw a4 a6;have qa:=Ai (Dz R) hw;simp only[Al,Ak,Fj,A1,derivative_pow,derivative_X,derivative_C,Av,Ax,Az,Nat.cast_ofNat] at qa
 have qb:C (2*a4)=2*C a4:=by rw[Aj,Ar]
 have qe:C (3*a6)=3*C a6:=by rw[Aj,Ar]
 dsimp[Fu];rw[qb,qe];linear_combination qa
lemma Kp {R S:Type*} [Ae R] [Algebra ℚ R] [Ae S] [Algebra ℚ S] (φ:R →ₐ[ℚ] S) (a4 a6:R):C8 φ.toRingHom (Fz a4 a6)=Fz (φ a4) (φ a6):=by rw[Fz,Fz,_dZ,Fx];rfl
set_option maxHeartbeats 800000 in
lemma Hm:D2 (_gx Gf Gg) (Fz Gf Gg)=D2 (Bs (0:Fin 2)) (Fz Gf Gg)+D2 (Bs (1:Fin 2)) (Fz Gf Gg):=by
 set S:=M2 Gj;set s:S:=Bs 0;set y:S:=Bs 1;set w1:S:=D2 s (Fv Gf Gg);set w2:S:=D2 y (Fv Gf Gg);set ld:S:=H8 Gf Gg s y;set ln:S:=Ii Gf Gg s y;set b:S:=I1 Gf Gg s y;set nu:S:=J9 Gf Gg s y;set o:S:=Ht Gf Gg s y;set b6:S:=Ic Gf Gg s y;set r:S:=Gq Gf Gg s y;set w3:S:=b*r+nu;have b2:=_1 Gf Gg;set v:S:=Bt Gf;set b0:S:=Bt Gg;have d1:Dv s:=C0 0;have g2:Dv y:=C0 1
 have e4:∀ {u:S} (hu:Dv u),D2 u (Fv Gf Gg)=u^3+u*D2 u (Fv Gf Gg)-v*u*D2 u (Fv Gf Gg)^2-b0*D2 u (Fv Gf Gg)^3 :=
  fun hu=>by have h:=Ai (Dn hu) (Fw Gf Gg);simp only[Al,Ak,Aj,Am,C4,Dq hu,Dr] at h;exact h
 have c6:=e4 d1;have c5:=e4 g2
 have d7:w1-w2=b*(s-y):=by
  have h1:(w1-w2)*ld=(s-y)*ln:=by dsimp[ld,ln,H8,Ii];linear_combination c6-c5
  dsimp[b,I1];linear_combination ld.invOfUnit 1*h1-(w1-w2)*Ch ld 1 (by simpa using b2.1)
 have b3:b*s+nu=w1:=by dsimp[nu,J9,w1,s];ring
 have d4:b*y+nu=w2:=by linear_combination b3+d7
 have b8:o*o.invOfUnit 1=1:=Ch _ _ (by simpa using b2.2.2.2.1)
 have g0:o*(s+y+r)=-b6:=by dsimp[r,Gq];linear_combination -b6*b8
 set pC:=Ef (R:=S);set pX:Ad S:=Ee;set L:Ad S:=pC b*pX+pC nu;set P:Ad S:=pX^3+pX*L-pC v*pX*L^2-pC b0*L^3-L;set Q:Ad S:=pC o*(pX-pC s)*(pX-pC y)*(pX-pC r)
 have e3:s-y≠0:=fun h=>by
  have hc:=Ai (Bu (E9 0 1)) h
  have g4:E9 (0:Fin 2) 1≠E9 1 1:=fun e=>by have:=Ai (fun f=>f 0) e;simp at this
  simp[s,y,Cl,g4] at hc
 have f5:P=Q:=by
  set A:S:=(nu-b-v*nu^2-3*b0*b*nu^2)-o*(s*y+s*r+y*r);set B:S:=(-nu-b0*nu^3)+o*(s*y*r)
  have c1:P-Q=pC A*pX+pC B:=by
   have hq:-o*(s+y+r)=b6:=by linear_combination -g0
   have hP:P=pC o*pX^3+pC b6*pX^2+pC (nu-b-v*nu^2-3*b0*b*nu^2)*pX+pC (-nu-b0*nu^3):=by dsimp[P,L,o,b6,Ht,Ic];rw[show Bt (2*Gf)=(2:S)*v by rw[Aj,Ar],show Bt (3*Gg)=(3:S)*b0 by rw[Aj,Ar]];simp only[pC,Al,Aj,Ap,Am,An,Ar];ring
   have hQ:Q=pC o*pX^3+pC (-o*(s+y+r))*pX^2+pC (o*(s*y+s*r+y*r))*pX+pC (-(o*(s*y*r))):=by dsimp[Q];simp only[pC,Ak,Aj,Ap];ring
   rw[hP,hQ,hq];dsimp[A,B];simp only[pC,Ak,Al,Ap];ring
  have f2:∀ z w,b*z+nu=w->w=z^3+z*w-v*z*w^2-b0*w^3->Q.eval z=0->A*z+B=0:=fun z w hl hw hqz=>by
   have h1:(P-Q).eval z=0:=by simp only[El,hqz,sub_zero,P,L,pC,pX,Ek,Em,En,Eo,Ep];rw[hl];linear_combination -hw
   rw[c1] at h1;simpa[pC,pX] using h1
  have d3:=f2 s w1 b3 c6 (by simp[Q,pC,pX]);have f8:=f2 y w2 d4 c5 (by simp[Q,pC,pX]);have hA:A=0:=(Br.mp (by linear_combination d3-f8:A*(s-y)=0)).resolve_right e3
  have hB:B=0:=by rw[hA,Aw,Ay] at d3;exact d3
  rw[hA,hB,Ao,Aw,Ax] at c1;exact A2.mp c1
 have c4:w3=r^3+r*w3-v*r*w3^2-b0*w3^3:=by have h:=Ai (ZF r) f5;simp only[P,Q,L,pC,pX,El,Ek,Em,En,Eo,Ep,Ba,Av] at h;change r^3+r*w3-v*r*w3^2-b0*w3^3-w3=0 at h;linear_combination -h
 have e8:w3=D2 r (Fv Gf Gg):=_2 Gf Gg b2.2.2.2.2.1
  (by rw[show w3=b*r+nu from rfl,Ak,Aj,b2.2.1,Aw,Ay,b2.2.2.1]) c4
 have e6:∀ {u:S} (hu:Dv u),D2 u (Fu Gf Gg)=1-u+2*v*u*D2 u (Fv Gf Gg)+3*b0*D2 u (Fv Gf Gg)^2:=fun hu=>by dsimp[Fu];rw[<- C4 hu];simp only[Ak,Al,An,Aj,Am,C4,Dq hu,Dr,Ar];rfl
 have b7:=Cz b2.2.2.2.2.1;set b1:S:=D2 s (Fu Gf Gg);set c3:S:=D2 r (Fu Gf Gg);have f0:b1=1-s+2*v*s*w1+3*b0*w1^2:=e6 d1
 have d5:c3=1-r+2*v*r*w3+3*b0*w3^2:=by rw[e8];exact e6 b7
 have e7:=Ai Eg f5
 have f4:∀ z:S,(Eg P).eval z=(3*z^2+(b*z+nu)-v*(b*z+nu)^2)-b*(1-z+2*v*z*(b*z+nu)+3*b0*(b*z+nu)^2):=fun z=>by
  have g1:Eg L=pC b:=by simp[L,pC,pX]
  have g3:Eg P=3*pX^2+L+pX*pC b-pC v*L^2-pC v*pX*(2*L*pC b)-pC b0*(3*L^2*pC b)-pC b:=by dsimp[P];simp only[Al,Ak,A3,A4,A0,Eh,Ei,show Eg pX=1 from Ej,g1,pC];ring
  rw[g3];dsimp[L,pC,pX];simp only[El,Ek,Em,En,Eo,Ep,Et];ring
 have f3:∀ z:S,(Eg Q).eval z=o*((z-y)*(z-r)+(z-s)*(z-r)+(z-s)*(z-y)):=fun z=>by dsimp[Q,pC,pX];simp only[Al,Eh,Ei,Ej,Ek,Em,El,Eo,Ep,Er,Es];ring
 set d0:=B1 Gj (0:Fin 2);have b5:d0 s=1:=Cu;have b4:d0 y=0:=Cv (by decide)
 have e2:d0 w1=D2 s (Dz Gj (Fv Gf Gg)):=by rw[show w1=D2 s (Fv Gf Gg) from rfl,_f 0 (B7 0),b5,Az]
 have c2:b1*d0 w1=3*s^2+w1-v*w1^2:=by have h:=Ai (Dn d1) (_7 Gf Gg);simp only[Aj,Al,Ak,Am,Ar,C4,Dq d1,Dr] at h;rw[e2];exact h
 have c7:d0 nu=-d0 b*y:=by
  have h:=Ai d0 d4
  have f9:d0 w2=0:=by rw[show w2=D2 y (Fv Gf Gg) from rfl,_f 0 (B7 1),b4,Av]
  simp only[Ak,Fj,A1,b4,f9,Av,Ay] at h;linear_combination h
 have d8:d0 w1-b=(s-y)*d0 b:=by have h:=Ai d0 b3;simp only[Ak,Fj,A1,b5,Az] at h;linear_combination -h+c7
 have c0:o*(s-r)=b1*d0 b:=by have h1:=Ai (ZF s) e7;rw[f4 s,b3,f3 s,<- f0,<- c2] at h1;exact A2.mp ((Br.mp (by linear_combination -h1+b1*d8:(o*(s-r)-b1*d0 b)*(s-y)=0)).resolve_right e3)
 have e1:d0 w3=b*d0 r+(r-y)*d0 b:=by have h:d0 w3=d0 (b*r+nu):=rfl;simp only[Ak,Fj,A1] at h;linear_combination h+c7
 have e9:d0 b*(r-y)*(b1*d0 r+c3)=0:=by
  have h:=Ai d0 c4;simp only[Al,Ak,Fj,Derivation.leibniz_pow,A1,show d0 v=0 from Cw,show d0 b0=0 from Cw,Av,Ax] at h;have h1:=Ai (ZF r) e7;rw[f4 r,f3 r] at h1;change (3*r^2+w3-v*w3^2)-b*(1-r+2*v*r*w3+3*b0*w3^2)=_ at h1;rw[<- d5] at h1
  have hG:(3*r^2+w3-v*w3^2)*d0 r-c3*d0 w3=0:=by rw[d5];linear_combination -h
  linear_combination -hG+d0 r*h1-c3*e1-d0 r*(r-y)*c0
 have ha:Bz ![0,(X:Aa Gj)]:=Cx
 have f1:D2 (Bw ![0,(X:Aa Gj)] r) (_a (R:=Gj))=X:=by have hf:=_4 Gf Gg;rwa[_gx,G9,_b ha b2.2.2.2.2.1] at hf
 have b9:d0 b≠0:=fun hz=>by rw[hz,Av] at c0;have f7:r=s:=(A2.mp (by linear_combination o.invOfUnit 1*c0-(s-r)*b8)).symm;have h1:=f1;rw[f7,B9 ha 0] at h1;simp only[Fk,C6 _r] at h1;have:=Ai (D1 1) h1;simp at this
 have f6:r-y≠0:=fun hz=>by
  have h1:=f1;rw[A2.mp hz,B9 ha 1] at h1;simp only[Fl,Fk,Dp] at h1
  have h2:(1-X:Aa Gj)*X=-X:=by simpa[h1] using _e (R:=Gj)
  have h3:(1:Gj)=-1:=by simpa[sub_mul,Dl] using Ai (D1 1) h2
  have h4:=Ai (Zs (0:Fin 2->ℚ)) h3;norm_num at h4
 have c9:=(Br.mp e9).resolve_left (mul_ne_zero b9 f6)
 have e5:∀ {u:S} (hu:Dv u),D2 u (Fu Gf Gg)*D2 u (Ft Gf Gg)=1:=fun hu=>by rw[<- Dt hu,Fy,<- C4 hu,An]
 set c8:S:=D2 s (Ft Gf Gg);set d9:S:=D2 r (Ft Gf Gg)
 have d6:d9*d0 r=-c8:=by linear_combination c8*d9*c9-d9*d0 r*e5 d1-c8*e5 b7
 apply _O
 . rw[_b ha b2.2.2.2.2.2,_4,Cb ha,_b ha (B7 0),_b ha (B7 1),B9 ha 0,B9 ha 1];simp[C6 (F6 Gf Gg)]
 . have hl:d0 (D2 (_gx Gf Gg) (Fz Gf Gg))=c8:=by
    rw[_gx,G9,<- C5 _l b7,_f 0 b2.2.2.2.2.1,Dm _l,F8,Gs,<- C4 b7,Ap,C4 b7];change -d9*d0 r=c8;linear_combination -d6
   have hr:d0 (D2 s (Fz Gf Gg)+D2 y (Fz Gf Gg))=c8:=by rw[Ak,_f 0 (B7 0),_f 0 (B7 1),F8,b5,b4,Az,Av,Ax]
   rw[hl,hr]
abbrev G2 (R:Type*) [Ae R]:M2 R:=Bs 0+Bs 1+Bs 0*Bs 1
lemma Hc {R:Type*} [Ae R] [Algebra ℚ R] (a4 a6:R):D2 (_gx a4 a6) (Fz a4 a6)=D2 (Bs (0:Fin 2)) (Fz a4 a6)+D2 (Bs (1:Fin 2)) (Fz a4 a6):=by set φ:Gj →ₐ[ℚ] R:=Ec ![a4,a6];have h:=Ai (Bx φ.toRingHom) Hm;rw[C9 (Cz (_1 Gf Gg).2.2.2.2.2),Ak,C9 (C0 0),C9 (C0 1),_fv,Kp φ,Cf,Cf] at h;simpa[φ,Gf,Gg,Ed] using h
lemma _9 {R:Type*} [Ae R] [Algebra ℚ R]:D2 (G2 R) (F0 R)=D2 (Bs (R:=R) (0:Fin 2)) (F0 R)+D2 (Bs (R:=R) (1:Fin 2)) (F0 R):=by
 set S:=M2 R;set s:S:=Bs 0;set r:S:=Bs 1;set G:S:=G2 R
 have o:Bv G=0:=by simp[G,G2]
 apply _O
 . have b:Bz ![0,(X:Aa R)]:=Cx;rw[_b b o]
   conv_rhs=>rw[Cb b]
   rw[_b b (B7 0),_b b (B7 1)];simp only[G,G2,Cb b,Cd b,B9 b 0,B9 b 1,Fk,Fl,Ay,Aw,Ax,C6 F7]
 . rw[_f 0 o]
   conv_rhs=>rw[Ak]
   rw[_f 0 (B7 0),_f 0 (B7 1)]
   have v:B1 R 0 G=1+r:=by simp[G,G2,r,Fj,Cu,Cv (by decide:(1:Fin 2)≠0)]
   rw[v,Cu,Cv (by decide:(1:Fin 2)≠0),Az,Av,Ax]
   have e:∀ {u:S} (hu:Dv u),(1+u)*D2 u (Dz R (F0 R))=1:=fun hu=>by have h:=Ai (Dn hu) (F9 (R:=R));simp only[Aj,Ak,An,C4,Dq hu] at h;exact h
   have h1:=e (u:=s) (C0 0);have h2:=e (u:=G) (Cz o);rw[show 1+G=(1+s)*(1+r) by dsimp[G,G2,s,r];ring] at h2;linear_combination -D2 G (Dz R (F0 R))*(1+r)*h1+D2 s (Dz R (F0 R))*h2
lemma J0 {R:Type*} [Ae R] [Algebra ℚ R] {σ:Type*} (a4 a6:R) {f g:Ab σ R} (hf:Bv f=0) (hg:Bv g=0) (h:(Fz a4 a6).subst f=(Fz a4 a6).subst g):f=g:=by
 have r:Dv f:=Cz hf;have o:Dv g:=Cz hg;have e:Dv (Fz a4 a6):=Cy (F6 a4 a6);set b:=(Fz a4 a6).substInvOfIsUnit (Gb a4 a6);have hi:b.subst (Fz a4 a6)=X:=subst_substInvOfIsUnit_left (Fz a4 a6) (F6 a4 a6) (Gb a4 a6)
 calc f=D2 f X:=(Dq r).symm
  _=D2 f (D2 (Fz a4 a6) b):=by rw[hi]
  _=D2 (D2 f (Fz a4 a6)) b:=C5 e r b
  _=D2 (D2 g (Fz a4 a6)) b:=by rw[h]
  _=D2 g (D2 (Fz a4 a6) b):=(C5 e o b).symm
  _=D2 g X:=by rw[hi]
  _=g:=Dq o
lemma _c6 {R:Type*} [Ae R] [Algebra ℚ R] (a4 a6:R):D2 (Bs (R:=R) (0:Fin 2)+Bs (R:=R) (1:Fin 2)+Bs (R:=R) (0:Fin 2)*Bs (R:=R) (1:Fin 2)) (F1 a4 a6)=Bw
   ![D2 (Bs (R:=R) (0:Fin 2)) (F1 a4 a6),D2 (Bs (R:=R) (1:Fin 2)) (F1 a4 a6)]
   (_gx a4 a6):=by
 set G:M2 R:=Bs 0+Bs 1+Bs 0*Bs 1;set s:=D2 (Bs (R:=R) (0:Fin 2)) (F1 a4 a6);set r:=D2 (Bs (R:=R) (1:Fin 2)) (F1 a4 a6)
 have o:Bv G=0:=by simp[G]
 have e:∀ i:Fin 2,Bv (![s,r] i)=0:=fun i=>by fin_cases i<;>exact C3 (B7 _) _ (F5 a4 a6)
 have b:=_d e
 apply J0 a4 a6 (C3 o _ (F5 a4 a6))
  (Ck b e (_1 a4 a6).2.2.2.2.2)
 rw[<- C5 (F4 a4 a6) (Cz o),F2,<- _b b (_1 a4 a6).2.2.2.2.2,Hc,Cb b,_b b (B7 0),_b b (B7 1),B9 b 0,B9 b 1];simp only[Fk,Fl,s,r];rw[<- C5 (F4 a4 a6) (C0 0),<- C5 (F4 a4 a6) (C0 1),F2];exact _9
def _g2 (a4 a6:R):ℕ->Aa R
|0=>0
|m+1=>Bw ![_g2 a4 a6 m,X] (_gx a4 a6)
lemma Hf (a4 a6:R):_g2 a4 a6 0=0:=rfl
lemma _N (a4 a6:R) (m:ℕ):_g2 a4 a6 (m+1)=Bw ![_g2 a4 a6 m,X] (_gx a4 a6):=rfl
lemma Kk (a4 a6:R):_g2 a4 a6 1=X:=by rw[_N,Hf,_4]
lemma _ca (a4 a6:R):∀ m:ℕ,C1 (_g2 a4 a6 m)=0
|0=>by simp[Hf]
|m+1=>by
 rw[_N]
 have ha0:∀ i:Fin 2,Bv (![_g2 a4 a6 m,(X:Aa R)] i)=0:=fun i=>by fin_cases i;exact _ca a4 a6 m;exact C7
 exact Ck (_d ha0) ha0 (_1 a4 a6).2.2.2.2.2
abbrev Kv:=@_ca
lemma _q (a4 a6:R) (m:ℕ):Dv (_g2 a4 a6 m):=Cy (Kv a4 a6 m)
lemma _f2 {S:Type*} [Ae S] (f:R →+* S) (a4 a6:R):∀ m:ℕ,C8 f (_g2 a4 a6 m)=_g2 (f a4) (f a6) m
|0=>by simp[Hf]
|m+1=>by
 rw[_N,_N]
 have ha0:∀ i:Fin 2,Bv (![_g2 a4 a6 m,(X:Aa R)] i)=0:=fun i=>by fin_cases i;exact Kv a4 a6 m;exact C7
 rw[I4 f (_d ha0),_fv];congr 1;funext i;fin_cases i
 . simpa using _f2 f a4 a6 m
 . simp
lemma _df {S:Type*} [Ae S] [Algebra ℚ S] (a4 a6:S):∀ m:ℕ,(Fz a4 a6).subst (_g2 a4 a6 m)=(m:Aa S)*Fz a4 a6
|0=>by rw[Hf,C6 (F6 a4 a6)];simp
|m+1=>by
 rw[_N]
 have ha0:∀ i:Fin 2,Bv (![_g2 a4 a6 m,(X:Aa S)] i)=0:=fun i=>by fin_cases i;exact Kv a4 a6 m;exact C7
 have ha:=_d ha0;rw[<- _b ha (_1 a4 a6).2.2.2.2.2,Hc,Cb ha,_b ha (B7 0),_b ha (B7 1),B9 ha 0,B9 ha 1];simp only[Fk,Fl,Dp,_df a4 a6 m,Fp,Fq];ring
lemma _P {S:Type*} [Ae S] [Algebra ℚ S]:∀ m:ℕ,(F0 S).subst ((1+X:Aa S)^m-1)=(m:Aa S)*F0 S
|0=>by simp[C6 F7]
|m+1=>by
 set g:Aa S:=(1+X:Aa S)^m-1
 have hg0:C1 g=0:=by simp[g]
 have e:∀ i:Fin 2,Bv (![g,(X:Aa S)] i)=0:=fun i=>by fin_cases i;exact hg0;exact C7
 have b:=_d e;have h:=Ai (Bw ![g,X]) (_9 (R:=S));dsimp[G2] at h;rw[_b b (by simp)] at h
 conv_rhs at h=>rw[Cb b]
 rw[_b b (B7 0),_b b (B7 1),Cb b,Cb b,Cd b,B9 b 0,B9 b 1] at h;simp only[Fk,Fl,Dp] at h;rw[show (1+X:Aa S)^(m+1)-1=g+X+g*X by dsimp[g];ring,h];dsimp[g];rw[_P m,Fp,Fq];ring
lemma _b5 {S:Type*} [Ae S] [Algebra ℚ S] (a4 a6:S) (m:ℕ):(F1 a4 a6).subst ((1+X:Aa S)^m-1)=(_g2 a4 a6 m).subst (F1 a4 a6):=by
 set g:Aa S:=(1+X:Aa S)^m-1
 have b:C1 g=0:=by simp[g]
 apply J0 a4 a6 (C3 b _ (F5 a4 a6))
  (C3 (F5 a4 a6) _ (Kv a4 a6 m))
 rw[<- C5 (F4 a4 a6) (Cy b),F2,_P,<- C5 (_q a4 a6 m) (F4 a4 a6),_df,Dt (F4 a4 a6),F2,<- C4 (F4 a4 a6),Aq]
def _x:Gk →+* Gj:=D7 (Int.castRingHom ℚ)
lemma Gw:ZO _x:=MvPolynomial.map_injective _ Int.cast_injective
lemma Gx:ZO (C8 _x):=fun _ _ h=>PowerSeries.ext fun n=>Gw (by simpa[Dx] using Ai (D1 n) h)
@[simp] lemma _ex:_x Gh=Gf:=MvPolynomial.map_X _ 0
@[simp] lemma _ey:_x Gi=Gg:=MvPolynomial.map_X _ 1
def Ja (a4 a6:R):Gk →+* R:=D8 (Int.castRingHom R) ![a4,a6]
@[simp] lemma _ft (a4 a6:R):Ja a4 a6 Gh=a4:=D9 _ _ 0
@[simp] lemma _fu (a4 a6:R):Ja a4 a6 Gi=a6:=D9 _ _ 1
lemma _z (a4 a6:R) (m:ℕ):(Ft a4 a6).subst (_g2 a4 a6 m)*Dz R (_g2 a4 a6 m)=(m:Aa R)*Ft a4 a6:=by
 have hQ:(Ft Gf Gg).subst (_g2 Gf Gg m)*Dz Gj (_g2 Gf Gg m)=(m:Aa Gj)*Ft Gf Gg:=by have h:=Ai (Dz Gj) (_df Gf Gg m);rw[Dm (_q Gf Gg m),F8,Fj,A1,A1,F8,show (m:Aa Gj)=C (m:Gj) by rw[Aq],derivative_C,Av,Ax] at h;exact h
 have hZ:(Ft Gh Gi).subst (_g2 Gh Gi m)*Dz Gk (_g2 Gh Gi m)=(m:Aa Gk)*Ft Gh Gi:=by apply Gx;rw[Aj,Aj,Il _x (_q Gh Gi m),Fx,_f2,_d1,_f2,Aq,_ex,_ey];exact hQ
 have hR:=Ai (C8 (Ja a4 a6)) hZ;rwa[Aj,Aj,Il (Ja a4 a6) (_q Gh Gi m),Fx,_f2,_d1,_f2,Aq,_ft,_fu] at hR
lemma I5 (a4 a6:R) (m:ℕ):D1 1 (_g2 a4 a6 m)=m:=by
 have b:C1 ((Ft a4 a6).subst (_g2 a4 a6 m))=1:=_D (_q a4 a6 m).const (fun _=>Kv a4 a6 m) (Ft a4 a6) (_aM a4 a6)
 have h':=Ai C1 (_z a4 a6 m);rw[Aj,Aj,b,A0,_aM,Az,Aq,<- C2,Dw] at h';simpa using h'
def Ie (a4 a6:R) (p:ℕ):Aa R:=Z9 fun j=>D1 (j*p) (_g2 a4 a6 p)
@[simp] lemma _cY (a4 a6:R) (p j:ℕ):D1 j (Ie a4 a6 p)=D1 (j*p) (_g2 a4 a6 p):=Dk j _
lemma _H {p:ℕ} [CharP R p] (hp:p.Prime) {k:ℕ} (hk:¬ p∣k):Yq (k:R):=by
 have:Fact p.Prime:=⟨hp⟩
 simpa using (isUnit_iff_ne_zero.mpr fun h0=>hk ((ZMod.natCast_eq_zero_iff k p).mp h0)).map (Fo Bl R)
lemma Hn {p:ℕ} [CharP R p] (a4 a6:R):Dz R (_g2 a4 a6 p)=0:=by
 have h:=_z a4 a6 p;rw[show (p:Aa R)=0 by rw[<- Aq C,Fn R p,Ao],Aw] at h
 have qa:(Fu a4 a6).subst (_g2 a4 a6 p)*(Ft a4 a6).subst (_g2 a4 a6 p)=1:=by rw[<- Dt (_q a4 a6 p),Fy,<- C4 (_q a4 a6 p),An]
 rw[<- A0 (Dz R _),<- qa,A7,h,Av]
lemma _as {p:ℕ} [CharP R p] (hp:p.Prime) (a4 a6:R) {n:ℕ} (hn:¬ p∣n):D1 n (_g2 a4 a6 p)=0:=by
 cases n with
|zero=>exact (hn (dvd_zero p)).elim
|succ k =>
 have hd:=Ai (D1 k) (Hn (p:=p) a4 a6);rw[Dw,Ao,<- Nat.cast_add_one] at hd;exact (_H hp hn).mul_left_eq_zero.mp hd
lemma H4 {p:ℕ} [CharP R p] (hp:p.Prime) (a4 a6:R):_g2 a4 a6 p=(Ie a4 a6 p).subst (X^p):=by
 ext n;rw[Dd hp.ne_zero];split_ifs with h
 . simp[_cY,Nat.div_mul_cancel h]
 . exact _as hp a4 a6 h
lemma _h {S:Type*} [Ae S] {f:Aa S} (hf0:C1 f=0):∀ d:ℕ,D1 d (f^d)=(D1 1 f)^d
|0=>by simp
|d+1=>by
 rw[A3,Dy,Ew (d,1)]
 . rw[_h hf0 d,A3]
 . intro p hp hne;have:=E8.mp hp
   by_cases hp2:p.2=0;· rw[hp2,C2,hf0,Av]
   . by_cases hp21:p.2=1;· exfalso;apply hne;ext<;>omega
     . rw[_g hf0 (by omega),Aw]
 . intro hm;exact (hm (E8.mpr rfl)).elim
lemma Gu {p:ℕ} (hp:p.Prime) {d:ℕ} (hd:2≤ d):∃ q:Gk,D1 p ((_g2 Gh Gi p)^d)=(p:Gk)*q:=by
 set S:=Ac (Fin 2) (ZMod p);set e:Gk →+* S:=D7 (Int.castRingHom (ZMod p));have:Fact p.Prime:=⟨hp⟩
 have b0:CharP S p:=⟨fun n=>by rw[<- Aq (D5:ZMod p →+* S),MvPolynomial.C_eq_zero,CharP.cast_eq_zero_iff (ZMod p) p]⟩
 have o:∀ k < p,D1 k (_g2 (D4 0:S) (D4 1) p)=0:=fun k hk=>by
  cases k with
 |zero=>rw[C2];exact Kv _ _ _
 |succ j=>exact _as hp _ _ (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hk)
 have qa:∀ k≤ p,D1 k ((_g2 (D4 0:S) (D4 1) p)^2)=0:=fun k hk=>by
  rw[sq,Dy];refine Ex fun q hq=>?_
  have:=E8.mp hq
  by_cases h1:q.1 < p
  . rw[o q.1 h1,Aw]
  . rw[o q.2 (by have:=hp.two_le;omega),Av]
 have u:e (D1 p ((_g2 Gh Gi p)^d))=0:=by
  have y:C8 e ((_g2 Gh Gi p)^d)=(_g2 (D4 0:S) (D4 1) p)^d:=by rw[Am,_f2,show e Gh=D4 0 from MvPolynomial.map_X _ 0,show e Gi=D4 1 from MvPolynomial.map_X _ 1]
  rw[<- Dx,y];obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le' hd;rw[pow_add,Dy];refine Ex fun q hq=>?_
  have:=E8.mp hq;rw[qa q.2 (by omega),Av]
 set P:Gk:=D1 p ((_g2 Gh Gi p)^d);refine ⟨∑ m∈P.support,Zu m (D6 m P / (p:ℤ)),?_⟩;ext m;have s:=Ai (D6 m) u;rw[MvPolynomial.coeff_zero] at s;dsimp[e] at s;rw[MvPolynomial.coeff_map,eq_intCast] at s;have v:(p:ℤ)∣D6 m P:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp s;rw[show (p:Gk)=D5 (p:ℤ) by simp,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum];simp only[MvPolynomial.coeff_monomial]
 by_cases hmem:m∈P.support
 . rw[Ew m (fun _ _ hbm=>Bf hbm) (fun y'=>(y' hmem).elim),Bg rfl]
   exact (Int.mul_ediv_cancel' v).symm
 . rw[Ex (fun b hb=>Bf (fun (h:b=m)=>hmem (h▸hb))),Av,MvPolynomial.notMem_support_iff.mp hmem]
lemma _bp {p:ℕ} [CharP R p] (hp:p.Prime) (a4 a6:R):D1 p (_g2 a4 a6 p)=D1 (p-1) (Ft a4 a6):=by
 have qb:2≤ p:=hp.two_le;have qa:=Ai (D1 p) (_df Gf Gg p)
 have u:D1 p ((p:Aa Gj)*Fz Gf Gg)=D1 (p-1) (Ft Gf Gg):=by rw[show (p:Aa Gj)=C (p:Gj) by rw[Aq],Dg,Fz,Gl,Dk,Bf hp.ne_zero,<- A7,<- Aq (Y1 ℚ Gj),<- Aj,Bn (Fs.mpr hp.ne_zero),An,A0]
 have v:D1 p ((Fz Gf Gg).subst (_g2 Gf Gg p))=∑ d∈Icc 1 p,D1 d (Fz Gf Gg)*D1 p ((_g2 Gf Gg p)^d):=by
  rw[Da (_q Gf Gg p),Bo _ (s:=Icc 1 p)]
  . exact Ev rfl fun _ _=>rfl
  . intro d hd;simp only[Function.mem_support,A1,ne_eq] at hd;simp only[mem_coe,E2_];constructor
    . by_contra h0;rw[show d=0 by omega,C2,F6,Aw] at hd;exact hd rfl
    . by_contra hgt;rw[_g (Kv Gf Gg p) (by omega),Av] at hd;exact hd rfl
 rw[v,u] at qa
 have e:∑ d∈Icc 1 p,D1 d (Fz Gf Gg)*D1 p ((_g2 Gf Gg p)^d)=D1 p (_g2 Gf Gg p)+(∑ d∈Icc 2 (p-1),D1 d (Fz Gf Gg)*D1 p ((_g2 Gf Gg p)^d))+(p:Gj)^(p-1)*D1 (p-1) (Ft Gf Gg):=by
  rw[<- E5 _ _ (E2_.mpr ⟨Bk,by omega⟩:1∈Icc 1 p),<- E5 _ _ (E4.mpr ⟨by omega,E2_.mpr ⟨by omega,Bk⟩⟩:p∈(Icc 1 p).erase 1),show ((Icc 1 p).erase 1).erase p=Icc 2 (p-1) by ext d;simp only[E4,E2_];omega,Ga,A0,A5,_h (Kv Gf Gg p) p,I5,Fz,Gl,Dk,Bf hp.ne_zero]
  have y:(p:Gj)^p=(p:Gj)*(p:Gj)^(p-1):=by nth_rw 2 [show p=(p-1)+1 by omega];rw[A3,A8]
  have hc:Y1 ℚ Gj (p:ℚ)⁻¹*(p:Gj)=1:=by rw[<- Aq (Y1 ℚ Gj),<- Aj,Bm (Fs.mpr hp.ne_zero),An]
  rw[y];linear_combination ((p:Gj)^(p-1)*D1 (p-1) (Ft Gf Gg))*hc
 rw[e] at qa;set F:ℕ:=(p-1).factorial
 have b:∀ k,_x (D1 k (Ft Gh Gi))=D1 k (Ft Gf Gg):=fun k=>by rw[<- Dx,Fx,_ex,_ey]
 have ht:∀ d∈Icc 2 (p-1),∃ q:Gk,(F:Gj)*(D1 d (Fz Gf Gg)*D1 p ((_g2 Gf Gg p)^d))=_x ((p:Gk)*q):=fun d hd=>by
  have qe:=E2_.mp hd;obtain ⟨q,hq⟩:=Gu hp qe.1;refine ⟨((F / d:ℕ):Gk)*D1 (d-1) (Ft Gh Gi)*q,?_⟩
  have r:(F:Gj)*Y1 ℚ Gj (d:ℚ)⁻¹=((F / d:ℕ):Gj):=by
   have hF:(F:ℚ)=(d:ℚ)*((F / d:ℕ):ℚ):=by exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) qe.2)).symm
   rw[<- Aq (Y1 ℚ Gj) F,<- Aj,hF,A8 (d:ℚ),A7,Bn (Fs.mpr (by omega)),Az,Aq]
  rw[Fz,Gl,Dk,Bf (by omega),<- b,show D1 p ((_g2 Gf Gg p)^d)=_x ((p:Gk)*q) by rw[<- hq,<- Dx,Am (C8 _x),_f2,_ex,_ey]];simp only[Aj,Aq];linear_combination (_x (D1 (d-1) (Ft Gh Gi))*(p:Gj)*_x q)*r
 choose f hf using ht
 set M:Gk:=∑ d∈(Icc 2 (p-1)).attach,f d.1 d.2
 have hM:(F:Gj)*(∑ d∈Icc 2 (p-1),D1 d (Fz Gf Gg)*D1 p ((_g2 Gf Gg p)^d))=_x ((p:Gk)*M):=by rw[mul_sum,Aj,Au,mul_sum,<- sum_attach (Icc 2 (p-1))];exact Ev rfl fun d _=>by rw[hf d.1 d.2,Aj]
 have hZ:(F:Gk)*D1 p (_g2 Gh Gi p)+(p:Gk)*M+(F:Gk)*(p:Gk)^(p-1)*D1 (p-1) (Ft Gh Gi)=(F:Gk)*D1 (p-1) (Ft Gh Gi):=by
  apply Gw;have o:=Ai (fun x=>(F:Gj)*x) qa
  simp only[mul_add] at o;rw[hM,Aj,Aq] at o;simp only[Ak,Aj,Am,Aq,b,show _x (D1 p (_g2 Gh Gi p))=D1 p (_g2 Gf Gg p) by rw[<- Dx,_f2,_ex,_ey]];linear_combination o
 have hR:=Ai (Ja a4 a6) hZ;simp only[Ak,Aj,Am,Aq,show Ja a4 a6 (D1 p (_g2 Gh Gi p))=D1 p (_g2 a4 a6 p) by rw[<- Dx,_f2,_ft,_fu],show Ja a4 a6 (D1 (p-1) (Ft Gh Gi))=D1 (p-1) (Ft a4 a6) by rw[<- Dx,Fx,_ft,_fu],Fn R p,Bc (Nat.sub_ne_zero_of_lt hp.one_lt),Aw,Av,Ax] at hR;exact (_H hp (k:=F) (by rw[hp.dvd_factorial];omega)).mul_left_cancel hR
end
lemma _E {p n:ℕ} (hp:p.Prime) (hn:2≤ n) (hnp:∀ k:ℕ,n≠p^k):∃ a:ℕ,1≤ a/\a < n/\¬ p∣n.choose a:=by
 have:Fact p.Prime:=⟨hp⟩;set k:=padicValNat p n;obtain ⟨m,hm⟩:p^k∣n:=pow_padicValNat_dvd
 have e:¬ p∣m:=fun ⟨r,hr⟩=>by have qa:k+1≤ padicValNat p n:=(padicValNat_dvd_iff_le (by omega)).mp ⟨r,by rw[hm,hr,A3];ring⟩;omega
 have qb:2≤ m:=by
  by_contra hlt
  rcases (by omega:m=0\/m=1) with rfl|rfl
  . simp at hm;omega
  . rw[Az] at hm;exact hnp k hm
 refine ⟨p^k,Nat.one_le_pow k p hp.pos,by rw[hm];nlinarith [Nat.one_le_pow k p hp.pos],fun hchoose=>?_⟩
 have o:((1+Ee:Ad (ZMod p))^n)=(1+Ee^(p^k):Ad (ZMod p))^m:=by rw[hm,A6,add_pow_char_pow,Bd]
 have b:=Ai (fun f:Ad (ZMod p)=>f.coeff (p^k)) o
 rw[Polynomial.coeff_one_add_X_pow] at b
 have hR:((1+Ee^(p^k):Ad (ZMod p))^m).coeff (p^k)=(m:ZMod p):=by
  rw[Bq,Bi];simp only[Bd,Az,<- A6,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow_mul'];rw[Ew 1]
  . simp[Polynomial.coeff_natCast_ite,Nat.choose_one_right]
  . intro j _ hj;simp only[Polynomial.coeff_natCast_ite];split_ifs with h1 h2
    . exfalso;exact hj (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero k hp.ne_zero)) (by omega:p^k*j=p^k*1))
    . simp
    . rfl
  . intro hm';exact (hm' (E1.mpr (by omega))).elim
 rw[hR,(ZMod.natCast_eq_zero_iff _ p).mpr hchoose] at b;exact e ((ZMod.natCast_eq_zero_iff m p).mp b.symm)
section
variable {R:Type*} [Y2 R]
lemma Hp (a b:ℕ):Bu (d2 a b) ((G2 R)^(a+b))=((a+b).choose a:R):=by
 set S:=M2 R;set X0:S:=Bs 0;set y:S:=Bs 1;set e:Fin 2 →₀ ℕ:=d2 a b
 have s:e.degree=a+b:=by rw[Ak Fa,_c,_c]
 have u:Bv (X0+y)=0:=by simp[X0,y]
 have o:∀ k l d,Bu d (X0^k*y^l)=if d=d2 k l then 1 else 0:=fun k l d=>by have h0:X0=B2 (E9 0 1) 1:=rfl;have h1:y=B2 (E9 1 1) 1:=rfl;rw[h0,h1,B3,B3,B4,Bd,Bd,Az,B5,Fb,Fb,A1,A1,Az,Az,eq_comm]
 dsimp[G2];rw[Bi,Au,Ew (a+b)]
 . simp only[Fr,A4,Az,Nat.choose_self,Fq];rw[Bi,Au,Ew a]
   . rw[show ((a+b).choose a:S)=Bt ((a+b).choose a:R) by rw[Aq],A8,Cn,Nat.add_sub_cancel_left,o,Bg rfl,Az]
   . intro k _ hka;rw[show ((a+b).choose k:S)=Bt ((a+b).choose k:R) by rw[Aq],A8,Cn,o,Bf,Av];intro he;have:=Ai (fun f=>f 0) he;simp[e] at this;exact hka this.symm
   . intro hm;exact (hm (E1.mpr (by omega))).elim
 . intro r hr hne
   have qa:r < a+b:=by have:=E1.mp hr;omega
   set t:=a+b-r;rw[show ((a+b).choose r:S)=Bt ((a+b).choose r:R) by rw[Aq],A8,Cn,B6,Ex,Av];intro p hp;have v:=E8.mp hp
   have b0:p.1.degree+p.2.degree=a+b:=by rw[<- Ak Fa,v,s]
   by_cases h2:p.2.degree < 2*t
   . rw[Be,o,Bf,Av];intro hp2
     have:p.2.degree=2*t:=by rw[hp2,Ak Fa,_c,_c];omega
     omega
   . rw[_i u (by omega),Aw]
 . intro hm;exact (hm (E1.mpr (by omega))).elim
lemma Ho (z:Aa R) (hz0:C1 z=0) {a b:ℕ} (ha:1≤ a) (hb:1≤ b):Bu (d2 a b) (D2 (G2 R) z)=((a+b).choose a:R)*D1 (a+b) z+∑ d∈Ico 1 (a+b),D1 d z*Bu (d2 a b) ((G2 R)^d):=by
 set e:Fin 2 →₀ ℕ:=d2 a b
 have o:Bv (G2 R)=0:=by simp[G2]
 have r:e.degree=a+b:=by rw[Ak Fa,_c,_c]
 rw[Db (Cz o),Bo _ (s:=Icc 1 (a+b))]
 . rw[<- E5 _ _ (E2_.mpr ⟨by omega,Bk⟩:a+b∈Icc 1 (a+b)),show (Icc 1 (a+b)).erase (a+b)=Ico 1 (a+b) by ext d;simp only[E4,E2_,E3];omega];simp only[A1];rw[show Bu e ((G2 R)^(a+b))=((a+b).choose a:R) from Hp a b,A8 (D1 (a+b) z)]
 . intro d hd;simp only[Function.mem_support,A1,ne_eq] at hd;simp only[mem_coe,E2_];constructor
   . by_contra h0;rw[show d=0 by omega,C2,hz0,Aw] at hd;exact hd rfl
   . by_contra hgt;rw[_i o (by omega:e.degree < d),Av] at hd;exact hd rfl
lemma _s (z:Aa R) (N:ℕ):∀(i m:ℕ),m < N->D1 m (z^i)=D1 m ((D3 N z:Aa R)^i)
|0,_,_=>by simp
|i+1,m,hm=>by
 rw[A3,A3,Dy,Dy];refine Ev rfl fun p hp=>?_
 have:=E8.mp hp;rw[_s z N i p.1 (by omega),De (by omega)]
lemma G7 (f g:Aa R) (a b:ℕ):Bu (d2 a b) (D2 (Bs (R:=R) (0:Fin 2)) f*D2 (Bs (R:=R) (1:Fin 2)) g)=D1 a f*D1 b g:=by
 rw[B6,Ew (E9 0 a,E9 1 b)]
 . rw[Dc,Dc];simp
 . intro p hp hne;have e:=E8.mp hp
   rw[Dc,Dc];split_ifs with h1 h2
   . exact (hne (Prod.ext (by rw[h1];have:=Ai (fun u=>u 0) e;rw[h2] at this;simp at this;rw[this])
      (by rw[h2];have:=Ai (fun u=>u 1) e;rw[h1] at this;simp at this;rw[this]))).elim
   all_goals simp
 . intro hm;exact (hm (E8.mpr rfl)).elim
lemma Gz (a4 a6:R) (z:Aa R) (hz0:C1 z=0) {a b:ℕ} (ha:1≤ a) (hb:1≤ b):Bu (d2 a b) (Bw ![D2 (Bs (R:=R) (0:Fin 2)) z,D2 (Bs (R:=R) (1:Fin 2)) z] (_gx a4 a6))=∑ i∈Icc 1 a,∑ j∈Icc 1 b,Bu (d2 i j) (_gx a4 a6)*D1 a ((D3 (a+b) z:Aa R)^i)*D1 b ((D3 (a+b) z:Aa R)^j):=by
 set z0:M2 R:=D2 (Bs 0) z;set z1:M2 R:=D2 (Bs 1) z
 have b4:∀ k:Fin 2,Bv (![z0,z1] k)=0:=fun k=>by fin_cases k<;>exact C3 (B7 _) _ hz0
 set e:Fin 2 →₀ ℕ:=d2 a b
 have o:∀ d:Fin 2 →₀ ℕ,Bu e (d.prod fun k n=>(![z0,z1] k)^n)=D1 a (z^(d 0))*D1 b (z^(d 1)):=fun d=>by
  have hp:d.prod (fun k n=>(![z0,z1] k)^n)=z0^(d 0)*z1^(d 1):=by rw[Finsupp.prod_fintype _ _ (fun _=>A4 _),Fin.prod_univ_two];rfl
  rw[hp,(Du (C0 0) z (d 0)).symm,(Du (C0 1) z (d 1)).symm,G7]
 rw[Cr (_d b4)];set r:Ag (Fin 2 →₀ ℕ):=(Icc 1 a ×ˢ Icc 1 b).image (fun p=>E9 (0:Fin 2) p.1+E9 (1:Fin 2) p.2)
 rw[Bo _ (s:=r)]
 . rw[Finset.sum_image (fun p _ q _ heq=>Prod.ext (by simpa using Ai (fun u=>u 0) heq) (by simpa using Ai (fun u=>u 1) heq)),Finset.sum_product]
   refine Ev rfl fun i hi=>Ev rfl fun j hj=>?_
   have qa:=E2_.mp hi;have qb:=E2_.mp hj;simp only[A1,o]
   have b3:(d2 i j) 0=i:=by simp
   have b2:(d2 i j) 1=j:=by simp
   rw[b3,b2,_s z (a+b) i a (by omega),_s z (a+b) j b (by omega),A7]
 . intro d hd;simp only[Function.mem_support,A1,ne_eq] at hd;rw[o d] at hd
   have b1:1≤ d 0:=by by_contra h;rw[show d 0=0 by omega,A4,Dj,Bf (by omega),Aw,Av] at hd;exact hd rfl
   have b0:d 0≤ a:=by by_contra h;rw[_g hz0 (by omega),Aw,Av] at hd;exact hd rfl
   have y:1≤ d 1:=by by_contra h;rw[show d 1=0 by omega,A4,Dj,Bf (by omega),Av,Av] at hd;exact hd rfl
   have v:d 1≤ b:=by by_contra h;rw[_g hz0 (show b < d 1 by omega),Av,Av] at hd;exact hd rfl
   simp only[mem_coe,r,mem_image,mem_product,E2_];exact ⟨(d 0,d 1),⟨⟨b1,b0⟩,⟨y,v⟩⟩,by ext k;fin_cases k<;>simp⟩
lemma _v (a4 a6:R) (z:Aa R) (hz0:C1 z=0) {a b:ℕ} (ha:1≤ a) (hb:1≤ b) (hcongr:Bu (d2 a b) (D2 (G2 R) z)=Bu (d2 a b) (Bw ![D2 (Bs (R:=R) (0:Fin 2)) z,D2 (Bs (R:=R) (1:Fin 2)) z] (_gx a4 a6))) :
 ((a+b).choose a:R)*D1 (a+b) z=(∑ i∈Icc 1 a,∑ j∈Icc 1 b,Bu (d2 i j) (_gx a4 a6)*D1 a ((D3 (a+b) z:Aa R)^i)*D1 b ((D3 (a+b) z:Aa R)^j)) - ∑ d∈Ico 1 (a+b),D1 d z*Bu (d2 a b) ((G2 R)^d):=by
 rw[Ho z hz0 ha hb,Gz a4 a6 z hz0 ha hb] at hcongr;exact eq_sub_of_add_eq hcongr
end
abbrev _fM {R:Type*} [Ae R] (a4 a6:R) (z:Aa R) (N:ℕ):Prop :=
 ∀ i j:ℕ,i+j≤ N->Bu (E9 (0:Fin 2) i+E9 (1:Fin 2) j)
  (D2 (Bs (R:=R) (0:Fin 2)+Bs (R:=R) (1:Fin 2)+Bs (R:=R) (0:Fin 2)*Bs (R:=R) (1:Fin 2)) z)=Bu (E9 (0:Fin 2) i+E9 (1:Fin 2) j)
  (Bw
   ![D2 (Bs (R:=R) (0:Fin 2)) z,D2 (Bs (R:=R) (1:Fin 2)) z]
   (_gx a4 a6))
lemma _af {p n:ℕ} (hp:p.Prime) (hn2:2≤ n) (hnp:∀ k:ℕ,n≠p^k):∃ P:Ac (Fin (n+1)) (ZMod p),∀ {R:Type*} [Ae R] [CharP R p] (a4 a6:R) {N:ℕ} (_hnN:n≤ N) (z:Aa R) (_hz0:C1 z=0) (_hcongr:_fM a4 a6 z N),D1 n z=Eb (Fo Bl R) (fun k:Fin (n+1)=>if k.1=0 then a4 else if k.1=1 then a6 else D1 (k.1-1) z) P:=by
 have:Fact p.Prime:=⟨hp⟩;obtain ⟨a,ha1,haltn,hndvd⟩:=_E hp hn2 hnp
 set b:=n-a;have b3:a+b=n:=Nat.add_sub_cancel' (le_of_lt haltn);have b2:1≤ b:=by omega
 set U:=Ac (Fin (n+1)) (ZMod p);set b0:U:=D4 ⟨0,by omega⟩;set y:U:=D4 ⟨1,by omega⟩;set zu:Aa U:=∑ d∈(Ico 1 n).attach,C (D4 ⟨d.1+1,by have:=(E3.mp d.2).2;omega⟩)*X^d.1;set o:ZMod p:=(n.choose a:ZMod p)⁻¹;set P:U:=D5 o*((∑ i∈Icc 1 a,∑ j∈Icc 1 b,Bu (d2 i j) (_gx b0 y)*D1 a (zu^i)*D1 b (zu^j)) - ∑ d∈(Ico 1 n).attach,D4 ⟨d.1+1,by have:=(E3.mp d.2).2;omega⟩*Bu (d2 a b) ((G2 U)^d.1));refine ⟨P,?_⟩;intro R _ _ a4 a6 N hnN z hz0 hcongr
 set v:Fin (n+1)->R:=fun k=>if k.1=0 then a4 else if k.1=1 then a6 else D1 (k.1-1) z
 set φ:U →+* R:=D8 (Fo Bl R) v
 have qa:C8 φ zu=(D3 n z:Aa R):=by
  ext m;rw[Dx,Eu,Df];dsimp[zu];rw[Au]
  by_cases hm:m∈Ico 1 n
  . rw[Bg (E3.mp hm).2,Ew ⟨m,hm⟩]
    . rw[Dg,Dh,Az];dsimp[φ];rw[D9]
      have b1:m≠0:=by have:=(E3.mp hm).1;omega
      simp[v,b1]
    . intro d _ hdm;rw[Dg,Di,Bf (fun e=>hdm (ZV e.symm)),Av]
    . intro h';exact (h' (Finset.mem_attach _ _)).elim
  . rw[Ex (fun d _=>by rw[Dg,Di,Bf (fun (e:m=d.1)=>hm (e▸d.2)),Av]),Ao]
    split_ifs with hlt
    . have:m=0:=by simp[E3] at hm;omega
      subst this;rw[C2,hz0]
    . rfl
 have u:=_v a4 a6 z hz0 ha1 b2 (hcongr a b (by omega));rw[b3] at u
 have r:(Fo Bl R o)*(n.choose a:R)=1:=by
  simpa[Aj,Aq,An] using Ai (Fo Bl R)
   (Bm (fun h0=>hndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)):o*(n.choose a:ZMod p)=1)
 have s:φ P=Fo Bl R o*((n.choose a:R)*D1 n z):=by
  rw[u];dsimp[P];rw[Aj,show φ (D5 o)=Fo Bl R o from Ea _ _ _];congr 1;rw[Al,Au,Au];congr 1
  . refine Ev rfl fun i _=>?_;rw[Au];refine Ev rfl fun j _=>?_
    rw[Aj,Aj,<- Co,_fv,show φ b0=a4 by dsimp[φ,b0];rw[D9];simp[v],show φ y=a6 by dsimp[φ,y];rw[D9];simp[v],<- Dx,<- Dx,Am (C8 φ),Am (C8 φ),qa]
  . rw[<- sum_attach (Ico 1 n)];refine Ev rfl fun d _=>?_
    have qe:1≤ d.1:=(E3.mp d.2).1;rw[Aj]
    have qb:φ (D4 ⟨d.1+1,by have:=(E3.mp d.2).2;omega⟩)=D1 d.1 z:=by dsimp[φ];rw[D9];simp[v,show d.1≠0 by omega]
    rw[qb,<- Co,Am,G2,G2,Ak,Ak,Aj,Cf,Cf]
 change D1 n z=φ P;rw[s,<- A7,r,A0]
lemma _3 {R:Type*} [Ae R] {p:ℕ} [CharP R p] (hp:p.Prime) (f:Aa R) (m:ℕ):D1 (m*p) (f^p)=(D1 m f)^p:=by
 have:Fact p.Prime:=⟨hp⟩
 have:CharP (Aa R) p:=⟨fun n=>by rw[<- Aq C];exact ⟨fun h=>(CharP.cast_eq_zero_iff R p n).mp (by simpa using Ai C1 h),fun h=>by rw[(CharP.cast_eq_zero_iff R p n).mpr h,Ao]⟩⟩
 set g:Aa R:=Z9 fun k=>D1 (k+(m+1)) f
 have hg:f=X^(m+1)*g+(D3 (m+1) f:Aa R):=PowerSeries.eq_X_pow_mul_shift_add_trunc (m+1) f
 have b:f^p=X^((m+1)*p)*g^p+(D3 (m+1) f:Aa R)^p:=by
  conv_lhs=>rw[hg]
  rw[Bj,Be,<- A6]
 rw[b,Ak,coeff_X_pow_mul',Bf (not_le.mpr (by nlinarith [hp.pos])),Ay]
 have e:(D3 (m+1) f:Aa R)=∑ i∈E6 (m+1),C (D1 i f)*X^i:=by
  ext d;rw[Eu,Df,Au];split_ifs with hd
  . rw[Ew d (fun i _ hid=>by rw[Dg,Di,Bf (Ne.symm hid),Av])
     (fun hm'=>(hm' (E1.mpr hd)).elim)];simp
  . exact (Ex fun i hi=>by have:=E1.mp hi;rw[Dg,Di,Bf (by omega),Av]).symm
 have o:∀(s:Ag ℕ) (u:ℕ->Aa R),(∑ i∈s,u i)^p=∑ i∈s,(u i)^p:=fun s u=>by
  induction s using Finset.induction_on with
 |empty=>simp[Bc hp.ne_zero]
 |insert a s ha ih=>rw[Ey ha,Ey ha,Bj,ih]
 rw[e,o,Au,Ew m]
 . rw[Be,<- Am,<- A6,Dg,Dh,Az]
 . intro i _ him;rw[Be,<- Am,<- A6,Dg,Di,Bf (fun h=>him (Nat.eq_of_mul_eq_mul_right hp.pos h.symm)),Av]
 . intro hm';exact (hm' (E1.mpr (Nat.lt_succ_self m))).elim
lemma _Q {R:Type*} [Ae R] {z:Aa R} (hz0:C1 z=0) (N:ℕ) {j:ℕ} (hj:2≤ j):D1 N (z^j)=D1 N ((D3 N z:Aa R)^j):=by
 set t:Aa R:=(D3 N z:Aa R)
 have b:C1 t=0:=by rw[<- C2,Eu,Df];split_ifs;rwa[C2];rfl
 have h0:D1 N (z^j-t^j)=0:=by
  rw[show z^j-t^j=(z-t)*∑ r∈E6 j,z^r*t^(j-1-r) by rw[A8,geom_sum₂_mul],Dy]
  refine Ex fun q hq=>?_
  have:=E8.mp hq
  by_cases hq2:q.2=0
  . rw[hq2,Au,Ex,Av];intro r hr;have:=E1.mp hr;rw[C2,Aj,Am,Am,hz0,b]
    by_cases hr0:r=0
    . rw[hr0,Nat.sub_zero,A4,A0,Bc (by omega)]
    . rw[Bc hr0,Aw]
  . rw[Al,De (by omega),Ba,Aw]
 exact A2.mp (by rwa[Al] at h0)
lemma _ax {R:Type*} [Ae R] {p:ℕ} [CharP R p] (hp:p.Prime) (a4 a6:R) (hb:D1 p (_g2 a4 a6 p)=1) {k:ℕ} (_hk:1≤ k) {z:Aa R} (hz0:C1 z=0) (hfrob:∀ n≤ p^(k+1),D1 n (z.subst (X^p))=D1 n ((_g2 a4 a6 p).subst z)):D1 (p^k) z^p-D1 (p^k) z=- ∑ j∈Icc 2 (p^k),D1 (j*p) (_g2 a4 a6 p)*D1 (p^k) ((D3 (p^k) z:Aa R)^j)^p:=by
 have b:=Cy hz0;have e:=Nat.one_le_pow k p hp.pos;have r:=hfrob (p^(k+1)) Bk
 have v:D1 (p^(k+1)) (z.subst (X^p))=D1 (p^k) z:=by rw[Dd hp.ne_zero,Bg (by rw[A3];exact dvd_mul_left p _),A3,Nat.mul_div_cancel _ hp.pos];rfl
 have o:(_g2 a4 a6 p).subst z=(Ie a4 a6 p).subst (z^p):=by rw[H4 hp a4 a6,C5 (HasSubst.X_pow hp.ne_zero) b,Du b,Dq b]
 have u:D1 (p^(k+1)) ((_g2 a4 a6 p).subst z)=D1 (p^k) z^p+∑ j∈Icc 2 (p^k),D1 (j*p) (_g2 a4 a6 p)*D1 (p^k) ((D3 (p^k) z:Aa R)^j)^p:=by
  rw[o,Da (Cy (by rw[Am,hz0,Bc hp.ne_zero]:C1 (z^p)=0)),Bo _ (s:=Icc 1 (p^k))]
  . rw[<- E5 _ _ (E2_.mpr ⟨Bk,e⟩:1∈Icc 1 (p^k)),show (Icc 1 (p^k)).erase 1=Icc 2 (p^k) by ext j;simp only[E4,E2_];omega];congr 1
    . simp only[A1,_cY,A0,hb,A5];rw[A3,_3 hp z (p^k)]
    . refine Ev rfl fun j hj=>?_;have qa:=E2_.mp hj
      simp only[A1,_cY];rw[<- A6,A8 p j,A6,A3,_3 hp (z^j) (p^k),_Q hz0 (p^k) qa.1]
  . intro j hj;simp only[Function.mem_support,A1,ne_eq] at hj;simp only[mem_coe,E2_];constructor
    . by_contra h0;rw[show j=0 by omega,_cY,Aw,C2,Kv,Aw] at hj;exact hj rfl
    . by_contra hgt;rw[not_le] at hgt;rw[<- A6] at hj
      rw[_g hz0 (by rw[A3,A8 p j];exact Nat.mul_lt_mul_of_pos_right hgt hp.pos),Av] at hj;exact hj rfl
 rw[v,u] at r;linear_combination -r
abbrev Kw:=@_ax
lemma _eM:Gm 0=0:=by rw[Gm,C2,F5]
lemma _fm:Gm 1=1:=by
 have h:=Ai (D1 1) (F2 Gf Gg);rw[show D1 1 (F0 Gj)=1 by simp[F0,Gl,C2],Da (F4 Gf Gg),finsum_eq_single _ 1] at h
 . simpa[Gm,Ga] using h
 . intro d hd;rcases d with _|_|k
   . rw[C2,F6,zero_smul]
   . exact (hd rfl).elim
   . rw[_g (F5 Gf Gg) (by omega),Bp]
lemma _U {k:ℕ} (hk1:1≤ k) (hk3:k≤ 3):Gm (k+1)=-Gm k:=by
 have hz:=F4 Gf Gg
 have qa:(1+X:Aa Gj)*Dz Gj (F1 Gf Gg)=(Fu Gf Gg).subst (F1 Gf Gg):=by
  have h1:=Ai (fun p=>(1+X:Aa Gj)*Dz Gj p) (F2 Gf Gg)
  rw[Dm hz,F8,F9] at h1
  have qb:(Fu Gf Gg).subst (F1 Gf Gg)*(Ft Gf Gg).subst (F1 Gf Gg)=1:=by rw[<- Dt hz,Fy,<- C4 hz,An]
  linear_combination (Fu Gf Gg).subst (F1 Gf Gg)*h1-(1+X:Aa Gj)*Dz Gj (F1 Gf Gg)*qb
 have b:∀ m≤ 2,D1 m ((Fv Gf Gg).subst (F1 Gf Gg))=0:=fun m hm=>by
  rw[Da hz];refine finsum_eq_zero_of_forall_eq_zero fun d=>?_
  by_cases hd:d≤ 2
  . interval_cases d<;>simp[Gd,_fc,_fd]
  . rw[_g (F5 Gf Gg) (by omega),Bp]
 have o:D1 k ((Fu Gf Gg).subst (F1 Gf Gg))=D1 k (1-F1 Gf Gg):=by
  have hs:(Fu Gf Gg).subst (F1 Gf Gg)=1-F1 Gf Gg+C (2*Gf)*(F1 Gf Gg*(Fv Gf Gg).subst (F1 Gf Gg))+C (3*Gg)*(Fv Gf Gg).subst (F1 Gf Gg)^2:=by dsimp[Fu];rw[<- C4 hz];simp only[Ak,Al,An,Aj,Am,C4,Dq hz,Dr];change 1-F1 Gf Gg+C (2:Gj)*C Gf*F1 Gf Gg*_+C (3:Gj)*C Gg*_=_;ring
  have h1:∑ p∈E7 k,D1 p.1 (F1 Gf Gg)*D1 p.2 ((Fv Gf Gg).subst (F1 Gf Gg))=0:=by
   refine Ex fun p hp=>?_;have:=E8.mp hp
   by_cases h0:p.1=0
   . rw[h0,C2,F5,Aw]
   . rw[b p.2 (by omega),Av]
  have h2:D1 k ((Fv Gf Gg).subst (F1 Gf Gg)^2)=0:=by
   rw[sq,Dy];refine Ex fun p hp=>?_;have:=E8.mp hp
   by_cases h0:p.1≤ 2
   . rw[b p.1 h0,Aw]
   . rw[b p.2 (by omega),Av]
  rw[hs,Ak,Ak,Dg,Dg,Dy,h1,h2];ring
 have h:=Ai (D1 k) qa;rw[o,add_mul,A0,Ak,Al,Dj,Bf (by omega),zero_sub,Dw] at h
 have hX:D1 k (X*Dz Gj (F1 Gf Gg))=(k:Gj)*Gm k:=by
  rcases k with _|m;· omega
  rw[Dl,Dw];change Gm (m+1)*((m:Gj)+1)=_;push_cast;ring
 rw[hX] at h
 have e:((k+1:ℕ):Gj)*Gm (k+1)=((k+1:ℕ):Gj)*(-Gm k):=by change Gm (k+1)*((k:Gj)+1)+(k:Gj)*Gm k=-Gm k at h;push_cast;linear_combination h
 have h':=Ai (fun u=>D5 ((k+1:ℕ):ℚ)⁻¹*u) e
 have hc:D5 ((k+1:ℕ):ℚ)⁻¹*((k+1:ℕ):Gj)=1:=by rw[<- Aq (D5:ℚ →+* Gj),<- Aj,Bm (Fs.mpr (by omega)),An]
 rw[<- A7,<- A7,hc,A0,A0] at h';exact h'
lemma _fn:Gm 2=-1:=by rw[_U Bk (by omega),_fm]
lemma _e7:Gm 3=1:=by rw[_U (by omega) (by omega),_fn,neg_neg]
lemma _eL:Gm 4=-1:=by rw[_U (by omega) Bk,_e7]
end
structure CR (α:Type) where
 z:α
 o:α
 a:α->α->α
 n:α->α
 m:α->α->α
 iz:α->Ah
structure Kc {α:Type} {R:Type*} [Ae R] (c:CR α) where
 ev:α->R
 ez:ev c.z=0
 eo:ev c.o=1
 ea:∀ x y,ev (c.a x y)=ev x+ev y
 en:∀ x,ev (c.n x)=-ev x
 em:∀ x y,ev (c.m x y)=ev x*ev y
 e0:∀ x,c.iz x=true->ev x=0
def Kq {α:Type} (c:CR α) (x y:α):Ah:=c.iz (c.a x (c.n y))
lemma Jq {α:Type} {R:Type*} [Ae R] {c:CR α} (h:Kc (R:=R) c) {x y:α} (heq:Kq c x y=true):h.ev x=h.ev y:=by have h0:=h.e0 _ heq;rw[h.ea,h.en] at h0;exact A2.mp (by rwa[Bh])
def _w {α:Type} {R S:Type*} [Ae R] [Ae S] {c:CR α} (f:R →+* S) (h:Kc (R:=R) c):Kc (R:=S) c where
 ev x:=f (h.ev x)
 ez:=by rw[h.ez,Ao]
 eo:=by rw[h.eo,An]
 ea x y:=by rw[h.ea,Ak]
 en x:=by rw[h.en,Ap]
 em x y:=by rw[h.em,Aj]
 e0 x hx:=by rw[h.e0 x hx,Ao]
def Jx:CR (ZMod 2):={ z:=0,o:=1,a:=fun x y=>⟨(x.val+y.val) % 2,Nat.mod_lt _ (by decide)⟩,n:=id,m:=fun x y=>⟨(x.val*y.val) % 2,Nat.mod_lt _ (by decide)⟩,iz:=fun x=>decide (x.val=0) }
def Ir {R:Type*} [Ae R] [CharP R 2]:Kc (R:=R) Jx where
 ev:=Fo Bl R
 ez:=Ao _
 eo:=An _
 ea x y:=by
  have:Jx.a x y=x+y:=by fin_cases x<;>fin_cases y<;>rfl
  rw[this,Ak]
 en x:=by
  have b:x=-x:=by fin_cases x<;>rfl
  change Fo Bl R x=-(Fo Bl R x)
  conv_lhs=>rw[b]
  rw[Ap]
 em x y:=by
  have:Jx.m x y=x*y:=by fin_cases x<;>fin_cases y<;>rfl
  rw[this,Aj]
 e0 x b:=by
  have:x=0:=by fin_cases x<;>simp_all [Jx]
  rw[this,Ao]
def Jn:CR (ZMod 3):={ z:=0,o:=1,a:=fun x y=>⟨(x.val+y.val) % 3,Nat.mod_lt _ (by decide)⟩,n:=fun x=>⟨(3-x.val) % 3,Nat.mod_lt _ (by decide)⟩,m:=fun x y=>⟨(x.val*y.val) % 3,Nat.mod_lt _ (by decide)⟩,iz:=fun x=>decide (x.val=0) }
def H7 {R:Type*} [Ae R] [CharP R 3]:Kc (R:=R) Jn where
 ev:=Fo Bl R
 ez:=Ao _
 eo:=An _
 ea x y:=by
  have:Jn.a x y=x+y:=by fin_cases x<;>fin_cases y<;>rfl
  rw[this,Ak]
 en x:=by
  have:Jn.n x=-x:=by fin_cases x<;>rfl
  rw[this,Ap]
 em x y:=by
  have:Jn.m x y=x*y:=by fin_cases x<;>fin_cases y<;>rfl
  rw[this,Aj]
 e0 x hx:=by
  have:x=0:=by fin_cases x<;>simp_all [Jn]
  rw[this,Ao]
section
variable {α:Type} {R:Type*} [Y2 R] {c:CR α}
def _W (c:CR α):Af α->Af α->Af α
|[],b=>b|a,[]=>a|x :: xs,y :: ys=>c.a x y :: _W c xs ys
def Hv (c:CR α) (a:Af α):Af α:=a.map c.n
def Hu (c:CR α) (a b:Af α):Af α:=_W c a (Hv c b)
def Jg (c:CR α) (s:α) (a:Af α):Af α:=if c.iz s then [] else a.map (c.m s)
def I9 (c:CR α):Af α->Af α->Af α
|[],_=>[]|x :: xs,b=>_W c (Jg c x b) (c.z :: I9 c xs b)
def Kj (c:CR α):Af α->Ah
|[]=>true|x :: xs=>c.iz x && Kj c xs
def _t (c:CR α):CR (Af α):={ z:=[],o:=[c.o],a:=_W c,n:=Hv c,m:=I9 c,iz:=Kj c }
def G8 (c:CR α):ℕ->Af α->Af α->Af α
|0,_,_|_,[],_=>[]
|k+1,x :: xs,b=>_W c (Jg c x (b.take (k+1))) (c.z :: G8 c k xs b)
def H9 (c:CR α) (K:ℕ) (a:Af α):ℕ->Af α
|0=>[c.o]|j+1=>G8 c K (H9 c K a j) a
def Kt (c:CR α) (K:ℕ) (a b:Af α):Ah:=Kj c ((Hu c a b).take K)
def He:ℕ->Af (Af α)->Af (Af α)
|0,_|_,[]=>[]|k+1,r :: rs=>r.take (k+1) :: He k rs
def Kd (c:CR α) (K:ℕ) (a b:Af (Af α)):Af (Af α):=He K (I9 (_t c) a b)
def Ku (c:CR α) (K:ℕ) (a b:Af (Af α)):Ah:=Kj (_t c) (He K (Hu (_t c) a b))
def Jo (c:CR α) (K:ℕ) (a:Af (Af α)):ℕ->Af (Af α)
|0=>[[c.o]]|j+1=>Kd c K (Jo c K a j) a
def Jd (W:Af α):Af (Af α):=W.map (fun x=>[x])
def Jz (W:Af α):Af (Af α):=[W]
structure I3 (α β:Type) where
 one:β
 add:β->β->β
 neg:β->β
 sub:β->β->β
 sc:α->β->β
 mul:β->β->β
 eq:β->β->Ah
def Kn (c:CR α) (K:ℕ):I3 α (Af α):={ one:=[c.o],add:=_W c,neg:=Hv c,sub:=Hu c,sc:=Jg c,mul:=G8 c K,eq:=Kt c K }
def Ko (c:CR α) (K:ℕ):I3 α (Af (Af α)):={ one:=[[c.o]],add:=_W (_t c),neg:=Hv (_t c),sub:=Hu (_t c),sc:=fun s=>Jg (_t c) [s],mul:=Kd c K,eq:=Ku c K }
def _S (c:CR α) (K:ℕ) (a4 a6:α) (F W:Af α):Ah :=
 let W2:=G8 c K W W;let W3:=G8 c K W2 W;let F3:=G8 c K (G8 c K F F) F
 c.iz (W.getD 0 c.z) &&
 Kt c K (_W c (_W c (Hu c W (G8 c K F W)) (Jg c a4 (G8 c K F W2))) (Jg c a6 W3)) F3
def I8 {β:Type} (t:I3 α β) (c:CR α) (a4 a6:α) (F G W1 W2 Lam Z3 FG:β):Ah :=
 let LD:=t.add (t.add (t.sub t.one F) (t.sc a4 (t.mul F (t.add W1 W2)))) (t.sc a6 (t.add (t.add (t.mul W1 W1) (t.mul W1 W2)) (t.mul W2 W2)));let LN:=t.sub (t.add (t.add (t.add (t.mul F F) (t.mul F G)) (t.mul G G)) W2) (t.sc a4 (t.mul W2 W2));let Nu:=t.sub W1 (t.mul Lam F);let L2:=t.mul Lam Lam;let L3:=t.mul L2 Lam;let CL:=t.sub (t.sub t.one (t.sc a4 L2)) (t.sc a6 L3);let CQ:=t.sub (t.sub Lam (t.sc (c.a a4 a4) (t.mul Lam Nu))) (t.sc (c.a a6 (c.a a6 a6)) (t.mul L2 Nu))
 t.eq (t.mul LD Lam) LN && t.eq (t.mul CL (t.add (t.add Z3 F) G)) (t.neg CQ) && t.eq (t.mul (t.sub t.one Z3) FG) (t.neg Z3)
def _L (c:CR α) (K:ℕ) (a4 a6:α) (F G W1 W2 Lam Z3 FG:Af α):Ah:=I8 (Kn c K) c a4 a6 F G W1 W2 Lam Z3 FG
def It (c:CR α) (K:ℕ) (a4 a6:α) (W:Af α) (Lam Z3 FG:Af (Af α)):Ah:=I8 (Ko c K) c a4 a6 [[],[c.o]] [[c.z,c.o]] (Jd W) (Jz W) Lam Z3 FG
def Jp (c:CR α) (a b:ℕ) (FG:Af (Af α)) (Z:Af α):α :=
 let S1:=(List.range a).foldl (fun acc ki =>
  c.a acc ((List.range b).foldl (fun acc2 kj =>
   c.a acc2 (c.m (c.m ((FG.getD (ki+1) []).getD (kj+1) c.z) ((H9 c (a+1) Z (ki+1)).getD a c.z))
    ((H9 c (b+1) Z (kj+1)).getD b c.z))) c.z)) c.z
 let S2:=(List.range (a+b-1)).foldl (fun acc k =>
  c.a acc (c.m (Z.getD (k+1) c.z)
   (((Jo c (a+b+1) [[c.z,c.o],[c.o,c.o]] (k+1)).getD a []).getD b c.z))) c.z
 c.a S1 (c.n S2)
def Kl (c:CR α) (x:α):ℕ->α|0=>c.o|p+1=>c.m (Kl c x p) x
def Ke (c:CR α) (p m:ℕ) (M Z:Af α):α :=
 c.n ((List.range (m-1)).foldl (fun acc k =>
  c.a acc (c.m (M.getD ((k+2)*p) c.z) (Kl c ((H9 c (m+1) Z (k+2)).getD m c.z) p))) c.z)
def Km (c:CR α):ℕ->α|0=>c.z|n+1=>c.a (Km c n) c.o
def Hb (c:CR α) (p:ℕ) (FG:Af (Af α)):Af α->Af (ℕ × ℕ × ℕ × α)->Ah
|_,[]=>true
|Z,(a,b,inv,x) :: rest =>
 decide (1≤ a/\1≤ b/\a+b=Z.length/\(inv*(a+b).choose a) % p=1) &&
 Kq c (c.m (Km c inv) (Jp c a b FG Z)) x && Hb c p FG (Z ++ [x]) rest
def _o {σ:Type*} (K:ℕ) (x y:Ab σ R):Prop:=∀ e:σ →₀ ℕ,e.degree < K->Bu e x=Bu e y
lemma _u {K:ℕ} {x y:Aa R}:_o (σ:=Unit) K x y↔∀ n < K,D1 n x=D1 n y:=by
 refine ⟨fun h n hn=>h (E9 () n) (by rwa[_c]),fun h e he=>?_⟩
 have b:e=E9 () (e ()):=by ext;simp
 rw[b];exact h (e ()) (by rwa[b,_c] at he)
lemma _B {K:ℕ} {x y:M2 R}:_o (σ:=Fin 2) K x y↔∀ i j,i+j < K->Bu (d2 i j) x=Bu (d2 i j) y:=by
 refine ⟨fun h i j hij=>h (d2 i j) (by rw[d2,Ak Fa,_c,_c];exact hij),fun h e he=>?_⟩
 have b:e=d2 (e 0) (e 1):=by ext k;fin_cases k<;>simp[d2]
 rw[b];apply h;rwa[b,d2,Ak Fa,_c,_c] at he
lemma Ha {σ:Type*} [DecidableEq σ] {K:ℕ} {f₁ f₂ g₁ g₂:Ab σ R} (hf:_o K f₁ f₂) (hg:_o K g₁ g₂):_o K (f₁*g₁) (f₂*g₂):=fun e he=>by
 rw[B6,B6];refine Ev rfl fun p hp=>?_
 have hdeg:p.1.degree+p.2.degree=e.degree:=by rw[<- Ak Fa,E8.mp hp]
 rw[hf p.1 (by omega),hg p.2 (by omega)]
lemma Im {σ:Type*} [DecidableEq σ] {K:ℕ} {u x y:Ab σ R} (hu:Bv u=1) (hmul:_o K (u*x) (u*y)):_o K x y:=by
 suffices h:∀ s < K,∀ e:σ →₀ ℕ,e.degree=s->Bu e x=Bu e y from
  fun e he=>h e.degree he e rfl
 intro s;induction s using ZT with
|h s ih =>
 intro hs e he
 have b:Bu e (u*(x-y))=0:=by rw[mul_sub,Al,hmul e (by omega),Ba]
 rw[B6] at b
 have o:∑ p∈E7 e,Bu p.1 u*Bu p.2 (x-y)=Bu 0 u*Bu e (x-y):=by
  refine Ew (0,e) (fun p hp hne=>?_) (fun h0=>(h0 (by simp)).elim)
  have qb:=E8.mp hp
  have qa:=_A (fun h0=>hne (Prod.ext h0 (by simpa[h0] using qb)))
  have r:p.1.degree+p.2.degree=e.degree:=by rw[<- Ak Fa,qb]
  rw[Al,ih p.2.degree (by omega) (by omega) p.2 rfl,Ba,Av]
 rw[o,Cq,hu,A0,Al] at b;exact A2.mp b
lemma _8 {e:Fin 2 →₀ ℕ} (k:Fin 2) (f:M2 R) (hk:e k=0):Bu e (Bs k*f)=0:=by
 rw[B6];refine Ex fun p hp=>?_
 have qa:=E8.mp hp;rw[Cl];split_ifs with h1
 . exfalso;have:=Ai (fun u=>u k) qa;simp[h1,hk] at this
 . rw[Aw]
lemma H0 (e:Fin 2 →₀ ℕ) (k:Fin 2) (f:M2 R):Bu (e+E9 k 1) (Bs k*f)=Bu e f:=by
 rw[B6];refine (Ew (E9 k 1,e) ?_ ?_).trans (by simp[Cl])
 . intro p hp hne;have qa:=E8.mp hp
   rw[Cl];split_ifs with h1
   . exfalso;exact hne (Prod.ext h1 (add_left_cancel (a:=E9 k 1) (by rw[h1,Bq e] at qa;exact qa)))
   . rw[Aw]
 . intro h0;exact (h0 (E8.mpr (Bq _ _))).elim
section
variable (h:Kc (R:=R) c)
def _j (x:R):Af α->R|[]=>0|a :: as=>h.ev a+x*_j x as
lemma _K (x:R):∀ a b,_j h x (_W c a b)=_j h x a+_j h x b
|[],b=>by simp[_W,_j]
|_ :: _,[]=>by simp[_W,_j]
|a :: as,b :: bs=>by simp only[_W,_j,h.ea,_K x as bs];ring
lemma _Z (x:R):∀ a,_j h x (Hv c a)=-_j h x a
|[]=>by simp[Hv,_j]
|a :: as=>by simp only[Hv,Fi,_j,h.en];rw[show _j h x (as.map c.n)=-_j h x as from _Z x as];ring
lemma I7 (x:R) (s:α) (a:Af α):_j h x (Jg c s a)=h.ev s*_j h x a:=by
 dsimp[Jg];split_ifs with hs
 . rw[h.e0 s hs,Aw];rfl
 . induction a with
  |nil=>simp[_j]
  |cons a as ih=>simp only[Fi,_j,h.em,ih];ring
lemma Jc (x:R):∀ a b,_j h x (I9 c a b)=_j h x a*_j h x b
|[],_=>by simp[I9,_j]
|a :: as,b=>by simp only[I9,_K,I7,_j,h.ez,Jc x as b,Ay];ring
lemma Kh (x:R):∀ a,Kj c a=true->_j h x a=0
|[],_=>rfl
|a :: as,h0=>by simp only[Kj,Fm] at h0;simp[_j,h.e0 _ h0.1,Kh x as h0.2]
def _k (x:R):Kc (R:=R) (_t c) where
 ev:=_j h x;ez:=rfl;eo:=by simp[_t,_j,h.eo]
 ea:=_K h x;en:=_Z h x;em:=Jc h x;e0:=Kh h x
def _R:Kc (R:=Aa R) (_t c):=_k (_w C h) X
lemma _n:∀ a n,D1 n ((_R h).ev a)=h.ev (a.getD n c.z)
|[],_=>by simp[_R,_k,_j,h.ez]
|_ :: _,0=>by simp[_R,_k,_j,_w]
|_ :: as,n+1=>by simp only[_R,_k,_j,_w,Ak,coeff_succ_C,Dl,Ay,Fd];exact _n as n
lemma Hj (a:Af α) {n:ℕ} (hn:a.length≤ n):D1 n ((_R h).ev a)=0:=by rw[_n,Fe,List.getElem?_eq_none hn,Option.getD_none,h.ez]
lemma H1 (K:ℕ) (a:Af α) {n:ℕ} (hn:n < K):D1 n ((_R h).ev (a.take K))=D1 n ((_R h).ev a):=by rw[_n,_n,Fe,Fe,Ff hn]
lemma Hz:∀ K a b n,n < K->D1 n ((_R h).ev (G8 c K a b))=D1 n ((_R h).ev a*(_R h).ev b)
|0,_,_,_,hn=>(Nat.not_lt_zero _ hn).elim
|_+1,[],_,_,_=>by simp[G8,_R,_k,_j]
|k+1,x :: xs,b,n,hn=>by
  have he1:(_R h).ev (G8 c (k+1) (x :: xs) b)=C (h.ev x)*(_R h).ev (b.take (k+1))+X*(_R h).ev (G8 c k xs b):=by change _j (_w C h) X (_W c _ _)=_;rw[_K,I7];simp[_R,_k,_j,_w,h.ez]
  have e:(_R h).ev (x :: xs)*(_R h).ev b=C (h.ev x)*(_R h).ev b+X*((_R h).ev xs*(_R h).ev b):=by change (C (h.ev x)+X*(_R h).ev xs)*(_R h).ev b=_;ring
  rw[he1,e,Ak,Ak,Dg,Dg,H1 h (k+1) b hn]
  cases n with
 |zero=>simp[C2]
 |succ m=>simp only[Dl];rw[Hz k xs b m (by omega)]
lemma G0 (K:ℕ) (a:Af α):∀ j n,n < K->D1 n ((_R h).ev (H9 c K a j))=D1 n ((_R h).ev a^j)
|0,_,_=>by simp[H9,_R,_k,_j,_w,h.eo]
|j+1,n,hn=>by rw[H9,Hz h K _ _ n hn,A3];exact _u.mp (Ha (_u.mpr (G0 K a j)) (fun _ _=>rfl)) n hn
lemma Kr {K:ℕ} {a b:Af α} (heq:Kt c K a b=true):∀ n < K,D1 n ((_R h).ev a)=D1 n ((_R h).ev b):=fun n hn=>by have h0:=Ai (D1 n) ((_R h).e0 _ heq);rw[H1 h K _ hn,Hu] at h0;change D1 n (_j (_w C h) X (_W c a (Hv c b)))=D1 n 0 at h0;rw[_K,_Z,Ak,Ap,Ao] at h0;exact Bb (by rwa[Bh])
def G3:Kc (R:=M2 R) (_t c):=_k (_w Bt h) (Bs 1)
def Iq:Kc (R:=M2 R) (_t (_t c)):=_k (G3 h) (Bs 0)
lemma Jf:∀ r i j,Bu (d2 i j) ((G3 h).ev r)=if i=0 then h.ev (r.getD j c.z) else 0
|[],_,_=>by simp[G3,_k,_j,h.ez]
|a :: as,i,j=>by
  change Bu (d2 i j) (Bt (h.ev a)+Bs 1*(G3 h).ev as)=_;rw[Ak,Cm]
  cases j with
 |zero =>
   rw[_8 1 _ (by simp[d2]),Ax,Fc]
   cases i with
  |zero=>simp[d2]
  |succ i' =>
    have hne:d2 (i'+1) 0≠0:=fun h0=>by have:=Ai (fun u=>u 0) h0;simp[d2] at this
    simp[hne]
 |succ j' =>
   have hne:d2 i (j'+1)≠0:=fun h0=>by have:=Ai (fun u=>u 1) h0;simp[d2] at this
   have hsp:d2 i (j'+1)=d2 i j'+E9 1 1:=by ext k;fin_cases k<;>simp[d2]
   rw[Bf hne,Ay,hsp,H0,Fd,Jf as i j']
lemma _F:∀ M i j,Bu (d2 i j) ((Iq h).ev M)=h.ev ((M.getD i []).getD j c.z)
|[],_,_=>by simp[Iq,_k,_j,h.ez]
|r :: rs,i,j=>by
  change Bu (d2 i j) ((G3 h).ev r+Bs 0*(Iq h).ev rs)=_;rw[Ak,Jf]
  cases i with
 |zero=>rw[Bg rfl,_8 0 _ (by simp[d2]),Ax,Fc]
 |succ i' =>
   have hsp:d2 (i'+1) j=d2 i' j+E9 0 1:=by ext k;fin_cases k<;>simp[d2]
   rw[Bf (Nat.succ_ne_zero _),Ay,hsp,H0,Fd,_F rs i' j]
lemma G6:∀ K M i j,i+j < K->Bu (d2 i j) ((Iq h).ev (He K M))=Bu (d2 i j) ((Iq h).ev M)
|0,_,_,_,hij=>(Nat.not_lt_zero _ hij).elim
|_+1,[],_,_,_=>by simp[He]
|k+1,r :: rs,0,j,hij=>by rw[He,_F,_F,Fc,Fc,Fe,Fe,Ff (by omega)]
|k+1,r :: rs,i+1,j,hij=>by rw[He,_F,_F,Fd,Fd,<- _F,<- _F];exact G6 k rs i j (by omega)
lemma Ix (K:ℕ) (a b:Af (Af α)) {i j:ℕ} (hij:i+j < K):Bu (d2 i j) ((Iq h).ev (Kd c K a b))=Bu (d2 i j) ((Iq h).ev a*(Iq h).ev b):=by rw[Kd,G6 h K _ i j hij];change Bu (d2 i j) (_j (G3 h) (Bs 0) (I9 (_t c) a b))=_;rw[Jc];rfl
lemma Ks {K:ℕ} {a b:Af (Af α)} (heq:Ku c K a b=true) {i j:ℕ} (hij:i+j < K):Bu (d2 i j) ((Iq h).ev a)=Bu (d2 i j) ((Iq h).ev b):=by have h0:=Ai (Bu (d2 i j)) ((Iq h).e0 _ heq);rw[G6 h K _ i j hij,Hu] at h0;change Bu (d2 i j) (_j (G3 h) (Bs 0) (_W (_t c) a (Hv (_t c) b)))=Bu (d2 i j) 0 at h0;rw[_K,_Z,Ak,Ap,Ao] at h0;exact Bb (by rwa[Bh])
lemma Iw (K:ℕ) (a:Af (Af α)):∀ d i j,i+j < K->Bu (d2 i j) ((Iq h).ev (Jo c K a d))=Bu (d2 i j) ((Iq h).ev a^d)
|0,_,_,_=>by simp[Jo,Iq,G3,_k,_j,_w,h.eo]
|d+1,i,j,hij=>by rw[Jo,Ix h K _ _ hij,A3];exact _B.mp (Ha (_B.mpr (Iw K a d)) (fun _ _=>rfl)) i j hij
lemma Je:∀ W:Af α,(Iq h).ev (Jd W)=D2 (Bs (R:=R) (0:Fin 2)) ((_R h).ev W)
|[]=>by change (0:M2 R)=D2 (Bs (R:=R) (0:Fin 2)) 0;rw[<- C4 (C0 0),Ao]
|x :: xs=>by have h0:Dv (Bs (R:=R) (0:Fin 2)):=C0 0;change (G3 h).ev [x]+Bs 0*(Iq h).ev (Jd xs)=D2 (Bs 0) (C (h.ev x)+X*(_R h).ev xs);rw[Je xs,Ds h0,Dt h0,Dr,Dq h0];simp[G3,_k,_j,_w]
lemma Kb (W:Af α):(Iq h).ev (Jz W)=D2 (Bs (R:=R) (1:Fin 2)) ((_R h).ev W):=by
 have b:∀ r:Af α,(G3 h).ev r=D2 (Bs (R:=R) (1:Fin 2)) ((_R h).ev r):=by
  intro r;induction r with
 |nil=>change (0:M2 R)=D2 (Bs (R:=R) (1:Fin 2)) 0;rw[<- C4 (C0 1),Ao]
 |cons x xs ih =>
   have h1:Dv (Bs (R:=R) (1:Fin 2)):=C0 1;change Bt (h.ev x)+Bs 1*(G3 h).ev xs=D2 (Bs 1) (C (h.ev x)+X*(_R h).ev xs);rw[ih,Ds h1,Dt h1,Dr,Dq h1]
 change (G3 h).ev W+Bs 0*0=_;rw[Av,Ax,b W]
structure Ia {β:Type} {σ:Type*} (K:ℕ) (t:I3 α β) where
 ev:β->Ab σ R
 e_one:ev t.one=1
 e_add:∀ x y,_o K (ev (t.add x y)) (ev x+ev y)
 e_neg:∀ x,_o K (ev (t.neg x)) (-ev x)
 e_sub:∀ x y,_o K (ev (t.sub x y)) (ev x-ev y)
 e_sc:∀ s x,_o K (ev (t.sc s x)) (Bt (h.ev s)*ev x)
 e_mul:∀ x y,_o K (ev (t.mul x y)) (ev x*ev y)
 e_eq:∀ x y,t.eq x y=true->_o K (ev x) (ev y)
def Kf (K:ℕ):Ia h (σ:=Unit) K (Kn c K) where
 ev:=(_R h).ev
 e_one:=(_R h).eo
 e_add x y _ _:=by change Bu _ (_j (_w C h) X (_W c x y))=_;rw[_K];rfl
 e_neg x _ _:=by change Bu _ (_j (_w C h) X (Hv c x))=_;rw[_Z];rfl
 e_sub x y _ _:=by change Bu _ (_j (_w C h) X (Hu c x y))=_;rw[Hu,_K,_Z,<- Bh];rfl
 e_sc s x _ _:=by change Bu _ (_j (_w C h) X (Jg c s x))=_;rw[I7];rfl
 e_mul x y:=_u.mpr (Hz h K x y)
 e_eq _ _ heq:=_u.mpr (Kr h heq)
def Ik (K:ℕ):Ia h (σ:=Fin 2) K (Ko c K) where
 ev:=(Iq h).ev
 e_one:=(Iq h).eo
 e_add x y _ _:=by change Bu _ (_j (G3 h) (Bs 0) (_W (_t c) x y))=_;rw[_K];rfl
 e_neg x _ _:=by change Bu _ (_j (G3 h) (Bs 0) (Hv (_t c) x))=_;rw[_Z];rfl
 e_sub x y _ _:=by change Bu _ (_j (G3 h) (Bs 0) (Hu (_t c) x y))=_;rw[Hu,_K,_Z,<- Bh];rfl
 e_sc s x _ _:=by change Bu _ (_j (G3 h) (Bs 0) (Jg (_t c) [s] x))=_;rw[I7];simp[G3,Iq,_k,_j,_w]
 e_mul x y:=_B.mpr fun _ _ hij=>Ix h K x y hij
 e_eq _ _ heq:=_B.mpr fun _ _ hij=>Ks h heq hij
lemma _J {β:Type} {σ:Type*} {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {x y:Ab σ R} {X Y:β} (hx:_o K x (th.ev X)) (hy:_o K y (th.ev Y)):_o K (x+y) (th.ev (t.add X Y)):=fun e he=>by rw[Ak,hx e he,hy e he,<- Ak,<- th.e_add X Y e he]
lemma _T {β:Type} {σ:Type*} {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {x y:Ab σ R} {X Y:β} (hx:_o K x (th.ev X)) (hy:_o K y (th.ev Y)):_o K (x-y) (th.ev (t.sub X Y)):=fun e he=>by rw[Al,hx e he,hy e he,<- Al,<- th.e_sub X Y e he]
lemma Jy {β:Type} {σ:Type*} {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {x:Ab σ R} {X:β} (hx:_o K x (th.ev X)):_o K (-x) (th.ev (t.neg X)):=fun e he=>by rw[Ap,hx e he,<- Ap,<- th.e_neg X e he]
lemma _m {β:Type} {σ:Type*} [DecidableEq σ] {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {x y:Ab σ R} {X Y:β} (hx:_o K x (th.ev X)) (hy:_o K y (th.ev Y)):_o K (x*y) (th.ev (t.mul X Y)):=fun e he=>(Ha hx hy e he).trans (th.e_mul X Y e he).symm
lemma Gr {β:Type} {σ:Type*} [DecidableEq σ] {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {s:α} {r:R} (hs:h.ev s=r) {x:Ab σ R} {X:β} (hx:_o K x (th.ev X)):_o K (Bt r*x) (th.ev (t.sc s X)):=by subst hs;exact fun e he=>(Ha (fun _ _=>rfl) hx e he).trans (th.e_sc s X e he).symm
lemma Hy {β:Type} {σ:Type*} [DecidableEq σ] {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {u x r:Ab σ R} {U X R':β} (hu:Bv u=1) (hU:_o K u (th.ev U)) (hR:_o K r (th.ev R')) (hm:u*x=r) (hc:t.eq (t.mul U X) R'=true):_o K x (th.ev X) :=
 Im hu fun e he=>(hm▸hR e he).trans ((th.e_eq _ _ hc e he).symm.trans
  ((th.e_mul U X e he).trans (Ha (fun d hd=>(hU d hd).symm) (fun _ _=>rfl) e he)))
lemma I6 {β:Type} {σ:Type*} {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) {x y:Ab σ R} {X:β} (heq:x=y) (hy:_o K y (th.ev X)):_o K x (th.ev X):=heq▸hy
lemma Ib {K:ℕ} (a4c a6c:α) {a4 a6:R} (h4:h.ev a4c=a4) (h6:h.ev a6c=a6) {f:Aa R} (hf0:C1 f=0) {F W:Af α} (hF:∀ n < K,D1 n f=D1 n ((_R h).ev F)) (hchk:_S c K a4c a6c F W=true):∀ n < K,D1 n (D2 f (Fv a4 a6))=D1 n ((_R h).ev W):=by
 simp only[_S,Fm] at hchk;rcases hchk with ⟨hw'z,hpeq⟩;set o:=Kf h K;set w:Aa R:=D2 f (Fv a4 a6);set w':=(_R h).ev W;have r:=_u.mpr hF;have b:_o K w' (o.ev W):=fun _ _=>rfl
 have b1:C1 w=0:=C3 hf0 _ (_p a4 a6)
 have y:C1 w'=0:=by rw[<- C2,_n];exact h.e0 _ hw'z
 have s:w-f*w+Bt a4*(f*(w*w))+Bt a6*(w*w*w)=f*f*f:=by have h1:=Ai (D2 f) (Fw a4 a6);have v:=Cy hf0;simp only[Ds v,subst_sub v,Dt v,Du v,Dr,Dq v] at h1;change w=f^3+f*w-Bt a4*f*w^2-Bt a6*w^3 at h1;linear_combination h1
 have b0:=_m h o (_m h o r r) r
 have hL:=_J h o (_J h o (_T h o b (_m h o r b))
  (Gr h o h4 (_m h o r (_m h o b b))))
  (Gr h o h6 (_m h o (_m h o b b) b))
 have u:_o K (w'-f*w'+Bt a4*(f*(w'*w'))+Bt a6*(w'*w'*w'))
  (w-f*w+Bt a4*(f*(w*w))+Bt a6*(w*w*w)):=fun e he =>
  (hL e he).trans ((o.e_eq _ _ hpeq e he).trans (s▸b0 e he).symm)
 set D:Aa R:=1-f+C a4*f*(w+w')+C a6*(w^2+w*w'+w'^2)
 refine _u.mp (Im (by change C1 D=1;simp[D,hf0,b1,y]) fun e he=>?_)
 have h0:Bu e (D*w-D*w')=0:=by
  rw[show D*w-D*w'=(w-f*w+Bt a4*(f*(w*w))+Bt a6*(w*w*w))-(w'-f*w'+Bt a4*(f*(w'*w'))+Bt a6*(w'*w'*w')) by
   dsimp[D];change _=(w-f*w+C a4*_+C a6*_)-(w'-f*w'+C a4*_+C a6*_);ring,Al,u e he,Ba]
 exact A2.mp (by rwa[Al] at h0)
lemma G1 {β:Type} {σ:Type*} [DecidableEq σ] {K:ℕ} {t:I3 α β} (th:Ia h (σ:=σ) K t) (a4c a6c:α) {a4 a6:R} (h4:h.ev a4c=a4) (h6:h.ev a6c=a6)
 {f g:Ab σ R} (hf0:Bv f=0) (hg0:Bv g=0)
 {F G W1 W2 Lam Z3 FG:β}
 (hF:_o K f (th.ev F)) (hG:_o K g (th.ev G))
 (hW1:_o K (D2 f (Fv a4 a6)) (th.ev W1)) (hW2:_o K (D2 g (Fv a4 a6)) (th.ev W2))
 (hchk:I8 t c a4c a6c F G W1 W2 Lam Z3 FG=true):_o K (G9 a4 a6 f g) (th.ev FG):=by
 simp only[I8,Fm] at hchk;rcases hchk with ⟨⟨hchk1,hchk2⟩,hchk3⟩;have o:=J1 a4 a6 hf0 hg0;have h1:_o K (1:Ab σ R) (th.ev t.one):=fun _ _=>Ai _ th.e_one.symm
 have b2:h.ev (c.a a4c a4c)=2*a4:=by rw[h.ea,h4];ring
 have b1:h.ev (c.a a6c (c.a a6c a6c))=3*a6:=by rw[h.ea,h.ea,h6];ring
 have b4:=I6 h th (x:=H8 a4 a6 f g) (by dsimp[H8];ring) (_J h th (_J h th (_T h th h1 hF)
  (Gr h th h4 (_m h th hF (_J h th hW1 hW2))))
  (Gr h th h6 (_J h th (_J h th (_m h th hW1 hW1) (_m h th hW1 hW2)) (_m h th hW2 hW2))))
 have b3:=I6 h th (x:=Ii a4 a6 f g) (by dsimp[Ii];ring) (_T h th (_J h th (_J h th
  (_J h th (_m h th hF hF) (_m h th hF hG)) (_m h th hG hG)) hW2) (Gr h th h4 (_m h th hW2 hW2)))
 have b:=Hy h th (x:=I1 a4 a6 f g) o.1 b4 b3
  (by rw[I1,A9,Ch _ 1 (by simpa using o.1),Az]) hchk1
 have b0:=_T h th hW1 (_m h th b hF);have u:=_m h th b b;have b6:=I6 h th (x:=Ht a4 a6 f g) (by dsimp[Ht];ring) (_T h th (_T h th h1 (Gr h th h4 u)) (Gr h th h6 (_m h th u b)));have b5:=I6 h th (x:=Ic a4 a6 f g) (by dsimp[Ic,J9];ring) (_T h th (_T h th b (Gr h th b2 (_m h th b b0))) (Gr h th b1 (_m h th u b0)))
 have v:=Hy h th (x:=Gq a4 a6 f g+f+g) o.2.2.2.1 b6 (Jy h th b5) (by
  have hz:Gq a4 a6 f g+f+g=-(Ic a4 a6 f g*B0 (Ht a4 a6 f g) 1):=by dsimp[Gq];ring
  rw[hz,mul_neg,A9,Ch _ 1 (by simpa using o.2.2.2.1),Az]) hchk2
 have y:_o K (Gq a4 a6 f g) (th.ev Z3):=fun e he=>by have s:=th.e_add (t.add Z3 F) G e he;rw[Ak,th.e_add Z3 F e he,Ak] at s;have hz:=v e he;rw[Ak,Ak,s,hF e he,hG e he] at hz;linear_combination hz
 have r:(1-Gq a4 a6 f g)*G9 a4 a6 f g=-Gq a4 a6 f g:=by have h1:=Ai (D2 (Gq a4 a6 f g)) (_e (R:=R));have hs:=Cz o.2.2.2.2.1;rw[<- C4 hs,Aj,Al,An,Ap,C4,Dq hs] at h1;exact h1
 exact Hy h th (by simp[o.2.2.2.2.1]) (_T h th h1 y) (Jy h th y) r hchk3
lemma H2 {K:ℕ} (a4c a6c:α) {a4 a6:R} (h4:h.ev a4c=a4) (h6:h.ev a6c=a6) {f g:Aa R} (hf0:C1 f=0) (hg0:C1 g=0) {F G W1 W2 Lam Z3 FG:Af α} (hF:∀ n < K,D1 n f=D1 n ((_R h).ev F)) (hG:∀ n < K,D1 n g=D1 n ((_R h).ev G)) (hW1:∀ n < K,D1 n (D2 f (Fv a4 a6))=D1 n ((_R h).ev W1)) (hW2:∀ n < K,D1 n (D2 g (Fv a4 a6))=D1 n ((_R h).ev W2)) (hchk:_L c K a4c a6c F G W1 W2 Lam Z3 FG=true):∀ n < K,D1 n (G9 a4 a6 f g)=D1 n ((_R h).ev FG) :=
 _u.mp (G1 h (Kf h K) a4c a6c h4 h6 hf0 hg0
  (_u.mpr hF) (_u.mpr hG) (_u.mpr hW1) (_u.mpr hW2) hchk)
lemma Hq {K:ℕ} (a4c a6c:α) {a4 a6:R} (h4:h.ev a4c=a4) (h6:h.ev a6c=a6) {W:Af α} (hW:∀ n < K,D1 n (Fv a4 a6)=D1 n ((_R h).ev W)) {Lam Z3 FG:Af (Af α)} (hchk:It c K a4c a6c W Lam Z3 FG=true):∀ i j,i+j < K->Bu (d2 i j) (_gx a4 a6)=Bu (d2 i j) ((Iq h).ev FG) :=
 _B.mp (G1 h (Ik h K) a4c a6c h4 h6 (B7 0) (B7 1)
  (_B.mpr fun _ _ _=>by simp[Ik,Iq,G3,_k,_j,_w,h.eo])
  (_B.mpr fun _ _ _=>by simp[Ik,Iq,G3,_k,_j,_w,h.ez,h.eo])
  (_B.mpr fun i j hij=>by dsimp[Ik];rw[Je,Dc,Dc];split_ifs;exact hW _ (by simpa[d2] using (by omega:i < K));rfl)
  (_B.mpr fun i j hij=>by dsimp[Ik];rw[Kb,Dc,Dc];split_ifs;exact hW _ (by simpa[d2] using (by omega:j < K));rfl)
  hchk)
lemma _6 {K:ℕ} (a4c a6c:α) (a4 a6:R) (h4:h.ev a4c=a4) (h6:h.ev a6c=a6) {W Lam Z3 M2:Af α} (hW:_S c K a4c a6c [c.z,c.o] W=true) (hM2:_L c K a4c a6c [c.z,c.o] [c.z,c.o] W W Lam Z3 M2=true):(∀ n < K,D1 n (Fv a4 a6)=D1 n ((_R h).ev W))/\(∀ n < K,D1 n (_g2 a4 a6 2)=D1 n ((_R h).ev M2)):=by
 have b:∀ n < K,D1 n (X:Aa R)=D1 n ((_R h).ev [c.z,c.o]):=fun _ _=>by simp[_R,_k,_j,_w,h.ez,h.eo]
 have hw:=Ib h a4c a6c h4 h6 C7 b hW
 refine ⟨fun n hn=>by have:=hw n hn;rwa[Dp] at this,?_⟩
 rw[_N,Kk,_I a4 a6 C7 C7];exact H2 h a4c a6c h4 h6 C7 C7 b b hw hw hM2
lemma Hs {K:ℕ} (a4c a6c:α) (a4 a6:R) (h4:h.ev a4c=a4) (h6:h.ev a6c=a6) {W LamA Z3A M2 W1 LamB Z3B M3:Af α} (hW:_S c K a4c a6c [c.z,c.o] W=true) (hM2:_L c K a4c a6c [c.z,c.o] [c.z,c.o] W W LamA Z3A M2=true) (hW1:_S c K a4c a6c M2 W1=true) (hM3:_L c K a4c a6c M2 [c.z,c.o] W1 W LamB Z3B M3=true):(∀ n < K,D1 n (Fv a4 a6)=D1 n ((_R h).ev W))/\(∀ n < K,D1 n (_g2 a4 a6 3)=D1 n ((_R h).ev M3)):=by
 obtain ⟨hw,hm2⟩:=_6 h a4c a6c a4 a6 h4 h6 hW hM2
 have hX:∀ n < K,D1 n (X:Aa R)=D1 n ((_R h).ev [c.z,c.o]):=fun _ _=>by simp[_R,_k,_j,_w,h.ez,h.eo]
 have b:=Ib h a4c a6c h4 h6 (Kv a4 a6 2) hm2 hW1;refine ⟨hw,?_⟩;rw[_N,_I a4 a6 (Kv a4 a6 2) C7];exact H2 h a4c a6c h4 h6 (Kv a4 a6 2) C7 hm2 hX b (fun n hn=>by rw[Dp];exact hw n hn) hM3
lemma _M (f:ℕ->α):∀ n init,h.ev ((List.range n).foldl (fun acc k=>c.a acc (f k)) init)=h.ev init+∑ k∈E6 n,h.ev (f k)
|0,_=>by simp
|n+1,init=>by rw[List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,h.ea,_M f n init,Finset.sum_range_succ,add_assoc]
lemma Ji (a4 a6:R) {a b:ℕ} (ha:1≤ a) (hb:1≤ b) {FG:Af (Af α)} (hFG:∀ i j,i≤ a->j≤ b->Bu (d2 i j) (_gx a4 a6)=Bu (d2 i j) ((Iq h).ev FG)) {z:Aa R} (hz0:C1 z=0) {Z:Af α} (hZ:∀ m < a+b,D1 m z=D1 m ((_R h).ev Z)) (hZ0:∀ m≥ a+b,D1 m ((_R h).ev Z)=0) (hcongr:Bu (d2 a b) (D2 (G2 R) z)=Bu (d2 a b) (Bw ![D2 (Bs (R:=R) (0:Fin 2)) z,D2 (Bs (R:=R) (1:Fin 2)) z] (_gx a4 a6))) :
 (((a+b).choose a:ℕ):R)*D1 (a+b) z=h.ev (Jp c a b FG Z):=by
 rw[_v a4 a6 z hz0 ha hb hcongr]
 have e:(D3 (a+b) z:Aa R)=(_R h).ev Z:=by ext m;rw[Eu,Df];split_ifs with hm;exact hZ m hm;exact (hZ0 m (by omega)).symm
 have hG:(Iq h).ev [[c.z,c.o],[c.o,c.o]]=G2 R:=by simp[G2,Iq,G3,_k,_j,_w,h.ez,h.eo];ring
 rw[e];dsimp[Jp];rw[h.ea,h.en,<- Bh];congr 1
 . rw[_M h,h.ez,Ay,show Icc 1 a=Ico 1 (a+1) by ext;simp,E0,Nat.add_sub_cancel]
   refine Ev rfl fun ki hki=>?_;have qa:=E1.mp hki
   rw[_M h,h.ez,Ay,show Icc 1 b=Ico 1 (b+1) by ext;simp,E0,Nat.add_sub_cancel]
   refine Ev rfl fun kj hkj=>?_;have qb:=E1.mp hkj
   rw[Bq 1 ki,Bq 1 kj,h.em,h.em,hFG (ki+1) (kj+1) (by omega) (by omega),_F,<- _n h (H9 c (a+1) Z (ki+1)) a,G0 h (a+1) Z (ki+1) a (by omega),<- _n h (H9 c (b+1) Z (kj+1)) b,G0 h (b+1) Z (kj+1) b (by omega)]
 . rw[_M h,h.ez,Ay,E0]
   refine Ev rfl fun k hk=>?_;have qe:=E1.mp hk
   rw[Bq 1 k,h.em,hZ (k+1) (by omega),_n,<- _F h (Jo c (a+b+1) [[c.z,c.o],[c.o,c.o]] (k+1)) a b,Iw h (a+b+1) _ (k+1) a b (by omega),hG]
lemma Kg (x:α):∀ p,h.ev (Kl c x p)=h.ev x^p
|0=>by simp[Kl,h.eo]
|p+1=>by rw[Kl,h.em,Kg x p,A3]
lemma I0 {p:ℕ} (a4 a6:R) {m:ℕ} (hm:2≤ m) {M:Af α} (hM:∀ n≤ m*p,D1 n (_g2 a4 a6 p)=D1 n ((_R h).ev M)) {z:Aa R} {Z:Af α} (hZ:∀ n < m,D1 n z=D1 n ((_R h).ev Z)) (hZ0:∀ n≥ m,D1 n ((_R h).ev Z)=0):- ∑ j∈Icc 2 m,D1 (j*p) (_g2 a4 a6 p)*D1 m ((D3 m z:Aa R)^j)^p=h.ev (Ke c p m M Z):=by
 have b:(D3 m z:Aa R)=(_R h).ev Z:=by ext n;rw[Eu,Df];split_ifs with hn;exact hZ n hn;exact (hZ0 n (by omega)).symm
 rw[b];dsimp[Ke];rw[h.en,_M h,h.ez,Ay,show Icc 2 m=Ico 2 (m+1) by ext;simp,E0,show m+1-2=m-1 by omega]
 congr 1;refine Ev rfl fun k hk=>?_;have qa:=E1.mp hk
 rw[Bq 2 k,h.em,Kg h,hM ((k+2)*p) (Nat.mul_le_mul_right p (by omega)),_n,<- _n h (H9 c (m+1) Z (k+2)) m,G0 h (m+1) Z (k+2) m (by omega)]
lemma Ki:∀ n,h.ev (Km c n)=(n:R)
|0=>by simp[Km,h.ez]
|n+1=>by rw[Km,h.ea,Ki n,h.eo,Fp,Fq]
lemma _5 {p K N:ℕ} [CharP R p] {a4 a6:R} {FG:Af (Af α)} (hfgc:∀ i j,i+j < K->Bu (d2 i j) (_gx a4 a6)=Bu (d2 i j) ((Iq h).ev FG)) {z:Aa R} (hz0:C1 z=0) (hfg:_fM a4 a6 z N):∀(steps:Af (ℕ × ℕ × ℕ × α)) (Z:Af α),Z.length+steps.length≤ K->Z.length+steps.length≤ N+1->(∀ m < Z.length,D1 m z=h.ev (Z.getD m c.z))->Hb c p FG Z steps=true->∀ m < (Z ++ steps.map (·.2.2.2)).length,D1 m z=h.ev ((Z ++ steps.map (·.2.2.2)).getD m c.z)
|[],Z,_,_,hZ,_=>by simpa using hZ
|(a,b,inv,x) :: rest,Z,hK,hN,hZ,hchk=>by
  simp only[Hb,Fm,decide_eq_true_eq] at hchk;rcases hchk with ⟨⟨⟨ha,hb,hab,hmod⟩,hce⟩,hrest⟩
  have hstep:=Ji h a4 a6 ha hb (fun i j hi hj=>hfgc i j (by simp at hK;omega)) hz0
   (fun m hm=>by rw[_n];exact hZ m (by omega))
   (fun m hm=>Hj h _ (by omega)) (hfg a b (by simp at hN;omega))
  have heq:=Jq h hce;rw[h.em,Ki h,<- hstep] at heq
  have hinv:(inv:R)*(((a+b).choose a:ℕ):R)=1:=by
   have hm:inv*(a+b).choose a=p*((inv*(a+b).choose a) / p)+1:=by rw[<- hmod];exact (Nat.div_add_mod _ _).symm
   have:=Ai (Nat.cast (R:=R)) hm;push_cast at this;rw[Fn R p,Aw,Ay] at this;exact this
  have hx:D1 (a+b) z=h.ev x:=by rw[<- heq,<- A7,hinv,A0]
  have qa:∀ m < (Z ++ [x]).length,D1 m z=h.ev ((Z ++ [x]).getD m c.z):=fun m hm=>by
   simp only[List.length_append,List.length_singleton] at hm
   by_cases hml:m < Z.length
   . rw[hZ m hml,Fe,Fe,List.getElem?_append_left hml]
   . have o:m=Z.length:=by omega
     subst o;rw[Fe,List.getElem?_append_right Bk,Fr,<- hab,hx];rfl
  have e:=_5 hfgc hz0 hfg rest (Z ++ [x]) (by simp at hK ⊢;omega) (by simp at hN ⊢;omega) qa hrest;simpa[List.append_assoc] using e
end
end
abbrev P1 (p:ℕ):=Af (ZMod p)
abbrev P2 (p:ℕ):=Af (P1 p)
abbrev P3 (p:ℕ):=Af (P2 p)
def Hx:CR (P1 2):=_t Jx
def Ka:CR (P2 2):=_t Hx
def Iu:P3 2:=[[],[],[],[[1]],[[1]],[[1]],[[1]],[[1,1]],[[1,1]]]
def J8:P3 2:=[[],[],[[1]],[],[[1]],[],[[1,1]],[],[[1],[1]]]
def J7:P3 2:=[[],[],[[1]],[],[[1]],[],[[1]],[],[[1,1],[1]]]
def H6:P3 2:=[[],[],[[1]],[],[],[],[],[],[[0,1],[1]]]
lemma Hr:_S Ka 9 [[0,1]] [[],[1]] [[],[[1]]] Iu=true/\_L Ka 9 [[0,1]] [[],[1]] [[],[[1]]] [[],[[1]]] Iu Iu J8 J7 H6=true:=by decide
lemma _bV {R:Type*} [Ae R] [CharP R 2] (a4 a6:R) {z:Aa R} (hz0:C1 z=0) (hz1:D1 1 z=1) (hz4:D1 4 z=1) (hfrob:∀ n≤ 8,D1 n (z.subst (X^2))=D1 n ((_g2 a4 a6 2).subst z)):a4+a6=0:=by
 set h:Kc (R:=R) Ka:=_k (_k Ir a4) a6
 have o:=(_6 h [[0,1]] [[],[1]] a4 a6 (by simp[h,_k,_j,Ir]) (by simp[h,_k,_j,Ir])
  Hr.1 Hr.2).2
 have b:∀ k < 9,D1 k (_g2 a4 a6 2)=h.ev (H6.getD k []):=fun k hk=>by rw[o k hk,_n];rfl
 have r:D1 2 (_g2 a4 a6 2)=1:=by rw[b 2 (by omega)];simp[H6,h,_k,_j,Ir]
 have qa:=Kw (p:=2) Nat.prime_two a4 a6 r (k:=2) (by omega) hz0 (by simpa using hfrob);rw[show (2:ℕ)^2=4 by decide,hz4,show (Icc 2 4:Ag ℕ)={2,3,4} by decide] at qa;simp only[Ey (by decide:(2:ℕ) ∉ ({3,4}:Ag ℕ)),Ey (by decide:(3:ℕ) ∉ ({4}:Ag ℕ)),Ez] at qa;rw[show 2*2=4 by decide,show 3*2=6 by decide,show 4*2=8 by decide,b 4 (by omega),b 6 (by omega),b 8 (by omega)] at qa
 have e:C1 (D3 4 z:Aa R)=0:=by rw[<- C2,De (by omega),C2,hz0]
 rw[_h e 4,De (by omega),hz1,Bd] at qa;simp[H6,h,_k,_j,Ir] at qa;linear_combination qa
def Hh:P2 2:=[[],[],[],[1],[1],[1],[1],[1,1],[1,1],[1,1],[1],[1,1],[1,1],[1,1,1],[1],[1,1,0,1],[1,1,1,1]]
def Jw:P2 2:=[[],[],[1],[],[1],[],[1,1],[],[1,1],[],[1,1],[],[1,1,1],[],[1,1,0,1],[],[1,1,0,1]]
def Jt:P2 2:=[[],[],[1],[],[1],[],[1],[],[1],[],[1],[],[1,1,1],[],[1],[],[1,0,1,1]]
def Ih:P2 2:=[[],[],[1],[],[],[],[],[],[],[],[],[],[0,1,1],[],[],[],[0,1,0,1]]
def Jv:P3 2:=[[[],[],[1],[1],[1],[1],[1,1],[1,1]],[[],[1],[1],[1],[1],[1,1],[1,1]],[[1],[1],[1],[1],[1,1],[1,1]],[[1],[1],[1],[1,1],[1,1]],[[1],[1],[1,1],[1,1]],[[1],[1,1],[1,1]],[[1,1],[1,1]],[[1,1]]]
def Js:P3 2:=[[[],[1],[1],[1],[1],[1],[1],[1]],[[1],[1],[1],[1],[1],[1],[1,1]],[[1],[1],[1],[1],[1,1],[1]],[[1],[1],[1],[1],[1]],[[1],[1],[1,1],[1]],[[1],[1],[1]],[[1],[1,1]],[[1]]]
def Iz:P3 2:=[[[],[1]],[[1],[1],[],[],[],[],[0,1]],[[],[],[],[],[0,1]],[],[[],[],[0,1]],[],[[],[0,1]]]
lemma _Y:_S Hx 17 [0,1] [0,1] [[],[1]] Hh=true/\_L Hx 17 [0,1] [0,1] [[],[1]] [[],[1]] Hh Hh Jw Jt Ih=true/\It Hx 8 [0,1] [0,1] Hh Jv Js Iz=true:=by decide
def Hw:Af (ℕ × ℕ × ℕ × P1 2):=[(1,4,1,[1]),(2,4,1,[1,1]),(1,6,1,[1])]
def I2:P2 2:=[[],[1],[1],[1],[1]]
lemma Gp:Hb Hx 2 Iz I2 Hw=true/\Kq Hx (Ke Hx 2 8 Ih (I2 ++ Hw.map (·.2.2.2))) [0,0,1,1]=true:=by decide
lemma _cV {R:Type*} [Ae R] [CharP R 2] (a4 a6:R) {z:Aa R} (hz0:C1 z=0) (hz1:D1 1 z=1) (hz2:D1 2 z=1) (hz3:D1 3 z=1) (hz4:D1 4 z=1) (hfrob:∀ n≤ 16,D1 n (z.subst (X^2))=D1 n ((_g2 a4 a6 2).subst z)) (hfg:_fM a4 a6 z 7):D1 5 z=1/\D1 6 z=1+a4/\D1 7 z=1/\D1 2 (_g2 a4 a4 2)=1/\D1 8 z^2-D1 8 z=a4^3+a4^2:=by
 have s:a6=a4:=by linear_combination _bV a4 a6 hz0 hz1 hz4 (fun n hn=>hfrob n (by omega))-a4*Fn R 2
 subst a6;set h:Kc (R:=R) Hx:=_k Ir a4
 have b:h.ev [0,1]=a4:=by simp[h,_k,_j,Ir]
 obtain ⟨hw,hm2⟩:=_6 h [0,1] [0,1] a4 a4 b b _Y.1 _Y.2.1
 have r:=Hq h [0,1] [0,1] b b (fun n hn=>hw n (by omega)) _Y.2.2
 have u:∀ m < I2.length,D1 m z=h.ev (I2.getD m []):=fun m hm=>by
  simp only[I2,Fg,Fh] at hm;interval_cases m<;>simp[I2,C2,hz0,hz1,hz2,hz3,hz4,h,_k,_j,Ir]
 have e:=_5 h r hz0 hfg Hw I2 (by decide) (by decide) u Gp.1
 have o:D1 2 (_g2 a4 a4 2)=1:=by rw[hm2 2 (by omega),_n];simp[Ih,h,_k,_j,Ir]
 refine ⟨by simpa[I2,Hw,h,_k,_j,Ir] using e 5 (by decide),by simpa[I2,Hw,h,_k,_j,Ir] using e 6 (by decide),by simpa[I2,Hw,h,_k,_j,Ir] using e 7 (by decide),o,?_⟩;have h0:=Kw (p:=2) Nat.prime_two a4 a4 o (k:=3) (by omega) hz0 (by simpa using hfrob);rw[show (2:ℕ)^3=8 by decide] at h0
 rw[h0,I0 h a4 a4 (m:=8) (by omega) (fun n hn=>hm2 n (by omega))
  (Z:=I2 ++ Hw.map (·.2.2.2)) (fun m hm=>by rw[_n];exact e m hm)
  (fun m hm=>Hj h _ (by simp[I2,Hw];omega)),Jq h Gp.2]
 simp only[h,_k,_j,Ir,Ao,An];ring
def G5:CR (P1 3):=_t Jn
def Jb:CR (P2 3):=_t G5
def Hg:P3 3:=[[],[],[],[[1]],[[1]],[[1]],[[1]],[[1,2]],[[1]],[[1],[2]]]
def Jm:P3 3:=[[],[],[],[[1]],[[2]],[],[[1,2]],[[2]],[],[[1,2],[2]]]
def J6:P3 3:=[[],[[1]],[],[[2]],[[1]],[],[[2]],[[1,1]],[[0,1]],[[2,0,1],[1]]]
def Hl:P3 3:=[[],[[2]],[[2]],[],[],[],[],[[0,2]],[],[[0,1,2],[2]]]
def Ip:P3 3:=[[],[],[],[[2]],[[1]],[],[[1]],[[2,1]],[[0,1]],[[1],[1]]]
def Jk:P3 3:=[[],[],[[1]],[[1]],[],[],[[1,2]],[],[[0,1],[2]],[[1,2],[2]]]
def J4:P3 3:=[[],[],[],[[2]],[],[],[[2]],[],[],[[2,1,1],[1]]]
def Hi:P3 3:=[[],[],[],[[1]],[],[],[],[],[],[[0,2,2],[2]]]
lemma _G:_S Jb 10 [[0,1]] [[],[1]] [[],[[1]]] Hg=true/\_L Jb 10 [[0,1]] [[],[1]] [[],[[1]]] [[],[[1]]] Hg Hg Jm J6 Hl=true/\_S Jb 10 [[0,1]] [[],[1]] Hl Ip=true/\_L Jb 10 [[0,1]] [[],[1]] Hl [[],[[1]]] Ip Hg Jk J4 Hi=true:=by decide
lemma _bW {R:Type*} [Ae R] [CharP R 3] (a4 a6:R) {z:Aa R} (hz0:C1 z=0) (hz1:D1 1 z=1) (hz3:D1 3 z=1) (hfrob:∀ n≤ 9,D1 n (z.subst (X^3))=D1 n ((_g2 a4 a6 3).subst z)):a4^2+a4+a6=0:=by
 set h:Kc (R:=R) Jb:=_k (_k H7 a4) a6
 have o:=(Hs h [[0,1]] [[],[1]] a4 a6 (by simp[h,_k,_j,H7]) (by simp[h,_k,_j,H7])
  _G.1 _G.2.1 _G.2.2.1 _G.2.2.2).2
 have b:∀ k < 10,D1 k (_g2 a4 a6 3)=h.ev (Hi.getD k []):=fun k hk=>by rw[o k hk,_n];rfl
 have r:D1 3 (_g2 a4 a6 3)=1:=by rw[b 3 (by omega)];simp[Hi,h,_k,_j,H7]
 have qa:=Kw (p:=3) Nat.prime_three a4 a6 r (k:=1) (by omega) hz0 (by simpa using hfrob);rw[A5,hz3,show (Icc 2 3:Ag ℕ)={2,3} by decide] at qa;simp only[Ey (by decide:(2:ℕ) ∉ ({3}:Ag ℕ)),Ez] at qa;rw[show 2*3=6 by decide,show 3*3=9 by decide,b 6 (by omega),b 9 (by omega)] at qa
 have e:C1 (D3 3 z:Aa R)=0:=by rw[<- C2,De (by omega),C2,hz0]
 rw[_h e 3,De (by omega),hz1,Bd] at qa;simp only[Hi,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,h,_k,_j,H7,Ao,Ar] at qa;linear_combination -qa+(a4^2+a4+a6)*Fn R 3
def Gv:P2 3:=[[],[],[],[1],[1],[1],[1],[1,2],[1],[1,1,1],[1,0,1],[1,1],[1,2],[1,1,0,1],[1,2],[1,0,2,1],[1,2,2],[1,0,0,1],[1,1,1],[1,0,1,2,0,2],[1,1],[1,2],[1,1,0,1],[1,2],[1,0,2,1],[1,2,2],[1,0,0,1],[1,1,1,0,1,1,0,1,1]]
def Jl:P2 3:=[[],[],[],[1],[2],[],[1,2],[2],[],[1,0,1],[2,2],[],[1,1,0,1],[2,1],[],[1,2,2],[2,0,0,2],[],[1,0,1,2,0,2],[2,2],[],[1,1,0,1],[2,1],[],[1,2,2],[2,0,0,2],[],[1,0,1,2,1,0,0,1,1]]
def J5:P2 3:=[[],[1],[],[2],[1],[],[2],[1,1],[0,1],[2,2],[1],[0,2,2],[2,2],[1,1,1,1],[0,0,1,1],[2,0,1,2],[1,1,1,1],[0,1,1,2,1],[2,2,1,2],[1,0,0,2],[0,2,0,2,1],[2,2,0,0,2],[1,1,2,2],[0,0,2,0,0,1,2],[2,0,0,0,1],[1,1,0,2,2,2,2],[0,1,2,2,0,1],[2,2,2,1,1,2,1,2]]
def Hk:P2 3:=[[],[2],[2],[],[],[],[],[0,2],[],[0,2],[],[0,1,1],[0,1,2],[0,2,2,2],[0,0,1],[0,0,2,2],[0,1,2,2],[0,2,1,2,2],[0,2,2,0,1],[0,0,0,1],[0,1,2,0,1],[0,1,1,2],[0,2,0,1],[0,0,2,2,1,2,1],[0,0,2,2,1,1,2],[0,1,2,1,1,1,1],[0,2,1,2],[0,2,2,1,1,0,1,1]]
def Io:P2 3:=[[],[],[],[2],[1],[],[1],[2,1],[0,1],[1,2,2],[2,0,1],[0,2,1],[1,2],[2,0,1,2],[0,2,2,2],[1,1,2,2],[2,1,2,1],[0,2,2,1],[1,0,2],[2,2,2,0,0,1],[0,2,0,1,0,1],[1,2,1,2,1],[2,0,1,2,0,1],[0,2,0,1,2,2],[1,1,1,0,1,2],[2,1,0,1],[0,2,2,2,0,2],[1,0,2,0,2,1,2,2,2]]
def Jj:P2 3:=[[],[],[1],[1],[],[],[1,2],[],[0,2,1],[1,0,1],[0,2,2],[0,0,2],[1,2,1,1],[],[0,2],[1],[0,1,0,2],[0,2,2],[1,0,2,0,0,2],[0,2,1,2],[0,0,0,2,2,1],[1,2],[0,0,2,2],[0,2,0,2,1,2],[1,0,1,1,2,2],[0,1,0,2,1,1],[0,2,0,0,1,0,1,1,1],[1,0,1,2,1,0,0,1,1]]
def J3:P2 3:=[[],[],[],[2],[],[],[2],[],[],[2],[],[],[2],[],[],[2,2,0,1],[],[],[2,1,0,2],[],[],[2,1,0,2],[],[],[2],[],[],[2,2,1,1,0,1,2,2]]
def Ig:P2 3:=[[],[],[],[1],[],[],[],[],[],[],[],[],[],[],[],[0,1,0,2],[],[],[],[],[],[0,2,0,1],[],[],[0,1,0,2],[],[],[0,0,2,0,0,2,1,1]]
def Ju:P3 3:=[[[],[],[1],[1],[1],[1],[1,2],[1],[1,1,1]],[[],[1],[1],[1],[1],[1,2],[1],[1,1,1]],[[1],[1],[1],[1],[1,2],[1],[1,1,1]],[[1],[1],[1],[1,2],[1],[1,1,1]],[[1],[1],[1,2],[1],[1,1,1]],[[1],[1,2],[1],[1,1,1]],[[1,2],[1],[1,1,1]],[[1],[1,1,1]],[[1,1,1]]]
def Jr:P3 3:=[[[],[2],[2],[2],[2],[2],[2],[2],[2]],[[2],[2],[2],[2],[2,1],[2],[2],[2,1]],[[2],[2],[2],[2,2],[2,2],[2],[2,2]],[[2],[2],[2,2],[2,2],[2,2],[2,2]],[[2],[2,1],[2,2],[2,2],[2]],[[2],[2],[2],[2,2]],[[2],[2],[2,2]],[[2],[2,1]],[[2]]]
def Iy:P3 3:=[[[],[1]],[[1],[2],[],[],[0,2],[0,2],[0,2],[0,2]],[[],[],[],[0,1],[0,1],[0,1],[0,1]],[[],[],[0,1],[],[0,1],[0,1]],[[],[0,2],[0,1],[0,1],[0,1]],[[],[0,2],[0,1],[0,1]],[[],[0,2],[0,1]],[[],[0,2]]]
set_option maxHeartbeats 800000 in
lemma _y:_S G5 28 [0,1] [0,2,2] [[],[1]] Gv=true/\_L G5 28 [0,1] [0,2,2] [[],[1]] [[],[1]] Gv Gv Jl J5 Hk=true/\_S G5 28 [0,1] [0,2,2] Hk Io=true/\_L G5 28 [0,1] [0,2,2] Hk [[],[1]] Io Gv Jj J3 Ig=true/\It G5 9 [0,1] [0,2,2] Gv Ju Jr Iy=true:=by decide
def G4:Af (ℕ × ℕ × ℕ × P1 3):=[(1,3,1,[2]),(1,4,2,[1,1]),(3,3,2,[2,1]),(1,6,1,[1,2]),(1,7,2,[2])]
def Ij:P2 3:=[[],[1],[2],[1]]
lemma Gn:Hb G5 3 Iy Ij G4=true/\Kq G5 (Ke G5 3 9 Ig (Ij ++ G4.map (·.2.2.2))) [0,2,1,1,1,1,1,2]=true:=by decide
lemma _cX {R:Type*} [Ae R] [CharP R 3] (a4 a6:R) {z:Aa R} (hz0:C1 z=0) (hz1:D1 1 z=1) (hz2:D1 2 z=2) (hz3:D1 3 z=1) (hfrob:∀ n≤ 27,D1 n (z.subst (X^3))=D1 n ((_g2 a4 a6 3).subst z)) (hfg:_fM a4 a6 z 8):D1 4 z=2/\D1 5 z=1+a4/\D1 6 z=2+a4/\D1 7 z=1+2*a4/\D1 8 z=2/\D1 3 (_g2 a4 (2*a4+2*a4^2) 3)=1/\D1 9 z^3-D1 9 z=2*a4^7+a4^6+a4^5+a4^4+a4^3+a4^2+2*a4:=by
 have o:a6=2*a4+2*a4^2:=by linear_combination _bW a4 a6 hz0 hz1 hz3 (fun n hn=>hfrob n (by omega))-(a4^2+a4)*Fn R 3
 subst o;set h:Kc (R:=R) G5:=_k H7 a4
 have u:h.ev [0,1]=a4:=by simp[h,_k,_j,H7]
 have s:h.ev [0,2,2]=2*a4+2*a4^2:=by simp only[h,_k,_j,H7,Ao,Ar];ring
 obtain ⟨hw,hm3⟩:=Hs h [0,1] [0,2,2] a4 (2*a4+2*a4^2) u s
  _y.1 _y.2.1 _y.2.2.1 _y.2.2.2.1
 have v:=Hq h [0,1] [0,2,2] u s (fun n hn=>hw n (by omega)) _y.2.2.2.2
 have b:(ZMod.cast (2:ZMod 3):R)=2:=by simpa[ZMod.castHom_apply] using Ar (Fo (dvd_refl 3) R) 2
 have y:∀ m < Ij.length,D1 m z=h.ev (Ij.getD m []):=fun m hm=>by
  simp only[Ij,Fg,Fh] at hm;interval_cases m<;>simp[Ij,C2,hz0,hz1,hz2,hz3,h,_k,_j,H7,b]
 have e:=_5 h v hz0 hfg G4 Ij (by decide) (by decide) y Gn.1
 have r:D1 3 (_g2 a4 (2*a4+2*a4^2) 3)=1:=by rw[hm3 3 (by omega),_n];simp[Ig,h,_k,_j,H7]
 refine ⟨by simpa[Ij,G4,h,_k,_j,H7,b] using e 4 (by decide),by simpa[Ij,G4,h,_k,_j,H7] using e 5 (by decide),by simpa[Ij,G4,h,_k,_j,H7,b] using e 6 (by decide),?_,by simpa[Ij,G4,h,_k,_j,H7,b] using e 8 (by decide),r,?_⟩
 . have:=e 7 (by decide);simp only[Ij,G4,h,_k,_j,H7,Fi,List.map_nil,List.cons_append,List.nil_append,Fd,Fc,An,Ar,Av,Ax] at this;linear_combination this
 . have h0:=Kw (p:=3) Nat.prime_three a4 (2*a4+2*a4^2) r
    (k:=2) (by omega) hz0 (by simpa using hfrob)
   rw[show (3:ℕ)^2=9 by decide] at h0
   rw[h0,I0 h a4 (2*a4+2*a4^2) (m:=9) (by omega) (fun n hn=>hm3 n (by omega))
    (Z:=Ij ++ G4.map (·.2.2.2)) (fun m hm=>by rw[_n];exact e m hm)
    (fun m hm=>Hj h _ (by simp[Ij,G4];omega)),Jq h Gn.2]
   simp only[h,_k,_j,H7,Ao,An,Ar];ring
end Np
end Mod2Section
section Mod3Section
namespace Nq
open Ns PowerSeries Finset
namespace _A
abbrev PS:=ZW
abbrev Pl:=Y0
abbrev M2(F:Type*)[CommSemiring F]:=ZZ (Fin 2) F
abbrev AC(p:ℕ)[Fact p.Prime]:=AlgebraicClosure (ZMod p)
abbrev Zp(p:ℕ):=ZMod p
abbrev cA:=@Y3
abbrev aM:=@Y1
abbrev mA:=@HasAntidiagonal.mem_antidiagonal
abbrev sC:=@sum_congr
abbrev sS:=@sum_eq_single
abbrev sZ:=@sum_eq_zero
abbrev sA:=@Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
abbrev mR:=@mem_range
abbrev c0c:=@coeff_zero_eq_constantCoeff
abbrev ccm:=@coeff_C_mul
abbrev cm:=@coeff_mul
abbrev cxp:=@coeff_X_pow_mul'
abbrev cS:=@coe_substAlgHom
abbrev m0:=@Yf
abbrev z0:=@Yg
abbrev mM:=@Y5
abbrev mP:=@Y6
abbrev m1:=@Yb
abbrev mZ:=@Ya
abbrev mW:=@Y7
abbrev moN:=@Yd
abbrev iN:=@if_neg
abbrev iP:=@if_pos
abbrev pcc:=@Polynomial.coeff_C_mul
abbrev _hM:=@Zz
abbrev pcd:=@Polynomial.coeff_derivative
abbrev fsc:=@Polynomial.finsetSum_coeff
abbrev czd:=@Zy
abbrev ndu:=@Polynomial.natDegree_eq_zero_of_isUnit
abbrev mcm:=@MvPolynomial.coeff_monomial
abbrev mcz:=@MvPolynomial.coeff_zero
abbrev mcC:=@MvPolynomial.coeff_C
abbrev mc1:=@MvPolynomial.coeff_one
abbrev mcM:=@MvPolynomial.coeff_map
abbrev _gO:=@MvPolynomial.coeff_sum
abbrev _gT:=@Zr
abbrev mev:=@Zs
abbrev mS:=@MvPolynomial.mem_support_iff
abbrev nS:=@MvPolynomial.notMem_support_iff
abbrev sN:=@MvPolynomial.support_nonempty
abbrev mSS:=@ZL
abbrev uip:=@UniqueFactorizationMonoid.irreducible_iff_prime
abbrev sqi:=@squarefree_iff_irreducible_sq_not_dvd_of_ne_zero
section
abbrev _gV:=@Zv
abbrev PX:=@ZG
abbrev PC:=@ZH
abbrev MX:=@Zw
abbrev MC:=@Zx
abbrev MM:=@Zu
abbrev pD:=@ZC
abbrev s0(n:ℕ):Fin 2 →₀ ℕ:=Finsupp.single 0 n
abbrev s1(n:ℕ):Fin 2 →₀ ℕ:=Finsupp.single 1 n
end
lemma ma{n:ℕ}{p:ℕ×ℕ}(h:p∈antidiagonal n):p.1+p.2=n:=mA.mp h
lemma ieq{R:Type*}[Y2 R]{a x y:R}(h1:a*x=1)(h2:a*y=1):x=y:=by linear_combination y*h1-x*h2
lemma c0p{R:Type*}[Y2 R]{g:PS R}(h:coeff 0 g=0):∀d m,m< d->coeff m (g^d)=0
|0,_,_=>by omega
|d+1,m,_=>by
 rw[Yn,cm];refine sZ fun q hq=>?_;have:=ma hq;by_cases h2:q.2=0
 . rw[h2,h,m0]
 . rw[c0p h d q.1 (by omega),z0]
lemma c1p{R:Type*}[Y2 R]{g:PS R}(h:coeff 0 g=0):∀d,coeff d (g^d)=coeff 1 g^d
|0=>by simp
|d+1=>by
 rw[Yn,cm,sS (d,1)]
 . rw[c1p h d,Yn]
 . intro q hq hn;have:=ma hq
   by_cases h2:q.2=0
   . rw[h2,h,m0]
   . rw[c0p h d q.1 (by by_contra hg;exact hn (Prod.ext (by omega) (by omega))),z0]
 . exact fun hn=>(hn (mA.mpr (rfl:d+1=d+1))).elim
end _A
section CubicModel
open _A
variable {R:Type*} [Y2 R]
lemma _A.c2{f g:PS R}(hf:coeff 0 f=0)(hg:coeff 0 g=0)(m:ℕ):coeff m (f*g)=∑i∈Ico 1 m,coeff i f*coeff (m-i) g:=by
 rw[cm,sA];cases m with
|zero=>simp[hf]
|succ m=>
  rw[sum_range_succ,sum_range_succ'];simp only[Nat.sub_self,Nat.sub_zero,hf,hg,z0,m0,Yl];exact sum_bij (fun k _=>k+1) (fun k hk=>by simp at hk ⊢;omega) (fun _ _ _ _ h=>by omega)
   (fun i hi=>by simp at hi;exact⟨i-1,mR.mpr (by omega),by omega⟩) (fun _ _=>rfl)
lemma _A.c2e{f1 f2 g1 g2:PS R}(a1:coeff 0 f1=0)(a2:coeff 0 f2=0)(b1:coeff 0 g1=0)(b2:coeff 0 g2=0){m:ℕ}(hf:∀k< m,coeff k f1=coeff k f2)(hg:∀k< m,coeff k g1=coeff k g2):coeff m (f1*g1)=coeff m (f2*g2):=by
 rw[cm,cm];refine sC rfl fun q hq=>?_;have:=ma hq;by_cases h1:q.1=0
 . rw[h1,a1,a2,z0,z0]
 . by_cases h2:q.2=0
   . rw[h2,b1,b2,m0,m0]
   . rw[hf q.1 (by omega),hg q.2 (by omega)]
def _eF(a2 a4 a6:R):ℕ->R
|0|1|2=>0
|3=>1
|n+4=>a2*_eF a2 a4 a6 (n+2)+a4*(∑p∈(antidiagonal (n+3)).attach,_eF a2 a4 a6 p.1.1*_eF a2 a4 a6 p.1.2)+a6*(∑i∈(Ico 1 (n+4)).attach,_eF a2 a4 a6 i.1*∑j∈(Ico 1 (n+4-i.1)).attach,_eF a2 a4 a6 j.1*_eF a2 a4 a6 (n+4-i.1-j.1))
termination_by k=>k
decreasing_by
 all_goals simp_wf
 all_goals first|omega|(have:=ma p.2;omega)|(have:=mem_Ico.mp i.2;have:=mem_Ico.mp j.2;omega)|(have:=mem_Ico.mp i.2;omega)
abbrev _A.wC:=@_eF
section
def _ge(a2 a4 a6:R):ZW R:=Z9 (_eF a2 a4 a6)
abbrev _A.wCu:=@_ge
@[simp] lemma _et(a2 a4 a6:R)(n:ℕ):coeff n (_ge a2 a4 a6)=_eF a2 a4 a6 n:=coeff_mk n _
lemma _do(a2 a4 a6:R):_eF a2 a4 a6 0=0:=by rw[_eF]
lemma _d7(a2 a4 a6:R):_eF a2 a4 a6 1=0:=by rw[_eF]
lemma _d8(a2 a4 a6:R):_eF a2 a4 a6 2=0:=by rw[_eF]
abbrev _A.w0:=@_do
lemma _A.wC3(a b c:R):_eF a b c 3=1:=by rw[_eF]
lemma _A.wV(a b c:R):_ge a b c=X^3*Z9 (fun n=>wC a b c (n+3)):=by
 ext n;rw[cxp];match n with
|0|1|2=>simp[w0,_d7,_d8]
|n+3=>rw[iP (by omega),show n+3-3=n by omega,coeff_mk,_et]
lemma _bL(a2 a4 a6:R):constantCoeff (_ge a2 a4 a6)=0:=by rw[<-c0c,_et,w0]
lemma _f4(a2 a4 a6:R):_ge a2 a4 a6=X^3+C a2*X^2*_ge a2 a4 a6+C a4*X*(_ge a2 a4 a6)^2+C a6*(_ge a2 a4 a6)^3:=by
 set w:=_ge a2 a4 a6;ext n;match n with
|0|1|2|3=>
 set V:=Z9 fun k=>wC a2 a4 a6 (k+3);have hv:w=X^3*V:=wV a2 a4 a6;rw[hv,show X^3+C a2*X^2*(X^3*V)+C a4*X*(X^3*V)^2+C a6*(X^3*V)^3=X^3+C a2*(X^5*V)+C a4*(X^7*V^2)+C a6*(X^9*V^3) by ring,<-hv];simp[w,w0,_d7,_d8,wC3,coeff_X_pow,cxp]
|n+4=>
 have h0:coeff 0 w=0:=by simp[w,w0]
 have h3:coeff (n+4) (w^3)=∑i∈Ico 1 (n+4),coeff i w*∑j∈Ico 1 (n+4-i),coeff j w*coeff (n+4-i-j) w:=(by rw[show w^3=w*(w*w) by ring,c2 h0 (by simp[cm,h0])];exact sC rfl fun _ _=>by rw[c2 h0 h0]);simp only[mP,coeff_X_pow,show n+4≠3 by omega,↓reduceIte,Ym,Yj,ccm,cxp,show 2<=n+4 by omega,show n+4-2=n+2 by omega,coeff_succ_X_mul];rw[sq,cm,h3];dsimp[w];simp only[_et];rw[_eF];set g:=_eF a2 a4 a6;refine congrArg₂ (·+·) (congrArg₂ (·+·) rfl (cA _ (sum_attach _ fun(p:ℕ×ℕ)=>g p.1*g p.2))) (cA _ ?_);simp_rw[show ∀i:{x//x∈Ico 1 (n+4)},(∑j∈(Ico 1 (n+4-i.1)).attach,g j.1*g (n+4-i.1-j.1))=∑j∈Ico 1 (n+4-i.1),g j*g (n+4-i.1-j) from fun i=>sum_attach _ fun j=>g j*g (n+4-i.1-j)];exact sum_attach _ fun i=>g i*∑j∈Ico 1 (n+4-i),g j*g (n+4-i-j)
lemma _A.cuq{a b c:R}{z u v:PS R}(hz:coeff 0 z=0)(h1:coeff 0 u=0)(h2:coeff 0 v=0)(e1:u=z^3+C a*z^2*u+C b*z*u^2+C c*u^3)(e2:v=z^3+C a*z^2*v+C b*z*v^2+C c*v^3):u=v:=by
 ext n;induction n using ZT with|h n ih=>
 cases n with
|zero=>rw[h1,h2]
|succ m=>
 rw[cA (coeff (m+1)) e1,cA (coeff (m+1)) e2];simp only[mP,Yj,ccm];have z2:=c0p hz 2 0 (by omega);have u2:=c0p h1 2 0 (by omega);have v2:=c0p h2 2 0 (by omega);have sqe:∀k< m+1,coeff k (u^2)=coeff k (v^2):=fun k hk=>by rw[sq,sq];exact c2e h1 h2 h1 h2 (fun j hj=>ih j (by omega)) (fun j hj=>ih j (by omega))
 rw[c2e z2 z2 h1 h2 (fun _ _=>rfl) ih,c2e hz hz u2 v2 (fun _ _=>rfl) sqe,show u^3=u^2*u by ring,show v^3=v^2*v by ring,c2e u2 v2 h1 h2 sqe ih]
lemma _ep{a2 a4 a6:R}{w:ZW R}(h0:coeff 0 w=0)(heq:w=X^3+C a2*X^2*w+C a4*X*w^2+C a6*w^3):w=_ge a2 a4 a6 :=
 cuq (by simp) h0 (by simp[w0]) heq (_f4 a2 a4 a6)
lemma _fe{S:Type*}[Y2 S](f:R →+* S)(a2 a4 a6:R):Z8 f (_ge a2 a4 a6)=_ge (f a2) (f a4) (f a6) :=
 _ep (by simp[w0]) (by simpa[mP,mM,mW] using cA (Z8 f) (_f4 a2 a4 a6))
lemma _A.hnX:HasSubst (-X:PS R):=HasSubst.of_constantCoeff_zero' (by simp)
lemma _A.hCR(r:R):MvPowerSeries.C r=(C r:PS R):=rfl
lemma _A.wCneg(a b c:R):(wCu a b c).subst (-X)=-wCu a b c:=by
 have hs:=cA (substAlgHom (hnX (R:=R))) (_f4 a b c);simp only[mP,mM,mW,cS,subst_C,subst_X (hnX (R:=R)),hCR]at hs;have h0:coeff 0 (-(wCu a b c).subst (-X:PS R))=0:=(by rw[Y9,c0c];have hc:constantCoeff ((wCu a b c).subst (-X:PS R))=0:=constantCoeff_subst_eq_zero (show constantCoeff (-X:PS R)=0 by simp) _ (_bL a b c);rw[hc,neg_zero]);have hu:-(wCu a b c).subst (-X)=wCu a b c:=_ep h0 (by linear_combination -hs);linear_combination -hu
def _d2(a2 a4 a6:R):ZW R:=1-C a2*X^2-C (2*a4)*X*_ge a2 a4 a6-C (3*a6)*(_ge a2 a4 a6)^2
abbrev _A.oCd:=@_d2
lemma _A.c0od(a b c:R):constantCoeff (oCd a b c)=1:=by simp[oCd,_d2,_bL]
def _eS(a2 a4 a6:R):ZW R:=(_d2 a2 a4 a6).invOfUnit 1
abbrev _A.oCu:=@_eS
lemma _au(a2 a4 a6:R):_d2 a2 a4 a6*_eS a2 a4 a6=1:=mul_invOfUnit _ _ (by simpa using c0od a2 a4 a6)
abbrev _A.oCm:=@_au
lemma _aW(a2 a4 a6:R):constantCoeff (_eS a2 a4 a6)=1:=by simpa[c0od] using cA constantCoeff (oCm a2 a4 a6)
lemma _dR{S:Type*}[Y2 S](f:R →+* S)(a2 a4 a6:R):Z8 f (_eS a2 a4 a6)=_eS (f a2) (f a4) (f a6) :=
 ieq (by rw[<-show Z8 f (_d2 a2 a4 a6)=_d2 (f a2) (f a4) (f a6) by simp[_d2,_fe,moN],<-mM,oCm,m1]) (oCm _ _ _)
lemma _b1(a2 a4 a6:R):(_eS a2 a4 a6).subst (-X)=_eS a2 a4 a6:=by
 have hd:(oCd a2 a4 a6).subst (-X)=oCd a2 a4 a6:=(by rw[<-cS (hnX (R:=R))];dsimp[oCd,_d2];simp only[Y8,m1,mM,mW,cS,subst_C,subst_X (hnX (R:=R)),wCneg,hCR];ring);exact ieq (by simpa only[mM,m1,cS,hd] using cA (substAlgHom (hnX (R:=R))) (oCm a2 a4 a6)) (oCm a2 a4 a6)
lemma _A.cNegX(f:PS R)(n:ℕ):coeff n (f.subst (-X))=(-1:R)^n*coeff n f:=by
 have hp:∀d:ℕ,(-X:PS R)^d=C ((-1:R)^d)*X^d:=fun d=>by rw[show(-X:PS R)=C (-1:R)*X by simp,mul_pow,mW]
 rw[coeff_subst' (hnX (R:=R)),finsum_eq_single _ n]
 . rw[hp,ccm,coeff_X_pow_self,Yh,smul_eq_mul,Yk]
 . intro d hd;rw[hp,ccm,coeff_X_pow,iN hd.symm,m0,smul_zero]
lemma _A.omCd(a b c:R):oCd a b c*(wCu a b c-X*derivative R (wCu a b c))=-2*wCu a b c:=by
 have hw:=_f4 a b c;have dw:=cA (derivative R) hw;simp[Derivation.leibniz]at dw;dsimp[oCd,_d2];rw[mM,mM,moN,moN];linear_combination 3*hw-X*dw
def _gf(A B:R):ZW R:=_ge 0 A B
abbrev _A.wSh:=@_gf
lemma _f5(A B:R):_gf A B=X^3+C A*X*(_gf A B)^2+C B*(_gf A B)^3:=by simpa[_gf] using _f4 (0:R) A B
def _d4(A B:R):ZW R:=1-C (2*A)*X*_gf A B-C (3*B)*(_gf A B)^2
abbrev _A.oSd:=@_d4
lemma _A.osd(A B:R):_d4 A B=_d2 0 A B:=by simp[_d4,_d2,_gf]
def _eU(A B:R):ZW R:=(_d4 A B).invOfUnit 1
abbrev _A.oSh:=@_eU
lemma _ej(A B:R):_eU A B=_eS 0 A B:=by simp[_eU,_eS,osd]
lemma _av(A B:R):_d4 A B*_eU A B=1:=by rw[osd,_ej];exact oCm 0 A B
end
end CubicModel
section CoordinateChange
open _A
variable {R:Type*} [Y2 R]
section
section CC6
variable (h6:Yq (6:R))
def _fz:R:=3*((h6.unit⁻¹:Rˣ):R)
def _f0:R:=2*((h6.unit⁻¹:Rˣ):R)
abbrev _A.i2:=@_fz
abbrev _A.i3:=@_f0
lemma _cN:(2:R)*_fz h6=1:=by dsimp[_fz];linear_combination h6.mul_val_inv
lemma _cj:(3:R)*_f0 h6=1:=by dsimp[_f0];linear_combination h6.mul_val_inv
def _fZ(a4:R):R:=-a4-_fz h6^4*_f0 h6
def _ga(a4 a6:R):R:=-a6+a4*(_fz h6^2*_f0 h6)+_fz h6^5*_f0 h6^3
def _dT(a4 a6:R):ZW R:=(X+C (_fz h6^2*_f0 h6)*_fP a4 a6)*(1-C (_fz h6)*X).invOfUnit 1
abbrev _A.pTS:=@_dT
lemma _a5(a4 a6:R):constantCoeff (_dT h6 a4 a6)=0:=by
 have h0:constantCoeff (_fP a4 a6)=0:=by rw[<-c0c,_dX,_eE]
 simp[_dT,h0]
abbrev _A.cp0:=@_a5
lemma _bg(a4 a6:R):HasSubst (_dT h6 a4 a6):=HasSubst.of_constantCoeff_zero' (cp0 h6 a4 a6)
abbrev _A.hpS:=@_bg
lemma _aU(a4 a6:R):coeff 1 (_dT h6 a4 a6)=1:=by
 have h0:constantCoeff (_fP a4 a6)=0:=by rw[<-c0c,_dX,_eE]
 have h1:coeff 1 (_fP a4 a6)=0:=by rw[_dX,_fc]
 rw[_dT,cm,sA,sum_range_succ,sum_range_succ,sum_range_zero];set t:=i2 h6^2*i3 h6;simp[h0,h1]
lemma _A.t12(a4 a6:R):
    let c:PS R:=C (i2 h6);let d:PS R:=C (i3 h6);let t:=c^2*d
    12*t=1/\1-c*X=1-6*t*X/\c^3*d=6*t^2/\C (_fZ h6 a4)=-C a4-3*t^2/\C (_ga h6 a4 a6)=-C a6+C a4*t+2*t^3:=by
 dsimp;set c:PS R:=C (i2 h6);set d:PS R:=C (i3 h6);set t:=c^2*d;have h2:(2:PS R)*c=1:=by rw[<-moN C 2,<-mM,_cN h6,m1]
 have h3:(3:PS R)*d=1:=by rw[<-moN C 3,<-mM,_cj h6,m1]
 refine⟨by linear_combination (2*c+1)*(3*d)*h2+h3,
  cA (1-·*X) (show c=6*t by linear_combination -c*(3*d)*h2-c*h3),
  by linear_combination -(c^3*d)*(3*d)*h2-(c^3*d)*h3,
  by simp only[_fZ,Y8,Y9,mM,mW];linear_combination (c^4*d)*h3,
  by simp only[_ga,mP,Y9,mM,mW];linear_combination -(c^5*d^3)*h2⟩
lemma _aE(a4 a6:R):(_gf (_fZ h6 a4) (_ga h6 a4 a6)).subst (_dT h6 a4 a6)=_fP a4 a6*(1-C (_fz h6)*X).invOfUnit 1:=by
 set A:=_fZ h6 a4;set B:=_ga h6 a4 a6;set w:=_fP a4 a6;set z:=pTS h6 a4 a6;set c:PS R:=C (i2 h6);set t:PS R:=c^2*C (i3 h6);set e:=1-c*X;set u:=e.invOfUnit 1;have hu:e*u=1:=mul_invOfUnit e 1 (by simp[e]);obtain⟨h12,he,_,hA,hB⟩:=t12 h6 a4 a6;have h1:w*e^2=(X+t*w)^3+C A*(X+t*w)*w^2+C B*w^3:=by rw[hA,hB,show e=1-6*t*X from he];linear_combination _ff a4 a6+(3*t*X^2*w-X*w)*h12
 have h2:w*u=z^3+C (0:R)*z^2*(w*u)+C A*z*(w*u)^2+C B*(w*u)^3:=(by have m:=cA (·*u^3) h1;dsimp[z,pTS,_dT];rw[show C (i2 h6^2*i3 h6)=t by simp[t,c],mZ,z0,z0,Yl];linear_combination m-w*u*(e*u+1)*hu);have s:=hpS h6 a4 a6;exact cuq (by rw[c0c];exact cp0 h6 a4 a6) (by rw[c0c];exact constantCoeff_subst_eq_zero (cp0 h6 a4 a6) _ (_bL 0 _ _))
  (by rw[c0c,mM,<-c0c,_dX,_eE,z0])
  (by simpa only[mP,mM,mW,cS,subst_C,subst_X s,hCR,mZ,z0,Yl] using cA (substAlgHom s) (_f5 A B)) h2
lemma _aq(a4 a6:R):(_eU (_fZ h6 a4) (_ga h6 a4 a6)).subst (_dT h6 a4 a6)*derivative R (_dT h6 a4 a6)=_eB a4 a6:=by
 set A:=_fZ h6 a4;set B:=_ga h6 a4 a6;set w:=_fP a4 a6;set z:=pTS h6 a4 a6;set om:=_eB a4 a6;set od:=_eT a4 a6;set c:PS R:=C (i2 h6);set d:PS R:=C (i3 h6);set t:=c^2*d;set e:=1-c*X;set u:=e.invOfUnit 1;set sd:=(oSd A B).subst z;set os:=(oSh A B).subst z;set D:=derivative R;have hu:e*u=1:=mul_invOfUnit e 1 (by simp[e]);have s:=hpS h6 a4 a6;have hw:=_ff a4 a6;have dw:=cA D hw;simp[D,Derivation.leibniz]at dw;have qa:od=1-X+2*C a4*X*w+3*C a6*w^2:=by dsimp[od,_eT];rw[mM,mM,moN,moN]
 have qb:od*D w=3*X^2+w-C a4*w^2:=by rw[qa];linear_combination dw
 have ht:C (i2 h6^2*i3 h6)=t:=by simp[t,c,d]
 have zm:e*z=X+t*w:=by dsimp[z,pTS,_dT];rw[ht,mul_left_comm,hu,Yh]
 have dz:=cA D zm;have dc:D c=0:=derivative_C;have dt:D t=0:=by rw[<-ht];exact derivative_C
 simp[D,e,Derivation.leibniz,dc,dt]at dz;have qe:e^2*D z=e*(1+t*D w)+c*(X+t*w):=by dsimp[e,D]at *;linear_combination e*dz+c*zm
 obtain⟨h12,he,h3,hA,hB⟩:=t12 h6 a4 a6;have qf:sd*e^2=e^2-2*C A*(X+t*w)*w-3*C B*w^2:=by
  have h1:sd=1-2*C A*z*(w*u)-3*C B*(w*u)^2:=(by dsimp[sd];rw[<-cS s];dsimp[oSd,_d4];simp only[Y8,m1,mM,mW,moN,cS,subst_C,subst_X s,hCR];rw[show(wSh A B).subst z=w*u from _aE h6 a4 a6]);rw[h1];linear_combination -2*C A*w*u*e*zm+(-2*C A*(X+t*w)*w-3*C B*w^2*(e*u+1))*hu
 have hc:od*(e^2*D z)=sd*e^2:=(by rw[qe,qf,hA,hB,show od*(e*(1+t*D w)+c*(X+t*w))=od*(1+(c^3*d)*w)+e*t*(od*D w) by dsimp[e,t];ring,qb,h3,show e=1-6*t*X from he,qa];linear_combination 18*t^2*hw+(X-3*t*X^2-t*w)*h12);have qg:od*D z=sd:=by linear_combination u^2*hc-(od*D z-sd)*(e*u+1)*hu
 have qi:sd*os=1:=by simpa only[sd,os,mM,m1,cS] using cA (substAlgHom s) (_av A B)
 linear_combination -(os*D z)*_aJ a4 a6+om*os*qg+om*qi
end CC6
lemma _aO{p:ℕ}[CharP R p](hp:p.Prime){n:ℕ}(hn:¬p∣n):Yq (n:R):=by
 have h:=Nat.gcd_eq_gcd_ab n p;rw[(Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr hn)).gcd_eq_one]at h;exact isUnit_iff_exists_inv.mpr ⟨(Nat.gcdA n p:R),by simpa[CharP.cast_eq_zero R p] using (cA (Int.cast:ℤ->R) h).symm⟩
lemma _cf{p:ℕ}[CharP R p](hp:p.Prime)(hp5:5<=p):Yq (6:R):=by
 simpa using _aO (R:=R) hp (n:=6) fun h=>by
  have:=Nat.le_of_dvd (by omega) h;rcases(show p=5\/p=6 by omega) with rfl|rfl
  . norm_num at h
  . exact absurd hp (by decide)
lemma _ae{p:ℕ}[CharP R p](hp:p.Prime)(hp5:5<=p)(a4 a6:R):coeff (p-1) (_eB a4 a6)=coeff (p-1) (_eU (_fZ (_cf hp hp5) a4) (_ga (_cf hp hp5) a4 a6)):=by
 set h6:=_cf (R:=R) hp hp5;set f:=_eU (_fZ h6 a4) (_ga h6 a4 a6);set g:=pTS h6 a4 a6;set D:=derivative R;have g0:coeff 0 g=0:=by rw[c0c];exact cp0 h6 a4 a6
 have hs:∀k< p,coeff k (f.subst g)=∑d∈range p,coeff d f*coeff k (g^d):=fun k hk=>by
  rw[coeff_subst' (hpS h6 a4 a6),finsum_eq_sum_of_support_subset _ (s:=range p)]
  . exact sC rfl fun _ _=>by simp[smul_eq_mul,g]
  . intro d hd;simp only[Function.mem_support,ne_eq,smul_eq_mul]at hd;rw[mem_coe,mR];by_contra h;exact hd (by rw[c0p g0 d k (by omega),m0])
 rw[<-_aq h6 a4 a6,cm];have qa:∑q∈antidiagonal (p-1),coeff q.1 (f.subst g)*coeff q.2 (D g)=∑d∈range p,coeff d f*coeff (p-1) (g^d*D g):=by
  have h1:∀q∈antidiagonal (p-1),coeff q.1 (f.subst g)*coeff q.2 (D g)=∑d∈range p,coeff d f*(coeff q.1 (g^d)*coeff q.2 (D g)):=fun q hq=>by
   have:=ma hq;rw[hs q.1 (by omega),sum_mul];exact sC rfl fun _ _=>by ring
  rw[sC rfl h1,sum_comm];exact sC rfl fun d _=>by rw[<-mul_sum,cm]
 rw[qa,sS (p-1)]
 . rw[cm,sS (p-1,0),c1p g0,coeff_derivative,_aU];simp
   . intro q hq hn;have:=ma hq;rw[c0p g0 (p-1) q.1 (by by_contra h;exact hn (Prod.ext (by omega) (by omega))),z0]
   . exact fun hn=>(hn (mA.mpr (by omega:p-1+0=p-1))).elim
 . intro d hd hn;rw[mR]at hd
   have dp:((d+1:ℕ):R)*coeff (p-1) (g^d*D g)=0:=by
    rw[<-ccm,<-show D (g^(d+1))=C ((d+1:ℕ):R)*(g^d*D g) by dsimp[D];rw[derivative_pow,Nat.add_sub_cancel];simp[Yj],
     coeff_derivative,show(p-1:ℕ)+1=p by omega,show(((p-1:ℕ):R)+1)=(p:R) by rw[<-Nat.cast_succ];exact cA Nat.cast (Nat.sub_add_cancel hp.pos),
     CharP.cast_eq_zero R p,m0]
   rw[(_aO (R:=R) hp (n:=d+1) fun h=>by have:=Nat.le_of_dvd (by omega) h;omega).mul_right_eq_zero.mp dp,m0]
 . exact fun hn=>(hn (mR.mpr (by omega))).elim
end
end CoordinateChange
section DeuringFormula
open _A
variable {R:Type*} [Y2 R]
section
def _eu(a2 a4 a6:R)(k:ℕ):R:=((ZG^3+ZH a2*ZG^2+ZH a4*ZG+ZH a6)^k).coeff (2*k)
def _e8(A B:R)(k:ℕ):R:=((ZG^3+ZH A*ZG+ZH B)^k).coeff (2*k)
abbrev _A.dC:=@_eu
abbrev _A.dP:=@_e8
lemma _aD(A B:R)(k:ℕ):_e8 A B k=_eu 0 A B k:=by simp[_e8,_eu]
lemma _de{S:Type*}[Y2 S](f:R →+* S)(a2 a4 a6:R)(k:ℕ):f (_eu a2 a4 a6 k)=_eu (f a2) (f a4) (f a6) k:=by
 dsimp[_eu];rw[<-Polynomial.coeff_map,Polynomial.map_pow];simp
lemma _dw{S:Type*}[Y2 S](f:R →+* S)(A B:R)(k:ℕ):f (_e8 A B k)=_e8 (f A) (f B) k:=by
 rw[_aD,_aD];simpa using _de f 0 A B k
private abbrev _fR:=ZZ (Fin 3) ℚ
private abbrev _fS:=ZZ (Fin 3) ℤ
abbrev _A.Q3:=_fR
lemma _A.dQ(k:ℕ):coeff (2*k) (oCu (MX 0:Q3) (MX 1) (MX 2))=dC (MX 0:Q3) (MX 1) (MX 2) k:=by
 set a:Q3:=MX 0;set b:Q3:=MX 1;set c:Q3:=MX 2;set w:=wCu a b c;set om:=oCu a b c;set D:=derivative Q3;set V:PS Q3:=Z9 fun n=>wC a b c (n+3);set U:=V.invOfUnit 1;set Y:=V*X^2;have V0:constantCoeff V=1:=by rw[<-c0c,coeff_mk,Ym];exact wC3 a b c
 have VU:V*U=1:=mul_invOfUnit V 1 (by simpa using V0);have wU:w*U=X^3:=by rw[show w=X^3*V from wV a b c,Yj,VU,Yh]
 have hY:1+C a*Y+C b*Y^2+C c*Y^3=V:=by apply X_pow_mul_cancel (k:=3);have hw:=_f4 a b c;rw[wV a b c]at hw;linear_combination -hw
 have Ud:V*(2*U-X*D U)=2*om:=(by have h1:2*U*om=2*U-X*D U:=(by apply X_pow_mul_cancel (k:=3);have hd:=cA D wU;simp[D,Derivation.leibniz]at hd;linear_combination (-U-2*U*om-X*D U)*wU+X*U*hd+U^2*om*omCd a b c-U^2*(w-X*D w)*oCm a b c);rw[<-h1];linear_combination 2*om*VU);set Q0:Pl Q3:=PX^3+PC a*PX^2+PC b*PX+PC c;set R0:Pl Q3:=1+PC a*PX+PC b*PX^2+PC c*PX^3;have qa:R0=Polynomial.reflect 3 Q0:=by
  rw[show Q0=PC 1*PX^3+PC a*PX^2+PC b*PX^1+PC c*PX^0 by simp[Q0],Polynomial.reflect_add,Polynomial.reflect_add,Polynomial.reflect_add,
   Polynomial.reflect_C_mul_X_pow,Polynomial.reflect_C_mul_X_pow,Polynomial.reflect_C_mul_X_pow,Polynomial.reflect_C_mul_X_pow]
  simp[R0,Polynomial.revAt_le (by decide:3<=3),Polynomial.revAt_le (by decide:2<=3),Polynomial.revAt_le (by decide:1<=3),Polynomial.revAt_le (by decide:0<=3)]
 have qb:Q0.natDegree<=3:=by dsimp[Q0];compute_degree!
 have qe:∀n,R0^n=Polynomial.reflect (3*n) (Q0^n):=fun n=>by
  induction n with
 |zero=>simp
 |succ n ih=>
   have nd:(Q0^n).natDegree<=3*n:=Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left n qb).trans_eq (Yk n 3));rw[Yn,Yn,ih,qa,show 3*(n+1)=3*n+3 by omega,Polynomial.reflect_mul _ _ nd qb]
 have qf:(R0^k).natDegree<=3*k:=Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k (by dsimp[R0];compute_degree!)).trans_eq (Yk k 3));set W:=U^k*V*(2*U-X*D U);have h2:(2:Q3)*coeff (2*k) om=∑i∈range (3*k+1),(R0^k).coeff i*coeff (2*k) (X^(2*i)*(V^(i+1)*U^k*(2*U-X*D U))):=by
  have h1:=cA (·*W) (show ∑i∈range (3*k+1),C ((R0^k).coeff i)*Y^i=V^k by
   rw[<-Polynomial.eval₂_eq_sum_range' C (by omega: (R0^k).natDegree< 3*k+1) Y,Polynomial.eval₂_pow];congr 1;simp[R0,hY])
  rw[show V^k*W=2*om by rw[show V^k*W=(V*U)^k*(V*(2*U-X*D U)) by dsimp[W];ring,VU,one_pow,Yi,Ud],sum_mul]at h1;rw[<-ccm,show C (2:Q3)*om=2*om by rw[moN],<-h1,Yc];exact sC rfl fun i _=>by rw[show C ((R0^k).coeff i)*Y^i*W=C ((R0^k).coeff i)*(X^(2*i)*(V^(i+1)*U^k*(2*U-X*D U))) by dsimp[Y,W];ring,ccm]
 rw[sS k]at h2
 . rw[cxp,iP le_rfl,Nat.sub_self,show V^(k+1)*U^k*(2*U-X*D U)=2*(V*U)^(k+1)-(V*U)^k*(X*V*D U) by ring,VU]at h2
   simp[Yj]at h2;rw[qe k,Polynomial.coeff_reflect,Polynomial.revAt_le (by omega),show 3*k-k=2*k by omega]at h2;exact mul_left_cancel₀ (by norm_num:(2:Q3)≠0) (by rw[h2,Yk];rfl)
 . intro i hi hn;rw[mR]at hi;rw[cxp]
   by_cases lt:k< i
   . rw[iN (by omega),m0]
   . set r:=k-i;set Z:=2*U^r-X*U^(r-1)*D U;rw[iP (by omega),show 2*k-2*i=2*r by omega]
     have ht:V^(i+1)*U^k*(2*U-X*D U)=Z:=(by rw[show k=i+1+(r-1) by omega,pow_add U,show V^(i+1)*(U^(i+1)*U^(r-1))*(2*U-X*D U)=(V*U)^(i+1)*(2*(U^(r-1)*U)-X*U^(r-1)*D U) by ring,VU,one_pow,Yi,<-Yn,show r-1+1=r by omega]);have hz:(r:Q3)*coeff (2*r) Z=0:=(by obtain⟨t,h2r⟩:∃t,2*r=t+1:=⟨2*r-1,by omega⟩;rw[<-ccm,show C (r:Q3)*Z=C ((2*r:ℕ):Q3)*U^r-X*D (U^r) by dsimp[Z,D];rw[derivative_pow,Ye,Ye,Nat.cast_mul,Nat.cast_ofNat];ring,Y8,ccm,h2r,coeff_succ_X_mul,coeff_derivative];push_cast;ring);rw[ht,mul_left_cancel₀ (by exact_mod_cast (show r≠0 by omega):(r:Q3)≠0) (show(r:Q3)*coeff (2*r) Z=(r:Q3)*0 by rw[hz,m0]),m0]
 . exact fun hn=>(hn (mR.mpr (by omega))).elim
lemma _A.sp3(a2 a4 a6:R)(n:ℕ):coeff n (oCu a2 a4 a6)=(_gT ![a2,a4,a6]).toRingHom (coeff n (oCu (MX 0:_fS) (MX 1) (MX 2))):=by
 have h:=cA (coeff n) (_dR (_gT ![a2,a4,a6]).toRingHom (MX 0:_fS) (MX 1) (MX 2));rw[coeff_map]at h;simpa using h.symm
lemma _b6(a2 a4 a6:R)(k:ℕ):coeff (2*k) (_eS a2 a4 a6)=_eu a2 a4 a6 k:=by
 have hZ:coeff (2*k) (oCu (MX 0:_fS) (MX 1) (MX 2))=dC (MX 0:_fS) (MX 1) (MX 2) k:=(by apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective;have hm:=cA (coeff (2*k)) (_dR (_gV (Int.castRingHom ℚ)) (MX 0:_fS) (MX 1) (MX 2));rw[coeff_map]at hm;simp only[MvPolynomial.map_X]at hm;rw[hm,_de];simpa using dQ k);rw[sp3,hZ,_de];simp
lemma _b7(A B:R)(k:ℕ):coeff (2*k) (_eU A B)=_e8 A B k:=by
 rw[_ej,_aD];exact _b6 0 A B k
end
end DeuringFormula
section HasseAndIrred
open _A
open Polynomial (Monic Separable natDegree degree leadingCoeff natDegree_le_iff_coeff_eq_zero coeff_sub coeff_add coeff_zero coeff_neg C_mul C_pow C_neg C_1 C_ofNat C_eq_natCast C_add C_sub coeff_X_mul derivative_mul derivative_ofNat natDegree_neg natDegree_X_sub_C natDegree_mul natDegree_C natDegree_pow_le degree_eq_natDegree eval_finsetSum mul_comp sub_comp X_comp one_comp C_comp pow_comp)
section
lemma _A.h2m{p:ℕ}(hp:p.Prime)(hp5:5<=p):2*((p-1)/2)=p-1:=by obtain⟨k,hk⟩:=hp.odd_of_ne_two (by omega);omega
lemma _A.zne{p n:ℕ}(hp:p.Prime)(h1:0< n)(h2:n< p):(n:Zp p)≠0:=by have:Fact p.Prime:=⟨hp⟩;rw[Ne,ZMod.natCast_eq_zero_iff];intro h;have:=Nat.le_of_dvd h1 h;omega
lemma _A.inv27(p:ℕ)[Fact p.Prime]:(27:Zp p)⁻¹=(3:Zp p)⁻¹^3:=by rw[show(27:Zp p)=3^3 by norm_num,inv_pow]
lemma _A.crs{R:Type*}[Y2 R](n:ℕ)(f:ℕ->R)(k:ℕ):(∑j∈range (n+1),PC (f j)*PX^j).coeff k=if k<=n then f k else 0:=by
 rw[fsc];simp_rw[_hM];by_cases h:k<=n
 . rw[iP h,sS k (fun _ _ hn=>iN hn.symm) (fun hn=>(hn (mR.mpr (by omega))).elim),iP rfl]
 . rw[iN h];exact sZ fun b hb=>iN (by rw[mR]at hb;omega)
lemma _A.cXaddC{R:Type*}[Y2 R](c:R)(d k:ℕ):((PX+PC c)^d).coeff k=if k<=d then c^(d-k)*(d.choose k:R) else 0:=by
 rw[add_pow,show ∑j∈range (d+1),PX^j*PC c^(d-j)*(d.choose j:Pl R)=∑j∈range (d+1),PC (c^(d-j)*(d.choose j:R))*PX^j from sC rfl fun _ _=>by rw[C_mul,C_pow,C_eq_natCast];ring,crs]
def _fj(p:ℕ):ZZ (Fin 2) (ZMod p):=_e8 (Zw 0) (Zw 1) ((p-1)/2)
def _ed(p:ℕ):Y0 (ZMod p):=∑k∈range ((p-1)/2+1),ZH ((((p-1)/2).choose k:ZMod p)^2)*ZG^k
abbrev _A.lH:=@_ed
abbrev _A.hP:=@_fj
lemma _bX(p k:ℕ):(_ed p).coeff k=if k<=(p-1)/2 then ((((p-1)/2).choose k:ZMod p)^2) else 0:=crs _ _ k
abbrev _A.clH:=@_bX
lemma _A.lhLe(p:ℕ):(lH p).natDegree<=(p-1)/2:=natDegree_le_iff_coeff_eq_zero.mpr fun k hk=>by rw[clH,iN (by omega)]
lemma _A.lhTop(p:ℕ):(lH p).coeff ((p-1)/2)=1:=by rw[clH,iP le_rfl,Nat.choose_self];simp
lemma _bi(p:ℕ)(hp:p.Prime):(_ed p).natDegree=(p-1)/2:=by
 have:Fact p.Prime:=⟨hp⟩;exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (lhLe p) (by rw[lhTop];exact one_ne_zero)
lemma _cg(p:ℕ)(hp:p.Prime):(_ed p).Monic:=by rw[Monic,leadingCoeff,_bi p hp,lhTop]
lemma _bh(p:ℕ):(_ed p).eval 0=1:=by rw[<-Polynomial.coeff_zero_eq_eval_zero,clH,iP (Nat.zero_le _),Nat.choose_zero_right];simp
lemma _A.chNe{p n k:ℕ}(hp:p.Prime)(hkn:k<=n)(hnp:n< p):((n.choose k:ℕ):Zp p)≠0:=by
 have:Fact p.Prime:=⟨hp⟩;rw[Ne,ZMod.natCast_eq_zero_iff];intro hd
 have hf:p∣n.factorial:=by rw[<-Nat.choose_mul_factorial_mul_factorial hkn];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
 rw[hp.dvd_factorial]at hf;omega
def _gi(p:ℕ):Y0 (ZMod p):=-ZH ((3:ZMod p)⁻¹)*(ZG^2-ZG+1)
def _gj(p:ℕ):Y0 (ZMod p):=ZH ((27:ZMod p)⁻¹)*((ZG+1)*(1-2*ZG)*(ZG-2))
lemma _b9{R:Type*}[Y2 R]{p:ℕ}[CharP R p](hp:p.Prime)(P:Y0 R)(hdeg:P.natDegree< 2*p-1)(c:R):(P.comp (ZG+ZH c)).coeff (p-1)=P.coeff (p-1):=by
 have cz:∀d,p<=d->d< 2*p-1->((d.choose (p-1):ℕ):R)=0:=fun d h1 h2=>by
  have hd:p∣d.choose (p-1):=by
   have hf:=hp.dvd_factorial.mpr h1;rw[<-Nat.choose_mul_factorial_mul_factorial (by omega:p-1<=d)]at hf;rcases hp.dvd_mul.mp hf with h|h
   . rcases hp.dvd_mul.mp h with h|h;exact h;. rw[hp.dvd_factorial]at h;omega
   . rw[hp.dvd_factorial]at h;omega
  obtain⟨q,hq⟩:=hd;rw[hq,Nat.cast_mul,CharP.cast_eq_zero R p,z0]
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow]
 rw[Polynomial.sum_comp,fsc,sC rfl fun d hd=>show((PC (P.coeff d)*PX^d).comp (PX+PC c)).coeff (p-1)=if d=p-1 then P.coeff (p-1) else 0 by
  rw[mR]at hd;rw[mul_comp,C_comp,pow_comp,X_comp,pcc,cXaddC];by_cases he:d=p-1
  . subst he;rw[iP le_rfl,iP rfl,Nat.sub_self,Yp,Nat.choose_self];simp
  . rw[iN he];split_ifs with h
    . rw[cz d (by omega) (by omega),m0,m0]
    . rw[m0]]
 by_cases h:p-1<=P.natDegree
 . rw[sS (p-1) (fun _ _ hn=>iN hn) (fun hn=>(hn (mR.mpr (by omega))).elim),iP rfl]
 . rw[sZ fun d hd=>iN (by rw[mR]at hd;omega)];exact(czd (by omega)).symm
section
variable {p:ℕ} (hp:p.Prime) (hp5:5<=p)
include hp hp5
lemma _bu:(_ed p).eval 1≠0:=by
 set m:=(p-1)/2;have hm:=h2m hp hp5;rw[show(_ed p).eval 1=(((2*m).choose m:ℕ):Zp p) by dsimp[_ed];simp[eval_finsetSum,<-Nat.sum_range_choose_sq m,m],hm];exact chNe hp (by omega) (by omega)
lemma _cJ:ZG*(1-ZG)*ZC (ZC (_ed p))+(1-2*ZG)*ZC (_ed p)-ZH ((4:ZMod p)⁻¹)*_ed p=0:=by
 have:Fact p.Prime:=⟨hp⟩;set H:=lH p;set m:=(p-1)/2;have hm:=h2m hp hp5
 have h4:(4:Zp p)≠0:=by simpa using zne hp (by omega:0< 4) (by omega)
 have qa:(2:Zp p)*m=-1:=by
  have hc:((2*m+1:ℕ):Zp p)=(p:Zp p):=by rw[hm,Nat.sub_add_cancel hp.pos]
  push_cast at hc;linear_combination hc+CharP.cast_eq_zero (Zp p) p
 have hx:∀(Q:Pl (Zp p))(k:ℕ),(PX*pD Q).coeff k=(k:Zp p)*Q.coeff k:=fun Q k=>by cases k with|zero=>simp|succ k=>rw[coeff_X_mul,pcd];push_cast;ring
 ext k;rw[coeff_zero,show PX*(1-PX)*pD (pD H)=PX*pD (pD H)-(PX*pD (PX*pD H)-PX*pD H) by
   have:pD (PX*pD H)=pD H+PX*pD (pD H):=by simp[pD,derivative_mul]
   linear_combination PX*this,show(1-2*PX)*pD H=pD H-PC (2:Zp p)*(PX*pD H) by simp[moN];ring]
 simp only[coeff_sub,coeff_add,pcc,hx,pcd];set z:Zp p:=(k:Zp p);set u:Zp p:=(m:Zp p);apply mul_left_cancel₀ h4;rw[m0];rw[show 4*(z*(H.coeff (k+1)*(z+1))-(z*(z*H.coeff k)-z*H.coeff k)+(H.coeff (k+1)*(z+1)-2*(z*H.coeff k))-4⁻¹*H.coeff k)=4*(z+1)^2*H.coeff (k+1)-(2*z+1)^2*H.coeff k by linear_combination -H.coeff k*mul_inv_cancel₀ h4];by_cases h:k<=m
 . set C0:Zp p:=(m.choose k:Zp p);set C1:Zp p:=(m.choose (k+1):Zp p)
   have c1:H.coeff (k+1)=C1^2:=by
    rw[clH];split_ifs with hk1
    . rfl
    . dsimp[C1];rw[Nat.choose_eq_zero_of_lt (by omega)];simp
   have hr:(z+1)*C1=(u-z)*C0:=(by have hc:=cA (Nat.cast:ℕ->Zp p) (Nat.choose_succ_right_eq m k);push_cast[Nat.cast_sub h]at hc;linear_combination hc);rw[show H.coeff k=C0^2 by rw[clH,iP h],c1];linear_combination 4*((z+1)*C1+(u-z)*C0)*hr+C0^2*(2*u-4*z-1)*qa
 . rw[show H.coeff k=0 by rw[clH,iN h],show H.coeff (k+1)=0 by rw[clH,iN (by omega)]];ring
lemma _bk:(_ed p).Separable:=by
 have:Fact p.Prime:=⟨hp⟩;set H:=lH p;set m:=(p-1)/2
 let b(k:ℕ):Zp p:=(k:Zp p)+1;let a(k:ℕ):Zp p:=(k:Zp p)*((k:Zp p)+1)+4⁻¹;let f(k:ℕ):=pD^[k] H;have hi:∀k,PX*(1-PX)*f (k+2)+PC (b k)*(1-2*PX)*f (k+1)-PC (a k)*f k=0:=fun k=>by
  induction k with
 |zero=>simpa[a,b,f,Function.iterate_succ_apply'] using _cJ hp hp5
 |succ k ih=>
   have hd:=cA pD ih;simp[pD,derivative_mul]at hd;have hs:∀n,pD (f n)=f (n+1):=fun n=>(Function.iterate_succ_apply' _ n H).symm;rw[hs (k+2),hs (k+1),hs k]at hd;rw[show PC (b (k+1))=PC (b k)+1 by dsimp[b];push_cast;simp[add_assoc],
    show PC (a (k+1))=PC (a k)+2*PC (b k) by rw[<-C_ofNat 2,<-mM,<-mP];congr 1;dsimp[a,b];push_cast;ring];linear_combination hd
 refine isCoprime_of_irreducible_dvd (fun h=>(_cg p hp).ne_zero h.1) fun q hq h0 h1=>?_
 have hE:∀(g:Pl (Zp p)) x,Irreducible g->g.eval x=0->H.eval x≠0->¬q∣g:=fun g x hg gx hx hqg=>by
  obtain⟨s,hs⟩:=(hq.associated_of_dvd hg hqg).symm.dvd.trans h0;exact hx (by simpa[gx] using cA (ZF x) hs)
 have hX:=hE PX 0 Polynomial.irreducible_X (by simp) (by simp[H,_bh]);have qa:=hE (1-PX) 1 (Polynomial.irreducible_of_degree_eq_one (by rw[show(1-PX:Pl (Zp p))=-(PX-PC 1) by simp[sub_eq_add_neg,add_comm],Polynomial.degree_neg,Polynomial.degree_X_sub_C])) (by simp) (_bu hp hp5);have dv:∀k,q∣f k:=fun k=>by
  induction k using ZT with|h k ih=>
  match k with
 |0=>exact h0
 |1=>exact h1
 |k+2=>
   have hm:q∣PX*(1-PX)*f (k+2):=by rw[show PX*(1-PX)*f (k+2)=PC (a k)*f k-PC (b k)*(1-2*PX)*f (k+1) by linear_combination hi k];exact dvd_sub (dvd_mul_of_dvd_right (ih k (by omega)) _) (dvd_mul_of_dvd_right (ih (k+1) (by omega)) _)
   rcases hq.prime.dvd_or_dvd hm with h|h
   . rcases hq.prime.dvd_or_dvd h with hx|hy;exact(hX hx).elim;exact(qa hy).elim
   . exact h
 have dm:f m=PC (m.factorial:Zp p):=(by ext n;rw[Polynomial.coeff_iterate_derivative,Polynomial.coeff_C];cases n with|zero=>simp[H,m,lhTop,Nat.descFactorial_self]|succ n=>rw[iN (Nat.succ_ne_zero n),show H.coeff (n+1+m)=0 by rw[clH,iN (by omega)],smul_zero]);exact hq.not_isUnit (isUnit_of_dvd_unit (dm▸dv m) ((isUnit_iff_ne_zero.mpr (by rw[Ne,ZMod.natCast_eq_zero_iff,hp.dvd_factorial];omega)).map PC))
lemma _fA:4*(_gi p)^3+27*(_gj p)^2=-ZG^2*(1-ZG)^2:=by
 have:Fact p.Prime:=⟨hp⟩;have h3:(3:Zp p)≠0:=by simpa using zne hp (by omega:0< 3) (by omega)
 set i:Pl (Zp p):=PC ((3:Zp p)⁻¹);have qa:(3:Pl (Zp p))*i=1:=by rw[<-C_ofNat 3,<-mM,mul_inv_cancel₀ h3,m1]
 have qb:(27:Pl (Zp p))*i^3=1:=by rw[show(27:Pl (Zp p))*i^3=(3*i)^3 by ring,qa,one_pow]
 dsimp[_gi,_gj];rw[inv27,mW];linear_combination (i^3*((PX+1)*(1-2*PX)*(PX-2))^2-PX^2*(1-PX)^2)*qb
lemma _bU:Zr ![_gi p,_gj p] (_fj p)=ZH ((-1:ZMod p)^((p-1)/2))*_ed p:=by
 have:Fact p.Prime:=⟨hp⟩;set m:=(p-1)/2;have hm:=h2m hp hp5;have h3:(3:Zp p)≠0:=by simpa using zne hp (by omega:0< 3) (by omega)
 rw[show _gT ![_gi p,_gj p] (hP p)=dP (_gi p) (_gj p) m by dsimp[hP,_fj];change (_gT ![_gi p,_gj p]).toRingHom _=_;rw[_dw];simp[m]];dsimp[dP,_e8];rw[hm];set Rl:=Pl (Zp p);set c:Rl:=PC ((3:Zp p)⁻¹)*(PX+1);set f:Pl Rl:=PX*(PX-1)*(PX-PC PX);have sh:f.comp (PX+PC c)=PX^3+PC (_gi p)*PX+PC (_gj p):=by
  dsimp[f,c,_gi,_gj];simp[mul_comp,sub_comp,inv27,-inv_pow,C_ofNat];set i:Pl Rl:=PC (PC ((3:Zp p)⁻¹));set L:Pl Rl:=PC PX;have qa:(3:Pl Rl)*i=1:=by rw[<-C_ofNat 3,<-C_ofNat 3,<-mM,<-mM,mul_inv_cancel₀ h3,m1,m1]
  linear_combination (L^3*i^2+L^2*PX*i-L^2*i+L*PX^2+2*L*PX*i-L*PX-L*i+PX^2+PX*i+i^2)*qa
 rw[<-sh,<-pow_comp,_b9 hp (f^m) (by
   have hf:f.natDegree<=3:=by dsimp[f];compute_degree!
   have:=natDegree_pow_le (p:=f) (n:=m);have:=Nat.mul_le_mul_left m hf;omega) c,<-hm,
  show f^m=PX^m*((PX-1)^m*(PX-PC PX)^m) by dsimp[f];rw[mul_pow,mul_pow,Yj],show 2*m=m+m by ring,Polynomial.coeff_X_pow_mul,Polynomial.coeff_mul,sA]
 have ht:∀k∈range (m+1),((PX-1:Pl Rl)^m).coeff k*((PX-PC (PX:Rl))^m).coeff (m-k)=PC ((-1:Zp p)^m)*(PC ((m.choose k:Zp p)^2)*PX^k):=fun k hk=>by
  rw[mR]at hk;set o:Rl:=-1;set Ck:Rl:=(m.choose k:Rl);rw[show(PX-1:Pl Rl)=PX+PC o by simp[o,sub_eq_add_neg],show(PX-PC (PX:Rl))=PX+PC (-PX:Rl) by simp[sub_eq_add_neg],
   cXaddC,cXaddC,iP (by omega),iP (by omega),show m-(m-k)=k by omega,Nat.choose_symm (by omega),
   show(-PX:Rl)^k=o^k*PX^k by dsimp[o];rw[<-mul_pow,neg_one_mul],
   show o^(m-k)*Ck*(o^k*PX^k*Ck)=(o^(m-k)*o^k)*(Ck^2*PX^k) by ring,<-pow_add,Nat.sub_add_cancel (by omega),
   show o^m=PC ((-1:Zp p)^m) by simp[o],show Ck=PC (m.choose k:Zp p) by simp[Ck],<-mW]
 rw[sC rfl ht,<-mul_sum];rfl
end
lemma _a9{p:ℕ}{K:Type*}[Field K](hp:p.Prime)(hp5:5<=p)(f:ZMod p →+* K):Squarefree ((_ed p).map f):=((_bk hp hp5).map (f:=f)).squarefree
end
section WeightedDegree
open MvPolynomial (as_sum support_add support_mul X_pow_eq_monomial monomial_mul C_mul_monomial coeff_monomial_mul' eval_eq' ringHom_ext)
def wt(e:Fin 2 →₀ ℕ):ℕ:=2*e 0+3*e 1
lemma _A.wt0:wt 0=0:=by simp[wt]
lemma _A.wtA(a b:Fin 2 →₀ ℕ):wt (a+b)=wt a+wt b:=by simp only[wt,Finsupp.add_apply];ring
section
section
variable {F:Type*} [Y2 F]
def _eH(P:ZZ (Fin 2) F):ℕ:=P.support.sup wt
def _dq(d:ℕ)(P:ZZ (Fin 2) F):Prop:=∀e∈P.support,wt e=d
def _e2(d:ℕ)(P:ZZ (Fin 2) F):ZZ (Fin 2) F:=∑e∈P.support.filter (fun e=>wt e=d),Zu e (P.coeff e)
def _eq(d:ℕ)(P:ZZ (Fin 2) F):Y0 (ZZ (Fin 2) F):=∑e∈P.support,ZH (Zu e (P.coeff e))*ZG^(d-wt e)
abbrev _A.wG:=@_eH
abbrev _A.IWH:=@_dq
abbrev _A.wP:=@_e2
abbrev _A.wH:=@_eq
lemma _cv(d:ℕ)(P:ZZ (Fin 2) F)(e:Fin 2 →₀ ℕ):(_e2 d P).coeff e=if wt e=d then P.coeff e else 0:=by
 dsimp[_e2];rw[_gO];simp_rw[mcm];by_cases h:wt e=d
 . rw[iP h];by_cases he:e∈P.support
   . rw[sS e (fun _ _ hn=>iN hn) (fun hn=>(hn (mem_filter.mpr ⟨he,h⟩)).elim),iP rfl]
   . rw[sZ fun b hb=>iN (by rintro rfl;exact he (mem_filter.mp hb).1)];exact(nS.mp he).symm
 . rw[iN h];exact sZ fun b hb=>iN (by rintro rfl;exact h (mem_filter.mp hb).2)
abbrev _A.cwp:=@_cv
lemma _c5{P:ZZ (Fin 2) F}{d:ℕ}:_eH P<=d↔∀e∈P.support,wt e<=d:=Finset.sup_le_iff
lemma _A.wdl{P:M2 F}{d:ℕ}:wG P<=d↔∀e∈P.support,wt e<=d:=_c5
lemma _A.wdH{d:ℕ}{P:M2 F}(hP:IWH d P)(hn:P≠0):wG P=d:=
 le_antisymm (wdl.mpr fun e he=>(hP e he).le) (by obtain⟨e,he⟩:=sN.mpr hn;rw[<-hP e he];exact le_sup (f:=wt) he)
lemma _A.wdMul(P Q:M2 F):wG (P*Q)<=wG P+wG Q:=
 wdl.mpr fun _ he=>by obtain⟨a,ha,b,hb,rfl⟩:=mem_add.mp (support_mul P Q he);rw[wtA];exact Nat.add_le_add (le_sup (f:=wt) ha) (le_sup (f:=wt) hb)
def _A.wφ(F:Type*)[Y2 F]:M2 F →+* Pl (M2 F):=Zo (PC.comp MC) ![PC (MX 0)*PX^2,PC (MX 1)*PX^3]
lemma _A.wφE(P:M2 F):wφ F P=∑e∈P.support,PC (MM e (P.coeff e))*PX^wt e:=by
 conv_lhs=>rw[as_sum P]
 rw[Yc];refine sC rfl fun e _=>?_
 rw[MvPolynomial.monomial_eq,Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _=>Yp _),Fin.prod_univ_two];simp[wφ,wt,mul_pow,<-pow_mul,pow_add];ring
lemma _A.wφC(P:M2 F)(k:ℕ):(wφ F P).coeff k=wP k P:=by
 rw[wφE,fsc];simp_rw[_hM,eq_comm (a:=k),<-sum_filter];rfl
lemma _A.wφP{P:M2 F}{e:Fin 2 →₀ ℕ}(he:e∈P.support):wP (wt e) P≠0:=fun h0=>mS.mp he (by simpa[cwp] using cA (Zt e) h0)
lemma _A.wφL(P:M2 F):(wφ F P).natDegree<=wG P:=
 natDegree_le_iff_coeff_eq_zero.mpr fun k hk=>by
  rw[wφC];ext e;rw[cwp,mcz];split_ifs with h
  . by_contra hc;have:=le_sup (f:=wt) (mS.mpr hc);dsimp[wG,_eH]at hk;omega
  . rfl
lemma _A.wφN{P:M2 F}(hP:P≠0):(wφ F P).natDegree=wG P:=by
 obtain⟨e,he,hm⟩:=exists_mem_eq_sup P.support (sN.mpr hP) wt;exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (wφL P) (by rw[wφC,show wG P=wt e from hm];exact wφP he)
lemma _A.wφNe{P:M2 F}(hP:P≠0):wφ F P≠0:=by obtain⟨e,he⟩:=sN.mpr hP;exact fun h=>wφP he (by rw[<-wφC,h,coeff_zero])
lemma _A.wφH{d:ℕ}{P:M2 F}(hP:IWH d P):wφ F P=PC P*PX^d:=by
 rw[wφE,show ∑e∈P.support,PC (MM e (P.coeff e))*PX^wt e=∑e∈P.support,PC (MM e (P.coeff e))*PX^d from sC rfl fun e he=>by rw[hP e he],<-sum_mul,<-Yc,<-as_sum P]
lemma _A.wdMulEq[Yr F]{P Q:M2 F}(hP:P≠0)(hQ:Q≠0):wG (P*Q)=wG P+wG Q:=by
 rw[<-wφN (mul_ne_zero hP hQ),mM,natDegree_mul (wφNe hP) (wφNe hQ),wφN hP,wφN hQ]
lemma _bt[Yr F]{d:ℕ}{H Q:ZZ (Fin 2) F}(hH:_dq d H)(hH0:H≠0)(hdvd:Q∣H):_dq (_eH Q) Q:=by
 obtain⟨R,r⟩:=hdvd;have Q0:Q≠0:=fun h=>hH0 (by rw[r,h,z0]);have R0:R≠0:=fun h=>hH0 (by rw[r,h,m0]);have qa:(wφ F Q).natDegree+(wφ F R).natDegree=d:=by rw[<-natDegree_mul (wφNe Q0) (wφNe R0),<-mM,<-r,wφN hH0,wdH hH hH0]
 have qb:(wφ F Q).natTrailingDegree+(wφ F R).natTrailingDegree=d:=(by rw[<-Polynomial.natTrailingDegree_mul (wφNe Q0) (wφNe R0),<-mM,<-r,wφH hH,Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hH0) (pow_ne_zero d Polynomial.X_ne_zero),Polynomial.natTrailingDegree_C,Ym,Polynomial.natTrailingDegree_X_pow]);have qe:=Polynomial.natTrailingDegree_le_natDegree (wφ F Q);have qf:=Polynomial.natTrailingDegree_le_natDegree (wφ F R);intro e he;have:=Polynomial.natTrailingDegree_le_of_ne_zero (p:=wφ F Q) (n:=wt e) (by rw[wφC];exact wφP he);have:=wdl.mp le_rfl e he;rw[wφN Q0]at qa qe;dsimp[wG]at *;omega
lemma _ck(d:ℕ)(P:ZZ (Fin 2) F)(hP:_eH P<=d)(k:ℕ):(_eq d P).coeff k=if k<=d then _e2 (d-k) P else 0:=by
 dsimp[_eq];rw[fsc];simp_rw[_hM];ext e;rw[_gO];split_ifs with hk
 . rw[cwp];by_cases hw:wt e=d-k
   . rw[iP hw];by_cases he:e∈P.support
     . rw[sS e (fun b _ hn=>by split_ifs<;>simp[hn]) (fun hn=>(hn he).elim),iP (by have:=wdl.mp hP e he;omega),mcm,iP rfl]
     . rw[sZ fun b hb=>by split_ifs<;>simp[show b≠e by rintro rfl;exact he hb]];exact(nS.mp he).symm
   . rw[iN hw];refine sZ fun b hb=>?_;split_ifs with hs
     . rw[mcm];split_ifs with hb'
       . subst hb';have:=wdl.mp hP b hb;exact(hw (by omega)).elim
       . rfl
     . simp
 . rw[mcz];exact sZ fun _ _=>by rw[iN (by omega),mcz]
abbrev _A.wHc:=@_ck
lemma _A.whR{P:M2 F}{d:ℕ}(hP:wG P<=d):wH d P=Polynomial.reflect d (wφ F P):=Polynomial.ext fun k=>by
 rw[wHc d P hP,Polynomial.coeff_reflect];by_cases hk:k<=d
 . rw[iP hk,Polynomial.revAt_le hk,wφC]
 . rw[iN hk,show Polynomial.revAt d k=k by change(if k<=d then d-k else k)=k;rw[iN hk]];exact(czd (p:=wφ F P) (by have:=wφL P;omega)).symm
lemma _A.whMul{P Q:M2 F}{d1 d2:ℕ}(hP:wG P<=d1)(hQ:wG Q<=d2):wH (d1+d2) (P*Q)=wH d1 P*wH d2 Q:=by
 rw[whR hP,whR hQ,whR ((wdMul P Q).trans (Nat.add_le_add hP hQ)),mM,Polynomial.reflect_mul _ _ ((wφL P).trans hP) ((wφL Q).trans hQ)]
lemma _b4(d:ℕ)(P:ZZ (Fin 2) F):(_eq d P).eval 1=P:=by dsimp[_eq];simp[eval_finsetSum,(as_sum P).symm]
lemma _A.dpExp(m:ℕ):(PX^3+PC (MX 0:M2 F)*PX+PC (MX 1))^m=∑r∈range (m+1),∑s∈range (r+1),PC (MM (s0 (r-s)+s1 (m-r)) (((m.choose r*r.choose s:ℕ):F)))*PX^(r+2*s):=by
 set A:M2 F:=MX 0;set B:M2 F:=MX 1;rw[add_pow];refine sC rfl fun r _=>?_
 rw[show PX^3+PC A*PX=PX*(PX^2+PC A) by ring,mul_pow,add_pow,mul_sum,sum_mul,sum_mul];refine sC rfl fun s _=>?_
 have qa:A^(r-s)*B^(m-r)=MM (s0 (r-s)+s1 (m-r)) (1:F):=by dsimp[A,B];rw[X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,Yi]
 rw[<-pow_mul,<-C_pow,<-C_pow,<-C_eq_natCast,<-C_eq_natCast,
  show PX^r*(PX^(2*s)*PC (A^(r-s))*PC (r.choose s:M2 F))*PC (B^(m-r))*PC (m.choose r:M2 F)=PC (A^(r-s)*B^(m-r)*(m.choose r*r.choose s:M2 F))*PX^(r+2*s) by simp[C_mul,pow_add];ring,
  qa,show(m.choose r*r.choose s:M2 F)=MC ((m.choose r*r.choose s:ℕ):F) by simp,Yk (MM _ _),C_mul_monomial,Yh]
lemma _A.cdm(m b c:ℕ)(hbc:2*b+3*c=m):(dP (MX 0:M2 F) (MX 1) m).coeff (s0 b+s1 c)=((m.choose c*(m-c).choose b:ℕ):F):=by
 dsimp[dP,_e8];rw[dpExp m,fsc,_gO,sS (m-c)]
 . rw[fsc,_gO,sS (m-b-c)]
   . rw[_hM,iP (by omega),mcm,iP (by congr 1<;>congr 1<;>omega),Nat.choose_symm (by omega),<-Nat.choose_symm (show m-b-c<=m-c by omega),show m-c-(m-b-c)=b by omega]
   . intro s _ hn;rw[_hM,iN (by omega),mcz]
   . exact fun hn=>(hn (mR.mpr (by omega))).elim
 . intro r hr hn;rw[mR]at hr;rw[fsc,_gO];refine sZ fun s _=>?_;rw[_hM];split_ifs
   . rw[mcm,iN fun h=>hn (by have:=Finsupp.ext_iff.mp h 1;simp at this;omega)]
   . exact mcz _
 . exact fun hn=>(hn (mR.mpr (by omega))).elim
lemma _A.mvC0{P:M2 F}(h:wG P<=0):P=MC (P.coeff 0):=by
 ext e;rw[mcC];split_ifs with h0
 . subst h0;rfl
 . by_contra hn;have:=wdl.mp h e (mS.mpr hn);dsimp[wt]at this;exact h0 (Finsupp.ext fun i=>by fin_cases i<;>simp<;>omega).symm
end
lemma _aP(p:ℕ):_dq ((p-1)/2) (_fj p):=by
 set m:=(p-1)/2;intro e he;rw[mS]at he;dsimp[_fj,_e8]at he;rw[dpExp m,fsc,_gO]at he;obtain⟨r,hr,hn⟩:=exists_ne_zero_of_sum_ne_zero he;rw[fsc,_gO]at hn;obtain⟨s,hs,hn⟩:=exists_ne_zero_of_sum_ne_zero hn;rw[mR]at hr hs;rw[_hM]at hn;split_ifs at hn with h2m
 . rw[mcm]at hn;split_ifs at hn with hm
   . rw[<-hm];simp[wt];omega
   . exact(hn rfl).elim
 . rw[mcz]at hn;exact(hn rfl).elim
abbrev _A.HK(p:ℕ)[Fact p.Prime]:=_gV (aM (Zp p) (AC p)) (hP p)
lemma _A.hhK{p:ℕ}[Fact p.Prime]:IWH ((p-1)/2) (HK p):=fun e he=>_aP p e (by rw[mS,mcM]at he;exact mS.mpr fun h0=>he (by rw[h0,mZ]))
lemma _A.uMv{F:Type*}[Field F]{P:M2 F}:Yq P↔∃c:F,c≠0/\P=MC c:=by
 constructor
 . intro u;obtain⟨Q,h⟩:=u.exists_right_inv;have Q0:Q≠0:=fun z=>by rw[z,m0]at h;exact one_ne_zero h.symm
   have h1:wG (1:M2 F)<=0:=wdl.mpr fun e he=>by
    rw[mS,mc1]at he;split_ifs at he with h0
    . subst h0;simp[wt0]
    . exact(he rfl).elim
   have C:=mvC0 (show wG P<=0 by have:=wdMulEq u.ne_zero Q0;rw[h]at this;omega);exact⟨P.coeff 0,fun c=>u.ne_zero (by rw[C,c,mZ]),C⟩
 . rintro⟨c,hc,rfl⟩;exact(isUnit_iff_ne_zero.mpr hc).map MC
lemma _A.evA{K:Type*}[Field K](f g:Pl K)(x:K)(Q:M2 K):(_gT ![f,g] Q).eval x=mev ![f.eval x,g.eval x] Q:=
 cA (· Q) (ringHom_ext (fun _=>by simp) (fun i=>by fin_cases i<;>simp):(Polynomial.evalRingHom x).comp (_gT ![f,g]).toRingHom=mev ![f.eval x,g.eval x])
section
variable {p:ℕ} [Fact p.Prime] (hp5:5<=p)
include hp5
lemma _b3:Squarefree (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p)):=by
 change Squarefree (HK p);have hp:p.Prime:=Fact.out;set K:=AC p;set ι:Zp p →+* K:=aM (Zp p) K;set m:=(p-1)/2;have n2:∀(i:Fin 2) b c,2*b+3*c=m->(s0 b+s1 c) i< 2->¬(MX i:M2 K)^2∣HK p:=by
  rintro i b c hbc lt ⟨R,hR⟩;have hn:(HK p).coeff (s0 b+s1 c)≠0:=by dsimp[HK,hP,_fj];rw[mcM,cdm m b c hbc,Nat.cast_mul];exact(map_ne_zero_iff ι ι.injective).mpr (mul_ne_zero (chNe hp (by omega) (by omega)) (chNe hp (by omega) (by omega)))
  apply hn;rw[hR,X_pow_eq_monomial,coeff_monomial_mul',iN];intro le;have:=le i;simp[Finsupp.add_apply]at this lt;omega
 have nA:¬(MX 0:M2 K)^2∣HK p:=by
  have:m%3≠1:=fun h=>by have:=h2m hp hp5;rcases(Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) hp).mp (show 3∣p by omega) with rfl;omega
  by_cases h:m%3=0
  . exact n2 0 0 (m/3) (by omega) (by simp)
  . exact n2 0 1 ((m-2)/3) (by omega) (by simp)
 have nB:¬(MX 1:M2 K)^2∣HK p:=by
  by_cases h:m%2=0
  . exact n2 1 (m/2) 0 (by omega) (by simp)
  . exact n2 1 ((m-3)/2) 1 (by omega) (by simp)
 have H0:HK p≠0:=fun h=>nA (h▸dvd_zero _);rw[sqi H0];intro Q hQ Q2;have Qh:=_bt (hhK (p:=p)) H0 ((dvd_mul_left Q Q).trans Q2);set w:=_eH Q;by_cases hA:(MX 0:M2 K)∣Q;. exact nA (by rw[sq];exact(mul_dvd_mul hA hA).trans Q2)
 by_cases hB:(MX 1:M2 K)∣Q;. exact nB (by rw[sq];exact(mul_dvd_mul hB hB).trans Q2)
 have ex:∀i:Fin 2,¬(MX i:M2 K)∣Q->∃e∈Q.support,e i=0:=fun i nd=>by
  by_contra ha;push Not at ha;apply nd;refine⟨∑e∈Q.support,MM (e-Finsupp.single i 1) (Q.coeff e),?_⟩;exact(as_sum Q).trans (by rw[mul_sum];refine sC rfl fun e he=>?_;have:=ha e he;rw[MX,Zw,monomial_mul,Yi];exact cA (MM · (Q.coeff e)) (Finsupp.ext fun j=>by fin_cases i<;>fin_cases j<;>simp at this ⊢<;>omega))
 obtain⟨eA,hA',A0⟩:=ex 0 hA;obtain⟨eB,hB',B1⟩:=ex 1 hB;have wA:=Qh eA hA';have wB:=Qh eB hB';dsimp[wt]at wA wB;have wp:0< w:=by by_contra h0;have C:=mvC0 (show w<=0 by omega);exact hQ.not_isUnit (uMv.mpr ⟨Q.coeff 0,fun c=>hQ.ne_zero (by rw[C,c,mZ]),C⟩)
 set P:Pl K:=_gT ![PX,1] Q;have Pd:P.degree≠0:=by
  have cB:P.coeff (eB 0)=Q.coeff eB:=by
   dsimp[P];rw[MvPolynomial.aeval_def,MvPolynomial.eval₂_eq',fsc];simp[Fin.prod_univ_two];rw[sS eB]
   . simp[K]
   . intro e he hn;exact iN fun h=>hn (by have:=Qh e he;dsimp[wt]at this;ext i;fin_cases i<;>dsimp<;>omega)
   . exact fun hn=>(hn hB').elim
  intro h0;have:=Polynomial.le_natDegree_of_ne_zero (by rw[cB];exact mS.mp hB');have qa:P.natDegree=0:=Polynomial.natDegree_eq_of_degree_eq_some h0;omega
 obtain⟨r,hr⟩:=IsAlgClosed.exists_root P Pd;have Qr:mev ![r,1] Q=0:=by simpa[P,evA] using hr
 set Al:=(_gi p).map ι;set Bl:=(_gj p).map ι;set qb:M2 K →+* Pl K:=(_gT ![Al,Bl]).toRingHom;have qU:Yq (qb Q):=by
  have h2:=map_dvd qb Q2;rw[mM]at h2;have He:qb (HK p)=PC (ι ((-1:Zp p)^m))*(lH p).map ι:=(by have h:=cA (· (hP p)) (ringHom_ext (fun c=>by simp[qb]) (fun i=>by fin_cases i<;>simp[qb,Al,Bl]):qb.comp (_gV ι)=(Polynomial.mapRingHom ι).comp (_gT ![_gi p,_gj p]).toRingHom);change qb (HK p)=(_gT ![_gi p,_gj p] (hP p)).map ι at h;rw[h,_bU hp hp5,Polynomial.map_mul,Polynomial.map_C]);rw[He]at h2;exact _a9 hp hp5 ι (qb Q) (((isUnit_iff_ne_zero.mpr (by simp)).map PC).dvd_mul_left.mp h2)
 set u:=r^3;set q:Pl K:=Al^3-PC u*Bl^2;have qd:q.degree≠0:=by
  intro h0;have q0:q.natDegree=0:=Polynomial.natDegree_eq_of_degree_eq_some h0;have dK:4*Al^3+27*Bl^2=-PX^2*(1-PX)^2:=by simpa[Al,Bl] using cA (Polynomial.map ι) (_fA hp hp5)
  have qe:27*q=PC (27+4*u)*Al^3+PC u*(PX^2*(1-PX)^2):=by dsimp[q];simp[moN];linear_combination -PC u*dK
  have qf:(27*q).natDegree<=0:=by rw[<-C_ofNat 27];exact(Polynomial.natDegree_C_mul_le _ _).trans q0.le
  have c6:(27*q).coeff 6=0:=czd (by omega);have c4:(27*q).coeff 4=0:=czd (by omega);set j:=ι ((3:Zp p)⁻¹);have A6:(Al^3).coeff 6=-j^3:=(by rw[show Al^3=PC (-j^3)*(PX^6-3*PX^5+6*PX^4-7*PX^3+6*PX^2-3*PX+1) by simp[Al,_gi,j,-inv_pow];ring];rw[pcc];simp[Polynomial.coeff_X,Polynomial.coeff_one]);have dE:(PX^2*(1-PX)^2:Pl K)=PX^4-2*PX^3+PX^2:=by ring
  have z3:(3:Zp p)≠0:=by simpa using zne hp (by omega:0< 3) (by omega)
  rw[qe,coeff_add,pcc,pcc,A6,dE]at c6;simp[j]at c6;have hu:(27:K)+4*u=0:=c6.resolve_right z3;rw[qe,hu,mZ,z0,Ym,pcc,dE]at c4;simp at c4;rw[c4,m0,Yl]at hu;exact pow_ne_zero 3 z3 ((map_eq_zero_iff ι ι.injective).mp (by rw[mW,moN];exact(show(3:K)^3=27 by norm_num).trans hu))
 obtain⟨x0,hx0⟩:=IsAlgClosed.exists_root q qd;set a:=Al.eval x0;set b:=Bl.eval x0;have a3:a^3=u*b^2:=by simp[Polynomial.IsRoot,q]at hx0;linear_combination hx0
 have h0:mev ![a,b] Q=b^(w/3)*mev ![r,1] Q:=(by rw[eval_eq',eval_eq',mul_sum];refine sC rfl fun e he=>?_;have hw:=Qh e he;dsimp[wt]at hw;simp[Fin.prod_univ_two];rw[show e 0=3*(e 0/3) by omega,pow_mul,a3,show u=r^3 from rfl,mul_pow,<-pow_mul,show w/3=2*(e 0/3)+e 1 by omega,pow_add,pow_mul];ring);exact(qU.map (Polynomial.evalRingHom x0)).ne_zero (by change (_gT ![Al,Bl] Q).eval x0=0;rw[evA,h0,Qr,m0])
lemma _ai:∃Q:ZZ (Fin 2) (AlgebraicClosure (ZMod p)),Irreducible Q/\Q∣Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p):=by
 change ∃Q:M2 (AC p),Irreducible Q/\Q∣HK p;have h0:(HK p).coeff 0=0:=by by_contra c;have:=_aP p 0 (mS.mpr fun h=>c (by rw[mcM,h,mZ]));rw[wt0]at this;omega
 exact WfDvdMonoid.exists_irreducible_factor (fun u=>(u.map (Zs (0:Fin 2->AC p))).ne_zero (by rw[MvPolynomial.eval_zero,MvPolynomial.constantCoeff_eq,h0])) (_b3 (p:=p) hp5).ne_zero
lemma _ac:Irreducible (ZG^((p-1)/2)-ZH (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p))):=by
 change Irreducible (PX^((p-1)/2)-PC (HK p));set m:=(p-1)/2;have qa:=_b3 (p:=p) hp5;obtain⟨Q,hQ,QH⟩:=_ai (p:=p) hp5;set f:Pl (M2 (AC p)):=PX^m-PC (HK p);have fm:f.Monic:=Polynomial.monic_X_pow_sub_C (HK p) (by omega);have dg:f.degree=m:=by rw[degree_eq_natDegree fm.ne_zero,Polynomial.natDegree_X_pow_sub_C]
 refine Polynomial.irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hQ.ne_zero).mpr (uip.mp hQ))
  (by rw[fm.leadingCoeff,mSS];exact fun h=>hQ.not_isUnit (isUnit_of_dvd_one h))
  (fun n hn=>by
   rw[dg,Nat.cast_lt]at hn;rw[mSS];dsimp[f];rw[coeff_sub,Polynomial.coeff_X_pow,iN (by omega),zero_sub,Polynomial.coeff_C];split_ifs
   . exact dvd_neg.mpr QH
   . rw[neg_zero];exact dvd_zero Q)
  (by rw[dg];exact_mod_cast (show 0< m by omega))
  (by rw[sq,Ideal.span_singleton_mul_span_singleton,mSS];dsimp[f];rw[coeff_sub,Polynomial.coeff_X_pow,iN (by omega),zero_sub,Polynomial.coeff_C_zero,dvd_neg];exact(sqi qa.ne_zero).mp qa Q hQ) fm.isPrimitive
lemma _ak:Irreducible (ZG^((p-1)/2)-ZH (Y1 (ZZ (Fin 2) (AlgebraicClosure (ZMod p))) (Ys (ZZ (Fin 2) (AlgebraicClosure (ZMod p)))) (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p)))) :=
 by simpa using ((Polynomial.monic_X_pow_sub_C (HK p) (by omega:(p-1)/2≠0)).isPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=Ys (M2 (AC p)))).mp (_ac (p:=p) hp5)
lemma _ao:Irreducible (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p)-1):=by
 change Irreducible (HK p-1);set K:=AC p;set m:=(p-1)/2;have Hh:IWH m (HK p):=hhK (p:=p);have H0:HK p≠0:=(_b3 (p:=p) hp5).ne_zero;have c0:(HK p).coeff 0=0:=by by_contra c;have:=Hh 0 (mS.mpr c);rw[wt0]at this;omega
 have hd:wG (HK p-1)=m:=le_antisymm
  (wdl.mpr fun e he=>by
   rw[mS,MvPolynomial.coeff_sub,mc1]at he;split_ifs at he with h0
   . subst h0;simp[wt0]
   . rw[sub_zero]at he;exact(Hh e (mS.mpr he)).le)
  (by
   obtain⟨e,he⟩:=sN.mpr H0;have hw:=Hh e he;have e0:e≠0:=fun h=>by rw[h,wt0]at hw;omega
   rw[<-hw];exact le_sup (f:=wt) (mS.mpr (by rw[MvPolynomial.coeff_sub,mc1,iN e0.symm,sub_zero];exact mS.mp he)))
 have hh:wH m (HK p-1)=-(PX^m-PC (HK p)):=(by rw[whR hd.le,Y8,wφH Hh,m1,Polynomial.reflect_sub,Polynomial.reflect_C_mul_X_pow,Polynomial.revAt_le le_rfl,Nat.sub_self,Yp,Yh,Polynomial.reflect_one];ring);constructor
 . intro u;obtain⟨c,_,hc⟩:=uMv.mp u;obtain⟨e,he⟩:=sN.mpr H0;have e0:e≠0:=fun h=>by have:=Hh e he;rw[h,wt0]at this;omega
   have:=cA (Zt e) hc;rw[MvPolynomial.coeff_sub,mc1,mcC,iN e0.symm,iN e0.symm,sub_zero]at this;exact mS.mp he this
 . intro F G FG
   have g0:F.coeff 0*G.coeff 0=-1:=by have h:=cA (Zs (0:Fin 2->K)) FG;simp only[mM,Y8,m1,MvPolynomial.eval_zero,MvPolynomial.constantCoeff_eq,c0,zero_sub]at h;exact h.symm
   have Fc:F.coeff 0≠0:=fun h=>by simp[h]at g0
   have Gc:G.coeff 0≠0:=fun h=>by simp[h]at g0
   have sd:wG F+wG G=m:=by rw[<-wdMulEq (fun h=>Fc (by rw[h,mcz])) (fun h=>Gc (by rw[h,mcz])),<-FG,hd]
   have fa:PX^m-PC (HK p)=(-wH (wG F) F)*wH (wG G) G:=by have hm:=whMul (P:=F) (Q:=G) (d1:=wG F) (d2:=wG G) le_rfl le_rfl;rw[sd,<-FG,hh]at hm;linear_combination -hm
   have hU:∀P:M2 K,P.coeff 0≠0->Yq (wH (wG P) P)->Yq P:=fun P Pc u=>by
    have:=ndu u;have w0:wG P=0:=by
     by_contra h;have c:(wH (wG P) P).coeff (wG P)≠0:=by rw[wHc _ P le_rfl _,iP le_rfl,Nat.sub_self];intro z;have:=cA (Zt 0) z;rw[cwp,iP wt0,mcz]at this;exact Pc this
     have:=Polynomial.le_natDegree_of_ne_zero c;omega
    exact uMv.mpr ⟨P.coeff 0,Pc,mvC0 w0.le⟩
   rcases(_ac (p:=p) hp5).isUnit_or_isUnit fa with uF|uG
   . exact Or.inl (hU F Fc (by simpa using uF.neg))
   . exact Or.inr (hU G Gc uG)
end
lemma _a1{p:ℕ}(hp:p.Prime)(hp5:5<=p):Irreducible (_fj p-1):=by
 have:Fact p.Prime:=⟨hp⟩;set ι:=aM (Zp p) (AC p);have ir:=_ao (p:=p) hp5
 have ur:∀P:M2 (Zp p),Yq (_gV ι P)->Yq P:=fun P u=>by
  obtain⟨c,_,hc⟩:=uMv.mp u;have P0:P=MC (P.coeff 0):=by
   ext e;rw[mcC];split_ifs with h0
   . subst h0;rfl
   . exact ι.injective (by rw[mZ,<-mcM,hc,mcC,iN h0])
  exact uMv.mpr ⟨P.coeff 0,fun h0=>not_isUnit_zero (by rwa[P0,h0,mZ,mZ]at u),P0⟩
 refine⟨fun u=>ir.not_isUnit (by simpa using u.map (_gV ι)),fun F G FG=>?_⟩;rcases ir.isUnit_or_isUnit (by simpa using cA (_gV ι) FG) with h|h
 . exact Or.inl (ur F h)
 . exact Or.inr (ur G h)
end
end WeightedDegree
end HasseAndIrred
section SwinnertonDyerBase
open _A
open Polynomial (eval₂ eval₂_add eval₂_mul natDegree_mul natDegree_C)
section
abbrev _f9(p:ℕ):=ZZ (Fin 2) (ZMod p)⧸ZM ({_fj p-1}:Set (ZZ (Fin 2) (ZMod p)))
end
lemma _an{F:Type*}[Field F]{f:ZW F}(h0:coeff 0 f=0)(h1:coeff 1 f≠0):ZO (ZE f:Y0 F →ₐ[F] ZW F):=by
 rw[injective_iff_map_eq_zero];intro P hP;by_contra Pn;set k:=P.natTrailingDegree;have hc:=cA (coeff k) hP;rw[mZ,Polynomial.aeval_eq_sum_range,Yc,sS k]at hc
 . rw[Algebra.smul_def,PowerSeries.algebraMap_apply,ccm,c1p h0 k]at hc
   exact mul_ne_zero (Polynomial.coeff_natTrailingDegree_ne_zero.mpr Pn) (pow_ne_zero k h1) hc
 . intro j _ hn;rw[Algebra.smul_def,PowerSeries.algebraMap_apply,ccm]
   by_cases lt:j< k
   . simp[Polynomial.coeff_eq_zero_of_lt_natTrailingDegree lt]
   . rw[c0p h0 j k (by omega),m0]
 . exact fun hn=>(hn (mR.mpr (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree P)))).elim
lemma _A.int1{F S:Type*}[Field F][Y2 S][Algebra F S]{H G:M2 F}(hH:Irreducible H)(nd:¬H∣G){a b:S}(Ha:_gT ![a,b] H=0)(Ga:_gT ![a,b] G=0):IsIntegral F a:=by
 let sw:=MvPolynomial.renameEquiv F (Equiv.swap (0:Fin 2) 1);let e1:=MvPolynomial.uniqueAlgEquiv F (Fin 1);let qa:M2 F ≃ₐ[F] Pl (Pl F):=sw.trans ((MvPolynomial.finSuccEquiv F 1).trans (Polynomial.mapAlgEquiv e1));set Hp:=qa H;set Gp:=qa G;set ea:=(ZE (R:=F) a).toRingHom;have ir:Irreducible Hp:=(MulEquiv.irreducible_iff qa.toMulEquiv).mpr hH;have np:¬Hp∣Gp:=fun h=>nd ((map_dvd_iff qa.toMulEquiv).mp h);have ev:∀P,eval₂ ea b (qa P)=_gT ![a,b] P:=fun P=>
  cA (· P) (Zi
   (fun c=>by change eval₂ _ b (qa (MC c))=_;rw[show qa (MC c)=PC (PC c) by simpa[MvPolynomial.algebraMap_eq,Polynomial.algebraMap_eq] using qa.commutes c,Polynomial.eval₂_C];simp[ea])
   (fun i=>by
    fin_cases i
    . change eval₂ _ b ((MvPolynomial.finSuccEquiv F 1 (sw (MX 0))).map e1.toRingHom)=_
      rw[show sw (MX 0)=MX 1 by simp[sw],show(1:Fin 2)=Fin.succ 0 by decide,MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C,Polynomial.eval₂_C];simp[e1,ea]
    . simp[qa,sw,e1,ea,MvPolynomial.finSuccEquiv_X_zero]):(ZD ea b).comp qa.toRingHom=(_gT ![a,b]).toRingHom)
 have He:eval₂ ea b Hp=0:=by rw[ev,Ha]
 have Ge:eval₂ ea b Gp=0:=by rw[ev,Ga]
 by_cases d0:Hp.natDegree=0
 . have hC:=Polynomial.eq_C_of_natDegree_eq_zero d0;rw[hC,Polynomial.eval₂_C]at He
   exact isAlgebraic_iff_isIntegral.mp ⟨Hp.coeff 0,fun h0=>ir.ne_zero (by rw[hC,h0,mZ]),He⟩
 . set K1:=Ys (Pl F);set nz:=nonZeroDivisors (Pl F)
   have pr:Hp.IsPrimitive:=fun r ⟨Q,hQ⟩=>(ir.isUnit_or_isUnit hQ).elim Polynomial.isUnit_C.mp fun Qu=>absurd (by
     rw[hQ];by_cases r0:r=0
     . simp[r0]
     . rw[natDegree_mul (Polynomial.C_ne_zero.mpr r0) Qu.ne_zero,natDegree_C,ndu Qu]) d0
   have iK:=(pr.irreducible_iff_irreducible_map_fraction_map (K:=K1)).mp ir;obtain⟨u,v,uv⟩:=isCoprime_of_irreducible_dvd (fun h=>iK.ne_zero h.1) fun q hq h1 h2=>np ((pr.dvd_iff_fraction_map_dvd_fraction_map K1).mpr ((hq.associated_of_dvd iK h1).symm.dvd.trans h2));obtain⟨d1,h1,hu⟩:=IsLocalization.integerNormalization_spec nz u;obtain⟨d2,h2,hv⟩:=IsLocalization.integerNormalization_spec nz v;have bz:PC d2*IsLocalization.integerNormalization nz u*Hp+PC d1*IsLocalization.integerNormalization nz v*Gp=PC (d1*d2):=(by apply Polynomial.map_injective (aM (Pl F) K1) (IsFractionRing.injective _ _);simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,mM,hu,hv,Algebra.smul_def,Polynomial.algebraMap_apply];linear_combination PC (aM (Pl F) K1 d1)*PC (aM (Pl F) K1 d2)*uv);have he:=cA (eval₂ ea b) bz;simp only[eval₂_add,eval₂_mul,He,Ge,m0,Yl,Polynomial.eval₂_C]at he;exact isAlgebraic_iff_isIntegral.mp ⟨d1*d2,mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp h1) (mem_nonZeroDivisors_iff_ne_zero.mp h2),he.symm⟩
section
variable {p:ℕ} (hp:p.Prime) (hp5:5<=p)
include hp hp5
lemma _ap:(ZM ({_fj p-1}:Set (ZZ (Fin 2) (ZMod p)))).IsPrime:=by
 have:Fact p.Prime:=⟨hp⟩;have ir:=_a1 hp hp5;exact(Ideal.span_singleton_prime ir.ne_zero).mpr (uip.mp ir)
lemma _cI:Yr (_f9 p):=by
 have:Fact p.Prime:=⟨hp⟩;have:=_ap hp hp5;exact Ideal.Quotient.isDomain _
lemma _cn(Aq Bq:ZW (ZMod p))(hHasse:Zr ![Aq,Bq] (_fj p-1)=0)(hTransc:∃P:ZZ (Fin 2) (ZMod p),coeff 0 (Zr ![Aq,Bq] P)=0/\coeff 1 (Zr ![Aq,Bq] P)≠0):ZO (ZJ (ZM ({_fj p-1}:Set (ZZ (Fin 2) (ZMod p)))) (Zr ![Aq,Bq]).toRingHom (fun a ha=>by obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp ha;simp[hHasse])):=by
 have:Fact p.Prime:=⟨hp⟩;rw[injective_iff_map_eq_zero];intro x hx
 obtain⟨G,rfl⟩:=Ideal.Quotient.mk_surjective x;change _gT ![Aq,Bq] G=0 at hx;rw[Ideal.Quotient.eq_zero_iff_mem,mSS];by_contra nd;have ir:=_a1 hp hp5;have Ai:IsIntegral (Zp p) Aq:=int1 ir nd hHasse hx;let sw:=MvPolynomial.renameEquiv (Zp p) (Equiv.swap (0:Fin 2) 1);have se:∀Q,_gT ![Bq,Aq] (sw Q)=_gT ![Aq,Bq] Q:=fun Q=>cA (· Q) (MvPolynomial.algHom_ext fun i=>by fin_cases i<;>simp[sw]:(_gT ![Bq,Aq]).comp sw.toAlgHom=_gT ![Aq,Bq]);have Bi:IsIntegral (Zp p) Bq:=int1 (b:=Aq) ((MulEquiv.irreducible_iff sw.toMulEquiv).mpr ir) (fun h=>nd ((map_dvd_iff sw.toMulEquiv).mp h))
  (show _gT ![Bq,Aq] (sw (hP p-1))=0 by rw[se,hHasse]) (show _gT ![Bq,Aq] (sw G)=0 by rw[se,hx])
 have Pi:∀P:M2 (Zp p),IsIntegral (Zp p) (_gT ![Aq,Bq] P):=fun P=>by
  induction P using Zh with
 |C c=>rw[MvPolynomial.aeval_C];exact isIntegral_algebraMap
 |add _ _ h1 h2=>rw[mP];exact h1.add h2
 |mul_X _ i h1=>rw[mM,MvPolynomial.aeval_X];fin_cases i;exact h1.mul Ai;exact h1.mul Bi
 obtain⟨P,P0,P1⟩:=hTransc;obtain⟨Q,Qn,Q0⟩:=isAlgebraic_iff_isIntegral.mpr (Pi P);exact Qn (_an P0 P1 (by simpa using Q0))
lemma _aA(Aq Bq:ZW (ZMod p))(hHasse:Zr ![Aq,Bq] (_fj p-1)=0)(hDelta0:coeff 0 (-16*(4*Aq^3+27*Bq^2))=0)(hDelta1:coeff 1 (-16*(4*Aq^3+27*Bq^2))=1):ZO (ZJ (ZM ({_fj p-1}:Set (ZZ (Fin 2) (ZMod p)))) (Zr ![Aq,Bq]).toRingHom (fun a ha=>by obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp ha;simp[hHasse])):=by
 have:Fact p.Prime:=⟨hp⟩
 exact _cn hp hp5 Aq Bq hHasse ⟨-16*(4*MX 0^3+27*MX 1^2),by simpa using hDelta0,by rw[show _gT ![Aq,Bq] (-16*(4*MX 0^3+27*MX 1^2))=-16*(4*Aq^3+27*Bq^2) by simp,hDelta1];exact one_ne_zero⟩
end
end SwinnertonDyerBase
section CubicFormalGroup
section
open MvPowerSeries (pderiv pderiv_C pderiv_pow coeff_pderiv hasSubst_of_constantCoeff_zero)
open Derivation (leibniz leibniz_pow)
open Finsupp (single degree_single)
open Polynomial (coeff_X_add_one_pow coeff_expand_mul')
variable {R:Type*} [Y2 R]
namespace Nb
abbrev Mv:=ZY
abbrev PS:=ZW
abbrev F2:=Fin 2
abbrev Q3:=_fR
abbrev Z3:=_fS
abbrev M2 (S:Type*):=Mv F2 S
abbrev P4Q:=ZZ (Fin 4) ℚ
abbrev q3 (i:Fin 3):Q3:=Zw i
abbrev z3 (i:Fin 3):Z3:=Zw i
abbrev q4 (i:Fin 4):P4Q:=Zw i
abbrev z4 (i:Fin 4):ZZ (Fin 4) ℤ:=Zw i
def iZ (k:ℕ):ZZ (Fin k) ℤ→+*ZZ (Fin k) ℚ:=Zv (Int.castRingHom ℚ)
def eZ {k:ℕ} (v:Fin k->R):ZZ (Fin k) ℤ→+*R:=Zo (Int.castRingHom R) v
section H
variable {S T:Type*} [Y2 S] [Y2 T] {s t:Type*}
abbrev mc:Mv s S→+*S:=Zb
abbrev mf (e:s→₀ℕ):Mv s S→ₗ[S]S:=Ze e
abbrev mX (i:s):Mv s S:=Zg i
abbrev mC:S→+*Mv s S:=MvPowerSeries.C
abbrev mM (f:S→+*T):Mv s S→+*Mv s T:=Zf f
abbrev mHS (a:s->Mv t S):=Zc a
abbrev mSa {a:s->Mv t S} (ha:mHS a):=MvPowerSeries.subst_add (R:=S) ha
abbrev iv (g:Mv s S):=MvPowerSeries.invOfUnit g 1
abbrev h0 {g:Mv s S} (h:mc g=0):HasSubst g:=HasSubst.of_constantCoeff_zero h
abbrev h0' {g:PS S} (h:constantCoeff g=0):HasSubst g:=HasSubst.of_constantCoeff_zero' h
abbrev hX (i:s):HasSubst (mX i:Mv s S):=HasSubst.X i
abbrev c0s {g:Mv s S} (h:mc g=0) (f:PS S) (hf:constantCoeff f=0):mc (f.subst g)=0:=constantCoeff_subst_eq_zero h f hf
abbrev mhs [Finite s] {a:s->Mv t S} (h:∀ i,mc (a i)=0):=hasSubst_of_constantCoeff_zero h
abbrev c0a (f:PS S):=coeff_zero_eq_constantCoeff_apply f
abbrev mc0 (f:Mv s S):=MvPowerSeries.coeff_zero_eq_constantCoeff_apply f
abbrev dz (k:ℕ) (f:Mv s S):=∀ e:s→₀ℕ,e.degree < k->mf e f=0
abbrev csA {g:Mv s S} (h:HasSubst g):=coe_substAlgHom (R:=S) h
abbrev scs {a:PS S} {b:Mv s S} (ha:HasSubst a) (hb:HasSubst b):=subst_comp_subst_apply (R:=S) ha hb
abbrev mMX (f:S→+*T) (i:s):=MvPowerSeries.map_X (σ:=s) f i
abbrev wC (a b c:S):=_ge a b c
abbrev oC (a b c:S):=_eS a b c
abbrev oD (a b c:S):=_d2 a b c
abbrev cWc (a b c:S):=_bL a b c
abbrev cOm (a b c:S):=_aW a b c
abbrev oM (f:S→+*T) (a b c:S):=_dR f a b c
lemma mi {g:Mv s S} (h:mc g=1):g*iv g=1:=MvPowerSeries.mul_invOfUnit g 1 (by simpa using h)
lemma pMS (h:S→+*T) {a:PS S} (ha:HasSubst a) (f:PS S):Z8 h (f.subst a)=(Z8 h f).subst (Z8 h a):=map_subst ha f
lemma hCp (r:S):(mC r:PS S)=C r:=rfl
lemma sN {g:Mv s S} (hg:HasSubst g) (n:ℕ):(n:PS S).subst g=n:=by rw[←csA hg,Ye]
lemma dC (r:S) (f:PS S):derivative S (C r*f)=C r*derivative S f:=by rw[leibniz,derivative_C,smul_zero,Yl,smul_eq_mul]
lemma uZ {k:ℕ} {x y:ZZ (Fin k) ℤ} (h:iZ k x=iZ k y) (v:Fin k->S):eZ v x=eZ v y:=Y3 (eZ v) (MvPolynomial.map_injective _ Int.cast_injective h)
lemma umZ {k:ℕ} {x y:Mv s (ZZ (Fin k) ℤ)} (h:mM (iZ k) x=mM (iZ k) y) (v:Fin k->S):mM (eZ v) x=mM (eZ v) y:=Y3 (mM (eZ v)) (MvPowerSeries.ext λ d=>MvPolynomial.map_injective _ Int.cast_injective (by simpa[iZ,MvPowerSeries.coeff_map] using Y3 (mf d) h))
lemma upZ {k:ℕ} {x y:PS (ZZ (Fin k) ℤ)} (h:Z8 (iZ k) x=Z8 (iZ k) y) (v:Fin k->S):Z8 (eZ v) x=Z8 (eZ v) y:=umZ h v
lemma m0 [DecidableEq s] {f g:Mv s S} {a b:ℕ} (hf:dz a f) (hg:dz b g):dz (a+b) (f*g):=λ e he=>by
 rw[MvPowerSeries.coeff_mul];refine sum_eq_zero λ p hp=>?_
 have:=Y3 Finsupp.degree (HasAntidiagonal.mem_antidiagonal.mp hp);rw[Y6] at this;exact if h:p.1.degree < a then by rw[hf _ h,Yg] else by rw[hg _ (by omega),Yf]
lemma mL [DecidableEq s] {f g:Mv s S} {a:ℕ} (hf:dz a f):dz a (f*g):=λ e he=>m0 (b:=0) hf (λ _ h=>by omega) e (by omega)
lemma p0 [DecidableEq s] {g:Mv s S} {k:ℕ} (hg:dz k g):∀ m,dz (m*k) (g^m)
 | 0,_,h=>by omega
 | m+1,e,h=>by rw[Yn];exact m0 (p0 hg m) hg e (by nlinarith)
lemma dz1 {g:Mv s S} (h:mc g=0):dz 1 g:=λ d hd=>by rw[(Finsupp.degree_eq_zero_iff d).mp (by omega),mc0,h]
lemma p1 [DecidableEq s] {g:Mv s S} (hg:mc g=0) (m:ℕ):dz m (g^m):=λ e he=>p0 (dz1 hg) m e (by omega)
lemma cp1 {f:PS S} (h:constantCoeff f=0) {d n:ℕ} (hn:n < d):coeff n (f^d)=0:=p1 (s:=Unit) h d (single () n) (by rw[degree_single];exact hn)
lemma s0 [DecidableEq s] {f:PS S} {g:Mv s S} (hg:mc g=0) {N:ℕ} (hf:∀ d < N,coeff d f=0):dz N (f.subst g):=λ e he=>by
 rw[coeff_subst (h0 hg),finsum_eq_zero_of_forall_eq_zero];intro d;exact if h:d < N then by rw[hf d h,zero_smul] else by rw[p1 hg d e (by omega),smul_zero]
lemma pS [DecidableEq s] (i:s) (f:PS S) {g:Mv s S} (hg:mc g=0):pderiv S i (f.subst g)=(derivative S f).subst g*pderiv S i g:=by
 have hs:=h0 hg;ext n;set N:=n.degree+2;set P:PS S:=∑ k∈range N,C (coeff k f)*X^k;set U:=f-P;let d:=derivative S;let D:=pderiv S i
 have hU:∀ j < N,coeff j U=0:=λ j hj=>by rw[Y8,Yc,sum_eq_single j (λ k _ h=>by simp[coeff_X_pow,Ne.symm h]) (λ h=>absurd (mem_range.mpr hj) h)];simp
 have hP:D (P.subst g)=(d P).subst g*D g:=by
  dsimp[P];rw[←csA hs,Yc,Yc,Yc,Yc,sum_mul];refine sum_congr rfl λ k _=>?_
  have hC:substAlgHom hs (C (coeff k f))=mC (coeff k f):=(by rw[csA,subst_C]);rw[Y5,Y7,hC,leibniz,pderiv_C,leibniz,derivative_C,pderiv_pow,derivative_pow,derivative_X];simp[hC,substAlgHom_X,D];ring
 have h2:mf n ((d U).subst g*D g)=0:=mL (s0 hg (N:=n.degree+1) λ j hj=>by rw[coeff_derivative,hU _ (by omega),Yg]) n (by omega)
 rw[show f=P+U from (add_sub_cancel P f).symm,←csA hs,Y6,Y6,Y6,Y6,Y6,add_mul,csA,Y6,hP,coeff_pderiv,s0 hg hU _ (by rw[Y6,degree_single];omega),Yg,h2,Yl]
lemma iM (f:S→+*T) {g:Mv s S} (h:mc g=1):mM f (iv g)=iv (mM f g):=by
 have h1:mM f g*mM f (iv g)=1:=(by rw[←Y5,mi h,Yb]);linear_combination iv (mM f g)*h1-mM f (iv g)*mi (g:=mM f g) (by simp[h])
def ce (a b c x w:S):=x^3+a*x^2*w+b*x*w^2+c*w^3
def cd (a b c x w l:S):=(3*x^2+2*a*x*w+b*w^2)+l*(a*x^2+2*b*x*w+3*c*w^2-1)
lemma wSE {a b c:S} {x:Mv s S} (hx:mc x=0):(wC a b c).subst x=ce (mC a) (mC b) (mC c) x ((wC a b c).subst x):=by
 have h:=h0 hx;simpa only[ce,wC,Y6,Y5,Y7,csA,subst_C,subst_X h] using Y3 (substAlgHom h) (_f4 a b c)
lemma oS {a b c:S} {g:Mv s S} (hg:HasSubst g):(oD a b c).subst g*(oC a b c).subst g=1:=by
 simpa only[oD,oC,Y5,Yb,csA] using Y3 (substAlgHom hg) (_au a b c)
lemma oE {a b c a' b' c':S} {g p:PS S} (hg:HasSubst g) (h:(oD a' b' c').subst g=oD a b c*p):(oC a' b' c').subst g*p=oC a b c:=by
 linear_combination oC a b c*oS hg-oC a b c*(oC a' b' c').subst g*h-(oC a' b' c').subst g*p*_au a b c
lemma wU {a b c:S} {z w:Mv s S} (hz:mc z=0) (hw:mc w=0) (he:w=ce (mC a) (mC b) (mC c) z w):w=(wC a b c).subst z:=by
 set w':=(wC a b c).subst z;have qa:mc w'=0:=c0s hz _ (cWc a b c);have qb:=wSE (a:=a) (b:=b) (c:=c) hz
 set u:=1-mC a*z^2-mC b*z*(w+w')-mC c*(w^2+w*w'+w'^2);have hu:=mi (g:=u) (by simp[u,mc,mC,hz,hw,qa]);dsimp[ce] at he qb;linear_combination iv u*(he-qb)-(w-w')*hu
section G
variable (a b c:S)
def lD:M2 S:=let u:=(wC a b c).subst (mX 0:M2 S);let v:=(wC a b c).subst (mX 1:M2 S);1-mC a*(mX 0)^2-mC b*mX 0*(u+v)-mC c*(u^2+u*v+v^2)
def lN:M2 S:=let x:M2 S:=mX 0;let y:M2 S:=mX 1;let v:=(wC a b c).subst y;x^2+x*y+y^2+mC a*(x+y)*v+mC b*v^2
def lm:M2 S:=lN a b c*iv (lD a b c)
def nu:M2 S:=(wC a b c).subst (mX 0)-lm a b c*mX 0
def ld:M2 S:=1+mC a*lm a b c+mC b*lm a b c^2+mC c*lm a b c^3
def qd:M2 S:=(mC a+mC (2*b)*lm a b c+mC (3*c)*lm a b c^2)*nu a b c
end G
end H
end Nb
open Nb
@[local simp] private lemma _g1 {s S:Type*} [Y2 S] (i:s):mc (mX i:Mv s S)=0:=MvPowerSeries.constantCoeff_X i
@[local simp] private lemma _g0 {s S:Type*} [Y2 S] (r:S):mc (mC r:Mv s S)=r:=MvPowerSeries.constantCoeff_C r
@[local simp] private lemma iZ3 (j:Fin 3):iZ 3 (z3 j)=q3 j:=MvPolynomial.map_X _ j
@[local simp] private lemma iZ4 (j:Fin 4):iZ 4 (z4 j)=q4 j:=MvPolynomial.map_X _ j
@[local simp] private lemma eZ3 (v:Fin 3->R) (j:Fin 3):eZ v (z3 j)=v j:=Zj _ _ _
@[local simp] private lemma eZ4 (v:Fin 4->R) (j:Fin 4):eZ v (z4 j)=v j:=Zj _ _ _
def _fN (a2 a4 a6:R):ZY (Fin 2) R:=mX 0+mX 1+qd a2 a4 a6*iv (ld a2 a4 a6)
namespace Nb
section F
variable (a b c:R)
lemma wL (i:F2):dz 3 ((wC a b c).subst (mX i:M2 R)):=s0 (by simp) λ d hd=>by rw[wC,_et];interval_cases d <;> simp[_do,_d7,_d8]
lemma cD:mc (lD a b c)=1:=by have h:∀ i:F2,mc ((wC a b c).subst (mX i:M2 R))=0:=λ i=>c0s (by simp) _ (cWc _ _ _);simp[lD,h]
lemma lL:dz 2 (lm a b c):=mL λ d hd=>by
 have x:∀ i:F2,dz 1 (mX i:M2 R):=λ i=>dz1 (_g1 i);dsimp[lN];simp only[Y6,sq]
 rw[m0 (x 0) (x 0) d hd,m0 (x 0) (x 1) d hd,m0 (x 1) (x 1) d hd,m0 (a:=0) (λ _ h=>by omega) (wL a b c 1) d (by omega),MvPowerSeries.coeff_C_mul,m0 (wL a b c 1) (wL a b c 1) d (by omega),Yf];simp
lemma nL:dz 3 (nu a b c):=λ e he=>by dsimp[nu];rw[Y8,wL a b c 0 e he,m0 (lL a b c) (dz1 (_g1 0)) e he,sub_self]
lemma cL:mc (ld a b c)=1:=by have h:mc (lm a b c)=0:=(by rw[←mc0];exact lL a b c 0 (by simp));simp[ld,h]
lemma fS:dz 3 (_fN a b c-(mX 0+mX 1)):=λ e he=>by rw[show _fN a b c-(mX 0+mX 1)=qd a b c*iv (ld a b c) by dsimp[_fN];ring];exact mL (m0 (a:=0) (λ _ h=>by omega) (nL a b c)) e he
end F
lemma fM {S:Type*} [Y2 S] (f:R→+*S) (a b c:R):mM f (_fN a b c)=_fN (f a) (f b) (f c):=by
 have hw:∀ i:F2,mM f ((wC a b c).subst (mX i:M2 R))=(wC (f a) (f b) (f c)).subst (mX i:M2 S):=λ i=>by rw[wC,wC,map_subst (hX i),mMX,_fe]
 have qa:mM f (lm a b c)=lm (f a) (f b) (f c):=(by dsimp[lm];rw[Y5,iM f (cD a b c)];simp[lN,lD,mM,mC,mX,hw])
 dsimp[_fN];rw[Y6,Y6,Y5,iM f (cL a b c)];simp[qd,ld,nu,mM,mC,mX,hw,qa,Yd]
end Nb
lemma _bA (a2 a4 a6:R):Zb (_fN a2 a4 a6)=0:=by simpa[mc0] using fS a2 a4 a6 0 (by simp)
def _fC [Algebra ℚ R] (a2 a4 a6:R):ZW R:=_fw (_eS a2 a4 a6)
lemma _bq [Algebra ℚ R] (a2 a4 a6:R):constantCoeff (_fC a2 a4 a6)=0:=_be _
lemma _cb [Algebra ℚ R] (a2 a4 a6:R):derivative R (_fC a2 a4 a6)=_eS a2 a4 a6:=_bO _
lemma _cs [Algebra ℚ R] (a2 a4 a6:R):coeff 1 (_fC a2 a4 a6)=1:=by rw[_fC,_fw,coeff_mk];simp[c0a,cOm]
namespace Nb
section A
variable {S:Type*} [Y2 S]
abbrev fG (a b c:S):=_fN a b c
abbrev cfg:=@_bA S _
abbrev lC [Algebra ℚ S] (a b c:S):=_fC a b c
abbrev clg [Algebra ℚ S]:=@_bq S _ _
abbrev dlC [Algebra ℚ S]:=@_cb S _ _
lemma sC [Algebra ℚ S] {s:Type*} (a b c:S) {x y:Mv s S} (hx:mc x=0) (hy:mc y=0) (he:(lC a b c).subst x=(lC a b c).subst y):x=y:=by
 have hL:=h0' (clg a b c);have h1:Yq (coeff 1 (lC a b c)):=(by rw[lC,_cs];exact isUnit_one)
 set E:=(lC a b c).substInvOfIsUnit h1;have hE:=subst_substInvOfIsUnit_left (lC a b c) (clg a b c) h1;rw[←subst_X (R:=S) (h0 hx),←subst_X (R:=S) (h0 hy),←hE,scs hL (h0 hx) E,scs hL (h0 hy) E,he]
end A
end Nb
lemma _bv [Algebra ℚ R] (a2 a4 a6:R):subst (_fN a2 a4 a6) (_fC a2 a4 a6)=subst (Zg (0:Fin 2):ZY (Fin 2) R) (_fC a2 a4 a6)+subst (Zg (1:Fin 2):ZY (Fin 2) R) (_fC a2 a4 a6):=by
 let a:=q3 0;let b:=q3 1;let c:=q3 2
 have hQ:(lC a b c).subst (fG a b c)=(lC a b c).subst (mX (0:F2):M2 Q3)+(lC a b c).subst (mX (1:F2):M2 Q3):=by
  set x:M2 Q3:=mX 0;set y:M2 Q3:=mX 1;set F:=fG a b c;let z:=-F;let l:=lm a b c;let v:=nu a b c;let c3:=ld a b c;let c2:=qd a b c;let w:=wC a b c;let o:=oC a b c;let D:=pderiv (σ:=F2) Q3
  have qk:mc F=0:=cfg a b c;have qn:mc z=0:=(by simp[z,qk]);have hw:∀ t:M2 Q3,mc t=0->w.subst t=ce (mC a) (mC b) (mC c) t (w.subst t):=λ t ht=>wSE ht
  have qa:w.subst x=l*x+v:=(by dsimp[w,l,v,nu];ring)
  have qb:w.subst y=l*y+v:=by
   have qo:(w.subst x-w.subst y)*lD a b c=(x-y)*lN a b c:=(by have h1:=hw x (_g1 0);have h2:=hw y (_g1 1);dsimp[w,lD,lN,ce] at h1 h2 ⊢;linear_combination h1-h2)
   dsimp[l,lm] at qa ⊢;linear_combination -iv (lD a b c)*qo+(w.subst x-w.subst y)*mi (cD a b c)+qa
  have qe:c3*(x+y+z)=-c2:=(by dsimp[z];rw[show F=x+y+c2*iv c3 from rfl];linear_combination -c2*mi (cL a b c))
  have qq:single (0:F2) 1≠single 1 1:=λ h=>by simpa using Y3 (· 0) h
  have qr:=@MvPowerSeries.coeff_X F2 Q3 _
  have qs:∀ i:F2,mf (single i 1) F=1:=λ i=>by have h:=fS a b c (single i 1) (by simp);fin_cases i <;> simpa[F,fG,qr,qq,qq.symm,sub_eq_zero] using h
  have qt:x-y≠0:=λ h=>by simpa[x,y,qr,qq] using Y3 (mf (single 0 1)) h
  have qu:c3=1+mC a*l+mC b*l^2+mC c*l^3:=rfl;have qf:c2=(mC a+2*mC b*l+3*mC c*l^2)*v:=(by dsimp[c2,l,v,qd];simp only[Y5,Yd])
  let q1:=mC b*v^2+3*mC c*l*v^2-l-c3*(x*y+x*z+y*z);let q0:=mC c*v^3-v+c3*(x*y*z)
  have hr:∀ t:M2 Q3,ce (mC a) (mC b) (mC c) t (l*t+v)-(l*t+v)-c3*(t-x)*(t-y)*(t-z)=q1*t+q0:=λ t=>by dsimp[ce,q1,q0];linear_combination -t^3*qu-t^2*qf+t^2*qe
  have qv:q1=0:=(mul_eq_zero.mp (by have e1:=qa▸hw x (_g1 0);have e2:=qb▸hw y (_g1 1);dsimp[ce] at hr e1 e2;linear_combination hr y+e2-hr x-e1)).resolve_right qt
  have qw:q0=0:=(by have e1:=qa▸hw x (_g1 0);dsimp[ce] at hr e1;linear_combination -hr x-e1-x*qv)
  have qg:l*z+v=w.subst z:=wU qn (by simp only[Y6,Y5,qn,Yf,Ym];rw[←mc0];exact nL a b c 0 (by simp)) (by dsimp[ce] at hr ⊢;linear_combination -hr z-z*qv-qw)
  have hd:∀ t:M2 Q3,cd (mC a) (mC b) (mC c) t (l*t+v) l=c3*((t-x)*(t-y)+(t-x)*(t-z)+(t-y)*(t-z)):=λ t=>by dsimp[cd,q1] at qv ⊢;linear_combination -3*t^2*qu-2*t*qf+2*t*qe+qv
  have qi:∀ (i:F2) (t:M2 Q3) (ht:mc t=0),l*t+v=w.subst t->cd (mC a) (mC b) (mC c) t (l*t+v) l*(o.subst t*D i t)=t*D i l+D i v:=λ i t ht hwt=>by
   have qx:=h0 ht;let dn:=1-mC a*t^2-2*mC b*t*(l*t+v)-3*mC c*(l*t+v)^2;let B:=t*pderiv Q3 i l+pderiv Q3 i v;have e1:=Y3 (D i) (hwt.symm▸hw t ht);simp only[ce,Y6,leibniz,leibniz_pow,smul_eq_mul,nsmul_eq_mul,D,pderiv_C,Yf,Yl,Nat.cast_ofNat] at e1
   have qy:(oD a b c).subst t=dn:=(by rw[←csA qx];dsimp[oD,_d2,dn];simp only[Y8,Yb,Y5,Y7,Yd,csA,subst_C,subst_X qx];dsimp[w,wC] at hwt;rw[←hwt])
   dsimp[D,o,cd,dn,B] at qy ⊢;linear_combination (oC a b c).subst t*(-e1-B*qy)+B*oS qx
  apply MvPowerSeries.pderiv.ext
  . intro i;rw[Y6,pS i _ qk,pS i _ (_g1 0),pS i _ (_g1 1),dlC]
    have qj:o.subst F=o.subst z:=(by have h:(-X:PS Q3).subst z=F:=(by rw[←csA (h0 qn),Y9,csA,subst_X (h0 qn)];dsimp[z];ring);rw[←h,←scs (h0' (by simp)) (h0 qn)];dsimp[o,oC];rw[_b1])
    rw[qj,show D i F=-D i z by rw[show F=-z by dsimp[z];ring,Y9],mul_neg]
    have h1:=hd x▸qi i x (_g1 0) qa.symm;have h2:=hd y▸qi i y (_g1 1) qb.symm;have h3:=hd z▸qi i z qn qg
    linear_combination -(mul_eq_zero.mp (show (c3*(x-y)*(y-z)*(z-x))*(o.subst x*D i x+o.subst y*D i y+o.subst z*D i z)=0 by linear_combination -(y-z)*h1-(z-x)*h2-(x-y)*h3)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (λ h=>by simpa[c3,cL] using Y3 mc h) qt) (λ h=>by simpa[y,z,qr,qq,qs 0] using Y3 (mf (single 0 1)) h)) (λ h=>by simpa[x,z,qr,qq.symm,qs 1] using Y3 (mf (single 1 1)) h))
  . have h0:∀ t:M2 Q3,mc t=0->mc ((lC a b c).subst t)=0:=λ t ht=>c0s ht _ (clg a b c)
    rw[Y6,h0 _ qk,h0 _ (_g1 0),h0 _ (_g1 1),Yl]
 let φ:Q3→ₐ[ℚ]R:=Zr ![a2,a4,a6];have h:=Y3 (mM φ.toRingHom) hQ
 rw[Y6,map_subst (h0 (cfg _ _ _)),map_subst (hX (0:F2)),map_subst (hX (1:F2)),fM,mMX,mMX,show Z8 φ.toRingHom (_fC a b c)=_fC (φ a) (φ b) (φ c) by rw[_fC,_fC,_dZ,oM];rfl] at h;simpa[φ,a,b,c] using h
def _eO (a2 a4 a6:R):ℕ→ZW R
 | 0=>0
 | n+1=>Zd ![_eO a2 a4 a6 n,X] (_fN a2 a4 a6)
def _eP (A B:R):ℕ→ZW R:=_eO 0 A B
lemma _aV (a2 a4 a6:R) (n:ℕ):constantCoeff (_eO a2 a4 a6 n)=0:=match n with
 | 0=>by simp[_eO]
 | n+1=>by
  have h0:∀ i:F2,mc (![_eO a2 a4 a6 n,X] i)=0:=λ i=>by fin_cases i;exact _aV _ _ _ n;exact constantCoeff_X
  exact MvPowerSeries.constantCoeff_subst_eq_zero (mhs h0) h0 (cfg a2 a4 a6)
lemma _ce (a2 a4 a6:R) (n:ℕ):HasSubst (_eO a2 a4 a6 n):=h0' (_aV a2 a4 a6 n)
namespace Nb
section B
variable {S T:Type*} [Y2 S] [Y2 T]
abbrev mB:=@_eO S _
abbrev cmc:=@_aV S _
abbrev hmc:=@_ce S _
lemma hB (a b c:S) (n:ℕ):mHS (![mB a b c n,X]:F2->PS S):=mhs λ i=>by fin_cases i;exact cmc _ _ _ n;exact constantCoeff_X
lemma msX {s t:Type*} {a:s->Mv t S} (ha:mHS a) (i:s) (f:PS S):Zd a (f.subst (mX i:Mv s S))=f.subst (a i):=by
 change Zd a (Zd (λ _:Unit=>(mX i:Mv s S)) f)=_;rw[MvPowerSeries.subst_comp_subst_apply (hX i).const ha];congr 1;funext _;exact MvPowerSeries.subst_X ha i
end B
end Nb
lemma _dN {S:Type*} [Y2 S] (f:R→+*S) (a2 a4 a6:R) (n:ℕ):Z8 f (_eO a2 a4 a6 n)=_eO (f a2) (f a4) (f a6) n:=match n with
 | 0=>by simp[_eO]
 | n+1=>by dsimp[_eO];change mM f (Zd ![mB a2 a4 a6 n,X] (fG a2 a4 a6))=_;rw[MvPowerSeries.map_subst (hB a2 a4 a6 n),fM];congr 1;funext i;fin_cases i;exact _dN f _ _ _ n;exact map_X f
lemma _aQ [Algebra ℚ R] (a2 a4 a6:R) (n:ℕ):subst (_eO a2 a4 a6 n) (_fC a2 a4 a6)=(n:ZW R)*_fC a2 a4 a6:=match n with
 | 0=>by simp[_eO,clg]
 | n+1=>by
  dsimp[_eO];set f:=mB a2 a4 a6 n;have hs:=hB a2 a4 a6 n
  have hc:(lC a2 a4 a6).subst (Zd ![f,X] (fG a2 a4 a6))=Zd ![f,X] ((lC a2 a4 a6).subst (fG a2 a4 a6)):=(MvPowerSeries.subst_comp_subst_apply (h0 (cfg a2 a4 a6)).const hs _).symm;rw[hc,_bv,mSa hs,msX hs 0,msX hs 1,show ![f,X] (0:F2)=f from rfl,show ![f,X] (1:F2)=X from rfl,X_subst,_aQ a2 a4 a6 n,Nat.cast_succ];ring
namespace Nb
section C
variable {S T:Type*} [Y2 S] [Y2 T]
abbrev lsm [Algebra ℚ S]:=@_aQ S _ _
abbrev mbM:=@_dN S _ T _
def fp (a b c:S) (n:ℕ):F2->M2 S:=![(mB a b c n).subst (mX 0:M2 S),(mB a b c n).subst (mX 1:M2 S)]
lemma cF (a b c:S) (n:ℕ) (i:F2):mc (fp a b c n i)=0:=by fin_cases i <;> exact c0s (by simp) _ (cmc _ _ _ n)
abbrev hF (a b c:S) (n:ℕ):=mhs (cF a b c n)
lemma fC (f:S→+*T) (a b c:S) (n:ℕ):mM f (Zd (fp a b c n) (fG a b c))=Zd (fp (f a) (f b) (f c) n) (fG (f a) (f b) (f c)):=by
 rw[MvPowerSeries.map_subst (hF a b c n),fM];congr 1;funext i;fin_cases i <;> (change mM f ((mB a b c n).subst (mX _:M2 S))=_;rw[map_subst (hX _),mMX,mbM];rfl)
lemma fH [Algebra ℚ S] {a b c a' b' c' l:S} {g:PS S} (hg:constantCoeff g=0) (h:(oC a' b' c').subst g*derivative S g=C l*oC a b c) (n:ℕ):g.subst (mB a b c n)=(mB a' b' c' n).subst g:=by
 have hs:=h0' hg;have hL:(lC a' b' c').subst g=C l*lC a b c:=_cc (by change mc _=_;rw[c0s hg _ (clg _ _ _),Y5,clg,Yf]) (by rw[derivative_subst hs,dlC,h,dC,dlC])
 refine sC a' b' c' (c0s (cmc _ _ _ n) _ hg) (c0s hg _ (cmc _ _ _ n)) ?_
 rw[←scs hs (hmc _ _ _ n),←scs (hmc _ _ _ n) hs,hL,subst_mul (hmc _ _ _ n),subst_C,hCp,lsm,lsm,subst_mul hs,hL,sN hs];ring
abbrev s2 (a d:S):=a+3*d
abbrev s4 (a b d:S):=b+2*a*d+3*d^2
abbrev s6 (a b c d:S):=c+b*d+a*d^2+d^3
end C
end Nb
lemma _ad (a2 a4 a6:R) (n:ℕ):subst (_eO a2 a4 a6 n) (_eS a2 a4 a6)*derivative R (_eO a2 a4 a6 n)=(n:ZW R)*_eS a2 a4 a6:=by
 set fZ:=mB (z3 0) (z3 1) (z3 2) n;set wZ:=oC (z3 0) (z3 1) (z3 2)
 have h:=upZ (k:=3) (x:=wZ.subst fZ*derivative Z3 fZ) (y:=(n:PS Z3)*wZ) (by
  rw[Y5,Y5,Ye,pMS _ (hmc _ _ _ n),oM,_d1,mbM];simp only[iZ3];have g:=Y3 (derivative Q3) (lsm (q3 0) (q3 1) (q3 2) n)
  rwa[derivative_subst (hmc _ _ _ n),dlC,←Ye C n,dC,dlC,Ye] at g) ![a2,a4,a6]
 rw[Y5,Y5,Ye,pMS _ (hmc _ _ _ n),oM,_d1,mbM] at h;simpa using h
lemma _bj (a2 a4 a6:R) (n:ℕ):Zd ![subst (Zg (0:Fin 2):ZY (Fin 2) R) (_eO a2 a4 a6 n),subst (Zg (1:Fin 2):ZY (Fin 2) R) (_eO a2 a4 a6 n)] (_fN a2 a4 a6)=subst (_fN a2 a4 a6) (_eO a2 a4 a6 n):=by
 set FZ:=fG (z3 0) (z3 1) (z3 2)
 have h:=umZ (k:=3) (x:=Zd (fp (z3 0) (z3 1) (z3 2) n) FZ) (y:=(mB (z3 0) (z3 1) (z3 2) n).subst FZ) (by
  rw[fC,map_subst (h0 (cfg _ _ _)),fM,mbM];simp only[iZ3];set a:=q3 0;set b:=q3 1;set c:=q3 2;set L:=lC a b c;set f:=mB a b c n;set F:=fG a b c;set g:=fp a b c n;have qa:=h0 (cfg a b c);have hp:mHS g:=hF a b c n;have hf:=hmc a b c n;refine sC a b c (MvPowerSeries.constantCoeff_subst_eq_zero hp (cF a b c n) (cfg a b c)) (c0s (cfg a b c) _ (cmc _ _ _ n)) ?_
  have qb:L.subst (Zd g F)=Zd g (L.subst F):=(MvPowerSeries.subst_comp_subst_apply qa.const hp L).symm;rw[qb,_bv,mSa hp,msX hp 0,msX hp 1,show g 0=f.subst (mX 0) from rfl,show g 1=f.subst (mX 1) from rfl,←scs hf (hX 0),←scs hf (hX 1),←scs hf qa,lsm,subst_mul (hX 0),subst_mul (hX 1),subst_mul qa,sN (hX 0),sN (hX 1),sN qa,_bv,mul_add]) ![a2,a4,a6]
 rw[fC,map_subst (h0 (cfg _ _ _)),fM,mbM] at h;simpa[fp] using h
lemma _aT (u a2 a4 a6:R) (n k:ℕ) (hk:1≤ k):coeff k (_eO (u^2*a2) (u^4*a4) (u^6*a6) n)=u^(k-1)*coeff k (_eO a2 a4 a6 n):=by
 have h:=uZ (k:=4) (x:=coeff k (mB (z4 0^2*z4 1) (z4 0^4*z4 2) (z4 0^6*z4 3) n)) (y:=z4 0^(k-1)*coeff k (mB (z4 1) (z4 2) (z4 3) n)) (by
  simp[←coeff_map,mbM];set q:=q4 0;set a:=q4 1;set b:=q4 2;set c:=q4 3;set a':=q^2*a;set b':=q^4*b;set c':=q^6*c;have hu:=h0' (g:=C q*X) (by simp)
  have qb:(wC a b c).subst (C q*X)=C q^3*wC a' b' c':=(wU (z:=C q*X) (by change constantCoeff _=0;simp) (by change constantCoeff _=0;simp[cWc]) (by have hw:=_f4 a' b' c';simp only[a',b',c',ce,hCp,Y5,Y7] at hw ⊢;linear_combination C q^3*hw)).symm
  have qa:(oC a b c).subst (C q*X)=oC a' b' c':=(by simpa only[Yh] using oE (p:=1) hu (by rw[←csA hu];dsimp[oD,_d2,a',b',c'];simp only[Y8,Yb,Y5,Y7,Yd,csA,subst_C,subst_X hu,qb,hCp];ring))
  have qe:(C q*X).subst (mB a' b' c' n)=(mB a b c n).subst (C q*X):=fH (by simp) (by rw[qa,dC,derivative_X,Yh,Yk]) n
  rw[←csA (hmc a' b' c' n),Y5,csA,subst_C,subst_X (hmc a' b' c' n),hCp] at qe;have hc:=Y3 (coeff k) qe;rw[coeff_C_mul,coeff_subst' hu,finsum_eq_single _ k] at hc
  . rw[mul_pow,←Y7,coeff_C_mul,coeff_X_pow_self,Yh,smul_eq_mul,show q^k=q*q^(k-1) by rw[←pow_succ',Nat.sub_add_cancel hk]] at hc;apply mul_left_cancel₀ (a:=q) (MvPolynomial.X_ne_zero 0);linear_combination hc
  . intro d hd;rw[mul_pow,←Y7,coeff_C_mul,coeff_X_pow,if_neg hd.symm,Yf,smul_zero]) ![u,a2,a4,a6]
 simpa[←coeff_map,mbM] using h
def _fF (a2 a4 a6 c:R):ZW R:=X-C c*_ge a2 a4 a6
lemma _br (a2 a4 a6 c:R):constantCoeff (_fF a2 a4 a6 c)=0:=by simp[_fF,cWc]
lemma _cE (a2 a4 a6 c:R):HasSubst (_fF a2 a4 a6 c):=h0' (_br a2 a4 a6 c)
lemma _ct (a2 a4 a6 c:R):coeff 1 (_fF a2 a4 a6 c)=1:=by simp[_fF,_d7]
namespace Nb
section S
variable {S T:Type*} [Y2 S] [Y2 T]
abbrev cSh:=@_br S _
abbrev hSh:=@_cE S _
lemma sM (f:S→+*T) (a b c d:S):Z8 f (_fF a b c d)=_fF (f a) (f b) (f c) (f d):=by simp[_fF,_fe]
end S
end Nb
lemma _aS (a2 a4 a6 c:R) (n:ℕ):(_fF a2 a4 a6 c).subst (_eO a2 a4 a6 n)=(_eO (a2+3*c) (a4+2*a2*c+3*c^2) (a6+a4*c+a2*c^2+c^3) n).subst (_fF a2 a4 a6 c):=by
 set z:=_fF (z4 0) (z4 1) (z4 2) (z4 3)
 have h:=upZ (k:=4) (x:=z.subst (mB (z4 0) (z4 1) (z4 2) n)) (y:=(mB (s2 (z4 0) (z4 3)) (s4 (z4 0) (z4 1) (z4 3)) (s6 (z4 0) (z4 1) (z4 2) (z4 3)) n).subst z) (by
  rw[pMS _ (hmc _ _ _ n),pMS _ (hSh _ _ _ _),sM,mbM,mbM];simp only[s2,s4,s6,Y6,Y5,Y7,Yd,iZ4];let a:=q4 0;let b:=q4 1;let c:=q4 2;let d:=q4 3;let w:=wC a b c;let z':=_fF a b c d;have qb:=hSh a b c d
  have qa:(wC (s2 a d) (s4 a b d) (s6 a b c d)).subst z'=w:=(wU (z:=z') (cSh _ _ _ _) (cWc _ _ _) (by have hw:=_f4 a b c;dsimp[ce,z',_fF,s2,s4,s6];simp only[hCp,Y6,Y5,Y7,Yd];linear_combination hw)).symm
  have qe:(1-C a*X^2-2*C b*X*w-3*C c*w^2)*derivative P4Q w=3*X^2+2*C a*X*w+C b*w^2:=(by have hd:=Y3 (derivative P4Q) (_f4 a b c);simp only[Y6,leibniz,smul_eq_mul,derivative_pow,derivative_X,derivative_C,Yf,Yl,Yh,Nat.cast_ofNat] at hd;linear_combination hd)
  have qf:derivative P4Q z'=1-C d*derivative P4Q w:=(by dsimp[z',_fF];rw[Y8,derivative_X,dC])
  exact fH (l:=1) (cSh _ _ _ _) (by rw[Yb,Yi];exact oE qb (by rw[←csA qb];dsimp[oD,_d2];simp only[Y8,Yb,Y5,Y7,csA,subst_C,subst_X qb,hCp];rw[qa,qf];dsimp[z',_fF,s2,s4,s6];simp only[Y6,Y5,Y7,Yd];linear_combination C d*qe)) n) ![a2,a4,a6,c]
 rw[pMS _ (hmc _ _ _ n),pMS _ (hSh _ _ _ _),sM,mbM,mbM] at h;simpa[s2,s4,s6,Yd] using h
lemma _ah {p:ℕ} [CharP R p] (hp:p.Prime) (a2 a4 a6:R) {n:ℕ} (hn:¬ p ∣ n):coeff n (_eO a2 a4 a6 p)=0:=match n with
 | 0=>absurd (dvd_zero p) hn
 | k+1=>by
  set f:=mB a2 a4 a6 p;have h:=_ad a2 a4 a6 p
  rw[show (p:PS R)=0 by rw[←Ye C p,CharP.cast_eq_zero R p,Ya],Yg] at h
  have hd:=Y3 (coeff k) (show derivative R f=0 by linear_combination (oD a2 a4 a6).subst f*h-derivative R f*oS (hmc a2 a4 a6 p))
  rw[coeff_derivative,Ya,show ((k:R)+1)=((k+1:ℕ):R) by push_cast;rfl,Yk] at hd;exact (_aO hp hn).mul_right_eq_zero.mp hd
lemma _aR [Yr R] {p:ℕ} [CharP R p] (hp:p.Prime) (a2 a4 a6:R) (hbp:coeff p (_eO a2 a4 a6 p)=0):∀ k < p^2,coeff k (_eO a2 a4 a6 p)=0:=by
 set f:=mB a2 a4 a6 p;let g:=fp a2 a4 a6 p;by_contra hne;push Not at hne;classical
 set r:=Nat.find hne;have qf:r < p^2/\coeff r f≠0:=Nat.find_spec hne
 have qg:∀ k < r,coeff k f=0:=λ k hk=>by_contra λ h=>Nat.find_min hne hk ⟨by omega,h⟩
 have qi:r≠0:=λ h=>qf.2 (by rw[h,c0a];exact cmc _ _ _ p)
 have qj:∀ k,r≠p^k:=λ k hk=>match k with
  | 0=>qf.2 (by rw[hk,Yp];exact _ah hp a2 a4 a6 (Nat.not_dvd_of_pos_of_lt one_pos hp.one_lt))
  | 1=>qf.2 (by rw[hk,Yo];exact hbp)
  | k+2=>by have:=ZU hp.pos (show 2<=k+2 by omega);omega
 have:Fact p.Prime:=⟨hp⟩;set k0:=padicValNat p r;set a:=p^k0;obtain ⟨m,hm⟩:=(pow_padicValNat_dvd:a∣r);have qk:=Nat.one_le_pow k0 p hp.pos
 have qn:a < r:=lt_of_le_of_ne (Nat.le_of_dvd (by omega) ⟨m,hm⟩) (qj k0).symm
 have qo:¬p∣r.choose a:=λ hd=>by
  have qq:¬p∣m:=λ ⟨q,hq⟩=>by have:=(padicValNat_dvd_iff_le qi).mp (⟨q,by rw[hm,hq,Yn];ring⟩:p^(k0+1)∣r);omega
  set PX:Y0 (ZMod p):=ZG;set E:=Polynomial.expand (ZMod p) a
  have h:((PX+1)^r).coeff (a*1)=(m:ZMod p):=(by rw[hm,pow_mul,add_pow_char_pow,one_pow,show PX^a+1=E (PX+1) by simp[PX,E],←Y7,coeff_expand_mul' qk,coeff_X_add_one_pow,Nat.choose_one_right])
  rw[Yh,coeff_X_add_one_pow,(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h;exact qq ((ZMod.natCast_eq_zero_iff _ _).mp h.symm)
 set e:F2→₀ℕ:=single 0 a+single 1 (r-a);have qr:e.degree=r:=(by dsimp[e];rw[Y6,degree_single,degree_single];omega)
 set x0:M2 R:=mX 0;set x1:M2 R:=mX 1;set R3:=_fN a2 a4 a6-(x0+x1);have qs:_fN a2 a4 a6=(x0+x1)+R3:=(by dsimp[R3];ring)
 have qb:mc (x0+x1)=0:=(by simp[x0,x1]);have qa:=Y3 (mf e) (_bj a2 a4 a6 p);have qt:=hF a2 a4 a6 p
 have hL:mf e (Zd g (_fN a2 a4 a6))=0:=by
  have qu:∀ i:F2,mf e (g i)=0:=λ i=>by have h:e≠single i (e i):=λ h=>(by have:=Y3 (· (1-i)) h;fin_cases i <;> (simp[e] at this;omega));fin_cases i <;> (dsimp[g,fp];rw[coeff_subst_single,if_neg (by simpa using h)])
  rw[qs,mSa qt,mSa qt,MvPowerSeries.subst_X qt 0,MvPowerSeries.subst_X qt 1,Y6,Y6,qu 0,qu 1,Ym,Ym,MvPowerSeries.coeff_subst qt,finsum_eq_zero_of_forall_eq_zero];intro d;by_cases hd:d.degree < 3
  . rw[fS a2 a4 a6 d hd,zero_smul]
  . rw[Finsupp.prod_fintype _ _ (λ _=>Yp _),Fin.prod_univ_two]
    have qv:d 0+d 1=d.degree:=(by change d 0+d 1=d.sum λ _ n=>n;rw[Finsupp.sum_fintype _ _ (λ _=>rfl),Fin.sum_univ_two])
    have qw:∀ i:F2,dz r (g i):=λ i=>by fin_cases i <;> exact s0 (by simp) qg
    rw[m0 (p0 (qw 0) (d 0)) (p0 (qw 1) (d 1)) e (by nlinarith),smul_zero]
 dsimp only[g,fp] at hL;rw[hL,coeff_subst (h0 (cfg a2 a4 a6)),finsum_eq_single _ r] at qa
 . rw[qs,add_pow,Yc,sum_eq_single r] at qa
   . rw[Nat.sub_self,Yp,Yh,Nat.choose_self,Nat.cast_one,Yh] at qa
     have qe:=coeff_subst_X_zero_add_X_one (X^r:PS R) e
     rw[subst_pow (h0 qb),subst_X (h0 qb),show e 0=a by simp[e],show e 1=r-a by simp[e],Nat.add_sub_cancel' (le_of_lt qn),coeff_X_pow_self,Yh] at qe
     rw[qe,smul_eq_mul,Yk] at qa;exact qf.2 ((_aO hp qo).mul_right_eq_zero.mp qa.symm)
   . intro k hk hne;rw[mem_range] at hk;rw[Yj];exact m0 (p1 qb k) (mL (p0 (fS a2 a4 a6) (r-k))) e (by omega)
   . exact λ h=>absurd (mem_range.mpr (by omega)) h
 . intro d hd;exact if hlt:d < r then by rw[qg d hlt,zero_smul] else by rw[p1 (cfg a2 a4 a6) d e (by omega),smul_zero]
lemma _bJ (a2 a4 a6:R) (n:ℕ):coeff 1 (_eO a2 a4 a6 n)=n:=by
 have h:=Y3 (coeff 0) (_ad a2 a4 a6 n)
 rw[coeff_mul,Nat.antidiagonal_zero,sum_singleton,coeff_subst' (hmc _ _ _ n),finsum_eq_single _ 0 (λ d hd=>by rw[c0a,Y7,cmc,zero_pow hd,smul_zero]),coeff_derivative,←Ye C n,coeff_C_mul] at h;simpa[c0a,cOm] using h
lemma _ay {S:Type*} [Y2 S] {f:ZW S} {m:ℕ} (hf:∀ k < m,coeff k f=0):∀ (d n:ℕ),n < d*m→coeff n (f^d)=0:=λ d n hn=>p0 (s:=Unit) (k:=m) (λ e he=>by have h:e=single () (e ()):=Finsupp.ext λ u=>(by cases u;simp);rw[h] at he ⊢;rw[degree_single] at he;exact hf _ he) d (single () n) (by rw[degree_single];exact hn)
lemma _a4 {S:Type*} [Y2 S] {f:ZW S} (hf0:constantCoeff f=0):∀ d:ℕ,coeff d (f^d)=(coeff 1 f)^d
 | 0=>by simp
 | d+1=>by
  rw[Yn,coeff_mul,sum_eq_single (d,1)]
  . rw[_a4 hf0 d,Yn]
  . intro q hq hne;have:=HasAntidiagonal.mem_antidiagonal.mp hq;exact if h2:q.2=0 then by rw[h2,c0a,hf0,Yf] else by rw[cp1 hf0 (by by_contra hge;exact hne (Prod.ext (by omega) (by omega))),Yg]
  . exact λ h=>absurd (HasAntidiagonal.mem_antidiagonal.mpr (rfl:d+1=d+1)) h
lemma _bY [Algebra ℚ R] (a2 a4 a6:R) (k:ℕ):coeff (k+1) (_fC a2 a4 a6)=Y1 ℚ R (((k+1:ℕ):ℚ)⁻¹)*coeff k (_eS a2 a4 a6):=by rw[_fC,_fw,coeff_mk];simp[Nat.add_eq_zero_iff]
lemma _aC {p:ℕ} (hp:p.Prime) [CharP R p] (a2 a4 a6:R):coeff p (_eO a2 a4 a6 p)=coeff (p-1) (_eS a2 a4 a6):=by
 set M:=(p-1).factorial;have qa:=hp.pos;set fZ:=mB (z3 0) (z3 1) (z3 2) p;set wZ:=oC (z3 0) (z3 1) (z3 2)
 have hR:=uZ (k:=3) (x:=∑ d∈Ico 1 p,((M/d:ℕ):Z3)*coeff (d-1) wZ*coeff p (fZ^d)+M*(p:Z3)^(p-1)*coeff (p-1) wZ) (y:=M*coeff (p-1) wZ) (by
  simp[fZ,wZ,←coeff_map,mbM,oM];set a:=q3 0;set b:=q3 1;set c:=q3 2;set o:=oC a b c;set al:=Y1 ℚ Q3
  have qb:∀ d,1<=d->coeff d (lC a b c)=al (d:ℚ)⁻¹*coeff (d-1) o:=λ d hd=>by simpa[al,Nat.sub_add_cancel hd] using _bY a b c (d-1)
  have h1:(p:Q3)*al (p:ℚ)⁻¹=1:=(by rw[←Ye al p,←Y5,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),Yb]);have h:=Y3 ((M:Q3)*coeff p ·) (lsm a b c p)
  rw[←Ye C p,coeff_C_mul,qb p qa,←Yj (p:Q3),h1,Yi,coeff_subst' (hmc _ _ _ p),finsum_eq_sum_of_support_subset _ (s:=range (p+1))] at h
  . simp only[smul_eq_mul] at h;rw[mul_sum,sum_range_succ,range_eq_Ico,sum_eq_sum_Ico_succ_bot qa,c0a,clg,Yg,Yf,Ym] at h;rw[←h];congr 1
    . refine sum_congr rfl λ d hd=>?_;rw[mem_Ico] at hd;rw[qb d hd.1,←Yj,←Yj,show (M:Q3)*al (d:ℚ)⁻¹=((M/d:ℕ):Q3) by rw[←Ye al M,←Y5,←Ye al (M/d)];congr 1;rw[mul_inv_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (by omega))];exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (by omega))).symm]
    . rw[_a4 (cmc _ _ _ p) p,_bJ,qb p qa,show (p:Q3)^p=p*(p:Q3)^(p-1) by rw[←pow_succ',Nat.sub_add_cancel qa]];linear_combination -(M:Q3)*(p:Q3)^(p-1)*coeff (p-1) o*h1
  . intro d hd;by_contra hge;exact Function.mem_support.mp hd (by rw[cp1 (cmc _ _ _ p) (by simp at hge;omega),smul_zero])) ![a2,a4,a6]
 simp[fZ,wZ,←coeff_map,mbM,oM] at hR;rw[sum_eq_single 1,Nat.div_one,Nat.sub_self,c0a,cOm,Yh,Yo,zero_pow (by have:=hp.two_le;omega),Yf,Yg,Yl] at hR
 . exact (_aO hp (by rw[hp.dvd_factorial];omega)).mul_left_cancel hR
 . intro d hd hne;rw[mem_Ico] at hd;rw[_ay (m:=p) (λ k hk=>if h0:k=0 then by rw[h0,c0a];exact cmc _ _ _ p else _ah hp a2 a4 a6 (Nat.not_dvd_of_pos_of_lt (by omega) hk)) d p (by have:2<=d:=(by omega);nlinarith),Yf]
 . exact λ h=>absurd (mem_Ico.mpr ⟨le_rfl,hp.one_lt⟩) h
end
end CubicFormalGroup
section SupersingularBp2
open scoped Polynomial
open Polynomial (coeff_X_add_C_pow coeff_expand finsetSum_coeff natDegree_mul_le C_ofNat C_eq_natCast add_comp mul_comp pow_comp X_comp evalRingHom eval₂RingHom mapRingHom)
open Nat (cast_mul cast_add cast_pow cast_sub mod_eq_of_lt factorial_succ)
open MvPolynomial (eval_eq' eval_map aeval ringHom_ext)
section
private lemma _cM {p : ℕ} (hp : p.Prime) (hp3 : 3≤ p) : 2*((p - 1) / 2)=p - 1:=by
 obtain ⟨t,ht⟩:=hp.odd_of_ne_two (by omega);omega
namespace B5
abbrev V (p:ℕ):=ZMod p
abbrev Y (p:ℕ):=ZMod (p^2)
abbrev ZX:=ℤ[X]
abbrev QX:=ℚ[X]
abbrev PV (p:ℕ):=(V p)[X]
abbrev PS:=ZW
abbrev J {R} [Semiring R]:=ZH (R:=R)
abbrev T {R} [Semiring R]:=ZG (R:=R)
abbrev lH:=_ed
abbrev hP:=_fj
abbrev mC {R} [Y2 R]:=_eO (R:=R)
abbrev oC {R} [Y2 R]:=_eS (R:=R)
abbrev iC (R) [Ring R]:=Int.castRingHom R
abbrev mE {R} [CommSemiring R]:=Zs (R:=R) (σ:=Fin 2)
abbrev mM {R S} [CommSemiring R] [CommSemiring S] (f:R→+*S):=Zv (σ:=Fin 2) f
lemma ap {α β} (f:α->β) {a b} (h:a=b):f a=f b:=Y3 f h
lemma sA {a b:ℕ} (h:b<=a):a-b+b=a:=Nat.sub_add_cancel h
lemma mD {n:ℕ} {q:ℕ×ℕ}:q∈HasAntidiagonal.antidiagonal n↔q.1+q.2=n:=HasAntidiagonal.mem_antidiagonal
lemma cS {R} [Ring R] (P Q:R[X]) (n:ℕ):(P-Q).coeff n=P.coeff n-Q.coeff n:=Polynomial.coeff_sub P Q n
lemma cM {R} [Semiring R] {a:R} {P:R[X]} {n:ℕ}:(J a*P).coeff n=a*P.coeff n:=Polynomial.coeff_C_mul P
lemma cD {R} [Semiring R] (P:R[X]) (n:ℕ):P.derivative.coeff n=P.coeff (n+1)*(n+1):=Polynomial.coeff_derivative P n
lemma cZ {R} [Semiring R] {P:R[X]} {n:ℕ} (h:P.natDegree<n):P.coeff n=0:=Zy h
lemma c0 {R} [Y2 R] {f:PS R} {m:ℕ} (h:∀ k,k < m->coeff k f=0) (d n:ℕ) (hn:n<d*m):coeff n (f^d)=0:=_ay h d n hn
lemma cA {R} [Semiring R] {f:PS R}:coeff 0 f=constantCoeff f:=coeff_zero_eq_constantCoeff_apply f
lemma c1 {R} [Y2 R] {f:PS R} (h:constantCoeff f=0) (d n:ℕ) (hn:n<d):coeff n (f^d)=0:=c0 (fun k (hk:k<1)=>by rw[show k=0 by omega,cA,h]) d n (by omega)
lemma mI {G} [GroupWithZero G] {a:G} (h:a≠0):a*a⁻¹=1:=mul_inv_cancel₀ h
lemma nD {p a:ℕ} (h1:0<a) (h2:a<p):¬p∣a:=Nat.not_dvd_of_pos_of_lt h1 h2
lemma n0 {K} [Field K] (p n:ℕ) [CharP K p] (h1:0<n) (h2:n<p):(n:K)≠0:=by rw[Ne,CharP.cast_eq_zero_iff K p];exact nD h1 h2
lemma n7 {K} [Field K] (p:ℕ) [CharP K p] (h:5<=p):(27:K)≠0:=by rw[show (27:K)=3^3 by norm_num];exact pow_ne_zero 3 (n0 p 3 (by omega) (by omega))
lemma cC {p:ℕ} [Fact p.Prime] {K} [Field K] (i:V p→+*K):CharP K p:=(RingHom.charP_iff_charP i p).mp inferInstance
lemma t2 (p:ℕ) [Fact p.Prime] (h:3<=p):2*((p-1)/2)=p-1:=_cM Fact.out h
lemma hW {p:ℕ} {K} [Field K] (i:V p→+*K) {e} (he:e∈(mM i (hP p)).support):2*e 0+3*e 1=(p-1)/2:=_aP p e (by rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at he;rw[MvPolynomial.mem_support_iff];exact mt (fun h=>by rw[h,Ya]) he)
lemma eD {p:ℕ} {K} [Field K] (i:V p→+*K) (A B:K):mE ![A,B] (mM i (hP p))=_e8 A B ((p-1)/2):=by rw[hP,_fj,eval_map,<-MvPolynomial.coe_eval₂Hom,_dw];simp
def Hh (p v:ℕ):V p:=∑ r∈Icc 1 v,(r:V p)⁻¹
def Fb (p u v:ℕ):ℕ:=(∏ j∈range u,∏ r∈Icc 1 (p-1),(j*p+r))*∏ r∈Icc 1 v,(u*p+r)
lemma rI (n:ℕ):∏ r∈Icc 1 n,r=n.factorial:=by induction n with | zero=>simp | succ n ih=>rw[prod_Icc_succ_top (by omega),ih,factorial_succ,Yk]
lemma fE (p:ℕ) (hp:0<p) (u:ℕ):∀ v<p,(u*p+v).factorial=u.factorial*p^u*Fb p u v:=by
 induction u with | zero=>intro v _;simp[Fb,rI] | succ u ih =>
  intro v hv;induction v with
  | zero=>have h1:(u+1)*p=u*p+(p-1)+1:=(by rw[add_mul,Yi];omega);change ((u+1)*p+0).factorial=_;rw[Yl,h1,factorial_succ,ih (p-1) (by omega),<-h1];simp[Fb,prod_range_succ,factorial_succ,Yn];ring
  | succ v ihv=>rw[Nat.add_succ,factorial_succ,ihv (by omega)];simp only[Fb,prod_Icc_succ_top (by omega:1<=v+1)];ring
lemma cR {R} [Semiring R] (n:ℕ) (f:ℕ->R) (r:ℕ):(∑ k∈range (n+1),J (f k)*T^k).coeff r=if r<=n then f r else 0:=by simp[finsetSum_coeff]
lemma cX {R} [CommSemiring R] (P:R[X]) (k:ℕ):(T*P.derivative).coeff k=k*P.coeff k:=by cases k with | zero=>simp | succ k=>simp[cD];ring
def b1 (p:ℕ):PV p:=∑ k∈range ((p-1)/2+1),J (Hh p ((p-1)/2-k)*(((p-1)/2).choose k:V p)^2)*T^k
def bL (p:ℕ):PV p:=∑ k∈range ((p-1)/2+1),J ((Hh p k-Hh p ((p-1)/2-k))*(((p-1)/2).choose k:V p)^2)*T^k
def pf {p:ℕ} (P:PV p):PV p:=T*(1-T)*P.derivative.derivative+(1-2*T)*P.derivative-J (4⁻¹:V p)*P
def qL (p:ℕ):PV p:=let m:=(p-1)/2;(lH p).comp (T^p)*(J (2*(m:V p)*Hh p m)*lH p-J (2*(m:V p))*b1 p)-2*(T*(lH p).derivative)^p*bL p
def hz (p:ℕ):ZX:=∑ j∈range ((p-1)/2+1),J ((((p-1)/2).choose j:ℤ)^2)*T^j
def sC (p:ℕ):Finset ℕ:=(Icc 1 (p^2)).filter (¬p∣·)
lemma p0 {p:ℕ}:(p:Y p)*p=0:=by rw[<-sq,<-cast_pow,ZMod.natCast_self]
lemma cO (n:ℕ):coeff (2*n) (oC (-(T+1):ZX) T 0)=(-1:ZX)^n*∑ k∈range (n+1),J ((n.choose k:ℤ)^2)*T^k:=by
 rw[_b6];dsimp[_eu]
 rw[show T^3+J (-(T+1):ZX)*T^2+J T*T+J 0=T*((T+J (-1))*(T+J (-T))) by simp;ring,mul_pow,mul_pow,show 2*n=n+n by omega,Polynomial.coeff_X_pow_mul,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
 refine sum_congr rfl fun k hk=>?_;rw[mem_range] at hk;rw[coeff_X_add_C_pow,coeff_X_add_C_pow,show n-(n-k)=k by omega,Nat.choose_symm (by omega),show (-T:ZX)^k=(-1)^k*T^k by rw[<-mul_pow,neg_one_mul],Y7,Ye]
 have h:(-1:ZX)^(n-k)*(-1)^k=(-1)^n:=(by rw[<-pow_add,sA (by omega)]);linear_combination (n.choose k:ZX)^2*T^k*h
lemma cE {S} [Y2 S] {p:ℕ} (hp:0<p) (P Q:S[X]) (hQ:∀ k,p<=k->Q.coeff k=0) (a b:ℕ) (hb:b<p):(P.comp (T^p)*Q).coeff (a*p+b)=P.coeff a*Q.coeff b:=by
 rw[<-Polynomial.expand_eq_comp_X_pow,Polynomial.coeff_mul,sum_eq_single (a*p,b)]
 . rw[coeff_expand hp,if_pos ⟨a,Yk a p⟩,Nat.mul_div_cancel a hp]
 . intro q hq hn;have qa:=mD.mp hq;exact (le_or_gt p q.2).elim (fun h=>by rw[hQ q.2 h,Yf]) fun h=>by
    rw[coeff_expand hp];split_ifs with hd
    . obtain ⟨t,ht⟩:=hd;have:(p*t+q.2)%p=(a*p+b)%p:=(by rw[<-ht,qa]);rw[Nat.mul_add_mod,Nat.mul_add_mod_self_right,mod_eq_of_lt h,mod_eq_of_lt hb] at this;exact absurd (Prod.ext (by omega) this) hn
    . rw[Yg]
 . exact fun h=>absurd (mD.mpr rfl) h
lemma pS {R} [Y2 R] {p:ℕ} (hp:p.Prime) {x y:R} (j:ℕ) (hxy:∃ u,x-y=p*u):(p:R)^2∣x^(j*p)-y^(j*p):=by
 have h1:(p:R)^2∣x^p-y^p:=by
  obtain ⟨u,hu⟩:=hxy;rw[eq_add_of_sub_eq' hu,add_pow,sum_range_succ];simp only[Nat.sub_self,Yp,Yh,Nat.choose_self,Nat.cast_one,add_sub_cancel_right];refine dvd_sum fun k hk=>?_;rw[mem_range] at hk
  rcases eq_or_ne k (p-1) with rfl|h1
  . rw[show p-(p-1)=1 by have:=hp.pos;omega,Yo,Nat.choose_symm_of_eq_add (sA hp.pos).symm,Nat.choose_one_right];exact ⟨y^(p-1)*u,by ring⟩
  . rw[mul_pow,show (p:R)^(p-k)=(p:R)^2*(p:R)^(p-k-2) by rw[<-pow_add,Nat.add_sub_of_le (by omega)]];exact ⟨y^k*(p:R)^(p-k-2)*u^(p-k)*p.choose k,by ring⟩
 simpa[<-pow_mul,Yk p j] using h1.trans (sub_dvd_pow_sub_pow (x^p) (y^p) j)
lemma dP (p:ℕ) (P:ZX) (h:P.map (iC (V p))=0):∃ Q:ZX,P=p*Q:=by
 refine ⟨∑ j∈P.support,J (P.coeff j/p)*T^j,?_⟩;ext k;rw[<-C_eq_natCast p,cM,finsetSum_coeff];dsimp[J,T];simp only[Zz];rw[sum_ite_eq];split_ifs with hk
 . exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using ap (·.coeff k) h))).symm
 . rw[Yf];exact Polynomial.notMem_support_iff.mp hk
section
variable {p:ℕ} [Fact p.Prime]
def O (a:V p):Y p:=p*a.val
lemma m0:O (p:=p) 0=0:=by simp[O]
lemma mN (n:ℕ):(p:Y p)*n=O (n:V p):=by
 dsimp[O];conv_lhs=>rw[<-Nat.div_add_mod n p]
 rw[cast_add,cast_mul,mul_add,<-Yj,p0,Yg,Ym,ZMod.val_natCast]
lemma mA (a b:V p):O (a+b)=O a+O b:=by rw[show O (a+b)=O ((a.val+b.val:ℕ):V p) by simp,<-mN,cast_add,mul_add,mN,mN];simp
lemma nM (n:ℕ) (a:V p):(n:Y p)*O a=O ((n:V p)*a):=by dsimp[O];rw[mul_left_comm,<-cast_mul,mN];simp[O]
lemma m1 (a b:V p):(1+O a)*(1+O b)=1+O (a+b):=by have h:O a*O b=0:=(by dsimp[O];linear_combination (a.val*b.val:Y p)*p0 (p:=p));rw[mA];linear_combination h
lemma rP (c:ℕ) (S:Finset ℕ) (hS:∀ r∈S,¬p∣r):∏ r∈S,((c*p+r:ℕ):Y p)=(∏ r∈S,(r:Y p))*(1+O ((c:V p)*∑ r∈S,(r:V p)⁻¹)):=by
 induction S using Finset.induction_on with | empty=>simp[O] | insert a s ha ih =>
  have hf:((c*p+a:ℕ):Y p)=(a:Y p)*(1+O ((c:V p)*(a:V p)⁻¹)):=(by rw[mul_add,Yh,nM,mul_left_comm,mI (mt (ZMod.natCast_eq_zero_iff a p).mp (hS a (mem_insert_self a s))),Yh,cast_add,cast_mul,Yk (c:Y p),mN,add_comm])
  rw[prod_insert ha,prod_insert ha,sum_insert ha,hf,ih fun r hr=>hS r (mem_insert_of_mem hr)];have h1:=m1 ((c:V p)*(a:V p)⁻¹) ((c:V p)*∑ x∈s,(x:V p)⁻¹);rw[<-mul_add] at h1;linear_combination (a:Y p)*(∏ x∈s,(x:Y p))*h1
lemma f2 (hp3:3<=p) (u v:ℕ) (hv:v<p):((Fb p u v:ℕ):Y p)=((p-1).factorial:Y p)^u*(v.factorial:Y p)*(1+O ((u:V p)*Hh p v)):=by
 have h0:Hh p (p-1)=0:=(by have h:Hh p (p-1)=-Hh p (p-1):=(by dsimp[Hh];rw[<-sum_neg_distrib];exact sum_bij (fun r _=>p-r) (fun r h=>by simp at h⊢;omega) (fun _ h1 _ h2 e=>by simp at h1 h2;omega) (fun r h=>⟨p-r,by simp at h⊢;omega,by simp at h;omega⟩) (fun r h=>by simp at h;rw[<-inv_neg,<-zero_sub,<-ZMod.natCast_self (n:=p),<-cast_sub (by omega)];congr 2;omega));exact (mul_eq_zero.mp (show (2:V p)*Hh p (p-1)=0 by linear_combination h)).resolve_left (n0 p 2 (by omega) (by omega)))
 dsimp[Fb];rw[cast_mul,Nat.cast_prod,Nat.cast_prod,prod_congr rfl fun j _=>show ((∏ r∈Icc 1 (p-1),(j*p+r):ℕ):Y p)=(p-1).factorial by rw[Nat.cast_prod,rP j _ fun r h=>by simp at h;exact nD (by omega) (by omega)];change _*(1+O ((j:V p)*Hh p (p-1)))=_;rw[h0,Yf,m0,Yl,Yh,<-Nat.cast_prod,rI],prod_const,card_range,rP u _ fun r h=>by simp at h;exact nD (by omega) (by omega),<-Nat.cast_prod,rI,Yj];rfl
lemma wr (hp5:5<=p):2*T*(1-T)*(lH p*(bL p).derivative-(lH p).derivative*bL p)-(1-T)*(lH p)^2=T^p-1:=by
 have hp:p.Prime:=Fact.out;set m:=(p-1)/2;have qa:=t2 p (by omega);set H:=lH p;set B:=bL p;set z:=H*B.derivative-H.derivative*B;set W:=T*(1-T)*z;set D:=2*W-(1-T)*H^2
 have pB:2*pf B=2*(1-T)*H.derivative-H:=by
  have hm:(2:V p)*m=-1:=(by have h:((2*m+1:ℕ):V p)=0:=(by rw[qa,sA hp.pos,ZMod.natCast_self]);push_cast at h;linear_combination h)
  ext k;have h4:(4:V p)≠0:=n0 p 4 (by omega) (by omega);have hi:((m:V p)-k)^2=(k:V p)^2+k+4⁻¹:=mul_left_cancel₀ h4 (by linear_combination (2*(m:V p)-1-4*k)*hm-mI h4);set d:=B.derivative
  have h2:(T^2*d.derivative).coeff k=(k:V p)*(k-1)*B.coeff k:=(by cases k with | zero=>simp | succ k=>cases k with | zero=>simp[Polynomial.coeff_X_pow_mul'] | succ k=>simp[Polynomial.coeff_X_pow_mul',cD,d];ring)
  have fp:(pf B).coeff k=((k+1:ℕ):V p)^2*B.coeff (k+1)-((m:V p)-k)^2*B.coeff k:=(by rw[show pf B=T*d.derivative-T^2*d.derivative+d-J 2*(T*d)-J 4⁻¹*B by dsimp[pf,d];rw[C_ofNat];ring,cS,cS,Polynomial.coeff_add,cS,cX d,cD,h2,cM,cX B,cM,hi];push_cast;ring)
  rw[show 2*(1-T)*H.derivative-H=J 2*H.derivative-J 2*(T*H.derivative)-H by rw[C_ofNat];ring,<-C_ofNat 2,cM,fp];dsimp[B,H,bL];rw[cS,cS,cM,cM,cD,cX,cR,cR,_bX,_bX];simp only[show (p-1)/2=m from rfl]
  by_cases hk:k < m
  . simp only[show k+1<=m by omega,show k<=m by omega,↓reduceIte]
    set u:=((k+1:ℕ):V p);set v:=(m:V p)-k;set X:=(m.choose (k+1):V p)^2;set Z:=(m.choose k:V p)^2;have ha:((m-k:ℕ):V p)=v:=cast_sub (by omega);have he:u=(k:V p)+1:=(by simp[u])
    have hc:u*m.choose (k+1)=v*m.choose k:=(by rw[he];have:=ap (Nat.cast:ℕ->V p) (Nat.choose_succ_right_eq m k);simp[ha] at this;linear_combination this)
    have hs:u^2*X=v^2*Z:=(by dsimp[X,Z];linear_combination (u*m.choose (k+1)+v*m.choose k)*hc)
    have h1:Hh p (k+1)=Hh p k+u⁻¹:=(by rw[Hh,Hh,sum_Icc_succ_top (by omega)]);have qb:Hh p (m-k)=Hh p (m-(k+1))+v⁻¹:=(by rw[Hh,Hh,show m-k=m-(k+1)+1 by omega,sum_Icc_succ_top (by omega),show m-(k+1)+1=m-k by omega,ha])
    rw[h1,qb];linear_combination 2*(Hh p k-Hh p (m-(k+1)))*hs+2*u*X*mI (n0 p (k+1) (by omega) (by omega):u≠0)+2*v*Z*mI (show v≠0 by rw[<-ha];exact n0 p (m-k) (by omega) (by omega))+Z*hm+2*X*he
  . rcases eq_or_ne k m with rfl|hke
    . simp only[show ¬m+1<=m by omega,le_rfl,↓reduceIte,sub_self];linear_combination (m.choose m:V p)^2*hm
    . simp[show ¬k+1<=m by omega,show ¬k<=m by omega]
 have d0:D.derivative=0:=(by have qe:W.derivative=H*pf B-B*pf H:=(by simp[W,z,pf];ring);dsimp[D];rw[Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_ofNat,Yg,Ym,qe,show pf H=0 from _cJ hp hp5,Yf,sub_zero,show 2*(H*pf B)=H*(2*pf B) by ring,pB,Polynomial.derivative_mul,Polynomial.derivative_pow];simp[H,C_ofNat];ring)
 have db:B.natDegree<=m:=Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk=>by dsimp[B,bL];rw[cR,if_neg (by omega)]
 have dh:H.natDegree=m:=_bi p hp
 have hT:∀ P Q:PV p,P.natDegree<=m->Q.natDegree<=m->(P*Q.derivative).coeff (2*m-1)=m*P.coeff m*Q.coeff m:=fun P Q hP hQ=>by rw[Polynomial.coeff_mul,sum_eq_single (m,m-1) (fun q hq hn=>by have qf:=mD.mp hq;exact (lt_or_ge m q.1).elim (fun h=>by rw[cZ (by omega),Yg]) fun h=>by rw[cD,cZ (P:=Q) (by by_contra;exact hn (Prod.ext (by omega) (by omega))),Yg,Yf]) (fun h=>absurd (mD.mpr (by omega)) h),cD,sA (by omega),cast_sub (by omega)];simp;ring
 have dz:z.natDegree<=2*m-2:=Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk=>(eq_or_ne k (2*m-1)).elim (fun he=>by subst he;rw[cS,Yk H.derivative B,hT H B dh.le db,hT B H db dh.le];ring) fun he=>by have:=natDegree_mul_le (p:=H) (q:=B.derivative);have:=natDegree_mul_le (p:=H.derivative) (q:=B);have:=Polynomial.natDegree_derivative_le B;have:=Polynomial.natDegree_derivative_le H;rw[cS,cZ (by omega),cZ (by omega),sub_zero]
 have dw:W.natDegree<p:=natDegree_mul_le.trans_lt (by have:(T*(1-T):PV p).natDegree<=2:=(by dsimp[T];compute_degree!);omega)
 have d2:(H^2).natDegree=2*m:=(by rw[ZB,dh]);have dx:=(ap (T*H^2).coeff (by omega:p=2*m+1)).trans (Polynomial.coeff_X_mul _ _)
 have dt:((1-T)*H^2).coeff p=-1:=(by rw[sub_mul,Yi,cS,cZ (by omega),zero_sub,dx,<-d2,<-Polynomial.leadingCoeff,((_cg p hp).pow 2).leadingCoeff])
 have dg:((1-T)*H^2).natDegree<=p:=natDegree_mul_le.trans (by have:(1-T:PV p).natDegree<=1:=(by dsimp[T];compute_degree!);omega)
 rw[show 2*T*(1-T)*z-(1-T)*H^2=D by dsimp[D,W];ring];ext k;conv_rhs=>rw[cS,Polynomial.coeff_X_pow,Polynomial.coeff_one]
 rcases eq_or_ne k 0 with rfl|h0
 . simp[D,W,Polynomial.coeff_zero_eq_eval_zero,H,_bh,hp.ne_zero.symm]
 . rcases eq_or_ne k p with rfl|hkp
   . simp[D,hp.ne_zero,<-C_ofNat 2,cZ dw,dt]
   . rw[if_neg hkp,if_neg h0,sub_zero];exact (lt_or_ge k p).elim (fun hl=>by have hd:=ap (·.coeff (k-1)) d0;rw[cD,sA (by omega),cast_sub (by omega),Nat.cast_one,sub_add_cancel,Polynomial.coeff_zero] at hd;exact (mul_eq_zero.mp (by simpa[Yk] using hd)).resolve_left (n0 p k (by omega) hl)) fun hl=>by simp[D,<-C_ofNat 2,cZ (show W.natDegree<k by omega),cZ (show ((1-T)*H^2).natDegree<k by omega)]
lemma pP (P:PV p):P^p=P.comp (T^p):=by rw[<-Polynomial.expand_eq_comp_X_pow,<-Polynomial.map_frobenius_expand (p:=p) P,show frobenius (V p) p=RingHom.id _ from RingHom.ext fun x=>by rw[frobenius_def,ZMod.pow_card];rfl,Polynomial.map_id]
lemma oD (hp5:5<=p) (k:ℕ):(((coeff (p^2-1) (oC (-(T+1):ZX) T 0)-hz p*(hz p).comp (T^p)).coeff k:ℤ):Y p)=O ((qL p).coeff k):=by
 have hp:p.Prime:=Fact.out;set m:=(p-1)/2;have h2m:=t2 p (by omega);have qa:3<=p:=(by omega)
 have qb:p^2-1=2*(m*p+m):=(by have:2*m+1=p:=(by omega);zify[show 1<=p^2 by nlinarith];nlinarith)
 have qe:Even (m*p+m):=(by obtain ⟨t,ht⟩:=hp.odd_of_ne_two (by omega);exact ⟨m*(t+1),by rw[ht];ring⟩)
 set dH:=T*(lH p).derivative;have hH:∀ r,(hz p).coeff r=if r<=m then (m.choose r:ℤ)^2 else 0:=cR m _
 set a:=k/p;set b:=k%p;have hk:k=a*p+b:=(by rw[Yk];exact (Nat.div_add_mod k p).symm);have hb:b<p:=Nat.mod_lt k hp.pos
 rw[hk,cS,qb,cO,qe.neg_one_pow,Yi,cR,Yk (hz p),cE hp.pos (hz p) (hz p) (fun r hr=>by rw[hH,if_neg (by omega)]) a b hb,hH,hH]
 dsimp[qL];rw[pP dH,show 2*dH.comp (T^p)=(2*dH).comp (T^p) by simp[mul_comp,Polynomial.ofNat_comp],cS,cE hp.pos (lH p) _ (fun r hr=>by rw[cS,cM,cM,_bX,b1,cR,if_neg (by omega),if_neg (by omega)];simp) a b hb,cE hp.pos _ (bL p) (fun r hr=>by dsimp[bL];rw[cR,if_neg (by omega)]) a b hb,<-C_ofNat 2,cM,cX,cS,cM,cM]
 dsimp[bL,b1];rw[_bX,_bX,cR,cR];simp only[show (p-1)/2=m from rfl]
 by_cases ha:a<=m
 . by_cases hbm:b<=m
   . simp only[ha,hbm,show a*p+b<=m*p+m by nlinarith,↓reduceIte];push_cast
     set C:=(m*p+m).choose (a*p+b);set x:=m.choose a;set y:=m.choose b;let cm:=@Nat.choose_mul_factorial_mul_factorial
     have hn:C*Fb p a b*Fb p (m-a) (m-b)=x*Fb p m m:=Nat.mul_left_cancel (n:=a.factorial*(m-a).factorial*p^m) (by have:=hp.pos;positivity) (by have h1:=cm (show a*p+b<=m*p+m by nlinarith);rw[show m*p+m-(a*p+b)=(m-a)*p+(m-b) by rw[Nat.sub_mul];have:=Nat.mul_le_mul_right p ha;omega,fE p hp.pos m m (by omega),fE p hp.pos a b (by omega),fE p hp.pos (m-a) (m-b) (by omega)] at h1;have hw:p^a*p^(m-a)=p^m:=(by rw[<-pow_add,Nat.add_sub_cancel' ha]);rw[show a.factorial*(m-a).factorial*p^m*(C*Fb p a b*Fb p (m-a) (m-b))=C*(a.factorial*p^a*Fb p a b)*((m-a).factorial*p^(m-a)*Fb p (m-a) (m-b)) by rw[<-hw];ring,h1,<-cm ha];ring)
     have hc:=ap (Nat.cast:ℕ->Y p) hn;simp only[cast_mul,f2 qa a b (by omega),f2 qa (m-a) (m-b) (by omega),f2 qa m m (by omega)] at hc
     set W:=((p-1).factorial:Y p);set r:=(b.factorial:Y p);set s:=((m-b).factorial:Y p);have hu:∀ j<p,Yq ((j.factorial:ℕ):Y p):=fun j hj=>by rw[ZMod.isUnit_iff_coprime];exact (hp.coprime_iff_not_dvd.mpr (by rw[hp.dvd_factorial];omega)).symm.pow_right 2
     set e:=(a:V p)*Hh p b+((m-a:ℕ):V p)*Hh p (m-b);set d:=(m:V p)*Hh p m-e
     have h1:(C:Y p)*(1+O e)=(x:Y p)*y*(1+O ((m:V p)*Hh p m)):=(((hu (p-1) (by omega)).pow m).mul (hu b (by omega))|>.mul (hu (m-b) (by omega))).mul_left_cancel (by have qf:W^a*W^(m-a)=W^m:=(by rw[<-pow_add,Nat.add_sub_cancel' ha]);have qg:(m.factorial:Y p)=(y:Y p)*r*s:=(by simpa[cast_mul] using ap (Nat.cast:ℕ->Y p) (cm hbm).symm);linear_combination hc+(x:Y p)*W^m*(1+O ((m:V p)*Hh p m))*qg-(C:Y p)*r*s*(1+O e)*qf-(C:Y p)*W^a*r*W^(m-a)*s*m1 ((a:V p)*Hh p b) (((m-a:ℕ):V p)*Hh p (m-b)))
     have hl:=ap (·*(1+O (-e))) h1;rw[Yj,Yj,m1,m1,add_neg_cancel,m0,Yl,Yh,<-sub_eq_add_neg] at hl
     rw[hl,mul_pow,show (1+O d)^2=1+O (2*d) by rw[sq,m1,two_mul],mul_add,Yh,mul_pow,add_sub_cancel_left,<-cast_pow,<-cast_pow,<-cast_mul,nM];congr 1;push_cast;dsimp[d,e];rw[cast_sub ha];ring
   . simp only[ha,hbm,↓reduceIte,Yf,sub_zero,m0];split_ifs with hle
     . have h:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=m*p+m) (k:=a*p+b) (p:=p);rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,mod_eq_of_lt (by omega),mod_eq_of_lt hb,Nat.choose_eq_zero_of_lt (show m<b by omega),Yg] at h;obtain ⟨t,ht⟩:=Nat.dvd_of_mod_eq_zero h;push_cast;rw[ht,cast_mul,mul_pow,sq (p:Y p),p0,Yg]
     . simp
 . simp[ha,show ¬a*p+b<=m*p+m by have:m+1<=a:=(by omega);have:m<p:=(by omega);nlinarith,m0]
lemma bP (hp5:5<=p) {K} [Field K] (i:V p→+*K) {l:K} (hH:((lH p).map i).eval l=0):eval₂RingHom (iC K) l (coeff (p-1) (oC (-(T+1):ZX) T 0))=0/\coeff p (mC (-(l+1)) l 0 p)=0:=by
 have hp:p.Prime:=Fact.out;have:=cC i;let eZ:=eval₂RingHom (iC K) l
 have h1:eZ (coeff (p-1) (oC (-(T+1):ZX) T 0))=0:=(by rw[<-t2 p (by omega),cO,Y5,Yc,show ∑ k∈range ((p-1)/2+1),eZ (J ((((p-1)/2).choose k:ℤ)^2)*T^k)=((lH p).map i).eval l by dsimp[lH,_ed];rw[Polynomial.map_sum,Polynomial.eval_finsetSum];exact sum_congr rfl fun k _=>by simp[eZ,Polynomial.eval₂_pow,Polynomial.eval₂_natCast],hH,Yf])
 refine ⟨h1,?_⟩;rw[_aC hp];rw[<-coeff_map,_dR] at h1;simpa[eZ] using h1
end
lemma lZ {p:ℕ} (hp:p.Prime) (hp5:5<=p):
  let S:=sC p;let M:=∏ d∈S,d;let a:=-(T+1:ZX);let f:=mC a T 0 p;let w:=oC a T 0
  (p:ZX)*∑ d∈S,((M/d:ℕ):ZX)*coeff (d-1) w*coeff (p^2) (f^d)+∑ j∈Ico 1 p,((M/j:ℕ):ZX)*coeff (j*p-1) w*coeff (p^2) (f^(j*p))+(M:ZX)*p^(p^2-1)*coeff (p^2-1) w=(M:ZX)*coeff (p^2-1) w:=by
 dsimp only;let i:=mapRingHom (iC ℚ);apply Polynomial.map_injective (iC ℚ) Int.cast_injective;change i _=i _
 have hx:i T=T:=(by simp[i]);have h2:i (-(T+1))=-(T+1):=(by simp[i]);simp only[Y6,Y5,Y7,Ye,Yc,<-coeff_map,_dN,_dR,hx,h2,Ya]
 set S:=sC p;set M:=∏ d∈S,d;set a:=-(T+1:QX);set f:=mC a T 0 p;set w:=oC a T 0;set W:=coeff (p^2-1) w;set P:=(p:QX);set Q:=(M:QX);set c:=coeff (p^2) (R:=QX);let q:=Y1 ℚ QX;set r:=q (p:ℚ)⁻¹;set g:=_fC a T 0
 have L:∀ d,0<d->coeff d g=q (d:ℚ)⁻¹*coeff (d-1) w:=fun d hd=>by conv_lhs=>rw[<-sA hd,_bY,sA hd]
 have p1:P*r=1:=(by rw[show P=q p by simp[P,q],<-Y5,mI (Nat.cast_ne_zero.mpr hp.ne_zero),Yb])
 have D:∀ d∈S,Q*q (d:ℚ)⁻¹=(M/d:ℕ):=fun d hd=>by rw[show Q=q M by simp[Q,q],<-Y5,show (M:ℚ)*(d:ℚ)⁻¹=(M/d:ℕ) by rw[mul_inv_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (by have:=(mem_Icc.mp (mem_filter.mp hd).1).1;omega))];exact_mod_cast (Nat.div_mul_cancel (dvd_prod_of_mem _ hd)).symm,Ye]
 have hl:=ap c (_aQ a T 0 p)
 rw[<-Ye C p,coeff_C_mul,L (p^2) (by positivity),coeff_subst' (_ce a T 0 p),finsum_eq_sum_of_support_subset _ (s:=Icc 1 (p^2)) fun d hd=>by rw[Function.mem_support] at hd;rw[mem_coe,mem_Icc];exact (eq_or_ne d 0).elim (fun h=>absurd (by rw[h,cA,_bq,zero_smul]) hd) fun h=>⟨by omega,by by_contra hg;exact hd (by rw[c1 (_aV _ _ _ p) d (p^2) (by omega),smul_zero])⟩] at hl
 simp only[smul_eq_mul] at hl;let t d:=P*Q*(coeff d g*c (f^d));have hm:=ap (P*Q*·) hl;rw[mul_sum] at hm;change ∑ d∈Icc 1 (p^2),t d=P*Q*(P*(q ((p^2:ℕ):ℚ)⁻¹*W)) at hm
 have i2:q ((p^2:ℕ):ℚ)⁻¹=r*r:=(by rw[<-Y5,cast_pow,sq,mul_inv])
 rw[i2,show P*Q*(P*(r*r*W))=Q*W by linear_combination Q*W*(P*r+1)*p1,<-Finset.sum_filter_add_sum_filter_not (Icc 1 (p^2)) (p∣·) t,add_comm,show (Icc 1 (p^2)).filter (p∣·)=(Icc 1 p).image (·*p) by ext x;simp;exact ⟨fun ⟨⟨a,b⟩,j,h⟩=>⟨j,⟨by nlinarith,by nlinarith⟩,by linarith⟩,fun ⟨j,⟨a,b⟩,h⟩=>⟨⟨by nlinarith,by nlinarith⟩,j,by linarith⟩⟩,sum_image fun _ _ _ _ h=>Nat.mul_right_cancel hp.pos h,show Icc 1 p=insert p (Ico 1 p) by ext x;simp;omega,sum_insert (by simp),add_comm (t (p*p)),<-add_assoc] at hm
 change _=Q*W;rw[<-hm];refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
 . rw[mul_sum];refine sum_congr rfl fun d hd=>?_;dsimp[t];rw[L d (mem_Icc.mp (mem_filter.mp hd).1).1];linear_combination -P*coeff (d-1) w*c (f^d)*D d hd
 . refine sum_congr rfl fun j hj=>?_;rw[mem_Ico] at hj;dsimp[t];rw[L (j*p) (by nlinarith),show q ((j*p:ℕ):ℚ)⁻¹=q (j:ℚ)⁻¹*r by rw[<-Y5,cast_mul,mul_inv]];linear_combination -coeff (j*p-1) w*c (f^(j*p))*(Q*q (j:ℚ)⁻¹*p1+D j (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by nlinarith⟩,nD (by omega) hj.2⟩))
 . dsimp[t];rw[<-sq,L (p^2) (by positivity),i2,_a4 (_aV _ _ _ p),_bJ,show P^(p^2)=P*P^(p^2-1) by rw[<-pow_succ',sA (by nlinarith)]];linear_combination -Q*W*P^(p^2-1)*(P*r+1)*p1
lemma hS {p:ℕ} {K} [Field K] (i:V p→+*K) (u A B:K):mE ![u^2*A,u^3*B] (mM i (hP p))=u^((p-1)/2)*mE ![A,B] (mM i (hP p)):=by rw[eval_eq',eval_eq',mul_sum];refine sum_congr rfl fun e he=>?_;rw[Fin.prod_univ_two,Fin.prod_univ_two];simp only[Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,<-pow_mul];rw[mul_mul_mul_comm,<-pow_add,hW i he];ring
lemma aS {F} [Y2 F] [Yr F] {e u l i j:F} (h1:3*e=-(1+l)*u^2) (h3n:(3:F)≠0) (h27n:(27:F)≠0) (h3:3*i=1) (h27:27*j=1):let c:=(l+1)*i;e*(e+u^2)+e*(e+l*u^2)+(e+u^2)*(e+l*u^2)=u^4*(-(l^2-l+1)*i)/\-(e*(e+u^2)*(e+l*u^2))=u^6*((l+1)*(1-2*l)*(l-2)*j)/\l+2*-(l+1)*c+3*c^2=-(l^2-l+1)*i/\0+l*c+-(l+1)*c^2+c^3=(l+1)*(1-2*l)*(l-2)*j:=
 ⟨mul_left_cancel₀ h3n (by linear_combination (3*e+(1+l)*u^2)*h1+u^4*(l^2-l+1)*h3),mul_left_cancel₀ h27n (by linear_combination (-9*e^2-6*(1+l)*u^2*e+(2*l^2-5*l+2)*u^4)*h1-u^6*(l+1)*(1-2*l)*(l-2)*h27),mul_left_cancel₀ h3n (by linear_combination (-2*(l+1)^2+(l+1)^2*(3*i+1)+(l^2-l+1))*h3),mul_left_cancel₀ h27n (by linear_combination (9*l*(l+1)-3*(l+1)^3*(3*i+1)+(l+1)^3*(9*i^2+3*i+1))*h3-(l+1)*(1-2*l)*(l-2)*h27)⟩
end B5
open B5
lemma _aj {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) {K : Type*} [Field K] (ι : ZMod p →+* K) {lam : K} (hH : ZF lam ((_ed p).map ι)=0) : coeff (p^2) (_eO (-(lam+1)) lam 0 p)≠0:=by
 have hp:p.Prime:=Fact.out;have:=cC ι;set m:=(p-1)/2;set S:=sC p;set M:=∏ d∈S,d;set a:=-(T+1:ZX);set f:=mC a T 0 p;set w:=oC a T 0;set v:=coeff (p-1) w;set W:=coeff (p^2-1) w;set c:=coeff (p^2) (R:=ZX);set Q:=(M:ZX);set P:=(p:ZX);set H:=hz p;set G:=H.comp (T^p);set f':=mC (-(lam+1)) lam 0 p;set A:=∑ d∈S,((M/d:ℕ):ZX)*coeff (d-1) w*c (f^d);set B:=∑ j∈Ico 2 p,((M/j:ℕ):ZX)*coeff (j*p-1) w*c (f^(j*p));set g:PS ZX:=mk fun n=>if p∣n then coeff n f else 0;let R:=mapRingHom (iC (V p));let F:=mapRingHom (iC (Y p))
 have fM:∃ u,f-g=(p:PS ZX)*u:=by
  choose u hu using fun n=>dP p (coeff n (f-g)) (by
   rw[Y8,coeff_mk];split_ifs with h
   . simp
   . rw[sub_zero];change R (coeff n f)=0;rw[<-coeff_map,_dN];exact _ah hp _ _ _ h)
  exact ⟨mk u,by ext n;rw[<-Ye C p,coeff_C_mul,coeff_mk,hu]⟩
 have h0:∀ k,k<p->coeff k g=0:=fun k hk=>by rw[coeff_mk,ite_eq_right_iff];intro h;rw[Nat.eq_zero_of_dvd_of_lt h hk,cA];exact _aV _ _ _ p
 have z2:(p:(Y p)[X])^2=0:=(by rw[<-cast_pow,<-C_eq_natCast,ZMod.natCast_self,Ya])
 have s0:F B=0:=(by dsimp[B];rw[Yc];refine sum_eq_zero fun j hj=>?_;obtain ⟨q,hq⟩:=pS hp j fM;have hc:=ap c hq;rw[Y8,c0 h0 (j*p) (p^2) (by have:=hp.pos;rw[mem_Ico] at hj;nlinarith),sub_zero,<-Ye C p,<-Y7 C,coeff_C_mul] at hc;simp only[hc,Y5,Y7,Ye,z2,Yf,Yg])
 obtain ⟨u,u'⟩:∃ u:ZX,c (f^p)-v^p=P^2*u:=by
  obtain ⟨v1,hv1⟩:=pS hp 1 fM;rw[Yi] at hv1
  have he:∀ d,coeff (d*p) (g^d)=(coeff p g)^d:=fun d=>by induction d with | zero=>simp | succ d ih=>rw[Yn,coeff_mul,sum_eq_single (d*p,p) (fun q hq hn=>by have qa:=mD.mp hq;exact (lt_or_ge q.2 p).elim (fun h=>by rw[h0 q.2 h,Yf]) fun h=>by rw[c0 h0 d q.1 (by by_contra;exact hn (Prod.ext (by nlinarith) (by nlinarith))),Yg]) (fun h=>absurd (mD.mpr (by ring)) h),ih,Yn]
  have qb:=ap c hv1;rw[Y8,show c (g^p)=(coeff p f)^p by dsimp[c];rw[sq,he p,coeff_mk,if_pos dvd_rfl],<-Ye C p,<-Y7 C,coeff_C_mul] at qb
  obtain ⟨v2,hv2⟩:=pS hp 1 (dP p (coeff p f-v) (by change R (coeff p f-v)=0;rw[Y8,<-coeff_map,<-coeff_map,_dN,_dR,_aC hp,sub_self]));rw[Yi] at hv2;exact ⟨c v1+v2,by linear_combination qb+hv2⟩
 have h1:v=(-1:ZX)^m*H:=(by dsimp[v,w,a];rw[show p-1=2*m from (t2 p (by omega)).symm];exact cO m)
 obtain ⟨U,uZ⟩:=dP p (v^p-(-1:ZX)^m*G) (by rw[h1];dsimp[G];simp only[Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_one,Polynomial.map_comp,Polynomial.map_X];rw[mul_pow,<-pow_mul,Yk m p,pow_mul,(hp.odd_of_ne_two (by omega)).neg_one_pow,pP,sub_self])
 set L:=Q*v*U+A
 have sb:P*L+Q*v*(P^2*u)+B+Q*P^(p^2-1)*W=Q*(W-H*G):=(by have qe:v*((-1:ZX)^m*G)=H*G:=(by rw[h1,show (-1:ZX)^m*H*((-1:ZX)^m*G)=((-1:ZX)*(-1))^m*(H*G) by rw[mul_pow];ring];simp);have hZ:=lZ hp hp5;dsimp only at hZ;rw[sum_eq_sum_Ico_succ_bot hp.two_le,Nat.div_one,Yi] at hZ;dsimp[L];linear_combination hZ-Q*v*u'-Q*v*uZ-Q*qe)
 have md:R L=(M:PV p)*qL p:=by
  have qf:=ap F sb;have z1:(p:(Y p)[X])^(p^2-1)=0:=(by have:25<=p^2:=(by nlinarith);rw[<-Nat.add_sub_of_le (show 2<=p^2-1 by omega),pow_add,z2,Yg]);simp only[P,Q,Y6,Y5,Y7,Ye,z2,s0,z1,Yf,Yg,Yl] at qf
  ext k;have mi:ZO (O (p:=p)):=(by have :NeZero (p^2):=⟨pow_ne_zero 2 hp.ne_zero⟩;intro x y h;dsimp[O] at h;rw[<-cast_mul,<-cast_mul] at h;have x':=ap ZMod.val h;rw[ZMod.val_natCast,ZMod.val_natCast,mod_eq_of_lt (by have:=x.val_lt;nlinarith),mod_eq_of_lt (by have:=y.val_lt;nlinarith)] at x';exact ZMod.val_injective p (Nat.mul_left_cancel hp.pos x'))
  apply mi;have hk:=ap (·.coeff k) qf;simp only[<-C_eq_natCast,cM] at hk;rw[<-C_eq_natCast M,cM];change _=O ((M:V p)*(qL p).coeff k);rw[<-nM,<-oD (p:=p) hp5 k]
  have hL:(p:Y p)*(F L).coeff k=O ((R L).coeff k):=(by dsimp[R,F];rw[Polynomial.coeff_map,Polynomial.coeff_map];have ng:∀ x:V p,O (-x)=-O x:=fun x=>eq_neg_of_add_eq_zero_left (by rw[<-mA,neg_add_cancel,m0]);rcases Int.eq_nat_or_neg (L.coeff k) with ⟨n,h|h⟩ <;> rw[h] <;> simp[mul_neg,mN,ng])
  rw[<-hL,hk];congr 1;exact Polynomial.coeff_map (iC (Y p)) k
 let E:=(evalRingHom lam).comp (mapRingHom ι);let e:=eval₂RingHom (iC K) lam;have ev:e L=E ((M:PV p)*qL p):=(DFunLike.congr_fun (Polynomial.ringHom_ext (fun _=>by simp[E,R,e]) (by simp[E,R,e]):E.comp R=e) L).symm.trans (ap E md)
 have ⟨wl,bp⟩:=bP hp5 ι hH;change e v=0 at wl;have hv:=_aR hp _ _ _ bp;have fE:∀ d,e (c (f^d))=coeff (p^2) (f'^d):=fun d=>by dsimp[c];rw[<-coeff_map,Y7,_dN];simp[e,a,f']
 have sD:e A=M*coeff (p^2) f':=by
  dsimp[A];rw[Yc,sum_eq_single 1]
  . rw[Y5,Y5,Nat.div_one,Ye,fE 1,Yo,cA,_aW,Yb,Yh]
  . intro d hd h1;have:2<=d:=(by have:=(mem_Icc.mp (mem_filter.mp hd).1).1;omega);have:0<p^2:=(by positivity);rw[Y5,fE d,c0 hv d (p^2) (by nlinarith),Yf]
  . intro h;exact (h (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by nlinarith⟩,nD (by omega) hp.one_lt⟩)).elim
 simp only[L,Q,Y6,Y5,Ye,wl,Yf,Yg,Ym,sD] at ev
 have hq:((qL p).map ι).eval lam≠0:=by
  have qg:(((lH p).comp (T^p)).map ι).eval lam=0:=(by rw[<-pP,Polynomial.map_pow,Polynomial.eval_pow,hH,zero_pow hp.ne_zero])
  rw[show ((qL p).map ι).eval lam=-(2:K)*(lam*(((lH p).derivative).map ι).eval lam)^p*((bL p).map ι).eval lam by dsimp[qL];simp[qg]]
  have qi:=ap (fun X=>(X.map ι).eval lam) (wr (p:=p) hp5);simp[hH] at qi
  have h1:lam≠1:=fun h=>by subst h;rw[Polynomial.eval_map,<-Yb ι,Polynomial.eval₂_at_apply] at hH;exact _bu hp hp5 (ι.injective (by rw[hH,Ya]))
  have pr:lam*(((lH p).derivative).map ι).eval lam*((bL p).map ι).eval lam≠0:=fun h0=>pow_ne_zero p (sub_ne_zero.mpr h1) (by rw[sub_pow_char,one_pow,<-qi];linear_combination -2*(1-lam)*h0)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (n0 p 2 (by omega) (by omega))) (pow_ne_zero p fun h=>pr (by rw[h,Yg]))) (fun h=>pr (by rw[h,Yf]))
 intro h0;rw[h0,Yf] at ev;exact mul_ne_zero (fun h=>by obtain ⟨d,hd,hpd⟩:=(Prime.dvd_finsetProd_iff hp.prime _).mp ((CharP.cast_eq_zero_iff K p M).mp h);exact (mem_filter.mp hd).2 hpd) hq ev.symm
lemma _az {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) {K : Type*} [Field K] (ι : ZMod p →+* K) {A₀ B₀ : K} (hne : A₀≠0\/B₀≠0) (hH : Zs ![A₀,B₀] (Zv ι (_fj p))=0) : 4*A₀^3+27*B₀^2≠0:=by
 have hp:p.Prime:=Fact.out;have:=cC ι;have h2:(2:K)≠0:=n0 p 2 (by omega) (by omega);have h3:(3:K)≠0:=n0 p 3 (by omega) (by omega);intro hd;have a0:A₀≠0:=fun hA=>by subst hA;simp at hd;exact hne.elim (· rfl) (· (hd.resolve_left (n7 p hp5)))
 set u:=-3*B₀*(2*A₀)⁻¹;have ae:A₀=u^2*(-3):=(by dsimp[u];field_simp[h2,a0];linear_combination hd);have be:B₀=u^3*2:=(by dsimp[u];field_simp[h2,a0];linear_combination B₀*hd)
 rw[ae,be,hS ι u (-3) 2] at hH;have h1:=(mul_eq_zero.mp hH).resolve_left (pow_ne_zero _ fun h=>a0 (by rw[ae,h];ring));set m:=(p-1)/2;have hm:=t2 p (by omega)
 have hv:mE ![-3,2] (mM ι (hP p))=(3:K)^m:=(by rw[eD];dsimp[_e8];rw[hm];set P:K[X]:=T^3+J (-3:K)*T+J 2;have p3:P.natDegree<=3:=(by dsimp[P,J,T];compute_degree!);have hc:(T^(2*m)*(T+J (3:K))^m).coeff (2*m)=((T+J (3:K))^m).coeff 0:=(by simpa using Polynomial.coeff_X_pow_mul ((T+J (3:K))^m) (2*m) 0);rw[<-_b9 hp (P^m) (Polynomial.natDegree_pow_le.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_left m p3) (by omega))) 1,pow_comp,show P.comp (T+J (1:K))=T^2*(T+J (3:K)) by dsimp[P];simp[add_comp,pow_comp,mul_comp,X_comp,Polynomial.C_1,Polynomial.C_neg,Polynomial.C_ofNat];ring,mul_pow,<-pow_mul,<-hm,hc,Polynomial.coeff_zero_eq_eval_zero];simp)
 rw[hv] at h1;exact pow_ne_zero m h3 h1
lemma _aH {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) {Q : ZZ (Fin 2) (AlgebraicClosure (ZMod p))} (hQ_irr : Irreducible Q) (hQ_dvd : Q ∣ Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p)) : ∃ A₀ B₀ : AlgebraicClosure (ZMod p),(A₀≠0\/B₀≠0)/\Zs ![A₀,B₀] Q=0:=by
 let K:=AlgebraicClosure (V p);have qh:_dq (_eH Q) Q:=_bt (fun _ he=>hW _ he) (_b3 (p:=p) hp5).ne_zero hQ_dvd
 have hw:0<_eH Q:=by
  by_contra h0;have qc:Q=Zx (Q.coeff 0):=by
   ext e;rw[MvPolynomial.coeff_C];split_ifs with he0
   . subst he0;rfl
   . by_contra hn;have:=_c5.mp (by omega:_eH Q<=0) e (MvPolynomial.mem_support_iff.mpr hn);dsimp[wt] at this;exact he0 (by ext i;fin_cases i <;> simp <;> omega)
  exact hQ_irr.not_isUnit (qc▸(isUnit_iff_ne_zero.mpr fun h=>hQ_irr.ne_zero (by rw[qc,h,Ya])).map Zx)
 set g:K[X]:=aeval ![(1:K[X]),T] Q;have ev:∀ y:K,g.eval y=mE ![1,y] Q:=fun y=>DFunLike.congr_fun (show (evalRingHom y).comp (aeval ![(1:K[X]),T]).toRingHom=mE ![1,y] from ringHom_ext (fun _=>by simp) (fun i=>by fin_cases i <;> simp)) Q
 by_cases gd:0<g.degree
 . obtain ⟨B,hB⟩:=IsAlgClosed.exists_root g (ne_of_gt gd);exact ⟨1,B,Or.inl one_ne_zero,by rwa[<-ev]⟩
 . by_cases g0:g=0
   . exact ⟨1,0,Or.inl one_ne_zero,by rw[<-ev,g0,Polynomial.eval_zero]⟩
   . refine ⟨0,1,Or.inr one_ne_zero,?_⟩;rw[eval_eq'];refine sum_eq_zero fun e he=>?_;have:=qh e he;dsimp[wt] at this
     have e1:e 1=0:=(by by_contra h1ne;have hc:g.coeff (e 1)=Q.coeff e:=(by rw[show g.coeff (e 1)=∑ d∈Q.support,(J (Q.coeff d)*T^d 1).coeff (e 1) by dsimp[g];rw[MvPolynomial.aeval_def,MvPolynomial.eval₂_eq',finsetSum_coeff];exact sum_congr rfl fun d _=>by rw[Fin.prod_univ_two];dsimp[K];simp,sum_eq_single e (fun d hd hde=>by rw[Zz,if_neg];intro heq;have:=qh d hd;dsimp[wt] at this;exact hde (by ext i;fin_cases i <;> simp <;> omega)) (fun h=>absurd he h),Zz,if_pos rfl]);exact MvPolynomial.mem_support_iff.mp he (hc▸cZ (by rw[Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (not_lt.mp gd)];omega)))
     rw[Fin.prod_univ_two];simp[zero_pow (show e 0≠0 by omega)]
lemma _0 {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) {A₀ B₀ : AlgebraicClosure (ZMod p)} (hne : A₀≠0\/B₀≠0) (hH : Zs ![A₀,B₀] (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p))=0) : coeff (p^2) (_eP A₀ B₀ p)≠0:=by
 have hp:p.Prime:=Fact.out;let K:=AlgebraicClosure (V p);set ι:=Y1 (V p) K;have:=cC ι;have h3:(3:K)≠0:=n0 p 3 (by omega) (by omega);have qa:(27:K)≠0:=n7 p hp5;set P:K[X]:=T^3+J A₀*T+J B₀;have sp:=IsAlgClosed.splits P
 obtain ⟨x,y,z,hr⟩:=Multiset.card_eq_three.mp (sp.natDegree_eq_card_roots.symm.trans (by dsimp[P,J,T];compute_degree!:P.natDegree=3))
 have pf:P=T^3+J (-(x+y+z))*T^2+J (x*y+x*z+y*z)*T+J (-(x*y*z)):=(by have h:=Polynomial.Splits.eq_prod_roots_of_monic sp (by dsimp[P,J,T];rw[add_assoc];exact Polynomial.monic_X_pow_add (by compute_degree!));rw[hr] at h;simp at h;rw[h];simp;ring)
 have ck k:=ap (·.coeff k) pf;simp only[P,Polynomial.coeff_add,Polynomial.coeff_X_pow,Zz,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at ck;have hs:x+y+z=0:=(by have:=ck 2;norm_num at this;linear_combination this);have jA:A₀=x*y+x*z+y*z:=(by simpa using ck 1);have jB:B₀=-(x*y*z):=(by simpa using ck 0)
 have qb:y-x≠0:=fun h0=>_az hp5 ι hne hH (by rw[jA,jB,show z=-(x+y) by linear_combination hs];linear_combination ((x+x+y)*(y+x+y))^2*(x-y)*h0)
 obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (y-x) (by norm_num:0<2);have U:u≠0:=fun h=>qb (by rw[<-hu,h];ring);set l:=(z-x)/u^2;have h2:y=x+u^2:=(by rw[hu];ring);have qe:z=x+l*u^2:=(by linear_combination -(div_mul_cancel₀ (z-x) (pow_ne_zero 2 U)))
 have ⟨a1,b1,c4,c6⟩:=aS (show 3*x=-(1+l)*u^2 by linear_combination hs-h2-qe) h3 qa (mI h3) (mI qa);set A:=((_gi p).map ι).eval l;set B:=((_gj p).map ι).eval l
 have ha:A=-(l^2-l+1)*(3:K)⁻¹:=(by dsimp[A,_gi];simp[map_inv₀,show ι 3=3 from Yd ι 3];ring);have hb:B=(l+1)*(1-2*l)*(l-2)*(27:K)⁻¹:=(by dsimp[B,_gj];simp[map_inv₀,show ι 27=27 from Yd ι 27];ring)
 have hA:A₀=u^4*A:=(by rw[ha,jA,h2,qe];exact a1);have hB:B₀=u^6*B:=(by rw[hb,jB,h2,qe];exact b1);rw[hA,hB,show u^4=(u^2)^2 by ring,show u^6=(u^2)^3 by ring,hS ι (u^2)] at hH;have h0:=(mul_eq_zero.mp hH).resolve_left (pow_ne_zero _ (pow_ne_zero 2 U))
 have hL:((lH p).map ι).eval l=0:=(by have he:=ap (fun X=>(X.map ι).eval l) (_bU hp hp5);have hh:((evalRingHom l).comp (mapRingHom ι)).comp (aeval ![_gi p,_gj p]).toRingHom=(mE ![A,B]).comp (mM ι):=ringHom_ext (fun _=>by simp) (fun i=>by fin_cases i <;> simp[A,B]);rw[show ((aeval ![_gi p,_gj p] (hP p)).map ι).eval l=mE ![A,B] (mM ι (hP p)) from DFunLike.congr_fun hh (hP p),h0] at he;simpa using he)
 set c:K:=(l+1)*(3:K)⁻¹;have hj:=_aS (-(l+1)) l 0 c p;rw[show -(l+1)+3*c=(0:K) by dsimp[c];linear_combination (l+1)*mI h3,c4,<-ha,c6,<-hb] at hj
 set F:=mC (-(l+1)) l 0 p;set G:=mC 0 A B p;set q:=_fF (-(l+1)) l 0 c;have Q:=_br (-(l+1)) l 0 c
 have v1:=_aR hp _ _ _ (bP hp5 ι hL).2;have v2:=_aR hp 0 A B (by rw[_aC hp,<-t2 p (by omega),_b6,<-_aD,<-eD ι];exact h0)
 have lc:coeff (p^2) (q.subst F)=coeff (p^2) F:=(by rw[coeff_subst' (_ce _ _ _ p),finsum_eq_single _ 1 fun d hd=>(eq_or_ne d 0).elim (fun h=>by rw[h,cA,Q,zero_smul]) fun h=>by rw[c0 v1 d (p^2) (by have:2<=d:=(by omega);have:0<p^2:=(by positivity);nlinarith),smul_zero],Yo,smul_eq_mul,_ct,Yi])
 have rc:coeff (p^2) (G.subst q)=coeff (p^2) G:=(by rw[coeff_subst' (_cE _ _ _ c),finsum_eq_single _ (p^2) fun d hd=>(lt_or_ge d (p^2)).elim (fun h=>by rw[v2 d h,zero_smul]) fun h=>by rw[c1 Q d (p^2) (by omega),smul_zero],_a4 Q,_ct,one_pow,smul_eq_mul,Yh])
 have sc:=_aT u 0 A B p (p^2) (by nlinarith);rw[Yf,<-hA,<-hB] at sc;change coeff (p^2) (mC 0 A₀ B₀ p)≠0;rw[sc,rc.symm.trans ((ap (coeff (p^2)) hj).symm.trans lc)];exact mul_ne_zero (pow_ne_zero _ U) (_aj hp5 ι hL)
end
end SupersingularBp2
section Level1ArtinSchreier
section
open Polynomial (natDegree leadingCoeff Monic IsRoot Splits roots finsetSum_coeff coeff_eq_zero_of_natDegree_lt monic_X_pow_sub_C natDegree_X_pow_sub_C natDegree_mul natDegree_sub_eq_left_of_natDegree_lt natDegree_X_pow natDegree_X_sub_C degree_X_pow degree_eq_natDegree degree_zero degree_modByMonic_lt modByMonic_eq_self_iff eval_sub eval_pow eval_X eval_C eval_prod eval_mul eval₂_sub eval₂_X_pow monic_X_pow monic_X_sub_C monic_prod_of_monic natDegree_prod_of_monic dvd_iff_isRoot isCoprime_X_sub_C_of_isUnit_sub leadingCoeff_mul leadingCoeff_C leadingCoeff_ne_zero natDegree_C_mul natDegree_map_eq_of_injective nextCoeff_of_natDegree_pos mem_roots eq_C_of_natDegree_eq_zero natDegree_eq_zero_of_isUnit)
open AdjoinRoot (of root mk modByMonicHom modByMonicHom_mk mk_C mk_X mk_surjective mk_eq_zero mk_leftInverse eval₂_root)
open MvPolynomial (eval₂Hom coeff_sum mem_support_iff notMem_support_iff support_map_subset map_monomial as_sum monomial_eq eval₂_monomial)
private abbrev pX {R : Type*} [Semiring R] : Y0 R:=ZG
private abbrev pC {R : Type*} [Semiring R] (a : R) : Y0 R:=ZH a
private abbrev mX {σ R : Type*} [CommSemiring R] (i : σ) : ZZ σ R:=Zw i
private abbrev mC {σ R : Type*} [CommSemiring R] (a : R) : ZZ σ R:=Zx a
private abbrev _gS:=@Zv
private abbrev frM (K : Type*) [Field K]:=Ys (ZZ (Fin 2) K)
private abbrev aM (K : Type*) [Field K]:=Y1 (ZZ (Fin 2) K) (frM K)
private abbrev qH {F : Type*} [Field F] (H : ZZ (Fin 2) F):=ZZ (Fin 2) F ⧸ ZM ({H - 1} : Set (ZZ (Fin 2) F))
private abbrev rG {F K : Type*} [Field F] [Field K] [Algebra F K] (m : ℕ) (H : ZZ (Fin 2) F) :=
 pX^m - pC (aM K (_gS (Y1 F K) H))
private lemma _cS {R : Type*} [Semiring R] (n : ℕ) (f : ℕ->R) (k : ℕ) :
   (∑ r∈range n,pC (f r)*pX^r).coeff k=if k < n then f k else 0:=by
 rw[finsetSum_coeff];simp_rw[Zz]
 by_cases hk : k < n
 . rw[if_pos hk,sum_eq_single k (fun _ _ h=>if_neg h.symm) (fun h=>absurd (mem_range.mpr hk) h),if_pos rfl]
 . rw[if_neg hk];exact sum_eq_zero fun b hb=>if_neg (by rw[mem_range] at hb;omega)
private lemma _gK {R ι : Type*} [Y2 R] {p : ℕ} [Fact p.Prime] [CharP R p] (s : Finset ι) (f : ι -> R) :
  (∑ i∈s,f i)^p=∑ i∈s,f i^p:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[zero_pow (Fact.out : p.Prime).ne_zero]
 | insert a s ha ih=>rw[sum_insert ha,sum_insert ha,add_pow_char,ih]
private lemma _gB {F K σ : Type*} [Field F] [Field K] [Algebra F K] {H P : ZZ σ F}
    (hd : _gS (Y1 F K) H ∣ _gS (Y1 F K) P) : H ∣ P:=by
 classical
 obtain ⟨Q,hQ⟩:=hd;obtain ⟨r,hr⟩:=(Algebra.linearMap F K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (Y1 F K).injective);let qa : ZZ σ F:=∑ e∈Q.support,Zu e (r (Q.coeff e))
 have qb : ∀ e,qa.coeff e=r (Q.coeff e):=fun e=>by
  simp only[qa,coeff_sum,MvPolynomial.coeff_monomial]
  by_cases he : e∈Q.support
  . rw[sum_eq_single e (fun _ _ h=>if_neg h) (fun h=>absurd he h),if_pos rfl]
  . rw[sum_eq_zero (fun b hb=>if_neg fun (h : b=e)=>he (h ▸ hb)),notMem_support_iff.mp he,Ya]
 have qe : ∀ c : F,r (Y1 F K c)=c:=LinearMap.congr_fun hr
 refine ⟨qa,?_⟩;ext e;have h1:=Y3 (fun z=>r (Zt e z)) hQ
 rw[MvPolynomial.coeff_map,qe,MvPolynomial.coeff_mul,Yc] at h1;rw[h1,MvPolynomial.coeff_mul]
 exact sum_congr rfl fun q _=>by rw[MvPolynomial.coeff_map,<- Algebra.smul_def,map_smul,smul_eq_mul,qb]
private lemma _gL {F K L : Type*} [Field F] [Field K] [Field L] (ιK : F →+* K) (toL : ZZ (Fin 2) K →+* L)
    (t : L) (htn : t≠0) (d : ℕ) (P : ZZ (Fin 2) F) (hd : _eH P≤ d) :
    t^d*eval₂Hom (toL.comp (MvPolynomial.C.comp ιK)) ![toL (mX 0)*(t^2)⁻¹,toL (mX 1)*(t^3)⁻¹] P =
      ∑ k∈range (d+1),toL (_e2 (d - k) (_gS ιK P))*t^k:=by
 have qa : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ)->ZZ (Fin 2) K) (w : ℕ),_e2 w (∑ i∈s,g i)=∑ i∈s,_e2 w (g i):=fun s g w=>by
  ext e;simp only[_cv,coeff_sum];split_ifs <;> simp
 conv_lhs=>rw[as_sum P]
 conv_rhs=>rw[as_sum P]
 rw[Yc,mul_sum];simp_rw[Yc,qa,Yc,sum_mul];rw[sum_comm];refine sum_congr rfl fun e he=>?_
 have qb : wt e≤ d:=_c5.mp hd e he;rw[map_monomial,sum_eq_single (d - wt e)]
 . have qe : _e2 (d - (d - wt e)) (Zu e (ιK (P.coeff e)))=Zu e (ιK (P.coeff e)):=by
    ext u;rw[_cv,MvPolynomial.coeff_monomial];by_cases hu : e=u
    . subst hu;rw[if_pos (by omega),if_pos rfl]
    . rw[if_neg hu];split_ifs <;> rfl
   rw[qe,MvPolynomial.coe_eval₂Hom,eval₂_monomial,Finsupp.prod_fintype _ _ fun _=>Yp _,Fin.prod_univ_two,
     monomial_eq,Finsupp.prod_fintype _ _ fun _=>Yp _,Fin.prod_univ_two]
   simp only[RingHom.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,inv_pow,<- pow_mul,Y5,Y7]
   have qf : t^d=t^(d - wt e)*(t^(2*e 0)*t^(3*e 1)):=by rw[<- pow_add,<- pow_add,show d - wt e+(2*e 0+3*e 1)=d by dsimp only[wt] at qb ⊢;omega]
   have h1 : t^(2*e 0)*(t^(2*e 0))⁻¹=1:=mul_inv_cancel₀ (pow_ne_zero _ htn);have h2 : t^(3*e 1)*(t^(3*e 1))⁻¹=1:=mul_inv_cancel₀ (pow_ne_zero _ htn);rw[qf];linear_combination (toL (mC (ιK (P.coeff e)))*toL (mX 0)^e 0*toL (mX 1)^e 1*t^(d - wt e))*((t^(3*e 1)*(t^(3*e 1))⁻¹)*h1+h2)
 . intro k hk hne;rw[mem_range] at hk
   have qg : _e2 (d - k) (Zu e (ιK (P.coeff e)))=0:=by
    ext u;rw[_cv,MvPolynomial.coeff_monomial,MvPolynomial.coeff_zero];by_cases hu : e=u
    . subst hu;rw[if_neg (by omega)]
    . rw[if_neg hu];split_ifs <;> rfl
   rw[qg,Ya,Yg]
 . exact fun hn=>absurd (mem_range.mpr (by omega)) hn
private lemma _gG {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (hm : 0 < m) {H : ZZ (Fin 2) F} (hHh : _dq m H) (hHn : _gS (Y1 F K) H≠0)
    [Fact (Irreducible (rG (K:=K) m H))] :
    ∃ φ0 : qH H →+* AdjoinRoot (rG (K:=K) m H),ZO φ0/\∀ P,φ0 (ZK _ P) =
      eval₂Hom (((of (rG (K:=K) m H)).comp (aM K)).comp (MvPolynomial.C.comp (Y1 F K)))
        ![of _ (aM K (mX 0))*(root _^2)⁻¹,of _ (aM K (mX 1))*(root _^3)⁻¹] P:=by
 let qe:=Y1 F K;let RK:=ZZ (Fin 2) K;let FK:=frM K;let HK : RK:=_gS qe H;have qf : _dq m HK:=fun e he=>hHh e (support_map_subset _ _ he)
 let hF : FK:=aM K HK;let g:=rG (K:=K) m H;let L:=AdjoinRoot g;let t : L:=root g
 have qg : hF≠0:=fun h0=>hHn (IsFractionRing.injective RK FK (by rwa [Ya]))
 have qi : t^m=of g hF:=sub_eq_zero.mp (by simpa[g,eval₂_sub,eval₂_X_pow,Polynomial.eval₂_C] using eval₂_root g)
 have qj : t≠0:=fun h0=>qg ((of g).injective (by rw[<- qi,h0,zero_pow hm.ne',Ya]))
 let qk : RK →+* L:=(of g).comp (aM K);let φ : ZZ (Fin 2) F →+* L:=eval₂Hom (qk.comp (MvPolynomial.C.comp qe)) ![qk (mX 0)*(t^2)⁻¹,qk (mX 1)*(t^3)⁻¹]
 have qa : ∀ (d : ℕ) (P : ZZ (Fin 2) F),_eH P≤ d->t^d*φ P=mk g ((_eq d (_gS qe P)).map (aM K)):=fun d P hd=>by
  have qn : _eH (_gS qe P)≤ d:=_c5.mpr fun e he=>_c5.mp hd e (support_map_subset _ _ he)
  have hwh : _eq d (_gS qe P)=∑ k∈range (d+1),pC (_e2 (d - k) (_gS qe P))*pX^k:=by
   apply Polynomial.ext;intro k;rw[_ck d _ qn k,_cS (d+1)];split_ifs <;> first | rfl | omega
  rw[_gL qe qk t qj d P hd,hwh,Polynomial.map_sum,Yc]
  exact sum_congr rfl fun k _=>by rw[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Y5,Y7,mk_C,mk_X];rfl
 have qb : φ (H - 1)=0:=by
  have h1 : t^m*φ H=t^m:=by
   rw[qa m H (_c5.mpr fun e he=>(hHh e he).le)]
   have hwh : _eq m HK=pC HK:=by
    apply Polynomial.ext;intro k;rw[_ck m HK (_c5.mpr fun e he=>(qf e he).le) k,Polynomial.coeff_C]
    by_cases hk0 : k=0
    . subst hk0;rw[if_pos (Nat.zero_le m),Nat.sub_zero,if_pos rfl];ext e;rw[_cv];split_ifs with hwe
      . rfl
      . by_contra hne;exact hwe (qf e (mem_support_iff.mpr (Ne.symm hne)))
    . rw[if_neg hk0];split_ifs with hle
      . ext e;rw[_cv,MvPolynomial.coeff_zero];split_ifs with hwe
        . by_contra hne;have:=qf e (mem_support_iff.mpr hne);omega
        . rfl
      . rfl
   rw[show _gS qe H=HK from rfl,hwh,Polynomial.map_C,mk_C];exact qi.symm
  have h2 : φ H=1:=mul_left_cancel₀ (pow_ne_zero m qj) (by rw[h1,Yh])
  rw[Y8,Yb,h2,sub_self]
 refine ⟨ZJ _ φ fun a ha=>by rw[ZL] at ha;obtain ⟨r,rfl⟩:=ha;simp[qb],?_,fun _=>rfl⟩
 rw[injective_iff_map_eq_zero];intro x hx;obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective x;change φ P=0 at hx;rw[Ideal.Quotient.eq_zero_iff_mem,ZL]
 have qo : mk g ((_eq (_eH P) (_gS qe P)).map (aM K))=0:=by rw[<- qa _ P le_rfl,hx,Yf]
 rw[mk_eq_zero] at qo;have qq : (pX^m - pC HK : Y0 RK).IsPrimitive:=(monic_X_pow_sub_C HK hm.ne').isPrimitive
 rw[<- show (pX^m - pC HK : Y0 RK).map (aM K)=g by simp[g,HK,qe]] at qo
 obtain ⟨Sp,hSp⟩:=(qq.dvd_iff_fraction_map_dvd_fraction_map FK).mpr qo;have qr:=Y3 (ZF 1) hSp;rw[_b4,eval_mul,eval_sub,eval_pow,eval_X,one_pow,eval_C] at qr
 exact _gB ⟨-(Sp.eval 1),by rw[Y8,Yb];change _=(HK - 1)*(-(Sp.eval 1));linear_combination qr⟩
private lemma _gH {R : Type*} [Y2 R] [Yr R] [UniqueFactorizationMonoid R] {p : ℕ} (hp : p.Prime)
    {H G Q : R} (hHs : Squarefree H) (hQi : Irreducible Q) (hQd : Q ∣ H) (hQn : ¬ Q ∣ G) (c : Ys R)
    (hc : (Y1 R (Ys R) H)^(p+1)*(c^p - c)=Y1 R (Ys R) G) : False:=by
 classical
 let am:=Y1 R (Ys R);have qj : H≠0:=hHs.ne_zero;obtain ⟨⟨u,v,hv⟩,huv⟩:=IsLocalization.surj (nonZeroDivisors R) c;have qk : v≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hv
 have qa : H^(p+1)*(u^p - u*v^(p - 1))=v^p*G:=by
  apply IsFractionRing.injective R (Ys R)
  have h1:=Y3 (·*am v^p) hc
  have qn : c^p*am v^p=am u^p:=by rw[<- mul_pow,huv]
  have qb : c*am v^p=am u*am v^(p - 1):=by
   conv_lhs=>rw[show p=1+(p - 1) by have:=hp.two_le;omega]
   rw[pow_add,Yo,<- Yj,huv]
  simp only[Y5,Y7,Y8];linear_combination h1+am H^(p+1)*(-qn+qb)
 have qo : Prime Q:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi;have qq : ∀ x : R,x≠0->FiniteMultiplicity Q x:=fun x hx=>FiniteMultiplicity.of_prime_left qo hx
 have qr : ∀ (x : R) (k : ℕ),x≠0->multiplicity Q (x^k)=k*multiplicity Q x:=fun x k hx=>FiniteMultiplicity.multiplicity_pow qo (qq x hx)
 have qs : G≠0:=fun h0=>hQn (h0 ▸ dvd_zero Q)
 have qt : multiplicity Q (v^p*G)=p*multiplicity Q v:=by
  have qu : multiplicity Q G=0:=multiplicity_eq_of_dvd_of_not_dvd (by simp) (by simpa using hQn)
  rw[multiplicity_mul qo (qq _ (mul_ne_zero (pow_ne_zero p qk) qs)),qr v p qk,qu,Yl]
 have qv : u≠0:=fun h0=>mul_ne_zero (pow_ne_zero p qk) qs (by rw[<- qa,h0,zero_pow hp.ne_zero,Yg,sub_self,Yf])
 have qw : multiplicity Q (H^(p+1))=p+1:=by
  have qx : ¬ Q^2 ∣ H:=by rw[pow_two];exact (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero qj).mp hHs Q hQi
  rw[qr H (p+1) qj,multiplicity_eq_of_dvd_of_not_dvd (by simpa using hQd) qx,Yh]
 set a:=multiplicity Q u;set b:=multiplicity Q v
 have qe : Q^(p*a) ∣ u^p:=by rw[pow_mul'];exact pow_dvd_pow_of_dvd (pow_multiplicity_dvd Q u) p
 have qf : Q^(a+(p - 1)*b) ∣ u*v^(p - 1):=by rw[pow_add,pow_mul'];exact mul_dvd_mul (pow_multiplicity_dvd Q u) (pow_dvd_pow_of_dvd (pow_multiplicity_dvd Q v) (p - 1))
 have qg : FiniteMultiplicity Q (H^(p+1)*(u^p - u*v^(p - 1))):=qq _ (by rw[qa];exact mul_ne_zero (pow_ne_zero p qk) qs)
 by_cases hba : b≤ a
 . have he : p*b≤ a+(p - 1)*b:=by
    have : p*b=(p - 1)*b+b:=by rw[<- add_one_mul,Nat.sub_add_cancel hp.one_le]
    omega
   have hle:=qg.le_multiplicity_of_pow_dvd (by rw[pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd hQd (p+1)) (dvd_sub ((pow_dvd_pow Q (Nat.mul_le_mul_left p hba)).trans qe) ((pow_dvd_pow Q he).trans qf)))
   rw[qa,qt] at hle;omega
 . have he : p*a+1≤ a+(p - 1)*b:=by
    have h1 : (p - 1)*(a+1)≤ (p - 1)*b:=Nat.mul_le_mul_left _ (by omega)
    have h2 : a+(p - 1)*(a+1)=p*a+(p - 1):=by rw[mul_add,Yh,<- add_assoc,add_comm a,<- add_one_mul,Nat.sub_add_cancel hp.one_le]
    have:=hp.two_le;omega
   have qy : Q^(p*a+1) ∣ u*v^(p - 1):=(pow_dvd_pow Q he).trans qf
   have qi : ¬ Q^(p*a+1) ∣ u^p:=fun h=>by
    have hle:=(qq _ (pow_ne_zero p qv)).le_multiplicity_of_pow_dvd h;rw[qr u p qv,show multiplicity Q u=a from rfl] at hle;omega
   have qz : multiplicity Q (u^p - u*v^(p - 1))=p*a :=
    multiplicity_eq_of_dvd_of_not_dvd (dvd_sub qe ((pow_dvd_pow Q (Nat.le_succ _)).trans qy)) fun h=>qi (by simpa[sub_add_cancel] using dvd_add h qy)
   have q2:=multiplicity_mul qo qg;rw[qa,qt,qw,qz] at q2
   exact hp.not_dvd_one (Nat.dvd_sub (⟨b - a,(Nat.mul_sub_left_distrib p b a).symm⟩ : p ∣ p*b - p*a) (dvd_refl p) |> fun h=>by rwa [show p*b - p*a - p=1 by omega] at h)
private lemma _gF {FK : Type*} [Field FK] {p m : ℕ} [Fact p.Prime] [CharP FK p]
    (hm : 0 < m) (hpm : p=2*m+1) {hF : FK} [Fact (Irreducible (pX^m - pC hF))]
    (y : AdjoinRoot (pX^m - pC hF)) (f : ℕ->FK) (D : ℕ) (hD : D=m*(p+1))
    (heq : root (pX^m - pC hF)^D*(y^p - y)=∑ k∈range (D+1),of (pX^m - pC hF) (f k)*root (pX^m - pC hF)^k) :
    ∃ c0 : FK,hF^(p+1)*(c0^p - c0)=∑ k∈range (D+1),if k % m=0 then f k*hF^(k / m) else 0:=by
 let g:=pX^m - pC hF;have qb : g.Monic:=monic_X_pow_sub_C hF hm.ne';let L:=AdjoinRoot g;let t : L:=root g;have : CharP L p:=(RingHom.charP_iff_charP (of g) p).mp inferInstance
 have qe : t^m=of g hF:=sub_eq_zero.mp (by simpa[g,eval₂_sub,eval₂_X_pow,Polynomial.eval₂_C] using eval₂_root g)
 set P : Y0 FK:=modByMonicHom qb y
 have qa : P=∑ i∈range m,pC (P.coeff i)*pX^i:=by
  ext k;rw[_cS m];split_ifs with hk
  . rfl
  . obtain ⟨R,hR⟩:=mk_surjective y;dsimp only[P];rw[<- hR,modByMonicHom_mk]
    by_cases h0 : R %ₘ g=0
    . rw[h0,Polynomial.coeff_zero]
    . have qf:=degree_modByMonic_lt R qb;rw[degree_eq_natDegree h0,degree_eq_natDegree qb.ne_zero] at qf
      dsimp only[g] at qf;rw[natDegree_X_pow_sub_C] at qf
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (by exact_mod_cast qf) (by omega))
 have hy : y=∑ i∈range m,of g (P.coeff i)*t^i:=by
  have h1:=(mk_leftInverse qb y).symm;change y=mk g P at h1
  conv_lhs=>rw[h1,qa]
  rw[Yc];exact sum_congr rfl fun i _=>by rw[Y5,Y7,mk_C,mk_X]
 have qg : t^D=of g (hF^(p+1)):=by rw[hD,pow_mul,qe,Y7]
 have qi : t^p=of g (hF^2)*t:=by rw[hpm,Yn,pow_mul',qe,Y7]
 set PL : Y0 FK:=∑ i∈range m,pC (hF^(p+1)*(P.coeff i^p*hF^(2*i) - P.coeff i))*pX^i;set PR : Y0 FK:=∑ k∈range (D+1),pC (f k*hF^(k / m))*pX^(k % m)
 have hL : t^D*(y^p - y)=mk g PL:=by
  have qj : y^p=∑ i∈range m,of g (P.coeff i^p*hF^(2*i))*t^i:=by
   rw[hy,_gK];refine sum_congr rfl fun i _=>?_
   rw[mul_pow,<- Y7,<- pow_mul,Yk i p,pow_mul,qi,mul_pow,<- Y7,<- pow_mul,Y5];ring
  rw[qj,hy,<- sum_sub_distrib,qg,mul_sum,Yc]
  exact sum_congr rfl fun i _=>by simp only[Y5,Y8,Y7,mk_C,mk_X];ring
 have hR : (∑ k∈range (D+1),of g (f k)*t^k)=mk g PR:=by
  rw[Yc];refine sum_congr rfl fun k _=>?_
  simp only[Y5,Y7,mk_C,mk_X];rw[<- qe,<- pow_mul,Yj,<- pow_add,Nat.div_add_mod]
 have qk : ∀ S : Y0 FK,(∀ k,m≤ k->S.coeff k=0)->S %ₘ g=S:=fun S hS=>by
  rw[modByMonic_eq_self_iff qb];by_cases h0 : S=0
  . rw[h0,degree_zero,degree_eq_natDegree qb.ne_zero];exact WithBot.bot_lt_coe _
  . rw[degree_eq_natDegree h0,degree_eq_natDegree qb.ne_zero,natDegree_X_pow_sub_C]
    exact_mod_cast (by by_contra hg;exact leadingCoeff_ne_zero.mpr h0 (hS S.natDegree (by omega)) : S.natDegree < m)
 have hE:=Y3 (modByMonicHom qb) (hL.symm.trans (heq.trans hR))
 rw[modByMonicHom_mk,modByMonicHom_mk,qk PL (fun k hk=>by rw[_cS m,if_neg (by omega)]),
   qk PR (fun k hk=>by dsimp only[PR];rw[finsetSum_coeff];exact sum_eq_zero fun j _=>by rw[Zz,if_neg (by have:=Nat.mod_lt j hm;omega)])] at hE
 refine ⟨P.coeff 0,?_⟩;have qn:=Y3 (fun S : Y0 FK=>S.coeff 0) hE
 rw[_cS m,if_pos hm,Yf,Yp,Yh] at qn;rw[qn];dsimp only[PR];rw[finsetSum_coeff]
 exact sum_congr rfl fun k _=>by rw[Zz];simp only[eq_comm (a:=0)]
private lemma _gE {F K : Type*} [Field F] [Field K] [Algebra F K] {p m : ℕ} [Fact p.Prime] [CharP F p]
    (hm2 : 2≤ m) (hpm : p=2*m+1) {H Ψ : ZZ (Fin 2) F} [Yr (qH H)]
    (hHh : _dq m H) (hHs : Squarefree (_gS (Y1 F K) H)) (hfI : Irreducible (rG (K:=K) m H))
    (hdg : _eH Ψ≤ m*(p+1)) {Q : ZZ (Fin 2) K} (hQi : Irreducible Q)
    (hQd : Q ∣ _gS (Y1 F K) H) (hQn : ¬ Q ∣ _e2 (m*(p+1)) (_gS (Y1 F K) Ψ)) :
    ∀ x : Ys (qH H),x^p - x≠Y1 _ (Ys _) (ZK (ZM ({H - 1} : Set (ZZ (Fin 2) F))) Ψ):=by
 have hp : p.Prime:=Fact.out;set D:=m*(p+1);let qe:=Y1 F K;let RK:=ZZ (Fin 2) K;let FK:=frM K;let HK : RK:=_gS qe H;have qf : HK≠0:=hHs.ne_zero;let hF : FK:=aM K HK;let g:=rG (K:=K) m H
 have qg : hF≠0:=fun h0=>qf (IsFractionRing.injective RK FK (by rwa [Ya]))
 have : Fact (Irreducible g):=⟨hfI⟩;have : CharP FK p:=(RingHom.charP_iff_charP ((aM K).comp (MvPolynomial.C.comp qe)) p).mp inferInstance;let t : AdjoinRoot g:=root g
 have qi : t^m=of g hF:=sub_eq_zero.mp (by simpa[g,eval₂_sub,eval₂_X_pow,Polynomial.eval₂_C] using eval₂_root g)
 have qj : t≠0:=fun h0=>qg ((of g).injective (by rw[<- qi,h0,zero_pow (by omega),Ya]))
 let qk : RK →+* AdjoinRoot g:=(of g).comp (aM K)
 obtain ⟨φ0,hφi,hφ0⟩:=_gG (by omega) hHh qf
 let qn : Ys (qH H) →+* AdjoinRoot g:=IsFractionRing.lift hφi;intro x hx;have hy:=Y3 (fun z=>t^D*qn z) hx
 have qa : qn (Y1 (qH H) _ (ZK _ Ψ)) =
     Zo (qk.comp (MvPolynomial.C.comp qe)) ![qk (mX 0)*(t^2)⁻¹,qk (mX 1)*(t^3)⁻¹] Ψ:=by
  change IsFractionRing.lift hφi (Y1 (qH H) _ _)=_;rw[IsFractionRing.lift_algebraMap];exact hφ0 Ψ
 rw[Y8,Y7,qa,_gL qe qk t qj D Ψ hdg] at hy;set qo : RK:=_gS qe Ψ
 obtain ⟨c0,hc0⟩:=_gF (by omega) hpm (qn x) (fun k=>aM K (_e2 (D - k) qo)) D rfl hy
 set W : RK:=∑ k∈(Ico 1 (D+1)).filter (fun k=>k % m=0),_e2 (D - k) qo*HK^(k / m - 1)
 have qb : (∑ k∈range (D+1),if k % m=0 then aM K (_e2 (D - k) qo)*hF^(k / m) else 0)=aM K (_e2 D qo+HK*W):=by
  rw[range_eq_Ico,sum_eq_sum_Ico_succ_bot (Nat.succ_pos D),Nat.zero_mod,if_pos rfl,Nat.zero_div,Yp,Yh,Nat.sub_zero,Y6,Y5,Yc,mul_sum];congr 1;rw[sum_filter];refine sum_congr rfl fun k hk=>?_
  rw[mem_Ico] at hk;split_ifs with h0
  . rw[Y5,Y7,mul_left_comm,<- pow_succ',Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)) (by omega))]
  . rfl
 rw[qb] at hc0
 exact _gH hp hHs hQi hQd (fun hd=>hQn (by simpa[add_sub_cancel_right] using dvd_sub hd (hQd.trans (dvd_mul_right HK W)))) c0 hc0
lemma _cK {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) (Ψ : ZZ (Fin 2) (ZMod p))
    (hdeg : _eH Ψ≤ (p^2 - 1) / 2)
    (hTop : ∃ Q : ZZ (Fin 2) (AlgebraicClosure (ZMod p)),Irreducible Q ∧
      Q ∣ Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p) ∧
      ¬ Q ∣ _e2 ((p^2 - 1) / 2) (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) Ψ)) :
    ∀ x : Ys (_f9 p),x^p - x ≠
      Y1 (_f9 p) (Ys (_f9 p)) (ZK (ZM ({_fj p - 1} : Set (ZZ (Fin 2) (ZMod p)))) Ψ):=by
 have hp : p.Prime:=Fact.out;have : Yr (_f9 p):=_cI hp hp5
 have h2m:=_cM hp (by omega);set m:=(p - 1) / 2;have qa : p=2*m+1:=by omega
 have hD : (p^2 - 1) / 2=m*(p+1):=by
  have : p^2=2*(m*(p+1))+1:=by rw[qa];ring
  omega
 rw[hD] at hdeg hTop;obtain ⟨Q,hQi,hQd,hQn⟩:=hTop
 exact _gE (F:=ZMod p) (K:=AlgebraicClosure (ZMod p)) (m:=m) (by omega) qa
  (_aP p) (_b3 (p:=p) hp5) (_ak (p:=p) hp5) hdeg hQi hQd hQn
lemma _al {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) (Ψ : ZZ (Fin 2) (ZMod p))
  (hdeg : _eH Ψ≤ (p^2 - 1) / 2)
  (hEv : ∀ A₀ B₀ : AlgebraicClosure (ZMod p),(A₀≠0\/B₀≠0) ->
   Zs ![A₀,B₀] (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p))=0 ->
   Zs ![A₀,B₀] (_e2 ((p^2 - 1) / 2) (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) Ψ))≠0) :
  ∀ x : Ys (_f9 p),x^p - x ≠
   Y1 (_f9 p) (Ys (_f9 p)) (ZK (ZM ({_fj p - 1} : Set (ZZ (Fin 2) (ZMod p)))) Ψ):=by
 obtain ⟨Q,hQi,hQd⟩:=_ai (p:=p) hp5;obtain ⟨A₀,B₀,hne,hQ0⟩:=_aH hp5 hQi hQd
 refine _cK hp5 Ψ hdeg ⟨Q,hQi,hQd,fun ⟨R,hR⟩=>hEv A₀ B₀ hne ?_ (by rw[hR,Y5,hQ0,Yg])⟩
 obtain ⟨S,hS⟩:=hQd;rw[hS,Y5,hQ0,Yg]
lemma _aY {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p) (Ψ : ZZ (Fin 2) (ZMod p))
  (hdeg : _eH Ψ≤ (p^2 - 1) / 2)
  (hbp2 : ∀ A₀ B₀ : AlgebraicClosure (ZMod p),(A₀≠0\/B₀≠0) ->
   Zs ![A₀,B₀] (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p))=0 ->
   Zs ![A₀,B₀] (_e2 ((p^2 - 1) / 2) (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) Ψ))=-coeff (p^2) (_eP A₀ B₀ p)) :
  ∀ x : Ys (_f9 p),x^p - x ≠
   Y1 (_f9 p) (Ys (_f9 p)) (ZK (ZM ({_fj p - 1} : Set (ZZ (Fin 2) (ZMod p)))) Ψ) :=
 _al hp5 Ψ hdeg fun A₀ B₀ hne hH=>by rw[hbp2 A₀ B₀ hne hH];exact neg_ne_zero.mpr (_0 hp5 hne hH)
end
end Level1ArtinSchreier
section SmallPrimes
lemma _bI (j : ℕ) (c : ℤ) : coeff 1 (OMA.S_arxiv_2607_27702.eisenstein j c)=(c : ℚ):=by simp[OMA.S_arxiv_2607_27702.eisenstein]
lemma _dD : coeff 0 a4q=0:=by simp[a4q,OMA.S_arxiv_2607_27702.eisenstein]
lemma _dV : coeff 1 a4q=5:=by simp[a4q,_bI];norm_num
lemma _dE : coeff 0 a6q=0:=by simp[a6q,OMA.S_arxiv_2607_27702.eisenstein,Yd];norm_num
lemma _dW : coeff 1 a6q=1:=by
 dsimp only[a6q];rw[coeff_C_mul,Y8,Y8,show (3 : ZW ℚ)=C 3 by rw[Yd],
   show (2 : ZW ℚ)=C 2 by rw[Yd],coeff_C_mul,coeff_C_mul,_bI,_bI,coeff_one];norm_num
lemma _aI : Yq (6 : ZW ℚ):=by rw[<- Yd C 6];exact (isUnit_iff_ne_zero.mpr (by norm_num : (6 : ℚ)≠0)).map C
private lemma _gC (h6 : Yq (6 : ZW ℚ)) : _fz h6=C (1 / 2 : ℚ):=by
 have qa : (C (1 / 2 : ℚ) : ZW ℚ)*2=1:=by rw[<- Yd C 2,<- Y5];norm_num
 linear_combination _fz h6*(-qa)+C (1 / 2 : ℚ)*_cN h6
private lemma _gD (h6 : Yq (6 : ZW ℚ)) : _f0 h6=C (1 / 3 : ℚ):=by
 have qa : (C (1 / 3 : ℚ) : ZW ℚ)*3=1:=by rw[<- Yd C 3,<- Y5];norm_num
 linear_combination _f0 h6*(-qa)+C (1 / 3 : ℚ)*_cj h6
private lemma _gI (h6 : Yq (6 : ZW ℚ)) : coeff 0 (_fZ h6 a4q)=-(1 / 48 : ℚ):=by
 rw[coeff_zero_eq_constantCoeff_apply];simp only[_fZ,_gC h6,_gD h6,Y8,Y9,Y5,Y7,<- coeff_zero_eq_constantCoeff_apply,_dD];norm_num
private lemma _gJ (h6 : Yq (6 : ZW ℚ)) : coeff 0 (_ga h6 a4q a6q)=(1 / 864 : ℚ):=by
 rw[coeff_zero_eq_constantCoeff_apply];simp only[_ga,_gC h6,_gD h6,Y6,Y9,Y5,Y7,<- coeff_zero_eq_constantCoeff_apply,_dD,_dE];norm_num
lemma _cA (h6 : Yq (6 : ZW ℚ)) :
  coeff 0 (-16*(4*(_fZ h6 a4q)^3+27*(_ga h6 a4q a6q)^2))=0:=by
 rw[coeff_zero_eq_constantCoeff_apply];simp only[Y9,Y5,Y6,Y7,Yd,<- coeff_zero_eq_constantCoeff_apply,_gI h6,_gJ h6];norm_num
lemma _cZ (h6 : Yq (6 : ZW ℚ)) :
    coeff 1 (-16*(4*(_fZ h6 a4q)^3+27*(_ga h6 a4q a6q)^2))=1:=by
 set A:=_fZ h6 a4q;set B:=_ga h6 a4q a6q
 have qa : coeff 1 A=-5:=by dsimp only[A,_fZ];rw[_gC h6,_gD h6,Y8,Y9,_dV,<- Y7,<- Y5,coeff_C];norm_num
 have qb : coeff 1 B=-(7 / 12 : ℚ):=by
  dsimp only[B,_ga];rw[_gC h6,_gD h6,Y6,Y6,Y9,_dW,<- Y7,<- Y7,<- Y5,Yk a4q,coeff_C_mul,_dV,<- Y7,<- Y5,coeff_C];norm_num
 have qe : ∀ f g : ZW ℚ,coeff 1 (f*g)=coeff 0 f*coeff 1 g+coeff 1 f*coeff 0 g:=fun f g=>by
  rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk];simp[sum_range_succ]
 have qf : coeff 1 (B^2)=2*coeff 0 B*coeff 1 B:=by rw[pow_two,qe];ring
 have qg : coeff 1 (A^3)=3*coeff 0 A^2*coeff 1 A:=by
  rw[show A^3=A*(A*A) by ring,qe,qe,show coeff 0 (A*A)=coeff 0 A*coeff 0 A by simp[coeff_zero_eq_constantCoeff_apply]];ring
 rw[show (-16*(4*A^3+27*B^2) : ZW ℚ)=C (-16 : ℚ)*(C (4 : ℚ)*A^3+C (27 : ℚ)*B^2) by simp only[Y9,Yd],
   coeff_C_mul,Y6,coeff_C_mul,coeff_C_mul,qg,qf,_gI h6,qa,_gJ h6,qb];norm_num
end SmallPrimes
end Nq
end Mod3Section
section Mod4Section
namespace Nr
open Ns
open Finset hiding map
open Function (Injective Surjective comp_apply)
open Module (finrank finrank_eq_card_basis finrank_pi_fintype finrank_mul_finrank finrank_pos)
open AlgHom (coe_comp id_apply range_eq_top)
open AlgEquiv (ofAlgHom apply_symm_apply coe_toAlgHom_injective)
open LinearMap (finrank_le_finrank_of_surjective injective_iff_surjective_of_finrank_eq_finrank)
open Submodule (span_induction finrank_quotient_add_finrank finrank_eq_zero)
open Algebra (adjoin adjoin_le_iff subset_adjoin ofId)
open Nat (cast_mul cast_succ cast_zero cast_add cast_eq_zero pow_le_pow_right one_le_pow lt_succ_of_le lt_succ_iff div_le_of_le_mul sub_add_cancel pow_lt_pow_right mul_div_cancel' dvd_add_left add_sub_of_le succ_add mul_succ succ_mul zero_le le_of_dvd)
open ZMod (natCast_zmod_val val_natCast)
open Fin (last lastCases)
open Ideal (subset_span)
open scoped Polynomial PowerSeries
section
private abbrev MP:=ZZ
private abbrev aCF:=@AlgHom.congr_fun
section MvSub
open MvPowerSeries
private lemma _gR {K A σ τ:Type*} [Y2 K] [Y2 A] [Algebra K A] {a:σ->ZY τ A} (ha:HasSubst a) (F:ZY σ K):subst a F=subst a (map (Y1 K A) F):=by rw[map_algebraMap_eq_subst_X (S:=A),subst_comp_subst_apply HasSubst.X ha];congr 1;funext s;exact (subst_X ha s).symm
private lemma mMS {K A B σ τ:Type*} [Y2 K] [Y2 A] [Y2 B] [Algebra K A] [Algebra K B] (φ:A →ₐ[K] B) {a:σ->ZY τ A} (ha:HasSubst a) (F:ZY σ K):map φ.toRingHom (subst a F)=subst (fun i=>map φ.toRingHom (a i)) F:=by rw[_gR ha,_gR (ha.map φ.toRingHom),map_subst ha];congr 1;rw[MvPowerSeries.map_map];exact Y3 (fun f=>map f F) φ.comp_algebraMap
end MvSub
section PartA
private lemma cFr {K S W ι:Type*} [Field K] [Y2 S] [Algebra K S] [Module.Finite K S] [Field W] [Algebra K W] [Fintype ι] (Φ:ι->(S →ₐ[K] W)) (h:Injective Φ):Fintype.card ι<=finrank K S:=by
 have:Finite (S →ₐ[K] W):=Finite.algHom K S W;exact (Nat.card_eq_fintype_card.symm.le.trans (Nat.card_le_card_of_injective Φ h)).trans (card_algHom_le_finrank K S W)
section ASP
open Polynomial
section ASPb
variable {R:Type*} [Y2 R]
private def asP (p:ℕ) (a:R):R[X]:=X^p-X-C a
private lemma asM {p:ℕ} (hp:2<=p) (a:R):(asP p a).Monic:=by
 rcases subsingleton_or_nontrivial R with _|_;exact monic_of_subsingleton _
 rw[show asP p a=X^p-(X+C a) by simp[asP,sub_sub]];exact (monic_X_pow p).sub_of_left (by rw[degree_X_pow];exact lt_of_le_of_lt ((degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by exact_mod_cast zero_le 1)))) (by exact_mod_cast (show 1<p by omega)))
private lemma asD [Nontrivial R] {p:ℕ} (hp:2<=p) (a:R):(asP p a).natDegree=p:=by
 rw[show asP p a=X^p-(X+C a) by simp[asP,sub_sub],natDegree_sub_eq_left_of_natDegree_lt (by rw[natDegree_X_pow];have:(X+C a:R[X]).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) (by simp));omega),natDegree_X_pow]
end ASPb
open Multiset (mem_of_le) in
private lemma asI {K:Type*} [Field K] {p:ℕ} (hp:p.Prime) [CharP K p] (a:K) (hno:∀ x:K,x^p-x≠a):Irreducible (asP p a):=by
 classical
 have hm:=asM hp.two_le a;have hd:=asD hp.two_le a;have h0:=hm.ne_zero;rw[irreducible_iff];refine ⟨fun u=>hp.ne_zero (hd ▸ natDegree_eq_zero_of_isUnit u),fun g h gh=>?_⟩
 have g0:g≠0:=fun e=>h0 (by simp[gh,e]);have qa:h≠0:=fun e=>h0 (by simp[gh,e])
 have hs:g.natDegree+h.natDegree=p:=by rw[<- natDegree_mul g0 qa,<- gh,hd]
 by_cases gd:g.natDegree=0
 . exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw[degree_eq_natDegree g0,gd];rfl))
 by_cases hd':h.natDegree=0
 . exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw[degree_eq_natDegree qa,hd'];rfl))
 exfalso;have dp:=pos_of_ne_zero gd;set l:=g.leadingCoeff;set g1:K[X]:=C l⁻¹*g;have lc:=leadingCoeff_ne_zero.mpr g0
 have gm:g1.Monic:=by rw[Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ lc]
 have dv:g1∣asP p a:=⟨C l*h,by rw[gh];dsimp[g1];rw[Yk (C l⁻¹),Yj,<- Yj (C l⁻¹),<- C_mul,inv_mul_cancel₀ lc,C_1,Yi]⟩
 let W:=AlgebraicClosure K;let i:K →+* W:=Y1 K W;let fi:=(asP p a).map i;let gi:=g1.map i
 have:CharP W p:=charP_of_injective_ringHom i.injective p;have:Fact p.Prime:=⟨hp⟩
 have fM:=hm.map i;have nm:=@natDegree_map_eq_of_injective _ _ _ _ i i.injective
 obtain ⟨r,hr⟩:=IsAlgClosed.exists_root fi (by rw[degree_eq_natDegree fM.ne_zero,nm,hd];exact_mod_cast hp.ne_zero)
 have re:r^p-r=i a:=sub_eq_zero.mp (by simpa[fi,asP,eval_map] using hr)
 let t:ZMod p →+* K:=ZQ dvd_rfl K;let sh (j:ZMod p):=r+i (t j);let aR:Multiset W:=(univ.image sh).val
 have le:aR<=fi.roots:=(Multiset.le_iff_subset (nodup _)).mpr fun y hy=>by rcases mem_image.mp (mem_val.mp hy) with ⟨j,_,rfl⟩;refine (mem_roots fM.ne_zero).mpr ?_;simp only[IsRoot,sh,asP,eval_map,eval₂_sub,eval₂_X_pow,eval₂_X,eval₂_C];rw[add_pow_char,<- Y7 i,<- Y7 t,ZMod.pow_card];linear_combination re
 have gR:gi.roots<=aR:=(Multiset.eq_of_le_of_card_le le ((card_roots' _).trans (by rw[nm,hd];change p<=(univ.image sh).card;rw[card_image_of_injective _ fun _ _ h=>t.injective (i.injective (add_left_cancel h)),card_univ,ZMod.card]))).symm ▸ roots.le_of_dvd fM.ne_zero (map_dvd i dv)
 have gS:=IsAlgClosed.splits gi;have gC:gi.roots.card=g.natDegree:=by rw[gS.natDegree_eq_card_roots.symm,nm,natDegree_C_mul (inv_ne_zero lc)]
 have se:∀ s:Multiset W,(∀ y∈s,∃ c:K,y=r+i c)->∃ c:K,s.sum=(s.card:W)*r+i c:=fun s=>Multiset.induction_on s (fun _=>⟨0,by simp⟩) fun y u ih m=>by obtain ⟨a,ha⟩:=m y (by simp);obtain ⟨b,hb⟩:=ih fun z hz=>m z (by simp[hz]);exact ⟨a+b,by rw[Multiset.sum_cons,ha,hb,Multiset.card_cons,cast_succ,Y6];ring⟩
 obtain ⟨c,hc⟩:=se gi.roots fun y hy=>by rcases mem_image.mp (mem_val.mp (mem_of_le gR hy)) with ⟨j,_,rfl⟩;exact ⟨t j,rfl⟩
 have dn:(g.natDegree:K)≠0:=fun e=>by have:=le_of_dvd dp ((CharP.cast_eq_zero_iff K p _).mp e);omega
 let x:K:=(g.natDegree:K)⁻¹*(-g1.nextCoeff-c)
 have ix:i x=r:=mul_left_cancel₀ (show (g.natDegree:W)≠0 from fun e=>dn (i.injective (by simpa using e))) (by rw[gC] at hc;have nx:gi.nextCoeff=i g1.nextCoeff:=(by rw[nextCoeff_of_natDegree_pos (by rw[nm,natDegree_C_mul (inv_ne_zero lc)];omega),nextCoeff_of_natDegree_pos (by rw[natDegree_C_mul (inv_ne_zero lc)];omega),nm,coeff_map]);rw[show (g.natDegree:W)*i x=i (-g1.nextCoeff-c) by rw[<- Ye i,<- Y5,mul_inv_cancel_left₀ dn],Y8,Y9,<- nx,gS.nextCoeff_eq_neg_sum_roots_of_monic (gm.map i)];linear_combination hc)
 exact hno x (i.injective (by rw[Y8,Y7,ix,re]))
end ASP
section AST
open MvPolynomial (X C aeval aeval_X aeval_C aeval_rename algHom_ext rename)
open Ideal.Quotient (mk mkₐ liftₐ)
open AdjoinRoot (of root liftAlgHom powerBasis')
section AST1
variable {K₀:Type*} [Y2 K₀] (p k:ℕ) (ψ:(j:Fin k)->ZZ (Fin j) K₀)
def _fJ:Ideal (ZZ (Fin k) K₀):=ZM (Set.range fun j:Fin k=>X j^p-X j-rename (Fin.castLE (Nat.le_of_lt j.isLt)) (ψ j))
abbrev _fH:=ZZ (Fin k) K₀⧸_fJ p k ψ
def _gu (j:Fin k):_fH p k ψ:=mk (_fJ p k ψ) (X j)
private lemma asR (j:Fin k):_gu p k ψ j^p-_gu p k ψ j=aeval (fun i:Fin j=>_gu p k ψ ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (ψ j):=by
 have hq:mkₐ K₀ (_fJ p k ψ) (X j^p-X j-rename (Fin.castLE (Nat.le_of_lt j.isLt)) (ψ j))=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span ⟨j,rfl⟩)
 have hc:(mkₐ K₀ (_fJ p k ψ)).comp (rename (Fin.castLE (Nat.le_of_lt j.isLt)))=aeval (fun i:Fin j=>_gu p k ψ ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩):=algHom_ext fun i=>by simp[_gu,Fin.castLE]
 exact sub_eq_zero.mp (by rw[<- aCF hc (ψ j)];simpa[_gu,Y8,Y7] using hq)
end AST1
def _e5 {K₀ S:Type*} [Y2 K₀] [Y2 S] [Algebra K₀ S] (p k:ℕ) (ψ:(j:Fin k)->ZZ (Fin j) K₀)
 (x:Fin k->S) (hx:∀ j:Fin k,x j^p-x j=Zr (fun i:Fin j=>x ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (ψ j)):_fH p k ψ →ₐ[K₀] S:=
 liftₐ (_fJ p k ψ) (aeval x) fun q hq=>by
  refine span_induction ?_ (by simp) (fun _ _ _ _ a b=>by simp[a,b]) (fun _ _ _ a=>by simp[a]) hq
  rintro _ ⟨j,rfl⟩;simp only[Y8,Y7,aeval_X,aeval_rename];change x j^p-x j-aeval (fun i:Fin j=>x ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (ψ j)=0;rw[<- hx j,sub_self]
section ASTi
variable {K:Type*} [Y2 K]
private lemma asE {S:Type*} [Y2 S] [Algebra K S] (p k:ℕ) (ψ:(j:Fin k)->MP (Fin j) K) {f g:_fH p k ψ →ₐ[K] S} (h:∀ j,f (_gu p k ψ j)=g (_gu p k ψ j)):f=g:=Ideal.Quotient.algHom_ext K (algHom_ext h)
private abbrev aI {k:ℕ} (ψ:(j:Fin (k+1))->MP (Fin j) K):(j:Fin k)->MP (Fin j) K:=fun j=>ψ j.castSucc
private def aT (p:ℕ) {k:ℕ} (ψ:(j:Fin (k+1))->MP (Fin j) K):_fH p k (aI ψ):=mk (_fJ p k (aI ψ)) (ψ (last k))
open Polynomial (eval₂ eval₂_sub eval₂_X_pow eval₂_X eval₂_C) in
private def aEq (p k:ℕ) (ψ:(j:Fin (k+1))->MP (Fin j) K):_fH p (k+1) ψ ≃ₐ[K] AdjoinRoot (asP p (aT p ψ)):=by
 let x:=_gu p k (aI ψ);let x':=_gu p (k+1) ψ;let xL:=x' (last k);let g:=asP p (aT p ψ);let R:=AdjoinRoot g;let I:=_fJ p k (aI ψ);let tR:=IsScalarTower.toAlgHom K (_fH p k (aI ψ)) R;let vs:Fin (k+1)->R:=lastCases (root g) fun i=>of g (x i)
 have hv (m:Fin (k+1)) (hm:m.1<k):vs m=of g (x ⟨m.1,hm⟩):=by cases m using lastCases with | last=>exact absurd hm (lt_irrefl _) | cast i=>simp[vs]
 have ca {n:ℕ} (hn:n<=k) (f:MP (Fin n) K →ₐ[K] _fH p k (aI ψ)) (hf:∀ i:Fin n,f (X i)=x ⟨i.1,by omega⟩):(aeval (fun i:Fin n=>vs ⟨i.1,by omega⟩):MP (Fin n) K →ₐ[K] R)=tR.comp f:=algHom_ext fun i=>by simp only[tR,aeval_X,coe_comp,comp_apply,IsScalarTower.coe_toAlgHom',hf];exact hv _ (Nat.lt_of_lt_of_le i.isLt hn)
 let fw:=_e5 p (k+1) ψ vs fun j=>
  lastCases (by simp only[vs,Fin.lastCases_last];have hr:eval₂ (of g) (root g) (ZG^p-ZG-ZH (aT p ψ))=0:=AdjoinRoot.eval₂_root g;simp only[eval₂_sub,eval₂_X_pow,eval₂_X,eval₂_C] at hr;rw[sub_eq_zero.mp hr];exact (aCF (ca le_rfl (mkₐ K I) fun _=>rfl) (ψ (last k))).symm)
  (fun i=>by simp only[vs,Fin.lastCases_castSucc];have hr:=Y3 (of g) (asR p k (aI ψ) i);simp only[Y8,Y7] at hr;rw[hr];exact (aCF (ca i.isLt.le (aeval fun m:Fin i=>x ⟨m.1,Nat.lt_trans m.isLt i.isLt⟩) fun _=>aeval_X _ _) (ψ i.castSucc)).symm) j
 let ic:=_e5 p k (aI ψ) (fun i=>x' i.castSucc) fun i=>asR p (k+1) ψ i.castSucc
 have hi i:ic (x i)=x' i.castSucc:=aeval_X _ i;have fl:fw xL=root g:=(by change aeval _ (X (last k))=_;simp[vs]);have fc i:fw (x' i.castSucc)=of g (x i):=(by change aeval _ (X i.castSucc)=_;simp[vs])
 let bw:=liftAlgHom g ic xL (by simp only[g,asP,eval₂_sub,eval₂_X_pow,eval₂_X,eval₂_C];have hc:ic.comp (mkₐ K I)=aeval fun i:Fin (last k)=>x' ⟨i.1,Nat.lt_trans i.isLt (last k).isLt⟩:=algHom_ext fun i=>(by rw[coe_comp,comp_apply,Ideal.Quotient.mkₐ_eq_mk,aeval_X];exact hi i);change xL^p-xL-ic (aT p ψ)=0;rw[show ic (aT p ψ)=_ from aCF hc (ψ (last k)),asR p (k+1) ψ (last k),sub_self])
 have bo r:bw (of g r)=ic r:=(by simp[bw,liftAlgHom]);have br:bw (root g)=xL:=(by simp[bw,liftAlgHom])
 refine ofAlgHom fw bw ?_ ?_
 . have hc:fw.comp ic=tR:=asE p k (aI ψ) fun i=>by rw[coe_comp,comp_apply,hi i,fc i];rfl
   exact AlgHom.coe_ringHom_injective (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext' (RingHom.ext fun r=>(Y3 fw (bo r)).trans (aCF hc r)) ((Y3 fw br).trans fl)))
 . exact asE p (k+1) ψ fun j=>lastCases ((Y3 bw fl).trans br) (fun i=>(Y3 bw (fc i)).trans ((bo _).trans (hi i))) j
end ASTi
private def fEq (k p:ℕ):(Fin (k+1)->Fin p) ≃ (Fin k->Fin p)×Fin p where
 toFun e:=(fun i=>e i.castSucc,e (last k));invFun q:=lastCases q.2 q.1
 left_inv e:=funext fun j=>lastCases (by simp) (fun _=>by simp) j;right_inv q:=by rcases q with ⟨_,_⟩;ext <;> simp
open Module.Basis (singleton singleton_apply reindex_apply) in
private def aBA {K:Type*} [Field K] {p:ℕ} (hp:2<=p):
 ∀ (k:ℕ) (ψ:(j:Fin k)->MP (Fin j) K),{b:Module.Basis (Fin k->Fin p) K (_fH p k ψ) // Nontrivial (_fH p k ψ)∧∀ e,b e=∏ j:Fin k,_gu p k ψ j^(e j).1}
 | 0,ψ=>let e0:=ofAlgHom (_e5 p 0 ψ Fin.elim0 fun j=>j.elim0) (ofId K _) (by ext) (asE p 0 ψ fun j=>j.elim0)
   ⟨(singleton (Fin 0->Fin p) K).map e0.symm.toLinearEquiv,e0.symm.injective.nontrivial,fun e=>by simp[e0,singleton_apply]⟩
 | k+1,ψ=>let ⟨bI,hI,hbI⟩:=aBA hp k (aI ψ);letI:Nontrivial (_fH p k (aI ψ)):=hI;let g:=asP p (aT p ψ);let pb:=powerBasis' (asM hp (aT p ψ))
   let bL:=pb.basis.reindex (finCongr (asD hp (aT p ψ)));let eq:=aEq p k ψ;let b:=((bI.smulTower bL).reindex (fEq k p).symm).map eq.symm.toLinearEquiv
   ⟨b,by have:Nontrivial (AdjoinRoot g):=⟨⟨bL ⟨0,by omega⟩,0,bL.ne_zero _⟩⟩;exact eq.symm.injective.nontrivial,fun e=>by
    let v:=bI fun i=>e i.castSucc;let u:=e (last k)
    have hl:bL u=root g^u.1:=by simp only[bL,reindex_apply];rw[pb.basis_eq_pow];rfl
    have hm:v•root g^u.1=of g v*root g^u.1:=Algebra.smul_def (A:=AdjoinRoot g) v _
    have rt:eq.symm (root g)=_gu p (k+1) ψ (last k):=eq.injective (by rw[apply_symm_apply];symm;change aeval _ (X _)=_;simp;rfl)
    have hf j:eq.symm (of g (_gu p k (aI ψ) j))=_gu p (k+1) ψ j.castSucc:=eq.injective (by rw[apply_symm_apply];symm;change aeval _ (X _)=_;simp;rfl)
    rw[show b e=eq.symm (v•bL u) by simp[b,fEq,v,u],hl,hm,Y5,Y7,show v=_ from hbI _,rt,map_prod,map_prod,prod_congr rfl fun j _=>by rw[Y7,Y7,hf j],Fin.prod_univ_castSucc]⟩
section AST2
variable {K₀:Type*} [Field K₀] {p:ℕ} (hp:2≤ p) (k:ℕ) (ψ:(j:Fin k)->ZZ (Fin j) K₀)
def _es:Module.Basis (Fin k->Fin p) K₀ (_fH p k ψ):=(aBA hp k ψ).1
lemma _co (e:Fin k->Fin p):_es hp k ψ e=∏ j:Fin k,_gu p k ψ j^(e j).1:=(aBA hp k ψ).2.2 e
end AST2
end AST
private lemma fDF {K A:Type*} [Field K] [Y2 A] [Algebra K A] [Module.Finite K A] [Yr A]:IsField A:=⟨exists_pair_ne A,Yk,fun {a} ha=>(LinearMap.injective_iff_surjective (f:=LinearMap.mulLeft K a)).mp (fun _ _ h=>mul_left_cancel₀ ha h) 1⟩
private lemma gZm {G:Type*} [Monoid G] {s:G} {m:ℕ} [NeZero m] (h:s^m=1) {a:ℕ} {b:ZMod m} (e:(a:ZMod m)=b):s^a=s^b.val:=by
 have r (n:ℕ):s^n=s^(n%m):=by
  conv_lhs=>rw[<- Nat.div_add_mod n m]
  rw[pow_add s,pow_mul s,h,one_pow,Yi]
 rw[r a,show a%m=b.val by rw[<- val_natCast,e]]
open Ideal.Quotient (mk mkₐ mk_surjective lift liftₐ maximal_ideal_iff_isField_quotient field) in
open RingHom (ker kerLift_injective injective_iff_ker_eq_bot) in
open Module.Finite (of_surjective of_restrictScalars_finite) in
private lemma cF {K S W L:Type*} [Field K] {p:ℕ} (hp:p.Prime) {k:ℕ} [Y2 S] [Algebra K S] [Module.Finite K S] (hdim:finrank K S<=p^k)
 [Field W] [Algebra K W] (f:S →ₐ[K] W) (s:S ≃ₐ[K] S) (hs:s^(p^k)=1) (hinj:Injective (fun i:ZMod (p^k)=>f.comp (s^i.val).toAlgHom))
 [Field L] [Algebra K L] (hL:1<finrank K L) (j:L →ₐ[K] S) (hst:∀ y,(s^p) (j y)=j y):IsField S/\finrank K S=p^k/\Injective f:=by
 classical
 let Z:=ZMod (p^k);have:NeZero (p^k):=⟨pow_ne_zero k hp.ne_zero⟩;have hF (I:Ideal S):=of_surjective (mkₐ K I).toLinearMap mk_surjective
 let F (i:Z):=f.comp (s^i.val).toAlgHom;have hd:=le_antisymm hdim (by simpa[Z,ZMod.card] using cFr F hinj);let kI (i:Z):=ker (F i).toRingHom
 have hM (i:Z):(kI i).IsMaximal:=by rw[maximal_ideal_iff_isField_quotient];have:Yr (S⧸kI i):=(kerLift_injective (F i).toRingHom).isDomain _;have:=hF (kI i);exact fDF (K:=K)
 let M:=univ.image kI;have mM {m} (hm:m∈M):m.IsMaximal:=by rcases mem_image.mp hm with ⟨i,_,rfl⟩;exact hM i
 let J:=⨅ m:M,m.1;let cR:=Ideal.quotientInfRingEquivPiQuotient (fun m:M=>m.1) fun a b e=>Ideal.isCoprime_iff_sup_eq.mpr ((mM a.2).coprime_of_ne (mM b.2) (Subtype.coe_ne_coe.mpr e))
 let cL:(S⧸J)≃ₗ[K]((m:M)->S⧸m.1):={cR with map_smul':=fun c x=>(by obtain ⟨r,rfl⟩:=mk_surjective x;ext m;change cR (c•mk J r) m=c•cR (mk J r) m;have hq (I:Ideal S):c•mk I r=mk I (Y1 K S c*r):=(by rw[Algebra.smul_def,Y5];rfl);rw[hq J];exact (hq m.1).symm)}
 let fb (m:Ideal S):=univ.filter (kI ·=m)
 have fL m (_:m∈M):(fb m).card<=finrank K (S⧸m):=by have:=hF m;let lF (i:fb m):(S⧸m) →ₐ[K] W:=liftₐ m (F i.1) fun a ha=>(by rwa [<- (mem_filter.mp i.2).2] at ha);simpa[Fintype.card_coe] using cFr lF fun a b h=>ZV (hinj (AlgHom.ext fun r=>aCF h (mk m r)))
 have sf:∑ m∈M,(fb m).card=p^k:=by simpa[fb,card_univ,Z,ZMod.card] using (card_eq_sum_card_fiberwise (s:=(univ:Finset Z)) (t:=M) (f:=kI) fun i _=>mem_image_of_mem kI (mem_univ i)).symm
 have fc:finrank K (S⧸J)=∑ m∈M,finrank K (S⧸m):=by have:∀ m:M,Module.Finite K (S⧸m.1):=fun m=>hF m.1;rw[cL.finrank_eq,finrank_pi_fintype,<- sum_coe_sort M]
 have fe m (hm:m∈M):(fb m).card=finrank K (S⧸m):=(sum_eq_sum_iff_of_le fL).mp (le_antisymm (sum_le_sum fL) (by have:=finrank_le_finrank_of_surjective (f:=(mkₐ K J).toLinearMap) mk_surjective;omega)) m hm
 let m0:=kI 0;have h0:m0∈M:=mem_image_of_mem kI (mem_univ 0);have:m0.IsMaximal:=hM 0
 obtain ⟨i0,hi,nd⟩:∃ i∈fb m0,¬(p∣i.val):=by
  by_contra h;push Not at h
  let _:Field (S⧸m0):=field m0;let j1:=(mkₐ K m0).comp j;let _:Algebra L (S⧸m0):=j1.toRingHom.toAlgebra;let _:IsScalarTower K L (S⧸m0):=IsScalarTower.of_algebraMap_eq fun c=>(j1.commutes c).symm
  let _:Algebra L W:=(f.comp j).toRingHom.toAlgebra;have:=hF m0;have:Module.Finite L (S⧸m0):=of_restrictScalars_finite K L _
  have sm (q:ℕ) y:(s^(p*q)) (j y)=j y:=by induction q with | zero=>simp | succ q ih=>rw[mul_succ,pow_add s];exact (Y3 (s^(p*q)) (hst y)).trans ih
  let lL (i:fb m0):(S⧸m0) →ₐ[L] W:={lift m0 (F i.1).toRingHom (fun a ha=>by rwa [<- (mem_filter.mp i.2).2] at ha) with commutes':=fun y=>(by obtain ⟨q,hq⟩:=h i.1 i.2;change f ((s^i.1.val) (j y))=f (j y);rw[hq,sm q y])}
  have:(fb m0).card<=finrank L (S⧸m0):=by simpa[Fintype.card_coe] using cFr lL fun a b e=>ZV (hinj (AlgHom.ext fun r=>aCF e (mk m0 r)))
  have:=finrank_mul_finrank K L (S⧸m0);have:=lt_mul_of_one_lt_left (finrank_pos (R:=L) (M:=S⧸m0)) hL;have:=fe m0 h0;omega
 have m1:∀ (n:ℕ) (x:S),(s^(n*i0.val)) x∈m0↔x∈m0:=fun n=>by induction n with | zero=>simp | succ n ih=>intro x;rw[succ_mul,pow_add s];exact (ih _).trans (by simpa[kI,F,m0] using show x∈kI i0↔x∈m0 by rw[(mem_filter.mp hi).2])
 have ka (q:Z):kI q=m0:=by
  obtain ⟨u,rfl⟩:Yq i0:=by rw[<- natCast_zmod_val i0];exact (ZMod.isUnit_iff_coprime i0.val (p^k)).mpr ((hp.coprime_iff_not_dvd.mpr nd).symm.pow_right k)
  ext x;change f ((s^q.val) x)=0↔x∈m0;rw[<- gZm hs (show (((q*(u⁻¹:Zˣ)).val*(u:Z).val:ℕ):Z)=q by rw[cast_mul,natCast_zmod_val,natCast_zmod_val,Yj,Units.inv_mul,Yh]),show ∀ y:S,f y=0↔y∈m0 from fun y=>by simp[m0,kI,F]];exact m1 _ x
 have mb:m0=⊥:=by
  have Jm:J=m0:=le_antisymm (iInf_le (fun m:M=>m.1) ⟨m0,h0⟩) (le_iInf fun m=>by rcases mem_image.mp m.2 with ⟨q,_,hq⟩;rw[<- hq,ka q])
  have:finrank K (S⧸J)=p^k:=by rw[fc,<- sf,sum_congr rfl fun m hm=>(fe m hm).symm]
  let mR:=m0.restrictScalars K;have:=finrank_quotient_add_finrank mR;have:finrank K (S⧸J)=finrank K (S⧸mR):=by rw[Jm];rfl
  have hb:mR=⊥:=finrank_eq_zero.mp (by omega);ext x;change x∈mR↔x∈(⊥:Ideal S);rw[hb];rfl
 have fi:Injective f:=(injective_iff_ker_eq_bot f.toRingHom).mpr (by rwa [show ker f.toRingHom=m0 by ext;simp[m0,kI,F]])
 have:Yr S:=Injective.isDomain f.toRingHom fi;exact ⟨fDF (K:=K),hd,fi⟩
end PartA
open PowerSeries
section PartB_LTE
variable {p:ℕ} (hp:p.Prime)
include hp
private lemma ppA {A:Type*} [Y2 A] (hpA:(p:A)=0) (x y:A):(x+y)^p=x^p+y^p:=by
 rw[add_pow];obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne_zero;rw[sum_range_succ,hm,sum_range_succ'];simp only[Nat.sub_self,Yp,Yh,Nat.choose_self,Nat.cast_one,Nat.sub_zero,Yi,Nat.choose_zero_right]
 rw[sum_eq_zero fun i hi=>by have:=mem_range.mp hi;obtain ⟨c,hc⟩:=hp.dvd_choose_self (Nat.succ_ne_zero i) (by omega);rw[show (m+1).choose (i+1)=p*c by rwa [<- Nat.succ_eq_add_one m,<- hm],cast_mul,hpA,Yg,Yf],Ym,add_comm]
private lemma prA {A:Type*} [Y2 A] (hpA:(p:A)=0) (r:ℕ) (x y:A):(x+y)^(p^r)=x^(p^r)+y^(p^r):=by induction r with | zero=>simp | succ r ih=>rw[Yn,pow_mul,ih,ppA hp hpA,<- pow_mul,<- pow_mul]
private lemma lSt {r:ℕ} (hpr:2<p^r) (a:ℕ):∃ c,(1+a*p^r)^p=1+(a+p*c)*p^(r+1):=by
 have qa:1<=r:=by by_contra h;have e:r=0:=(by omega);subst e;simp at hpr
 have hs:(1+a*p^r)^p=1+a*p^(r+1)+∑ i∈Ico 2 (p+1),(a*p^r)^i*p.choose i:=by rw[add_comm 1 (a*p^r),add_pow,(Nat.Ico_zero_eq_range (p+1)).symm,sum_eq_sum_Ico_succ_bot (show 0<p+1 by omega),sum_eq_sum_Ico_succ_bot (show 1<p+1 by have:=hp.two_le;omega)];simp only[Yp,one_pow,Yh,Nat.choose_zero_right,Yo,Nat.choose_one_right,Nat.cast_id];rw[show a*p^r*p=a*p^(r+1) by rw[Yn];ring,<- add_assoc]
 obtain ⟨c,hc⟩:p^(r+2)∣∑ i∈Ico 2 (p+1),(a*p^r)^i*p.choose i:=dvd_sum fun i hi=>by
  have:=mem_Ico.mp hi;by_cases hip:i=p
  . rw[hip,mul_pow,<- pow_mul];refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p ?_) _) _
    by_cases hp2:p=2
    . subst hp2;rcases r with _|_|r
      . omega
      . norm_num at hpr
      . omega
    . have:3<=p:=(by have:=hp.two_le;omega);nlinarith
  . rw[mul_pow,<- pow_mul];exact (pow_dvd_pow p (show r+2<=r*i+1 by nlinarith)).trans (by rw[Yn];exact mul_dvd_mul (dvd_mul_left _ _) (hp.dvd_choose_self (by omega) (by omega)))
 exact ⟨c,by rw[hs,hc,pow_succ'];ring⟩
private lemma lPp {e:ℕ} (hpe:2<p^(1+e)) (j:ℕ):∃ c,¬(p∣c)/\(1+p^(1+e))^(p^j)=1+c*p^(1+e+j):=by
 induction j with | zero=>exact ⟨1,hp.not_dvd_one,by simp⟩ | succ j ih=>obtain ⟨c,hc,hpw⟩:=ih;obtain ⟨c',hc'⟩:=lSt hp (lt_of_lt_of_le hpe (pow_le_pow_right hp.pos (show 1+e<=1+e+j by omega))) c;exact ⟨c+p*c',fun hd=>hc ((dvd_add_left (dvd_mul_right p c')).mp hd),by rw[Yn,pow_mul,hpw,hc',Nat.add_assoc]⟩
private lemma lLt {e k m:ℕ} (hpe:2<p^(1+e)) (hm0:0 < m) (hmk:m<p^k):∃ j < k,∃ b,¬(p∣b)/\(1+p^(1+e))^m=1+b*p^(1+e+j):=by
 let j:=m.factorization p;let a:=m/p^j;have ho:=Nat.ordProj_dvd m p;have qa:=mul_div_cancel' ho
 have hj:j<k:=by by_contra h;have:=le_of_dvd hm0 ((pow_dvd_pow p (by omega : k≤ j)).trans ho);omega
 have ha:¬(p∣a):=fun hpa=>by have:=(hp.pow_dvd_iff_le_factorization hm0.ne').mp (by rw[<- qa,Yn];exact mul_dvd_mul_left _ hpa);omega
 obtain ⟨c,hc,hpw⟩:=lPp hp hpe j;set P:=p^(1+e+j)
 obtain ⟨d,hd⟩:∃ d,(1+c*P)^a=1+(a*c+p*d)*P:=by
  induction a with | zero=>exact ⟨0,by simp⟩ | succ a ih=>
   obtain ⟨d,hd⟩:=ih;refine ⟨d+(a*c+p*d)*c*p^(e+j),?_⟩
   have qb:P*P=p*p^(e+j)*P:=Y3 (·*P) (by dsimp[P];rw[show 1+e+j=(e+j)+1 by omega,pow_succ'])
   rw[Yn,hd,show (1+(a*c+p*d)*P)*(1+c*P)=1+((a+1)*c+p*d)*P+(a*c+p*d)*c*(P*P) by ring,qb];ring
 exact ⟨j,hj,a*c+p*d,fun hd=>(hp.dvd_mul.mp ((dvd_add_left (dvd_mul_right p d)).mp hd)).elim ha hc,by rw[<- qa,pow_mul,hpw,hd]⟩
end PartB_LTE
section PartB_PS
private abbrev P1 (A:Type*) [Y2 A]:=ZW A
private abbrev P2 (A:Type*) [Y2 A]:=ZY (Fin 2) A
def _gy (A:Type*) [Y2 A]:ZY (Fin 2) A:=Zg 0+Zg 1+Zg 0*Zg 1
def _fx {K₀ A:Type*} [Y2 K₀] [Y2 A] [Algebra K₀ A] (F:ZY (Fin 2) K₀) (z:A⟦X⟧):ZY (Fin 2) A:=
 subst (_gy A) z-Zd ![subst (Zg 0) z,subst (Zg 1) z] F
def _eQ {K₀ A:Type*} [Y2 K₀] [Y2 A] [Algebra K₀ A] (p:ℕ) (mulP:K₀⟦X⟧) (z:A⟦X⟧):A⟦X⟧:=subst (X^p) z-subst z mulP
private abbrev c0:=@PowerSeries.coeff_zero_eq_constantCoeff
private abbrev scs:=@Z5
private abbrev ttS:=@MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
private lemma adE {d:ℕ} {q:ℕ×ℕ} (h:q∈HasAntidiagonal.antidiagonal d):q.1+q.2=d:=HasAntidiagonal.mem_antidiagonal.mp h
section PSH
variable {K A B:Type*} [Y2 K] [Y2 A] [Y2 B] [Algebra K A] [Algebra K B]
private lemma hs0 {f:P1 A} (h:constantCoeff f=0):HasSubst f:=HasSubst.of_constantCoeff_zero' h
private lemma _gU {σ τ:Type*} [Finite σ] {a:σ->ZY τ A} (h:∀ i,Zb (a i)=0):Zc a:=MvPowerSeries.hasSubst_of_constantCoeff_zero h
private lemma pP {p:ℕ} (h:(p:A)=0):(p:P1 A)=0:=by rw[<- Ye (C:A →+* P1 A),h,Ya]
private def gA (A:Type*) [Y2 A] (u:ℕ):P1 A:=(1+X:P1 A)^u-1
private lemma g0 (A:Type*) [Y2 A] (u:ℕ):constantCoeff (gA A u)=0:=by simp[gA]
private lemma gH (A:Type*) [Y2 A] (u:ℕ):HasSubst (gA A u):=hs0 (g0 A u)
private lemma cX {z:P1 A} (hz:constantCoeff z=0) (i:Fin 2):Zb (subst (Zg i:P2 A) z)=0:=constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) z hz
private lemma sG {τ:Type*} {a:ZY τ A} (ha:HasSubst a) (u:ℕ):subst a (gA A u)=(1+a)^u-1:=by dsimp[gA];rw[subst_sub ha,subst_pow ha,subst_add ha,subst_X ha,show subst a (1:P1 A)=1 by rw[<- coe_substAlgHom ha,Yb]]
private lemma pCg {f g:P1 A} {N:ℕ} (hf:∀ d≤ N,coeff d f=coeff d g):∀ (n:ℕ) {d:ℕ},d<=N->coeff d (f^n)=coeff d (g^n)
 | 0,_,_=>rfl
 | n+1,d,hd=>by rw[Yn,Yn,coeff_mul,coeff_mul];exact sum_congr rfl fun q hq=>by have:=adE hq;rw[pCg hf n (by omega),hf q.2 (by omega)]
private lemma sCg {g1 g2:P1 A} {f1 f2:P1 K} {N:ℕ} (hg1:constantCoeff g1=0) (hg2:constantCoeff g2=0) (hg:∀ d≤ N,coeff d g1=coeff d g2) (hf:∀ d≤ N,coeff d f1=coeff d f2):∀ d≤ N,coeff d (subst g1 f1)=coeff d (subst g2 f2):=fun d hd=>by
 rw[coeff_subst' (hs0 hg1),coeff_subst' (hs0 hg2)];refine finsum_congr fun n=>?_
 by_cases hn:n<=d
 . rw[hf n (hn.trans hd),pCg hg n hd]
 . rw[coeff_of_lt_order d (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_order_pow_of_constantCoeff_eq_zero n hg1)),coeff_of_lt_order d (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_order_pow_of_constantCoeff_eq_zero n hg2)),smul_zero,smul_zero]
private lemma sGA {p:ℕ} (hp:p.Prime) (hpA:(p:A)=0) (r b:ℕ) (hr:1<=r) {z:P1 A} (hz1:coeff 1 z=1):(∀ d<p^r,coeff d (subst (gA A (1+b*p^r)) z)=coeff d z)/\coeff (p^r) (subst (gA A (1+b*p^r)) z)=coeff (p^r) z+(b:A):=by
 set D:=p^r;let g:=gA A (1+b*D);have hc:constantCoeff g=0:=g0 A _;have hs:=gH A (1+b*D)
 have D2:2<=D:=by have h1:=pow_le_pow_right hp.pos hr;have:=hp.two_le;simp only[Yo] at h1;omega
 have fX (f:P1 A) {k d:ℕ} (hdk:d<=k):coeff d (f*X^k)=if d=k then coeff 0 f else 0:=by
  by_cases e:d=k
  . subst e;simpa using coeff_mul_X_pow f d 0
  . rw[if_neg e,coeff_mul];exact sum_eq_zero fun q hq=>by have:=adE hq;rw[coeff_X_pow,if_neg (by omega),Yf]
 have b1:∀ (n d:ℕ),d<=D->coeff d ((1+X^D:P1 A)^n)=if d=0 then 1 else if d=D then (n:A) else 0:=fun n=>by
  induction n with
  | zero=>intro d _;rw[Yp,coeff_one];split_ifs<;>first | omega | simp
  | succ n ih=>intro d hd;rw[Yn,mul_add,Yh,Y6,ih d hd,fX _ hd,ih 0 (zero_le D)];simp only[↓reduceIte,cast_succ];split_ifs<;>first | omega | ring
 have g1 d (hd:d<=D):coeff d g=if d=1 then 1 else if d=D then (b:A) else 0:=by
  rw[show g=(1+X^D)^b+(1+X^D)^b*X^1-1 by dsimp[g,gA];rw[pow_add,Yo,Yk b D,pow_mul,prA hp (pP hpA) r,one_pow,Yo];ring,Y8,Y6]
  cases d with | zero=>rw[b1 b 0 (zero_le D),fX _ (by omega),coeff_one];simp[show (0:ℕ)≠D by omega] | succ m=>rw[b1 b (m+1) hd,coeff_mul_X_pow _ 1 m,b1 b m (by omega),coeff_one];split_ifs<;>first | contradiction | omega | ring
 have gX d (hd:d<D):coeff d g=coeff d (X:P1 A):=by rw[g1 d (by omega),coeff_X];split_ifs<;>first | omega | rfl
 have gp n d (hd:d<=D):coeff d (g^(n+2))=coeff d ((X:P1 A)^(n+2)):=by
  rw[Yn g,Yn (X:P1 A),coeff_mul,coeff_mul];refine sum_congr rfl fun q hq=>?_
  have:=adE hq
  by_cases h2:q.2=0
  . rw[h2,c0,hc,constantCoeff_X,Yf,Yf]
  by_cases h1:q.1=0
  . rw[h1,c0,Y7,Y7,hc,constantCoeff_X,zero_pow (by omega),Yg,Yg]
  rw[pCg (N:=D-1) (fun i hi=>gX i (by omega)) (n+1) (by omega),gX q.2 (by omega)]
 let r0:P1 A:=z-C (coeff 0 z)-X
 have sr d (hd:d<=D):coeff d (subst g r0)=coeff d r0:=by
  conv_rhs=>rw[<- X_subst r0]
  rw[coeff_subst' hs,coeff_subst' (hs0 (constantCoeff_X (R:=A)))];refine finsum_congr fun n=>match n with | 0=>by simp[r0] | 1=>by simp[r0,hz1] | n+2=>by rw[gp n d hd]
 have sz d (hd:d<=D):coeff d (subst g z)=coeff d z+(if d=D then (b:A) else 0):=by
  have hz:z=C (coeff 0 z)+X+r0:=by dsimp[r0];ring
  have h1:subst g z=C (coeff 0 z)+g+subst g r0:=by
   conv_lhs=>rw[hz]
   rw[subst_add hs,subst_add hs,show subst g (C (coeff 0 z))=C (coeff 0 z) by rw[<- coe_substAlgHom hs];exact AlgHom.commutes _ _,subst_X hs]
  rw[h1,Y6,Y6,sr d hd,g1 d hd,show coeff d z=coeff d (C (coeff 0 z))+coeff d (X:P1 A)+coeff d r0 by rw[<- Y6,<- Y6,<- hz],coeff_X];split_ifs<;>first | omega | ring
 exact ⟨fun d hd=>by rw[sz d (by omega),if_neg (by omega),Yl],by simpa using sz D le_rfl⟩
private lemma mHD (φ:A →ₐ[K] B) (F:P2 K) {z:P1 A} (hz0:constantCoeff z=0):Zf φ.toRingHom (_fx F z)=_fx F (map φ.toRingHom z):=by
 have ha:Zc ![subst (Zg 0:P2 A) z,subst (Zg 1:P2 A) z]:=_gU fun i=>by fin_cases i<;>exact cX hz0 _
 dsimp only[_fx];rw[Y8,map_subst (HasSubst.of_constantCoeff_zero (by simp[_gy])) z,mMS φ ha F,show Zf φ.toRingHom (_gy A)=_gy B by dsimp[_gy];rw[Y6,Y6,Y5,MvPowerSeries.map_X,MvPowerSeries.map_X]]
 congr 2;funext i;fin_cases i<;>exact (map_subst (HasSubst.X (S:=A) _) z).trans (by rw[MvPowerSeries.map_X];rfl)
private lemma mMD (φ:A →ₐ[K] B) {p:ℕ} (hp:p≠0) (mulP:P1 K) {z:P1 A} (hz0:constantCoeff z=0):map φ.toRingHom (_eQ p mulP z)=_eQ p mulP (map φ.toRingHom z):=by
 dsimp[_eQ];rw[Y8];congr 1
 . change Zf φ.toRingHom (subst (X^p) z)=subst (X^p) (Zf φ.toRingHom z);rw[map_subst (h:=φ.toRingHom) (HasSubst.X_pow (R:=A) hp) z];exact Y3 (fun t=>subst t _) (by rw[Y7,map_X] : map φ.toRingHom (X^p:P1 A)=(X^p:P1 B))
 . exact mMS φ (hs0 hz0).const mulP
open MvPowerSeries (truncTotal coeff_truncTotal coeff_truncTotal_eq_ite truncTotal_subst constantCoeff_X) in
private lemma hCg (F:P2 K) {a b:P1 A} {N:ℕ} (ha:constantCoeff a=0) (hb:constantCoeff b=0) (hz:∀ m≤ N,coeff m a=coeff m b):∀ d:Fin 2 →₀ ℕ,d.degree<=N->Ze d (_fx F a)=Ze d (_fx F b):=by
 let X0:P2 A:=Zg 0;let X1:P2 A:=Zg 1
 have qa:truncTotal (N+1) a=truncTotal (N+1) b:=by
  ext d;rw[coeff_truncTotal_eq_ite,coeff_truncTotal_eq_ite];split_ifs with hd
  . have:d.degree=d ():=by rw[Finsupp.degree_apply];exact (sum_subset (subset_univ _) fun u _ hu=>Finsupp.notMem_support_iff.mp hu).trans (Fintype.sum_unique _)
    rw[show d=Finsupp.single () (d ()) from Finsupp.ext fun ()=>by simp];exact hz (d ()) (by omega)
  . rfl
 have htp (s:P2 A) (hs:Zb s=0):truncTotal (N+1) (subst s a)=truncTotal (N+1) (subst s b):=by
  change truncTotal (N+1) (Zd (fun _:Unit=>s) a)=truncTotal (N+1) (Zd (fun _:Unit=>s) b)
  conv_lhs=>rw[ttS (fun _=>hs)]
  conv_rhs=>rw[ttS (fun _=>hs)]
  rw[qa]
 have qb:truncTotal (N+1) (Zd ![subst X0 a,subst X1 a] F)=truncTotal (N+1) (Zd ![subst X0 b,subst X1 b] F):=by
  have h0 {u:P1 A} (hu:constantCoeff u=0) (i:Fin 2):Zb (![subst X0 u,subst X1 u] i)=0:=by fin_cases i<;>exact cX hu _
  conv_lhs=>rw[truncTotal_subst (h0 ha)]
  conv_rhs=>rw[truncTotal_subst (h0 hb)]
  congr 2;funext i;fin_cases i<;>simpa using Y3 MvPolynomial.toMvPowerSeries (htp _ (constantCoeff_X _))
 intro d hd;have h1:=Y3 (Zt d) (htp (_gy A) (by simp[_gy]));have h2:=Y3 (Zt d) qb
 rw[coeff_truncTotal _ (lt_succ_of_le hd),coeff_truncTotal _ (lt_succ_of_le hd)] at h1 h2;dsimp[_fx];rw[Y8,Y8,h1,h2]
private lemma mCg {p:ℕ} (hp:p.Prime) (hpA:(p:A)=0) (mulP:P1 K) (hm:∀ n,¬(p∣n)->coeff n mulP=0) {a b:P1 A} {N:ℕ} (ha:constantCoeff a=0) (hb:constantCoeff b=0) (hz:∀ m≤ N,coeff m a=coeff m b):∀ n≤ p*N,coeff n (_eQ p mulP a)=coeff n (_eQ p mulP b):=by
 let hr:P1 K:=mk fun k=>coeff (p*k) mulP
 have qa:mulP=subst (X^p) hr:=by
  ext n;rw[coeff_subst_X_pow hp.ne_zero];split_ifs with hd
  . simp only[hr,coeff_mk,Algebra.algebraMap_self,RingHom.id_apply,mul_div_cancel' hd]
  . exact hm n hd
 have hsb (z:P1 A) (hz0:constantCoeff z=0):subst z mulP=subst (z^p) hr:=by rw[qa,scs (HasSubst.X_pow hp.ne_zero) (hs0 hz0),subst_pow (hs0 hz0),subst_X (hs0 hz0)]
 let δ:P1 A:=a-b
 have qb:∀ k m,m<k*(N+1)->coeff m (δ^k)=0:=fun k=>by
  induction k with | zero=>simp | succ k ih=>
   intro m hm;rw[Yn,coeff_mul];exact sum_eq_zero fun q hq=>by
    have:=adE hq;by_cases h:q.2<=N
    . rw[show coeff q.2 δ=0 by simp[δ,hz _ h],Yf]
    . rw[ih q.1 (by nlinarith),Yg]
 have hzp n (hn:n<=p*N):coeff n (a^p)=coeff n (b^p):=by rw[show a=b+δ by dsimp[δ];ring,ppA hp (pP hpA),Y6,qb p n (by have:=hp.pos;nlinarith),Yl]
 intro n hn;dsimp[_eQ];rw[Y8,Y8,coeff_subst_X_pow hp.ne_zero,coeff_subst_X_pow hp.ne_zero,hsb a ha,hsb b hb,sCg (by simp[ha,hp.ne_zero]) (by simp[hb,hp.ne_zero]) hzp (fun _ _=>rfl) n hn]
 congr 1;split_ifs with hd
 . simp only[Algebra.algebraMap_self,RingHom.id_apply];exact hz (n/p) (div_le_of_le_mul (by omega))
 . rfl
open MvPowerSeries (subst_add subst_mul subst_sub subst_X subst_comp_subst_apply) in
private lemma hGA (F:P2 K) {z:P1 A} (hz0:constantCoeff z=0) (u:ℕ):_fx F (subst (gA A u) z)=Zd ![subst (Zg (0:Fin 2):P2 A) (gA A u),subst (Zg (1:Fin 2):P2 A) (gA A u)] (_fx F z):=by
 let X0:P2 A:=Zg 0;let X1:P2 A:=Zg 1;let qa:P2 A:=subst X0 (gA A u);let g1:P2 A:=subst X1 (gA A u);let gv:=![qa,g1]
 have qb:Zc gv:=_gU fun i=>by fin_cases i<;>exact cX (g0 A u) _
 have qe:=gH A u;have qf:HasSubst (_gy A):=HasSubst.of_constantCoeff_zero (by simp[_gy])
 have hc (a:P2 A) (ha:HasSubst a):Zd gv (subst a z)=subst (Zd gv a) z:=subst_comp_subst_apply ha.const qb z
 dsimp[_fx];rw[subst_sub qb];congr 1
 . rw[scs qe qf,hc _ qf];congr 1;rw[sG qf];dsimp[_gy];rw[subst_add qb,subst_add qb,subst_mul qb,subst_X qb,subst_X qb];simp only[gv,Matrix.cons_val_zero,Matrix.cons_val_one,qa,g1,X0,X1];rw[sG (HasSubst.X (S:=A) (0:Fin 2)),sG (HasSubst.X (S:=A) (1:Fin 2)),show (1+(Zg 0+Zg 1+Zg 0*Zg 1):P2 A)=(1+Zg 0)*(1+Zg 1) by ring,mul_pow];ring
 . have hX:Zc ![subst X0 z,subst X1 z]:=_gU fun i=>by fin_cases i<;>exact cX hz0 _
   rw[subst_comp_subst_apply hX qb];congr 1;funext i;fin_cases i<;>(change subst _ (subst (gA A u) z)=Zd gv (subst _ z);rw[scs qe (HasSubst.X _),hc _ (HasSubst.X _)];simp[X0,X1,gv,qa,g1,subst_X qb])
private lemma mGA {p:ℕ} (hp:p.Prime) (hpA:(p:A)=0) (mulP:P1 K) {z:P1 A} (hz0:constantCoeff z=0) (u:ℕ):_eQ p mulP (subst (gA A u) z)=subst (gA A u) (_eQ p mulP z):=by
 have hg:=gH A u;have qa:HasSubst (X^p:P1 A):=HasSubst.X_pow hp.ne_zero
 have qb:subst (X^p:P1 A) (gA A u)=(gA A u)^p:=by rw[sG qa];exact (eq_sub_of_add_eq (by rw[<- one_pow p,<- ppA hp (pP hpA),show gA A u+1=(1+X:P1 A)^u by simp[gA],<- pow_mul,Yk,pow_mul,ppA hp (pP hpA),one_pow])).symm
 dsimp[_eQ];rw[subst_sub hg,scs hg qa,qb,scs (R:=A) qa hg,subst_pow hg (X:P1 A),subst_X hg,scs (hs0 hz0) hg]
end PSH
end PartB_PS
section PartB_Tr
open Ideal.Quotient (mk mkₐ liftₐ mk_surjective eq_zero_iff_mem)
open MvPolynomial (aeval aeval_X aeval_C algHom_ext induction_on)
open MvPowerSeries (truncTotal coeff_truncTotal coeff_truncTotal_eq_ite)
section Tr1
variable (K₀:Type*) [Y2 K₀] (p e k:ℕ)
abbrev _gl:=ZZ (Fin (p^(k+e))) K₀
def _g4:(_gl K₀ p e k)⟦X⟧:=Z9 fun m=>if h:1<=m/\m<=p^(k+e) then Zw ⟨m-1,by omega⟩ else 0
private lemma uZ0:constantCoeff (_g4 K₀ p e k)=0:=by rw[<- c0];simp[_g4]
variable (F:ZY (Fin 2) K₀) (mulP:K₀⟦X⟧) (init:ℕ->K₀)
def _fB:Ideal (_gl K₀ p e k):=ZM ({q | ∃ (m:ℕ) (hm1:1<=m) (_:m<p^(1+e)) (hmN:m<=p^(k+e)),q=Zw ⟨m-1,by omega⟩-Zx (init m)}∪{q | ∃ d:Fin 2 →₀ ℕ,d.degree<=p^(k+e)/\q=Ze d (_fx F (_g4 K₀ p e k))}∪{q | ∃ n:ℕ,n<=p^(k+e+1)/\q=coeff n (_eQ p mulP (_g4 K₀ p e k))})
abbrev _er:=_gl K₀ p e k⧸_fB K₀ p e k F mulP init
def _gh:(_er K₀ p e k F mulP init)⟦X⟧:=map (mk (_fB K₀ p e k F mulP init)) (_g4 K₀ p e k)
lemma _bN:constantCoeff (_gh K₀ p e k F mulP init)=0:=by rw[<- c0];simp[_gh,_g4]
end Tr1
section Tr2
variable {K₀:Type*} [Y2 K₀] {p e k:ℕ} {F:ZY (Fin 2) K₀} {mulP:K₀⟦X⟧} {init:ℕ->K₀}
def _gN (m:ℕ) (hm1:1<=m) (hmN:m<=p^(k+e)):_er K₀ p e k F mulP init:=mk (_fB K₀ p e k F mulP init) (Zw ⟨m-1,by omega⟩)
lemma _cw {m:ℕ} (hm1:1<=m) (hmN:m<=p^(k+e)):coeff m (_gh K₀ p e k F mulP init)=_gN m hm1 hmN:=by simp[_gh,_g4,hm1,hmN,_gN]
lemma _eJ {m:ℕ} (hm1:1<=m) (hm:m<p^(1+e)) (hmN:m<=p^(k+e)):coeff m (_gh K₀ p e k F mulP init)=Y1 K₀ (_er K₀ p e k F mulP init) (init m):=by rw[_cw hm1 hmN];have hq:mk (_fB K₀ p e k F mulP init) (Zw ⟨m-1,by omega⟩-Zx (init m))=0:=eq_zero_iff_mem.mpr (subset_span (Or.inl (Or.inl ⟨m,hm1,hm,hmN,rfl⟩)));rw[Y8] at hq;exact sub_eq_zero.mp hq
lemma _dp {d:Fin 2 →₀ ℕ} (hd:d.degree<=p^(k+e)):Ze d (_fx F (_gh K₀ p e k F mulP init))=0:=by have h:=Y3 (Ze d) (mHD (mkₐ K₀ (_fB K₀ p e k F mulP init)) F (uZ0 K₀ p e k));rw[MvPowerSeries.coeff_map] at h;exact h.symm.trans (eq_zero_iff_mem.mpr (subset_span (Or.inl (Or.inr ⟨d,hd,rfl⟩))))
end Tr2
def _fD {K₀:Type*} [Y2 K₀] {p e k:ℕ} (hp:p.Prime) {F:ZY (Fin 2) K₀} {mulP:K₀⟦X⟧} {init:ℕ->K₀} (j:Fin k):_er K₀ p e k F mulP init:=_gN (p^(1+e+j.1)) (one_le_pow _ _ hp.pos) (pow_le_pow_right hp.pos (by omega))
lemma _cO {K₀:Type*} [Y2 K₀] {p e k:ℕ} (hp:p≠0) {F:ZY (Fin 2) K₀} {mulP:K₀⟦X⟧} {init:ℕ->K₀} {n:ℕ} (hn:n<=p^(k+e+1)):coeff n (_eQ p mulP (_gh K₀ p e k F mulP init))=0:=by have h:=Y3 (coeff n) (mMD (mkₐ K₀ (_fB K₀ p e k F mulP init)) hp mulP (uZ0 K₀ p e k));rw[coeff_map] at h;exact h.symm.trans (eq_zero_iff_mem.mpr (subset_span (Or.inr ⟨n,hn,rfl⟩)))
section Lift
variable {K₀ A:Type*} [Field K₀] {p e k:ℕ} (hp:p.Prime) [CharP K₀ p] [Y2 A] [Algebra K₀ A] {F:ZY (Fin 2) K₀} {mulP:K₀⟦X⟧} (h_mulP:∀ n:ℕ,¬(p∣n)->coeff n mulP=0) {init:ℕ->K₀} (z:A⟦X⟧) (hz0:constantCoeff z=0) (hinit:∀ m,1<=m->m<p^(1+e)->m<=p^(k+e)->coeff m z=Y1 K₀ A (init m)) (hhom:∀ d:Fin 2 →₀ ℕ,d.degree<=p^(k+e)->Ze d (_fx F z)=0) (hmul:∀ n:ℕ,n<=p^(k+e+1)->coeff n (_eQ p mulP z)=0)
def _dm:_er K₀ p e k F mulP init →ₐ[K₀] A:=by
 let ev:=aeval (R:=K₀) fun i:Fin (p^(k+e))=>coeff (i.1+1) z;let u:=map ev.toRingHom (_g4 K₀ p e k);have qb:(p:A)=0:=(by rw[<- Ye (Y1 K₀ A),CharP.cast_eq_zero K₀ p,Ya])
 have htr m (hm:m<=p^(k+e)):coeff m u=coeff m z:=by
  rw[coeff_map];by_cases h0:m=0
  . subst h0;simp[_g4,hz0]
  . have h1:1<=m:=pos_of_ne_zero h0;simp[_g4,h1,hm,ev,sub_add_cancel h1]
 have qa:constantCoeff u=0:=by rw[<- c0,htr 0 (zero_le _),c0,hz0]
 refine liftₐ (_fB K₀ p e k F mulP init) ev fun q hq=>?_
 refine span_induction ?_ (by simp) (fun _ _ _ _ a b=>by simp[a,b]) (fun _ _ _ a=>by simp[a]) hq
 rintro x ((⟨m,hm1,hm,hmN,rfl⟩ | ⟨d,hd,rfl⟩) | ⟨n,hn,rfl⟩)
 . simp only[Y8,ev,aeval_X,aeval_C,sub_add_cancel hm1];rw[hinit m hm1 hm hmN,sub_self]
 . have h:=Y3 (Ze d) (mHD ev F (uZ0 K₀ p e k));rw[MvPowerSeries.coeff_map] at h;change ev.toRingHom (Ze d (_fx F (_g4 K₀ p e k)))=0;rw[h,hCg F qa hz0 htr d hd,hhom d hd]
 . have h:=Y3 (coeff n) (mMD ev hp.ne_zero mulP (uZ0 K₀ p e k));rw[coeff_map] at h;change ev.toRingHom (coeff n (_eQ p mulP (_g4 K₀ p e k)))=0;rw[h,mCg hp qb mulP h_mulP qa hz0 htr n (by have:p^(k+e+1)=p*p^(k+e):=pow_succ' p _;omega),hmul n hn]
@[simp] lemma _bF (m:ℕ) (hm1:1<=m) (hmN:m<=p^(k+e)):_dm hp h_mulP z hz0 hinit hhom hmul (_gN m hm1 hmN)=coeff m z:=by change aeval (fun i:Fin (p^(k+e))=>coeff (i.1+1) z) (Zw ⟨m-1,by omega⟩)=_;simp[sub_add_cancel hm1]
end Lift
lemma _ab {K₀:Type*} [Field K₀] {p e k:ℕ} (hp:p.Prime) {F:ZY (Fin 2) K₀} {mulP:K₀⟦X⟧} {init:ℕ->K₀}
 (h_elim:∀ (m:ℕ) (hm1:1<=m) (hmN:m<=p^(k+e)),(¬∃ j:Fin k,m=p^(1+e+j.1))->_gN (F:=F) (mulP:=mulP) (init:=init) m hm1 hmN∈ZN K₀ {x | ∃ (r:ℕ) (hr1:1<=r) (hrN:r<=p^(k+e)),r < m/\x=_gN r hr1 hrN}):
 ZN K₀ (Set.range (_fD (K₀:=K₀) (e:=e) (k:=k) hp (F:=F) (mulP:=mulP) (init:=init)))=⊤:=by
 let S:=_er K₀ p e k F mulP init;let A:Subalgebra K₀ S:=adjoin K₀ (Set.range (_fD hp))
 have qa:∀ m (h1:1<=m) (hN:m<=p^(k+e)),_gN m h1 hN∈A:=fun m=>by
  induction m using ZT with | h m ih=>
   intro h1 hN;by_cases hex:∃ j:Fin k,m=p^(1+e+j.1)
   . rcases hex with ⟨j,rfl⟩;exact subset_adjoin ⟨j,rfl⟩
   . refine (adjoin_le_iff.mpr ?_) (h_elim m h1 hN hex);rintro _ ⟨r,hr1,hrN,hrm,rfl⟩;exact ih r hrm hr1 hrN
 have hq (q:_gl K₀ p e k):mk (_fB K₀ p e k F mulP init) q∈A:=by
  induction q using induction_on with | C c=>exact A.algebraMap_mem c | add _ _ a b=>rw[Y6];exact A.add_mem a b | mul_X _ i h=>rw[Y5];exact A.mul_mem h (by simpa[_gN,show (⟨(i.1+1)-1,by omega⟩:Fin (p^(k+e)))=i by ext;simp] using qa (i.1+1) (by omega) i.isLt)
 rw[eq_top_iff];intro x _;rcases mk_surjective x with ⟨q,rfl⟩;exact hq q
section AP
variable {K S:Type*} [Y2 K] [Y2 S] [Algebra K S] (f:S →ₐ[K] S)
private def aP:ℕ->(S →ₐ[K] S)
 | 0=>AlgHom.id K S
 | n+1=>f.comp (aP n)
private lemma aPA (m n:ℕ):(aP f m).comp (aP f n)=aP f (m+n):=by induction m with | zero=>simp[aP] | succ m h=>simp only[aP,AlgHom.comp_assoc,h,succ_add]
end AP
open AdjoinRoot (root powerBasis' liftAlgHom lift_root) in
lemma _ar {K₀ Ω:Type*} [Field K₀] {p e k:ℕ} (hp:p.Prime) [CharP K₀ p] (hpe:2<p^(1+e)) (hk:1<=k)
 {F:ZY (Fin 2) K₀} {mulP:K₀⟦X⟧} (h_mulP:∀ n:ℕ,¬(p∣n)->coeff n mulP=0) {init:ℕ->K₀} (h_init1:init 1=1)
 (h_gen:ZN K₀ (Set.range (_fD (K₀:=K₀) (e:=e) (k:=k) hp (F:=F) (mulP:=mulP) (init:=init)))=⊤)
 (ψ:(j:Fin k)->ZZ (Fin j) K₀)
 (h_AS:∀ j:Fin k,_fD (K₀:=K₀) (e:=e) (k:=k) hp (F:=F) (mulP:=mulP) (init:=init) j^p-_fD hp j=Zr (fun i:Fin j=>_fD hp ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (ψ j))
 (h_no_root:∀ x:K₀,x^p-x≠MvPolynomial.constantCoeff (ψ ⟨0,hk⟩)) [Field Ω] [Algebra K₀ Ω] (φ_real:_er K₀ p e k F mulP init →ₐ[K₀] Ω):
 IsField (_er K₀ p e k F mulP init)/\Module.finrank K₀ (_er K₀ p e k F mulP init)=p^k/\Function.Bijective (_e5 p k ψ (_fD hp) h_AS)/\ZO φ_real:=by
 let S:=_er K₀ p e k F mulP init;let z:=_gh K₀ p e k F mulP init;let pg:Fin k->S:=_fD hp;let j0:Fin k:=⟨0,hk⟩;let x0:=pg j0;let M:=p^(1+e);let N:=p^(k+e);let G u:=gA S u
 have pS:(p:S)=0:=(by rw[<- Ye (Y1 K₀ S),CharP.cast_eq_zero K₀ p,Ya]);have z0:=_bN K₀ p e k F mulP init;have z1:coeff 1 z=1:=(by rw[_eJ le_rfl (by omega) (one_le_pow _ _ hp.pos),h_init1,Yb]);have qa:=constantCoeff_subst_eq_zero (g0 S (1+M)) z z0
 have trE {f1 f2:S →ₐ[K₀] S} (h:∀ m (h1:1<=m) (hN:m<=N),f1 (_gN m h1 hN)=f2 (_gN m h1 hN)):f1=f2:=Ideal.Quotient.algHom_ext K₀ (algHom_ext fun i=>by simpa[_gN,show (⟨(i.1+1)-1,by omega⟩:Fin N)=i by ext;simp] using h (i.1+1) (by omega) i.isLt)
 let s1:S →ₐ[K₀] S:=_dm hp h_mulP (subst (G (1+M)) z) qa
  (fun m h1 hlt hN=>by rw[show 1+M=1+1*M by simp,(sGA hp pS (1+e) 1 (by omega) z1).1 m hlt];exact _eJ h1 hlt hN)
  (fun d hd=>by
   rw[hGA F z0];have hg0 (i:Fin 2):Zb (![subst (Zg 0:P2 S) (G (1+M)),subst (Zg 1:P2 S) (G (1+M))] i)=0:=by fin_cases i<;>exact cX (g0 S _) _
   have qb:truncTotal (N+1) (_fx F z)=0:=by
    ext e';rw[coeff_truncTotal_eq_ite];split_ifs with he'
    . exact _dp (lt_succ_iff.mp he')
    . rfl
   have ht:=ttS (k:=N+1) (f:=_fx F z) hg0;rw[qb,MvPolynomial.coe_zero] at ht
   conv_rhs at ht=>rw[<- MvPowerSeries.coe_substAlgHom (_gU hg0),Ya,Ya]
   have hc:=Y3 (Zt d) ht;rw[coeff_truncTotal _ (lt_succ_of_le hd),MvPolynomial.coeff_zero] at hc;exact hc)
  (fun n hn=>by rw[mGA hp pS mulP z0,sCg (g0 S _) (g0 S _) (fun _ _=>rfl) (f2:=(0:P1 S)) (fun d hd=>by rw[_cO hp.ne_zero hd,Ya]) n hn,show subst (G _) (0:P1 S)=0 by rw[<- coe_substAlgHom (gH S _),Ya],Ya])
 let r1:=s1.toRingHom
 have htr d (hd:d<=N):coeff d (map r1 z)=coeff d (subst (G (1+M)) z):=by
  rw[coeff_map];by_cases h0:d=0
  . subst h0;rw[c0,z0,Ya];exact qa.symm
  . have h1:1<=d:=pos_of_ne_zero h0;rw[_cw h1 hd];exact _bF hp h_mulP _ _ _ _ _ d h1 hd
 have qe:∀ n m (h1:1<=m) (hN:m<=N),aP s1 n (_gN m h1 hN)=coeff m (subst (G ((1+M)^n)) z):=fun n=>by
  induction n with
  | zero=>intro m h1 hN;rw[aP,id_apply,Yp,show G 1=X by simp[G,gA],X_subst,_cw h1 hN]
  | succ n ih=>intro m h1 hN;let v:=(1+M)^n;rw[aP,coe_comp,comp_apply,ih m h1 hN];have qf:coeff m (map r1 (subst (G v) z))=coeff m (subst (map r1 (G v)) (map r1 z)):=Y3 (coeff m) (map_subst (h:=r1) (gH S v) z);rw[coeff_map,show map r1 (G v)=G v by simp[G,gA]] at qf;change r1 (coeff m (subst (G v) z))=_;rw[qf,sCg (g0 S v) (g0 S v) (fun _ _=>rfl) htr m hN,scs (gH S _) (gH S v),show subst (G v) (G (1+M))=G ((1+M)^(n+1)) by rw[sG (gH S v)];dsimp[G,gA];rw[add_sub_cancel,<- pow_mul,Yn]]
 have qg:aP s1 (p^k)=AlgHom.id K₀ S:=by obtain ⟨c,_,hc⟩:=lPp hp hpe k;apply trE;intro m h1 hN;rw[qe (p^k) m h1 hN,hc,show 1+e+k=k+e+1 by omega,id_apply,(sGA hp pS (k+e+1) c (by omega) z1).1 m (lt_of_le_of_lt hN (pow_lt_pow_right hp.one_lt (by omega))),_cw h1 hN]
 have qi:=one_le_pow k p hp.pos;let s:=ofAlgHom (aP s1 1) (aP s1 (p^k-1)) (by rw[aPA,add_sub_of_le qi,qg]) (by rw[aPA,sub_add_cancel qi,qg])
 have spw (n:ℕ):(s^n).toAlgHom=aP s1 n:=by induction n with | zero=>rw[Yp];rfl | succ n ih=>rw[pow_succ'];change (aP s1 1).comp (s^n).toAlgHom=_;rw[ih];exact (aPA s1 1 n).trans (Y3 (aP s1) (add_comm 1 n))
 have qj:s^(p^k)=1:=coe_toAlgHom_injective ((spw (p^k)).trans qg)
 have shP {m b} (j:Fin k) (hu:(1+M)^m=1+b*p^(1+e+j.1)):(s^m) (pg j)=pg j+(b:S):=by change (s^m).toAlgHom (pg j)=_;rw[spw];dsimp[pg,_fD];rw[qe,hu,(sGA hp pS (1+e+j.1) b (by omega) z1).2,_cw (one_le_pow _ _ hp.pos) (pow_le_pow_right hp.pos (by omega))]
 have qk:Injective (fun i:ZMod (p^k)=>φ_real.comp (s^i.val).toAlgHom):=by
  have:NeZero (p^k):=⟨pow_ne_zero k hp.ne_zero⟩;have:CharP Ω p:=charP_of_injective_ringHom (Y1 K₀ Ω).injective p;intro a b h;by_contra ne;let d:ZMod (p^k):=b-a
  obtain ⟨j,hj,c,hc,hu⟩:=lLt hp hpe (pos_of_ne_zero fun e=>ne (sub_eq_zero.mp (show d=0 by rw[<- natCast_zmod_val d,e,cast_zero])).symm) (ZMod.val_lt d)
  let p0:=pg ⟨j,hj⟩;let x:=(s^a.val).symm p0;have q:=aCF h x;change φ_real ((s^a.val) x)=φ_real ((s^b.val) x) at q;have L:=(s^a.val).apply_symm_apply p0
  rw[L,show (s^b.val) x=(s^d.val) p0 by rw[<- gZm qj (show ((a.val+d.val:ℕ):ZMod (p^k))=b by rw[cast_add,natCast_zmod_val,natCast_zmod_val];dsimp[d];abel),add_comm a.val d.val,pow_add s];change (s^d.val) ((s^a.val) x)=_;rw[L],shP ⟨j,hj⟩ hu,Y6,Ye] at q;exact hc ((CharP.cast_eq_zero_iff Ω p c).mp (by linear_combination -q))
 let f:=_e5 p k ψ pg h_AS
 have fs:Surjective f:=by rw[<- range_eq_top,eq_top_iff,<- h_gen,adjoin_le_iff];rintro _ ⟨j,rfl⟩;exact ⟨_gu p k ψ j,aeval_X pg j⟩
 have fr:finrank K₀ (_fH p k ψ)=p^k:=by rw[finrank_eq_card_basis (_es hp.two_le k ψ),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
 have:Module.Finite K₀ (_fH p k ψ):=Module.Finite.of_basis (_es hp.two_le k ψ);have:Module.Finite K₀ S:=Module.Finite.of_surjective f.toLinearMap fs
 have dl:=(finrank_le_finrank_of_surjective (f:=f.toLinearMap) fs).trans fr.le;let qn:=MvPolynomial.constantCoeff (ψ j0);let qo:=asP p qn;let L1:=AdjoinRoot qo
 have:Fact (Irreducible qo):=⟨asI hp qn h_no_root⟩;let _:Field L1:=AdjoinRoot.instField
 have Ld:1<finrank K₀ L1:=by rw[(powerBasis' (asM hp.two_le qn)).finrank];simpa[powerBasis',asD hp.two_le qn] using hp.one_lt
 have e0:Polynomial.eval₂ (ofId K₀ S).toRingHom x0 qo=0:=by simp only[qo,asP,Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_X,Polynomial.eval₂_C];have h0:=h_AS j0;rw[show aeval (fun i:Fin j0=>pg ⟨i.1,Nat.lt_trans i.isLt hk⟩) (ψ j0)=Y1 K₀ S qn by rw[show ψ j0=Zx qn by ext m;have hm:m=0:=Finsupp.ext fun i=>i.elim0;subst hm;simp[qn,MvPolynomial.constantCoeff_eq],aeval_C]] at h0;change x0^p-x0-Y1 K₀ S qn=0;rw[h0,sub_self]
 let j1:=liftAlgHom qo (ofId K₀ S) x0 e0
 have st (y:L1):(s^p) (j1 y)=j1 y:=by obtain ⟨c,_,hc⟩:=lPp hp hpe 1;have h1:(s^p).toAlgHom.comp j1=j1:=AdjoinRoot.algHom_ext (by rw[coe_comp,comp_apply,show j1 (root qo)=x0 from lift_root e0];simpa[cast_mul,pS] using shP (m:=p) (b:=c*p) j0 (by rw[Yo] at hc;dsimp[M,j0];rw[hc,Yn];ring));exact aCF h1 y
 have hm:=cF hp dl φ_real s qj qk Ld j1 st;exact ⟨hm.1,hm.2.1,⟨(injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap) (fr.trans hm.2.1.symm)).mpr fs,fs⟩,hm.2.2⟩
end PartB_Tr
section PartC
def _f8 (p:ℕ):Subring _gk:=Subring.closure ({a4U,a6U}∪Set.range _gv∪{q | ∃ (n:ℕ),¬(p∣n)/\q=Zx ((n:ℚ)⁻¹)})
private lemma rtA {a b:ℕ} {x y:_gk} (hx:(a:_gk)*x∈_fT) (hy:(b:_gk)*y∈_fT):((a*b:ℕ):_gk)*(x+y)∈_fT:=by rw[cast_mul,show (a:_gk)*b*(x+y)=b*(a*x)+a*(b*y) by ring];exact _fT.add_mem (_fT.mul_mem (natCast_mem _ _) hx) (_fT.mul_mem (natCast_mem _ _) hy)
lemma _a2 (h_inj:∀ p:ℕ,p.Prime->∀ x∈_f8 p,(∀ n:ℕ,∃ z:ℤ,coeff n (_gw x)=(p:ℚ)*(z:ℚ))->∃ y∈_f8 p,x=Zx (p:ℚ)*y) (P:_gk) (hint:∀ n:ℕ,∃ z:ℤ,coeff n (_gw P)=(z:ℚ)):P∈_fT:=by
 classical
 let R:=_fT
 have ne (Q:_gk):∃ N:ℕ,0<N/\(N:_gk)*Q∈R:=by induction Q using Zh with | C q=>exact ⟨q.den,q.den_pos,by rw[<- Ye Zx,<- Y5,Yk,Rat.mul_den_eq_num,map_intCast];exact intCast_mem R q.num⟩ | add _ _ a b=>obtain ⟨N1,p1,m1⟩:=a;obtain ⟨N2,p2,m2⟩:=b;exact ⟨N1*N2,Nat.mul_pos p1 p2,rtA m1 m2⟩ | mul_X _ i h=>obtain ⟨N,pN,mN⟩:=h;exact ⟨N,pN,by rw[<- Yj];refine R.mul_mem mN ?_;fin_cases i <;> exact Subring.subset_closure (by simp[a4U,a6U])⟩
 let d:=Nat.find (ne P);have hd:0<d/\(d:_gk)*P∈R:=Nat.find_spec (ne P)
 have d1:d=1:=by
  by_contra h1;let p:=d.minFac;have hp:=Nat.minFac_prime h1;obtain ⟨q,hq⟩:p∣d:=Nat.minFac_dvd d;have qp:0<q:=pos_of_ne_zero fun e=>(by subst e;simp at hq;omega);have ql:q<d:=(by have:=hp.one_lt;nlinarith)
  obtain ⟨y,ym,ye⟩:=h_inj p hp ((d:_gk)*P) (Subring.closure_mono Set.subset_union_left hd.2) fun n=>by obtain ⟨z,hz⟩:=hint n;refine ⟨(q:ℤ)*z,?_⟩;rw[show _gw ((d:_gk)*P)=C (d:ℚ)*_gw P by rw[<- Ye Zx d,Y5,_gw,MvPolynomial.aeval_C];rfl,coeff_C_mul,hz,hq];push_cast;ring
  have yq:y=(q:_gk)*P:=by rw[hq,cast_mul,Yj,<- Ye Zx p] at ye;exact (mul_left_cancel₀ (show Zx (p:ℚ)≠0 from by rw[Ne,MvPolynomial.C_eq_zero,cast_eq_zero];exact hp.ne_zero) ye).symm
  have cp y (hy:y∈_f8 p):∃ u:ℕ,¬(p∣u)/\(u:_gk)*y∈R:=by
   induction hy using Subring.closure_induction with
   | mem x hx=>exact hx.elim (fun h=>⟨1,hp.not_dvd_one,by simpa[R,_fT] using Subring.subset_closure h⟩) fun ⟨n,hn,e⟩=>e ▸ ⟨n,hn,by rw[<- Ye Zx,<- Y5,mul_inv_cancel₀ (show (n:ℚ)≠0 from fun h=>hn (cast_eq_zero.mp h ▸ dvd_zero p)),Yb];exact R.one_mem⟩
   | zero=>exact ⟨1,hp.not_dvd_one,by simp[R.zero_mem]⟩ | one=>exact ⟨1,hp.not_dvd_one,by simp[R.one_mem]⟩
   | add _ _ _ _ a b=>obtain ⟨u,cu,mu⟩:=a;obtain ⟨v,cv,mv⟩:=b;exact ⟨u*v,fun d=>(hp.dvd_mul.mp d).elim cu cv,rtA mu mv⟩
   | neg _ _ a=>obtain ⟨u,cu,mu⟩:=a;exact ⟨u,cu,by rw[mul_neg];exact R.neg_mem mu⟩
   | mul x y _ _ a b=>obtain ⟨u,cu,mu⟩:=a;obtain ⟨v,cv,mv⟩:=b;exact ⟨u*v,fun d=>(hp.dvd_mul.mp d).elim cu cv,by rw[cast_mul,show (u:_gk)*v*(x*y)=(u*x)*(v*y) by ring];exact R.mul_mem mu mv⟩
  obtain ⟨u,hu,hum⟩:=cp _ (yq ▸ ym);let g:=Nat.gcd d (u*q);let A:=Nat.gcdA d (u*q);let B:=Nat.gcdB d (u*q)
  have bz:(g:_gk)=(d:_gk)*(A:_gk)+((u*q:ℕ):_gk)*(B:_gk):=by exact_mod_cast Nat.gcd_eq_gcd_ab d (u*q)
  refine Nat.find_min (ne P) ql ⟨qp,?_⟩
  rw[show q=g by dsimp[g];rw[hq,Nat.gcd_mul_right,hp.coprime_iff_not_dvd.mpr hu,Yi],show (g:_gk)*P=(A:_gk)*((d:_gk)*P)+(B:_gk)*(((u*q:ℕ):_gk)*P) by rw[bz];ring]
  exact R.add_mem (R.mul_mem (intCast_mem R _) hd.2) (R.mul_mem (intCast_mem R _) (by simpa[cast_mul,Yj] using hum))
 simpa[d1] using hd.2
end PartC
end
end Nr
end Mod4Section
section STateGlueCoreCompactlean
namespace Nn
open PowerSeries Finset
def _gr (p : ℕ) : Subring ℚ where
 carrier:={q : ℚ | q.den.Coprime p}
 zero_mem':=by simp
 one_mem':=by simp
 add_mem' hx hy:=Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd _ _) (hx.mul_left hy)
 neg_mem' hx:=by simpa using hx
 mul_mem' hx hy:=Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd _ _) (hx.mul_left hy)
lemma _cG (p : ℕ) (z : ℤ) : (z : ℚ)∈_gr p:=by
 change ((z : ℚ).den).Coprime p;simp
lemma _di {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) : (n : ℚ)⁻¹∈_gr p:=by
 have qb : n≠0:=fun h=>hn (h ▸ dvd_zero p)
 have qa : ((n : ℚ)⁻¹).num*(n : ℤ)=(((n : ℚ)⁻¹).den : ℤ):=by
  have hq : ((((n : ℚ)⁻¹).num*(n : ℤ) : ℤ) : ℚ)=(((n : ℚ)⁻¹).den : ℚ):=by
   push_cast;rw[<- Rat.mul_den_eq_num,mul_right_comm,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr qb),Yi]
  exact_mod_cast hq
 have h1 : ((n : ℚ)⁻¹).den ∣ ((n : ℚ)⁻¹).num.natAbs*n:=by
  have:=Y3 Int.natAbs qa;simp only[Int.natAbs_mul,Int.natAbs_natCast] at this;exact ⟨1,by omega⟩
 exact Nat.Coprime.coprime_dvd_left (((n : ℚ)⁻¹).reduced.symm.dvd_of_dvd_mul_left h1)
  (hp.coprime_iff_not_dvd.mpr hn).symm
private lemma _cP {p : ℕ} [Fact p.Prime] (z : _gr p) : (z.1.den : ZMod p)≠0:=fun h0 =>
 (Fact.out : p.Prime).not_dvd_one <| by
  have h:=Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff z.1.den p).mp h0) (dvd_refl p)
  rwa [z.2.gcd_eq_one] at h
private lemma _dg {p : ℕ} [Fact p.Prime] (z : _gr p) {a : ℤ} {d : ℕ}
  (hd : (d : ZMod p)≠0) (hq : z.1*d=a) :
  (z.1.num : ZMod p)*(z.1.den : ZMod p)⁻¹=(a : ZMod p)*(d : ZMod p)⁻¹:=by
 have hz : (z.1.num : ℤ)*d=(z.1.den : ℤ)*a:=by
  have h1 : (((z.1.num : ℤ)*d : ℤ) : ℚ)=(((z.1.den : ℤ)*a : ℤ) : ℚ):=by
   push_cast;rw[<- Rat.mul_den_eq_num,mul_right_comm,hq,Yk]
  exact_mod_cast h1
 have hm : (z.1.num : ZMod p)*(d : ZMod p)=(z.1.den : ZMod p)*(a : ZMod p):=by
  simpa[Int.cast_mul,Int.cast_natCast] using Y3 (Int.cast : ℤ->ZMod p) hz
 have qa:=_cP z
 field_simp;linear_combination hm
def _gW (p : ℕ) [Fact p.Prime] : _gr p →+* ZMod p where
  toFun x:=(x.1.num : ZMod p)*(x.1.den : ZMod p)⁻¹
  map_one':=by simp
  map_zero':=by simp
  map_mul' x y:=by
    have hx:=_cP x;have hy:=_cP y
    rw[_dg (x*y) (a:=x.1.num*y.1.num) (d:=x.1.den*y.1.den)
      (by push_cast;exact mul_ne_zero hx hy)
      (by change x.1*y.1*((x.1.den*y.1.den : ℕ) : ℚ)=_;push_cast
          calc x.1*y.1*(x.1.den*y.1.den)=(x.1*x.1.den)*(y.1*y.1.den):=by ring
            _=_:=by rw[Rat.mul_den_eq_num,Rat.mul_den_eq_num])]
    push_cast;field_simp
  map_add' x y:=by
    have hx:=_cP x;have hy:=_cP y
    rw[_dg (x+y) (a:=x.1.num*y.1.den+y.1.num*x.1.den) (d:=x.1.den*y.1.den)
      (by push_cast;exact mul_ne_zero hx hy)
      (by change (x.1+y.1)*((x.1.den*y.1.den : ℕ) : ℚ)=_;push_cast
          calc (x.1+y.1)*(x.1.den*y.1.den)=(x.1*x.1.den)*y.1.den+(y.1*y.1.den)*x.1.den:=by ring
            _=_:=by rw[Rat.mul_den_eq_num,Rat.mul_den_eq_num])]
    push_cast;field_simp
lemma _ew {p : ℕ} [Fact p.Prime] (z : ℤ) :
 _gW p ⟨(z : ℚ),_cG p z⟩=(z : ZMod p):=by simp[_gW]
lemma _ag {F : Type*} [Field F] {f : ZW F}
    (hf0 : constantCoeff f=0) (hfne : f≠0) :
    ZO (ZE f : Y0 F →ₐ[F] ZW F):=by
  rw[injective_iff_map_eq_zero];intro P hP;by_contra hPne;set m:=P.natTrailingDegree
  obtain ⟨Q,hQ⟩ : ZG^m ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr fun _=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
  have qa : P.coeff m≠0:=Polynomial.coeff_natTrailingDegree_ne_zero.mpr hPne
  have qb : Q.coeff 0≠0:=fun h0=>qa
    (by rw[hQ,Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,h0])
  have qe : ZE f Q=0 :=
    (mul_eq_zero.mp (by have:=Y3 (ZE f) hQ;simpa[hP] using this.symm)).resolve_left
      (pow_ne_zero m hfne)
  have qf : ∀ R : Y0 F,constantCoeff (ZE f R)=R.coeff 0:=fun R=>by
    induction R using Polynomial.induction_on' with
    | add _ _ h1 h2=>simp[h1,h2]
    | monomial n a=>cases n <;> simp[hf0,zero_pow]
  exact qb (by have:=qf Q;rw[qe,Ya] at this;exact this.symm)
lemma _d6 {F : Type*} [Field F] {p : ℕ} (hp : 2≤ p) (g : Y0 F)
    (hg0 : 0 < g.natDegree) (hndvd : ¬ p ∣ g.natDegree) :
    ∀ x : Ys (Y0 F),
      x^p - x≠Y1 (Y0 F) (Ys (Y0 F)) g:=by
  let ι:=Y1 (Y0 F) (Ys (Y0 F));intro x hx;obtain ⟨⟨u,v⟩,hxv⟩:=IsLocalization.surj (nonZeroDivisors (Y0 F)) x;have qf : v.1≠0:=nonZeroDivisors.ne_zero v.2
  have qa : u^p - u*v.1^(p - 1)=g*v.1^p:=by
    apply IsFractionRing.injective (Y0 F) (Ys (Y0 F));have qb:=Y3 (fun t=>t*ι v.1^p) hx
    have h1 : x^p*ι v.1^p=ι u^p:=by rw[<- mul_pow];exact Y3 (·^p) hxv
    have h2 : x*ι v.1^p=ι u*ι v.1^(p - 1):=by
      rw[show ι v.1^p=ι v.1*ι v.1^(p - 1) by rw[<- pow_succ',Nat.sub_add_cancel (by omega)],
        <- Yj];exact Y3 (·*ι v.1^(p - 1)) hxv
    rw[sub_mul,h1,h2] at qb;simpa only [Y8,Y5,Y7] using qb
  have qe : g≠0:=fun h=>by subst h;simp at hg0
  have qg : (g*v.1^p).natDegree=g.natDegree+p*v.1.natDegree:=by
    rw[ZA qe (pow_ne_zero p qf),ZB]
  by_cases hu : u=0
  . subst hu;simp only[zero_pow (by omega : p≠0),Yg,sub_self] at qa
    exact mul_ne_zero qe (pow_ne_zero p qf) qa.symm
  . by_cases hlt : v.1.natDegree < u.natDegree
    . have h1 : (u*v.1^(p - 1)).natDegree < (u^p).natDegree:=by
        rw[ZA hu (pow_ne_zero _ qf),ZB,ZB]
        have : p=1+(p - 1):=by omega
        nlinarith
      have hdeg:=Y3 Polynomial.natDegree qa;rw[Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1,ZB,qg] at hdeg
      exact hndvd ⟨u.natDegree - v.1.natDegree,by rw[Nat.mul_sub_left_distrib];omega⟩
    . have qi : u.natDegree≤ v.1.natDegree:=not_lt.mp hlt
      have qj : (u^p - u*v.1^(p - 1)).natDegree≤ p*v.1.natDegree :=
        Y4 (Polynomial.natDegree_sub_le _ _) (max_le (by rw[ZB];nlinarith)
          (by rw[ZA hu (pow_ne_zero _ qf),ZB]
              have : p=1+(p - 1):=by omega
              nlinarith))
      have hdeg:=Y3 Polynomial.natDegree qa;rw[qg] at hdeg;omega
lemma _c7 {T₀ R : Type*} [Y2 T₀] [Y2 R] [Algebra T₀ R]
    {p : ℕ} (hp : 2≤ p) (k : ℕ) (y : Fin k->R)
    (ψ : (j : Fin k)->ZZ (Fin j) T₀)
    (hAS : ∀ j : Fin k,y j^p - y j =
      Zq (Y1 T₀ R) (fun i : Fin j=>y ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (ψ j)) :
    ∀ u∈ZN T₀ (Set.range y),
      ∃ t : (Fin k->Fin p)->T₀,
        u=∑ d : Fin k->Fin p,Y1 T₀ R (t d)*∏ j : Fin k,y j^(d j).1:=by
  induction k with
  | zero =>
    intro u hu;rw[Set.range_eq_empty_iff.mpr inferInstance,Algebra.adjoin_empty] at hu;obtain ⟨c,rfl⟩:=Algebra.mem_bot.mp hu;refine ⟨fun _=>c,?_⟩
    rw[show (univ : Finset (Fin 0->Fin p))={Fin.elim0} from by ext d;simp[ZP d Fin.elim0,ZP Fin.elim0 default],
      sum_singleton];simp
  | succ k ih =>
    let y' : Fin k->R:=fun j=>y j.castSucc
    let A' : Subalgebra T₀ R:=ZN T₀ (Set.range y')
    let M : Submodule T₀ R :=
      { carrier:={u | ∃ c : Fin p->A',u=∑ r : Fin p,(c r : R)*y (Fin.last k)^r.1}
        add_mem':=by rintro _ _ ⟨ca,rfl⟩ ⟨cb,rfl⟩;exact ⟨fun r=>ca r+cb r,by rw[<- sum_add_distrib];exact sum_congr rfl fun _ _=>by push_cast;ring⟩
        zero_mem':=⟨fun _=>0,by simp⟩
        smul_mem':=by rintro s _ ⟨ca,rfl⟩;exact ⟨fun r=>s • ca r,by rw[smul_sum];exact sum_congr rfl fun _ _=>by simp only[Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap];ring⟩ }
    have qk : ∀ (r₀ : Fin p) (a : A'),(a : R)*y (Fin.last k)^r₀.1∈M:=fun r₀ a =>
      ⟨fun r=>if r=r₀ then a else 0,by rw[sum_eq_single r₀] <;> simp_all⟩
    have qf : ∀ a∈A',a∈M:=fun a ha=>by simpa using qk ⟨0,by omega⟩ ⟨a,ha⟩
    have qa : Zq (Y1 T₀ R)
        (fun i : Fin k=>y ⟨i.1,Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) (ψ (Fin.last k))∈A':=by
      induction (ψ (Fin.last k)) using Zh with
      | C c=>simp[A'.algebraMap_mem c]
      | add _ _ h1 h2=>simp[A'.add_mem h1 h2]
      | mul_X _ i h1=>rw[Zl,Zn];exact A'.mul_mem h1 (Algebra.subset_adjoin ⟨i,rfl⟩)
    have qb : y (Fin.last k)^p∈M:=by
      rw[show y (Fin.last k)^p=y (Fin.last k)+_ from by rw[add_comm];exact eq_add_of_sub_eq (hAS (Fin.last k))]
      exact M.add_mem (by simpa using qk ⟨1,by omega⟩ 1) (qf _ qa)
    have qe : ∀ u∈M,u*y (Fin.last k)∈M:=by
      rintro _ ⟨c,rfl⟩;rw[sum_mul];refine M.sum_mem fun r _=>?_;rw[Yj,<- Yn]
      by_cases hlt : r.1+1 < p
      . exact qk ⟨r.1+1,hlt⟩ (c r)
      . rw[show r.1+1=p by omega];obtain ⟨cp,hcp⟩:=qb
        exact ⟨fun s=>c r*cp s,by rw[hcp,mul_sum];exact sum_congr rfl fun _ _=>by push_cast;ring⟩
    have qg : ∀ u∈M,∀ v∈M,u*v∈M:=by
      rintro u hu _ ⟨cv,rfl⟩;rw[mul_sum];refine M.sum_mem fun r _=>?_
      have qi : ∀ n,∀ w∈M,w*y (Fin.last k)^n∈M:=fun n=>by
        induction n with | zero=>intro w hw;simpa using hw | succ n ihn=>intro w hw;rw[Yn,<- Yj];exact qe _ (ihn w hw)
      rw[show u*((cv r : R)*y (Fin.last k)^r.1)=((cv r : R)*u)*y (Fin.last k)^r.1 by ring]
      obtain ⟨cu,rfl⟩:=hu
      exact qi r.1 _ ⟨fun s=>cv r*cu s,by rw[mul_sum];exact sum_congr rfl fun _ _=>by push_cast;ring⟩
    have qj : ∀ u∈ZN T₀ (Set.range y),u∈M:=fun u hu=>by
      induction hu using Algebra.adjoin_induction with
      | mem _ hx=>obtain ⟨j,rfl⟩:=hx;refine Fin.lastCases (by simpa using qk ⟨1,by omega⟩ 1) (fun i=>qf _ (Algebra.subset_adjoin ⟨i,rfl⟩)) j
      | algebraMap c=>exact qf _ (A'.algebraMap_mem c)
      | add _ _ _ _ h1 h2=>exact M.add_mem h1 h2
      | mul _ _ _ _ h1 h2=>exact qg _ h1 _ h2
    intro u hu;obtain ⟨c,rfl⟩:=qj u hu
    choose tr htr using fun r : Fin p=>ih y' (fun j=>ψ j.castSucc) (fun j=>hAS j.castSucc) (c r).1 (c r).2
    refine ⟨fun d=>tr (d (Fin.last k)) (fun j=>d j.castSucc),?_⟩
    let e : (Fin (k+1)->Fin p) ≃ Fin p × (Fin k->Fin p) :=
      ⟨fun d=>(d (Fin.last k),fun j=>d j.castSucc),fun q=>Fin.snoc q.2 q.1,
       fun d=>by ext j;refine Fin.lastCases ?_ ?_ j <;> simp,fun ⟨_,_⟩=>by ext <;> simp⟩
    rw[<- e.symm.sum_comp,Fintype.sum_prod_type];refine sum_congr rfl fun r _=>?_;rw[htr r,sum_mul]
    refine sum_congr rfl fun d' _=>?_
    simp only[e,Equiv.coe_fn_symm_mk,Fin.snoc_last,Fin.snoc_castSucc,Fin.prod_univ_castSucc,y'];ring
lemma _a6
  {T₀ K₀ R S Ω : Type*} [Y2 T₀] [Yr T₀] [Field K₀] [Algebra T₀ K₀]
  [IsFractionRing T₀ K₀] [Y2 R] [Algebra T₀ R]
  [Y2 S] [Algebra K₀ S] [Field Ω] [Algebra K₀ Ω]
  {p k : ℕ} (ρ : R →+* Ω)
  (hρ_base : ∀ t : T₀,ρ (Y1 T₀ R t)=Y1 K₀ Ω (Y1 T₀ K₀ t))
  (y : Fin k->R) (t : (Fin k->Fin p)->T₀) {u : R}
  (hu : u=∑ d : Fin k->Fin p,Y1 T₀ R (t d)*∏ j : Fin k,y j^(d j).1)
  (hρu : ρ u=0) (φ : S →ₐ[K₀] Ω) (hφ_inj : ZO φ)
  (b : Module.Basis (Fin k->Fin p) K₀ S)
  (hb : ∀ d : Fin k->Fin p,φ (b d)=∏ j : Fin k,ρ (y j)^(d j).1) : u=0:=by
 let s : S:=∑ d : Fin k->Fin p,(Y1 T₀ K₀ (t d)) • b d
 have qa : φ s=0:=by
  rw[Yc]
  have ht : ∀ d,φ ((Y1 T₀ K₀ (t d)) • b d)=ρ (Y1 T₀ R (t d)*∏ j,y j^(d j).1):=fun d=>by
   rw[map_smul,Algebra.smul_def,hb d,Y5,map_prod,hρ_base];congr 1;exact prod_congr rfl fun _ _=>(Y7 _ _ _).symm
  simp_rw[ht,<- Yc,<- hu,hρu]
 have qb : s=0:=hφ_inj (by rw[qa,Ya])
 rw[hu];refine sum_eq_zero fun d _=>?_
 have qe : t d=0:=IsFractionRing.injective T₀ K₀ <| by
  rw[Ya];have hc:=Y3 (fun v=>b.repr v d) qb
  simpa[s,Module.Basis.repr_self,Finsupp.single_apply] using hc
 rw[qe,Ya,Yg]
end Nn
end STateGlueCoreCompactlean
section STateGlueBridgeCompactlean
namespace Nm
open PowerSeries Finset Ns Nn OMA.S_arxiv_2607_27702
private lemma _cH {f : ZW ℚ} (hf : f∈No.G) (n : ℕ) :
  ∃ z : ℤ,coeff n f=(z : ℚ):=by
 let I:=(Z8 (Int.castRingHom ℚ)).range
 have hi : ∀ m,macMahonVariable m∈I:=fun m =>
  ⟨Z9 fun k=>if m ∣ k then ((k / m : ℕ) : ℤ) else 0,by
   ext k;simp only[coeff_map,macMahonVariable,coeff_mk];split_ifs <;> simp only[Int.cast_natCast,Int.cast_zero,eq_intCast]⟩
 have qa : No.G≤ I:=Subring.closure_le.mpr <| by
  rintro _ ⟨r,rfl⟩
  choose z hz using fun k=>show ∃ z : ℤ,coeff k (macMahon (r+1))=(z : ℚ) from by
   have hs : (∑ s∈(Icc 1 k).powersetCard (r+1),∏ m∈s,macMahonVariable m)∈I :=
    I.sum_mem fun s _=>I.prod_mem fun m _=>hi m
   obtain ⟨g,hg⟩:=hs
   exact ⟨coeff k g,by rw[macMahon,coeff_mk,<- hg,coeff_map];rfl⟩
  exact ⟨Z9 z,by ext k;simpa using (hz k).symm⟩
 obtain ⟨g,hg⟩:=qa hf
 exact ⟨coeff n g,by rw[<- hg,coeff_map];rfl⟩
lemma _dx {p : ℕ} (hp : p.Prime) {x : _gk} (hx : x∈Nr._f8 p) :
    ∀ n : ℕ,coeff n (_gw x)∈_gr p:=by
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with (hy | ⟨m,rfl⟩) | ⟨m,hm,rfl⟩
    . intro n;obtain ⟨z,hz⟩:=_cH (No._bB y (Subring.subset_closure (Or.inl hy))) n
      rw[hz];exact _cG p z
    . intro n;obtain ⟨z,hz⟩:=_cH (No._bB (_gv m) (Subring.subset_closure (Or.inr ⟨m,rfl⟩))) n
      rw[hz];exact _cG p z
    . intro n;rw[show _gw (Zx ((m : ℚ)⁻¹))=C ((m : ℚ)⁻¹) from by rw[_gw,MvPolynomial.aeval_C];rfl,coeff_C]
      split_ifs;exact _di hp hm;exact (_gr p).zero_mem
  | zero=>intro n;simp[(_gr p).zero_mem]
  | one=>intro n;rw[Yb,coeff_one];split_ifs;exact (_gr p).one_mem;exact (_gr p).zero_mem
  | add _ _ _ _ h1 h2=>intro n;rw[Y6,Y6];exact (_gr p).add_mem (h1 n) (h2 n)
  | neg _ _ h1=>intro n;rw[Y9,Y9];exact (_gr p).neg_mem (h1 n)
  | mul _ _ _ _ h1 h2=>intro n;rw[Y5,coeff_mul];exact (_gr p).sum_mem fun d _=>(_gr p).mul_mem (h1 d.1) (h2 d.2)
def _hO (p : ℕ) [Fact p.Prime] :
  Nr._f8 p →+* ZW (ZMod p) where
 toFun x:=Z9 fun n=>_gW p ⟨coeff n (_gw x.1),_dx Fact.out x.2 n⟩
 map_zero':=by ext n;simp only[coeff_mk,Ya];exact Ya (_gW p)
 map_one':=by
  ext n;rw[coeff_mk,coeff_one];split_ifs with hn
  . subst hn;rw[show (⟨coeff 0 (_gw (1 : Nr._f8 p).1),_⟩ : _gr p)=1 from ZV (by simp),Yb]
  . rw[show (⟨coeff n (_gw (1 : Nr._f8 p).1),_⟩ : _gr p)=0 from ZV (by change coeff n (_gw 1)=0;rw[Yb,coeff_one,if_neg hn]),Ya]
 map_add' x y:=by
  ext n;simp only[coeff_mk,Y6];rw[<- Y6 (_gW p)]
  congr 1;exact ZV (by change coeff n (_gw (x.1+y.1))=coeff n (_gw x.1)+coeff n (_gw y.1);rw[Y6,Y6])
 map_mul' x y:=by
  ext n;simp only[coeff_mk,coeff_mul];simp_rw[<- Y5 (_gW p)];rw[<- Yc (_gW p)]
  congr 1;exact ZV (by change coeff n (_gw (x.1*y.1))=_;rw[Y5,coeff_mul];push_cast;rfl)
abbrev _gA (p : ℕ):=Nr._f8 p ⧸ ZM {(p : Nr._f8 p)}
def _fY (p : ℕ) [Fact p.Prime] : _gA p →+* ZW (ZMod p) :=
 ZJ (ZM {(p : Nr._f8 p)}) (_hO p) fun x hx=>by
  obtain ⟨y,rfl⟩:=Ideal.mem_span_singleton.mp hx;rw[Y5,Ye,<- Ye C p,CharP.cast_eq_zero,Ya,Yg]
lemma _f3 (p : ℕ) [Fact p.Prime] (x : Nr._f8 p) :
 _fY p (ZK _ x)=_hO p x:=rfl
instance charP_Rbar (p : ℕ) [Fact p.Prime] : CharP (_gA p) p:=by
 refine ⟨fun n=>⟨fun hn=>?_,fun ⟨k,hk⟩=>?_⟩⟩
 . have h1:=Y3 (fun f=>coeff 0 (_fY p f)) hn
   rw[Ye,Ya,Ya,<- Ye C n,coeff_C,if_pos rfl] at h1;exact (ZMod.natCast_eq_zero_iff n p).mp h1
 . subst hk;rw[Nat.cast_mul,show (p : _gA p)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),Yg]
lemma _cR (p : ℕ) : a4U∈Nr._f8 p:=Subring.subset_closure (Or.inl (Or.inl (Or.inl rfl)))
lemma _cT (p : ℕ) : a6U∈Nr._f8 p:=Subring.subset_closure (Or.inl (Or.inl (Or.inr rfl)))
lemma _cq (p m : ℕ) : _gv m∈Nr._f8 p:=Subring.subset_closure (Or.inl (Or.inr ⟨m,rfl⟩))
def _gs (p : ℕ) : _gA p:=ZK _ ⟨a4U,_cR p⟩
def _gt (p : ℕ) : _gA p:=ZK _ ⟨a6U,_cT p⟩
def _gM (p m : ℕ) : _gA p:=ZK _ ⟨_gv m,_cq p m⟩
def _hR (p : ℕ) : ZW (_gA p):=Z9 (_gM p)
lemma _aG (p : ℕ) [Fact p.Prime] :
  constantCoeff (_fY p (_gs p))=0:=by
 rw[<- coeff_zero_eq_constantCoeff,_gs,_f3,_hO,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk]
 have h0 : (⟨coeff 0 (_gw a4U),_dx Fact.out (_cR p) 0⟩ : _gr p)=0 :=
  ZV (by change coeff 0 (_gw a4U)=0;rw[_fr,a4q,coeff_C_mul,Y8,coeff_one,if_pos rfl,eisenstein,coeff_mk,if_pos rfl];ring)
 rw[h0,Ya]
lemma _bo (p : ℕ) [Fact p.Prime] :
  coeff 1 (_fY p (_gs p))=(5 : ZMod p):=by
 rw[_gs,_f3,_hO,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk]
 have h5 : (⟨coeff 1 (_gw a4U),_dx Fact.out (_cR p) 1⟩ : _gr p) =
   ⟨((5 : ℤ) : ℚ),_cG p 5⟩ :=
  ZV (by change coeff 1 (_gw a4U)=5;rw[_fr,a4q,coeff_C_mul,Y8,coeff_one,if_neg (by decide),eisenstein,coeff_mk,if_neg (by decide)];norm_num)
 rw[h5,_ew];norm_cast
lemma _aa {p : ℕ} [Fact p.Prime] (h5 : (5 : ZMod p)≠0) :
  ZO (ZE (_fY p (_gs p)) :
   Y0 (ZMod p) →ₐ[ZMod p] ZW (ZMod p)) :=
 _ag (_aG p) fun h =>
  h5 (by have:=Y3 (coeff 1) h;rwa [_bo,Ya] at this)
lemma _cU :
  ∀ x : Ys (Y0 (ZMod 2)),
   x^2 - x≠Y1 (Y0 (ZMod 2)) _ (ZG^3+ZG^2):=by
 have qa : (ZG^3+ZG^2 : Y0 (ZMod 2)).natDegree=3:=by
  rw[Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),Polynomial.natDegree_X_pow]
 exact _d6 (by decide) _ (by omega) (by rw[qa];decide)
lemma _cW :
  ∀ x : Ys (Y0 (ZMod 3)),
   x^3 - x≠Y1 (Y0 (ZMod 3)) _
    (2*ZG^7+ZG^6+ZG^5+ZG^4 +
     ZG^3+ZG^2+2*ZG):=by
 let qa : Y0 (ZMod 3) :=
  ZG^6+ZG^5+ZG^4+ZG^3+ZG^2+2*ZG
 have qe : (2*ZG^7 : Y0 (ZMod 3)).natDegree=7:=by
  rw[show (2 : Y0 (ZMod 3))=ZH 2 from rfl,
   Polynomial.natDegree_C_mul (by decide : (2 : ZMod 3)≠0),Polynomial.natDegree_X_pow]
 have qf : qa.natDegree≤ 6:=by
  have ha:=@Polynomial.natDegree_add_le (ZMod 3) _
  refine Y4 (ha _ _) (max_le (Y4 (ha _ _) (max_le (Y4 (ha _ _) (max_le (Y4 (ha _ _) (max_le (Y4 (ha _ _) (max_le (by simp) (by simp))) (by simp))) (by simp))) (by simp))) ?_)
  rw[show (2 : Y0 (ZMod 3))=ZH 2 from rfl]
  exact Y4 (Polynomial.natDegree_C_mul_le _ _) (by simp)
 have qb : (2*ZG^7+qa : Y0 (ZMod 3)).natDegree=7:=by
  rw[Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega),qe]
 rw[show (2*ZG^7+ZG^6+ZG^5+ZG^4 +
   ZG^3+ZG^2+2*ZG : Y0 (ZMod 3))=2*ZG^7+qa by dsimp only[qa];ring]
 exact _d6 (by decide) _ (by omega) (by rw[qb];decide)
lemma _bl
  (h_inj : ∀ (p : ℕ) [Fact p.Prime],ZO (_fY p)) : Na.H1:=by
 intro f hf hint
 obtain ⟨P,rfl⟩ : f∈(_gw.range : Set (ZW ℚ)):=by rw[_eA];exact hf
 refine No._bB P (Nr._a2 ?_ P hint);intro p hp x hx hdiv;have : Fact p.Prime:=⟨hp⟩
 have qa : (ZK (ZM {(p : Nr._f8 p)}) ⟨x,hx⟩ : _gA p)=0 :=
  h_inj p <| by
   rw[Ya,_f3];ext n;rw[_hO,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk,Ya];obtain ⟨z,hz⟩:=hdiv n
   rw[show (⟨coeff n (_gw x),_⟩ : _gr p)=⟨(((p : ℤ)*z : ℤ) : ℚ),_cG p _⟩
    from ZV (by change coeff n (_gw x)=_;rw[hz];push_cast;rfl),
    _ew,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero,Yg]
 obtain ⟨y,hy⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp qa)
 exact ⟨y.1,y.2,by have:=Y3 Subtype.val hy;change x=(p : _gk)*y.1 at this;rw[this,Ye]⟩
end Nm
end STateGlueBridgeCompactlean
section STateGlueTowerCompactlean
namespace Nm
open PowerSeries Finset Ns Nn Np Nr OMA.S_arxiv_2607_27702
private lemma _ez {A B : Type*} [Y2 A] [Y2 B] (h : A →+* B)
  {a : A⟦X⟧} (ha : HasSubst a) (f : A⟦X⟧) :
  Z8 h (f.subst a)=(Z8 h f).subst (Z8 h a) :=
 PowerSeries.map_subst ha f
private abbrev _g6 {R : Type*} [Y2 R] (z : R⟦X⟧) : Fin 2->ZY (Fin 2) R :=
 ![Z7 (Zg (0 : Fin 2)) z,Z7 (Zg (1 : Fin 2)) z]
private lemma _dI {R : Type*} [Y2 R] {z : R⟦X⟧} (hz0 : constantCoeff z=0) :
   Zc (_g6 z) :=
 ⟨fun s=>by
   have h0 : Zb (_g6 z s)=0:=by
    fin_cases s <;> exact Z2 (by simp) _ hz0
   rw[h0];exact IsNilpotent.zero,
  fun _=>Set.toFinite _⟩
private lemma _f1 {A B : Type*} [Y2 A] [Y2 B] (f : A →+* B) (z : A⟦X⟧) :
   (fun i : Fin 2=>Zf f (_g6 z i))=_g6 (Z8 f z):=by
 funext i;fin_cases i
 . change Zf f (Z7 (Zg (0 : Fin 2)) z) =
    Z7 (Zg (0 : Fin 2)) (Z8 f z)
   rw[PowerSeries.map_subst (PowerSeries.HasSubst.X 0),MvPowerSeries.map_X]
 . change Zf f (Z7 (Zg (1 : Fin 2)) z) =
    Z7 (Zg (1 : Fin 2)) (Z8 f z)
   rw[PowerSeries.map_subst (PowerSeries.HasSubst.X 1),MvPowerSeries.map_X]
private lemma _dh {K S : Type*} [Y2 K] [Y2 S] [Algebra K S]
  {a : Fin 2->ZY (Fin 2) S} (ha : Zc a) (F : ZY (Fin 2) K) :
  Zd a (Zf (Y1 K S) F)=Zd a F:=by
 rw[MvPowerSeries.map_algebraMap_eq_subst_X (S:=S),MvPowerSeries.subst_comp_subst_apply MvPowerSeries.HasSubst.X ha];congr 1;funext i;exact MvPowerSeries.subst_X ha i
private lemma _dl {K S : Type*} [Y2 K] [Y2 S] [Algebra K S]
  {z : S⟦X⟧} (hz0 : constantCoeff z=0) (f : K⟦X⟧) :
  Z7 z (Z8 (Y1 K S) f)=Z7 z f:=by
 rw[PowerSeries.map_algebraMap_eq_subst_X (S:=S),
  Z5 (Z0 PowerSeries.constantCoeff_X)
   (Z0 hz0),
  PowerSeries.subst_X (Z0 hz0)]
def _gg (p : ℕ) : ZW (_f8 p) :=
 Z9 fun m=>⟨_gv m,_cq p m⟩
lemma _c1 (p : ℕ) : Z8 (_f8 p).subtype (_gg p)=_hQ a4U a6U:=by
 ext m;simp[_gg,_gv]
lemma _eh (p : ℕ) :
  Z8 (ZK (ZM {(p : _f8 p)})) (_gg p)=_hR p:=by
 ext m;simp[_gg,_hR,_gM]
lemma _bM (p : ℕ) : constantCoeff (_gg p)=0:=ZV _eM
lemma _cz (p : ℕ) : constantCoeff (_hR p)=0:=by
 rw[<- coeff_zero_eq_constantCoeff,_hR,coeff_mk,_gM,show (⟨_gv 0,_⟩ : _f8 p)=0 from ZV _eM,Ya]
lemma _dA (p : ℕ) : coeff 1 (_hR p)=1:=by
 rw[_hR,coeff_mk,_gM,show (⟨_gv 1,_⟩ : _f8 p)=1 from ZV _fm,Yb]
lemma _dC (p : ℕ) : coeff 2 (_hR p)=-1:=by
 rw[_hR,coeff_mk,_gM,show (⟨_gv 2,_⟩ : _f8 p)=-1 from ZV _fn,Y9,Yb]
lemma _da (p : ℕ) : coeff 3 (_hR p)=1:=by
 rw[_hR,coeff_mk,_gM,show (⟨_gv 3,_⟩ : _f8 p)=1 from ZV _e7,Yb]
lemma _dt (p : ℕ) : coeff 4 (_hR p)=-1:=by
 rw[_hR,coeff_mk,_gM,show (⟨_gv 4,_⟩ : _f8 p)=-1 from ZV _eL,Y9,Yb]
lemma _fg (p : ℕ) :
    Z7 (_gy (_gA p)) (_hR p)=Zd (_g6 (_hR p)) (_gx (_gs p) (_gt p)):=by
  let qe : _f8 p:=⟨a4U,_cR p⟩;let qf : _f8 p:=⟨a6U,_cT p⟩
  have hP : Z7 (_gy (_f8 p)) (_gg p)=Zd (_g6 (_gg p)) (_gx qe qf):=by
    have qa : ZO (Zf (σ:=Fin 2) (_f8 p).subtype):=fun f g h =>
      MvPowerSeries.ext fun d=>ZV (by simpa[MvPowerSeries.coeff_map] using Y3 (Ze d) h)
    apply qa
    rw[PowerSeries.map_subst (Z1 (by simp[_gy])),
      show Zf (_f8 p).subtype (_gy (_f8 p))=_gy _gk by simp[_gy],
      _c1,MvPowerSeries.map_subst (_dI (_bM p)),
      _f1,_c1,_fv]
    exact _c6 a4U a6U
  let π : _f8 p →+* _gA p:=ZK (ZM {(p : _f8 p)});have qb:=Y3 (Zf π) hP
  rw[PowerSeries.map_subst (Z1 (by simp[_gy])),
    show Zf π (_gy (_f8 p))=_gy (_gA p) by simp[_gy],
    _eh,MvPowerSeries.map_subst (_dI (_bM p)),
    _f1,_eh,_fv] at qb
  exact qb
lemma _e3 (p N : ℕ) : _fM (_gs p) (_gt p) (_hR p) N:=fun _ _ _ =>
 Y3 (Ze _) (_fg p)
lemma _e4 (p : ℕ) [Fact p.Prime] :
    (_hR p).subst (X^p)=(_g2 (_gs p) (_gt p) p).subst (_hR p):=by
  let qf : _f8 p:=⟨a4U,_cR p⟩;let qg : _f8 p:=⟨a6U,_cT p⟩
  have qa : Za ((1+X : (_f8 p)⟦X⟧)^p - 1) :=
    Z0 (by simp)
  have qb : Za (_gg p):=Z0 (_bM p)
  have hP : (_gg p).subst ((1+X : (_f8 p)⟦X⟧)^p - 1)=(_g2 qf qg p).subst (_gg p):=by
    apply (fun f g h=>PowerSeries.ext fun n=>ZV (by simpa[coeff_map] using Y3 (coeff n) h) :
      ZO (Z8 (_f8 p).subtype))
    rw[_ez _ qa,_ez _ qb,_c1,_f2];simp only[Y8,Y7,Y6,Yb,map_X];exact _b5 a4U a6U p
  let π : _f8 p →+* _gA p:=ZK (ZM {(p : _f8 p)});have qe:=Y3 (Z8 π) hP;rw[_ez _ qa,_ez _ qb,_eh,_f2] at qe;simp only[Y8,Y7,Y6,Yb,map_X] at qe;have : CharP ((_gA p)⟦X⟧) p:=charP_of_injective_ringHom (Function.LeftInverse.injective (constantCoeff_C (R:=_gA p))) p
  rwa [add_pow_char,one_pow,add_sub_cancel_left] at qe
lemma _f6 (p : ℕ) [Fact p.Prime] (n : ℕ) :
  coeff n ((_hR p).subst (X^p))=coeff n ((_g2 (_gs p) (_gt p) p).subst (_hR p)) :=
 Y3 (coeff n) (_e4 p)
lemma _bP {p e : ℕ} [Fact p.Prime] {T₀ : Type} [Y2 T₀] [CharP T₀ p]
    (a4T a6T : T₀) (init : ℕ->T₀) (j : ℕ) :
    ∀ m : ℕ,m < p^(1+e+j) ->
      ∃ Q : ZZ (Fin j) T₀,
        ∀ {R : Type} [Y2 R] [Algebra T₀ R] [CharP R p] (z : R⟦X⟧),
          constantCoeff z=0 ->
          (∀ r,1≤ r->r < p^(1+e)->coeff r z=Y1 T₀ R (init r)) ->
          _fM (Y1 T₀ R a4T) (Y1 T₀ R a6T) z m ->
          coeff m z=Zq (Y1 T₀ R) (fun i : Fin j=>coeff (p^(1+e+i.1)) z) Q:=by
  have hp : p.Prime:=Fact.out;intro m;induction m using ZT with
  | h m ih =>
    intro hm
    by_cases hm0 : m=0
    . subst hm0;exact ⟨0,fun z hz0 _ _=>by simp[coeff_zero_eq_constantCoeff,hz0]⟩
    . by_cases hlt : m < p^(1+e)
      . exact ⟨Zx (init m),fun z _ hinit _=>by rw[Zm];exact hinit m (by omega) hlt⟩
      . by_cases hpow : ∃ i : Fin j,m=p^(1+e+i.1)
        . obtain ⟨i,hi⟩:=hpow;exact ⟨Zw i,fun _ _ _ _=>by rw[Zn,hi]⟩
        . have qa : 2≤ m:=by have:=Y4 hp.two_le (Nat.le_self_pow (by omega : 1+e≠0) p);omega
          have qb : ∀ r : ℕ,m≠p^r:=fun r hr=>by
            have h1 : 1+e≤ r:=by by_contra h;have:=Nat.pow_lt_pow_right hp.one_lt (by omega : r < 1+e);omega
            have h2 : r < 1+e+j:=by by_contra h;have:=ZU hp.pos (by omega : 1+e+j≤ r);omega
            exact hpow ⟨⟨r - (1+e),by omega⟩,by rw[hr];congr 1;dsimp only;omega⟩
          obtain ⟨P,hP⟩:=_af hp qa qb
          choose Qs hQs using fun s : Fin m=>ih s.1 s.2 (lt_trans s.2 hm)
          let g : Fin (m+1)->ZZ (Fin j) T₀:=fun u =>
            if u.1=0 then Zx a4T else if u.1=1 then Zx a6T else Qs ⟨u.1 - 1,by omega⟩
          refine ⟨Zq (MvPolynomial.C.comp (ZQ dvd_rfl T₀)) g P,fun {R} _ _ _ z hz0 hinit hfg=>?_⟩
          rw[hP (Y1 T₀ R a4T) (Y1 T₀ R a6T) le_rfl z hz0 hfg];clear hP;symm;induction P using Zh with
          | C c =>
            rw[Zm,RingHom.comp_apply,Zm,Zm];exact Y3 (fun f : ZMod p →+* R=>f c) (ZP ((Y1 T₀ R).comp (ZQ dvd_rfl T₀)) _)
          | add _ _ h1 h2 =>
            rw[Zk,Zk,Zk,h1,h2]
          | mul_X _ u h1 =>
            rw[Zl,Zn,Zl,Zl,Zn,h1];congr 1;dsimp only[g]
            by_cases hu0 : u.1=0
            . simp[hu0]
            . by_cases hu1 : u.1=1
              . simp[hu1]
              . simp only[hu0,hu1,↓reduceIte]
                exact (hQs ⟨u.1 - 1,by omega⟩ z hz0 hinit (fun a b hab=>hfg a b (by omega))).symm
lemma _bC {p e k : ℕ} [Fact p.Prime] (hk : 1≤ k)
    {T₀ : Type} [Y2 T₀] [CharP T₀ p]
    (a4T a6T : T₀) (init : ℕ->T₀) (Ψ₀ : T₀)
    (hb_p : coeff p (_g2 a4T a6T p)=1)
    (h_level1 : ∀ {R : Type} [Y2 R] [Algebra T₀ R] [CharP R p] (z : R⟦X⟧),
      constantCoeff z=0 ->
      (∀ r,1≤ r->r < p^(1+e)->coeff r z=Y1 T₀ R (init r)) ->
      _fM (Y1 T₀ R a4T) (Y1 T₀ R a6T) z (p^(1+e)) ->
      (∀ n≤ p^(2+e),coeff n (z.subst (X^p)) =
        coeff n ((_g2 (Y1 T₀ R a4T) (Y1 T₀ R a6T) p).subst z)) ->
      coeff (p^(1+e)) z^p - coeff (p^(1+e)) z=Y1 T₀ R Ψ₀) :
    ∃ ψ : (j : Fin k)->ZZ (Fin j) T₀,
      ψ ⟨0,hk⟩=Zx Ψ₀ ∧
      ∀ {R : Type} [Y2 R] [Algebra T₀ R] [CharP R p] (z : R⟦X⟧),
        constantCoeff z=0 ->
        (∀ r,1≤ r->r < p^(1+e)->coeff r z=Y1 T₀ R (init r)) ->
        _fM (Y1 T₀ R a4T) (Y1 T₀ R a6T) z (p^(k+e)) ->
        (∀ n≤ p^(k+e+1),coeff n (z.subst (X^p)) =
          coeff n ((_g2 (Y1 T₀ R a4T) (Y1 T₀ R a6T) p).subst z)) ->
        ∀ j : Fin k,
          coeff (p^(1+e+j.1)) z^p - coeff (p^(1+e+j.1)) z =
            Zq (Y1 T₀ R) (fun i : Fin j=>coeff (p^(1+e+i.1)) z) (ψ j):=by
  have hp : p.Prime:=Fact.out
  choose ψ hψ using fun j : Fin k=>show ∃ qf : ZZ (Fin j) T₀,
      (j.1=0->qf=Zx Ψ₀) ∧
      ∀ {R : Type} [Y2 R] [Algebra T₀ R] [CharP R p] (z : R⟦X⟧),
        constantCoeff z=0 ->
        (∀ r,1≤ r->r < p^(1+e)->coeff r z=Y1 T₀ R (init r)) ->
        _fM (Y1 T₀ R a4T) (Y1 T₀ R a6T) z (p^(k+e)) ->
        (∀ n≤ p^(k+e+1),coeff n (z.subst (X^p)) =
          coeff n ((_g2 (Y1 T₀ R a4T) (Y1 T₀ R a6T) p).subst z)) ->
        coeff (p^(1+e+j.1)) z^p - coeff (p^(1+e+j.1)) z =
          Zq (Y1 T₀ R) (fun i : Fin j=>coeff (p^(1+e+i.1)) z) qf from by
    by_cases hj0 : j.1=0
    . refine ⟨Zx Ψ₀,fun _=>rfl,fun {R} _ _ _ z hz0 hinit hfg hfrob=>?_⟩
      rw[hj0,Yl,Zm]
      exact h_level1 z hz0 hinit (fun a b hab=>hfg a b (Y4 hab (ZU hp.pos (by omega))))
        (fun n hn=>hfrob n (Y4 hn (ZU hp.pos (by omega))))
    . set m:=p^(1+e+j.1)
      choose Qs hQs using fun s : Fin m=>_bP a4T a6T init j.1 s.1 s.2
      let qa : ZW (ZZ (Fin j) T₀):=Z9 fun s=>if hs : s < m then Qs ⟨s,hs⟩ else 0
      let qf : ZZ (Fin j) T₀:=- ∑ r∈Icc 2 m,Zx (coeff (r*p) (_g2 a4T a6T p))*(coeff m (qa^r))^p;refine ⟨qf,fun h=>(hj0 h).elim,fun {R} _ _ _ z hz0 hinit hfg hfrob=>?_⟩
      have qe : coeff p (_g2 (Y1 T₀ R a4T) (Y1 T₀ R a6T) p)=1:=by rw[<- _f2,coeff_map,hb_p,Yb]
      rw[_ax hp (Y1 T₀ R a4T) (Y1 T₀ R a6T) qe (k:=1+e+j.1) (by omega) hz0
        (fun n hn=>hfrob n (Y4 hn (ZU hp.pos (by omega))))]
      let ev : ZZ (Fin j) T₀ →+* R:=Zo (Y1 T₀ R) (fun i : Fin j=>coeff (p^(1+e+i.1)) z)
      have qb : Z8 ev qa=(PowerSeries.trunc m z : ZW R):=by
        ext s;rw[coeff_map];dsimp only[qa];rw[coeff_mk,Polynomial.coeff_coe,PowerSeries.coeff_trunc];split_ifs with hs
        . have : m≤ p^(k+e):=ZU hp.pos (by omega)
          exact (hQs ⟨s,hs⟩ z hz0 hinit (fun a b hab=>hfg a b (by omega))).symm
        . exact Ya ev
      change _=ev qf;dsimp only[qf];rw[Y9,Yc];congr 1;refine sum_congr rfl fun r _=>?_
      rw[Y5,Y7 ev,MvPolynomial.eval₂Hom_C,<- _f2,coeff_map];congr 2;rw[<- qb,<- Y7 (Z8 ev),coeff_map]
  exact ⟨ψ,(hψ ⟨0,hk⟩).1 rfl,fun z hz0 hinit hfg hfrob j=>(hψ j).2 z hz0 hinit hfg hfrob⟩
lemma _aw
    {p e : ℕ} [Fact p.Prime] (hpe : 2 < p^(1+e))
    {T₀ : Type} [Y2 T₀] [Yr T₀] [CharP T₀ p]
    (ι₀ : T₀ →+* _gA p) (a4T a6T : T₀) (init : ℕ->T₀) (Ψ₀ : T₀)
    (hι_a4 : ι₀ a4T=_gs p) (hι_a6 : ι₀ a6T=_gt p)
    (hbase_inj : ZO ((_fY p).comp ι₀))
    (hb_p : coeff p (_g2 a4T a6T p)=1) (hinit1 : init 1=1)
    (hinit_zBar : ∀ r,1≤ r->r < p^(1+e)->coeff r (_hR p)=ι₀ (init r))
    (h_level1 : ∀ {R : Type} [Y2 R] [Algebra T₀ R] [CharP R p] (z : R⟦X⟧),
      constantCoeff z=0 ->
      (∀ r,1≤ r->r < p^(1+e)->coeff r z=Y1 T₀ R (init r)) ->
      _fM (Y1 T₀ R a4T) (Y1 T₀ R a6T) z (p^(1+e)) ->
      (∀ n≤ p^(2+e),coeff n (z.subst (X^p)) =
        coeff n ((_g2 (Y1 T₀ R a4T) (Y1 T₀ R a6T) p).subst z)) ->
      coeff (p^(1+e)) z^p - coeff (p^(1+e)) z=Y1 T₀ R Ψ₀)
    (h_no_root : ∀ x : Ys T₀,x^p - x≠Y1 T₀ (Ys T₀) Ψ₀) :
    ZO (_fY p):=by
  have hp : p.Prime:=Fact.out;let : Algebra T₀ (_gA p):=ι₀.toAlgebra;have qC : ∀ t : T₀,Y1 T₀ (_gA p) t=ι₀ t:=fun _=>rfl
  rw[injective_iff_map_eq_zero];intro u hu;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective u
  have qf : ∃ k : ℕ,1≤ k ∧
      (ZK (ZM {(p : _f8 p)}) x : _gA p) ∈
        ZN T₀ {v : _gA p | ∃ m,1≤ m/\m≤ p^(k+e)/\v=coeff m (_hR p)}:=by
    let π : _f8 p →+* _gA p:=ZK (ZM {(p : _f8 p)})
    let A : ℕ->Subalgebra T₀ (_gA p):=fun k =>
      ZN T₀ {v : _gA p | ∃ m,1≤ m/\m≤ p^(k+e)/\v=coeff m (_hR p)}
    have qz : ∀ {a b : ℕ},a≤ b->A a≤ A b:=fun hab =>
      Algebra.adjoin_mono fun _ ⟨m,hm1,hma,hEq⟩=>⟨m,hm1,Y4 hma (ZU hp.pos (by omega)),hEq⟩
    let U : Subring (_gA p) :=
      { carrier:={v | ∃ k,1≤ k/\v∈A k}
        zero_mem':=⟨1,le_rfl,(A 1).zero_mem⟩
        one_mem':=⟨1,le_rfl,(A 1).one_mem⟩
        add_mem':=by rintro _ _ ⟨k1,hk1,h1⟩ ⟨k2,_,h2⟩;exact ⟨max k1 k2,Y4 hk1 (le_max_left _ _),(A _).add_mem (qz (le_max_left _ _) h1) (qz (le_max_right _ _) h2)⟩
        neg_mem':=by rintro _ ⟨k1,hk1,h1⟩;exact ⟨k1,hk1,(A k1).neg_mem h1⟩
        mul_mem':=by rintro _ _ ⟨k1,hk1,h1⟩ ⟨k2,_,h2⟩;exact ⟨max k1 k2,Y4 hk1 (le_max_left _ _),(A _).mul_mem (qz (le_max_left _ _) h1) (qz (le_max_right _ _) h2)⟩ }
    have qI : _f8 p≤ (U.comap π).map (_f8 p).subtype:=Subring.closure_le.mpr fun w hw=>by
      rcases hw with (hw | ⟨m,rfl⟩) | ⟨n,hn,rfl⟩
      . rcases hw with rfl | rfl
        . exact ⟨⟨a4U,_cR p⟩,⟨1,le_rfl,by change _gs p∈A 1;rw[<- hι_a4,<- qC];exact (A 1).algebraMap_mem a4T⟩,rfl⟩
        . exact ⟨⟨a6U,_cT p⟩,⟨1,le_rfl,by change _gt p∈A 1;rw[<- hι_a6,<- qC];exact (A 1).algebraMap_mem a6T⟩,rfl⟩
      . by_cases hm0 : m=0
        . subst hm0;exact ⟨⟨_gv 0,_cq p 0⟩,⟨1,le_rfl,by
            change π ⟨_gv 0,_cq p 0⟩∈A 1;rw[show (⟨_gv 0,_cq p 0⟩ : _f8 p)=0 from ZV _eM,Ya];exact (A 1).zero_mem⟩,rfl⟩
        . exact ⟨⟨_gv m,_cq p m⟩,⟨m+1,by omega,Algebra.subset_adjoin ⟨m,by omega,
            Y4 (by omega : m≤ m+1+e) (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)),by simp[_hR,_gM,π]⟩⟩,rfl⟩
      . let q2 : _f8 p:=⟨Zx ((n : ℚ)⁻¹),Subring.subset_closure (Or.inr ⟨n,hn,rfl⟩)⟩
        refine ⟨q2,⟨1,le_rfl,?_⟩,rfl⟩
        have qs : (n : T₀)*ZQ dvd_rfl T₀ ((n : ZMod p)⁻¹)=1:=by
          rw[<- Ye (ZQ dvd_rfl T₀) n,<- Y5,
            mul_inv_cancel₀ (fun h0=>hn ((ZMod.natCast_eq_zero_iff n p).mp h0)),Yb]
        have qt : (n : _gA p)*π q2=1:=by
          have q5 : (n : ℚ)≠0:=Nat.cast_ne_zero.mpr (fun h0=>hn (h0 ▸ dvd_zero p))
          rw[<- Ye π n,<- Y5,show (n : _f8 p)*q2=1 from ZV (by
            change (n : _gk)*Zx ((n : ℚ)⁻¹)=1;rw[<- Ye Zx n,<- Y5,mul_inv_cancel₀ q5,Yb]),Yb]
        have qu : (n : _gA p)*Y1 T₀ (_gA p) (ZQ dvd_rfl T₀ ((n : ZMod p)⁻¹))=1:=by
          rw[<- Ye (Y1 T₀ (_gA p)) n,<- Y5,qs,Yb]
        change π q2∈A 1
        rw[show π q2=Y1 T₀ (_gA p) (ZQ dvd_rfl T₀ ((n : ZMod p)⁻¹)) from by
          calc π q2=(Y1 T₀ (_gA p) _*(n : _gA p))*π q2:=by rw[Yk _ (n : _gA p),qu,Yi]
            _=Y1 T₀ (_gA p) _*((n : _gA p)*π q2):=Yj _ _ _
            _=_:=by rw[qt,Yh]]
        exact (A 1).algebraMap_mem _
    obtain ⟨x',hx',hxx'⟩:=qI x.2;rwa [show x'=x from ZV hxx'] at hx'
  obtain ⟨k,hk,hx_adjoin⟩:=qf;set qD : _gA p:=ZK (ZM {(p : _f8 p)}) x;obtain ⟨ψ,hψ0,hψ_all⟩:=_bC hk a4T a6T init Ψ₀ hb_p h_level1;let qE : Fin k->_gA p:=fun j=>coeff (p^(1+e+j.1)) (_hR p)
  have qa : qD∈ZN T₀ (Set.range qE) :=
    (Algebra.adjoin_le <| by
      rintro _ ⟨m,hm1,hmN,rfl⟩
      by_cases htop : m=p^(k+e)
      . subst htop;exact Algebra.subset_adjoin ⟨⟨k - 1,by omega⟩,by dsimp only[qE];rw[show 1+e+(k - 1)=k+e by omega]⟩
      . obtain ⟨Q,hQ⟩:=_bP a4T a6T init (k - 1) m (by rw[show 1+e+(k - 1)=k+e by omega];exact lt_of_le_of_ne hmN htop)
        rw[hQ (_hR p) (_cz p) hinit_zBar (by rw[qC,qC,hι_a4,hι_a6];exact _e3 p m)]
        clear hQ;induction Q using Zh with
        | C c=>simp[(ZN T₀ _).algebraMap_mem c]
        | add _ _ h1 h2=>simp[(ZN T₀ _).add_mem h1 h2]
        | mul_X _ i h1=>rw[Zl,Zn];exact (ZN T₀ _).mul_mem h1 (Algebra.subset_adjoin ⟨⟨i.1,by omega⟩,rfl⟩))
      hx_adjoin
  have qg : ∀ j : Fin k,qE j^p - qE j =
      Zq (Y1 T₀ (_gA p)) (fun i : Fin j=>qE ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (ψ j):=fun j =>
    hψ_all (_hR p) (_cz p) hinit_zBar (by rw[qC,qC,hι_a4,hι_a6];exact _e3 p _)
      (fun n _=>by rw[qC,qC,hι_a4,hι_a6];exact _f6 p n) j
  obtain ⟨t,ht_eq⟩:=_c7 hp.two_le k qE ψ qg qD qa;let K₀:=Ys T₀;let Ω:=Ys (ZW (ZMod p));have : CharP K₀ p:=charP_of_injective_ringHom (IsFractionRing.injective T₀ K₀) p;let q6 : T₀ →+* Ω:=(Y1 (ZW (ZMod p)) Ω).comp ((_fY p).comp ι₀);have qi : ZO q6:=(IsFractionRing.injective (ZW (ZMod p)) Ω).comp hbase_inj
  let qv : K₀ →+* Ω:=IsLocalization.lift (M:=nonZeroDivisors T₀) (g:=q6) fun s =>
    isUnit_iff_ne_zero.mpr ((injective_iff_map_eq_zero q6).mp qi s.1 |>.mt (nonZeroDivisors.ne_zero s.2))
  let : Algebra K₀ Ω:=qv.toAlgebra;have q7 : ∀ c : T₀,Y1 K₀ Ω (Y1 T₀ K₀ c)=q6 c:=fun c=>IsLocalization.lift_eq _ c
  let qJ : K₀:=Y1 T₀ K₀ a4T;let qK : K₀:=Y1 T₀ K₀ a6T;let q8 : ℕ->K₀:=fun m=>Y1 T₀ K₀ (init m)
  let qM : ZY (Fin 2) K₀:=_gx qJ qK;let qw : K₀⟦X⟧:=_g2 qJ qK p;let S:=_er K₀ p e k qM qw q8;let : Algebra T₀ S:=((Y1 K₀ S).comp (Y1 T₀ K₀)).toAlgebra;have qj : ∀ n,¬ (p ∣ n)->coeff n qw=0:=fun n hn=>_as hp qJ qK hn
  let qF : _gA p →+* Ω:=(Y1 (ZW (ZMod p)) Ω).comp (_fY p);let qN : Ω⟦X⟧:=Z8 qF (_hR p)
  have q9 : constantCoeff qN=0:=by rw[<- coeff_zero_eq_constantCoeff];dsimp only[qN];rw[coeff_map,coeff_zero_eq_constantCoeff,_cz,Ya]
  have qb : ∀ c : T₀,qF (Y1 T₀ (_gA p) c)=Y1 K₀ Ω (Y1 T₀ K₀ c):=fun c=>by rw[q7];rfl
  have qe : ∀ m,1≤ m->m < p^(1+e)->m≤ p^(k+e)->coeff m qN=Y1 K₀ Ω (q8 m):=fun m hm1 hmlt _=>by
    dsimp only[qN];rw[coeff_map,hinit_zBar m hm1 hmlt,<- qC,qb]
  have qk : ∀ d : Fin 2 →₀ ℕ,d.degree≤ p^(k+e)->Ze d (_fx qM qN)=0:=fun d _=>by
    have h0 : _fx qM qN=0:=by
      rw[_fx,sub_eq_zero,<- _dh (_dI q9) qM]
      rw[show Zf (Y1 K₀ Ω) qM=_gx (qF (_gs p)) (qF (_gt p)) from by
        dsimp only[qM];rw[_fv,<- hι_a4,<- hι_a6,<- qC,<- qC,qb,qb]]
      have h1:=Y3 (Zf qF) (_fg p)
      rwa [PowerSeries.map_subst (Z1 (by simp[_gy])),
        show Zf qF (_gy (_gA p))=_gy Ω by simp[_gy],
        MvPowerSeries.map_subst (_dI (_cz p)),_f1,_fv] at h1
    rw[h0,Ya]
  have qn : ∀ n≤ p^(k+e+1),coeff n (_eQ p qw qN)=0:=fun n _=>by
    have h0 : _eQ p qw qN=0:=by
      rw[_eQ,sub_eq_zero,<- _dl q9 qw]
      rw[show Z8 (Y1 K₀ Ω) qw=_g2 (qF (_gs p)) (qF (_gt p)) p from by
        dsimp only[qw];rw[_f2,<- hι_a4,<- hι_a6,<- qC,<- qC,qb,qb]]
      have h1:=Y3 (Z8 qF) (_e4 p)
      rwa [_ez qF (Z0 (by simp[hp.ne_zero])),
        _ez qF (Z0 (_cz p)),
        show Z8 qF (X^p : (_gA p)⟦X⟧)=(X^p : Ω⟦X⟧) by simp,_f2] at h1
    rw[h0,Ya]
  let qr : S →ₐ[K₀] Ω:=_dm hp qj qN q9 qe qk qn
  have : Nontrivial S:=⟨0,1,fun h01=>zero_ne_one (α:=Ω) (by simpa only [Ya,Yb] using Y3 qr h01)⟩
  have : CharP S p:=charP_of_injective_ringHom (RingHom.injective (Y1 K₀ S)) p;let zS : S⟦X⟧:=_gh K₀ p e k qM qw q8;have qG : constantCoeff zS=0:=_bN K₀ p e k qM qw q8
  have qo : ∀ r,1≤ r->r < p^(1+e)->coeff r zS=Y1 T₀ S (init r):=fun r hr1 hrlt =>
    _eJ hr1 hrlt (Y4 (le_of_lt hrlt) (ZU hp.pos (by omega)))
  have qx : _fM (Y1 T₀ S a4T) (Y1 T₀ S a6T) zS (p^(k+e)):=fun a b hab=>by
    have h0:=_dp (K₀:=K₀) (p:=p) (e:=e) (k:=k) (F:=qM) (mulP:=qw) (init:=q8)
      (d:=Finsupp.single 0 a+Finsupp.single 1 b) (by simpa[Finsupp.degree_single] using hab)
    rw[_fx,Y8,sub_eq_zero,<- _dh (_dI qG) qM] at h0
    rwa [show Zf (Y1 K₀ S) qM=_gx (Y1 T₀ S a4T) (Y1 T₀ S a6T) from by
      dsimp only[qM];rw[_fv];rfl] at h0
  have qq : ∀ n≤ p^(k+e+1),
      coeff n (zS.subst (X^p))=coeff n ((_g2 (Y1 T₀ S a4T) (Y1 T₀ S a6T) p).subst zS):=fun n hn=>by
    have h0:=_cO (K₀:=K₀) (p:=p) (e:=e) (k:=k) hp.ne_zero (F:=qM) (mulP:=qw) (init:=q8) hn;rw[_eQ,Y8,sub_eq_zero,<- _dl qG qw] at h0
    rwa [show Z8 (Y1 K₀ S) qw=_g2 (Y1 T₀ S a4T) (Y1 T₀ S a6T) p from by
      dsimp only[qw];rw[_f2];rfl] at h0
  have qA : ZN K₀
      (Set.range (_fD (K₀:=K₀) (e:=e) (k:=k) hp (F:=qM) (mulP:=qw) (init:=q8)))=⊤:=by
    apply _ab hp;intro m hm1 hmN hnot
    by_cases hlt : m < p^(1+e)
    . rw[<- _cw hm1 hmN,_eJ hm1 hlt hmN];exact (ZN K₀ _).algebraMap_mem _
    . have qO : 2≤ m:=by have:=Y4 hp.two_le (Nat.le_self_pow (by omega : 1+e≠0) p);omega
      have qP : ∀ r : ℕ,m≠p^r:=fun r hr=>by
        have h1 : 1+e≤ r:=by by_contra h;have:=Nat.pow_lt_pow_right hp.one_lt (by omega : r < 1+e);omega
        have h2 : r≤ k+e:=by by_contra h;have:=Nat.pow_lt_pow_right hp.one_lt (by omega : k+e < r);omega
        exact hnot ⟨⟨r - (1+e),by omega⟩,by rw[hr];congr 1;dsimp only;omega⟩
      obtain ⟨P,hP⟩:=_af hp qO qP;rw[<- _cw hm1 hmN,hP (Y1 T₀ S a4T) (Y1 T₀ S a6T) hmN zS qG qx];clear hP;induction P using Zh with
      | C c =>
        rw[Zm,show ZQ dvd_rfl S c=Y1 K₀ S (ZQ dvd_rfl K₀ c) from
          (Y3 (fun f : ZMod p →+* S=>f c) (ZP ((Y1 K₀ S).comp (ZQ dvd_rfl K₀)) _)).symm]
        exact (ZN K₀ _).algebraMap_mem _
      | add _ _ h1 h2=>rw[Zk];exact (ZN K₀ _).add_mem h1 h2
      | mul_X _ v h1 =>
        rw[Zl,Zn];refine (ZN K₀ _).mul_mem h1 ?_
        by_cases hv0 : v.1=0
        . simp only[hv0,↓reduceIte];exact (ZN K₀ _).algebraMap_mem qJ
        . by_cases hv1 : v.1=1
          . simp only[hv1,↓reduceIte];exact (ZN K₀ _).algebraMap_mem qK
          . simp only[hv0,hv1,↓reduceIte]
            rw[_cw (by omega) (by omega)]
            exact Algebra.subset_adjoin ⟨v.1 - 1,by omega,by omega,by omega,rfl⟩
  let qQ : (j : Fin k)->ZZ (Fin j) K₀:=fun j=>Zv (Y1 T₀ K₀) (ψ j)
  have qy : ∀ j : Fin k,
      _fD (K₀:=K₀) (e:=e) (k:=k) hp (F:=qM) (mulP:=qw) (init:=q8) j^p - _fD hp j =
      Zr (fun i : Fin j=>_fD hp ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩) (qQ j):=fun j=>by
    have hj : ∀ i : Fin k,_fD (K₀:=K₀) (e:=e) (k:=k) hp (F:=qM) (mulP:=qw) (init:=q8) i =
        coeff (p^(1+e+i.1)) zS:=fun i =>
      (_cw (Nat.one_le_pow _ _ hp.pos) (ZU hp.pos (by omega))).symm
    rw[hj j,hψ_all zS qG qo qx qq j];dsimp only[qQ];rw[MvPolynomial.aeval_def,MvPolynomial.eval₂_map];congr 1;ext i;exact (hj ⟨i.1,Nat.lt_trans i.isLt j.isLt⟩).symm
  have qB : ∀ x : K₀,x^p - x≠MvPolynomial.constantCoeff (qQ ⟨0,hk⟩):=fun x=>by
    dsimp only[qQ];rw[hψ0,MvPolynomial.map_C,MvPolynomial.constantCoeff_C];exact h_no_root x
  obtain ⟨_,_,hbij,hφ_inj⟩ :=
    _ar hp hpe hk qj (by simp[q8,hinit1]) qA qQ qy qB qr
  let bS : Module.Basis (Fin k->Fin p) K₀ S :=
    (_es hp.two_le k qQ).map (LinearEquiv.ofBijective (_e5 p k qQ (_fD hp) qy).toLinearMap hbij)
  have qR : ∀ d : Fin k->Fin p,qr (bS d)=∏ j : Fin k,qF (qE j)^(d j).1:=fun d=>by
    change qr (_e5 p k qQ (_fD hp) qy (_es hp.two_le k qQ d))=_;rw[_co,map_prod,map_prod];refine prod_congr rfl fun j _=>?_
    rw[Y7,Y7];congr 1
    rw[show _e5 p k qQ (_fD hp) qy (_gu p k qQ j)=_fD hp j from by
      change ZJ (_fJ p k qQ) (Zr (_fD hp)).toRingHom _
        (ZK (_fJ p k qQ) (Zw j))=_fD hp j
      rw[ZI];exact MvPolynomial.aeval_X _ j]
    dsimp only[qr,_fD];rw[_bF];simp[qN,qE]
  exact _a6 qF qb qE t ht_eq (by simp[qF,qD,hu]) qr hφ_inj bS qR
private lemma _cD {p : ℕ} [Fact p.Prime] (h5 : (5 : ZMod p)≠0) :
  ZO ((_fY p).comp (ZD (ZQ dvd_rfl (_gA p)) (_gs p))):=by
 rw[show (_fY p).comp (ZD (ZQ dvd_rfl (_gA p)) (_gs p)) =
    (ZE (_fY p (_gs p)) : Y0 (ZMod p) →ₐ[ZMod p] ZW (ZMod p)).toRingHom from by
  apply Polynomial.ringHom_ext
  . intro c;simpa using Y3 (fun f : ZMod p →+* ZW (ZMod p)=>f c) (ZP ((_fY p).comp (ZQ dvd_rfl (_gA p))) _)
  . simp]
 exact _aa h5
lemma _bR : ZO (_fY 2):=by
  have qg : (5 : ZMod 2)≠0:=by decide
  have : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩;let qi:=Y0 (ZMod 2);have qo : (2 : _gA 2)=0:=CharP.cast_eq_zero (_gA 2) 2
  have qq : (-1 : _gA 2)=1:=by linear_combination -qo
  have qa : _gt 2=_gs 2:=by
    have qj:=_bV (_gs 2) (_gt 2) (_cz 2) (_dA 2) (by rw[_dt,qq]) (fun n _=>_f6 2 n)
    linear_combination qj - _gs 2*qo
  let qb : qi →+* _gA 2:=ZD (ZQ dvd_rfl (_gA 2)) (_gs 2);have qk : qb ZG=_gs 2:=Polynomial.eval₂_X _ _;have qe : ZO ((_fY 2).comp qb):=_cD (p:=2) qg;let qn : ℕ->qi:=fun m=>if m=6 then 1+ZG else 1
  have qr:=_cV (_gs 2) (_gt 2) (_cz 2) (_dA 2)
    (by rw[_dC,qq]) (_da 2) (by rw[_dt,qq]) (fun n _=>_f6 2 n) (_e3 2 7)
  have hb : coeff 2 (_g2 (ZG : qi) ZG 2)=1:=qe <| by
    rw[RingHom.comp_apply,Yb,<- coeff_map,_f2,qk,qr.2.2.2.1,Yb]
  refine _aw (p:=2) (e:=2) (by decide) qb ZG ZG qn
    (ZG^3+ZG^2) qk (by rw[qk,qa]) qe hb (by simp[qn])
    (fun r hr1 hrlt=>by interval_cases r <;> simp[qn,_dA,_dC,_da,_dt,qq,qr.1,qr.2.1,qr.2.2.1,qk])
    (fun {R} _ _ _ z hz0 hinit hfg hfrob=>by
      have qf:=_cV (Y1 qi R ZG) (Y1 qi R ZG) hz0
        (by simpa[qn] using hinit 1 le_rfl (by decide)) (by simpa[qn] using hinit 2 (by decide) (by decide))
        (by simpa[qn] using hinit 3 (by decide) (by decide)) (by simpa[qn] using hinit 4 (by decide) (by decide))
        (fun n hn=>hfrob n (by simpa using hn)) (fun i j hij=>hfg i j (by omega))
      simpa[Y6,Y7] using qf.2.2.2.2)
    _cU
lemma _b2 : ZO (_fY 3):=by
  have qg : (5 : ZMod 3)≠0:=by decide
  have : Fact (Nat.Prime 3):=⟨Nat.prime_three⟩;let qi:=Y0 (ZMod 3);have qq : (3 : _gA 3)=0:=CharP.cast_eq_zero (_gA 3) 3
  have qr : (-1 : _gA 3)=2:=by linear_combination -qq
  have qa : _gt 3=2*_gs 3+2*_gs 3^2:=by
    have qj:=_bW (_gs 3) (_gt 3) (_cz 3) (_dA 3) (_da 3) (fun n _=>_f6 3 n)
    linear_combination qj - (_gs 3^2+_gs 3)*qq
  let qb : qi →+* _gA 3:=ZD (ZQ dvd_rfl (_gA 3)) (_gs 3);let qs : qi:=2*ZG+2*ZG^2;have qk : qb ZG=_gs 3:=Polynomial.eval₂_X _ _
  have qn : qb qs=_gt 3:=by simp only[qs,Y6,Y5,Y7,Yd,qk,qa]
  have qe : ZO ((_fY 3).comp qb):=_cD (p:=3) qg;let qo : ℕ->qi:=fun | 1=>1 | 2=>2 | 3=>1 | 4=>2 | 5=>1+ZG | 6=>2+ZG | 7=>1+2*ZG | 8=>2 | _=>0
  have qt:=_cX (_gs 3) (_gt 3) (_cz 3) (_dA 3) (by rw[_dC,qr])
    (_da 3) (fun n _=>_f6 3 n) (_e3 3 8)
  have hb : coeff 3 (_g2 (ZG : qi) qs 3)=1:=qe <| by
    rw[RingHom.comp_apply,Yb,<- coeff_map,_f2,qk,qn,qa,qt.2.2.2.2.2.1,Yb]
  refine _aw (p:=3) (e:=1) (by decide) qb ZG qs qo
    (2*ZG^7+ZG^6+ZG^5+ZG^4+ZG^3+ZG^2+2*ZG)
    qk qn qe hb (by simp[qo])
    (fun r hr1 hrlt=>by interval_cases r <;> simp[qo,_dA,_dC,_da,qr,qt.1,qt.2.1,qt.2.2.1,qt.2.2.2.1,qt.2.2.2.2.1,qk,Yd])
    (fun {R} _ _ _ z hz0 hinit hfg hfrob=>by
      have qf:=_cX (Y1 qi R ZG) (Y1 qi R qs) hz0
        (by simpa[qo] using hinit 1 le_rfl (by decide)) (by simpa[qo,Yd] using hinit 2 (by decide) (by decide))
        (by simpa[qo] using hinit 3 (by decide) (by decide)) (fun n hn=>hfrob n (by simpa using hn)) (fun i j hij=>hfg i j (by omega))
      simpa[Y6,Y5,Y7,Yd] using qf.2.2.2.2.2.2)
    _cW
end Nm
end STateGlueTowerCompactlean
section STateGlueGeFiveCompactlean
namespace Nm
open PowerSeries Finset Ns Nn Np Nq Nr OMA.S_arxiv_2607_27702
open Polynomial (natDegree natDegree_add_le natDegree_sub_le natDegree_mul_le natDegree_pow_le
 natDegree_C natDegree_neg natDegree_zero natDegree_one natDegree_C_mul_X_pow_le
 coeff_eq_zero_of_natDegree_lt finsetSum_coeff)
open MvPolynomial (eval₂ eval₂Hom eval₂_C eval₂_X eval₂_add eval₂_mul eval₂_sub eval₂_one eval₂_sum
 eval₂_monomial eval₂_map)
private lemma _dz {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S) (h : Yq (6 : T)) :
 Yq (6 : S):=by simpa only [Yd] using h.map f
private lemma _bs {S : Type*} [Y2 S] (u : S) (hu : (6 : S)*u=1) :
 Yq (6 : S):=isUnit_iff_exists_inv.mpr ⟨u,hu⟩
private lemma _dK {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S)
    (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) : f (_fz h6)=_fz h6S:=by
  have h1 : (2 : S)*f (_fz h6)=1:=by simpa[Y5,Yd] using Y3 f (_cN h6)
  calc f (_fz h6)=(_fz h6S*2)*f (_fz h6):=by rw[Yk _ (2 : S),_cN h6S,Yi]
    _=_fz h6S*(2*f (_fz h6)):=Yj _ _ _
    _=_fz h6S:=by rw[h1,Yh]
private lemma _dL {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S)
    (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) : f (_f0 h6)=_f0 h6S:=by
  have h1 : (3 : S)*f (_f0 h6)=1:=by simpa[Y5,Yd] using Y3 f (_cj h6)
  calc f (_f0 h6)=(_f0 h6S*3)*f (_f0 h6):=by rw[Yk _ (3 : S),_cj h6S,Yi]
    _=_f0 h6S*(3*f (_f0 h6)):=Yj _ _ _
    _=_f0 h6S:=by rw[h1,Yh]
private lemma _eC {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S)
  (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) (a4 : T) : f (_fZ h6 a4)=_fZ h6S (f a4):=by
 simp[_fZ,_dK f h6 h6S,_dL f h6 h6S]
private lemma _eD {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S)
  (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) (a4 a6 : T) : f (_ga h6 a4 a6)=_ga h6S (f a4) (f a6):=by
 simp[_ga,_dK f h6 h6S,_dL f h6 h6S]
private lemma _bD {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S)
    (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) :
    Z8 f ((1 - C (_fz h6)*X).invOfUnit 1)=(1 - C (_fz h6S)*X).invOfUnit 1:=by
  set uR:=(1 - C (_fz h6)*X).invOfUnit 1;set uS:=(1 - C (_fz h6S)*X).invOfUnit 1
  have qa : (1 - C (_fz h6S)*X)*uS=1:=mul_invOfUnit _ _ (by simp)
  have qb : (1 - C (_fz h6S)*X)*Z8 f uR=1:=by
    have h1 : (1 - C (_fz h6)*X)*uR=1:=mul_invOfUnit _ _ (by simp)
    simpa[_dK f h6 h6S] using Y3 (Z8 f) h1
  calc Z8 f uR=(uS*(1 - C (_fz h6S)*X))*Z8 f uR:=by rw[Yk uS,qa,Yi]
    _=uS*((1 - C (_fz h6S)*X)*Z8 f uR):=Yj _ _ _
    _=uS:=by rw[qb,Yh]
private lemma _ci {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S)
  (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) (a4 a6 : T) :
  Z8 f (_dT h6 a4 a6)=_dT h6S (f a4) (f a6):=by
 dsimp only[_dT];rw[Y5,Y6,map_X,Y5,map_C,_eG,
  _bD f h6 h6S,Y5,Y7,_dK f h6 h6S,_dL f h6 h6S]
def _gb {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (A : R) : R :=
 -A - _fz h6^4*_f0 h6
def _gc {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (A B : R) : R :=
 -B - A*(_fz h6^2*_f0 h6) - _fz h6^6*_f0 h6^3
lemma _eW {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S) (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) (A : T) :
 f (_gb h6 A)=_gb h6S (f A):=by simp[_gb,_dK f h6 h6S,_dL f h6 h6S]
lemma _eX {T S : Type*} [Y2 T] [Y2 S] (f : T →+* S) (h6 : Yq (6 : T)) (h6S : Yq (6 : S)) (A B : T) :
 f (_gc h6 A B)=_gc h6S (f A) (f B):=by simp[_gc,_dK f h6 h6S,_dL f h6 h6S]
lemma _el {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (A : R) : _fZ h6 (_gb h6 A)=A:=by simp only[_fZ,_gb];ring
lemma _em {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (a4 : R) : _gb h6 (_fZ h6 a4)=a4:=by simp only[_fZ,_gb];ring
lemma _bS {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (A B : R) :
  _ga h6 (_gb h6 A) (_gc h6 A B)=B:=by
 simp only[_ga,_gb,_gc];linear_combination -(_fz h6^5*_f0 h6^3)*_cN h6+(_fz h6^6*_f0 h6^2)*_cj h6
lemma _en {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (a4 a6 : R) :
  _gc h6 (_fZ h6 a4) (_ga h6 a4 a6)=a6:=by
 simp only[_fZ,_ga,_gc];linear_combination (_fz h6^5*_f0 h6^3)*_cN h6 - (_fz h6^6*_f0 h6^2)*_cj h6
lemma _aF {R : Type*} [Y2 R] {p : ℕ} [CharP R p]
  (hp : p.Prime) (hp5 : 5≤ p) (a4 a6 : R) :
  coeff p (_g2 a4 a6 p) =
   eval₂ (ZQ dvd_rfl R) ![_fZ (_cf hp hp5) a4,_ga (_cf hp hp5) a4 a6] (_fj p):=by
 rw[_bp hp,_ae hp hp5]
 obtain ⟨m,rfl⟩:=hp.odd_of_ne_two (by omega)
 rw[show 2*m+1 - 1=2*((2*m+1 - 1) / 2) by omega,_b7,_fj]
 let ev : ZZ (Fin 2) (ZMod (2*m+1)) →+* R :=
  eval₂Hom (ZQ dvd_rfl R) ![_fZ (_cf hp hp5) a4,_ga (_cf hp hp5) a4 a6]
 simpa[ev] using (_dw ev (Zw 0 : ZZ (Fin 2) (ZMod (2*m+1))) (Zw 1) _).symm
private lemma _bb {S : Type*} [Y2 S] {g : ZW S}
  (hg0 : constantCoeff g=0) : ∀ d m,m < d->coeff m (g^d)=0:=by
 intro d;induction d with
 | zero=>intro _ hm;omega
 | succ d ih =>
  intro m hm;rw[Yn,coeff_mul];apply sum_eq_zero;intro r hr;have qa:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
  by_cases hr2 : r.2=0
  . rw[hr2,coeff_zero_eq_constantCoeff,hg0,Yf]
  . rw[ih r.1 (by omega),Yg]
private lemma _cu {S : Type*} [Y2 S] {f g : ZW S}
   (hg0 : constantCoeff g=0) (n : ℕ) :
   coeff n (f.subst g)=∑ d∈range (n+1),coeff d f*coeff n (g^d):=by
 rw[PowerSeries.coeff_subst' (Z0 hg0),
   finsum_eq_sum_of_support_subset _ (s:=range (n+1))]
 . exact sum_congr rfl fun _ _=>by simp[smul_eq_mul]
 . intro d hd;simp only[Function.mem_support,ne_eq,smul_eq_mul] at hd
   rw[Finset.mem_coe,mem_range];by_contra hlt;push Not at hlt
   exact hd (by rw[_bb hg0 d n (by omega),Yf])
private lemma _dB {S : Type*} [Y2 S] {g : ZW S}
  (hg0 : constantCoeff g=0) : ∀ d,coeff d (g^d)=coeff 1 g^d:=by
 intro d;induction d with
 | zero=>simp
 | succ d ih =>
  rw[Yn,Yn,coeff_mul,sum_eq_single (d,1)]
  . rw[ih]
  . intro r hr hne;have qb:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    by_cases hr2 : r.2=0
    . rw[hr2,coeff_zero_eq_constantCoeff,hg0,Yf]
    . rw[_bb hg0 d r.1 (by by_contra h;exact hne (Prod.ext (by omega) (by omega))),Yg]
  . intro hnot
    have qa : (d,1)∈antidiagonal (d+1):=Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl;exact absurd qa hnot
private lemma _b8 {S : Type*} [Y2 S] {f g : ZW S}
  (hf0 : constantCoeff f=0) (hg0 : constantCoeff g=0) {B : ℕ}
  (hfg : ∀ r < B,coeff r f=coeff r g) :
  ∀ k n,1≤ k->n < B+(k - 1)->coeff n (f^k)=coeff n (g^k):=by
 intro k;induction k with
 | zero=>intro _ h;omega
 | succ k ihk =>
  intro n _ hn
  by_cases hk0 : k=0
  . subst hk0;rw[Yo,Yo];exact hfg n (by omega)
  . rw[Yn,Yn,coeff_mul,coeff_mul];refine sum_congr rfl fun r hr=>?_
    have qa:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    by_cases hr2 : r.2=0
    . rw[hr2,coeff_zero_eq_constantCoeff,hf0,hg0,Yf,Yf]
    . by_cases hr1 : r.1 < k
      . rw[_bb hf0 k r.1 hr1,_bb hg0 k r.1 hr1,Yg,Yg]
      . rw[ihk r.1 (by omega) (by omega),hfg r.2 (by omega)]
private lemma _bT {S : Type*} [Y2 S] {L f g : ZW S}
    (hL0 : constantCoeff L=0) (hL1 : coeff 1 L=1) (hf0 : constantCoeff f=0) (hg0 : constantCoeff g=0)
    (heq : L.subst f=L.subst g) : f=g:=by
  ext m;induction m using ZT with
  | h m ih =>
    by_cases hm0 : m=0
    . subst hm0;rw[coeff_zero_eq_constantCoeff,hf0,hg0]
    . have qa:=Y3 (coeff m) heq
      rw[_cu hf0 m,_cu hg0 m] at qa
      have qb : ∀ h : ZW S,constantCoeff h=0 ->
          ∑ d∈range (m+1),coeff d L*coeff m (h^d)=coeff m h+∑ d∈Icc 2 m,coeff d L*coeff m (h^d):=fun h _=>by
        rw[<- add_sum_erase _ _ (mem_range.mpr (by omega : 0 < m+1)),
          <- add_sum_erase _ _ (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega : 1 < m+1)⟩),
          coeff_zero_eq_constantCoeff,hL0,Yg,Ym,hL1,Yi,Yo]
        congr 1;exact sum_congr (by ext d;simp only[mem_erase,mem_range,mem_Icc];omega) fun _ _=>rfl
      rw[qb f hf0,qb g hg0,sum_congr rfl fun d hd=>by
        rw[_b8 hf0 hg0 (fun r hr=>ih r hr) d m (by have:=(mem_Icc.mp hd).1;omega) (by have:=(mem_Icc.mp hd).1;omega)]] at qa
      exact add_right_cancel qa
private lemma _dk {A B : Type*} [Y2 A] [Y2 B] (f : A →+* B)
  (hf : ZO f) (h6A : Yq (6 : A)) (h6B : Yq (6 : B)) (a4 a6 : A) (n : ℕ)
  (hB : (_dT h6B (f a4) (f a6)).subst (_g2 (f a4) (f a6) n) =
   (_eP (_fZ h6B (f a4)) (_ga h6B (f a4) (f a6)) n).subst (_dT h6B (f a4) (f a6))) :
  (_dT h6A a4 a6).subst (_g2 a4 a6 n) =
   (_eP (_fZ h6A a4) (_ga h6A a4 a6) n).subst (_dT h6A a4 a6):=by
 have qa : ZO (Z8 f):=fun p q h =>
  PowerSeries.ext fun m=>hf (by have:=Y3 (coeff m) h;rwa [coeff_map,coeff_map] at this)
 apply qa
 rw[_ez f (Z0 (_ca a4 a6 n)),
  _ez f (_bg h6A a4 a6),_ci f h6A h6B,_f2 f,
  show Z8 f (_eP (_fZ h6A a4) (_ga h6A a4 a6) n) =
   _eP (_fZ h6B (f a4)) (_ga h6B (f a4) (f a6)) n from by
   dsimp only[_eP];rw[_dN f,Ya,_eC f h6A h6B,_eD f h6A h6B]]
 exact hB
private lemma _dj {A B : Type*} [Y2 A] [Y2 B] (f : A →+* B)
  (h6A : Yq (6 : A)) (h6B : Yq (6 : B)) (a4 a6 : A) (n : ℕ)
  (hA : (_dT h6A a4 a6).subst (_g2 a4 a6 n) =
   (_eP (_fZ h6A a4) (_ga h6A a4 a6) n).subst (_dT h6A a4 a6)) :
  (_dT h6B (f a4) (f a6)).subst (_g2 (f a4) (f a6) n) =
   (_eP (_fZ h6B (f a4)) (_ga h6B (f a4) (f a6)) n).subst (_dT h6B (f a4) (f a6)):=by
 have qa:=Y3 (Z8 f) hA
 rwa [_ez f (Z0 (_ca a4 a6 n)),
  _ez f (_bg h6A a4 a6),_ci f h6A h6B,_f2 f,
  show Z8 f (_eP (_fZ h6A a4) (_ga h6A a4 a6) n) =
   _eP (_fZ h6B (f a4)) (_ga h6B (f a4) (f a6)) n from by
   dsimp only[_eP];rw[_dN f,Ya,_eC f h6A h6B,_eD f h6A h6B]] at qa
lemma _aK {R : Type*} [Y2 R] (h6 : Yq (6 : R)) (a4 a6 : R) (n : ℕ) :
  (_dT h6 a4 a6).subst (_g2 a4 a6 n) =
   (_eP (_fZ h6 a4) (_ga h6 a4 a6) n).subst (_dT h6 a4 a6):=by
 have qs:=_bs (S:=_gk) (Zx (1 / 6 : ℚ)) (by
  change (6 : _gk)*Zx (1 / 6 : ℚ)=1
  rw[show (6 : _gk)=Zx (6 : ℚ) by rw[<- Yd (Zx : ℚ →+* _gk) 6],<- Y5];norm_num)
 have hQ : (_dT qs a4U a6U).subst (_g2 a4U a6U n) =
   (_eP (_fZ qs a4U) (_ga qs a4U a6U) n).subst (_dT qs a4U a6U):=by
  set AQ:=_fZ qs a4U;set BQ:=_ga qs a4U a6U;set qj:=_dT qs a4U a6U
  have qk : (_fC 0 AQ BQ).subst qj=_gQ a4U a6U:=_cc
   (by rw[_cx];exact Z2 (_a5 qs a4U a6U) _ (_bq 0 AQ BQ))
   (by rw[PowerSeries.derivative_subst (_bg qs a4U a6U),_cb,<- _ej,_dv];exact _aq qs a4U a6U)
  have qb:=_a5 qs a4U a6U;have qe:=_ca a4U a6U n;have qn:=_aV 0 AQ BQ n
  apply _bT (_bq 0 AQ BQ) (_cs 0 AQ BQ)
   (Z2 qe _ qb) (Z2 qb _ qn)
  rw[<- Z5 (_bg qs a4U a6U) (Z0 qe),
   <- Z5 (Z0 qn) (_bg qs a4U a6U),
   qk,_df]
  rw[_aQ,<- Z4 (_bg qs a4U a6U),Y5,Ye,Z4,qk]
 let Z6:=Localization.Away (6 : ℤ);let qf:=ZZ (Fin 2) Z6
 have qo : Yq (6 : Z6):=by simpa using IsLocalization.Away.algebraMap_isUnit (S:=Z6) (6 : ℤ)
 obtain ⟨u6,hu6⟩:=isUnit_iff_exists_inv.mp qo
 have qq:=_bs (S:=qf) (Zx u6) (by
  change (6 : qf)*Zx u6=1
  rw[show (6 : qf)=Zx (6 : Z6) by rw[<- Yd (Zx : Z6 →+* qf) 6],<- Y5,hu6,Yb])
 let qg : Z6 →+* ℚ:=IsLocalization.Away.lift (6 : ℤ) (g:=Int.castRingHom ℚ) (by simp[isUnit_iff_ne_zero])
 have qa : ZO qg:=(injective_iff_map_eq_zero _).mpr fun x hx=>by
  obtain ⟨⟨a,s⟩,hxs⟩:=IsLocalization.surj (Submonoid.powers (6 : ℤ)) x
  have qr : qg (Y1 ℤ Z6 a)=0:=by have:=Y3 qg hxs;rw[Y5,hx,Yg] at this;exact this.symm
  have qt : (a : ℚ)=0:=(IsLocalization.lift_eq _ a).symm.trans qr;rw[Int.cast_eq_zero.mp qt,Ya] at hxs;exact (IsLocalization.map_units Z6 s).mul_left_eq_zero.mp hxs
 have qu:=_dk (Zv qg : qf →+* _gk) (MvPolynomial.map_injective qg qa)
  qq qs (Zw 0 : qf) (Zw 1 : qf) n (by
   rw[show (Zv qg : qf →+* _gk) (Zw 0)=a4U from MvPolynomial.map_X _ 0,
    show (Zv qg : qf →+* _gk) (Zw 1)=a6U from MvPolynomial.map_X _ 1];exact hQ)
 let qi : Z6 →+* R:=IsLocalization.Away.lift (6 : ℤ) (g:=Int.castRingHom R) (by simpa using h6)
 have hR:=_dj (eval₂Hom qi ![a4,a6] : qf →+* R) qq h6 (Zw 0 : qf) (Zw 1 : qf) n qu
 rw[show (eval₂Hom qi ![a4,a6] : qf →+* R) (Zw 0)=a4 from Zj _ _ 0,
  show (eval₂Hom qi ![a4,a6] : qf →+* R) (Zw 1)=a6 from Zj _ _ 1] at hR
 exact hR
private lemma _cL {F : Type*} [Y2 F] {ι : Type*} (s : Finset ι)
  (f : ι -> Y0 F) (d : ℕ) (h : ∀ i∈s,(f i).natDegree≤ d) : (∑ i∈s,f i).natDegree≤ d:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw[sum_insert ha];exact Y4 (natDegree_add_le _ _) (max_le (h a (mem_insert_self _ _)) (ih fun i hi=>h i (mem_insert_of_mem hi)))
private lemma _bz {F : Type*} [Y2 F] {p q : Y0 F} {a b : ℕ}
 (hp : p.natDegree≤ a) (hq : q.natDegree≤ b) : (p*q).natDegree≤ a+b:=Y4 natDegree_mul_le (Nat.add_le_add hp hq)
private lemma _b0 {F : Type*} [Y2 F] {p : Y0 F} {a : ℕ}
 (hp : p.natDegree≤ a) (k : ℕ) : (p^k).natDegree≤ k*a:=Y4 natDegree_pow_le (Nat.mul_le_mul_left k hp)
private lemma _fa {R : Type*} [Y2 R] (a4 a6 : R) {k : ℕ} (hk : k < 3) : _gd a4 a6 k=0:=by
 interval_cases k <;> simp[_eE,_fc,_fd]
private lemma _c2 {F : Type*} [Y2 F] (h6 : Yq (6 : F)) (A₀ : F) :
    (_gb (_dz ZH h6) (ZH A₀*ZG^4)).natDegree≤ 4:=by
  set qa:=_dz ZH h6
  have h2 : (_fz qa).natDegree=0:=by rw[<- _dK ZH h6 qa,natDegree_C]
  have h3 : (_f0 qa).natDegree=0:=by rw[<- _dL ZH h6 qa,natDegree_C]
  exact Y4 (natDegree_sub_le _ _) (max_le (by rw[natDegree_neg];exact natDegree_C_mul_X_pow_le A₀ 4)
    (Y4 (_bz (_b0 (le_of_eq h2) 4) (le_of_eq h3)) (by omega)))
private lemma _c3 {F : Type*} [Y2 F] (h6 : Yq (6 : F)) (A₀ B₀ : F) :
    (_gc (_dz ZH h6) (ZH A₀*ZG^4) (ZH B₀*ZG^6)).natDegree≤ 6:=by
  set qa:=_dz ZH h6
  have h2 : (_fz qa).natDegree=0:=by rw[<- _dK ZH h6 qa,natDegree_C]
  have h3 : (_f0 qa).natDegree=0:=by rw[<- _dL ZH h6 qa,natDegree_C]
  have hc : (_fz qa^2*_f0 qa).natDegree≤ 0 :=
    Y4 (_bz (_b0 (le_of_eq h2) 2) (le_of_eq h3)) (by omega)
  exact Y4 (natDegree_sub_le _ _) (max_le
    (Y4 (natDegree_sub_le _ _) (max_le (by rw[natDegree_neg];exact natDegree_C_mul_X_pow_le B₀ 6)
      (Y4 (_bz (natDegree_C_mul_X_pow_le A₀ 4) hc) (by omega))))
    (Y4 (_bz (_b0 (le_of_eq h2) 6) (_b0 (le_of_eq h3) 3)) (by omega)))
private lemma _ch {F : Type*} [Y2 F] {a4 a6 : Y0 F}
    (h4 : a4.natDegree≤ 4) (h6 : a6.natDegree≤ 6) : ∀ n,(_gd a4 a6 n).natDegree≤ n - 3:=by
  intro n;induction n using ZT with
  | h n ih =>
    match n with
    | 0=>simp[_eE] | 1=>simp[_fc] | 2=>simp[_fd] | 3=>simp[_e1]
    | n+4 =>
      rw[_dn]
      refine Y4 (natDegree_sub_le _ _) (max_le (Y4 (natDegree_sub_le _ _) (max_le (Y4 (ih (n+3) (by omega)) (by omega)) ?_)) ?_)
      . rw[mul_sum];refine _cL _ _ (n+1) fun r hr=>?_
        have qa:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
        by_cases h1 : r.1 < 3
        . rw[_fa a4 a6 h1,Yg,Yf,natDegree_zero];omega
        . by_cases h2 : r.2 < 3
          . rw[_fa a4 a6 h2,Yf,Yf,natDegree_zero];omega
          . exact Y4 (_bz h4 (_bz (ih r.1 (by omega)) (ih r.2 (by omega)))) (by omega)
      . rw[mul_sum];refine _cL _ _ (n+1) fun i hi=>?_
        have qb:=mem_Ico.mp hi
        by_cases hi3 : i < 3
        . rw[_fa a4 a6 hi3,Yg,Yf,natDegree_zero];omega
        . rw[mul_sum,mul_sum];refine _cL _ _ (n+1) fun j hj=>?_
          have qe:=mem_Ico.mp hj
          by_cases hj3 : j < 3
          . rw[_fa a4 a6 hj3,Yg,Yf,Yf,natDegree_zero];omega
          . by_cases hk3 : n+4 - i - j < 3
            . rw[_fa a4 a6 hk3,Yf,Yf,Yf,natDegree_zero];omega
            . exact Y4 (_bz h6 (_bz (ih i (by omega))
                (_bz (ih j (by omega)) (ih (n+4 - i - j) (by omega))))) (by omega)
private lemma _at {F : Type*} [Y2 F] {a4 a6 : Y0 F}
    (h4 : a4.natDegree≤ 4) (h6 : a6.natDegree≤ 6) : ∀ n,(coeff n (_eB a4 a6)).natDegree≤ n:=by
  have qa : ∀ k,(coeff k (_eT a4 a6)).natDegree≤ k:=fun k=>by
    rw[_eT,Y6,Y6,Y8]
    have qf : (coeff k (1 : (Y0 F)⟦X⟧)).natDegree≤ k:=by by_cases hk : k=0 <;> simp[hk]
    have qg : (coeff k (X : (Y0 F)⟦X⟧)).natDegree≤ k:=by
      by_cases hk : k=1
      . subst hk;simp
      . simp[coeff_X,hk]
    have qi : (coeff k (C (2*a4)*X*_fP a4 a6)).natDegree≤ k:=by
      rw[Yj,coeff_C_mul];cases k with
      | zero=>rw[coeff_zero_eq_constantCoeff,Y5,constantCoeff_X,Yg,Yf];simp
      | succ k =>
        rw[coeff_succ_X_mul,_dX]
        by_cases hk3 : k < 3
        . rw[_fa a4 a6 hk3,Yf,natDegree_zero];omega
        . exact Y4 (_bz (Y4 natDegree_mul_le (by simp[h4]) : (2*a4).natDegree≤ 4) (_ch h4 h6 k)) (by omega)
    have qj : (coeff k (C (3*a6)*_fP a4 a6^2)).natDegree≤ k:=by
      rw[coeff_C_mul,sq,coeff_mul,mul_sum];refine _cL _ _ k fun r hr=>?_
      have hr':=Finset.HasAntidiagonal.mem_antidiagonal.mp hr;rw[_dX,_dX]
      by_cases h1 : r.1 < 3
      . rw[_fa a4 a6 h1,Yg,Yf,natDegree_zero];omega
      . by_cases h2 : r.2 < 3
        . rw[_fa a4 a6 h2,Yf,Yf,natDegree_zero];omega
        . exact Y4 (_bz (Y4 natDegree_mul_le (by simp[h6]) : (3*a6).natDegree≤ 6)
            (_bz (_ch h4 h6 r.1) (_ch h4 h6 r.2))) (by omega)
    exact Y4 (natDegree_add_le _ _) (max_le (Y4 (natDegree_add_le _ _) (max_le (Y4 (natDegree_sub_le _ _) (max_le qf qg)) qi)) qj)
  intro n;induction n using ZT with
  | h n ih =>
    by_cases hn0 : n=0
    . subst hn0;rw[coeff_zero_eq_constantCoeff,_aM];simp
    . have qb:=Y3 (coeff n) (_aJ a4 a6)
      have qe : (0,n)∈antidiagonal n:=Finset.HasAntidiagonal.mem_antidiagonal.mpr (Ym n)
      rw[coeff_one,if_neg hn0,coeff_mul,<- add_sum_erase _ _ qe,
        coeff_zero_eq_constantCoeff,_aX,Yi] at qb
      rw[show coeff n (_eB a4 a6)=- ∑ r∈(antidiagonal n).erase (0,n),coeff r.1 (_eT a4 a6)*coeff r.2 (_eB a4 a6) by linear_combination qb,
        natDegree_neg]
      refine _cL _ _ n fun r hr=>?_
      have hr':=Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_erase.mp hr).2
      have qk : r.2 < n:=by by_contra hge;exact (mem_erase.mp hr).1 (Prod.ext (by omega) (by omega))
      exact Y4 (_bz (qa r.1) (ih r.2 qk)) (by omega)
private lemma _am {F : Type*} [Y2 F]
  (h6 : Yq (6 : F)) {a4 a6 : Y0 F} (h4 : a4.natDegree≤ 4) (h6d : a6.natDegree≤ 6) :
  ∀ n,2≤ n->(coeff n (_dT (_dz ZH h6) a4 a6)).natDegree≤ n - 2:=by
 set qe:=_dz ZH h6
 have qb : ∀ k,(coeff k ((1 - C (_fz qe)*X).invOfUnit 1)).natDegree=0:=fun k=>by
  rw[<- _bD ZH h6 qe,coeff_map,natDegree_C]
 have qa : (_fz qe^2*_f0 qe).natDegree=0:=by
  rw[<- _dK ZH h6 qe,<- _dL ZH h6 qe,<- Y7,<- Y5,natDegree_C]
 intro n hn2;dsimp only[_dT];rw[coeff_mul];refine _cL _ _ (n - 2) fun r hr=>?_
 have qf:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr;rw[Y6,coeff_C_mul,_dX]
 have h1 : (coeff r.1 (X : (Y0 F)⟦X⟧)).natDegree≤ 0:=by
  by_cases h : r.1=1
  . rw[h];simp
  . simp[coeff_X,h]
 have h2 : (_fz qe^2*_f0 qe*_gd a4 a6 r.1).natDegree≤ n - 2:=by
  by_cases hr3 : r.1 < 3
  . rw[_fa a4 a6 hr3,Yf,natDegree_zero];omega
  . exact Y4 (_bz (le_of_eq qa) (_ch h4 h6d r.1)) (by omega)
 exact Y4 (_bz (Y4 (natDegree_add_le _ _) (max_le (Y4 h1 (by omega)) h2)) (le_of_eq (qb r.2))) (by omega)
private lemma _bx {F : Type*} [Y2 F] {f : ZW (Y0 F)}
  (hf0 : constantCoeff f=0) {B : ℕ} (hf : ∀ k,1≤ k->k≤ B->(coeff k f).natDegree≤ k - 1) :
  ∀ d m,1≤ d->m≤ B+(d - 1)->(coeff m (f^d)).natDegree≤ m - d:=by
 intro d;induction d with
 | zero=>intro _ h;omega
 | succ d ih =>
  intro m _ hm
  by_cases hd0 : d=0
  . subst hd0;rw[Yo]
    by_cases hm0 : m=0
    . subst hm0;rw[coeff_zero_eq_constantCoeff,hf0];simp
    . exact hf m (by omega) (by omega)
  . rw[Yn,coeff_mul];refine _cL _ _ (m - (d+1)) fun r hr=>?_
    have qa:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    by_cases hr2 : r.2=0
    . rw[hr2,coeff_zero_eq_constantCoeff,hf0,Yf,natDegree_zero];omega
    . by_cases hr1 : r.1 < d
      . rw[_bb hf0 d r.1 hr1,Yg,natDegree_zero];omega
      . exact Y4 (_bz (ih r.1 (by omega) (by omega)) (hf r.2 (by omega) (by omega))) (by omega)
private lemma _a3 {F : Type*} [Y2 F] {f : ZW (Y0 F)}
  (hf0 : constantCoeff f=0) (hf1 : (coeff 1 f).natDegree=0) (hf2 : ∀ k,2≤ k->(coeff k f).natDegree≤ k - 2) :
  ∀ d m,1≤ d->d < m->(coeff m (f^d)).natDegree≤ m - d - 1:=by
 have qa : ∀ k,1≤ k->(coeff k f).natDegree≤ k - 1:=fun k hk=>by
  by_cases hk1 : k=1
  . subst hk1;rw[hf1]
  . exact Y4 (hf2 k (by omega)) (by omega)
 intro d;induction d with
 | zero=>intro _ h;omega
 | succ d ih =>
  intro m _ hm
  by_cases hd0 : d=0
  . subst hd0;rw[Yo];exact hf2 m (by omega)
  . rw[Yn,coeff_mul];refine _cL _ _ (m - (d+1) - 1) fun r hr=>?_
    have qb:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    by_cases hr2 : r.2=0
    . rw[hr2,coeff_zero_eq_constantCoeff,hf0,Yf,natDegree_zero];omega
    . by_cases hr1 : r.1 < d
      . rw[_bb hf0 d r.1 hr1,Yg,natDegree_zero];omega
      . by_cases hr1_gt : d < r.1
        . exact Y4 (_bz (ih r.1 (by omega) hr1_gt) (qa r.2 (by omega))) (by omega)
        . exact Y4 (_bz
          (_bx hf0 (B:=r.1) (fun k hk _=>qa k hk) d r.1 (by omega) (by omega))
          (hf2 r.2 (by omega))) (by omega)
private lemma _a7 {F : Type*} [Y2 F] (h6 : Yq (6 : F)) (A₀ B₀ : F) (n : ℕ) :
    let h6P:=_dz ZH h6;let a4_t:=_gb h6P (ZH A₀*ZG^4);let a6_t:=_gc h6P (ZH A₀*ZG^4) (ZH B₀*ZG^6)
    ∀ m,1≤ m->(coeff m (_g2 a4_t a6_t n)).natDegree≤ m - 1 ∧
      (coeff m (_g2 a4_t a6_t n)).coeff (m - 1)=coeff m (_eP A₀ B₀ n):=by
  intro h6P a4_t a6_t;set qr:=_dT h6P a4_t a6_t;set f:=_g2 a4_t a6_t n;have qf:=_a5 h6P a4_t a6_t;have qg:=_aU h6P a4_t a6_t;have qi:=_am h6 (_c2 h6 A₀) (_c3 h6 A₀ B₀);have qs:=_ca a4_t a6_t n;have qj:=_aK h6P a4_t a6_t n;rw[_el,_bS] at qj
  have qa : ∀ d,1≤ d->coeff d (_eP (ZH A₀*ZG^4) (ZH B₀*ZG^6) n) =
      ZH (coeff d (_eP A₀ B₀ n))*ZG^(d - 1):=fun d hd=>by
    dsimp only[_eP];have qt:=_aT (ZG : Y0 F) 0 (ZH A₀) (ZH B₀) n d hd;rw[Yf,Yk (ZG^4),Yk (ZG^6)] at qt;rw[qt,Yk];congr 1;have qq:=_dN (ZH : F →+* Y0 F) 0 A₀ B₀ n;rw[Ya] at qq;rw[<- qq,coeff_map]
  intro m;induction m using ZT with
  | h m ih =>
    intro hm1;have qu:=Y3 (coeff m) qj;rw[_cu qs m,_cu qf m] at qu
    have hL : ∑ d∈range (m+1),coeff d qr*coeff m (f^d)=coeff m f+∑ d∈Icc 2 m,coeff d qr*coeff m (f^d):=by
      rw[<- add_sum_erase _ _ (mem_range.mpr (by omega : 0 < m+1)),
        <- add_sum_erase _ _ (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega : 1 < m+1)⟩),
        coeff_zero_eq_constantCoeff,qf,Yg,Ym,qg,Yi,Yo]
      congr 1;exact sum_congr (by ext d;simp only[mem_erase,mem_range,mem_Icc];omega) fun _ _=>rfl
    have hR : ∑ d∈range (m+1),coeff d (_eP (ZH A₀*ZG^4) (ZH B₀*ZG^6) n)*coeff m (qr^d) =
        ZH (coeff m (_eP A₀ B₀ n))*ZG^(m - 1) +
        ∑ d∈Ico 1 m,coeff d (_eP (ZH A₀*ZG^4) (ZH B₀*ZG^6) n)*coeff m (qr^d):=by
      rw[<- add_sum_erase _ _ (mem_range.mpr (by omega : m < m+1)),
        <- add_sum_erase _ _ (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega : 0 < m+1)⟩),
        coeff_zero_eq_constantCoeff,show constantCoeff (_eP (ZH A₀*ZG^4) (ZH B₀*ZG^6) n)=0 from _aV 0 _ _ n,
        Yg,Ym,qa m hm1,_dB qf m,qg,one_pow,Yh]
      congr 1;exact sum_congr (by ext d;simp only[mem_erase,mem_range,mem_Ico];omega) fun _ _=>rfl
    rw[hL,hR] at qu;set qk:=∑ d∈Icc 2 m,coeff d qr*coeff m (f^d);set qn:=∑ d∈Ico 1 m,coeff d (_eP (ZH A₀*ZG^4) (ZH B₀*ZG^6) n)*coeff m (qr^d)
    have qb : qk.natDegree≤ m - 2:=_cL _ _ (m - 2) fun d hd=>by
      have hd':=mem_Icc.mp hd
      exact Y4 (_bz (qi d hd'.1)
        (_bx qs (B:=m - 1) (fun k hk1 hkB=>(ih k (by omega) hk1).1) d m (by omega) (by omega))) (by omega)
    have qe : qn.natDegree≤ m - 2:=_cL _ _ (m - 2) fun d hd=>by
      have hd':=mem_Ico.mp hd;rw[qa d hd'.1]
      exact Y4 (_bz (natDegree_C_mul_X_pow_le _ _)
        (_a3 qf (by rw[qg,natDegree_one]) qi d m hd'.1 hd'.2)) (by omega)
    have qv : coeff m f=ZH (coeff m (_eP A₀ B₀ n))*ZG^(m - 1)+(qn - qk):=by linear_combination qu
    have qo : (qn - qk).natDegree≤ m - 2:=Y4 (natDegree_sub_le _ _) (max_le qe qb)
    refine ⟨by rw[qv];exact Y4 (natDegree_add_le _ _) (max_le (natDegree_C_mul_X_pow_le _ _) (Y4 qo (by omega))),?_⟩
    by_cases hm1_eq : m=1
    . subst hm1_eq;simp[qv,qk,qn]
    . rw[qv,Polynomial.coeff_add,Zz,if_pos rfl,coeff_eq_zero_of_natDegree_lt (by omega),Yl]
def _fy (p : ℕ) {R : Type*} [Y2 R] [CharP R p] (a4 a6 : R) : ℕ->R
 | 0=>0
 | 1=>1
 | r+2 =>
  let zTrunc : ZW R:=Z9 fun s=>if _ : s < r+2 then _fy p a4 a6 s else 0
  (-1 : R)^(r+1)*ZQ dvd_rfl R (((r+2 : ℕ) : ZMod p)⁻¹) -
   ∑ d∈Icc 2 (r+2),ZQ dvd_rfl R ((d : ZMod p)⁻¹)*coeff (d - 1) (_eB a4 a6)*coeff (r+2) (zTrunc^d)
private lemma _dJ (p : ℕ) {R : Type*} [Y2 R] [CharP R p] (a4 a6 : R) : _fy p a4 a6 0=0:=by rw[_fy]
private lemma _ec (p : ℕ) {R : Type*} [Y2 R] [CharP R p] (a4 a6 : R) : _fy p a4 a6 1=1:=by rw[_fy]
private lemma _eb (p : ℕ) {A B : Type*} [Y2 A] [Y2 B] [CharP A p] [CharP B p] (f : A →+* B) (a4 a6 : A) :
  ∀ r,f (_fy p a4 a6 r)=_fy p (f a4) (f a6) r:=by
 intro r;induction r using ZT with
 | h r ih =>
  match r with
  | 0=>simp[_dJ] | 1=>simp[_ec]
  | r+2 =>
   rw[_fy,_fy,Y8,Y5,Y7,Y9,Yb,Yc]
   have qa : ∀ c : ZMod p,f (ZQ dvd_rfl A c)=ZQ dvd_rfl B c:=fun c =>
    Y3 (fun g : ZMod p →+* B=>g c) (ZP (f.comp (ZQ dvd_rfl A)) _)
   rw[qa];congr 1;refine sum_congr rfl fun d _=>?_
   rw[Y5,Y5,qa,<- coeff_map,_d3];congr 1
   rw[<- coeff_map,Y7,show Z8 f (Z9 fun s=>if _ : s < r+2 then _fy p a4 a6 s else 0) =
    Z9 fun s=>if _ : s < r+2 then _fy p (f a4) (f a6) s else 0 from by
     ext s;rw[coeff_map,coeff_mk,coeff_mk];split_ifs with hs
     . exact ih s hs
     . exact Ya f]
private lemma _by (p : ℕ) {F : Type*} [Y2 F] [CharP F p]
  {a4 a6 : Y0 F} (h4 : a4.natDegree≤ 4) (h6 : a6.natDegree≤ 6) :
  ∀ r,1≤ r->(_fy p a4 a6 r).natDegree≤ r - 1:=by
 have : CharP (Y0 F) p:=charP_of_injective_ringHom Polynomial.C_injective p
 have qa : ∀ c : ZMod p,(ZQ dvd_rfl (Y0 F) c).natDegree=0:=fun c=>by
  rw[<- Y3 (fun g : ZMod p →+* Y0 F=>g c) (ZP (Polynomial.C.comp (ZQ dvd_rfl F)) _),RingHom.comp_apply,natDegree_C]
 intro r;induction r using ZT with
 | h r ih =>
  intro hr1;match r with
  | 0=>omega | 1=>simp[_ec]
  | r+2 =>
   rw[_fy];refine Y4 (natDegree_sub_le _ _) (max_le ?_ ?_)
   . exact Y4 (_bz (le_of_eq (by rw[show (-1 : Y0 F)=ZH (-1 : F) by simp,<- Y7,natDegree_C])) (le_of_eq (qa _))) (by omega)
   . refine _cL _ _ (r+1) fun d hd=>?_
     have qb:=mem_Icc.mp hd;set zT : ZW (Y0 F):=Z9 fun s=>if _ : s < r+2 then _fy p a4 a6 s else 0
     have qe : constantCoeff zT=0:=by rw[<- coeff_zero_eq_constantCoeff,coeff_mk,dif_pos (by omega),_dJ]
     have h1 : (ZQ dvd_rfl (Y0 F) ((d : ZMod p)⁻¹)*coeff (d - 1) (_eB a4 a6)).natDegree≤ d - 1 :=
      Y4 (_bz (le_of_eq (qa _)) (_at h4 h6 (d - 1))) (by omega)
     exact Y4 (_bz h1
      (_bx qe (B:=r+1) (fun k hk1 hkB=>by rw[coeff_mk,dif_pos (by omega)];exact ih k (by omega) hk1) d (r+2) (by omega) (by omega))) (by omega)
private lemma _bd (p : ℕ) [Fact p.Prime] :
    ∀ r < p,coeff r (_hR p)=_fy p (_gs p) (_gt p) r:=by
  have hp : p.Prime:=Fact.out;let π : _f8 p →+* _gA p:=ZK (ZM {(p : _f8 p)})
  have qa : ∀ d,1≤ d->d < p->∃ hd : Zx ((d : ℚ)⁻¹)∈_f8 p,
      π ⟨Zx ((d : ℚ)⁻¹),hd⟩=ZQ dvd_rfl (_gA p) ((d : ZMod p)⁻¹):=fun d hd1 hdp=>by
    have qk : ¬ p ∣ d:=Nat.not_dvd_of_pos_of_lt hd1 hdp;have qf : Zx ((d : ℚ)⁻¹)∈_f8 p:=Subring.subset_closure (Or.inr ⟨d,qk,rfl⟩);refine ⟨qf,?_⟩
    have qg : (d : _gA p)*ZQ dvd_rfl (_gA p) ((d : ZMod p)⁻¹)=1:=by
      rw[<- Ye (ZQ dvd_rfl (_gA p)) d,<- Y5,
        mul_inv_cancel₀ (fun h0=>qk ((ZMod.natCast_eq_zero_iff d p).mp h0)),Yb]
    have qi : (d : _gA p)*π ⟨Zx ((d : ℚ)⁻¹),qf⟩=1:=by
      rw[<- Ye π d,<- Y5,show (d : _f8 p)*⟨Zx ((d : ℚ)⁻¹),qf⟩=1 from ZV (by
        change (d : _gk)*Zx ((d : ℚ)⁻¹)=1
        rw[<- Ye Zx d,<- Y5,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),Yb]),Yb]
    calc π ⟨Zx ((d : ℚ)⁻¹),qf⟩=(ZQ dvd_rfl (_gA p) ((d : ZMod p)⁻¹)*(d : _gA p))*π ⟨Zx ((d : ℚ)⁻¹),qf⟩:=by rw[Yk _ (d : _gA p),qg,Yi]
      _=ZQ dvd_rfl (_gA p) ((d : ZMod p)⁻¹)*((d : _gA p)*π ⟨Zx ((d : ℚ)⁻¹),qf⟩):=Yj _ _ _
      _=_:=by rw[qi,Yh]
  have qj : ∀ r,1≤ r->coeff r (_gz _gk)=(-1 : _gk)^(r - 1)*Zx ((r : ℚ)⁻¹):=by
    have qq : ∀ k,coeff k ((1+X : ZW _gk).invOfUnit 1)=(-1 : _gk)^k:=fun k=>by
      induction k with
      | zero =>
        have h:=Y3 constantCoeff (mul_invOfUnit (1+X : ZW _gk) 1 (by simp))
        simp only[Y5,Y6,Yb,constantCoeff_X,Yl,Yi] at h;rw[coeff_zero_eq_constantCoeff,h,Yp]
      | succ k ih =>
        have h:=Y3 (coeff (k+1)) (mul_invOfUnit (1+X : ZW _gk) 1 (by simp))
        rw[coeff_one,if_neg (by omega),add_mul,Yi,Y6,coeff_succ_X_mul,ih] at h;rw[Yn];linear_combination h
    intro r hr;rw[_gz,_fw,coeff_mk,if_neg (by omega),qq (r - 1),Yk];rfl
  intro r;induction r using ZT with
  | h r ih =>
    intro hrp;match r with
    | 0=>rw[coeff_zero_eq_constantCoeff,_cz,_dJ]
    | 1=>rw[_dA,_ec]
    | r+2 =>
      rw[_fy];have hQ:=Y3 (coeff (r+2)) (_d0 a4U a6U)
      rw[_cu (_cy a4U a6U) (r+2),qj (r+2) (by omega),
        <- add_sum_erase _ _ (mem_range.mpr (by omega : 0 < r+3)),
        <- add_sum_erase _ _ (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega : 1 < r+3)⟩),
        coeff_zero_eq_constantCoeff,_cx,Yg,Ym,_d9,Yi,Yo] at hQ
      set zT : ZW _gk:=Z9 fun s=>if s < r+2 then _gv s else 0
      have qb : ∑ d∈((range (r+3)).erase 0).erase 1,coeff d (_gQ a4U a6U)*coeff (r+2) (_hQ a4U a6U^d) =
          ∑ d∈Icc 2 (r+2),Zx ((d : ℚ)⁻¹)*coeff (d - 1) (_eB a4U a6U)*coeff (r+2) (zT^d):=by
        refine sum_congr (by ext d;simp only[mem_erase,mem_range,mem_Icc];omega) fun d hd=>?_
        have qr:=mem_Icc.mp (by simpa[mem_erase,mem_range] using hd : d∈Icc 2 (r+2))
        rw[show coeff d (_gQ a4U a6U)=Zx ((d : ℚ)⁻¹)*coeff (d - 1) (_eB a4U a6U) from by
          rw[_gQ,_fw,coeff_mk,if_neg (by omega)];rfl]
        congr 1
        exact _b8 (_cy a4U a6U)
          (by rw[<- coeff_zero_eq_constantCoeff,coeff_mk,if_pos (by omega),_eM])
          (fun s hs=>by rw[coeff_mk,if_pos hs];rfl) d (r+2) (by omega) (by omega)
      rw[qb] at hQ;let qs : _f8 p:=⟨a4U,_cR p⟩;let qt : _f8 p:=⟨a6U,_cT p⟩;let qu : ZW (_f8 p):=Z9 fun s=>if s < r+2 then ⟨_gv s,_cq p s⟩ else 0
      obtain ⟨hr_mem,hr_π⟩:=qa (r+2) (by omega) hrp
      choose qf hd_π using fun d (hd : d∈Icc 2 (r+2))=>qa d (by have:=mem_Icc.mp hd;omega) (by have:=mem_Icc.mp hd;omega)
      have qe : (⟨_gv (r+2),_cq p (r+2)⟩ : _f8 p) +
          ∑ d∈(Icc 2 (r+2)).attach,(⟨Zx ((d.1 : ℚ)⁻¹),qf d.1 d.2⟩ : _f8 p) *
            coeff (d.1 - 1) (_eB qs qt)*coeff (r+2) (qu^d.1) =
          (-1 : _f8 p)^(r+1)*⟨Zx (((r+2 : ℕ) : ℚ)⁻¹),hr_mem⟩:=by
        apply ZV;simp only[Subring.coe_add,Subring.coe_mul,Subring.coe_pow,Subring.coe_neg,Subring.coe_one,AddSubmonoidClass.coe_finsetSum]
        have qv : Z8 (_f8 p).subtype qu=zT:=by ext s;rw[coeff_map,coeff_mk,coeff_mk];split_ifs <;> rfl
        have qw : Z8 (_f8 p).subtype (_eB qs qt)=_eB a4U a6U:=by rw[_d3];rfl
        have qn : (∑ d∈(Icc 2 (r+2)).attach,
            ((⟨Zx ((d.1 : ℚ)⁻¹),qf d.1 d.2⟩ : _f8 p) : _gk) *
              ((coeff (d.1 - 1) (_eB qs qt) : _f8 p) : _gk)*((coeff (r+2) (qu^d.1) : _f8 p) : _gk)) =
            ∑ d∈Icc 2 (r+2),Zx ((d : ℚ)⁻¹)*coeff (d - 1) (_eB a4U a6U)*coeff (r+2) (zT^d):=by
          rw[<- sum_attach (Icc 2 (r+2))];refine sum_congr rfl fun d _=>?_
          rw[show ((coeff (d.1 - 1) (_eB qs qt) : _f8 p) : _gk)=coeff (d.1 - 1) (_eB a4U a6U) from by
              have:=Y3 (coeff (d.1 - 1)) qw;rwa [coeff_map] at this,
            show ((coeff (r+2) (qu^d.1) : _f8 p) : _gk)=coeff (r+2) (zT^d.1) from by
              have:=Y3 (fun f=>coeff (r+2) (f^d.1)) qv;rwa [<- Y7,coeff_map] at this]
        rw[qn];exact hQ
      have qo:=Y3 π qe;rw[Y6,Yc,Y5,Y7,Y9,Yb,hr_π] at qo
      have qx : Z8 π qu=Z9 fun s=>if _ : s < r+2 then _fy p (_gs p) (_gt p) s else 0:=by
        ext s;rw[coeff_map,coeff_mk,coeff_mk];split_ifs with hs
        . exact (show π ⟨_gv s,_⟩=coeff s (_hR p) by simp[_hR,_gM,π]).trans (ih s hs (by omega))
        . exact Ya π
      have qy : Z8 π (_eB qs qt)=_eB (_gs p) (_gt p):=by rw[_d3];rfl
      rw[show (∑ d∈(Icc 2 (r+2)).attach,π (⟨Zx ((d.1 : ℚ)⁻¹),qf d.1 d.2⟩ *
            coeff (d.1 - 1) (_eB qs qt)*coeff (r+2) (qu^d.1))) =
          ∑ d∈Icc 2 (r+2),ZQ dvd_rfl (_gA p) ((d : ZMod p)⁻¹)*coeff (d - 1) (_eB (_gs p) (_gt p)) *
            coeff (r+2) ((Z9 fun s=>if _ : s < r+2 then _fy p (_gs p) (_gt p) s else 0)^d) from by
        rw[<- sum_attach (Icc 2 (r+2))];refine sum_congr rfl fun d _=>?_
        rw[Y5,Y5,hd_π d.1 d.2,<- coeff_map,qy,<- coeff_map,Y7,qx],
        show π ⟨_gv (r+2),_⟩=coeff (r+2) (_hR p) by simp[_hR,_gM,π]] at qo
      linear_combination qo
def _fQ (p : ℕ) (hp : p.Prime) (hp5 : 5≤ p) : ZZ (Fin 2) (ZMod p):=by
 letI : CharP (ZZ (Fin 2) (ZMod p)) p:=charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 2) (ZMod p)) p
 let h6:=_cf (R:=ZZ (Fin 2) (ZMod p)) hp hp5;let qa:=_gb h6 (Zw 0);let qb:=_gc h6 (Zw 0) (Zw 1);let zT : ZW (ZZ (Fin 2) (ZMod p)):=Z9 fun s=>if s < p then _fy p qa qb s else 0
 exact - ∑ j∈Icc 2 p,coeff (j*p) (_g2 qa qb p)*coeff p (zT^j)^p
private lemma _bc {p : ℕ} {F : Type*} [Y2 F]
    (f : ZMod p →+* F) (A₀ B₀ : F) (Q : ZZ (Fin 2) (ZMod p)) (d : ℕ) :
    (eval₂ (Polynomial.C.comp f) ![ZH A₀*ZG^4,ZH B₀*ZG^6] Q).coeff (2*d) =
      Zs ![A₀,B₀] (Zv f (_e2 d Q)):=by
  have qa : ∀ (e : Fin 2 →₀ ℕ) (c : ZMod p),
      eval₂ (Polynomial.C.comp f) ![ZH A₀*ZG^4,ZH B₀*ZG^6] (Zu e c) =
      ZH (f c*A₀^e 0*B₀^e 1)*ZG^(2*wt e):=fun e c=>by
    rw[eval₂_monomial,RingHom.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    simp only[Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,<- Y7,<- pow_mul,wt]
    rw[show 2*(2*e 0+3*e 1)=4*e 0+6*e 1 by omega,pow_add,Y5,Y5];ring
  conv_lhs=>rw[Q.as_sum]
  rw[eval₂_sum,finsetSum_coeff];simp_rw[qa,Zz];rw[_e2,Yc,Yc,sum_filter];refine sum_congr rfl fun e _=>?_
  by_cases h : wt e=d
  . rw[if_pos (by omega),if_pos h,MvPolynomial.map_monomial,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Yj]
  . rw[if_neg (by omega),if_neg h]
private lemma _cl {p : ℕ} [Fact p.Prime] (hp5 : 5≤ p)
    {F : Type*} [Y2 F] [CharP F p] (A₀ B₀ : F) :
    let ev:=eval₂Hom (Polynomial.C.comp (ZQ dvd_rfl F)) ![ZH A₀*ZG^4,ZH B₀*ZG^6]
    (ev (_fQ p Fact.out hp5)).natDegree≤ p^2 - 1 ∧
    (coeff p (_eP A₀ B₀ p)=0->Yr F->(ev (_fQ p Fact.out hp5)).coeff (p^2 - 1)=-coeff (p^2) (_eP A₀ B₀ p)):=by
  have hp : p.Prime:=Fact.out;intro ev;have : CharP (ZZ (Fin 2) (ZMod p)) p:=charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 2) (ZMod p)) p;have : CharP (Y0 F) p:=charP_of_injective_ringHom Polynomial.C_injective p;let qg:=_cf (R:=F) hp hp5;let qi:=_dz ZH qg;set qb:=_gb qi (ZH A₀*ZG^4);set qe:=_gc qi (ZH A₀*ZG^4) (ZH B₀*ZG^6);set zT : ZW (Y0 F):=Z9 fun s=>if s < p then _fy p qb qe s else 0
  have qj : ev (_fQ p hp hp5)=- ∑ j∈Icc 2 p,coeff (j*p) (_g2 qb qe p)*coeff p (zT^j)^p:=by
    dsimp only[_fQ];rw[Y9,Yc];congr 1;refine sum_congr rfl fun j _=>?_
    rw[Y5,Y7 ev,<- coeff_map,_f2]
    have qk : ev (_gb (_cf (R:=ZZ (Fin 2) (ZMod p)) hp hp5) (Zw 0))=qb:=by rw[_eW ev _ qi];simp[ev,qb]
    have qn : ev (_gc (_cf (R:=ZZ (Fin 2) (ZMod p)) hp hp5) (Zw 0) (Zw 1))=qe:=by rw[_eX ev _ qi];simp[ev,qe]
    rw[qk,qn];congr 2
    rw[<- coeff_map,Y7 (Z8 ev),show Z8 ev (Z9 fun s=>if s < p then _fy p _ _ s else 0)=zT from by
      refine PowerSeries.ext fun s=>?_;rw[coeff_map,coeff_mk,coeff_mk]
      split_ifs
      . rw[_eb p ev,qk,qn]
      . exact Ya ev]
  have qo : constantCoeff zT=0:=by rw[<- coeff_zero_eq_constantCoeff,coeff_mk,if_pos hp.pos,_dJ]
  have qa : ∀ j∈Icc 2 p,(coeff p (zT^j)^p).natDegree≤ p*(p - j):=fun j hj =>
    _b0 (_bx qo (B:=p - 1) (fun k hk1 _=>by
      rw[coeff_mk,if_pos (by omega)];exact _by p (_c2 qg A₀) (_c3 qg A₀ B₀) k hk1)
      j p (by have:=(mem_Icc.mp hj).1;omega) (by have:=(mem_Icc.mp hj).1;omega)) p
  have qq:=_a7 qg A₀ B₀ p
  refine ⟨by
    rw[qj,natDegree_neg];refine _cL _ _ (p^2 - 1) fun j hj=>?_
    have hj':=mem_Icc.mp hj;have hjp1 : 1≤ j*p:=Nat.mul_pos (by omega) hp.pos
    exact Y4 (_bz (qq (j*p) hjp1).1 (qa j hj))
      (le_of_eq (by zify [hjp1,hj'.2,show 1≤ p^2 by nlinarith];ring)),
    fun hbp0 hdom=>?_⟩
  rw[qj,Polynomial.coeff_neg,finsetSum_coeff];congr 1;rw[sum_eq_single p]
  . rw[_dB qo p,coeff_mk,if_pos hp.one_lt,_ec,one_pow,one_pow,Yh,show p*p=p^2 by ring]
    exact (qq (p^2) (by nlinarith)).2
  . intro j hj hne;have hj':=mem_Icc.mp hj;have hjp1 : 1≤ j*p:=Nat.mul_pos (by omega) hp.pos
    have qf : (coeff (j*p) (_g2 qb qe p)).coeff (j*p - 1)=0:=by
      rw[(qq (j*p) hjp1).2];exact _aR hp 0 A₀ B₀ hbp0 (j*p) (by rw[sq];exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hj'.2 hne) hp.pos)
    by_cases h0 : coeff (j*p) (_g2 qb qe p)=0
    . rw[h0,Yg,Polynomial.coeff_zero]
    . apply coeff_eq_zero_of_natDegree_lt
      have qr : (coeff (j*p) (_g2 qb qe p)).natDegree < j*p - 1 :=
        lt_of_le_of_ne (qq (j*p) hjp1).1 fun heq =>
          (by rw[<- heq];exact Polynomial.leadingCoeff_ne_zero.mpr h0 :
            (coeff (j*p) (_g2 qb qe p)).coeff (j*p - 1)≠0) qf
      have qs:=_bz (le_rfl : (coeff (j*p) (_g2 qb qe p)).natDegree≤ _) (qa j hj)
      have ha : (j*p - 1)+p*(p - j)=p^2 - 1:=by zify [hjp1,hj'.2,show 1≤ p^2 by nlinarith];ring
      omega
  . intro hnot;exact absurd (mem_Icc.mpr ⟨by omega,le_rfl⟩) hnot
lemma _aZ (p : ℕ) [Fact p.Prime] (hp5 : 5≤ p) :
    ZO (_fY p):=by
  have hp : p.Prime:=Fact.out;let q7:=_f9 p;have q8 : Yr q7:=_cI hp hp5
  have : CharP q7 p:=charP_of_injective_ringHom
    ((ZK (ZM ({_fj p - 1} : Set (ZZ (Fin 2) (ZMod p))))).comp (Zx : ZMod p →+* _)).injective p
  have : CharP (ZZ (Fin 2) (ZMod p)) p:=charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 2) (ZMod p)) p;have : CharP (ZW (ZMod p)) p:=charP_of_injective_ringHom (Function.LeftInverse.injective (constantCoeff_C (R:=ZMod p))) p;let qj:=_cf (R:=_gA p) hp hp5;let q9:=_fZ qj (_gs p);let qA:=_ga qj (_gs p) (_gt p)
  have qf : coeff p (_g2 (_gs p) (_gt p) p)=1:=by
    have qk:=_f6 p p
    have hL : coeff p ((_hR p).subst (X^p : (_gA p)⟦X⟧))=1:=by
      rw[_cu (by rw[Y7,constantCoeff_X,zero_pow hp.ne_zero] : constantCoeff (X^p : (_gA p)⟦X⟧)=0) p,sum_eq_single 1]
      . rw[_dA,Yi,Yo,coeff_X_pow_self]
      . intro d _ hne;rw[<- pow_mul,coeff_X_pow];split_ifs with heq
        . exact absurd (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)) hne
        . rw[Yf]
      . intro hnot;exact absurd (mem_range.mpr (by omega)) hnot
    have hR : coeff p ((_g2 (_gs p) (_gt p) p).subst (_hR p))=coeff p (_g2 (_gs p) (_gt p) p):=by
      rw[_cu (_cz p) p,sum_eq_single p]
      . rw[_dB (_cz p) p,_dA,one_pow,Yh]
      . intro d hd hne;by_cases hd0 : d=0
        . subst hd0;rw[coeff_zero_eq_constantCoeff,_ca,Yg]
        . rw[_as hp _ _ (Nat.not_dvd_of_pos_of_lt (by omega) (by have:=mem_range.mp hd;omega)),Yg]
      . intro hnot;exact absurd (mem_range.mpr (by omega)) hnot
    rw[hL,hR] at qk;exact qk.symm
  have qa : eval₂ (ZQ dvd_rfl (_gA p)) ![q9,qA] (_fj p - 1)=0:=by
    rw[eval₂_sub,eval₂_one,<- _aF hp hp5,qf,sub_self]
  let qo : ZZ (Fin 2) (ZMod p) →+* _gA p:=eval₂Hom (ZQ dvd_rfl (_gA p)) ![q9,qA]
  let qs : q7 →+* _gA p:=ZJ (ZM ({_fj p - 1} : Set _)) qo fun _ ha=>by
    obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton.mp ha;rw[Y5,show qo (_fj p - 1)=0 from qa,Yg]
  let qt:=_cf (R:=q7) hp hp5;let qV : ZZ (Fin 2) (ZMod p) →+* q7:=ZK (ZM ({_fj p - 1} : Set _));let AT:=qV (Zw 0);let BT:=qV (Zw 1);let qW:=_gb qt AT;let qX:=_gc qt AT BT
  have qB : qs AT=q9:=by change ZJ _ qo _ (ZK _ (Zw 0))=_;rw[ZI];exact Zj _ _ 0
  have qC : qs BT=qA:=by change ZJ _ qo _ (ZK _ (Zw 1))=_;rw[ZI];exact Zj _ _ 1
  have qD : qs qW=_gs p:=by rw[_eW qs qt qj,qB];exact _em qj (_gs p)
  have qE : qs qX=_gt p:=by rw[_eX qs qt qj,qB,qC];exact _en qj (_gs p) (_gt p)
  have qb : ZO ((_fY p).comp qs):=by
    let qu:=_cf (R:=ZW (ZMod p)) hp hp5;let Aq:=_fY p q9;let Bq:=_fY p qA
    have qq : (_fY p).comp qo=(Zr ![Aq,Bq]).toRingHom:=by
      apply Zi
      . intro c;simpa[qo] using Y3 (fun g : ZMod p →+* ZW (ZMod p)=>g c) (ZP ((_fY p).comp (ZQ dvd_rfl (_gA p))) _)
      . intro i;fin_cases i <;> simp[qo,Aq,Bq]
    have qg : Zr ![Aq,Bq] (_fj p - 1)=0 :=
      (Y3 (fun g=>g (_fj p - 1)) qq).symm.trans (by have:=Y3 (_fY p) qa;rwa [Ya] at this)
    rw[show (_fY p).comp qs=ZJ (ZM ({_fj p - 1} : Set _)) (Zr ![Aq,Bq]).toRingHom (fun _ ha=>by
        obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton.mp ha;rw[Y5,show (Zr ![Aq,Bq]).toRingHom (_fj p - 1)=0 from qg,Yg]) from by
      apply Ideal.Quotient.ringHom_ext;exact qq]
    have qv : Yq (6 : _gr p):=by
      have qw : ¬ p ∣ 6:=fun h=>by
        have:=Nat.le_of_dvd (by omega) h
        rcases (show p=5\/p=6 by omega) with rfl | rfl
        . norm_num at h
        . exact absurd hp (by decide)
      exact isUnit_iff_exists_inv.mpr ⟨⟨(1 / 6 : ℚ),by simpa[one_div] using _di hp qw⟩,ZV (by change (6 : ℚ)*(1 / 6)=1;norm_num)⟩
    have qn:=_dz PowerSeries.C qv;have qr:=_aI
    let qF : ZW (_gr p):=Z9 fun n=>⟨coeff n a4q,by simpa[_gw,a4U] using _dx hp (_cR p) n⟩
    let qG : ZW (_gr p):=Z9 fun n=>⟨coeff n a6q,by simpa[_gw,a6U] using _dx hp (_cT p) n⟩
    have qx : Z8 (_gW p) qF=_fY p (_gs p):=by ext n;simp[qF,_fY,_gs,_hO,_gw,a4U]
    have qy : Z8 (_gW p) qG=_fY p (_gt p):=by ext n;simp[qG,_fY,_gt,_hO,_gw,a6U]
    let qI : ZW (_gr p):=-16*(4*_fZ qn qF^3+27*_ga qn qF qG^2)
    have qz : Z8 (_gr p).subtype qI=-16*(4*_fZ qr a4q^3+27*_ga qr a4q a6q^2):=by
      dsimp only[qI];simp only[Y9,Y5,Y6,Y7,Yd]
      rw[_eC (Z8 (_gr p).subtype) qn qr,_eD (Z8 (_gr p).subtype) qn qr,
        show Z8 (_gr p).subtype qF=a4q by ext n;simp[qF],
        show Z8 (_gr p).subtype qG=a6q by ext n;simp[qG]]
    have q2 : Z8 (_gW p) qI=-16*(4*Aq^3+27*Bq^2):=by
      dsimp only[qI,Aq,Bq,q9,qA];simp only[Y9,Y5,Y6,Y7,Yd]
      rw[_eC (_fY p) qj qu,_eC (Z8 (_gW p)) qn qu,
        _eD (_fY p) qj qu,_eD (Z8 (_gW p)) qn qu,qx,qy]
    exact _aA hp hp5 Aq Bq qg
      (by rw[<- q2,coeff_map,show coeff 0 qI=0 from ZV ((by have:=Y3 (coeff 0) qz;rwa [coeff_map] at this : ((coeff 0 qI : _gr p) : ℚ)=_).trans (_cA qr)),Ya])
      (by rw[<- q2,coeff_map,show coeff 1 qI=1 from ZV ((by have:=Y3 (coeff 1) qz;rwa [coeff_map] at this : ((coeff 1 qI : _gr p) : ℚ)=_).trans (_cZ qr)),Yb])
  have qJ : coeff p (_g2 qW qX p)=1:=by
    rw[_aF hp hp5,_el,_bS]
    have qK : eval₂Hom (ZQ dvd_rfl q7) ![AT,BT]=qV:=Zi
      (fun c=>by simpa using Y3 (fun g : ZMod p →+* q7=>g c) (ZP (ZQ dvd_rfl q7) (qV.comp Zx)))
      (fun i=>by fin_cases i <;> simp[AT,BT,qV])
    have qM : qV (_fj p - 1)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl);rw[Y8,Yb,sub_eq_zero] at qM;exact (Y3 (fun g : ZZ (Fin 2) (ZMod p) →+* q7=>g (_fj p)) qK).trans qM
  let qN:=_fy p qW qX;let q5 : q7:=qV (_fQ p hp hp5)
  have qi : ∀ {R : Type} [Y2 R] [Algebra q7 R] [CharP R p] (z : R⟦X⟧),
      constantCoeff z=0->(∀ r,1≤ r->r < p^(1+0)->coeff r z=Y1 q7 R (qN r)) ->
      _fM (Y1 q7 R qW) (Y1 q7 R qX) z (p^(1+0)) ->
      (∀ n≤ p^(2+0),coeff n (z.subst (X^p))=coeff n ((_g2 (Y1 q7 R qW) (Y1 q7 R qX) p).subst z)) ->
      coeff (p^(1+0)) z^p - coeff (p^(1+0)) z=Y1 q7 R q5:=by
    intro R _ _ _ z hz0 hinit _ hfrob;rw[Yo]
    have qY:=_ax hp (Y1 q7 R qW) (Y1 q7 R qX)
      (by rw[<- _f2,coeff_map,qJ,Yb]) (k:=1) le_rfl hz0 (fun n hn=>hfrob n (by simpa[sq] using hn))
    rw[Yo] at qY;rw[qY];let fR : ZZ (Fin 2) (ZMod p) →+* R:=(Y1 q7 R).comp qV;change _=fR (_fQ p hp hp5);dsimp only[_fQ];rw[Y9,Yc];congr 1;refine sum_congr rfl fun j _=>?_
    rw[Y5,Y7 fR,<- coeff_map,_f2];have qZ:=_cf (R:=ZZ (Fin 2) (ZMod p)) hp hp5;have h6R:=_cf (R:=R) hp hp5
    have qO : fR (_gb qZ (Zw 0))=Y1 q7 R qW:=by rw[_eW fR qZ h6R,_eW (Y1 q7 R) qt h6R];rfl
    have qP : fR (_gc qZ (Zw 0) (Zw 1))=Y1 q7 R qX:=by rw[_eX fR qZ h6R,_eX (Y1 q7 R) qt h6R];rfl
    rw[qO,qP];congr 2
    rw[<- coeff_map,Y7 (Z8 fR),show Z8 fR (Z9 fun s=>if s < p then _fy p _ _ s else 0) =
        (PowerSeries.trunc p z : ZW R) from by
      ext s;rw[coeff_map,coeff_mk,Polynomial.coeff_coe,PowerSeries.coeff_trunc];split_ifs with hs
      . rw[_eb p fR,qO,qP];by_cases hs0 : s=0
        . subst hs0;rw[_dJ,coeff_zero_eq_constantCoeff,hz0]
        . rw[hinit s (by omega) (by simpa using hs)];dsimp only[qN];rw[_eb p (Y1 q7 R)]
      . exact Ya fR]
  have qe : ∀ x : Ys q7,x^p - x≠Y1 q7 (Ys q7) q5:=by
    have qQ : Odd (p^2):=(hp.odd_of_ne_two (by omega)).pow
    have qR : _eH (_fQ p hp hp5)≤ (p^2 - 1) / 2:=_c5.mpr fun e he=>by
      let P:=ZZ (Fin 2) (ZMod p);have hsc:=(_cl hp5 (F:=P) (Zw 0) (Zw 1)).1
      by_contra hgt;push Not at hgt
      have h2w : p^2 - 1 < 2*wt e:=by obtain ⟨m,hm⟩:=qQ;omega
      have q6 : (eval₂Hom (Polynomial.C.comp (ZQ dvd_rfl P))
          ![ZH (Zw 0)*ZG^4,ZH (Zw 1)*ZG^6] (_fQ p hp hp5)).coeff (2*wt e)=0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hsc h2w)
      rw[show ZQ dvd_rfl P=Zx from ZP _ _,MvPolynomial.coe_eval₂Hom,
        _bc (Zx : ZMod p →+* P)] at q6
      have hid : ∀ Q : ZZ (Fin 2) (ZMod p),Zs ![Zw 0,Zw 1] (Zv (Zx : ZMod p →+* P) Q)=Q:=fun Q=>by
        induction Q using Zh with | C c=>simp | add _ _ h1 h2=>simp[h1,h2] | mul_X _ i h1=>fin_cases i <;> simp[h1]
      rw[hid] at q6;have hce:=Y3 (Zt e) q6;rw[_cv,if_pos rfl,MvPolynomial.coeff_zero] at hce;exact (MvPolynomial.mem_support_iff.mp he) hce
    have qS : ∀ A₀ B₀ : AlgebraicClosure (ZMod p),(A₀≠0\/B₀≠0) ->
        Zs ![A₀,B₀] (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fj p))=0 ->
        Zs ![A₀,B₀] (_e2 ((p^2 - 1) / 2) (Zv (Y1 (ZMod p) (AlgebraicClosure (ZMod p))) (_fQ p hp hp5))) =
          -coeff (p^2) (_eP A₀ B₀ p):=fun A₀ B₀ _ hH=>by
      let K:=AlgebraicClosure (ZMod p)
      have qT : coeff p (_eP A₀ B₀ p)=0:=by
        dsimp only[_eP];rw[_aC hp,<- _ej]
        obtain ⟨m,hm⟩:=hp.odd_of_ne_two (by omega);rw[show p - 1=2*((p - 1) / 2) by omega,_b7]
        have hev : Zs ![A₀,B₀] (Zv (Y1 (ZMod p) K) (_fj p))=_e8 A₀ B₀ ((p - 1) / 2):=by
          rw[_fj,MvPolynomial.eval_map];simpa using _dw (eval₂Hom (Y1 (ZMod p) K) ![A₀,B₀]) (Zw 0 : ZZ (Fin 2) (ZMod p)) (Zw 1) ((p - 1) / 2)
        rw[<- hev,hH]
      have hsc:=(_cl hp5 (F:=K) A₀ B₀).2 qT inferInstance;have hwp:=_bc (Y1 (ZMod p) K) A₀ B₀ (_fQ p hp hp5) ((p^2 - 1) / 2)
      rw[show 2*((p^2 - 1) / 2)=p^2 - 1 by obtain ⟨m,hm⟩:=qQ;omega] at hwp
      rw[show ZQ dvd_rfl K=Y1 (ZMod p) K from ZP _ _] at hsc
      rw[show _e2 ((p^2 - 1) / 2) (Zv (Y1 (ZMod p) K) (_fQ p hp hp5)) =
          Zv (Y1 (ZMod p) K) (_e2 ((p^2 - 1) / 2) (_fQ p hp hp5)) from by
        ext e;rw[_cv,MvPolynomial.coeff_map,MvPolynomial.coeff_map,_cv];split_ifs <;> simp,<- hwp]
      exact hsc
    exact _aY hp5 (_fQ p hp hp5) qR qS
  exact _aw (p:=p) (e:=0) (by rw[Yo];omega)
    qs qW qX qN q5 qD qE qb qJ (_ec p qW qX)
    (fun r _ hrlt=>by rw[Yo] at hrlt;rw[_bd p r hrlt];dsimp only[qN];rw[_eb p qs,qD,qE])
    qi qe
end Nm
end STateGlueGeFiveCompactlean
section FinalSolution
lemma _bQ (p : ℕ) [Fact p.Prime] : ZO (Nm._fY p):=by
 have hp : p.Prime:=Fact.out
 by_cases h2 : p=2
 . subst h2;exact Nm._bR
 . by_cases h3 : p=3
   . subst h3;exact Nm._b2
   . have qe : 5≤ p:=by
      have qa:=hp.two_le
      have qb : p≠4:=fun h=>by subst h;exact absurd hp (by decide)
      omega
     exact Nm._aZ p qe
lemma _fi : Na.H1 :=
 Nm._bl _bQ
end FinalSolution
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_27702.main :=
 Na.main _fi Nc._bm
