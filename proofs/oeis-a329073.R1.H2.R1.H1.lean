import OMAReductions.R_oeis_a329073_R1_H2_R1
-- Credit: @yuka30240
-- The generic Cartier lifting and coefficient machinery below is adapted from MK-Henry,
-- https://github.com/lefttosolve2/open-math-agents/pull/188530
-- at head 04fff53c7ab994730470abd12d0a5e27a9e897c7.
-- The prime-five certificate and weighted binomial assembly are for this step.

section
namespace A329105.CartierResidue
open scoped BigOperators
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
abbrev Laurent (G:Type*):=AddMonoidAlgebra ℤ G
noncomputable def act (f:Laurent G) (v:G → ℤ) (e:G):ℤ :=
 f.coeff.sum fun a c => c*v (e - a)
@[simp] lemma act_single (a:G) (c:ℤ) (v:G → ℤ) (e:G) :
   act (single a c:Laurent G) v e=c*v (e - a):=by
 simp [act,Finsupp.sum_single_index]
@[simp] lemma act_add (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f+g) v e=act f v e+act g v e:=by
 classical
 simp only [act,coeff_add]
 exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)
@[simp] lemma act_add_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v+w) e=act f v e+act f w e:=by
 simp only [act,Finsupp.sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
@[simp] lemma act_one (v:G → ℤ) (e:G):act (1:Laurent G) v e=v e:=by
 change act (single 0 1:Laurent G) v e=_
 simp
lemma induction_single_add {R:Type*} [Semiring R] {P:AddMonoidAlgebra R G → Prop} (f:AddMonoidAlgebra R G)
   (hs:∀ a c,P (single a c))
   (ha:∀ a b,P a → P b → P (a+b)):P f:=by
 have h:∀ fc:G →₀ R,P (ofCoeff fc):=by
   intro fc
   induction fc using Finsupp.induction_linear with
   | zero => simpa using hs 0 0
   | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
   | single a c => exact hs a c
 exact h f.coeff
lemma act_mul (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f*g) v e=act f (act g v) e:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp [single_mul_single,mul_assoc,sub_sub]
   | ha f g hf hg => simp [mul_add,hf,hg,mul_add]
 | ha f g hf hg => simp [add_mul,hf,hg]
lemma act_coeff (f g:Laurent G) (e:G):act f g.coeff e=(f*g).coeff e:=by
 rw [coeff_mul_apply_left]
 simp only [act,sub_eq_add_neg,add_comm e]
@[simp] lemma act_zsmul_left (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act (k • f) v e=k*act f v e:=by
 induction f using induction_single_add with
 | hs a c => simp [smul_single,mul_assoc]
 | ha f g hf hg => simp only [smul_add,act_add,hf,hg,mul_add]
lemma coeff_int_mul (f:Laurent G) (z:ℤ) (a:G) :
   ((z:Laurent G)*f).coeff a=z*f.coeff a:=by
 have hz:(z:Laurent G)=z • (1:Laurent G):=by simp [zsmul_eq_mul]
 rw [hz, ← act_coeff,act_zsmul_left,act_one]
@[simp] lemma act_int_mul (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act f (fun a => k*v a) e=k*act f v e:=by
 simp only [act,Finsupp.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a _
 ring
noncomputable def logPolyOver {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G):AddMonoidAlgebra R G :=
 ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a:R)*f.coeff a) (by
   intro a ha
   exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h,mul_zero]))))
@[simp] lemma logPolyOver_coeff {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G) (a:G) :
   (logPolyOver w f).coeff a=(w a:R)*f.coeff a:=rfl
lemma logPolyOver_add {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f+g)=logPolyOver w f+logPolyOver w g:=by
 ext e
 simp [mul_add]
lemma logPolyOver_single {R:Type*} [CommRing R] (w:G →+ ℤ) (a:G) (c:R) :
   logPolyOver w (single a c)=single a ((w a:R)*c):=by
 classical
 ext e
 by_cases h:a=e
 · subst e; simp
 · simp [coeff_single,h]
lemma logPolyOver_mul {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f*g)=logPolyOver w f*g+f*logPolyOver w g:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp only [single_mul_single,logPolyOver_single,map_add,Int.cast_add, ← single_add]; congr 1; ring
   | ha f g hf hg => simp only [mul_add,logPolyOver_add,hf,hg]; abel
 | ha f g hf hg => simp only [add_mul,logPolyOver_add,hf,hg]; abel
noncomputable abbrev logPoly (w:G →+ ℤ) (f:Laurent G):Laurent G:=logPolyOver w f
@[simp] lemma logPoly_coeff (w:G →+ ℤ) (f:Laurent G) (a:G) :
   (logPoly w f).coeff a=w a*f.coeff a:=by
 simpa only [Int.cast_id] using logPolyOver_coeff w f a
lemma logPoly_add (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f+g)=logPoly w f+logPoly w g:=logPolyOver_add w f g
lemma logPoly_single (w:G →+ ℤ) (a:G) (c:ℤ) :
   logPoly w (single a c)=single a (w a*c):=by
 simpa only [Int.cast_id] using logPolyOver_single w a c
lemma logPoly_mul (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f*g)=logPoly w f*g+f*logPoly w g:=logPolyOver_mul w f g
lemma logPoly_pow_succ (w:G →+ ℤ) (f:Laurent G) (n:ℕ) :
   logPoly w (f^(n+1))=(n+1:ℤ) • (f^n*logPoly w f):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ f (n+1),logPoly_mul,ih,smul_mul_assoc,Nat.cast_succ,add_smul,one_smul]
   have h:f^n*logPoly w f*f=f^(n+1)*logPoly w f:=by
     rw [mul_assoc,mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
   rw [h,add_smul,add_smul,one_smul]
lemma act_log_zero (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) :
   act f (fun a => w a*v a) 0=-act (logPoly w f) v 0:=by
 classical
 induction f using induction_single_add with
 | hs a c => simp [logPoly_single]; ring
 | ha f g hf hg => simp only [act_add,logPoly_add,hf,hg]; ring
lemma dvd_act_log (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) (n:ℕ) :
   (n+1:ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0:=by
 rw [act_log_zero,logPoly_pow_succ]
 refine ⟨-act (f^n*logPoly w f) v 0, ?_⟩
 rw [act_zsmul_left,mul_neg]
@[simp] lemma act_sub_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v - w) e=act f v e - act f w e:=by
 simp only [act,Finsupp.sum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma dvd_act_of_pointwise (f:Laurent G) (v:G → ℤ) (e:G) (m:ℤ)
   (h:∀ a,m ∣ v a):m ∣ act f v e:=by
 exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _
abbrev XYZ:=ℤ × ℤ × ℤ
def xExp:XYZ →+ ℤ where
 toFun:=Prod.fst
 map_zero':=rfl
 map_add' _ _:=rfl
def yExp:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def zExp:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
def CartierCondition (p r:ℕ) (W:XYZ → ℤ):Prop :=
 ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ e.1 → (p:ℤ)^s ∣ e.2.1 →
   (p:ℤ)^s ∣ e.2.2 → (p:ℤ)^s ∣ W e
lemma cartier_decompose (p r:ℕ) (hp:p.Prime) (W:XYZ → ℤ)
   (hw:CartierCondition p r W) :
   ∃ Vx Vy Vz R:XYZ → ℤ,
     ∀ e,W e=e.1*Vx e+e.2.1*Vy e+e.2.2*Vz e+(p:ℤ)^r*R e:=by
 have hv:∀ e:XYZ, ∃ vx vy vz R:ℤ,
     W e=e.1*vx+e.2.1*vy+e.2.2*vz+(p:ℤ)^r*R:=by
   intro e
   let m:ℤ:=(p:ℤ)^r
   let g₁:=Int.gcd e.2.2 m
   let g₂:=Int.gcd e.2.1 (g₁:ℤ)
   let g:=Int.gcd e.1 (g₂:ℤ)
   have hg₁z:(g₁:ℤ) ∣ e.2.2:=Int.gcd_dvd_left _ _
   have hg₁m:(g₁:ℤ) ∣ m:=Int.gcd_dvd_right _ _
   have hg₂y:(g₂:ℤ) ∣ e.2.1:=Int.gcd_dvd_left _ _
   have hg₂₁:(g₂:ℤ) ∣ (g₁:ℤ):=Int.gcd_dvd_right _ _
   have hgx:(g:ℤ) ∣ e.1:=Int.gcd_dvd_left _ _
   have hg₂:(g:ℤ) ∣ (g₂:ℤ):=Int.gcd_dvd_right _ _
   have hgm:g ∣ p^r:=by
     have hd:(g:ℤ) ∣ (p:ℤ)^r:=hg₂.trans (hg₂₁.trans hg₁m)
     exact_mod_cast hd
   obtain ⟨s,hs,he⟩:=(Nat.dvd_prime_pow hp).1 hgm
   have hg':(g:ℤ)=(p:ℤ)^s:=by exact_mod_cast he
   have hf:(g:ℤ) ∣ W e:=by
     rw [hg'] at hgx hg₂ ⊢
     exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
   obtain ⟨k,hk⟩:=hf
   refine ⟨Int.gcdA e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k, ?_⟩
   change W e=_+m*_
   rw [hk]
   have h₀:(g:ℤ)=_:=Int.gcd_eq_gcd_ab e.1 (g₂:ℤ)
   have h₁:(g₂:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.1 (g₁:ℤ)
   have h₂:(g₁:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.2 m
   linear_combination k*h₀+k*(Int.gcdB e.1 (g₂:ℤ))*h₁ +
     k*(Int.gcdB e.1 (g₂:ℤ))*(Int.gcdB e.2.1 (g₁:ℤ))*h₂
 choose vx vy vz rem h using hv
 exact ⟨vx,vy,vz,rem,h⟩
theorem dvd_const_of_cartier (p r k:ℕ) (hp:p.Prime) (hn:p^r ∣ k+2)
   (F H:Laurent XYZ) (W:XYZ → ℤ) (hw:CartierCondition p r W)
   (hW:∀ e,(p:ℤ)^r ∣ act (F^2) W e - H.coeff e) :
   (p:ℤ)^r ∣ (F^k*H).coeff 0:=by
 have hn':(p:ℤ)^r ∣ (k:ℤ)+1+1:=by
   exact_mod_cast hn
 obtain ⟨vx,vy,vz,rem,h⟩:=cartier_decompose p r hp W hw
 let vx':XYZ → ℤ:=fun e => xExp e*vx e
 let vy':XYZ → ℤ:=fun e => yExp e*vy e
 let vz':XYZ → ℤ:=fun e => zExp e*vz e
 have he:W=vx'+vy'+vz'+fun e => (p:ℤ)^r*rem e:=funext h
 have d1:=hn'.trans (dvd_act_log xExp F vx (k+1))
 have d2:=hn'.trans (dvd_act_log yExp F vy (k+1))
 have d3:=hn'.trans (dvd_act_log zExp F vz (k+1))
 have dW:(p:ℤ)^r ∣ act (F^(k+2)) W 0:=by
   rw [he,act_add_right,act_add_right,act_add_right,act_int_mul]
   exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
 have hd:=dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p:ℤ)^r) hW
 rw [act_sub_right, ← act_mul, ← pow_add,act_coeff] at hd
 exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
noncomputable def dilate {R:Type*} [CommSemiring R] (p:ℕ) :
   AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
 AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)
def select (p:ℕ) (v:G → ℤ) (e:G):ℤ:=v (p • e)
lemma select_comp (p q:ℕ) (v:G → ℤ) :
   select p (select q v)=select (p*q) v:=by
 funext e
 simp only [select,smul_smul,Nat.mul_comm q p]
theorem cartierCondition_iff_select (p r:ℕ) (W:XYZ → ℤ) :
   CartierCondition p r W ↔ ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ select (p^s) W e:=by
 constructor
 · intro h s hs e
   apply h s hs (p^s • e)
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.2
     simp
 · intro h s hs e hx hy hz
   obtain ⟨x,hx⟩:=hx
   obtain ⟨y,hy⟩:=hy
   obtain ⟨z,hz⟩:=hz
   have he:e=(p^s:ℕ) • (x,y,z):=by
     apply Prod.ext
     · change e.1=(p^s:ℕ) • x
       simpa only [nsmul_eq_mul,Nat.cast_pow] using hx
     · apply Prod.ext
       · change e.2.1=(p^s:ℕ) • y
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hy
       · change e.2.2=(p^s:ℕ) • z
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hz
   rw [he]
   exact h s hs (x,y,z)
lemma select_act (p:ℕ) (f:Laurent G) (v:G → ℤ) (e:G) :
   select p (act (dilate p f) v) e=act f (select p v) e:=by
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,select,smul_sub]
 | ha f g hf hg => simp only [map_add,select,act_add] at hf hg ⊢; rw [hf,hg]
lemma dilate_frobenius_zmod (p:ℕ) [Fact p.Prime] (f:Laurent G) :
   AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
     AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f):=by
 have:CharP (AddMonoidAlgebra (ZMod p) G) p :=
   charP_of_injective_algebraMap' (ZMod p) p
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,single_pow,ZMod.pow_card]
 | ha f g hf hg =>
   simp only [map_add,map_pow] at hf hg ⊢
   rw [add_pow_char,hf,hg]
lemma dvd_frobenius_coeff (p:ℕ) (hp:p.Prime) (f:Laurent G) (e:G) :
   (p:ℤ) ∣ (dilate p f - f^p).coeff e:=by
 have:Fact p.Prime:=⟨hp⟩
 have he:=congrArg (fun f:AddMonoidAlgebra (ZMod p) G => f.coeff e)
   (dilate_frobenius_zmod p f)
 simp only [coeff_mapRingHom,Int.coe_castRingHom] at he
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
 simpa only [coeff_sub,Finsupp.sub_apply,Int.cast_sub,sub_eq_zero] using he.symm
@[simp] lemma act_sub_left (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f-g) v e=act f v e - act g v e:=by
 have h:=act_add (f-g) g v e
 rw [sub_add_cancel] at h
 omega
private lemma dvd_act_left (m:ℤ) (f:Laurent G) (v:G → ℤ) (e:G)
   (h:∀ a,m ∣ f.coeff a):m ∣ act f v e :=
 Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (h a) _
private lemma dvd_act_sq (m:ℤ) (f:Laurent G) (v:G → ℤ) (e:G)
   (h:∀ a,m ∣ f.coeff a):m^2 ∣ act (f^2) v e:=by
 rw [pow_two f,act_mul]
 apply Finset.dvd_sum
 intro a _
 simpa only [pow_two] using mul_dvd_mul (h a) (dvd_act_left m f v (e-a) h)
theorem select_pole_two (p:ℕ) (hp:p.Prime) (F H:Laurent G) (W:G → ℤ)
   (hW:∀ e,(p:ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e:G) :
   (p:ℤ)^2 ∣ act (F^2) (select p W) e -
     (2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e):=by
 let D:=dilate p F
 let P:=F^p
 let L:=(2*D-P)*F^(p-2)
 have hF:D^2=L*F^2+(D-P)^2:=by
   have hpow:F^(p-2)*F^2=P:=by
     rw [← pow_add,Nat.sub_add_cancel hp.two_le]
   rw [show L*F^2=(2*D-P)*P from calc
     L*F^2=(2*D-P)*(F^(p-2)*F^2):=mul_assoc _ _ _
     _=(2*D-P)*P:=congrArg (fun Q => (2*D-P)*Q) hpow]
   ring
 have hl:(p:ℤ)^2 ∣ act (L*F^2) W (p • e) - (L*H).coeff (p • e):=by
   have hh:=dvd_act_of_pointwise L (act (F^2) W - H.coeff) (p • e) ((p:ℤ)^2) hW
   rwa [act_sub_right, ← act_mul,act_coeff] at hh
 have herr:=dvd_act_sq ((p:ℤ)) (D-P) W (p • e) (dvd_frobenius_coeff p hp F)
 have hh:(p:ℤ)^2 ∣ act (D^2) W (p • e) - (L*H).coeff (p • e):=by
   rw [hF,act_add,add_sub_right_comm]
   exact dvd_add hl herr
 have hL:L*H=2*(D*(F^(p-2)*H)) - F^(2*p-2)*H:=by
   have hpow:F^p*F^(p-2)=F^(2*p-2):=by
     rw [← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
   rw [← hpow]
   dsimp [L,P]
   ring
 have hselect:(L*H).coeff (p • e) =
     2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e:=by
   rw [hL,coeff_sub,Finsupp.sub_apply]
   change (((2:ℤ):Laurent G)*(D*(F^(p-2)*H))).coeff (p • e) - _=_
   rw [coeff_int_mul, ← act_coeff]
   change 2*select p (act (dilate p F) (F^(p-2)*H).coeff) e - _=_
   rw [select_act]
   rfl
 rw [hselect] at hh
 change (p:ℤ)^2 ∣ select p (act ((dilate p F)^2) W) e - _ at hh
 rwa [← map_pow,select_act] at hh
open scoped Pointwise
def InBox (f:Laurent XYZ) (r:ℕ):Prop :=
 ∀ e,f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r
lemma InBox.mul {f g:Laurent XYZ} {r s:ℕ} (hf:InBox f r) (hg:InBox g s) :
   InBox (f*g) (r+s):=by
 intro e hne
 have h:=support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
 obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.1 h
 obtain ⟨a₁,a₂,a₃⟩:=hf a (Finsupp.mem_support_iff.mp ha)
 obtain ⟨b₁,b₂,b₃⟩:=hg b (Finsupp.mem_support_iff.mp hb)
 exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩
lemma InBox.pow {f:Laurent XYZ} (h:InBox f 1) (k:ℕ):InBox (f^k) k:=by
 induction k with
 | zero =>
   intro e hn
   by_cases hz:e=0
   · subst e; simp
   · exfalso
     apply hn
     rw [pow_zero]
     change (single (0:XYZ) 1:Laurent XYZ).coeff e=0
     simp [coeff_single,Ne.symm hz]
 | succ k ih => simpa only [pow_succ] using ih.mul h
lemma select_scalar_of_box {f:Laurent XYZ} {k p:ℕ} (hb:InBox f k) (hk:k < p) :
   select p f.coeff=(single (0:XYZ) (f.coeff 0):Laurent XYZ).coeff:=by
 classical
 funext e
 by_cases he:e=0
 · subst e; simp [select]
 · have hh:f.coeff (p • e)=0:=by
     by_contra hn
     have h:=hb (p • e) hn
     change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
     simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
     have hvan:∀ a:ℤ,p*a.natAbs ≤ k → a=0:=by
       intro a ha
       by_contra hne
       have h₀:1 ≤ a.natAbs:=by
         have h₀:a.natAbs ≠ 0:=fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
         omega
       have h₁:=Nat.mul_le_mul_left p h₀
       omega
     exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
   rw [select,hh]
   simp [coeff_single,Ne.symm he]
theorem select_pole_two_box (p:ℕ) (hp:p.Prime) (F H:Laurent XYZ) (W:XYZ → ℤ)
   (hf:InBox F 1) (hh:InBox H 1)
   (hW:∀ e,(p:ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e:XYZ) :
   (p:ℤ)^2 ∣ act (F^2) (select p W) e -
     (2*(F^(p-2)*H).coeff 0*F.coeff e - select p (F^(2*p-2)*H).coeff e):=by
 have hb:InBox (F^(p-2)*H) (p-2+1):=(hf.pow _).mul hh
 have hs:=select_scalar_of_box hb (show p-2+1 < p by have:=hp.two_le; omega)
 have ht:=select_pole_two p hp F H W hW e
 rw [hs,act_coeff,coeff_mul_single_apply,neg_zero,add_zero] at ht
 convert ht using 1
 ring
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
def AtMost (w:G →+ ℤ) (b:ℤ) (v:G → ℤ):Prop :=
 ∀ e,b < w e → v e=0
lemma AtMost.mono {w:G →+ ℤ} {b c:ℤ} {v:G → ℤ}
   (h:AtMost w b v) (hbc:b ≤ c):AtMost w c v :=
 fun e he => h e (hbc.trans_lt he)
lemma AtMost.sub {w:G →+ ℤ} {b:ℤ} {v v':G → ℤ}
   (h:AtMost w b v) (h':AtMost w b v'):AtMost w b (v-v'):=by
 intro e he
 simp [h e he,h' e he]
lemma AtMost.act {w:G →+ ℤ} {a b:ℤ} {f:Laurent G} {v:G → ℤ}
   (hf:AtMost w a f.coeff) (hv:AtMost w b v):AtMost w (a+b) (act f v):=by
 classical
 intro e he
 apply Finset.sum_eq_zero
 intro t ht
 have hta:w t ≤ a:=by
   by_contra! h
   exact (Finsupp.mem_support_iff.mp ht) (hf t h)
 have het:b < w (e-t):=by rw [map_sub]; omega
 change f.coeff t*v (e-t)=0
 rw [hv _ het,mul_zero]
lemma AtMost.single (w:G →+ ℤ) (t:G) (c:ℤ) :
   AtMost w (w t) (single t c:Laurent G).coeff:=by
 classical
 intro e he
 have ht:t ≠ e:=by intro h; rw [h] at he; exact (lt_irrefl _ he)
 simp only [coeff_single,Finsupp.single_apply,ht,if_false]
lemma AtMost.one (w:G →+ ℤ):AtMost w 0 (1:Laurent G).coeff:=by
 change AtMost w 0 (AddMonoidAlgebra.single 0 1:Laurent G).coeff
 simpa only [map_zero] using AtMost.single w 0 1
lemma AtMost.pow {w:G →+ ℤ} {a:ℤ} {f:Laurent G}
   (hf:AtMost w a f.coeff) (n:ℕ):AtMost w ((n:ℤ)*a) (f^n).coeff:=by
 induction n with
 | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using AtMost.one w
 | succ n ih =>
   have h:=ih.act hf
   simp only [Nat.cast_succ,add_mul,one_mul,pow_succ]
   exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)
lemma act_sum_left {ι:Type*} (s:Finset ι) (f:ι → Laurent G) (v:G → ℤ) (e:G) :
   act (∑ i ∈ s,f i) v e=∑ i ∈ s,act (f i) v e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp [ha,ih]
noncomputable def geomInverse (w:G →+ ℤ) (R:Laurent G) (b:ℤ)
   (v:G → ℤ) (e:G):ℤ :=
 ∑ i ∈ Finset.range ((b-w e).toNat+1),act (R^i) v e
private lemma geom_term_vanish {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {i:ℕ}
   (hi:b - w e < i):act (R^i) v e=0:=by
 apply (hR.pow i).act hv
 omega
lemma geomInverse_truncate {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {n:ℕ}
   (hn:b - w e < n) :
   geomInverse w R b v e=act (∑ i ∈ Finset.range n,R^i) v e:=by
 rw [act_sum_left,geomInverse]
 let m:=(b-w e).toNat+1
 have hm:b-w e < m:=by dsimp [m]; omega
 rcases le_total m n with h | h
 · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':m ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
 · symm
   apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':n ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
lemma geomInverse_bound {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   AtMost w b (geomInverse w R b v):=by
 intro e he
 rw [geomInverse_truncate hR hv (n:=1) (by omega)]
 simp [hv _ he]
theorem act_geomInverse {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   act (1-R) (geomInverse w R b v)=v:=by
 classical
 funext e
 let n:=(b-w e).toNat+1
 let S:Laurent G:=∑ i ∈ Finset.range n,R^i
 have hn:b-w e < n:=by dsimp [n]; omega
 have h0:=(AtMost.one w).sub (hR.mono (by decide:(-1:ℤ) ≤ 0))
 have htr:act (1-R) (geomInverse w R b v) e=act (1-R) (act S v) e:=by
   change (1-R).coeff.sum (fun a c => c*geomInverse w R b v (e-a)) =
     (1-R).coeff.sum (fun a c => c*act S v (e-a))
   apply Finset.sum_congr rfl
   intro a ha
   change (1-R).coeff a*geomInverse w R b v (e-a)=(1-R).coeff a*act S v (e-a)
   congr 1
   have ha':w a ≤ 0:=by
     by_contra! hh
     exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
   exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
 rw [htr, ← act_mul,mul_comm (1-R) S,show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
   act_sub_left,act_one,geom_term_vanish hR hv hn,sub_zero]
lemma bounded_solution_unique {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v)
   (h0:act (1-R) v=0):v=0:=by
 have h:∀ e,v e=act R v e:=by
   intro e
   have he:=congrFun h0 e
   rw [act_sub_left,act_one,Pi.zero_apply] at he
   omega
 have hn:∀ n:ℕ, ∀ e,v e=act (R^n) v e:=by
   intro n
   induction n with
   | zero => simp
   | succ n ih =>
     intro e
     rw [pow_succ,act_mul,show act R v=v from (funext h).symm]
     exact ih e
 funext e
 let n:=(b-w e).toNat+1
 rw [hn n e,geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
 rfl
def Bounded (w:G →+ ℤ) (v:G → ℤ):Prop:=∃ b,AtMost w b v
lemma Bounded.sub {w:G →+ ℤ} {v v':G → ℤ}
   (hv:Bounded w v) (hv':Bounded w v'):Bounded w (v-v'):=by
 obtain ⟨a,ha⟩:=hv
 obtain ⟨b,hb⟩:=hv'
 exact ⟨max a b,(ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩
structure MonicVertex (w:G →+ ℤ) (F:Laurent G) where
 u:G
 R:Laurent G
 lower:AtMost w (-1) R.coeff
 factor:F=single u 1*(1-R)
noncomputable def MonicVertex.of_top (w:G →+ ℤ) (F:Laurent G) (u:G)
   (hu:F.coeff u=1) (htop:∀ e,w u ≤ w e → e ≠ u → F.coeff e=0) :
   MonicVertex w F:=by
 classical
 let R:Laurent G:=1 - single (-u) 1*F
 refine ⟨u,R, ?_, ?_⟩
 · intro e he
   have hprod:(single (-u) 1*F).coeff e=F.coeff (u+e):=by
     rw [coeff_single_mul_apply,neg_neg,one_mul]
   change (1 - single (-u) 1*F).coeff e=0
   rw [coeff_sub,Finsupp.sub_apply,hprod]
   change (single 0 1:Laurent G).coeff e - _=0
   by_cases hz:e=0
   · subst e; simp [hu]
   · rw [show F.coeff (u+e)=0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
     simp [coeff_single,Ne.symm hz]
 · dsimp [R]
   rw [sub_sub_cancel, ← mul_assoc,single_mul_single,add_neg_cancel,one_mul]
   change F=1*F
   rw [one_mul]
lemma Bounded.coeff (w:G →+ ℤ) (F:Laurent G):Bounded w F.coeff:=by
 classical
 refine ⟨(∑ e ∈ F.coeff.support,(w e).natAbs:ℕ), ?_⟩
 intro e he
 by_contra hn
 have h:=Finset.single_le_sum (f:=fun a => (w a).natAbs)
   (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
 omega
lemma Bounded.act {w:G →+ ℤ} {v:G → ℤ} (f:Laurent G) (hv:Bounded w v) :
   Bounded w (act f v):=by
 obtain ⟨a,ha⟩:=Bounded.coeff w f
 obtain ⟨b,hb⟩:=hv
 exact ⟨a+b,ha.act hb⟩
theorem MonicVertex.solve {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) :
   ∃ V,Bounded w V ∧ act F V=v:=by
 let T:Laurent G:=single (-hF.u) 1
 obtain ⟨b,hb⟩:=hv.act T
 refine ⟨geomInverse w hF.R b (act T v),⟨b,geomInverse_bound hF.lower hb⟩, ?_⟩
 funext e
 calc
   act F (geomInverse w hF.R b (act T v)) e =
       act (single hF.u 1*(1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
     congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
   _=v e:=by
     rw [act_mul,act_geomInverse hF.lower hb, ← act_mul]
     simp [T,single_mul_single]
theorem MonicVertex.cancel_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ)
   (hd:∀ e,m ∣ act F v e):∀ e,m ∣ v e:=by
 let S:=act (1-hF.R) v
 have hS:∀ e,m ∣ S e:=by
   intro e
   have h:=hd (e+hF.u)
   have he:=congrArg (fun Q => act Q v (e+hF.u)) hF.factor
   rw [act_mul,act_single,one_mul,add_sub_cancel_right] at he
   rw [he] at h
   exact h
 obtain ⟨a,ha⟩:=hv.act (1-hF.R)
 let V:=geomInverse w hF.R a S
 have hV:Bounded w V:=⟨a,geomInverse_bound hF.lower ha⟩
 have hvV:Bounded w (v-V):=hv.sub hV
 have hV0:act (1-hF.R) (v-V)=0:=by
   funext e
   rw [act_sub_right,show act (1-hF.R) V=S from act_geomInverse hF.lower ha]
   exact sub_self _
 obtain ⟨b,hb⟩:=hvV
 have hv':v=V:=sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
 intro e
 rw [hv',show V e=geomInverse w hF.R a S e from rfl,geomInverse]
 exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS
theorem MonicVertex.solve_pow {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (k:ℕ) :
   ∃ V,Bounded w V ∧ act (F^k) V=v:=by
 induction k with
 | zero => exact ⟨v,hv,by funext e; simp⟩
 | succ k ih =>
   obtain ⟨V,hV,hk⟩:=ih
   obtain ⟨Z,hZ,hz⟩:=hF.solve hV
   exact ⟨Z,hZ,by funext e; rw [pow_succ,act_mul,hz,hk]⟩
theorem MonicVertex.cancel_pow_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ) (k:ℕ)
   (hd:∀ e,m ∣ act (F^k) v e):∀ e,m ∣ v e:=by
 induction k with
 | zero => simpa only [pow_zero,act_one] using hd
 | succ k ih =>
   have h:∀ e,m ∣ act F (act (F^k) v) e:=by
     intro e
     rw [← act_mul, ← pow_succ']
     exact hd e
   exact ih (hF.cancel_dvd (hv.act _) m h)
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {G:Type*} [AddCommGroup G]
noncomputable def pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):G → ℤ :=
 Classical.choose (hF.solve_pow (Bounded.coeff w H) k)
lemma pole_bounded {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):Bounded w (pole hF k H) :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1
@[simp] lemma act_pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):act (F^k) (pole hF k H)=H.coeff :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2
lemma act_pole_of_le {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   {k n:ℕ} (hkn:k ≤ n) (H:Laurent G) :
   act (F^n) (pole hF k H)=(F^(n-k)*H).coeff:=by
 funext e
 have he:F^n=F^(n-k)*F^k:=by rw [← pow_add,Nat.sub_add_cancel hkn]
 rw [he,act_mul,act_pole,act_coeff]
lemma Bounded.select {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) {p:ℕ} (hp:0 < p) :
   Bounded w (select p v):=by
 obtain ⟨b,hb⟩:=h
 refine ⟨max b 0,fun e he => hb _ ?_⟩
 rw [map_nsmul,nsmul_eq_mul]
 have he0:0 ≤ w e:=(le_max_right b 0).trans he.le
 have hep:1 ≤ (p:ℤ):=by exact_mod_cast hp
 exact ((le_max_left b 0).trans_lt he).trans_le (by
   simpa using mul_le_mul_of_nonneg_right hep he0)
lemma Bounded.sum {ι:Type*} (s:Finset ι) {w:G →+ ℤ} (f:ι → G → ℤ)
   (hf:∀ i ∈ s,Bounded w (f i)):Bounded w (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0,by simp [AtMost]⟩
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha]
   obtain ⟨b,hb⟩:=hf a (Finset.mem_insert_self _ _)
   obtain ⟨c,hc⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
   refine ⟨max b c,fun e he => ?_⟩
   simp only [Pi.add_apply,hb e ((le_max_left b c).trans_lt he),
     hc e ((le_max_right b c).trans_lt he),zero_add]
lemma Bounded.const_mul {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) (c:ℤ) :
   Bounded w (fun e => c*v e):=by
 obtain ⟨b,hb⟩:=h
 exact ⟨b,fun e he => by change c*v e=0; rw [hb e he,mul_zero]⟩
lemma act_sum_right {ι:Type*} (s:Finset ι) (f:Laurent G) (v:ι → G → ℤ) (e:G) :
   act f (∑ i ∈ s,v i) e=∑ i ∈ s,act f (v i) e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp only [Finset.sum_insert ha,act_add_right,ih]
lemma coeff_select_poly (p:ℕ) (hp:p ≠ 0):Function.Injective (fun e:XYZ => p • e):=by
 intro a b hab
 rcases a with ⟨a₁,a₂,a₃⟩
 rcases b with ⟨b₁,b₂,b₃⟩
 have hx:p • a₁=p • b₁:=congrArg Prod.fst hab
 have hy:p • a₂=p • b₂:=congrArg (fun e:XYZ => e.2.1) hab
 have hz:p • a₃=p • b₃:=congrArg (fun e:XYZ => e.2.2) hab
 simp only [nsmul_eq_mul] at hx hy hz
 have hpn:(p:ℤ) ≠ 0:=by exact_mod_cast hp
 exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))
noncomputable def stride (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ):Laurent XYZ :=
 ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)
@[simp] lemma stride_coeff (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ) :
   (stride p hp f).coeff=select p f.coeff:=rfl
lemma InBox.stride {p m:ℕ} (hp:0 < p) (hm:0 < m) {F:Laurent XYZ}
   (hb:InBox F (p*m-1)):InBox (stride p hp.ne' F) (m-1):=by
 intro e he
 have hh:=hb (p • e) he
 change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
   (p • e.2.2).natAbs ≤ p*m-1 at hh
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at hh
 have bound:∀ a:ℕ,p*a ≤ p*m-1 → a ≤ m-1:=by
   intro a ha
   by_contra! h
   have hl:=Nat.mul_le_mul_left p (show m ≤ a by omega)
   have hp0:0 < p*m:=Nat.mul_pos hp hm
   omega
 exact ⟨bound _ hh.1,bound _ hh.2.1,bound _ hh.2.2⟩
noncomputable def correction (p:ℕ) (F:Laurent G):Laurent G :=
 ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
lemma correction_eq (p:ℕ) (hp:p.Prime) (F:Laurent G) :
   F^p=dilate p F - ((p:ℤ):Laurent G)*correction p F:=by
 ext e
 have hd:=dvd_frobenius_coeff p hp F e
 have hh:(correction p F).coeff e=(dilate p F - F^p).coeff e / (p:ℤ) :=
   Finsupp.mapRange_apply (hf:=by simp)
 simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul,hh] at hd ⊢
 rw [Int.mul_ediv_cancel' hd]
 ring
lemma select_sub (p:ℕ) (v v':G → ℤ) (e:G):select p (v-v') e =
   select p v e - select p v' e:=rfl
def shiftSum {l r:ℕ} (a:Fin l → Fin r):ℕ:=∑ i,(a i).val
lemma shiftSum_le {l r:ℕ} (a:Fin l → Fin r):shiftSum a ≤ l*(r-1):=by
 unfold shiftSum
 simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _:Fin l => r-1)
   (fun i _ => show (a i).val ≤ r-1 by have:=(a i).isLt; omega)
lemma homogeneous_geom_pow {R:Type*} [CommRing R] (T D:R) (l r:ℕ) :
   (∑ i:Fin r,T^(i.val)*D^(r-1-i.val))^l =
     ∑ a:Fin l → Fin r,T^(shiftSum a)*D^(l*(r-1)-shiftSum a):=by
 rw [Fintype.sum_pow]
 apply Finset.sum_congr rfl
 intro a _
 simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,shiftSum]
 have hsum:(∑ i,(r-1-(a i).val))=l*(r-1) - (∑ i,(a i).val):=by
   rw [Finset.sum_tsub_distrib]
   · simp
   · intro i _; have:=(a i).isLt; omega
 rw [hsum]
lemma dvd_act_polynomial (m:ℤ) (R:Laurent G) (V:G → ℤ) (e:G)
   (h:(m:Laurent G) ∣ R):m ∣ act R V e:=by
 obtain ⟨Q,hQ⟩:=h
 rw [hQ, ← zsmul_eq_mul,act_zsmul_left]
 exact dvd_mul_right _ _
theorem pole_cartier_expansion {w:XYZ →+ ℤ} {F:Laurent XYZ} (hF:MonicVertex w F)
   (p:ℕ) (hp:p.Prime) (k l r:ℕ) (hkl:k ≤ p*l) (hr:0 < r)
   (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select p (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^(shiftSum a) *
       pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H))) e:=by
 classical
 let D:=dilate p F
 let E:=correction p F
 let T:Laurent XYZ:=((p:ℤ):Laurent XYZ)*E
 let A:=F^(p*l-k)*H
 let n:=l*(r-1)
 let N:=l+n
 let S:Laurent XYZ:=∑ i:Fin r,T^(i.val)*D^(r-1-i.val)
 let V:=pole hF k H
 let term (a:Fin l → Fin r):XYZ → ℤ :=
   fun e => (p:ℤ)^shiftSum a*pole hF (l+shiftSum a)
     (stride p hp.ne_zero (E^shiftSum a*A)) e
 let W:XYZ → ℤ:=∑ a,term a
 have hDN:N=r*l:=by
   dsimp [N,n]
   rw [Nat.add_comm l, ← Nat.mul_succ,show (r-1).succ=r by omega,Nat.mul_comm]
 have hSt:(D-T)*S=D^r-T^r:=by
   dsimp only [S]
   rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => T^i*D^(r-1-i))]
   exact (Commute.all T D).mul_neg_geom_sum₂ r
 have hfd:((↑((p:ℤ)^r)):Laurent XYZ) ∣ D^N - (F^(p*l))*S^l:=by
   rw [hDN,pow_mul D,pow_mul F p l,correction_eq p hp F, ← mul_pow,hSt]
   apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
   rw [sub_sub_cancel,show T^r=((↑((p:ℤ)^r)):Laurent XYZ)*E^r from by
     simp [T,mul_pow]]
   exact dvd_mul_right _ _
 have hnum:∀ x,(p:ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x:=by
   intro x
   have hh:=dvd_act_polynomial _ _ V x hfd
   rw [act_sub_left,mul_comm (F^(p*l)) (S^l),act_mul,act_pole_of_le hF hkl H,
     act_coeff] at hh
   exact hh
 have hb:Bounded w (select p V - W) :=
   ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
     (pole_bounded hF _ _).const_mul _))
 have hd:∀ x,(p:ℤ)^r ∣ act (F^N) (select p V - W) x:=by
   intro x
   have h:=hnum (p • x)
   have hL:act (D^N) V (p • x)=act (F^N) (select p V) x:=by
     change select p (act ((dilate p F)^N) V) x=_
     rw [← map_pow,select_act]
   have hR:(S^l*A).coeff (p • x)=act (F^N) W x:=by
     change (S^l*A).coeff (p • x)=act (F^N) (∑ a,term a) x
     have hS:S^l=∑ a:Fin l → Fin r,T^(shiftSum a)*D^(n-shiftSum a) :=
       homogeneous_geom_pow T D l r
     rw [hS,Finset.sum_mul,coeff_sum,
       Finsupp.finsetSum_apply,act_sum_right]
     apply Finset.sum_congr rfl
     intro a _
     let j:=shiftSum a
     have hj:j ≤ n:=shiftSum_le a
     have hjN:l+j ≤ N:=by dsimp [N]; omega
     have heN:N-(l+j)=n-j:=by dsimp [N]; omega
     have hrearrange:T^j*D^(n-j)*A =
         ((↑((p:ℤ)^j)):Laurent XYZ)*(D^(n-j)*(E^j*A)):=by
       simp only [T,mul_pow,Int.cast_pow]
       ring
     change (T^j*D^(n-j)*A).coeff (p • x) =
       act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
     rw [hrearrange,coeff_int_mul, ← act_coeff,act_int_mul,act_pole_of_le hF hjN,
       heN, ← act_coeff,stride_coeff]
     congr 1
     change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x=_
     rw [← map_pow,select_act]
   rwa [hL,hR, ← act_sub_right] at h
 have h:=hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
 simpa only [Pi.sub_apply,V,W,Finset.sum_apply,term,E,A] using h
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma InBox.mono {f:Laurent XYZ} {a b:ℕ} (h:InBox f a) (hab:a ≤ b):InBox f b:=by
 intro e he
 obtain ⟨h₁,h₂,h₃⟩:=h e he
 exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab⟩
lemma InBox.pow_support {f:Laurent XYZ} {a:ℕ} (h:InBox f a) (k:ℕ) :
   InBox (f^k) (k*a):=by
 induction k with
 | zero => simpa only [zero_mul,pow_zero] using InBox.pow (f:=(0:Laurent XYZ)) (by
     intro e he
     exact (he (by rfl)).elim) 0
 | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h
lemma InBox.sub {f g:Laurent XYZ} {r:ℕ} (hf:InBox f r) (hg:InBox g r) :
   InBox (f-g) r:=by
 intro e he
 by_cases h:f.coeff e=0
 · apply hg
   intro h'
   apply he
   rw [coeff_sub,Finsupp.sub_apply,h,h',sub_zero]
 · exact hf e h
lemma InBox.dilate {f:Laurent XYZ} {p a:ℕ} (hp:p ≠ 0) (h:InBox f a) :
   InBox (dilate p f) (p*a):=by
 intro e he
 let E:XYZ ↪ XYZ:=⟨fun e => p • e,coeff_select_poly p hp⟩
 have he':e ∈ (f.coeff.mapDomain E).support:=Finsupp.mem_support_iff.mpr he
 rw [Finsupp.support_mapDomain_embedding] at he'
 obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp he'
 obtain ⟨h₁,h₂,h₃⟩:=h u (Finsupp.mem_support_iff.mp hu)
 change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
 exact ⟨Nat.mul_le_mul_left p h₁,Nat.mul_le_mul_left p h₂,Nat.mul_le_mul_left p h₃⟩
lemma InBox.correction {f:Laurent XYZ} {p:ℕ} (hp:p ≠ 0) (h:InBox f 1) :
   InBox (correction p f) p:=by
 intro e he
 have hD:InBox (CartierResidue.dilate p f) p:=by simpa only [mul_one] using h.dilate hp
 have hd:=hD.sub (h.pow p)
 apply hd
 intro he'
 apply he
 change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp):XYZ →₀ ℤ) e=0
 rw [Finsupp.mapRange_apply,he',Int.zero_ediv]
lemma lift_numerator_box {p k l j:ℕ} (hp:p.Prime) (hk:0 < k) (hl:0 < l)
   (hkl:k ≤ p*l) (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   InBox (stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))) (l+j-1):=by
 apply InBox.stride hp.pos (by omega)
 have hb:=((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
 rw [Nat.mul_add]
 have he:j*p+(p*l-k+(k-1))=p*l+p*j-1:=by
   rw [Nat.mul_comm j p]
   omega
 rwa [← he]
def poleWeight (k:ℕ):ℕ:=(k-1)/3
def firstPole (p k:ℕ):ℕ:=(k-1)/p+1
lemma firstPole_bound {p k:ℕ} (hp:0 < p) (hk:0 < k):k ≤ p*firstPole p k:=by
 have hd:=Nat.mod_add_div (k-1) p
 have hm:=Nat.mod_lt (k-1) hp
 unfold firstPole
 rw [Nat.mul_add,mul_one]
 omega
lemma firstPole_pos (p k:ℕ):0 < firstPole p k:=Nat.succ_pos _
lemma firstPole_one_of_le {p k:ℕ} (hk:0 < k) (h:k ≤ p):firstPole p k=1:=by
 unfold firstPole
 rw [Nat.div_eq_of_lt (by omega),zero_add]
lemma weight_large_pole {p k:ℕ} (hp:5 ≤ p) (hl:1 < firstPole p k) :
   poleWeight (firstPole p k)+1 ≤ poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 unfold firstPole at hl ⊢
 unfold poleWeight
 omega
lemma weight_correction {p k j:ℕ} (hp:5 ≤ p) (hk:0 < k) (hj:0 < j) :
   poleWeight (firstPole p k+j)+1 ≤ j+poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
 · subst k
   simp [firstPole,poleWeight]
   omega
 · have hl:firstPole p k+1 ≤ k:=by unfold firstPole; omega
   unfold poleWeight
   omega
lemma weight_low_remainder {j:ℕ} (hj:2 ≤ j):poleWeight (1+j)+2 ≤ j:=by
 unfold poleWeight
 omega
lemma pole_eq {hF:MonicVertex w F} {k:ℕ} {H:Laurent XYZ} {V:XYZ → ℤ}
   (hV:Bounded w V) (he:act (F^k) V=H.coeff):V=pole hF k H:=by
 have hb:=hV.sub (pole_bounded hF k H)
 have hd:∀ e,(0:ℤ) ∣ act (F^k) (V-pole hF k H) e:=by
   intro e
   rw [act_sub_right,he,act_pole,sub_self]
 funext e
 exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))
lemma pole_const_mul (hF:MonicVertex w F) (k:ℕ) (H:Laurent XYZ) (z:ℤ) :
   pole hF k ((z:Laurent XYZ)*H)=fun e => z*pole hF k H e:=by
 symm
 apply pole_eq ((pole_bounded hF k H).const_mul z)
 funext e
 rw [act_int_mul,act_pole,coeff_int_mul]
lemma pole_over_one (hF:MonicVertex w F):pole hF 2 F=pole hF 1 1:=by
 symm
 apply pole_eq (pole_bounded hF 1 1)
 simpa using act_pole_of_le hF (by decide:1≤2) (1:Laurent XYZ)
end A329105.CartierResidue
end
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma pole_add (hF:MonicVertex w F) (k:ℕ) (H J:Laurent XYZ) :
   pole hF k (H+J)=pole hF k H+pole hF k J:=by
 symm
 apply pole_eq
 · obtain ⟨a,ha⟩:=pole_bounded hF k H
   obtain ⟨b,hb⟩:=pole_bounded hF k J
   refine ⟨max a b,fun e he => ?_⟩
   simp only [Pi.add_apply,ha e ((le_max_left a b).trans_lt he),
     hb e ((le_max_right a b).trans_lt he),add_zero]
 · funext e
   rw [act_add_right,act_pole,act_pole,coeff_add,Finsupp.add_apply]
lemma InBox.zero_eq_cast {H:Laurent XYZ} (h:InBox H 0) :
   H=((H.coeff 0:ℤ):Laurent XYZ):=by
 classical
 ext e
 change H.coeff e=(single (0:XYZ) (H.coeff 0):Laurent XYZ).coeff e
 by_cases he:e=0
 · subst e; simp
 · rw [coeff_single,Finsupp.single_apply,if_neg (Ne.symm he)]
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=h e hn
   exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
     (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
       (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))
lemma cube_first_term {p k:ℕ} (hp:p.Prime) (hk:0 < k) (hkp:k ≤ p)
   (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   stride p hp.ne_zero (F^(p-k)*H) =
     ((F^(p-k)*H).coeff 0:Laurent XYZ):=by
 have hb:=(hf.pow (p-k)).mul hH
 have hb':InBox (F^(p-k)*H) (p*1-1):=by
   simpa only [mul_one,show p-k+(k-1)=p-1 by omega] using hb
 have hs:=(InBox.stride hp.pos (by decide:0<1) hb').zero_eq_cast
 simpa only [stride_coeff,select,smul_zero] using hs
lemma pow_dvd_mul_of_weighted (P:ℤ) {u v s t:ℕ} {x:ℤ}
   (huv:u ≤ v) (hst:t ≤ (v-u)+s) (h:P^s ∣ P^u*x):P^t ∣ P^v*x:=by
 apply (pow_dvd_pow P hst).trans
 have hh:=mul_dvd_mul (dvd_refl (P^(v-u))) h
 rw [← pow_add, ← mul_assoc, ← pow_add,Nat.sub_add_cancel huv] at hh
 exact hh
lemma pole_iterate_expansion (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (k l r n:ℕ) (hkl:k ≤ p*l) (hr:0<r) (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^shiftSum a *
       select (p^n) (pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e:=by
 simpa only [select,smul_smul,pow_succ' p n] using
   pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)
theorem iterates_of_pole_two_certificate (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1) (S:Laurent XYZ → Prop)
   (hseed:S F) (hS:∀ H,S H → InBox H 1)
   (hzero:∀ H,S H → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (hstep:∀ H,S H → ∃ J Q:Laurent XYZ,S J ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H))=J+((p:ℤ):Laurent XYZ)*Q)
   (n:ℕ) :
   (∀ H,S H → ∀ e,(p:ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
   (∀ k:ℕ,0<k → ∀ H,InBox H (k-1) → ∀ e,
     (p:ℤ)^(n-1) ∣ (p:ℤ)^poleWeight k*select (p^n) (pole hF k H) e):=by
 induction n with
 | zero => simp
 | succ n ih =>
   constructor
   · intro H hH e
     have hex:=pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
     refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*1-2)*H))
     have hK:InBox K (1+j-1):=lift_numerator_box hp (by decide) (by decide)
       (by omega) hbox (hS H hH)
     change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
     by_cases hj:j=0
     · have hb:=cube_first_term hp (by decide:0<2) (by omega:2≤p) hbox (hS H hH)
       obtain ⟨b,hb0⟩:=hzero H hH
       have hK0:K=((F^(p-2)*H).coeff 0:Laurent XYZ):=by
         simpa only [K,hj,pow_zero,one_mul,mul_one] using hb
       rw [hj,pow_zero,one_mul,add_zero,hK0]
       rw [← mul_one ((F^(p-2)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
       change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0*select (p^n) (pole hF 2 F) e
       rw [hb0,mul_assoc,pow_succ']
       exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
     by_cases hj1:j=1
     · obtain ⟨J,Q,hJ,hQ,hK1⟩:=hstep H hH
       have heK:K=J+((p:ℤ):Laurent XYZ)*Q:=by
         simpa only [K,hj1,pow_one,mul_one] using hK1
       rw [hj1,pow_one,heK,pole_add,pole_const_mul]
       change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
         (p:ℤ)*select (p^n) (pole hF 2 Q) e)
       rw [mul_add]
       apply dvd_add
       · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
       · rw [← mul_assoc, ← pow_two]
         apply pow_dvd_mul_of_weighted (u:=poleWeight 2) (s:=n-1)
         · decide
         · have:poleWeight 2=0:=rfl
           omega
         · exact ih.2 2 (by decide) Q hQ e
     · apply pow_dvd_mul_of_weighted (u:=poleWeight (1+j)) (s:=n-1)
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · exact ih.2 _ (by omega) K hK e
   · intro k hk H hH e
     by_cases hn:n=0
     · simp [hn]
     let l:=firstPole p k
     have hl:0<l:=firstPole_pos p k
     have hkl:k≤p*l:=firstPole_bound hp.pos hk
     have hex:=pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
     have hex':(p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
         (select (p^(n+1)) (pole hF k H) e -
           ∑ a:Fin l → Fin (n+1),(p:ℤ)^shiftSum a *
             select (p^n) (pole hF (l+shiftSum a)
               (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
       dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
     rw [mul_sub,Finset.mul_sum] at hex'
     refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
     have hK:InBox K (l+j-1):=lift_numerator_box hp hk hl hkl hbox hH
     change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k*((p:ℤ)^j*select (p^n) (pole hF (l+j) K) e)
     by_cases hj:j=0
     · by_cases hl1:l=1
       · have hb:=cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
         have heK:K=((F^(p-k)*H).coeff 0:Laurent XYZ):=by
           simpa only [K,hj,hl1,pow_zero,one_mul,mul_one] using hb
         rw [hj,hl1,add_zero,pow_zero,one_mul,heK,
           ← mul_one ((F^(p-k)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
         exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
       · rw [← mul_assoc, ← pow_add]
         have hh:=weight_large_pole hp5 (show 1 < firstPole p k by change 1<l; omega)
         apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
         · simpa only [hj,add_zero] using (Nat.le_of_succ_le hh)
         · simp only [hj,add_zero]; change poleWeight l+1 ≤ poleWeight k at hh; omega
         · exact ih.2 _ (by omega) K hK e
     · rw [← mul_assoc, ← pow_add]
       have hh:=weight_correction hp5 hk (show 0<j by omega)
       change poleWeight (l+j)+1≤j+poleWeight k at hh
       apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
       · omega
       · omega
       · exact ih.2 _ (by omega) K hK e
theorem cartier_of_cube_vanishing (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1)
   (hzero:∀ H,InBox H 1 → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (H:Laurent XYZ) (hH:InBox H 1) (r:ℕ) :
   CartierCondition p r (pole hF 2 H):=by
 apply (cartierCondition_iff_select ..).2
 intro s _ e
 have hstep:∀ A,InBox A 1 → ∃ J Q:Laurent XYZ,InBox J 1 ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*A))=J+((p:ℤ):Laurent XYZ)*Q:=by
   intro A hA
   have hb:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1) hp
     (by decide) (by decide) (by omega) hbox hA
   refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
   · simpa only [pow_one,mul_one] using hb
   · intro a ha; exact (ha (by rfl)).elim
 exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
   hbox (fun _ h => h) hzero hstep s).1 H hH e
private lemma stride_dilate_mul (p:ℕ) (hp:p ≠ 0) (f g:Laurent XYZ) :
   stride p hp (dilate p f*g)=f*stride p hp g:=by
 ext e
 simp only [stride_coeff, ← act_coeff]
 have h:(dilate p f*g).coeff=act (dilate p f) g.coeff :=
   funext fun a => (act_coeff (dilate p f) g a).symm
 rw [h,select_act]
lemma stride_const_mul (p:ℕ) (hp:p ≠ 0) (c:ℤ) (f:Laurent XYZ) :
   stride p hp ((c:Laurent XYZ)*f)=(c:Laurent XYZ)*stride p hp f:=by
 ext e
 rw [coeff_int_mul]
 change (((c:Laurent XYZ)*f).coeff (p • e))=c*f.coeff (p • e)
 exact coeff_int_mul _ _ _
theorem correction_balance (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H:Laurent XYZ) (hH:InBox H 1) :
   ((p:ℤ):Laurent XYZ)*stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
     (((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F - stride p hp.ne_zero (F^(2*p-2)*H):=by
 have hP:F^p*(F^(p-2)*H)=F^(2*p-2)*H:=by
   rw [← mul_assoc, ← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
 have heq:((p:ℤ):Laurent XYZ)*(correction p F*(F^(p-2)*H)) =
     dilate p F*(F^(p-2)*H)-F^(2*p-2)*H:=by
   rw [← hP, ← sub_mul,correction_eq p hp F,sub_sub_cancel,mul_assoc]
 have hs:∀ A B:Laurent XYZ,
     stride p hp.ne_zero (A-B)=stride p hp.ne_zero A-stride p hp.ne_zero B:=by
   intro A B
   ext e
   rfl
 rw [← stride_const_mul,heq,hs,stride_dilate_mul,
   cube_first_term hp (by decide:0<2) hp.two_le hbox hH,mul_comm F]
lemma InBox.const_mul {H:Laurent XYZ} {r:ℕ} (h:InBox H r) (z:ℤ) :
   InBox ((z:Laurent XYZ)*H) r:=by
 intro e he
 apply h
 intro hh
 exact he (by rw [coeff_int_mul,hh,mul_zero])
theorem correction_of_mod_square (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H J:Laurent XYZ) (hH:InBox H 1) (hJ:InBox J 1) (b:ℤ)
   (hb:(F^(p-2)*H).coeff 0=(p:ℤ)*b)
   (hN:∀ e,(p:ℤ)^2 ∣
     (2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
       stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J).coeff e) :
   ∃ Q:Laurent XYZ,InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
       (J-(b:Laurent XYZ)*F)+((p:ℤ):Laurent XYZ)*Q:=by
 let K:=stride p hp.ne_zero (correction p F*(F^(p-2)*H))
 let J':=J-(b:Laurent XYZ)*F
 let R:=K-J'
 have hK:InBox K 1:=by
   have h:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1)
     hp (by decide) (by decide) (by simpa using hp.two_le) hbox hH
   simpa only [K,pow_one,mul_one] using h
 have hR:InBox R 1:=hK.sub (hJ.sub (hbox.const_mul b))
 have hd:∀ e,(p:ℤ) ∣ R.coeff e:=by
   intro e
   have heq:((p:ℤ):Laurent XYZ)*R =
       2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
         stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J:=by
     have h:=correction_balance p hp hbox H hH
     change ((p:ℤ):Laurent XYZ)*K=_ at h
     dsimp only [R,J']
     rw [mul_sub,h,hb,Int.cast_mul,mul_sub]
     ring
   have h:=hN e
   rw [← heq,coeff_int_mul,pow_two] at h
   have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.ne_zero
   exact (mul_dvd_mul_iff_left hp0).mp h
 let Q:Laurent XYZ:=ofCoeff (R.coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
 have hq:∀ e,Q.coeff e=R.coeff e/(p:ℤ) :=
   fun _ => Finsupp.mapRange_apply (hf:=by simp)
 refine ⟨Q, ?_, ?_⟩
 · intro e he
   apply hR
   intro hr
   exact he (by rw [hq,hr,Int.zero_ediv])
 · have hqeq:((p:ℤ):Laurent XYZ)*Q=R:=by
     ext e
     rw [coeff_int_mul,hq,Int.mul_ediv_cancel' (hd e)]
   rw [hqeq]
   change K=J'+R
   dsimp only [R]
   abel
end A329105.CartierResidue

namespace A329105
open OMA.S_oeis_a329073 CartierResidue AddMonoidAlgebra
section Tensor
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B]
private noncomputable def leftEmbed:Laurent A →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl A B)
private noncomputable def rightEmbed:Laurent B →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr A B)
noncomputable def tensor (f:Laurent A) (g:Laurent B):Laurent (A × B) :=
 leftEmbed f*rightEmbed g
lemma tensor_pow (f:Laurent A) (g:Laurent B) (k:ℕ) :
   tensor f g^k=tensor (f^k) (g^k):=by
 simp [tensor,mul_pow]
lemma tensor_mul (f h:Laurent A) (g j:Laurent B) :
   tensor f g*tensor h j=tensor (f*h) (g*j):=by
 simp only [tensor,map_mul]
 ring
@[simp] lemma tensor_add_left (f g:Laurent A) (h:Laurent B) :
   tensor (f+g) h=tensor f h+tensor g h:=by simp [tensor,add_mul]
@[simp] lemma tensor_add_right (f:Laurent A) (g h:Laurent B) :
   tensor f (g+h)=tensor f g+tensor f h:=by simp [tensor,mul_add]
lemma tensor_coeff (f:Laurent A) (g:Laurent B) (a:A) (b:B) :
   (tensor f g).coeff (a,b)=f.coeff a*g.coeff b:=by
 classical
 induction f using induction_single_add with
 | hs i c =>
   induction g using induction_single_add with
   | hs j d =>
     by_cases hi:i=a <;> by_cases hj:j=b <;>
       simp [tensor,leftEmbed,rightEmbed,mapDomain_single,single_mul_single,
         coeff_single,hi,hj]
   | ha f g hf hg => simp only [tensor_add_right,coeff_add,Finsupp.add_apply,hf,hg,mul_add]
 | ha f g hf hg => simp only [tensor_add_left,coeff_add,Finsupp.add_apply,hf,hg,add_mul]
end Tensor
noncomputable def shiftedTri (b c:ℤ):Laurent ℤ :=
 LaurentPolynomial.T (-1)*(Polynomial.toLaurent
   (Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c))
lemma shiftedTri_explicit (b c:ℤ):shiftedTri b c =
   single 1 1+single 0 b+single (-1) c:=by
 simp only [shiftedTri,map_add,map_mul,Polynomial.toLaurent_X_pow,
   Polynomial.toLaurent_X,Polynomial.toLaurent_C,LaurentPolynomial.T,LaurentPolynomial.C,
   mul_add,single_mul_single]
 norm_num
lemma shiftedTri_moment (b c:ℤ) (k:ℕ):(shiftedTri b c^k).coeff 0=T k b c:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_zero,LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ k
lemma shiftedTri_bound (b c e:ℤ) (h:(shiftedTri b c).coeff e ≠ 0) :
   e.natAbs ≤ 1:=by
 classical
 by_contra! hne
 have h1:(1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have h0:(0:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have hm:(-1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 exact h (by simp only [shiftedTri_explicit,coeff_add,Finsupp.add_apply,
   coeff_single,Finsupp.single_apply,h1,h0,hm,if_false,add_zero])
@[simp] lemma const_coeff_off_zero {A:Type*} [AddCommGroup A] (z:ℤ) (e:A) (he:e ≠ 0) :
   (z:Laurent A).coeff e=0:=by
 have h:((1:Laurent A).coeff e)=0:=by
   change (single (0:A) 1:Laurent A).coeff e=0
   simp [coeff_single,Ne.symm he]
 simpa only [mul_one,h,mul_zero] using coeff_int_mul (1:Laurent A) z e
def vertexWeight:XYZ →+ ℤ:=xExp+yExp+zExp
noncomputable def cubeVertex (F:Laurent XYZ) (hF:InBox F 1)
   (hTop:F.coeff (1,1,1)=1):MonicVertex vertexWeight F :=
 MonicVertex.of_top vertexWeight F (1,1,1) hTop (by
   intro e he ht
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=hF e hn
   change 3 ≤ e.1+e.2.1+e.2.2 at he
   have hx':e.1 ≤ (e.1.natAbs:ℤ):=Int.le_natAbs
   have hy':e.2.1 ≤ (e.2.1.natAbs:ℤ):=Int.le_natAbs
   have hz':e.2.2 ≤ (e.2.2.natAbs:ℤ):=Int.le_natAbs
   exact ht (Prod.ext (by change e.1=(1:ℤ); omega)
     (Prod.ext (by change e.2.1=(1:ℤ); omega) (by change e.2.2=(1:ℤ); omega))))
lemma boxedAdd {H J:Laurent XYZ} (hH:InBox H 1) (hJ:InBox J 1) :
   InBox (H+J) 1:=by
 intro e he
 by_cases hh:H.coeff e=0
 · apply hJ
   intro hj
   exact he (by simp only [coeff_add,Finsupp.add_apply,hh,hj,add_zero])
 · exact hH e hh
lemma boxedZero:InBox (0:Laurent XYZ) 1:=by
 intro e he
 exact (he (by rfl)).elim
lemma boxedScalar (c:ℤ):InBox (c:Laurent XYZ) 1:=by
 classical
 intro e he
 change (single (0:XYZ) c:Laurent XYZ).coeff e ≠ 0 at he
 have h:e=0:=by
   by_contra hn
   exact he (by simp only [coeff_single,Finsupp.single_apply,Ne.symm hn,if_false])
 subst e
 decide

section
open Polynomial
private noncomputable def triP (b c:ℤ):ℤ[X]:=X^2+C b*X+C c
private lemma triP_coeff_succ (b c:ℤ) (n k:ℕ) :
   ((triP b c)^(n+1)).coeff k =
     (if 2≤k then ((triP b c)^n).coeff (k-2) else 0)+
     b*(if 1≤k then ((triP b c)^n).coeff (k-1) else 0)+c*((triP b c)^n).coeff k:=by
 rw [pow_succ',triP,add_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,mul_assoc,
   coeff_C_mul,coeff_C_mul,coeff_X_pow_mul', ← pow_one X,coeff_X_pow_mul']
def denseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 List.ofFn fun k:Fin (xs.length+2) =>
   (if 2≤k.val then xs[k.val-2]?.getD 0 else 0)+
   b*(if 1≤k.val then xs[k.val-1]?.getD 0 else 0)+c*xs[k.val]?.getD 0
def denseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => denseStep b c (denseRow b c n)
lemma denseRow_length (b c:ℤ) (n:ℕ):(denseRow b c n).length=2*n+1:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [denseRow,denseStep,List.length_ofFn,ih]; omega
private lemma denseRow_eq (b c:ℤ) (n k:ℕ) :
   (denseRow b c n)[k]?.getD 0=((triP b c)^n).coeff k:=by
 induction n generalizing k with
 | zero => cases k <;> simp [denseRow,Polynomial.coeff_one]
 | succ n ih =>
   by_cases hk:k < (denseRow b c (n+1)).length
   · have h':k < (denseRow b c n).length+2:=by
       simpa only [denseRow,denseStep,List.length_ofFn] using hk
     simp only [denseRow,denseStep,List.getElem?_ofFn,h',dif_pos,Option.getD_some,ih]
     exact (triP_coeff_succ b c n k).symm
   · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk),Option.getD_none]
     symm
     apply Polynomial.coeff_eq_zero_of_natDegree_lt
     rw [denseRow_length] at hk
     have hd:(triP b c).natDegree ≤ 2:=by unfold triP; compute_degree!
     have hn:((triP b c)^(n+1)).natDegree ≤ (n+1)*2 :=
       Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
     omega
def fastDenseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 (List.zipWith (fun x y => x+b*y) ([0,0]++xs) ([0]++xs++[0])).zipWith
   (fun x y => x+c*y) (xs++[0,0])
private lemma padded_entry (xs:List ℤ) (a b k:ℕ) (hk:k<a+xs.length+b) :
   (List.replicate a 0 ++ xs ++ List.replicate b 0)[k]? =
     some (if a≤k then xs[k-a]?.getD 0 else 0):=by
 by_cases ha:a≤k
 · by_cases hx:k<a+xs.length
   · have h':k-a<xs.length:=by omega
     simp [List.getElem?_append,h',Nat.not_lt_of_ge ha,ha]
   · have h':xs.length≤k-a:=by omega
     have h'':k-a-xs.length<b:=by omega
     simp [List.getElem?_append,h',h'',ha]
 · have h':k<a:=by omega
   simp [List.getElem?_append,h',ha]
private lemma fastDenseStep_eq (b c:ℤ) (xs:List ℤ):fastDenseStep b c xs=denseStep b c xs:=by
 apply List.ext_getElem?
 intro k
 by_cases hk:k<xs.length+2
 · have h₁:=padded_entry xs 2 0 k (by omega)
   have h₂:=padded_entry xs 1 1 k (by omega)
   have h₀:=padded_entry xs 0 2 k (by omega)
   simp only [List.replicate,List.append_nil,List.nil_append,zero_le, ↓reduceIte,Nat.sub_zero] at h₁ h₂ h₀
   simp only [fastDenseStep,denseStep,List.getElem?_zipWith,List.getElem?_ofFn,hk,dif_pos]
   rw [h₁,h₂,h₀]
 · have h₁:k ≥ (fastDenseStep b c xs).length:=by
     simp [fastDenseStep,List.length_zipWith,Nat.add_comm,Nat.add_left_comm]
     omega
   have h₂:k ≥ (denseStep b c xs).length:=by simp only [denseStep,List.length_ofFn]; omega
   rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
def fastDenseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => fastDenseStep b c (fastDenseRow b c n)
lemma fastDenseRow_eq (b c:ℤ) (n:ℕ):fastDenseRow b c n=denseRow b c n:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [fastDenseRow,ih,fastDenseStep_eq,denseRow]
def fastTri (b c:ℤ) (n:ℕ) (e:ℤ):ℤ :=
 if 0≤e+n then (fastDenseRow b c n)[(e+n).toNat]?.getD 0 else 0
lemma shiftedTri_coeff_formula (b c:ℤ) (n:ℕ) (e:ℤ) :
   (shiftedTri b c^n).coeff e=fastTri b c n e:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_comm (n:ℤ) e]
 unfold fastTri
 split_ifs with h
 · rw [fastDenseRow_eq,denseRow_eq]
   have he:(((e+(n:ℤ)).toNat:ℕ):ℤ)=e+n:=Int.toNat_of_nonneg h
   rw [← he]
   rw [LaurentPolynomial.coeff_toLaurent]
   exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ (e+n).toNat
 · by_contra hn
   have hs:=Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩:=Finset.mem_map.mp hs
   change (k:ℤ)=e+n at hk
   omega
noncomputable def unshifted:Laurent XYZ :=
  tensor (shiftedTri 4 1) (tensor (shiftedTri 1 (-1)) (shiftedTri 1 (-1)))
noncomputable def F:Laurent XYZ := unshifted + 6

def calcF (n:ℕ) (e:XYZ):ℤ :=
 ∑ k ∈ Finset.range (n+1),(n.choose k:ℤ)*(6)^(n-k)*
   fastTri 4 1 k e.1*fastTri 1 (-1) k e.2.1*fastTri 1 (-1) k e.2.2
theorem calcF_eq (n:ℕ) (e:XYZ):(F^n).coeff e=calcF n e:=by
 rw [F,
   add_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,calcF]
 apply Finset.sum_congr rfl
 intro k _
 have he:unshifted^k*(6:Laurent XYZ)^(n-k)*(n.choose k:Laurent XYZ) =
     ((((n.choose k:ℤ)*(6)^(n-k)):ℤ):Laurent XYZ)*unshifted^k:=by
   push_cast
   ring
 rw [he,coeff_int_mul]
 rcases e with ⟨x,y,z⟩
 rw [unshifted,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_coeff_formula,mul_assoc]
end

def grid (a b c:Fin 3):XYZ:=((a.val:ℤ)-1,(b.val:ℤ)-1,(c.val:ℤ)-1)
private lemma grid_one (u:ℤ) (hu:u.natAbs ≤ 1):∃ i:Fin 3,u=(i.val:ℤ)-1:=by
 have h₁:u ≤ (u.natAbs:ℤ):=Int.le_natAbs
 have h₂:-u ≤ ((-u).natAbs:ℤ):=Int.le_natAbs
 rw [Int.natAbs_neg] at h₂
 refine ⟨⟨(u+1).toNat,by omega⟩,?_⟩
 change u=((u+1).toNat:ℤ)-1
 omega
lemma grid_covers (e:XYZ) (he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1) :
   ∃ a b c:Fin 3,e=grid a b c:=by
 obtain ⟨a,ha⟩:=grid_one _ he.1
 obtain ⟨b,hb⟩:=grid_one _ he.2.1
 obtain ⟨c,hc⟩:=grid_one _ he.2.2
 exact ⟨a,b,c,Prod.ext ha (Prod.ext hb hc)⟩
end A329105


namespace A329105
open CartierResidue AddMonoidAlgebra OMA.S_oeis_a329073

private lemma F_box : InBox F 1 := by
  intro e h
  by_cases he : e = 0
  · subst e; decide
  · have hz : (6:Laurent XYZ).coeff e = 0 := const_coeff_off_zero 6 e he
    have hh : unshifted.coeff e ≠ 0 := by
      simpa only [F, coeff_add, Finsupp.add_apply, hz,add_zero] using h
    rcases e with ⟨x,y,z⟩
    rw [unshifted,tensor_coeff,tensor_coeff] at hh
    exact ⟨shiftedTri_bound 4 1 x (left_ne_zero_of_mul hh),
      shiftedTri_bound 1 (-1) y (left_ne_zero_of_mul (right_ne_zero_of_mul hh)),
      shiftedTri_bound 1 (-1) z (right_ne_zero_of_mul (right_ne_zero_of_mul hh))⟩

private noncomputable def vertex : MonicVertex vertexWeight F :=
  cubeVertex F F_box (by rw [← pow_one F, calcF_eq]; decide +kernel)

noncomputable def H : Laurent XYZ := 13*F - 240

private lemma prime5 : Nat.Prime 5 := by decide

set_option maxHeartbeats 0 in
private lemma grid_test : (5:ℤ) ∣ calcF 4 0 ∧
    ∀ a b c : Fin 3, (25:ℤ) ∣ 2*calcF 4 0*calcF 1 (grid a b c) -
      calcF 9 (5 • grid a b c) - 5*(6*calcF 1 (grid a b c)) := by
  decide +kernel

private lemma div_F : (5:ℤ) ∣ (F^3*F).coeff 0 := by
  rw [← pow_succ, calcF_eq]; exact grid_test.1

private lemma step_F : ∃ c : ℤ, ∃ Q : Laurent XYZ, InBox Q 1 ∧
    stride 5 prime5.ne_zero (correction 5 F*(F^3*F)) = (c:Laurent XYZ)*F + 5*Q := by
  obtain ⟨b,hb⟩ := div_F
  let J : Laurent XYZ := 6*F
  have hJ : InBox J 1 := F_box.const_mul 6
  obtain ⟨Q,hQ,h⟩ := correction_of_mod_square 5 prime5 F_box F J F_box hJ b hb (by
    intro e
    change (25:ℤ) ∣ (((2:ℤ):Laurent XYZ)*((((F^3*F).coeff 0:ℤ):Laurent XYZ)*F) -
      stride 5 prime5.ne_zero (F^8*F) - ((5:ℤ):Laurent XYZ)*J).coeff e
    have hJe : J.coeff e = 6*F.coeff e := coeff_int_mul F 6 e
    simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul,hJe]
    change (25:ℤ) ∣ 2*((F^3*F).coeff 0*F.coeff e) -
      (stride 5 prime5.ne_zero (F^8*F)).coeff e - 5*(6*F.coeff e)
    by_cases he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1
    · obtain ⟨a,b,c,rfl⟩ := grid_covers e he
      rw [stride_coeff,select, ← pow_succ, ← pow_succ, calcF_eq, calcF_eq,
        show F.coeff (grid a b c) = calcF 1 (grid a b c) by simpa only [pow_one] using calcF_eq 1 (grid a b c)]
      convert grid_test.2 a b c using 1
      ring
    · have hh : InBox (stride 5 prime5.ne_zero (F^8*F)) 1 :=
        InBox.stride (by decide : 0<5) (by decide : 0<2) (((F_box.pow 8).mul F_box).mono (by decide))
      have hz {P : Laurent XYZ} (hP : InBox P 1) : P.coeff e = 0 := by
        by_contra hne; exact he (hP e hne)
      simp [hz F_box,hz hh])
  refine ⟨6-b,Q,hQ,?_⟩
  rw [h]
  simp only [J,Int.cast_sub,Int.cast_ofNat]
  ring

private def State (P : Laurent XYZ) : Prop :=
  ∃ c : ℤ, ∃ Q : Laurent XYZ, InBox Q 1 ∧ P = (c:Laurent XYZ)*F + 5*Q

private lemma state_F : State F := ⟨1,0,by intro _ h; exact (h rfl).elim,by simp⟩

private lemma state_H : State H := ⟨13,(-48:ℤ),boxedScalar _,by unfold H; push_cast; ring⟩

private lemma state_box (P : Laurent XYZ) : State P → InBox P 1 := by
  rintro ⟨c,Q,hQ,rfl⟩
  exact boxedAdd (F_box.const_mul c) (hQ.const_mul 5)

private lemma state_div (P : Laurent XYZ) (hP : State P) : (5:ℤ) ∣ (F^(5-2)*P).coeff 0 := by
  obtain ⟨c,Q,hQ,rfl⟩ := hP
  change (5:ℤ) ∣ (F^3*((c:Laurent XYZ)*F + 5*Q)).coeff 0
  rw [show F^3*((c:Laurent XYZ)*F + 5*Q) = (c:Laurent XYZ)*(F^3*F) + (5:Laurent XYZ)*(F^3*Q) by ring]
  have hQ' := coeff_int_mul (F^3*Q) 5 0
  change (5*(F^3*Q)).coeff 0 = 5*(F^3*Q).coeff 0 at hQ'
  simp only [coeff_add,Finsupp.add_apply,coeff_int_mul,hQ']
  exact dvd_add (dvd_mul_of_dvd_right div_F c) (dvd_mul_right _ _)

private lemma state_step (P : Laurent XYZ) (hP : State P) :
    ∃ J Q : Laurent XYZ, State J ∧ InBox Q 1 ∧
      stride 5 prime5.ne_zero (correction 5 F*(F^(5-2)*P)) = J+((5:ℤ):Laurent XYZ)*Q := by
  obtain ⟨c,Q,hQ,rfl⟩ := hP
  obtain ⟨d,R,hR,hF⟩ := step_F
  let K := stride 5 prime5.ne_zero (correction 5 F*(F^3*Q))
  have hK : InBox K 1 := by
    have hh := lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1) prime5
      (by decide) (by decide) (by decide) F_box hQ
    simpa only [K,pow_one,mul_one] using hh
  refine ⟨((c*d:ℤ):Laurent XYZ)*F,(c:Laurent XYZ)*R+K,
    ⟨c*d,0,by intro _ h; exact (h rfl).elim,by simp⟩,boxedAdd (hR.const_mul c) hK,?_⟩
  change stride 5 prime5.ne_zero (correction 5 F*(F^3*((c:Laurent XYZ)*F+5*Q))) = _
  have hs (A B : Laurent XYZ) : stride 5 prime5.ne_zero (A+B) =
      stride 5 prime5.ne_zero A + stride 5 prime5.ne_zero B := by ext e; rfl
  rw [show correction 5 F*(F^3*((c:Laurent XYZ)*F+5*Q)) =
    (c:Laurent XYZ)*(correction 5 F*(F^3*F)) + ((5:ℤ):Laurent XYZ)*(correction 5 F*(F^3*Q)) by ring,
    hs,stride_const_mul,stride_const_mul,hF]
  change (c:Laurent XYZ)*((d:Laurent XYZ)*F+5*R)+5*K = _
  push_cast
  ring

theorem moment_dvd (r k : ℕ) (h : 5^r ∣ k+2) : (5:ℤ)^r ∣ (F^k*H).coeff 0 := by
  apply dvd_const_of_cartier 5 r k prime5 h F H (pole vertex 2 H)
  · apply (cartierCondition_iff_select ..).2
    intro s _ e
    exact (iterates_of_pole_two_certificate vertex 5 prime5 (by decide) F_box State
      state_F state_box state_div state_step s).1 H state_H e
  · intro e; rw [act_pole,sub_self]; exact dvd_zero _

theorem unshifted_moment (k:ℕ) : (unshifted^k).coeff 0 = U k := by
  change (tensor (shiftedTri 4 1) (tensor (shiftedTri 1 (-1)) (shiftedTri 1 (-1)))^k).coeff
    (0,(0,0)) = _
  rw [tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
  simp only [shiftedTri_moment,U,pow_two]

end A329105


namespace A329105
open CartierResidue AddMonoidAlgebra

namespace Weighted
open Polynomial

private noncomputable def Q (g : ℤ) (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n, (X + C g)^k * (C g)^(n-1-k)

private noncomputable def R (g a b : ℤ) (n : ℕ) : ℤ[X] :=
  C a * ((X + C g) * derivative (Q g n)) + C b * Q g n

private lemma Q_coeff (g : ℤ) (n j : ℕ) :
    (Q g n).coeff j = (n.choose (j+1):ℤ) * g^(n-1-j) := by
  have he : X * Q g n = (X + C g)^n - (C g)^n := by
    have h := geom_sum₂_mul_add (X:ℤ[X]) (C g) n
    rw [← Q, ← eq_sub_iff_add_eq] at h
    simpa only [mul_comm X] using h
  have h := congrArg (fun p : ℤ[X] => p.coeff (j+1)) he
  rw [coeff_X_mul, Polynomial.coeff_sub, ← C_pow, coeff_C, if_neg (by omega : j+1 ≠ 0), sub_zero,
    coeff_X_add_C_pow] at h
  simpa only [show n-(j+1)=n-1-j by omega, mul_comm] using h

private def weight (g : ℤ) (m k : ℕ) : ℤ := ((m+2).choose (k+2):ℤ)*g^(m-k)

private lemma Q_normal (g : ℤ) (m : ℕ) :
    Q g (m+2) = C ((m+2:ℤ)*g^(m+1)) +
      ∑ k ∈ Finset.range (m+1), C (weight g m k)*X^(k+1) := by
  ext j
  rw [Q_coeff,Polynomial.coeff_add,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  cases j with
  | zero =>
    rw [Polynomial.coeff_C,if_pos rfl]
    simp [Nat.choose_one_right]
  | succ j =>
    simp only [coeff_C, Nat.succ_ne_zero, if_false, zero_add, Nat.succ.injEq]
    by_cases hj : j < m+1
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) (by
          intro k hk hkj; exact if_neg hkj.symm)]
      simp [weight]
    · have hzero : (m+2).choose (j+1+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, Nat.cast_zero,zero_mul]
      exact (Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))).symm

private noncomputable def evalF (p : ℤ[X]) : Laurent XYZ :=
  eval₂ (Int.castRingHom (Laurent XYZ)) F p

private lemma F_sub : F + ((-6:ℤ):Laurent XYZ) = unshifted := by
  unfold F
  push_cast
  ring

private lemma R_original (g a b : ℤ) (n : ℕ) :
    evalF (R g a b n) = ∑ k ∈ Finset.range n,
      ((a*(k:ℤ)+b)*g^(n-1-k):ℤ) * (F+(g:Laurent XYZ))^k := by
  simp only [evalF,R,Q,derivative_sum,derivative_mul,derivative_pow,derivative_add,
    derivative_X,derivative_C,add_zero,mul_one,mul_zero, eval₂_add, eval₂_mul,eval₂_pow,
    eval₂_C,eval₂_X, Int.coe_castRingHom, eval₂_finsetSum,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  cases k with
  | zero => push_cast; simp
  | succ k =>
    push_cast
    rw [pow_succ (F+(g:Laurent XYZ)) k]
    ring

private lemma R_transformed (g a b : ℤ) (m : ℕ) :
    evalF (R g a b (m+2)) = ((b*(m+2:ℤ)*g^(m+1):ℤ):Laurent XYZ) +
      ∑ k ∈ Finset.range (m+1), (weight g m k:Laurent XYZ)*
        (F^k * (((a*(k+1:ℤ)+b:ℤ):Laurent XYZ)*F + ((a*g*(k+1:ℤ):ℤ):Laurent XYZ))) := by
  simp only [R,Q_normal,derivative_add,derivative_C,zero_add,derivative_sum,
    derivative_C_mul,derivative_pow,derivative_X,mul_one,Nat.add_sub_cancel,
    evalF,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,Int.coe_castRingHom,
    eval₂_finsetSum,Finset.mul_sum,mul_add,add_mul]
  rw [add_left_comm, ← Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · push_cast; ring
  · apply Finset.sum_congr rfl
    intro k hk
    push_cast
    rw [pow_succ F k]
    ring

private lemma choose_dvd (m k r : ℕ) (hn : 5^r ∣ m+2) :
    (5:ℤ)^r ∣ ((m+2).choose (k+2):ℤ)*(F^k*H).coeff 0 := by
  have hmul : 5^r ∣ (k+2)*(m+2).choose (k+2) := by
    have he : (m+2)*(m+1).choose (k+1) = (m+2).choose (k+2)*(k+2) :=
      Nat.add_one_mul_choose_eq (m+1) (k+1)
    rw [mul_comm (k+2), ← he]
    exact dvd_mul_of_dvd_left hn _
  let d := Nat.gcd (5^r) (k+2)
  have hd : d ∣ 5^r := Nat.gcd_dvd_left _ _
  have hkd : d ∣ k+2 := Nat.gcd_dvd_right _ _
  obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  have h1 : 5^r ∣ d * (m+2).choose (k+2) := dvd_gcd_mul_of_dvd_mul hmul
  have h2 : (d:ℤ) ∣ (F^k*H).coeff 0 := by
    rw [he]; push_cast
    apply moment_dvd
    rwa [he] at hkd
  have h1' : (5:ℤ)^r ∣ (d:ℤ)*((m+2).choose (k+2):ℤ) := by exact_mod_cast h1
  obtain ⟨q,hq⟩ := h2
  rw [hq]
  simpa only [mul_assoc,mul_left_comm] using dvd_mul_of_dvd_left h1' q

private lemma bracket (k : ℕ) :
    F^k * (((40*(k+1:ℤ)+27:ℤ):Laurent XYZ)*F + ((40*(-6)*(k+1:ℤ):ℤ):Laurent XYZ)) =
      ((40*(k+2:ℤ):ℤ):Laurent XYZ)*(F^k*unshifted) - F^k*H := by
  rw [← F_sub, H]
  push_cast
  ring

private lemma transformed_dvd (m r : ℕ) (hn : 5^r ∣ m+2) :
    (5:ℤ)^r ∣ (evalF (R (-6) 40 27 (m+2))).coeff 0 := by
  have hn' : (5:ℤ)^r ∣ (m+2:ℤ) := by exact_mod_cast hn
  rw [R_transformed,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply dvd_add
  · change (5:ℤ)^r ∣ (single 0 (27*(m+2:ℤ)*(-6)^(m+1)):Laurent XYZ).coeff 0
    rw [coeff_single,Finsupp.single_eq_same]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hn' 27) _
  · apply Finset.dvd_sum
    intro k hk
    rw [bracket,coeff_int_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_int_mul,
      mul_sub,weight]
    apply dvd_sub
    · have hi : ((m+2).choose (k+2):ℤ)*(k+2:ℤ) = (m+2:ℤ)*((m+1).choose (k+1):ℤ) := by
        have h : (m+2).choose (k+2)*(k+2) = (m+2)*(m+1).choose (k+1) :=
          (Nat.add_one_mul_choose_eq (m+1) (k+1)).symm
        exact_mod_cast h
      have he : ((m+2).choose (k+2):ℤ)*(-6)^(m-k)*(40*(k+2:ℤ)*(F^k*unshifted).coeff 0) =
          (m+2:ℤ)*(40*((m+1).choose (k+1):ℤ)*(-6)^(m-k)*(F^k*unshifted).coeff 0) := by
        linear_combination (40*(-6)^(m-k)*(F^k*unshifted).coeff 0)*hi
      rw [he]; exact dvd_mul_of_dvd_left hn' _
    · convert dvd_mul_of_dvd_left (choose_dvd m k r hn) ((-6:ℤ)^(m-k)) using 1
      ring

theorem final : OMA.R_oeis_a329073_R1_H2_R1.H1 := by
  intro n r hn
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      have h : 5^r = 1 := Nat.dvd_one.mp hn
      have h' : (5:ℤ)^r = 1 := by exact_mod_cast h
      rw [h']; exact one_dvd _
    | succ m =>
      have hd := transformed_dvd m r hn
      rw [R_original,F_sub,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hd
      simpa only [coeff_int_mul,unshifted_moment] using hd

end Weighted
end A329105

theorem OMA.solution : OMA.R_oeis_a329073_R1_H2_R1.H1 :=
  A329105.Weighted.final
