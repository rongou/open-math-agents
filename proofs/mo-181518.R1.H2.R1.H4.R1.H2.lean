import OMAReductions.R_mo_181518_R1_H2_R1_H4_R1
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
open MvPolynomial Finset Function Equiv Matrix
namespace OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1
def H1:Prop:=
 ∀a b:ℕ,1≤a->∀k:Fin (b+3),∀(𝔪:Ideal (MvPolynomial (Fin (b+2)) ℂ)) [𝔪.IsMaximal],
 let m:=b+2; let K:=m*a; let R:=MvPolynomial (Fin (m+1)) ℂ; let A:=MvPolynomial (Fin m) ℂ
 let L:=Localization 𝔪.primeCompl
 let σ:R →ₐ[ℂ] L:=(IsScalarTower.toAlgHom ℂ A L).comp (aeval (k.insertNth (α:=fun _=>A) 1 X))
 let W:Matrix (Fin (K+1)) (Fin (K+b+1)) L:=fun v e=>let q:=e.1+1-v.1
   if h:v.1≤e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0
 let pV:Matrix Unit (Fin (K+1)) L:=fun _ v=>σ (((∑j,Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1)
 ∃(pE:Matrix (Fin (b+1)) (Fin (K+b+1)) L) (iE:Matrix (Fin (K+b+1)) (Fin (b+1)) L)
   (iV:Matrix (Fin (K+1)) Unit L) (H:Matrix (Fin (K+b+1)) (Fin (K+1)) L)
   (eC:Fin (b+1)⊕Fin K≃Fin (K+b+1)) (r₀:Fin (K+1)),
   pV*W=0∧W*iE=0∧pE*iE=1∧pV*iV=1∧H*W+iE*pE=1∧W*H+iV*pV=1 ∧
   IsUnit (W.submatrix r₀.succAbove (eC∘.inr)).det
def H2:Prop:=
 ∀a b:ℕ,1≤a->let m:=b+2; let K:=m*a; let R:=MvPolynomial (Fin (m+1)) ℂ
 let F:=Fin (b+1); let E:=Fin (K+b+1); let V:=Fin (K+1); let I:=F->E⊕V; let Q:=Matrix
 let lc (f:I):=#{t|(f t).isLeft}
 let W:Q V E R:=fun v e=>let q:=e.1+1-v.1
   if h:v.1≤e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0
 let M:Q I I R:=fun f f'=>∑t,match f t,f' t with
|.inr v,.inl e=>if f'=update f t (.inl e) then (-1)^#{s|s< t∧(f s).isLeft}*W v e else 0|_,_=>0
 let c0 (v:V):=((∑j,Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1
 let P {T:Type} [CommRing T] (u:I->T):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f
 let S {T} [CommRing T] (p:ℤ):=if -(b+1:ℤ)≤p∧p≤0 then {u:I->T|(∀f,lc f≠b+1-(-p).toNat->u f=0)∧P u} else {0}
 let J {T} [CommRing T] (c:V->T) (q:ℤ):={α:Q I I T|(∀f' f,(lc f':ℤ)≠lc f-q->α f' f=0)∧(∀f,P (α · f))∧(∀f',P (α f'))∧∀f g,∑v,c v*α (Fin.cons (.inr v) g) f=0}
 let d {T} [CommRing T] (N:Q I I T) (q:ℤ) α:=N*α-(-1:T)^q.natAbs•(α*N)
 ∃Φ:ℤ->(I->R) →ₗ[R] Q I I R,(∀p f f' g,(Φ p (Pi.single f 1) f' g).IsHomogeneous ((b+1)*a)) ∧
 (∀p u,u∈S p->Φ p u∈J c0 p∧d M p (Φ p u)=Φ (p+1) (Mᵀ *ᵥ u)) ∧
 ∀(L:Type) [CommRing L] [Algebra ℂ L] (σ:R →ₐ[ℂ] L) (pE:Q F E L) (iE:Q E F L) (iV:Q V Unit L) (H:Q E V L) (e:F⊕Fin K≃E) (r:V),
 let Z:=W.map σ; let N:=M.map σ; let c:=σ∘c0; let v:Q Unit V L:=fun _=>c
 let G q (u:I->L):=∑f,u f•(Φ q (Pi.single f 1)).map σ
 v*Z=0->Z*iE=0->pE*iE=1->v*iV=1->H*Z+iE*pE=1->Z*H+iV*v=1->IsUnit (Z.submatrix r.succAbove (e∘.inr)).det->
 ∀p≤-2,(∀u∈S (p+1),∀β∈J c p,Nᵀ*ᵥu=0->G (p+1) u=d N p β->∃w∈S p,u=Nᵀ*ᵥw) ∧
 (∀γ∈J c (p+1),d N (p+1) γ=0->∃u∈S (p+1),∃β∈J c p,Nᵀ*ᵥu=0∧γ=G (p+1) u+d N p β)
lemma fp {A:Type} [CommRing A] {ι:Type} [Fintype ι]
   (𝔪:Ideal A) [𝔪.IsPrime] (v:ι->Localization 𝔪.primeCompl) :
   ∃s:𝔪.primeCompl,∃w:ι->A,∀i,algebraMap A (Localization 𝔪.primeCompl) (w i)=algebraMap A (Localization 𝔪.primeCompl) s.1*v i:=by
 classical
 have h1:∀i:ι,∃p:A×𝔪.primeCompl,v i=IsLocalization.mk' (Localization 𝔪.primeCompl) p.1 p.2:=fun i=>by
   obtain ⟨⟨a,s⟩,h⟩:=IsLocalization.mk'_surjective 𝔪.primeCompl (v i)
   exact ⟨(a,s),h.symm⟩
 let aOf:ι->A:=fun i=>(Classical.choose (h1 i)).1
 let sOf:ι->𝔪.primeCompl:=fun i=>(Classical.choose (h1 i)).2
 have fM:∀i,v i=IsLocalization.mk' (Localization 𝔪.primeCompl) (aOf i) (sOf i):=
   fun i=>Classical.choose_spec (h1 i)
 let s:𝔪.primeCompl:=∏j:ι,sOf j
 let w:ι->A:=fun i=>(∏j∈Finset.univ.erase i,(sOf j).1)*aOf i
 refine ⟨s,w,fun i=>?_⟩
 rw [fM i]
 have hs:s.1=(∏j∈Finset.univ.erase i,(sOf j).1)*(sOf i).1:=by
   have:s.1=∏j:ι,(sOf j).1:=by simp [s]
   rw [this,← Finset.prod_erase_mul Finset.univ (fun j=>(sOf j).1) (Finset.mem_univ i)]
 dsimp only [w]
 rw [map_mul,hs,map_mul,mul_assoc,IsLocalization.mk'_spec' (Localization 𝔪.primeCompl)]
lemma fq {A:Type} [CommRing A] {ι:Type} [Fintype ι]
   (𝔪:Ideal A) [𝔪.IsPrime] (e:ι->A) (h0:∀i,algebraMap A (Localization 𝔪.primeCompl) (e i)=0) :
   ∃t:𝔪.primeCompl,∀i,t.1*e i=0:=by
 classical
 have h1:∀i:ι,∃t:𝔪.primeCompl,t.1*e i=0:=fun i=>by
   obtain ⟨t,ht⟩:=(IsLocalization.map_eq_zero_iff 𝔪.primeCompl (Localization 𝔪.primeCompl) (e i)).mp (h0 i)
   exact ⟨t,by simpa [mul_comm] using ht⟩
 let tOf:ι->𝔪.primeCompl:=fun i=>Classical.choose (h1 i)
 have lP:∀i,(tOf i).1*e i=0:=fun i=>Classical.choose_spec (h1 i)
 refine ⟨∏j:ι,tOf j,fun i=>?_⟩
 have ht:(∏j:ι,tOf j:𝔪.primeCompl).1=(∏j∈Finset.univ.erase i,(tOf j).1)*(tOf i).1:=by
   have h1:(∏j:ι,tOf j:𝔪.primeCompl).1=∏j:ι,(tOf j).1:=by simp
   rw [h1,← Finset.prod_erase_mul Finset.univ (fun j=>(tOf j).1) (Finset.mem_univ i)]
 rw [ht,mul_assoc,lP i,mul_zero]
lemma eU
   {A:Type} [CommRing A] (b K:ℕ) (targetLeft:ℤ->ℕ)
   (MA DA:Matrix (Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)) (Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)) A)
   (cA:Fin (K+1)->A)
   (Φ0:ℤ->(Fin (b+1)->Fin (K+b+1)⊕Fin (K+1))->
     Matrix (Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)) (Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)) A)
   (hloc:∀(𝔪:Ideal A) [𝔪.IsMaximal],
     let L:=Localization 𝔪.primeCompl
     let ι:A →+* L:=algebraMap A L
     let I:=Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)
     let ML:Matrix I I L:=MA.map ι
     let DL:Matrix I I L:=DA.map ι
     let cL:Fin (K+1)->L:=ι∘cA
     let ΦL:ℤ->(I->L)->Matrix I I L:=fun q u=>∑f,u f•(Φ0 q f).map ι
     let P (u:I->L):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f
     let SL (p:ℤ):Set (I->L):=if -(b+1:ℤ)≤p∧p≤0 then {u|(∀f,#{t|(f t).isLeft}≠targetLeft p->u f=0)∧P u} else {0}
     let HL (q:ℤ):Set (Matrix I I L):={α|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-q->α f' f=0) ∧
       (∀f,P (α · f))∧(∀f',P (α f'))∧∀f g,∑v,cL v*α (Fin.cons (.inr v) g) f=0}
     let dH (q:ℤ) (α:Matrix I I L):=ML*α-(-1:L)^q.natAbs•(α*ML)
     ∀p≤-2,
       (∀u β,u∈SL (p+1)->β∈HL p->DL *ᵥ u=0->ΦL (p+1) u=dH p β->∃w∈SL p,u=DL *ᵥ w) ∧
       (∀γ∈HL (p+1),dH (p+1) γ=0->∃u∈SL (p+1),∃β∈HL p,DL *ᵥ u=0∧γ=ΦL (p+1) u+dH p β)) :
   let I:=Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)
   let ΦA:ℤ->(I->A)->Matrix I I A:=fun q u=>∑f,u f•Φ0 q f
   let P (u:I->A):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f
   let SA (p:ℤ):Set (I->A):=if -(b+1:ℤ)≤p∧p≤0 then {u|(∀f,#{t|(f t).isLeft}≠targetLeft p->u f=0)∧P u} else {0}
   let HA (q:ℤ):Set (Matrix I I A):={α|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-q->α f' f=0) ∧
     (∀f,P (α · f))∧(∀f',P (α f'))∧∀f g,∑v,cA v*α (Fin.cons (.inr v) g) f=0}
   let dA (q:ℤ) (α:Matrix I I A):=MA*α-(-1:A)^q.natAbs•(α*MA)
   ∀p≤-2,
     (∀u β,u∈SA (p+1)->β∈HA p->DA *ᵥ u=0->ΦA (p+1) u=dA p β->∃w∈SA p,u=DA *ᵥ w) ∧
     (∀γ∈HA (p+1),dA (p+1) γ=0->∃u∈SA (p+1),∃β∈HA p,DA *ᵥ u=0∧γ=ΦA (p+1) u+dA p β):=by
 classical
 dsimp only
 let I:=Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)
 let ΦA:ℤ->(I->A)->Matrix I I A:=fun q u=>∑f,u f•Φ0 q f
 let PA (u:I->A):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f
 let SA (p:ℤ):Set (I->A):=if -(b+1:ℤ)≤p∧p≤0 then {u|(∀f,#{t|(f t).isLeft}≠targetLeft p->u f=0)∧PA u} else {0}
 let HA (q:ℤ):Set (Matrix I I A):={α|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-q->α f' f=0) ∧
   (∀f,PA (α · f))∧(∀f',PA (α f'))∧∀f g,∑v,cA v*α (Fin.cons (.inr v) g) f=0}
 let dA (q:ℤ) (α:Matrix I I A):=MA*α-(-1:A)^q.natAbs•(α*MA)
 have jf:∀q,(0:I->A)∈SA q:=fun q=>by
   dsimp only [SA]; split_ifs
   · exact ⟨fun _ _=>rfl,fun _ _=>by split_ifs <;> simp⟩
   · rfl
 have jM:∀q u₁ u₂,u₁∈SA q->u₂∈SA q->u₁+u₂∈SA q:=fun q u₁ u₂ hu₁ hu₂=>by
   dsimp only [SA] at hu₁ hu₂ ⊢; split_ifs at hu₁ hu₂ ⊢
   · refine ⟨fun f hf=>by simp [hu₁.1 f hf,hu₂.1 f hf],fun f s=>?_⟩
     simp only [Pi.add_apply,hu₁.2 f s,hu₂.2 f s]; split_ifs <;> ring
   · rw [Set.mem_singleton_iff] at hu₁ hu₂ ⊢; rw [hu₁,hu₂,add_zero]
 have jg:∀q (r:A) u,u∈SA q->r•u∈SA q:=fun q r u hu=>by
   dsimp only [SA] at hu ⊢; split_ifs at hu ⊢
   · refine ⟨fun f hf=>by simp [hu.1 f hf],fun f s=>?_⟩
     simp only [Pi.smul_apply,smul_eq_mul,hu.2 f s]; split_ifs <;> ring
   · rw [Set.mem_singleton_iff] at hu ⊢; rw [hu,smul_zero]
 have la:∀q,(0:Matrix I I A)∈HA q:=fun q=>
   ⟨fun _ _ _=>rfl,fun _ _ _=>by split_ifs <;> simp,fun _ _ _=>by split_ifs <;> simp,fun _ _=>by simp⟩
 have lC:∀q α₁ α₂,α₁∈HA q->α₂∈HA q->α₁+α₂∈HA q:=fun q α₁ α₂ hα₁ hα₂=>
   ⟨fun f' f h=>by simp [hα₁.1 f' f h,hα₂.1 f' f h],
    fun f f' s=>by simp only [Matrix.add_apply,hα₁.2.1 f f' s,hα₂.2.1 f f' s]; split_ifs <;> ring,
    fun f' f s=>by simp only [Matrix.add_apply,hα₁.2.2.1 f' f s,hα₂.2.2.1 f' f s]; split_ifs <;> ring,
    fun f g=>by simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib,hα₁.2.2.2 f g,hα₂.2.2.2 f g,add_zero]⟩
 have lb:∀q (r:A) α,α∈HA q->r•α∈HA q:=fun q r α hα=>
   ⟨fun f' f h=>by simp [hα.1 f' f h],
    fun f f' s=>by simp only [Matrix.smul_apply,smul_eq_mul,hα.2.1 f f' s]; split_ifs <;> ring,
    fun f' f s=>by simp only [Matrix.smul_apply,smul_eq_mul,hα.2.2.1 f' f s]; split_ifs <;> ring,
    fun f g=>by
      calc ∑v,cA v*(r•α) (Fin.cons (.inr v) g) f
         =r*∑v,cA v*α (Fin.cons (.inr v) g) f:=by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _=>by simp [smul_eq_mul]; ring
        _=0:=by rw [hα.2.2.2 f g,mul_zero]⟩
 have hΦA_add:∀q u₁ u₂,ΦA q (u₁+u₂)=ΦA q u₁+ΦA q u₂:=fun q u₁ u₂=>by
   dsimp only [ΦA]; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
 have hΦA_smul:∀q (r:A) u,ΦA q (r•u)=r•ΦA q u:=fun q r u=>by
   dsimp only [ΦA]; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
 have lv:∀q α₁ α₂,dA q (α₁+α₂)=dA q α₁+dA q α₂:=fun q α₁ α₂=>by
   dsimp only [dA]; rw [Matrix.mul_add,Matrix.add_mul,smul_add]; abel
 have jb:∀q (r:A) α,dA q (r•α)=r•dA q α:=fun q r α=>by
   dsimp only [dA]; rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm _ r,smul_sub]
 intro p hp
 constructor
 · intro u β hu hβ hDu hΦu
   let J:Ideal A:=
     { carrier:={s:A|∃w∈SA p,s•u=DA *ᵥ w}
       add_mem':=fun {s₁ s₂} ⟨w₁,hw₁,he₁⟩ ⟨w₂,hw₂,he₂⟩=>
         ⟨w₁+w₂,jM p w₁ w₂ hw₁ hw₂,by rw [add_smul,he₁,he₂,Matrix.mulVec_add]⟩
       zero_mem':=⟨0,jf p,by simp⟩
       smul_mem':=fun r {s} ⟨w,hw,he⟩=>
         ⟨r•w,jg p r w hw,by rw [smul_eq_mul,mul_smul,he,Matrix.mulVec_smul]⟩ }
   have jD:J=⊤:=by
     by_contra hne
     obtain ⟨𝔪,hmax,hle⟩:=Ideal.exists_le_maximal J hne
     let L:=Localization 𝔪.primeCompl
     let ι:A →+* L:=algebraMap A L
     let ML:Matrix I I L:=MA.map ι
     let DL:Matrix I I L:=DA.map ι
     let cL:Fin (K+1)->L:=ι∘cA
     let ΦL:ℤ->(I->L)->Matrix I I L:=fun q v=>∑f,v f•(Φ0 q f).map ι
     let dL (q:ℤ) (α:Matrix I I L):=ML*α-(-1:L)^q.natAbs•(α*ML)
     have hDm:∀v:I->A,DL *ᵥ (ι∘v)=ι∘(DA *ᵥ v):=fun v=>by
       funext f'; change ∑f,ι (DA f' f)*ι (v f)=ι (∑f,DA f' f*v f)
       rw [map_sum]; refine Finset.sum_congr rfl fun f _=>(map_mul ι _ _).symm
     have lu:∀q (α:Matrix I I A),dL q (α.map ι)=(dA q α).map ι:=fun q α=>by
       ext f' f
       simp only [dL,dA,ML,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
         map_sub,map_mul,map_pow,map_neg,map_one,Matrix.mul_apply,map_sum]
     have hΦm:∀q (v:I->A),ΦL q (ι∘v)=(ΦA q v).map ι:=fun q v=>by
       ext f' f
       simp only [ΦL,ΦA,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
         map_sum,map_mul,Function.comp_apply]
     have huL:(ι∘u)∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {v:I->L|(∀f,#{t|(f t).isLeft}≠targetLeft (p+1)->v f=0) ∧
         ∀f (s:Fin b),v (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -v f else v f} else {0}):=by
       split_ifs at hu ⊢
       · refine ⟨fun f hf=>by simp [Function.comp_apply,hu.1 f hf],fun f s=>?_⟩
         simp only [Function.comp_apply,hu.2 f s]; split_ifs <;> simp
       · rw [Set.mem_singleton_iff] at hu ⊢; funext f; simp [hu]
     have hβL:β.map ι∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-p->α f' f=0) ∧
         (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
         (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
         ∀f g,∑v,cL v*α (Fin.cons (.inr v) g) f=0}:=
       ⟨fun f' f h=>by simp [Matrix.map_apply,hβ.1 f' f h],
        fun f f' s=>by simp only [Matrix.map_apply,hβ.2.1 f f' s]; split_ifs <;> simp,
        fun f' f s=>by simp only [Matrix.map_apply,hβ.2.2.1 f' f s]; split_ifs <;> simp,
        fun f g=>by
          have:=congrArg ι (hβ.2.2.2 f g)
          simpa [map_sum,map_mul,cL,Function.comp_apply] using this⟩
     have mI:DL *ᵥ (ι∘u)=0:=by rw [hDm u,hDu]; funext f; exact map_zero ι
     have hΦuL:ΦL (p+1) (ι∘u)=dL p (β.map ι):=
       (hΦm (p+1) u).trans ((congrArg (Matrix.map · ι) hΦu).trans (lu p β).symm)
     obtain ⟨wL,hwL,ib⟩:=(hloc 𝔪 p hp).1 (ι∘u) (β.map ι) huL hβL mI hΦuL
     dsimp only at hwL
     obtain ⟨s,w₀,hw₀⟩:=fp 𝔪 wL
     let iG:=(I⊕(I×Fin b))⊕I
     let err:iG->A:=fun x=>match x with
      |.inl (.inl f)=>if -(b+1:ℤ)≤p∧p≤0 then (if #{t|(f t).isLeft}≠targetLeft p then w₀ f else 0) else w₀ f
      |.inl (.inr (f,s'))=>w₀ (f∘swap s'.castSucc s'.succ) -
           (if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then -w₀ f else w₀ f)
      |.inr f=>s.1*u f-(DA *ᵥ w₀) f
     have kN:∀x,ι (err x)=0:=fun x=>by
       cases x with
      |inl x=>
         cases x with
        |inl f=>
           dsimp only [err]
           split_ifs with hrg hne
           · rw [if_pos hrg] at hwL; rw [hw₀ f,hwL.1 f hne,mul_zero]
           · exact map_zero ι
           · rw [if_neg hrg,Set.mem_singleton_iff] at hwL; rw [hw₀ f,hwL,Pi.zero_apply,mul_zero]
        |inr fs=>
           rcases fs with ⟨f,s'⟩
           dsimp only [err]; rw [map_sub]
           by_cases hrg:-(b+1:ℤ)≤p∧p≤0
           · rw [if_pos hrg] at hwL
             have hs':wL (f∘swap s'.castSucc s'.succ) =
                 if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then -wL f else wL f:=hwL.2 f s'
             rw [hw₀]
             by_cases hb:(f s'.castSucc).isLeft∧(f s'.succ).isLeft
             · rw [if_pos hb,map_neg,hw₀ f]; rw [if_pos hb] at hs'; rw [hs']; ring
             · rw [if_neg hb,hw₀ f]; rw [if_neg hb] at hs'; rw [hs']; ring
           · rw [if_neg hrg,Set.mem_singleton_iff] at hwL
             have h1:ι (w₀ (f∘swap s'.castSucc s'.succ))=0:=by rw [hw₀,hwL,Pi.zero_apply,mul_zero]
             have h2:ι (w₀ f)=0:=by rw [hw₀,hwL,Pi.zero_apply,mul_zero]
             rw [h1,zero_sub]
             split_ifs
             · rw [map_neg,h2,neg_zero,neg_zero]
             · rw [h2,neg_zero]
      |inr f=>
         dsimp only [err]; rw [map_sub,map_mul]
         have hDw:ι ((DA *ᵥ w₀) f)=ι s.1*(DL *ᵥ wL) f:=by
           have h1:(DL *ᵥ (ι∘w₀)) f=ι ((DA *ᵥ w₀) f):=congrFun (hDm w₀) f
           rw [← h1]
           change ∑g,DL f g*ι (w₀ g)=ι s.1*∑g,DL f g*wL g
           rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _=>by rw [hw₀ g]; ring
         rw [hDw,← ib]; dsimp only [Function.comp_apply]; ring
     obtain ⟨t,ht⟩:=fq 𝔪 err kN
     have ir:(t*s).1∈J:=by
       refine ⟨t.1•w₀,?_,?_⟩
       · dsimp only [SA]; split_ifs with hrg
         · refine ⟨fun f hf=>?_,fun f s'=>?_⟩
           · have h0:=ht (.inl (.inl f)); simp only [err,if_pos hrg,if_pos hf] at h0
             simpa [Pi.smul_apply,smul_eq_mul] using h0
           · have h0:=ht (.inl (.inr (f,s'))); simp only [err] at h0
             simp only [Pi.smul_apply,smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
         · rw [Set.mem_singleton_iff]; funext f
           have h0:=ht (.inl (.inl f)); simp only [err,if_neg hrg] at h0
           simpa [Pi.smul_apply,smul_eq_mul] using h0
       · funext f
         have h0:=ht (.inr f); simp only [err] at h0
         change (t.1*s.1)*u f=(DA *ᵥ (t.1•w₀)) f
         rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]; linear_combination h0
     exact (t*s).2 (hle ir)
   have h1J:(1:A)∈J:=jD.symm▸Submodule.mem_top
   rcases h1J with ⟨w,hw,he⟩
   rw [one_smul] at he
   exact ⟨w,hw,he⟩
 · intro γ hγ hdγ
   let J:Ideal A:=
     { carrier:={s:A|∃u∈SA (p+1),∃β∈HA p,DA *ᵥ u=0∧s•γ=ΦA (p+1) u+dA p β}
       add_mem':=fun {s₁ s₂} ⟨u₁,hu₁,β₁,hβ₁,hDu₁,he₁⟩ ⟨u₂,hu₂,β₂,hβ₂,hDu₂,he₂⟩=>
         ⟨u₁+u₂,jM (p+1) u₁ u₂ hu₁ hu₂,β₁+β₂,lC p β₁ β₂ hβ₁ hβ₂,
           by rw [Matrix.mulVec_add,hDu₁,hDu₂,add_zero],
           by rw [add_smul,he₁,he₂,hΦA_add,lv]; abel⟩
       zero_mem':=⟨0,jf (p+1),0,la p,by simp,by simp [ΦA,dA]⟩
       smul_mem':=fun r {s} ⟨u,hu,β,hβ,hDu,he⟩=>
         ⟨r•u,jg (p+1) r u hu,r•β,lb p r β hβ,
           by rw [Matrix.mulVec_smul,hDu,smul_zero],
           by rw [smul_eq_mul,mul_smul,he,smul_add,hΦA_smul,jb]⟩ }
   have jD:J=⊤:=by
     by_contra hne
     obtain ⟨𝔪,hmax,hle⟩:=Ideal.exists_le_maximal J hne
     let L:=Localization 𝔪.primeCompl
     let ι:A →+* L:=algebraMap A L
     let ML:Matrix I I L:=MA.map ι
     let DL:Matrix I I L:=DA.map ι
     let cL:Fin (K+1)->L:=ι∘cA
     let ΦL:ℤ->(I->L)->Matrix I I L:=fun q v=>∑f,v f•(Φ0 q f).map ι
     let dL (q:ℤ) (α:Matrix I I L):=ML*α-(-1:L)^q.natAbs•(α*ML)
     have hDm:∀v:I->A,DL *ᵥ (ι∘v)=ι∘(DA *ᵥ v):=fun v=>by
       funext f'; change ∑f,ι (DA f' f)*ι (v f)=ι (∑f,DA f' f*v f)
       rw [map_sum]; refine Finset.sum_congr rfl fun f _=>(map_mul ι _ _).symm
     have lu:∀q (α:Matrix I I A),dL q (α.map ι)=(dA q α).map ι:=fun q α=>by
       ext f' f
       simp only [dL,dA,ML,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
         map_sub,map_mul,map_pow,map_neg,map_one,Matrix.mul_apply,map_sum]
     have hΦm:∀q (v:I->A),ΦL q (ι∘v)=(ΦA q v).map ι:=fun q v=>by
       ext f' f
       simp only [ΦL,ΦA,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
         map_sum,map_mul,Function.comp_apply]
     have hγL:γ.map ι∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-(p+1)->α f' f=0) ∧
         (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
         (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
         ∀f g,∑v,cL v*α (Fin.cons (.inr v) g) f=0}:=
       ⟨fun f' f h=>by simp [Matrix.map_apply,hγ.1 f' f h],
        fun f f' s=>by simp only [Matrix.map_apply,hγ.2.1 f f' s]; split_ifs <;> simp,
        fun f' f s=>by simp only [Matrix.map_apply,hγ.2.2.1 f' f s]; split_ifs <;> simp,
        fun f g=>by
          have:=congrArg ι (hγ.2.2.2 f g)
          simpa [map_sum,map_mul,cL,Function.comp_apply] using this⟩
     have hdγL:dL (p+1) (γ.map ι)=0:=by
       rw [lu (p+1) γ,show dA (p+1) γ=0 from hdγ]; ext f' f; exact map_zero ι
     obtain ⟨uL,huL,βL,hβL,mI,hγ_eq⟩:=(hloc 𝔪 p hp).2 (γ.map ι) hγL hdγL
     dsimp only at huL hβL hγ_eq
     obtain ⟨s,uv₀,huv₀⟩:=fp 𝔪 (Sum.elim uL (fun x:I×I=>βL x.1 x.2))
     let u₀:I->A:=fun f=>uv₀ (.inl f)
     let β₀:Matrix I I A:=Matrix.of fun f' f=>uv₀ (.inr (f',f))
     have hu₀:∀f,ι (u₀ f)=ι s.1*uL f:=fun f=>huv₀ (.inl f)
     have hβ₀:∀f' f,ι (β₀ f' f)=ι s.1*βL f' f:=fun f' f=>huv₀ (.inr (f',f))
     let iG:=((I⊕(I×Fin b))⊕((I×I)⊕((I×I×Fin b)⊕(I×I×Fin b)⊕(I×(Fin b->Fin (K+b+1)⊕Fin (K+1))))))⊕(I⊕(I×I))
     let err:iG->A:=fun x=>match x with
      |.inl (.inl (.inl f))=>if -(b+1:ℤ)≤p+1∧p+1≤0 then (if #{t|(f t).isLeft}≠targetLeft (p+1) then u₀ f else 0) else u₀ f
      |.inl (.inl (.inr (f,s')))=>u₀ (f∘swap s'.castSucc s'.succ) -
           (if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then -u₀ f else u₀ f)
      |.inl (.inr (.inl (f',f)))=>if (#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-p then β₀ f' f else 0
      |.inl (.inr (.inr (.inl (f,f',s'))))=>β₀ (f'∘swap s'.castSucc s'.succ) f -
           (if (f' s'.castSucc).isLeft∧(f' s'.succ).isLeft then -β₀ f' f else β₀ f' f)
      |.inl (.inr (.inr (.inr (.inl (f',f,s')))))=>β₀ f' (f∘swap s'.castSucc s'.succ) -
           (if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then -β₀ f' f else β₀ f' f)
      |.inl (.inr (.inr (.inr (.inr (f,g)))))=>∑v,cA v*β₀ (Fin.cons (.inr v) g) f
      |.inr (.inl f)=>(DA *ᵥ u₀) f
      |.inr (.inr (f',f))=>s.1*γ f' f-(ΦA (p+1) u₀+dA p β₀) f' f
     have kN:∀x,ι (err x)=0:=fun x=>by
       rcases x with (⟨f|⟨f,s'⟩⟩|⟨⟨f',f⟩|⟨⟨f,f',s'⟩|⟨⟨f',f,s'⟩|⟨f,g⟩⟩⟩⟩)|(f|⟨f',f⟩)
       · dsimp only [err]
         split_ifs with hrg hne
         · rw [if_pos hrg] at huL; rw [hu₀ f,huL.1 f hne,mul_zero]
         · exact map_zero ι
         · rw [if_neg hrg,Set.mem_singleton_iff] at huL; rw [hu₀ f,huL,Pi.zero_apply,mul_zero]
       · dsimp only [err]; rw [map_sub]
         by_cases hrg:-(b+1:ℤ)≤p+1∧p+1≤0
         · rw [if_pos hrg] at huL
           have hs':uL (f∘swap s'.castSucc s'.succ) =
               if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then -uL f else uL f:=huL.2 f s'
           rw [hu₀]
           by_cases hb:(f s'.castSucc).isLeft∧(f s'.succ).isLeft
           · rw [if_pos hb,map_neg,hu₀ f]; rw [if_pos hb] at hs'; rw [hs']; ring
           · rw [if_neg hb,hu₀ f]; rw [if_neg hb] at hs'; rw [hs']; ring
         · rw [if_neg hrg,Set.mem_singleton_iff] at huL
           have h1:ι (u₀ (f∘swap s'.castSucc s'.succ))=0:=by rw [hu₀,huL,Pi.zero_apply,mul_zero]
           have h2:ι (u₀ f)=0:=by rw [hu₀,huL,Pi.zero_apply,mul_zero]
           rw [h1,zero_sub]
           split_ifs
           · rw [map_neg,h2,neg_zero,neg_zero]
           · rw [h2,neg_zero]
       · dsimp only [err]; split_ifs with hne
         · rw [hβ₀ f' f,hβL.1 f' f hne,mul_zero]
         · exact map_zero ι
       · dsimp only [err]; rw [map_sub,hβ₀]
         have hs':βL (f'∘swap s'.castSucc s'.succ) f =
             if (f' s'.castSucc).isLeft∧(f' s'.succ).isLeft then -βL f' f else βL f' f:=hβL.2.1 f f' s'
         by_cases hb:(f' s'.castSucc).isLeft∧(f' s'.succ).isLeft
         · rw [if_pos hb,map_neg,hβ₀]; rw [if_pos hb] at hs'; rw [hs']; ring
         · rw [if_neg hb,hβ₀]; rw [if_neg hb] at hs'; rw [hs']; ring
       · dsimp only [err]; rw [map_sub,hβ₀]
         have hs':βL f' (f∘swap s'.castSucc s'.succ) =
             if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then -βL f' f else βL f' f:=hβL.2.2.1 f' f s'
         by_cases hb:(f s'.castSucc).isLeft∧(f s'.succ).isLeft
         · rw [if_pos hb,map_neg,hβ₀]; rw [if_pos hb] at hs'; rw [hs']; ring
         · rw [if_neg hb,hβ₀]; rw [if_neg hb] at hs'; rw [hs']; ring
       · dsimp only [err]; rw [map_sum]
         calc ∑v,ι (cA v*β₀ (Fin.cons (.inr v) g) f)
            =ι s.1*∑v,cL v*βL (Fin.cons (.inr v) g) f:=by
               rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _=>?_
               rw [map_mul,hβ₀]; dsimp only [cL,Function.comp_apply]; ring
           _=0:=by rw [hβL.2.2.2 f g,mul_zero]
       · dsimp only [err]
         have h1:(DL *ᵥ (ι∘u₀)) f=ι ((DA *ᵥ u₀) f):=congrFun (hDm u₀) f
         rw [← h1]
         calc (DL *ᵥ (ι∘u₀)) f
            =ι s.1*(DL *ᵥ uL) f:=by
               change ∑g,DL f g*ι (u₀ g)=ι s.1*∑g,DL f g*uL g
               rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _=>by rw [hu₀ g]; ring
           _=0:=by rw [mI,Pi.zero_apply,mul_zero]
       · dsimp only [err]; rw [map_sub,map_mul,Matrix.add_apply,map_add]
         have hΦ0:ι (ΦA (p+1) u₀ f' f)=ι s.1*ΦL (p+1) uL f' f:=by
           have h1:ΦL (p+1) (ι∘u₀) f' f=ι (ΦA (p+1) u₀ f' f):=
             congrFun (congrFun (hΦm (p+1) u₀) f') f
           rw [← h1]
           simp only [ΦL,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun g _=>by rw [hu₀ g]; ring
         have hd0:ι (dA p β₀ f' f)=ι s.1*dL p βL f' f:=by
           have h1:dL p (β₀.map ι) f' f=ι (dA p β₀ f' f):=
             congrFun (congrFun (lu p β₀) f') f
           rw [← h1]
           have hβmap:β₀.map ι=ι s.1•βL:=by ext r c; exact hβ₀ r c
           rw [hβmap]
           simp only [dL,Matrix.mul_smul,Matrix.smul_mul,smul_comm _ (ι s.1),← smul_sub,
             Matrix.smul_apply,smul_eq_mul]
         rw [hΦ0,hd0,← mul_add]
         have hγf:=congrFun (congrFun hγ_eq f') f
         change ι s.1*(γ.map ι) f' f-ι s.1*_=0
         rw [hγf]
         change ι s.1*(ΦL (p+1) uL f' f+dL p βL f' f)-ι s.1*(ΦL (p+1) uL f' f+dL p βL f' f)=0
         ring
     obtain ⟨t,ht⟩:=fq 𝔪 err kN
     have ir:(t*s).1∈J:=by
       refine ⟨t.1•u₀,?_,t.1•β₀,?_,?_,?_⟩
       · dsimp only [SA]; split_ifs with hrg
         · refine ⟨fun f hf=>?_,fun f s'=>?_⟩
           · have h0:=ht (.inl (.inl (.inl f))); simp only [err,if_pos hrg,if_pos hf] at h0
             simpa [Pi.smul_apply,smul_eq_mul] using h0
           · have h0:=ht (.inl (.inl (.inr (f,s')))); simp only [err] at h0
             simp only [Pi.smul_apply,smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
         · rw [Set.mem_singleton_iff]; funext f
           have h0:=ht (.inl (.inl (.inl f))); simp only [err,if_neg hrg] at h0
           simpa [Pi.smul_apply,smul_eq_mul] using h0
       · refine ⟨fun f' f hne=>?_,fun f f' s'=>?_,fun f' f s'=>?_,fun f g=>?_⟩
         · have h0:=ht (.inl (.inr (.inl (f',f)))); simp only [err,if_pos hne] at h0
           simpa [Matrix.smul_apply,smul_eq_mul] using h0
         · have h0:=ht (.inl (.inr (.inr (.inl (f,f',s'))))); simp only [err] at h0
           simp only [Matrix.smul_apply,smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
         · have h0:=ht (.inl (.inr (.inr (.inr (.inl (f',f,s')))))); simp only [err] at h0
           simp only [Matrix.smul_apply,smul_eq_mul]; split_ifs at h0 ⊢ <;> linear_combination h0
         · have h0:=ht (.inl (.inr (.inr (.inr (.inr (f,g)))))); simp only [err] at h0
           calc ∑v,cA v*(t.1•β₀) (Fin.cons (.inr v) g) f
              =t.1*∑v,cA v*β₀ (Fin.cons (.inr v) g) f:=by
                 rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _=>by simp [smul_eq_mul]; ring
             _=0:=h0
       · funext f
         have h0:=ht (.inr (.inl f)); simp only [err] at h0
         rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]; exact h0
       · ext f' f
         have h0:=ht (.inr (.inr (f',f))); simp only [err] at h0
         rw [hΦA_smul,jb,← smul_add]
         change (t.1*s.1)*γ f' f=t.1*(ΦA (p+1) u₀+dA p β₀) f' f
         linear_combination h0
     exact (t*s).2 (hle ir)
   have h1J:(1:A)∈J:=jD.symm▸Submodule.mem_top
   rcases h1J with ⟨u,hu,β,hβ,hDu,he⟩
   rw [one_smul] at he
   exact ⟨u,hu,β,hβ,hDu,he⟩
theorem main:H1->H2->OMA.R_mo_181518_R1_H2_R1_H4_R1.H2:=by
 intro h1 h2 a b ha
 dsimp only
 let m:=b+2
 let K:=m*a
 let R:=MvPolynomial (Fin (m+1)) ℂ
 let A:=MvPolynomial (Fin m) ℂ
 let I:=Fin (b+1)->Fin (K+b+1)⊕Fin (K+1)
 let W:Matrix (Fin (K+1)) (Fin (K+b+1)) R:=fun v e=>let q:=e.1+1-v.1
   if h:v.1≤e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0
 let M_R:Matrix I I R:=fun f f'=>∑t,match f t,f' t with
  |.inr v,.inl e=>let q:=e.1+1-v.1; if h:f'=update f t (.inl e)∧v.1≤e.1+1∧q≤ m then
     (-1:R)^#{s|s< t∧(f s).isLeft}*(((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0|_,_=>0
 obtain ⟨Φ,hΦ_hom,hΦ_ch,hΦ_qis⟩:=h2 a b ha
 refine ⟨Φ,hΦ_hom,?_,?_⟩
 · intro p u hu
   have hch:=hΦ_ch p u hu
   have gk:∀(M₁ M₂:Matrix I I R),M₁=M₂->
       (M₁*Φ p u-(-1:R)^p.natAbs•(Φ p u*M₁)=Φ (p+1) (M₁ᵀ *ᵥ u))->
       (M₂*Φ p u-(-1:R)^p.natAbs•(Φ p u*M₂)=Φ (p+1) (mulVecLin M₂ᵀ u)):=by
     intro M₁ M₂ h; subst h; intro hh; exact hh
   refine ⟨hch.1,gk _ M_R ?_ hch.2⟩
   refine Matrix.ext fun f f'=>Finset.sum_congr rfl fun t _=>?_
   cases f t <;> cases f' t <;> try rfl
   rename_i v e; dsimp only
   by_cases h1:f'=update f t (.inl e)
   · by_cases h2:v.1≤e.1+1∧e.1+1-v.1≤ m
     · rw [if_pos h1,dif_pos h2,dif_pos ⟨h1,h2⟩]
     · rw [if_pos h1,dif_neg h2,mul_zero,dif_neg (fun h=>h2 ⟨h.2.1,h.2.2⟩)]
   · rw [if_neg h1,dif_neg (fun h=>h1 h.1)]
 · intro k
   let ρ:R →ₐ[ℂ] A:=aeval (k.insertNth (α:=fun _=>A) 1 X)
   let MA:Matrix I I A:=M_R.map ρ
   let cR:Fin (K+1)->R:=fun v=>((∑j,Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1
   let cA:Fin (K+1)->A:=ρ∘cR
   let Φ0:ℤ->I->Matrix I I A:=fun q f=>(Φ q (Pi.single f 1)).map ρ
   refine eU (A:=MvPolynomial (Fin m) ℂ) b K (fun p=>b+1-(-p).toNat) MA MAᵀ cA Φ0 ?_
   intro 𝔪 hmax
   let L:=Localization 𝔪.primeCompl
   let ι:A →+* L:=algebraMap A L
   let σ:R →ₐ[ℂ] L:=(IsScalarTower.toAlgHom ℂ A L).comp ρ
   obtain ⟨pE,iE,iV,H,eC,r₀,hp1,hp2,hp3,hp4,hp5,hp6,hp7⟩:=h1 a b ha k 𝔪
   have my:(fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
       if h:v.1≤e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0)=W.map σ:=by
     refine Matrix.ext fun v e=>?_
     rw [Matrix.map_apply]; dsimp only [W]; split_ifs with h
     · rfl
     · exact (map_zero σ).symm
   rw [my] at hp1 hp2 hp5 hp6 hp7
   have hq:=hΦ_qis L σ pE iE iV H eC r₀ hp1 hp2 hp3 hp4 hp5 hp6 hp7
   have fy:∀(M₁:Matrix I I R),M₁=M_R->
       (∀p≤-2,
         (∀u∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-(p+1)).toNat->u f=0) ∧
           ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
           ∀β∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-p->α f' f=0) ∧
             (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
             (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
             ∀f g,∑v,(σ∘cR) v*α (Fin.cons (.inr v) g) f=0},
           (M₁.map σ)ᵀ *ᵥ u=0->
           (∑f,u f•(Φ (p+1) (Pi.single f 1)).map σ)=(M₁.map σ)*β-(-1:L)^p.natAbs•(β*(M₁.map σ))->
           ∃w∈(if -(b+1:ℤ)≤p∧p≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-p).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
             u=(M₁.map σ)ᵀ *ᵥ w) ∧
         (∀γ∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-(p+1)->α f' f=0) ∧
             (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
             (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
             ∀f g,∑v,(σ∘cR) v*α (Fin.cons (.inr v) g) f=0},
           (M₁.map σ)*γ-(-1:L)^(p+1).natAbs•(γ*(M₁.map σ))=0->
           ∃u∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-(p+1)).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
           ∃β∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-p->α f' f=0) ∧
             (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
             (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
             ∀f g,∑v,(σ∘cR) v*α (Fin.cons (.inr v) g) f=0},
           (M₁.map σ)ᵀ *ᵥ u=0∧γ=(∑f,u f•(Φ (p+1) (Pi.single f 1)).map σ)+((M₁.map σ)*β-(-1:L)^p.natAbs•(β*(M₁.map σ)))))->
       (∀p≤-2,
         (∀u β,u∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-(p+1)).toNat->u f=0) ∧
           ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0})->
           β∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-p->α f' f=0) ∧
             (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
             (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
             ∀f g,∑v,(ι∘cA) v*α (Fin.cons (.inr v) g) f=0}->
           (MAᵀ.map ι) *ᵥ u=0->
           (∑f,u f•(Φ0 (p+1) f).map ι)=(MA.map ι)*β-(-1:L)^p.natAbs•(β*(MA.map ι))->
           ∃w∈(if -(b+1:ℤ)≤p∧p≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-p).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
             u=(MAᵀ.map ι) *ᵥ w) ∧
         (∀γ∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-(p+1)->α f' f=0) ∧
             (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
             (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
             ∀f g,∑v,(ι∘cA) v*α (Fin.cons (.inr v) g) f=0},
           (MA.map ι)*γ-(-1:L)^(p+1).natAbs•(γ*(MA.map ι))=0->
           ∃u∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-(p+1)).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
           ∃β∈{α:Matrix I I L|(∀f' f,(#{t|(f' t).isLeft}:ℤ)≠#{t|(f t).isLeft}-p->α f' f=0) ∧
             (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
             (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
             ∀f g,∑v,(ι∘cA) v*α (Fin.cons (.inr v) g) f=0},
           (MAᵀ.map ι) *ᵥ u=0∧γ=(∑f,u f•(Φ0 (p+1) f).map ι)+((MA.map ι)*β-(-1:L)^p.natAbs•(β*(MA.map ι))))):=by
     intro M₁ hM₁ hqN; subst hM₁
     exact fun p hp=>⟨fun u β hu hβ=>(hqN p hp).1 u hu β hβ,(hqN p hp).2⟩
   refine fy _ ?_ hq
   refine Matrix.ext fun f f'=>Finset.sum_congr rfl fun t _=>?_
   cases f t <;> cases f' t <;> try rfl
   rename_i v e; dsimp only
   by_cases h1:f'=update f t (.inl e)
   · by_cases h2:v.1≤e.1+1∧e.1+1-v.1≤ m
     · rw [if_pos h1,dif_pos h2,dif_pos ⟨h1,h2⟩]
     · rw [if_pos h1,dif_neg h2,mul_zero,dif_neg (fun h=>h2 ⟨h.2.1,h.2.2⟩)]
   · rw [if_neg h1,dif_neg (fun h=>h1 h.1)]
end OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1
namespace OMACombCase1
open scoped BigOperators
open MvPolynomial
namespace MO181518
section GradedModules
structure GradedMod (b:ℕ) where
 comp:ℤ->Type
 addCommGroup:∀n,AddCommGroup (comp n)
 module:∀n,Module ℂ (comp n)
 mulZ:∀(_k:Fin (b+1)) (n:ℤ),
   letI:=addCommGroup n; letI:=module n
   letI:=addCommGroup (n+1); letI:=module (n+1)
   comp n →ₗ[ℂ] comp (n+1)
 mulZ_comm:∀(i j:Fin (b+1)) (n:ℤ) (x:comp n),
   mulZ i (n+1) (mulZ j n x)=mulZ j (n+1) (mulZ i n x)
instance instAddCommGroupGradedMod {b:ℕ} (M:GradedMod b) (n:ℤ) :
   AddCommGroup (M.comp n):=M.addCommGroup n
instance instModuleGradedMod {b:ℕ} (M:GradedMod b) (n:ℤ) :
   Module ℂ (M.comp n):=M.module n
def aI {b:ℕ} (M:GradedMod b) {n₁ n₂:ℤ} (h:n₁=n₂) :
   M.comp n₁ →ₗ[ℂ] M.comp n₂:=
 h▸LinearMap.id
lemma eD {b:ℕ} (M:GradedMod b) (n:ℤ) (x:M.comp n) :
   aI M rfl x=x:=rfl
lemma ec {b:ℕ} (M:GradedMod b) {n:ℤ} (h:n=n) (x:M.comp n) :
   aI M h x=x:=rfl
lemma aH {b:ℕ} (M:GradedMod b) {n₁ n₂ n₃:ℤ} (h₁:n₁=n₂) (h₂:n₂=n₃)
   (x:M.comp n₁):aI M h₂ (aI M h₁ x)=aI M (h₁.trans h₂) x:=by
 subst h₁; subst h₂; rfl
lemma ed {b:ℕ} (M:GradedMod b) (k:Fin (b+1)) {n₁ n₂:ℤ} (h:n₁=n₂)
   (x:M.comp n₁) :
   M.mulZ k n₂ (aI M h x)=aI M (congrArg (·+1) h) (M.mulZ k n₁ x):=by
 subst h; rfl
structure GradedHom {b:ℕ} (M N:GradedMod b) where
 toFun:∀n:ℤ,M.comp n →ₗ[ℂ] N.comp n
 comm_mulZ:∀(k:Fin (b+1)) (n:ℤ) (x:M.comp n),
   toFun (n+1) (M.mulZ k n x)=N.mulZ k n (toFun n x)
namespace GradedHom
def id {b:ℕ} (M:GradedMod b):GradedHom M M where
 toFun _:=LinearMap.id
 comm_mulZ _ _ _:=rfl
def comp {b:ℕ} {M N P:GradedMod b} (g:GradedHom N P) (f:GradedHom M N) :
   GradedHom M P where
 toFun n:=(g.toFun n).comp (f.toFun n)
 comm_mulZ k n x:=by
   simp only [LinearMap.comp_apply,f.comm_mulZ,g.comm_mulZ]
def zero {b:ℕ} (M N:GradedMod b):GradedHom M N where
 toFun _:=0
 comm_mulZ _ _ _:=by simp
end GradedHom
end GradedModules
section Localization
def aX {b:ℕ} (M:GradedMod b) :
   ∀(l:List (Fin (b+1))) (n:ℤ),M.comp n →ₗ[ℂ] M.comp (n+l.length)
|[],n=>aI M (by simp)
|k::l,n=>
   (aI M (by simp; omega)).comp ((M.mulZ k (n+l.length)).comp (aX M l n))
lemma cX {b:ℕ} (M:GradedMod b) (l:List (Fin (b+1)))
   {n₁ n₂:ℤ} (h:n₁=n₂) (x:M.comp n₁) :
   aX M l n₂ (aI M h x)=aI M (by omega) (aX M l n₁ x):=by
 subst h; rfl
lemma dE {b:ℕ} (M:GradedMod b) (l₁ l₂:List (Fin (b+1))) (n:ℤ)
   (x:M.comp n) :
   aX M (l₁++l₂) n x =
     aI M (by simp; omega) (aX M l₁ (n+l₂.length) (aX M l₂ n x)):=by
 induction l₁ with
|nil=>
   simp [aX,aH,eD]
|cons k l₁ ih=>
   simp only [List.cons_append,aX,LinearMap.comp_apply,ih,ed,aH]
lemma bL {b:ℕ} (M:GradedMod b) {l₁ l₂:List (Fin (b+1))} (h:l₁=l₂)
   (n:ℤ) (x:M.comp n) :
   aX M l₁ n x=aI M (by rw [h]) (aX M l₂ n x):=by
 subst h; rfl
def bm {b:ℕ} (I:Fs (Fin (b+1))):List (Fin (b+1)):=
 I.sort (·≤·)
lemma cv {b:ℕ} (I:Fs (Fin (b+1))):(bm I).length=I.card:=
 Finset.length_sort _
def aA {α:Type*}:ℕ->List α->List α
|0,_=>[]
|t+1,l=>l++aA t l
lemma cl {α:Type*} (t:ℕ) (l:List α) :
   (aA t l).length=t*l.length:=by
 induction t with
|zero=>simp [aA]
|succ t ih=>simp [aA,ih,add_mul,add_comm]
lemma eR {α:Type*} (t₁ t₂:ℕ) (l:List α) :
   aA (t₁+t₂) l=aA t₁ l++aA t₂ l:=by
 induction t₁ with
|zero=>simp [aA]
|succ t₁ ih=>
   rw [Nat.succ_add]
   simp [aA,ih,List.append_assoc]
def aY {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) {t₁ N:ℕ} (h:t₁≤N) :
   M.comp ((t₁:ℤ)*I.card) →ₗ[ℂ] M.comp ((N:ℤ)*I.card):=
 (aI M (by
   rw [cl,cv]
   have fx:t₁*I.card+(N-t₁)*I.card=N*I.card:=by
     rw [← add_mul,Nat.add_sub_of_le h]
   exact_mod_cast fx)).comp (aX M (aA (N-t₁) (bm I)) ((t₁:ℤ)*I.card))
lemma cM {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) (t:ℕ)
   (x:M.comp ((t:ℤ)*I.card)) :
   aY M I (le_refl t) x=x:=by
 dsimp [aY]
 have dJ:t-t=0:=Nat.sub_self t
 have mb:aA (t-t) (bm I)=[]:=by rw [dJ]; rfl
 rw [bL M mb,aX,aH,aH,ec]
lemma ax {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   {t₁ t₂ t₃:ℕ} (h₁:t₁≤t₂) (h₂:t₂≤t₃) (x:M.comp ((t₁:ℤ)*I.card)) :
   aY M I h₂ (aY M I h₁ x)=aY M I (le_trans h₁ h₂) x:=by
 simp only [aY,LinearMap.comp_apply,cX,aH]
 have kB:aA (t₃-t₂) (bm I)++aA (t₂-t₁) (bm I) =
     aA (t₃-t₁) (bm I):=by
   rw [← eR]; congr 1; omega
 have mx:=dE M (aA (t₃-t₂) (bm I))
   (aA (t₂-t₁) (bm I)) ((t₁:ℤ)*I.card) x
 have heq:=bL M kB ((t₁:ℤ)*I.card) x
 have mf:(t₁:ℤ)*I.card+(aA (t₃-t₂) (bm I)++aA (t₂-t₁) (bm I)).length =
     (t₃:ℤ)*I.card:=by
   rw [kB,cl,cv]
   have fx:t₁*I.card+(t₃-t₁)*I.card=t₃*I.card:=by
     rw [← add_mul,Nat.add_sub_of_le (le_trans h₁ h₂)]
   exact_mod_cast fx
 calc
   _=aI M mf (aX M (aA (t₃-t₂) (bm I) ++
         aA (t₂-t₁) (bm I)) ((t₁:ℤ)*I.card) x):=by
     rw [mx,aH]
   _=_:=by
     rw [heq,aH]
abbrev dQ {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))):=
 Σ t:ℕ,M.comp ((t:ℤ)*I.card)
def jm {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (a c:dQ M I):Prop:=
 ∃N:ℕ,∃h₁:a.1≤N,∃h₂:c.1≤N,aY M I h₁ a.2=aY M I h₂ c.2
def cY {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))):Setoid (dQ M I) where
 r:=jm M I
 iseqv:=
   { refl:=fun a=>⟨a.1,le_rfl,le_rfl,rfl⟩
     symm:=fun ⟨N,h₁,h₂,heq⟩=>⟨N,h₂,h₁,heq.symm⟩
     trans:=fun {a c e} ⟨N₁,h₁,h₂,heq₁⟩ ⟨N₂,h₃,h₄,heq₂⟩=>by
       refine ⟨max N₁ N₂,le_trans h₁ (le_max_left _ _),le_trans h₄ (le_max_right _ _),?_⟩
       rw [← ax M I h₁ (le_max_left N₁ N₂),heq₁,
           ax M I h₂ (le_max_left N₁ N₂),
          ←ax M I h₃ (le_max_right N₁ N₂),heq₂,
           ax M I h₄ (le_max_right N₁ N₂)] }
def fh {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))):Type:=
 Quotient (cY M I)
def as {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):fh M I:=
 Quotient.mk (cY M I) ⟨t,x⟩
lemma aZ {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   {t₁ t₂:ℕ} {x₁:M.comp ((t₁:ℤ)*I.card)} {x₂:M.comp ((t₂:ℤ)*I.card)} :
   as M I t₁ x₁=as M I t₂ x₂ ↔
     ∃N:ℕ,∃h₁:t₁≤N,∃h₂:t₂≤N,aY M I h₁ x₁=aY M I h₂ x₂:=
 Quotient.eq (r:=cY M I)
lemma aQ {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   {t N:ℕ} (h:t≤N) (x:M.comp ((t:ℤ)*I.card)) :
   as M I N (aY M I h x)=as M I t x:=by
 rw [aZ]
 exact ⟨N,le_rfl,h,cM M I N _⟩
instance instZeroLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Zero (fh M I):=⟨as M I 0 0⟩
instance instAddLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Add (fh M I):=
 ⟨Quotient.lift₂
   (fun a c:dQ M I=>
     as M I (max a.1 c.1) (aY M I (le_max_left _ _) a.2+aY M I (le_max_right _ _) c.2))
   (fun a₁ c₁ a₂ c₂ ⟨N₁,ha₁,ha₂,hha⟩ ⟨N₂,hc₁,hc₂,hhc⟩=>by
     rw [aZ]
     refine ⟨max N₁ N₂,max_le (le_trans ha₁ (le_max_left _ _)) (le_trans hc₁ (le_max_right _ _)),
       max_le (le_trans ha₂ (le_max_left _ _)) (le_trans hc₂ (le_max_right _ _)),?_⟩
     simp only [map_add,ax]
     rw [← ax M I ha₁ (le_max_left N₁ N₂),hha,ax,
        ←ax M I hc₁ (le_max_right N₁ N₂),hhc,ax])⟩
instance instNegLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Neg (fh M I):=
 ⟨Quotient.lift (fun a:dQ M I=>as M I a.1 (-a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [aZ]
     exact ⟨N,h₁,h₂,by simp only [map_neg,hh]⟩)⟩
instance instSMulLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   SMul ℂ (fh M I):=
 ⟨fun c=>Quotient.lift (fun a:dQ M I=>as M I a.1 (c•a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [aZ]
     exact ⟨N,h₁,h₂,by simp only [map_smul,hh]⟩)⟩
lemma aG {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (t:ℕ) (x y:M.comp ((t:ℤ)*I.card)) :
   as M I t x+as M I t y=as M I t (x+y):=by
 change as M I (max t t) _=as M I t (x+y)
 rw [aZ]
 refine ⟨t,max_le le_rfl le_rfl,le_rfl,?_⟩
 simp [map_add,ax,cM]
lemma dF {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) (t:ℕ) :
   as M I t 0=(0:fh M I):=by
 change as M I t 0=as M I 0 0
 rw [aZ]
 exact ⟨t,le_rfl,Nat.zero_le t,by simp⟩
lemma ge {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)) :
   -(as M I t x)=as M I t (-x):=rfl
lemma fu {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (c:ℂ) (t:ℕ) (x:M.comp ((t:ℤ)*I.card)) :
   c•(as M I t x)=as M I t (c•x):=rfl
instance instAddCommGroupLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   AddCommGroup (fh M I) where
 add_assoc x y z:=by
   induction x using Quotient.inductionOn' with|h a=>
   induction y using Quotient.inductionOn' with|h c=>
   induction z using Quotient.inductionOn' with|h e=>
   let N:=max (max a.1 c.1) e.1
   have ha:a.1≤N:=le_trans (le_max_left _ _) (le_max_left _ _)
   have hc:c.1≤N:=le_trans (le_max_right _ _) (le_max_left _ _)
   have he:e.1≤N:=le_max_right _ _
   change as M I a.1 a.2+as M I c.1 c.2+as M I e.1 e.2 =
     as M I a.1 a.2+(as M I c.1 c.2+as M I e.1 e.2)
   rw [← aQ M I ha,← aQ M I hc,← aQ M I he]
   simp only [aG,add_assoc]
 zero_add x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I 0 0+as M I a.1 a.2=as M I a.1 a.2
   rw [← aQ M I (Nat.zero_le a.1),map_zero,aG,zero_add]
 add_zero x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 a.2+as M I 0 0=as M I a.1 a.2
   rw [← aQ M I (Nat.zero_le a.1),map_zero,aG,add_zero]
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 neg_add_cancel x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change -(as M I a.1 a.2)+as M I a.1 a.2=0
   rw [ge,aG,neg_add_cancel,dF]
 add_comm x y:=by
   induction x using Quotient.inductionOn' with|h a=>
   induction y using Quotient.inductionOn' with|h c=>
   change as M I a.1 a.2+as M I c.1 c.2=as M I c.1 c.2+as M I a.1 a.2
   rw [← aQ M I (le_max_left a.1 c.1),← aQ M I (le_max_right a.1 c.1)]
   simp only [aG,add_comm]
instance instModuleLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Module ℂ (fh M I) where
 one_smul x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((1:ℂ)•a.2)=as M I a.1 a.2; rw [one_smul]
 mul_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((c₁*c₂)•a.2)=as M I a.1 (c₁•(c₂•a.2)); rw [mul_smul]
 smul_zero c:=by
   change as M I 0 (c•(0:M.comp _))=as M I 0 0; rw [smul_zero]
 smul_add c x y:=by
   induction x using Quotient.inductionOn' with|h a=>
   induction y using Quotient.inductionOn' with|h e=>
   change c•(as M I a.1 a.2+as M I e.1 e.2) =
     c•as M I a.1 a.2+c•as M I e.1 e.2
   rw [← aQ M I (le_max_left a.1 e.1),← aQ M I (le_max_right a.1 e.1)]
   simp only [aG,fu,smul_add]
 add_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((c₁+c₂)•a.2)=as M I a.1 (c₁•a.2)+as M I a.1 (c₂•a.2)
   rw [aG,add_smul]
 zero_smul x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((0:ℂ)•a.2)=0
   rw [zero_smul,dF]
end Localization
section StandardBinaryForm
noncomputable def GPolyStd (b:ℕ):Polynomial (MvPolynomial (Fin (b+1)) ℂ):=
 ∑j:Fin (b+1),Polynomial.C (MvPolynomial.X j)*Polynomial.X^j.1
noncomputable def cStd (a b:ℕ) (r:Fin (b*a+1)):MvPolynomial (Fin (b+1)) ℂ:=
 ((GPolyStd b)^a).coeff r.1
lemma bR (b:ℕ) (k:ℕ) :
   (GPolyStd b).coeff k=if hk:k< b+1 then MvPolynomial.X ⟨k,hk⟩ else 0:=by
 dsimp [GPolyStd]
 rw [Polynomial.finsetSum_coeff]
 by_cases hk:k< b+1
 · rw [dif_pos hk,Finset.sum_eq_single (⟨k,hk⟩:Fin (b+1))]
   · simp
   · intro j _ hne
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]
     exact fun h=>hne (Fin.ext h.symm)
   · intro ba; exact absurd (Finset.mem_univ _) ba
 · rw [dif_neg hk]
   refine Finset.sum_eq_zero fun j _=>?_
   rw [Polynomial.coeff_C_mul_X_pow,if_neg]
   omega
lemma bh (a b k:ℕ) (hk:b*a< k) :
   ((GPolyStd b)^a).coeff k=0:=by
 induction a generalizing k with
|zero=>
   rw [pow_zero,Polynomial.coeff_one,if_neg (by omega)]
|succ a ih=>
   have hba:b*(a+1)=b*a+b:=Nat.mul_succ b a
   rw [pow_succ,Polynomial.coeff_mul]
   refine Finset.sum_eq_zero fun x hx=>?_
   have ew:x.1+x.2=k:=by simpa using hx
   by_cases h1:b*a< x.1
   · rw [ih x.1 h1,zero_mul]
   · have h2:b< x.2:=by omega
     rw [bR,dif_neg (by omega),mul_zero]
end StandardBinaryForm
section WronskianMatrix
noncomputable def Wmat (a b:ℕ) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)) :
   MvPolynomial (Fin (b+1)) ℂ:=
 if h:r.1≤ m.1+1∧m.1+1-r.1≤b then
   (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):ℂ)) •
     MvPolynomial.X ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
 else 0
lemma fA {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)->S) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)) :
   MvPolynomial.aeval g (Wmat a b m r) =
     if h:r.1≤ m.1+1∧m.1+1-r.1≤b then
       (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):S)) *
         g ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
     else 0:=by
 dsimp [Wmat]
 split_ifs with h
 · rw [map_smul,MvPolynomial.aeval_X,Algebra.smul_def]
   congr 1
   simp
 · exact map_zero _
lemma bg {S:Type*} [CommRing S]
   (c d:S) (r j k:ℕ) :
   (Polynomial.derivative (Polynomial.C c*Polynomial.X^r) *
     (Polynomial.C d*Polynomial.X^j)).coeff k =
     if r+j=k+1 then (r:S)*c*d else 0:=by
 cases r with
|zero=>
   simp only [pow_zero,mul_one,Polynomial.derivative_C,zero_mul,Polynomial.coeff_zero,
     Nat.cast_zero,zero_mul,ite_self]
|succ r=>
   have mq:Polynomial.derivative (Polynomial.C c*Polynomial.X^(r+1)) =
       Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r:=by
     rw [Polynomial.derivative_C_mul_X_pow,Nat.add_sub_cancel,Polynomial.C_mul]
   rw [mq]
   have dy:Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r *
       (Polynomial.C d*Polynomial.X^j) =
       Polynomial.C (((r+1:ℕ):S)*c*d)*Polynomial.X^(r+j):=by
     rw [Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_mul,pow_add]
     ring
   rw [dy,Polynomial.coeff_C_mul_X_pow]
   have iX:k=r+j↔r+1+j=k+1:=by omega
   by_cases h:r+1+j=k+1
   · rw [if_pos (iX.mpr h),if_pos h]
   · rw [if_neg (fun hk=>h (iX.mp hk)),if_neg h]
theorem bU {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)->S) (f:Fin (b*a+1)->S) :
   let G:Polynomial S:=∑j:Fin (b+1),Polynomial.C (g j)*Polynomial.X^j.1
   let F:Polynomial S:=∑r:Fin (b*a+1),Polynomial.C (f r)*Polynomial.X^r.1
   let W:Polynomial S:=
     Polynomial.C (b:S)*Polynomial.derivative F*G -
       Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G
   (∀m:Fin (b*a+b-1),
     W.coeff m.1=∑r:Fin (b*a+1),MvPolynomial.aeval g (Wmat a b m r)*f r) ∧
   (∀k:ℕ,b*a+b-1≤k->W.coeff k=0):=by
 intro G F W
 have eo:∀k:ℕ,W.coeff k =
     ∑r:Fin (b*a+1),∑j:Fin (b+1),
       if r.1+j.1=k+1 then
         (((b*r.1:ℤ)-((b*a)*j.1:ℤ):S)*g j)*f r
       else 0:=by
   intro k
   have h1:(Polynomial.C (b:S)*Polynomial.derivative F*G).coeff k =
       ∑r:Fin (b*a+1),∑j:Fin (b+1),
         if r.1+j.1=k+1 then (b:S)*((r.1:S)*f r*g j) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,Finset.sum_mul,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun r _=>?_
     rw [Finset.mul_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun j _=>?_
     rw [bg]
     split_ifs <;> simp
   have h2:(Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G).coeff k =
       ∑r:Fin (b*a+1),∑j:Fin (b+1),
         if r.1+j.1=k+1 then ((b*a:ℕ):S)*((j.1:S)*g j*f r) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,Finset.sum_mul,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun r _=>?_
     rw [Finset.mul_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun j _=>?_
     rw [mul_comm (Polynomial.C (f r)*Polynomial.X^r.1),bg]
     have en:j.1+r.1=k+1↔r.1+j.1=k+1:=by omega
     by_cases h:r.1+j.1=k+1
     · rw [if_pos (en.mpr h),if_pos h]
     · rw [if_neg (fun hj=>h (en.mp hj)),if_neg h,mul_zero]
   dsimp [W]
   rw [Polynomial.coeff_sub,h1,h2,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun r _=>?_
   rw [← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   split_ifs with h
   · push_cast; ring
   · simp
 refine ⟨fun m=>?_,fun k hk=>?_⟩
 · rw [eo m.1]
   refine Finset.sum_congr rfl fun r _=>?_
   rw [fA]
   by_cases h:r.1≤ m.1+1∧m.1+1-r.1≤b
   · rw [dif_pos h]
     rw [Finset.sum_eq_single (⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩:Fin (b+1))]
     · rw [if_pos (by dsimp; omega)]
       push_cast [Nat.cast_sub h.1]
       ring
     · intro j _ hne
       rw [if_neg]
       intro heq; apply hne; apply Fin.ext; dsimp; omega
     · intro ba; exact absurd (Finset.mem_univ _) ba
   · rw [dif_neg h,zero_mul]
     refine Finset.sum_eq_zero fun j _=>?_
     rw [if_neg]
     intro heq
     apply h
     exact ⟨by omega,by have:=j.2; omega⟩
 · rw [eo k]
   refine Finset.sum_eq_zero fun r _=>Finset.sum_eq_zero fun j _=>?_
   split_ifs with h
   · have hr:r.1=b*a:=by have:=r.2; have:=j.2; omega
     have hj:j.1=b:=by have:=r.2; have:=j.2; omega
     rw [hr,hj]
     push_cast
     ring
   · rfl
lemma Wmat_mul_cStd (a b:ℕ) (m:Fin (b*a+b-1)) :
   ∑r:Fin (b*a+1),Wmat a b m r*cStd a b r=0:=by
 have hG:(∑j:Fin (b+1),Polynomial.C (MvPolynomial.X j)*Polynomial.X^j.1) =
     GPolyStd b:=rfl
 have hF:(∑r:Fin (b*a+1),Polynomial.C (cStd a b r)*Polynomial.X^r.1) =
     (GPolyStd b)^a:=by
   apply Polynomial.ext
   intro k
   rw [Polynomial.finsetSum_coeff]
   by_cases hk:k< b*a+1
   · rw [Finset.sum_eq_single (⟨k,hk⟩:Fin (b*a+1))]
     · simp [cStd]
     · intro r _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro ba; exact absurd (Finset.mem_univ _) ba
   · rw [bh a b k (by omega)]
     refine Finset.sum_eq_zero fun r _=>?_
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]; omega
 have hwr:=(bU a b
   (fun j:Fin (b+1)=>(MvPolynomial.X j:MvPolynomial (Fin (b+1)) ℂ))
   (cStd a b)).1 m
 have hae:∀r:Fin (b*a+1),
     MvPolynomial.aeval (fun j:Fin (b+1)=>(MvPolynomial.X j:MvPolynomial (Fin (b+1)) ℂ))
       (Wmat a b m r)=Wmat a b m r:=by
   intro r
   have hid:MvPolynomial.aeval (MvPolynomial.X:Fin (b+1)->MvPolynomial (Fin (b+1)) ℂ) =
       AlgHom.id ℂ (MvPolynomial (Fin (b+1)) ℂ):=by
     apply MvPolynomial.algHom_ext; intro j; simp
   exact DFunLike.congr_fun hid (Wmat a b m r)
 simp_rw [hae] at hwr
 rw [← hwr,hG,hF]
 have hW0 :
     Polynomial.C (b:MvPolynomial (Fin (b+1)) ℂ)*Polynomial.derivative ((GPolyStd b)^a) *
       GPolyStd b -
     Polynomial.C ((b*a:ℕ):MvPolynomial (Fin (b+1)) ℂ)*(GPolyStd b)^a *
       Polynomial.derivative (GPolyStd b)=0:=by
   cases a with
  |zero=>simp
  |succ a=>
     rw [Polynomial.derivative_pow]
     simp only [Nat.add_sub_cancel,Nat.cast_mul,Polynomial.C_mul]
     rw [show (GPolyStd b)^(a+1)=(GPolyStd b)^a*GPolyStd b by rw [pow_succ]]
     ring
 rw [hW0,Polynomial.coeff_zero]
end WronskianMatrix
section CharZeroDerivative
lemma ch {κ:Type*} [Field κ] [CharZero κ]
   {F:Polynomial κ} (hF:Polynomial.derivative F=0) :
   F=Polynomial.C (F.coeff 0):=by
 apply Polynomial.ext
 intro n
 cases n with
|zero=>simp
|succ n=>
   rw [Polynomial.coeff_C,if_neg (Nat.succ_ne_zero n)]
   have hc:=congrArg (fun p:Polynomial κ=>p.coeff n) hF
   rw [Polynomial.coeff_zero,Polynomial.coeff_derivative] at hc
   have hne:(n:κ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
   exact (mul_eq_zero.mp hc).resolve_right hne
lemma cz {κ:Type*} [Field κ] {p F:Polynomial κ}
   (hp:0< p.natDegree) (hF:F≠0) :
   ∃r:ℕ,p^r ∣ F∧¬p^(r+1) ∣ F:=by
 classical
 have hex:∃n:ℕ,¬p^(n+1) ∣ F:=by
   refine ⟨F.natDegree,fun kf=>?_⟩
   have hle:=Polynomial.natDegree_le_of_dvd kf hF
   have ob:(p^(F.natDegree+1)).natDegree=(F.natDegree+1)*p.natDegree:=
     Polynomial.natDegree_pow p (F.natDegree+1)
   rw [ob] at hle
   have h1:F.natDegree+1≤(F.natDegree+1)*p.natDegree:=
     Nat.le_mul_of_pos_right _ hp
   omega
 let r:=Nat.find hex
 refine ⟨r,?_,Nat.find_spec hex⟩
 cases hr:r with
|zero=>simp
|succ m=>
   have hlt:m< Nat.find hex:=by omega
   exact not_not.mp (Nat.find_min hex hlt)
theorem eJ {κ:Type*} [Field κ] [CharZero κ]
   (a:ℕ) {F G:Polynomial κ} (hG:G≠0)
   (h:Polynomial.derivative F*G=Polynomial.C (a:κ)*F*Polynomial.derivative G) :
   ∃c:κ,F=Polynomial.C c*G^a:=by
 classical
 induction a generalizing F with
|zero=>
   simp only [Nat.cast_zero,map_zero,zero_mul] at h
   have hF':Polynomial.derivative F=0:=(mul_eq_zero.mp h).resolve_right hG
   refine ⟨F.coeff 0,?_⟩
   rw [pow_zero,mul_one]
   exact ch hF'
|succ a ih=>
   by_cases hF0:F=0
   · exact ⟨0,by rw [hF0,map_zero,zero_mul]⟩
   have mD:G ∣ F:=by
     let D:=EuclideanDomain.gcd F G
     have hDF:D ∣ F:=EuclideanDomain.gcd_dvd_left F G
     have hDG:D ∣ G:=EuclideanDomain.gcd_dvd_right F G
     rcases hDF with ⟨F₀,hF₀⟩
     rcases hDG with ⟨G₀,hG₀⟩
     have hD0:D≠0:=fun h0=>hG (by rw [hG₀,h0,zero_mul])
     have hG₀0:G₀≠0:=fun h0=>hG (by rw [hG₀,h0,mul_zero])
     by_cases hunit:IsUnit G₀
     · rcases hunit.exists_left_inv with ⟨u,hu⟩
       refine ⟨u*F₀,?_⟩
       rw [hF₀,hG₀]
       calc D*F₀=(D*(u*G₀))*F₀:=by rw [hu,mul_one]
         _=D*G₀*(u*F₀):=by ring
     · exfalso
       have hposG₀:0< G₀.degree:=by
         have hnd:0< G₀.natDegree:=by
           by_contra h0
           have h0':G₀.natDegree=0:=by omega
           have hC:=Polynomial.eq_C_of_natDegree_eq_zero h0'
           apply hunit
           rw [hC]
           have hc0:G₀.coeff 0≠0:=by
             intro hz; apply hG₀0; rw [hC,hz,map_zero]
           exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
         rw [Polynomial.degree_eq_natDegree hG₀0]
         exact_mod_cast hnd
       obtain ⟨p,hp_irr,hp_dvd_G₀⟩:=Polynomial.exists_irreducible_of_degree_pos hposG₀
       have gM:Prime p:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
       have jt:0< p.natDegree:=by
         by_contra h0
         have h0':p.natDegree=0:=by omega
         have hC:=Polynomial.eq_C_of_natDegree_eq_zero h0'
         apply hp_irr.not_isUnit
         rw [hC]
         have hc0:p.coeff 0≠0:=fun hz=>hp_irr.ne_zero (by rw [hC,hz,map_zero])
         exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
       have hp_not_F₀:¬p ∣ F₀:=by
         intro hpF₀
         have ot:=EuclideanDomain.gcd_eq_gcd_ab F G
         have h1:D*(1:Polynomial κ)=D*(F₀*EuclideanDomain.gcdA F G+G₀*EuclideanDomain.gcdB F G):=by
           calc D*1=D:=mul_one D
             _=F*EuclideanDomain.gcdA F G+G*EuclideanDomain.gcdB F G:=ot
             _=D*(F₀*EuclideanDomain.gcdA F G+G₀*EuclideanDomain.gcdB F G):=by
               rw [hF₀,hG₀]; ring
         have os:F₀*EuclideanDomain.gcdA F G+G₀*EuclideanDomain.gcdB F G=1:=
           (mul_left_cancel₀ hD0 h1).symm
         have hp1:p ∣ 1:=by
           rw [← os]
           exact dvd_add (dvd_mul_of_dvd_left hpF₀ _) (dvd_mul_of_dvd_left hp_dvd_G₀ _)
         exact hp_irr.not_isUnit (isUnit_of_dvd_one hp1)
       obtain ⟨r,⟨F₁,hF₁⟩,hr_max⟩:=cz jt hF0
       obtain ⟨e,⟨G₁,hG₁⟩,he_max⟩:=cz jt hG
       have hp_not_F₁:¬p ∣ F₁:=fun ⟨q,hq⟩=>hr_max ⟨q,by rw [hF₁,hq,pow_succ]; ring⟩
       have hp_not_G₁:¬p ∣ G₁:=fun ⟨q,hq⟩=>he_max ⟨q,by rw [hG₁,hq,pow_succ]; ring⟩
       have hr_lt_e:r< e:=by
         by_contra hge
         have he_le_r:e≤r:=Nat.le_of_not_lt hge
         obtain ⟨d,⟨D₁,hD₁⟩,hd_max⟩:=cz jt hD0
         have hp_not_D₁:¬p ∣ D₁:=fun ⟨q,hq⟩=>hd_max ⟨q,by rw [hD₁,hq,pow_succ]; ring⟩
         have hr_eq_d:r=d:=by
           have hd_le_r:d≤r:=by
             by_contra hlt
             have hr1:r+1≤d:=by omega
             apply hr_max
             exact dvd_trans (pow_dvd_pow p hr1) (dvd_trans ⟨D₁,hD₁⟩ ⟨F₀,hF₀⟩)
           have hr_le_d:r≤d:=by
             by_contra hlt
             have hd1:d+1≤r:=by omega
             have kf:p^(d+1) ∣ D*F₀:=by
               rw [← hF₀]; exact dvd_trans (pow_dvd_pow p hd1) ⟨F₁,hF₁⟩
             rw [hD₁,pow_succ,mul_assoc] at kf
             have kf':p ∣ D₁*F₀:=by
               rcases kf with ⟨q,hq⟩
               refine ⟨q,mul_left_cancel₀ (pow_ne_zero d hp_irr.ne_zero) ?_⟩
               calc p^d*(D₁*F₀)=p^d*p*q:=hq
                 _=p^d*(p*q):=by ring
             rcases gM.dvd_or_dvd kf' with h1|h2
             · exact hp_not_D₁ h1
             · exact hp_not_F₀ h2
           omega
         have kh:p^(d+1) ∣ G:=by
           rw [hG₀,hD₁,pow_succ]
           rcases hp_dvd_G₀ with ⟨q,hq⟩
           refine ⟨D₁*q,?_⟩
           rw [hq]; ring
         have hd1_le_e:d+1≤e:=by
           by_contra hlt
           have he1:e+1≤d+1:=by omega
           exact he_max (dvd_trans (pow_dvd_pow p he1) kh)
         omega
       have he_pos:1≤e:=by omega
       have gT:∀(n:ℕ) (Q:Polynomial κ),
           Polynomial.derivative (p^n*Q) =
             Polynomial.C (n:κ)*p^(n-1)*Polynomial.derivative p*Q +
             p^n*Polynomial.derivative Q:=by
         intro n Q
         rw [Polynomial.derivative_mul,Polynomial.derivative_pow]
       have kt :
           p^(r+e-1)*(p*(Polynomial.derivative F₁*G₁ -
             Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)) =
           p^(r+e-1)*(Polynomial.C (((a+1)*e-r:ℕ):κ) *
             Polynomial.derivative p*F₁*G₁):=by
         have jU:((((a+1)*e-r:ℕ):κ)) =
             ((a+1:ℕ):κ)*(e:κ)-(r:κ):=by
           have hle:r≤(a+1)*e:=by
             have:e≤(a+1)*e:=Nat.le_mul_of_pos_left e (Nat.succ_pos a)
             omega
           rw [Nat.cast_sub hle,Nat.cast_mul]
         rw [jU,map_sub,map_mul]
         have hL:Polynomial.derivative F*G =
             p^(r+e-1)*(Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁ +
               p*(Polynomial.derivative F₁*G₁)):=by
           rw [hF₁,hG₁,gT r F₁]
           cases r with
          |zero=>
             have heq:(0+e-1)+1=e:=by omega
             simp only [Nat.cast_zero,map_zero,zero_mul,zero_add,pow_zero,one_mul]
             have heq':e=(e-1)+1:=by omega
             conv_lhs=>rw [heq']
             rw [pow_succ]; ring
          |succ r'=>
             have h1:(r'+1-1)+e=(r'+1)+e-1:=by omega
             have h2:(r'+1)+e=((r'+1)+e-1)+1:=by omega
             set K:ℕ:=(r'+1)+e-1
             calc (Polynomial.C ((r'+1:ℕ):κ)*p^(r'+1-1)*Polynomial.derivative p*F₁ +
                   p^(r'+1)*Polynomial.derivative F₁)*(p^e*G₁)
                =p^((r'+1-1)+e)*(Polynomial.C ((r'+1:ℕ):κ)*Polynomial.derivative p*F₁*G₁) +
                   p^((r'+1)+e)*(Polynomial.derivative F₁*G₁):=by
                     rw [pow_add,pow_add]; ring
               _=p^K*(Polynomial.C ((r'+1:ℕ):κ)*Polynomial.derivative p*F₁*G₁ +
                   p*(Polynomial.derivative F₁*G₁)):=by
                     rw [h1,h2,pow_succ]; ring
         have hR:Polynomial.C ((a+1:ℕ):κ)*F*Polynomial.derivative G =
             p^(r+e-1)*(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ) *
               Polynomial.derivative p*F₁*G₁ +
               p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)):=by
           rw [hF₁,hG₁,gT e G₁]
           have h1:r+(e-1)=r+e-1:=by omega
           have h2:r+e=(r+e-1)+1:=by omega
           set K:ℕ:=r+e-1
           calc Polynomial.C ((a+1:ℕ):κ)*(p^r*F₁) *
                 (Polynomial.C (e:κ)*p^(e-1)*Polynomial.derivative p*G₁ +
                   p^e*Polynomial.derivative G₁)
              =p^(r+(e-1))*(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ) *
                   Polynomial.derivative p*F₁*G₁) +
                 p^(r+e)*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁):=by
                   rw [pow_add,pow_add]; ring
             _=p^K*(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ) *
                   Polynomial.derivative p*F₁*G₁ +
                 p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)):=by
                   rw [h1,h2,pow_succ]; ring
         rw [hL,hR] at h
         have nA:=mul_left_cancel₀ (pow_ne_zero (r+e-1) hp_irr.ne_zero) h
         congr 1
         calc p*(Polynomial.derivative F₁*G₁ -
               Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)
            =(Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁ +
                 p*(Polynomial.derivative F₁*G₁)) -
               Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁ -
               p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁):=by ring
           _=(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ) *
                 Polynomial.derivative p*F₁*G₁ +
               p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)) -
               Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁ -
               p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁):=by rw [nA]
           _=(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ)-Polynomial.C (r:κ)) *
               Polynomial.derivative p*F₁*G₁:=by ring
       have mu:=mul_left_cancel₀ (pow_ne_zero (r+e-1) hp_irr.ne_zero) kt
       have js:p ∣ Polynomial.C (((a+1)*e-r:ℕ):κ) *
           Polynomial.derivative p*F₁*G₁:=
         ⟨Polynomial.derivative F₁*G₁-Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁,
           mu.symm⟩
       have jq:0<(a+1)*e-r:=by
         have:e≤(a+1)*e:=Nat.le_mul_of_pos_left e (Nat.succ_pos a)
         omega
       have ki:(((a+1)*e-r:ℕ):κ)≠0:=
         Nat.cast_ne_zero.mpr (Nat.ne_of_gt jq)
       have iP:p ∣ Polynomial.derivative p*F₁*G₁:=by
         rcases js with ⟨q,hq⟩
         refine ⟨Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)*q,?_⟩
         have h1:Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹) *
             Polynomial.C (((a+1)*e-r:ℕ):κ)=1:=by
           rw [← map_mul,inv_mul_cancel₀ ki,map_one]
         calc Polynomial.derivative p*F₁*G₁
            =(Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹) *
                 Polynomial.C (((a+1)*e-r:ℕ):κ)) *
               (Polynomial.derivative p*F₁*G₁):=by rw [h1,one_mul]
           _=Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹) *
               (Polynomial.C (((a+1)*e-r:ℕ):κ)*Polynomial.derivative p*F₁*G₁):=by ring
           _=Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)*(p*q):=by rw [hq]
           _=p*(Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)*q):=by ring
       rcases gM.dvd_or_dvd iP with h1|hpG₁
       · rcases gM.dvd_or_dvd h1 with hp_der|hpF₁
         · have ls:Polynomial.derivative p≠0:=by
             intro h0
             have hC:=ch h0
             have:p.natDegree=0:=by rw [hC,Polynomial.natDegree_C]
             omega
           have hle:=Polynomial.natDegree_le_of_dvd hp_der ls
           have hlt:(Polynomial.derivative p).natDegree< p.natDegree:=by
             have h1:=Polynomial.natDegree_derivative_le p
             omega
           omega
         · exact hp_not_F₁ hpF₁
       · exact hp_not_G₁ hpG₁
   rcases mD with ⟨Q,hQ⟩
   have nH:Polynomial.derivative Q*G=Polynomial.C (a:κ)*Q*Polynomial.derivative G:=by
     rw [hQ,Polynomial.derivative_mul] at h
     have h1:G*(Polynomial.derivative Q*G) =
         G*(Polynomial.C (a:κ)*Q*Polynomial.derivative G):=by
       have gX:Polynomial.C ((a+1:ℕ):κ)=Polynomial.C (a:κ)+1:=by
         push_cast; rw [map_add,map_one]
       rw [gX] at h
       calc G*(Polynomial.derivative Q*G)
          =(Polynomial.derivative G*Q+G*Polynomial.derivative Q)*G -
             Polynomial.derivative G*Q*G:=by ring
         _=(Polynomial.C (a:κ)+1)*(G*Q)*Polynomial.derivative G -
             Polynomial.derivative G*Q*G:=by rw [h]
         _=G*(Polynomial.C (a:κ)*Q*Polynomial.derivative G):=by ring
     exact mul_left_cancel₀ hG h1
   obtain ⟨c,hc⟩:=ih nH
   refine ⟨c,?_⟩
   rw [hQ,hc,pow_succ]
   ring
theorem gI {κ:Type*} [Field κ] [Algebra ℂ κ]
   {a b:ℕ} (hb:1≤b) (g:Fin (b+1)->κ) (hg:∃j,g j≠0) :
   let cκ:Fin (b*a+1)->κ:=fun r=>MvPolynomial.aeval g (cStd a b r)
   (∃r₀,cκ r₀≠0) ∧
   (∀f:Fin (b*a+1)->κ,
     (∀m:Fin (b*a+b-1),∑r:Fin (b*a+1),MvPolynomial.aeval g (Wmat a b m r)*f r=0)->
     ∃c:κ,f=c•cκ):=by
 intro cκ
 have:CharZero κ:=charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
 let G:Polynomial κ:=∑j:Fin (b+1),Polynomial.C (g j)*Polynomial.X^j.1
 have le:∀k:ℕ,G.coeff k=if hk:k< b+1 then g ⟨k,hk⟩ else 0:=by
   intro k
   dsimp [G]
   rw [Polynomial.finsetSum_coeff]
   by_cases hk:k< b+1
   · rw [dif_pos hk,Finset.sum_eq_single (⟨k,hk⟩:Fin (b+1))]
     · simp
     · intro j _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro ba; exact absurd (Finset.mem_univ _) ba
   · rw [dif_neg hk]
     refine Finset.sum_eq_zero fun j _=>?_
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]; omega
 have lI:G≠0:=by
   rcases hg with ⟨j,hj⟩
   intro h0
   have hc:=congrArg (fun p:Polynomial κ=>p.coeff j.1) h0
   rw [le,dif_pos j.2,Polynomial.coeff_zero] at hc
   exact hj hc
 have ld:Polynomial.map (MvPolynomial.aeval g).toRingHom (GPolyStd b)=G:=by
   dsimp [GPolyStd,G]
   rw [Polynomial.map_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   simp [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
 have hcκ_eq:∀r:Fin (b*a+1),cκ r=(G^a).coeff r.1:=by
   intro r
   dsimp [cκ,cStd]
   have h1:=congrArg (fun p:Polynomial κ=>p.coeff r.1)
     (congrArg (·^a) ld)
   rw [← Polynomial.map_pow,Polynomial.coeff_map] at h1
   exact h1
 have mF:∀k:ℕ,b*a< k->(G^a).coeff k=0:=by
   intro k hk
   have h1:=congrArg (fun p:Polynomial κ=>p.coeff k)
     (congrArg (·^a) ld)
   rw [← Polynomial.map_pow,Polynomial.coeff_map,bh a b k hk,map_zero] at h1
   exact h1.symm
 refine ⟨?_,?_⟩
 · have mE:G^a≠0:=pow_ne_zero a lI
   by_contra dz
   push Not at dz
   apply mE
   apply Polynomial.ext
   intro k
   rw [Polynomial.coeff_zero]
   by_cases hk:k< b*a+1
   · rw [← hcκ_eq ⟨k,hk⟩]; exact dz ⟨k,hk⟩
   · exact mF k (by omega)
 · intro f hf
   let F:Polynomial κ:=∑r:Fin (b*a+1),Polynomial.C (f r)*Polynomial.X^r.1
   have hW0:Polynomial.C (b:κ)*Polynomial.derivative F*G -
       Polynomial.C ((b*a:ℕ):κ)*F*Polynomial.derivative G=0:=by
     have hwr:=bU a b g f
     apply Polynomial.ext
     intro k
     rw [Polynomial.coeff_zero]
     by_cases hk:k< b*a+b-1
     · rw [hwr.1 ⟨k,hk⟩,hf ⟨k,hk⟩]
     · exact hwr.2 k (by omega)
   have mo:Polynomial.derivative F*G=Polynomial.C (a:κ)*F*Polynomial.derivative G:=by
     have nC:Polynomial.C (b:κ)≠0:=
       Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
     apply mul_left_cancel₀ nC
     have h1:=sub_eq_zero.mp hW0
     simpa only [Nat.cast_mul,Polynomial.C_mul,mul_assoc] using h1
   obtain ⟨c,hc⟩:=eJ a lI mo
   refine ⟨c,?_⟩
   funext r
   have hFc:F.coeff r.1=f r:=by
     dsimp [F]
     rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single r]
     · simp
     · intro r' _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro ba; exact absurd (Finset.mem_univ _) ba
   have ez:=congrArg (fun p:Polynomial κ=>p.coeff r.1) hc
   rw [hFc,Polynomial.coeff_C_mul,← hcκ_eq r] at ez
   exact ez
end CharZeroDerivative
section Dehomogenization
abbrev AffRing (b:ℕ):=MvPolynomial (Fin b) ℂ
end Dehomogenization
section LocalSplitting
structure LocalSplittingData (a b:ℕ) (L:Type*) [CommRing L] [Algebra ℂ L]
   (g:Fin (b+1)->L) where
 φL:(Fin (b*a+b-1)->L) →ₗ[L] (Fin (b*a+1)->L)
 θL:(Fin (b*a+1)->L) →ₗ[L] L
 r₀:Fin (b*a+1)
 fU:IsUnit (MvPolynomial.aeval g (cStd a b r₀))
 eCol:Fin (b-1)⊕Fin (b*a)≃Fin (b*a+b-1)
 M_sub:Matrix (Fin (b*a)) (Fin (b*a)) L
 hM_sub_eq:∀(i j:Fin (b*a)),
   M_sub i j=MvPolynomial.aeval g (Wmat a b (eCol (Sum.inr j)) (r₀.succAbove i))
 hM_unit:IsUnit M_sub.det
 p1:(Fin (b*a+b-1)->L) →ₗ[L] (Fin (b-1)->L)
 i1:(Fin (b-1)->L) →ₗ[L] (Fin (b*a+b-1)->L)
 p0:(Fin (b*a+1)->L) →ₗ[L] L
 i0:L →ₗ[L] (Fin (b*a+1)->L)
 h:(Fin (b*a+1)->L) →ₗ[L] (Fin (b*a+b-1)->L)
 hp0_eq:p0=θL
 hφ_def:∀u r,φL u r=∑m:Fin (b*a+b-1),MvPolynomial.aeval g (Wmat a b m r)*u m
 hθ_def:∀v,θL v=∑r:Fin (b*a+1),MvPolynomial.aeval g (cStd a b r)*v r
 hθ_comp_φ:∀u,θL (φL u)=0
 hφ_comp_i1:∀u,φL (i1 u)=0
 hp1_comp_i1:∀u,p1 (i1 u)=u
 hp0_comp_i0:∀t,p0 (i0 t)=t
 hhomotopy_neg1:∀u,h (φL u)+i1 (p1 u)=u
 hhomotopy_0:∀v,φL (h v)+i0 (p0 v)=v
lemma dp {κ:Type*} [Field κ] {m d:ℕ}
   (M:Matrix (Fin d) (Fin m) κ) (hsurj:Function.Surjective M.mulVec) :
   ∃(k:ℕ) (hk:k+d=m) (e:Fin k⊕Fin d≃Fin m),
     (M.submatrix id (fun j:Fin d=>e (Sum.inr j))).det≠0:=by
 classical
 have mT:Submodule.span κ (Set.range (fun j:Fin m=>fun i:Fin d=>M i j))=⊤:=by
   rw [eq_top_iff]
   intro v _
   obtain ⟨u,hu⟩:=hsurj v
   have hv:v=∑j:Fin m,u j•(fun i:Fin d=>M i j):=by
     funext i
     rw [← congrFun hu i,Matrix.mulVec,dotProduct]
     simp [Finset.sum_apply,mul_comm]
   rw [hv]
   exact Submodule.sum_mem _ fun j _=>
     Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
 let col:Fin m->(Fin d->κ):=fun j i=>M i j
 obtain ⟨bSet,hb_sub,hb_span,hb_li⟩:=exists_linearIndependent κ (Set.range col)
 have mv:⊤≤Submodule.span κ bSet:=by rw [hb_span,mT]
 have gl:bSet.Finite:=Set.Finite.subset (Set.finite_range col) hb_sub
 let jk:Fs (Fin d->κ):=gl.toFinset
 have je:(jk:Set (Fin d->κ))=bSet:=Set.Finite.coe_toFinset gl
 let fH:jk->Fin m:=fun v=>Classical.choose (hb_sub (gl.mem_toFinset.mp v.2))
 have dM:∀v:jk,col (fH v)=v.1:=
   fun v=>Classical.choose_spec (hb_sub (gl.mem_toFinset.mp v.2))
 have kb:Function.Injective fH:=by
   intro v₁ v₂ h
   apply Subtype.ext
   rw [← dM v₁,← dM v₂,h]
 let fY:Fs (Fin m):=Finset.univ.image fH
 let eB:jk≃fY:=Equiv.ofBijective
   (fun v=>⟨fH v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩)
   ⟨fun v₁ v₂ h=>kb (congrArg Subtype.val h),
    fun ⟨j,hj⟩=>by
      obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hj
      exact ⟨v,Subtype.ext hv⟩⟩
 have iT:LinearIndependent κ (fun j:fY=>col j.1):=by
   have dW:(fun j:fY=>col j.1)=(fun v:jk=>v.1)∘eB.symm:=by
     funext j
     have heq:(eB (eB.symm j)).1=j.1:=congrArg Subtype.val (eB.apply_symm_apply j)
     rw [← heq]
     exact dM (eB.symm j)
   rw [dW]
   have hli':LinearIndependent κ (fun v:jk=>v.1):=by
     have:(fun v:jk=>v.1)=Subtype.val∘(Equiv.setCongr je):=rfl
     rw [this]
     exact hb_li.comp _ (Equiv.setCongr je).injective
   exact hli'.comp eB.symm eB.symm.injective
 let ou:Module.Basis fY κ (Fin d->κ):=
   Module.Basis.mk iT
     (by
       have gj:Set.range (fun j:fY=>col j.1)=bSet:=by
         ext w
         constructor
         · rintro ⟨j,rfl⟩
           dsimp only
           have heq:(eB (eB.symm j)).1=j.1:=congrArg Subtype.val (eB.apply_symm_apply j)
           have dj:(eB (eB.symm j)).1=fH (eB.symm j):=rfl
           rw [← heq,dj,dM (eB.symm j)]
           exact gl.mem_toFinset.mp (eB.symm j).2
         · intro hw
           let v:jk:=⟨w,gl.mem_toFinset.mpr hw⟩
           exact ⟨eB v,dM v⟩
       rw [gj]
       exact mv)
 have bz:fY.card=d:=by
   have h1:=Module.finrank_eq_card_basis ou
   rw [Module.finrank_fin_fun] at h1
   simpa [Fintype.card_coe] using h1.symm
 have hle:d≤ m:=by
   rw [← bz]
   calc fY.card≤(Finset.univ:Fs (Fin m)).card:=Finset.card_le_univ _
     _=m:=Fintype.card_fin m
 refine ⟨m-d,Nat.sub_add_cancel hle,?_,?_⟩
 · let eI:Fin d≃fY:=(Fintype.equivFinOfCardEq (by simp [bz])).symm
   let lK:Fs (Fin m):=fYᶜ
   have ms:lK.card=m-d:=by
     have:=Finset.card_compl fY
     rw [Fintype.card_fin,bz] at this
     exact this
   let eC:Fin (m-d)≃lK:=(Fintype.equivFinOfCardEq (by simp [ms])).symm
   refine
     { toFun:=Sum.elim (fun i=>(eC i).1) (fun j=>(eI j).1)
       invFun:=fun x=>
         if hx:x∈fY then Sum.inr (eI.symm ⟨x,hx⟩)
         else Sum.inl (eC.symm ⟨x,Finset.mem_compl.mpr hx⟩)
       left_inv:=fun s=>by
         cases s with
        |inl i=>
           have hni:(eC i).1∉fY:=Finset.mem_compl.mp (eC i).2
           simp [hni]
        |inr j=>
           have hi:(eI j).1∈fY:=(eI j).2
           simp [hi]
       right_inv:=fun x=>by
         by_cases hx:x∈fY
         · simp [hx]
         · simp [hx] }
 · let eI:Fin d≃fY:=(Fintype.equivFinOfCardEq (by simp [bz])).symm
   let B:Matrix (Fin d) (Fin d) κ:=M.submatrix id (fun j:Fin d=>(eI j).1)
   change B.det≠0
   have hli:LinearIndependent κ (fun j:Fin d=>fun i:Fin d=>B i j):=
     iT.comp eI eI.injective
   have kH:B.mulVecLin.ker=⊥:=by
     rw [Submodule.eq_bot_iff]
     intro u hu
     have ew:(∑j:Fin d,u j•(fun i:Fin d=>B i j))=0:=by
       funext i
       have hi:=congrFun hu i
       simpa [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,mul_comm] using hi
     have hz:=Fintype.linearIndependent_iff.mp hli u ew
     funext j; exact hz j
   have hP:Function.Injective B.mulVecLin:=LinearMap.ker_eq_bot.mp kH
   have lQ:Function.Surjective B.mulVecLin:=LinearMap.injective_iff_surjective.mp hP
   let lJ:(Fin d->κ) ≃ₗ[κ] (Fin d->κ):=LinearEquiv.ofBijective B.mulVecLin ⟨hP,lQ⟩
   let C:Matrix (Fin d) (Fin d) κ:=LinearMap.toMatrix' lJ.symm.toLinearMap
   have hBC:B*C=1:=by
     apply Matrix.toLin'.injective
     apply LinearMap.ext; intro u; funext i
     have h:=congrFun (lJ.apply_symm_apply u) i
     simp only [Matrix.toLin'_mul,Matrix.toLin'_one,LinearMap.comp_apply,LinearMap.id_apply,
       C,Matrix.toLin'_toMatrix',LinearEquiv.coe_toLinearMap]
     exact h
   intro hdet0
   have h1:=congrArg Matrix.det hBC
   rw [Matrix.det_mul,hdet0,zero_mul,Matrix.det_one] at h1
   exact zero_ne_one h1
noncomputable def buildLocalSplitting {a b:ℕ} (_ha:1≤a) (hb:2≤b)
   (k:Fin (b+1)) (𝔪:Ideal (AffRing b)) [𝔪.IsMaximal] :
   LocalSplittingData a b (Localization.AtPrime 𝔪)
     (fun j=>algebraMap (AffRing b) (Localization.AtPrime 𝔪)
       (k.insertNth (α:=fun _=>AffRing b) (1:AffRing b) (fun i:Fin b=>MvPolynomial.X i) j)):=by
 classical
 let L:=Localization.AtPrime 𝔪
 let gA:Fin (b+1)->AffRing b:=
   k.insertNth (1:AffRing b) (fun i:Fin b=>MvPolynomial.X i)
 let gL:Fin (b+1)->L:=fun j=>algebraMap (AffRing b) L (gA j)
 let κ:=IsLocalRing.ResidueField L
 let res:L →+* κ:=IsLocalRing.residue L
 letI:Algebra ℂ κ:=RingHom.toAlgebra (res.comp (algebraMap ℂ L))
 let gκ:Fin (b+1)->κ:=fun j=>res (gL j)
 have hgk:gκ k=1:=by
   dsimp [gκ,gL,gA]
   rw [Fin.insertNth_apply_same,map_one,map_one]
 have gZ:∀P:MvPolynomial (Fin (b+1)) ℂ,
     res (MvPolynomial.aeval (R:=ℂ) (S₁:=L) gL P)=MvPolynomial.aeval gκ P:=by
   intro P
   have dW:res.comp (MvPolynomial.aeval (R:=ℂ) (S₁:=L) gL).toRingHom =
       (MvPolynomial.aeval gκ).toRingHom:=by
     apply MvPolynomial.ringHom_ext
     · intro c; simp [RingHom.algebraMap_toAlgebra]
     · intro j; simp [gκ]
   exact DFunLike.congr_fun dW P
 have kH:=gI (a:=a) (b:=b) (by omega) gκ ⟨k,by rw [hgk]; exact one_ne_zero⟩
 let r₀:Fin (b*a+1):=Classical.choose kH.1
 have hr₀_ne:MvPolynomial.aeval gκ (cStd a b r₀)≠0:=Classical.choose_spec kH.1
 have fU:IsUnit (MvPolynomial.aeval gL (cStd a b r₀)):=by
   have lm:res (MvPolynomial.aeval gL (cStd a b r₀))≠0:=by
     rw [gZ]; exact hr₀_ne
   exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp lm
 let cL:Fin (b*a+1)->L:=fun r=>MvPolynomial.aeval gL (cStd a b r)
 let cκ:Fin (b*a+1)->κ:=fun r=>MvPolynomial.aeval gκ (cStd a b r)
 let Mκ:Matrix (Fin (b*a)) (Fin (b*a+b-1)) κ:=
   fun i m=>MvPolynomial.aeval gκ (Wmat a b m (r₀.succAbove i))
 have hMκ_surj:Function.Surjective Mκ.mulVec:=by
   let Wκ:Matrix (Fin (b*a+b-1)) (Fin (b*a+1)) κ:=
     fun m r=>MvPolynomial.aeval gκ (Wmat a b m r)
   have nn:∀v:Fin (b*a+1)->κ,Wκ.mulVec v=0->∃c:κ,v=c•cκ:=
     fun v hv=>kH.2 v (fun m=>congrFun hv m)
   have mA:Function.Injective Mκ.transpose.mulVecLin:=by
     rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
     intro y hy
     let jO:Fin (b*a+1)->κ:=r₀.insertNth (0:κ) y
     have hWy:Wκ.mulVec jO=0:=by
       funext m
       have hm:=congrFun hy m
       simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
         Mκ,Pi.zero_apply] at hm
       change ∑r:Fin (b*a+1),MvPolynomial.aeval gκ (Wmat a b m r)*jO r=0
       rw [Fin.sum_univ_succAbove _ r₀]
       simp only [jO,Fin.insertNth_apply_same,mul_zero,zero_add,
         Fin.insertNth_apply_succAbove]
       exact hm
     obtain ⟨c,hc⟩:=nn jO hWy
     have hc0:c=0:=by
       have h0:=congrFun hc r₀
       simp only [jO,Fin.insertNth_apply_same,Pi.smul_apply,smul_eq_mul] at h0
       exact (mul_eq_zero.mp h0.symm).resolve_right hr₀_ne
     funext i
     have hi:=congrFun hc (r₀.succAbove i)
     simp only [jO,Fin.insertNth_apply_succAbove,hc0,zero_smul,Pi.zero_apply] at hi
     exact hi
   have lV:Mκ.transpose.rank=b*a:=by
     have:=LinearMap.finrank_range_of_inj mA
     simpa [Matrix.rank,Module.finrank_fin_fun] using this
   have iO:Module.finrank κ (LinearMap.range Mκ.mulVecLin)=b*a:=by
     change Mκ.rank=b*a
     rw [← Matrix.rank_transpose,lV]
   have nV:LinearMap.range Mκ.mulVecLin=⊤:=
     Submodule.eq_top_of_finrank_eq (by rw [iO,Module.finrank_fin_fun])
   exact LinearMap.range_eq_top.mp nV
 have jJ:=dp Mκ hMκ_surj
 let lL:ℕ:=Classical.choose jJ
 have iZ:=Classical.choose_spec jJ
 have hkcol:lL+b*a=b*a+b-1:=Classical.choose iZ
 have iY:=Classical.choose_spec iZ
 let lg:Fin lL⊕Fin (b*a)≃Fin (b*a+b-1):=Classical.choose iY
 have hdetκ:(Mκ.submatrix id (fun j:Fin (b*a)=>lg (Sum.inr j))).det≠0:=
   Classical.choose_spec iY
 have no:lL=b-1:=by omega
 let eCol:Fin (b-1)⊕Fin (b*a)≃Fin (b*a+b-1):=
   (Equiv.sumCongr (finCongr no.symm) (Equiv.refl _)).trans lg
 let M_sub:Matrix (Fin (b*a)) (Fin (b*a)) L:=
   fun i j=>MvPolynomial.aeval gL (Wmat a b (eCol (Sum.inr j)) (r₀.succAbove i))
 have hM_unit:IsUnit M_sub.det:=by
   have kA:res M_sub.det≠0:=by
     rw [RingHom.map_det]
     have iR:res.mapMatrix M_sub=Mκ.submatrix id (fun j=>lg (Sum.inr j)):=by
       ext i j
       simp only [M_sub,Mκ,eCol,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr]
       exact gZ _
     rw [iR]
     exact hdetκ
   exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp kA
 let φL:(Fin (b*a+b-1)->L) →ₗ[L] (Fin (b*a+1)->L):=
   (Matrix.of (fun r m=>MvPolynomial.aeval gL (Wmat a b m r))).mulVecLin
 let θL:(Fin (b*a+1)->L) →ₗ[L] L:=
   { toFun:=fun v=>∑r:Fin (b*a+1),cL r*v r
     map_add':=fun v₁ v₂=>by simp [mul_add,Finset.sum_add_distrib]
     map_smul':=fun t v=>by
       simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun r _=>by ring }
 have hθ_comp_φ:∀u,θL (φL u)=0:=by
   intro u
   dsimp [θL,φL,cL]
   simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_eq_zero fun m _=>?_
   have li:=congrArg (MvPolynomial.aeval gL) (Wmat_mul_cStd a b m)
   rw [map_sum,map_zero] at li
   calc ∑r:Fin (b*a+1),MvPolynomial.aeval gL (cStd a b r) *
           (MvPolynomial.aeval gL (Wmat a b m r)*u m)
      =(∑r:Fin (b*a+1),MvPolynomial.aeval gL (Wmat a b m r) *
           MvPolynomial.aeval gL (cStd a b r))*u m:=by
         rw [Finset.sum_mul]
         refine Finset.sum_congr rfl fun r _=>by ring
     _=0*u m:=by rw [← li]; congr 1; refine Finset.sum_congr rfl fun r _=>(map_mul _ _ _).symm
     _=0:=zero_mul _
 let hI:Matrix (Fin (b*a)) (Fin (b-1)) L:=
   fun i j=>MvPolynomial.aeval gL (Wmat a b (eCol (Sum.inl j)) (r₀.succAbove i))
 let gx:Matrix (Fin (b*a)) (Fin (b*a)) L:=M_sub⁻¹
 have ho:M_sub*gx=1:=Matrix.mul_nonsing_inv M_sub hM_unit
 have jC:gx*M_sub=1:=Matrix.nonsing_inv_mul M_sub hM_unit
 let c₀_inv:L:=(fU.unit⁻¹:Lˣ)
 have hc₀_mul:cL r₀*c₀_inv=1:=fU.mul_val_inv
 have hφ_rest:∀u i,φL u (r₀.succAbove i) =
     hI.mulVec (fun j=>u (eCol (Sum.inl j))) i +
     M_sub.mulVec (fun j=>u (eCol (Sum.inr j))) i:=by
   intro u i
   change ∑m:Fin (b*a+b-1),MvPolynomial.aeval gL (Wmat a b m (r₀.succAbove i))*u m=_
   rw [← Equiv.sum_comp eCol,Fintype.sum_sum_type]
   rfl
 have hzero_of_rest_and_θ:∀w:Fin (b*a+1)->L,
     θL w=0->(∀i:Fin (b*a),w (r₀.succAbove i)=0)->w=0:=by
   intro w hθw gw
   funext r
   refine Fin.succAboveCases r₀ ?_ ?_ r
   · have h1:=hθw
     dsimp [θL] at h1
     rw [Fin.sum_univ_succAbove _ r₀] at h1
     have iK:(∑i:Fin (b*a),cL (r₀.succAbove i)*w (r₀.succAbove i))=0:=
       Finset.sum_eq_zero fun i _=>by rw [gw i,mul_zero]
     rw [iK,add_zero] at h1
     calc w r₀=1*w r₀:=(one_mul _).symm
       _=(c₀_inv*cL r₀)*w r₀:=by rw [mul_comm c₀_inv,hc₀_mul]
       _=c₀_inv*(cL r₀*w r₀):=by ring
       _=0:=by rw [h1,mul_zero]
   · exact gw
 let ca:(Fin (b-1)->L)->(Fin (b*a)->L)->(Fin (b*a+b-1)->L):=
   fun uL uR m=>Sum.elim uL uR (eCol.symm m)
 let p1:(Fin (b*a+b-1)->L) →ₗ[L] (Fin (b-1)->L):=
   { toFun:=fun u j=>u (eCol (Sum.inl j))
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 let i1:(Fin (b-1)->L) →ₗ[L] (Fin (b*a+b-1)->L):=
   { toFun:=fun u=>ca u (-(gx.mulVec (hI.mulVec u)))
     map_add':=fun u₁ u₂=>by
       funext m; dsimp [ca]
       cases eCol.symm m with
      |inl j=>rfl
      |inr j=>
         simp only [Sum.elim_inr,Matrix.mulVec_add,Pi.neg_apply,Pi.add_apply]
         ring
     map_smul':=fun t u=>by
       funext m; dsimp [ca]
       cases eCol.symm m with
      |inl j=>rfl
      |inr j=>
         simp only [Sum.elim_inr,Matrix.mulVec_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
         ring }
 let i0:L →ₗ[L] (Fin (b*a+1)->L):=
   { toFun:=fun t=>(t*c₀_inv)•Pi.single r₀ (1:L)
     map_add':=fun t₁ t₂=>by simp [add_mul,add_smul]
     map_smul':=fun s t=>by simp [mul_assoc,mul_smul] }
 let h:(Fin (b*a+1)->L) →ₗ[L] (Fin (b*a+b-1)->L):=
   { toFun:=fun v=>ca 0 (gx.mulVec (fun i=>(v-i0 (θL v)) (r₀.succAbove i)))
     map_add':=fun v₁ v₂=>by
       funext m; dsimp [ca]
       cases eCol.symm m with
      |inl j=>simp
      |inr j=>
         simp only [Sum.elim_inr]
         have dJ:(fun i=>v₁ (r₀.succAbove i)+v₂ (r₀.succAbove i) -
               i0 (θL (v₁+v₂)) (r₀.succAbove i)) =
             (fun i=>v₁ (r₀.succAbove i)-i0 (θL v₁) (r₀.succAbove i)) +
             (fun i=>v₂ (r₀.succAbove i)-i0 (θL v₂) (r₀.succAbove i)):=by
           funext i; simp only [map_add,Pi.add_apply]; ring
         rw [dJ,Matrix.mulVec_add]; rfl
     map_smul':=fun t v=>by
       funext m; dsimp [ca]
       cases eCol.symm m with
      |inl j=>simp
      |inr j=>
         simp only [Sum.elim_inr]
         have dJ:(fun i=>t*v (r₀.succAbove i)-i0 (θL (t•v)) (r₀.succAbove i)) =
             t•(fun i=>v (r₀.succAbove i)-i0 (θL v) (r₀.succAbove i)):=by
           funext i
           rw [map_smul,map_smul]
           simp only [Pi.smul_apply,smul_eq_mul]
           ring
         rw [dJ,Matrix.mulVec_smul]; rfl }
 have hp0_comp_i0:∀t,θL (i0 t)=t:=by
   intro t
   dsimp [θL,i0]
   rw [Finset.sum_eq_single r₀]
   · simp only [Pi.single_eq_same]
     calc cL r₀*(t*c₀_inv*1)=t*(cL r₀*c₀_inv):=by ring
       _=t:=by rw [hc₀_mul,mul_one]
   · intro r _ hr; simp [Pi.single_eq_of_ne hr]
   · intro ba; exact absurd (Finset.mem_univ _) ba
 refine
   { φL:=φL
     θL:=θL
     r₀:=r₀
     fU:=fU
     eCol:=eCol
     M_sub:=M_sub
     hM_sub_eq:=fun _ _=>rfl
     hM_unit:=hM_unit
     p1:=p1
     i1:=i1
     p0:=θL
     i0:=i0
     h:=h
     hp0_eq:=rfl
     hφ_def:=fun _ _=>rfl
     hθ_def:=fun _=>rfl
     hθ_comp_φ:=hθ_comp_φ
     hφ_comp_i1:=fun u=>by
       apply hzero_of_rest_and_θ _ (hθ_comp_φ _)
       intro i
       rw [hφ_rest]
       have nJ:(fun j=>i1 u (eCol (Sum.inl j)))=u:=by
         funext j; simp [i1,ca]
       have nG:(fun j=>i1 u (eCol (Sum.inr j)))=-(gx.mulVec (hI.mulVec u)):=by
         funext j; simp [i1,ca]
       rw [nJ,nG,Matrix.mulVec_neg,Matrix.mulVec_mulVec,ho,Matrix.one_mulVec]
       simp
     hp1_comp_i1:=fun u=>by funext j; simp [p1,i1,ca]
     hp0_comp_i0:=hp0_comp_i0
     hhomotopy_neg1:=fun u=>by
       funext m
       have kz:(fun i=>(φL u-i0 (θL (φL u))) (r₀.succAbove i)) =
           hI.mulVec (fun j=>u (eCol (Sum.inl j))) +
           M_sub.mulVec (fun j=>u (eCol (Sum.inr j))):=by
         funext i
         rw [hθ_comp_φ,map_zero,sub_zero,hφ_rest]
         rfl
       have dy:gx.mulVec (fun i=>(φL u-i0 (θL (φL u))) (r₀.succAbove i)) =
           gx.mulVec (hI.mulVec (fun j=>u (eCol (Sum.inl j)))) +
           (fun j=>u (eCol (Sum.inr j))):=by
         rw [kz,Matrix.mulVec_add]
         congr 1
         rw [Matrix.mulVec_mulVec,jC,Matrix.one_mulVec]
       simp only [Pi.add_apply,h,i1,p1,LinearMap.coe_mk,AddHom.coe_mk,ca,dy]
       cases he:eCol.symm m with
      |inl j=>
         have hm:m=eCol (Sum.inl j):=(Equiv.symm_apply_eq eCol).mp he
         subst hm; simp
      |inr j=>
         have hm:m=eCol (Sum.inr j):=(Equiv.symm_apply_eq eCol).mp he
         subst hm; simp
     hhomotopy_0:=fun v=>by
       have ny:φL (h v)-(v-i0 (θL v))=0:=by
         apply hzero_of_rest_and_θ
         · rw [map_sub,map_sub,hθ_comp_φ,hp0_comp_i0]; ring
         · intro i
           rw [Pi.sub_apply,hφ_rest]
           have hL0:(fun j=>h v (eCol (Sum.inl j)))=0:=by
             funext j; simp [h,ca]
           have hR:(fun j=>h v (eCol (Sum.inr j))) =
               gx.mulVec (fun i'=>(v-i0 (θL v)) (r₀.succAbove i')):=by
             funext j; simp [h,ca]
           rw [hL0,Matrix.mulVec_zero,hR,Matrix.mulVec_mulVec,ho,Matrix.one_mulVec]
           simp
       have:=sub_eq_zero.mp ny
       rw [this]; abel }
end LocalSplitting
section LocalQisAndHomotopyTransfer
structure SplitModelData (L:Type*) [CommRing L] [Algebra ℂ L]
   (E V E' V':Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   (φ:Matrix V E L) where
 pE:Matrix E' E L
 iE:Matrix E E' L
 pV:Matrix V' V L
 iV:Matrix V V' L
 H:Matrix E V L
 hp:pV*φ=0
 hi:φ*iE=0
 hpiE:pE*iE=1
 hpiV:pV*iV=1
 hHE:H*φ+iE*pE=1
 hHV:φ*H+iV*pV=1
namespace SplitModelData
variable {L:Type*} [CommRing L] [Algebra ℂ L]
 {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
 [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
 {φ:Matrix V E L} (S:SplitModelData L E V E' V' φ)
noncomputable def ofLocalSplitting {a b:ℕ} {g:Fin (b+1)->L}
   (D:LocalSplittingData a b L g) :
   SplitModelData L (Fin (b*a+b-1)) (Fin (b*a+1)) (Fin (b-1)) Unit
     (fun r m=>MvPolynomial.aeval g (Wmat a b m r)) where
 pE:=LinearMap.toMatrix' D.p1
 iE:=LinearMap.toMatrix' D.i1
 pV:=fun _ r=>D.p0 (Pi.single r 1)
 iV:=fun r _=>D.i0 1 r
 H:=LinearMap.toMatrix' D.h
 hp:=by
   ext _ m
   change ∑r:Fin (b*a+1),D.p0 (Pi.single r 1)*MvPolynomial.aeval g (Wmat a b m r)=0
   have hφ:D.φL (Pi.single m 1)=fun r=>MvPolynomial.aeval g (Wmat a b m r):=by
     funext r; rw [D.hφ_def,Finset.sum_eq_single m]
     · simp
     · intro m' _ hne; simp [Pi.single_eq_of_ne hne]
     · intro h; exact absurd (Finset.mem_univ m) h
   have h0:=D.hθ_comp_φ (Pi.single m 1)
   rw [← D.hp0_eq,hφ] at h0
   have ew:(fun r=>MvPolynomial.aeval g (Wmat a b m r)) =
       ∑r:Fin (b*a+1),MvPolynomial.aeval g (Wmat a b m r)•Pi.single r (1:L):=by
     funext r; rw [Finset.sum_apply,Finset.sum_eq_single r]
     · simp
     · intro r' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h; exact absurd (Finset.mem_univ r) h
   rw [ew,map_sum] at h0
   simpa [map_smul,smul_eq_mul,mul_comm] using h0
 hi:=by
   ext r j
   change ∑m:Fin (b*a+b-1),
     MvPolynomial.aeval g (Wmat a b m r)*D.i1 (Pi.single j 1) m=0
   rw [← D.hφ_def]
   exact congrFun (D.hφ_comp_i1 (Pi.single j 1)) r
 hpiE:=by
   rw [← LinearMap.toMatrix'_comp]
   have dW:D.p1.comp D.i1=LinearMap.id:=LinearMap.ext D.hp1_comp_i1
   rw [dW,LinearMap.toMatrix'_id]
 hpiV:=by
   ext _ _
   change ∑r:Fin (b*a+1),D.p0 (Pi.single r 1)*D.i0 1 r=1
   have ew:D.i0 1=∑r:Fin (b*a+1),D.i0 1 r•Pi.single r (1:L):=by
     funext r; rw [Finset.sum_apply,Finset.sum_eq_single r]
     · simp
     · intro r' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h; exact absurd (Finset.mem_univ r) h
   have h1:=D.hp0_comp_i0 1
   rw [ew,map_sum] at h1
   simpa [map_smul,smul_eq_mul,mul_comm] using h1
 hHE:=by
   have hφmat:(fun r m=>MvPolynomial.aeval g (Wmat a b m r))=LinearMap.toMatrix' D.φL:=by
     ext r m; simp only [LinearMap.toMatrix'_apply,D.hφ_def]
     rw [Finset.sum_eq_single m]
     · simp
     · intro m' _ hne; simp [Pi.single_eq_of_ne hne]
     · intro h; exact absurd (Finset.mem_univ m) h
   rw [hφmat,← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp,← map_add]
   have h1:D.h.comp D.φL+D.i1.comp D.p1=LinearMap.id:=LinearMap.ext D.hhomotopy_neg1
   rw [h1,LinearMap.toMatrix'_id]
 hHV:=by
   ext r₁ r₂
   have h1:=congrFun (D.hhomotopy_0 (Pi.single r₂ 1)) r₁
   simp only [Pi.add_apply,D.hφ_def] at h1
   change (∑m:Fin (b*a+b-1),MvPolynomial.aeval g (Wmat a b m r₁)*D.h (Pi.single r₂ 1) m) +
     (∑_:Unit,D.i0 1 r₁*D.p0 (Pi.single r₂ 1))=(1:Matrix (Fin (b*a+1)) (Fin (b*a+1)) L) r₁ r₂
   have hio:D.i0 (D.p0 (Pi.single r₂ 1)) r₁=D.i0 1 r₁*D.p0 (Pi.single r₂ 1):=by
     have:D.p0 (Pi.single r₂ 1)=D.p0 (Pi.single r₂ 1)•(1:L):=by simp
     conv_lhs=>rw [this,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_unique,one_smul,← hio,h1]
   by_cases h:r₁=r₂
   · subst h; simp
   · simp [Matrix.one_apply_ne h,Pi.single_eq_of_ne h]
end SplitModelData
end LocalQisAndHomotopyTransfer
lemma Wmat_eq_M_entry (a b:ℕ) (e:Fin ((b+2)*a+b+1)) (v:Fin ((b+2)*a+1)) :
   let m:=b+2; let K:=m*a; let R:=MvPolynomial (Fin (m+1)) ℂ
   Wmat a m e v =
     let q:=e.1+1-v.1
     if h:v.1≤e.1+1∧q≤ m then
       (((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R))
     else 0:=by
 intro m K R
 dsimp [Wmat]
 split_ifs with h
 · rw [← MvPolynomial.C_mul']
   congr 1
   rw [Nat.cast_sub h.1]
   simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
     map_sub,map_mul,map_add,map_one,map_natCast,m,K]
   push_cast; ring
 · rfl
end MO181518
theorem ck:OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1.H1:=by
 intro a b ha k 𝔪 hmax
 dsimp only
 let m:=b+2
 let K:=m*a
 let R:=MvPolynomial (Fin (m+1)) ℂ
 let A:=MO181518.AffRing m
 let L:=Localization.AtPrime 𝔪
 let σ:R →ₐ[ℂ] L:=(IsScalarTower.toAlgHom ℂ A L).comp (MvPolynomial.aeval (k.insertNth (α:=fun _=>A) 1 MvPolynomial.X))
 let D:=MO181518.buildLocalSplitting (a:=a) (b:=m) ha (by omega) k 𝔪
 let S:=MO181518.SplitModelData.ofLocalSplitting D
 have hσ_eq:∀P:R,MvPolynomial.aeval (R:=ℂ)
     (fun j=>algebraMap A L (k.insertNth (α:=fun _=>A) (1:A) (fun i:Fin m=>MvPolynomial.X i) j)) P=σ P:=by
   intro P
   have dW:MvPolynomial.aeval (R:=ℂ)
       (fun j=>algebraMap A L (k.insertNth (α:=fun _=>A) (1:A) (fun i:Fin m=>MvPolynomial.X i) j))=σ:=by
     apply MvPolynomial.algHom_ext; intro j
     simp [σ]; rfl
   exact congrArg (fun f=>f P) dW
 have jL:(fun (r:Fin (m*a+1)) (m_1:Fin (m*a+m-1))=>
     MvPolynomial.aeval (R:=ℂ)
       (fun j=>algebraMap A L (k.insertNth (α:=fun _=>A) (1:A) (fun i:Fin m=>MvPolynomial.X i) j))
       (MO181518.Wmat a m m_1 r):Matrix (Fin (m*a+1)) (Fin (m*a+m-1)) L) =
     (fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
       if h:v.1≤e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R)) else 0):=by
   refine Matrix.ext fun v e=>?_
   rw [hσ_eq,MO181518.Wmat_eq_M_entry a b e v]
   dsimp only; split_ifs with h
   · rfl
   · exact map_zero σ
 have lZ:S.pV=(fun (_:Unit) (v:Fin (K+1))=>
     σ (((∑j:Fin (m+1),Polynomial.C (MvPolynomial.X j:R)*Polynomial.X^j.1)^a).coeff v.1)):=by
   refine Matrix.ext fun _ v=>?_
   change D.p0 (Pi.single v 1)=_
   rw [D.hp0_eq,D.hθ_def,Finset.sum_eq_single v]
   · simp only [Pi.single_eq_same,mul_one]
     rw [hσ_eq]; rfl
   · intro r _ hne; simp [Pi.single_eq_of_ne hne]
   · intro h; exact absurd (Finset.mem_univ v) h
 have iu:Matrix.submatrix (fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
     if h:v.1≤e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R)) else 0 :
     Matrix (Fin (K+1)) (Fin (K+b+1)) L) D.r₀.succAbove (D.eCol∘.inr)=D.M_sub:=by
   refine Matrix.ext fun i j=>?_
   have h1:=congrFun (congrFun jL (D.r₀.succAbove i)) (D.eCol (.inr j))
   exact h1.symm.trans (D.hM_sub_eq i j)
 have gV:∀{W₁ W₂:Matrix (Fin (m*a+1)) (Fin (m*a+m-1)) L} {p₁ p₂:Matrix Unit (Fin (m*a+1)) L},
     W₁=W₂->p₁=p₂->
     (p₁*W₁=0∧W₁*S.iE=0∧S.pE*S.iE=1∧p₁*S.iV=1∧S.H*W₁+S.iE*S.pE=1∧W₁*S.H+S.iV*p₁=1)->
     (p₂*W₂=0∧W₂*S.iE=0∧S.pE*S.iE=1∧p₂*S.iV=1∧S.H*W₂+S.iE*S.pE=1∧W₂*S.H+S.iV*p₂=1):=by
   intro W₁ W₂ p₁ p₂ h1 h2; subst h1; subst h2; exact id
 have dz:=gV jL lZ ⟨S.hp,S.hi,S.hpiE,S.hpiV,S.hHE,S.hHV⟩
 exact ⟨S.pE,S.iE,S.iV,S.H,D.eCol,D.r₀,dz.1,dz.2.1,dz.2.2.1,dz.2.2.2.1,dz.2.2.2.2.1,dz.2.2.2.2.2,
   by rw [iu]; exact D.hM_unit⟩
end OMACombCase1
namespace OMACombCase2
open scoped BigOperators
open MvPolynomial
namespace MO181518
section HomogPoly
def eG (b:ℕ) (m:ℤ):Submodule ℂ (MvPolynomial (Fin (b+1)) ℂ) where
 carrier:={p|∀s∈p.support,(∑i:Fin (b+1),(s i:ℤ))=m}
 zero_mem' s hs:=by simp at hs
 add_mem' {p q} hp hq s hs:=by
   rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hsp|hsq
   · exact hp s hsp
   · exact hq s hsq
 smul_mem' c {p} hp s hs:=by
   have hsp:s∈p.support:=by
     have hc:coeff s (c•p)≠0:=MvPolynomial.mem_support_iff.mp hs
     rw [MvPolynomial.coeff_smul,smul_eq_mul] at hc
     exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
   exact hp s hsp
lemma jQ {b:ℕ} {m:ℤ} {p:MvPolynomial (Fin (b+1)) ℂ} :
   p∈eG b m↔∀s∈p.support,(∑i:Fin (b+1),(s i:ℤ))=m:=Iff.rfl
lemma aL {b n:ℕ} {p:MvPolynomial (Fin (b+1)) ℂ} :
   p.IsHomogeneous n↔p∈eG b (n:ℤ):=by
 rw [jQ]
 constructor
 · intro h s hs
   have hd:=h (MvPolynomial.mem_support_iff.mp hs)
   have fx:(∑i:Fin (b+1),s i)=n:=by
     simpa [Finsupp.weight_apply,Finsupp.degree,Finsupp.sum_fintype] using hd
   exact_mod_cast fx
 · intro h s hcs
   have hs:s∈p.support:=MvPolynomial.mem_support_iff.mpr hcs
   have oh:=h s hs
   have fx:(∑i:Fin (b+1),s i)=n:=by exact_mod_cast oh
   simpa [Finsupp.weight_apply,Finsupp.degree,Finsupp.sum_fintype] using fx
lemma hO {b:ℕ} {m₁ m₂:ℤ} {p q:MvPolynomial (Fin (b+1)) ℂ}
   (hp:p∈eG b m₁) (hq:q∈eG b m₂):p*q∈eG b (m₁+m₂):=by
 classical
 intro s hs
 have ez:coeff s (p*q)≠0:=MvPolynomial.mem_support_iff.mp hs
 rw [MvPolynomial.coeff_mul] at ez
 obtain ⟨x,hx,kn⟩:=Finset.exists_ne_zero_of_sum_ne_zero ez
 have h1:=hp x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul kn))
 have h2:=hq x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul kn))
 have ew:x.1+x.2=s:=by simpa using hx
 have ex:(∑i:Fin (b+1),(s i:ℤ)) =
     (∑i:Fin (b+1),(x.1 i:ℤ))+(∑i:Fin (b+1),(x.2 i:ℤ)):=by
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun i _=>?_
   have hi:=DFunLike.congr_fun ew i
   simp only [Finsupp.add_apply] at hi
   rw [← hi]; push_cast; rfl
 omega
end HomogPoly
section GradedModules
structure GradedMod (b:ℕ) where
 comp:ℤ->Type
 addCommGroup:∀n,AddCommGroup (comp n)
 module:∀n,Module ℂ (comp n)
 mulZ:∀(_k:Fin (b+1)) (n:ℤ),
   letI:=addCommGroup n; letI:=module n
   letI:=addCommGroup (n+1); letI:=module (n+1)
   comp n →ₗ[ℂ] comp (n+1)
 mulZ_comm:∀(i j:Fin (b+1)) (n:ℤ) (x:comp n),
   mulZ i (n+1) (mulZ j n x)=mulZ j (n+1) (mulZ i n x)
instance instAddCommGroupGradedMod {b:ℕ} (M:GradedMod b) (n:ℤ) :
   AddCommGroup (M.comp n):=M.addCommGroup n
instance instModuleGradedMod {b:ℕ} (M:GradedMod b) (n:ℤ) :
   Module ℂ (M.comp n):=M.module n
def aI {b:ℕ} (M:GradedMod b) {n₁ n₂:ℤ} (h:n₁=n₂) :
   M.comp n₁ →ₗ[ℂ] M.comp n₂:=
 h▸LinearMap.id
lemma eD {b:ℕ} (M:GradedMod b) (n:ℤ) (x:M.comp n) :
   aI M rfl x=x:=rfl
lemma ec {b:ℕ} (M:GradedMod b) {n:ℤ} (h:n=n) (x:M.comp n) :
   aI M h x=x:=rfl
lemma aH {b:ℕ} (M:GradedMod b) {n₁ n₂ n₃:ℤ} (h₁:n₁=n₂) (h₂:n₂=n₃)
   (x:M.comp n₁):aI M h₂ (aI M h₁ x)=aI M (h₁.trans h₂) x:=by
 subst h₁; subst h₂; rfl
lemma ed {b:ℕ} (M:GradedMod b) (k:Fin (b+1)) {n₁ n₂:ℤ} (h:n₁=n₂)
   (x:M.comp n₁) :
   M.mulZ k n₂ (aI M h x)=aI M (congrArg (·+1) h) (M.mulZ k n₁ x):=by
 subst h; rfl
structure GradedHom {b:ℕ} (M N:GradedMod b) where
 toFun:∀n:ℤ,M.comp n →ₗ[ℂ] N.comp n
 comm_mulZ:∀(k:Fin (b+1)) (n:ℤ) (x:M.comp n),
   toFun (n+1) (M.mulZ k n x)=N.mulZ k n (toFun n x)
namespace GradedHom
def id {b:ℕ} (M:GradedMod b):GradedHom M M where
 toFun _:=LinearMap.id
 comm_mulZ _ _ _:=rfl
def comp {b:ℕ} {M N P:GradedMod b} (g:GradedHom N P) (f:GradedHom M N) :
   GradedHom M P where
 toFun n:=(g.toFun n).comp (f.toFun n)
 comm_mulZ k n x:=by
   simp only [LinearMap.comp_apply,f.comm_mulZ,g.comm_mulZ]
def zero {b:ℕ} (M N:GradedMod b):GradedHom M N where
 toFun _:=0
 comm_mulZ _ _ _:=by simp
def neg {b:ℕ} {M N:GradedMod b} (f:GradedHom M N):GradedHom M N where
 toFun n:=-f.toFun n
 comm_mulZ k n x:=by
   simp only [LinearMap.neg_apply,map_neg,f.comm_mulZ]
end GradedHom
end GradedModules
section Localization
def aX {b:ℕ} (M:GradedMod b) :
   ∀(l:List (Fin (b+1))) (n:ℤ),M.comp n →ₗ[ℂ] M.comp (n+l.length)
|[],n=>aI M (by simp)
|k::l,n=>
   (aI M (by simp; omega)).comp ((M.mulZ k (n+l.length)).comp (aX M l n))
lemma cX {b:ℕ} (M:GradedMod b) (l:List (Fin (b+1)))
   {n₁ n₂:ℤ} (h:n₁=n₂) (x:M.comp n₁) :
   aX M l n₂ (aI M h x)=aI M (by omega) (aX M l n₁ x):=by
 subst h; rfl
lemma dE {b:ℕ} (M:GradedMod b) (l₁ l₂:List (Fin (b+1))) (n:ℤ)
   (x:M.comp n) :
   aX M (l₁++l₂) n x =
     aI M (by simp; omega) (aX M l₁ (n+l₂.length) (aX M l₂ n x)):=by
 induction l₁ with
|nil=>
   simp [aX,aH,eD]
|cons k l₁ ih=>
   simp only [List.cons_append,aX,LinearMap.comp_apply,ih,ed,aH]
lemma bL {b:ℕ} (M:GradedMod b) {l₁ l₂:List (Fin (b+1))} (h:l₁=l₂)
   (n:ℤ) (x:M.comp n) :
   aX M l₁ n x=aI M (by rw [h]) (aX M l₂ n x):=by
 subst h; rfl
def bm {b:ℕ} (I:Fs (Fin (b+1))):List (Fin (b+1)):=
 I.sort (·≤·)
lemma cv {b:ℕ} (I:Fs (Fin (b+1))):(bm I).length=I.card:=
 Finset.length_sort _
def aA {α:Type*}:ℕ->List α->List α
|0,_=>[]
|t+1,l=>l++aA t l
lemma cl {α:Type*} (t:ℕ) (l:List α) :
   (aA t l).length=t*l.length:=by
 induction t with
|zero=>simp [aA]
|succ t ih=>simp [aA,ih,add_mul,add_comm]
lemma eR {α:Type*} (t₁ t₂:ℕ) (l:List α) :
   aA (t₁+t₂) l=aA t₁ l++aA t₂ l:=by
 induction t₁ with
|zero=>simp [aA]
|succ t₁ ih=>
   rw [Nat.succ_add]
   simp [aA,ih,List.append_assoc]
def aY {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) {t₁ N:ℕ} (h:t₁≤N) :
   M.comp ((t₁:ℤ)*I.card) →ₗ[ℂ] M.comp ((N:ℤ)*I.card):=
 (aI M (by
   rw [cl,cv]
   have fx:t₁*I.card+(N-t₁)*I.card=N*I.card:=by
     rw [← add_mul,Nat.add_sub_of_le h]
   exact_mod_cast fx)).comp (aX M (aA (N-t₁) (bm I)) ((t₁:ℤ)*I.card))
lemma cM {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) (t:ℕ)
   (x:M.comp ((t:ℤ)*I.card)) :
   aY M I (le_refl t) x=x:=by
 dsimp [aY]
 have dJ:t-t=0:=Nat.sub_self t
 have mb:aA (t-t) (bm I)=[]:=by rw [dJ]; rfl
 rw [bL M mb,aX,aH,aH,ec]
lemma ax {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   {t₁ t₂ t₃:ℕ} (h₁:t₁≤t₂) (h₂:t₂≤t₃) (x:M.comp ((t₁:ℤ)*I.card)) :
   aY M I h₂ (aY M I h₁ x)=aY M I (le_trans h₁ h₂) x:=by
 simp only [aY,LinearMap.comp_apply,cX,aH]
 have kB:aA (t₃-t₂) (bm I)++aA (t₂-t₁) (bm I) =
     aA (t₃-t₁) (bm I):=by
   rw [← eR]; congr 1; omega
 have mx:=dE M (aA (t₃-t₂) (bm I))
   (aA (t₂-t₁) (bm I)) ((t₁:ℤ)*I.card) x
 have heq:=bL M kB ((t₁:ℤ)*I.card) x
 have mf:(t₁:ℤ)*I.card+(aA (t₃-t₂) (bm I)++aA (t₂-t₁) (bm I)).length =
     (t₃:ℤ)*I.card:=by
   rw [kB,cl,cv]
   have fx:t₁*I.card+(t₃-t₁)*I.card=t₃*I.card:=by
     rw [← add_mul,Nat.add_sub_of_le (le_trans h₁ h₂)]
   exact_mod_cast fx
 calc
   _=aI M mf (aX M (aA (t₃-t₂) (bm I) ++
         aA (t₂-t₁) (bm I)) ((t₁:ℤ)*I.card) x):=by
     rw [mx,aH]
   _=_:=by
     rw [heq,aH]
abbrev dQ {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))):=
 Σ t:ℕ,M.comp ((t:ℤ)*I.card)
def jm {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (a c:dQ M I):Prop:=
 ∃N:ℕ,∃h₁:a.1≤N,∃h₂:c.1≤N,aY M I h₁ a.2=aY M I h₂ c.2
def cY {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))):Setoid (dQ M I) where
 r:=jm M I
 iseqv:=
   { refl:=fun a=>⟨a.1,le_rfl,le_rfl,rfl⟩
     symm:=fun ⟨N,h₁,h₂,heq⟩=>⟨N,h₂,h₁,heq.symm⟩
     trans:=fun {a c e} ⟨N₁,h₁,h₂,heq₁⟩ ⟨N₂,h₃,h₄,heq₂⟩=>by
       refine ⟨max N₁ N₂,le_trans h₁ (le_max_left _ _),le_trans h₄ (le_max_right _ _),?_⟩
       rw [← ax M I h₁ (le_max_left N₁ N₂),heq₁,
           ax M I h₂ (le_max_left N₁ N₂),
          ←ax M I h₃ (le_max_right N₁ N₂),heq₂,
           ax M I h₄ (le_max_right N₁ N₂)] }
def fh {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))):Type:=
 Quotient (cY M I)
def as {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):fh M I:=
 Quotient.mk (cY M I) ⟨t,x⟩
lemma aZ {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   {t₁ t₂:ℕ} {x₁:M.comp ((t₁:ℤ)*I.card)} {x₂:M.comp ((t₂:ℤ)*I.card)} :
   as M I t₁ x₁=as M I t₂ x₂ ↔
     ∃N:ℕ,∃h₁:t₁≤N,∃h₂:t₂≤N,aY M I h₁ x₁=aY M I h₂ x₂:=
 Quotient.eq (r:=cY M I)
lemma aQ {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   {t N:ℕ} (h:t≤N) (x:M.comp ((t:ℤ)*I.card)) :
   as M I N (aY M I h x)=as M I t x:=by
 rw [aZ]
 exact ⟨N,le_rfl,h,cM M I N _⟩
instance instZeroLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Zero (fh M I):=⟨as M I 0 0⟩
instance instAddLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Add (fh M I):=
 ⟨Quotient.lift₂
   (fun a c:dQ M I=>
     as M I (max a.1 c.1) (aY M I (le_max_left _ _) a.2+aY M I (le_max_right _ _) c.2))
   (fun a₁ c₁ a₂ c₂ ⟨N₁,ha₁,ha₂,hha⟩ ⟨N₂,hc₁,hc₂,hhc⟩=>by
     rw [aZ]
     refine ⟨max N₁ N₂,max_le (le_trans ha₁ (le_max_left _ _)) (le_trans hc₁ (le_max_right _ _)),
       max_le (le_trans ha₂ (le_max_left _ _)) (le_trans hc₂ (le_max_right _ _)),?_⟩
     simp only [map_add,ax]
     rw [← ax M I ha₁ (le_max_left N₁ N₂),hha,ax,
        ←ax M I hc₁ (le_max_right N₁ N₂),hhc,ax])⟩
instance instNegLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Neg (fh M I):=
 ⟨Quotient.lift (fun a:dQ M I=>as M I a.1 (-a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [aZ]
     exact ⟨N,h₁,h₂,by simp only [map_neg,hh]⟩)⟩
instance instSMulLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   SMul ℂ (fh M I):=
 ⟨fun c=>Quotient.lift (fun a:dQ M I=>as M I a.1 (c•a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [aZ]
     exact ⟨N,h₁,h₂,by simp only [map_smul,hh]⟩)⟩
lemma aG {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (t:ℕ) (x y:M.comp ((t:ℤ)*I.card)) :
   as M I t x+as M I t y=as M I t (x+y):=by
 change as M I (max t t) _=as M I t (x+y)
 rw [aZ]
 refine ⟨t,max_le le_rfl le_rfl,le_rfl,?_⟩
 simp [map_add,ax,cM]
lemma dF {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) (t:ℕ) :
   as M I t 0=(0:fh M I):=by
 change as M I t 0=as M I 0 0
 rw [aZ]
 exact ⟨t,le_rfl,Nat.zero_le t,by simp⟩
lemma ge {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)) :
   -(as M I t x)=as M I t (-x):=rfl
lemma fu {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1)))
   (c:ℂ) (t:ℕ) (x:M.comp ((t:ℤ)*I.card)) :
   c•(as M I t x)=as M I t (c•x):=rfl
instance instAddCommGroupLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   AddCommGroup (fh M I) where
 add_assoc x y z:=by
   induction x using Quotient.inductionOn' with|h a=>
   induction y using Quotient.inductionOn' with|h c=>
   induction z using Quotient.inductionOn' with|h e=>
   let N:=max (max a.1 c.1) e.1
   have ha:a.1≤N:=le_trans (le_max_left _ _) (le_max_left _ _)
   have hc:c.1≤N:=le_trans (le_max_right _ _) (le_max_left _ _)
   have he:e.1≤N:=le_max_right _ _
   change as M I a.1 a.2+as M I c.1 c.2+as M I e.1 e.2 =
     as M I a.1 a.2+(as M I c.1 c.2+as M I e.1 e.2)
   rw [← aQ M I ha,← aQ M I hc,← aQ M I he]
   simp only [aG,add_assoc]
 zero_add x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I 0 0+as M I a.1 a.2=as M I a.1 a.2
   rw [← aQ M I (Nat.zero_le a.1),map_zero,aG,zero_add]
 add_zero x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 a.2+as M I 0 0=as M I a.1 a.2
   rw [← aQ M I (Nat.zero_le a.1),map_zero,aG,add_zero]
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 neg_add_cancel x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change -(as M I a.1 a.2)+as M I a.1 a.2=0
   rw [ge,aG,neg_add_cancel,dF]
 add_comm x y:=by
   induction x using Quotient.inductionOn' with|h a=>
   induction y using Quotient.inductionOn' with|h c=>
   change as M I a.1 a.2+as M I c.1 c.2=as M I c.1 c.2+as M I a.1 a.2
   rw [← aQ M I (le_max_left a.1 c.1),← aQ M I (le_max_right a.1 c.1)]
   simp only [aG,add_comm]
instance instModuleLoc0 {b:ℕ} (M:GradedMod b) (I:Fs (Fin (b+1))) :
   Module ℂ (fh M I) where
 one_smul x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((1:ℂ)•a.2)=as M I a.1 a.2; rw [one_smul]
 mul_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((c₁*c₂)•a.2)=as M I a.1 (c₁•(c₂•a.2)); rw [mul_smul]
 smul_zero c:=by
   change as M I 0 (c•(0:M.comp _))=as M I 0 0; rw [smul_zero]
 smul_add c x y:=by
   induction x using Quotient.inductionOn' with|h a=>
   induction y using Quotient.inductionOn' with|h e=>
   change c•(as M I a.1 a.2+as M I e.1 e.2) =
     c•as M I a.1 a.2+c•as M I e.1 e.2
   rw [← aQ M I (le_max_left a.1 e.1),← aQ M I (le_max_right a.1 e.1)]
   simp only [aG,fu,smul_add]
 add_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((c₁+c₂)•a.2)=as M I a.1 (c₁•a.2)+as M I a.1 (c₂•a.2)
   rw [aG,add_smul]
 zero_smul x:=by
   induction x using Quotient.inductionOn' with|h a=>
   change as M I a.1 ((0:ℂ)•a.2)=0
   rw [zero_smul,dF]
end Localization
section StandardBinaryForm
noncomputable def GPolyStd (b:ℕ):Polynomial (MvPolynomial (Fin (b+1)) ℂ):=
 ∑j:Fin (b+1),Polynomial.C (MvPolynomial.X j)*Polynomial.X^j.1
noncomputable def cStd (a b:ℕ) (r:Fin (b*a+1)):MvPolynomial (Fin (b+1)) ℂ:=
 ((GPolyStd b)^a).coeff r.1
lemma bR (b:ℕ) (k:ℕ) :
   (GPolyStd b).coeff k=if hk:k< b+1 then MvPolynomial.X ⟨k,hk⟩ else 0:=by
 dsimp [GPolyStd]
 rw [Polynomial.finsetSum_coeff]
 by_cases hk:k< b+1
 · rw [dif_pos hk,Finset.sum_eq_single (⟨k,hk⟩:Fin (b+1))]
   · simp
   · intro j _ hne
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]
     exact fun h=>hne (Fin.ext h.symm)
   · intro ba; exact absurd (Finset.mem_univ _) ba
 · rw [dif_neg hk]
   refine Finset.sum_eq_zero fun j _=>?_
   rw [Polynomial.coeff_C_mul_X_pow,if_neg]
   omega
lemma bh (a b k:ℕ) (hk:b*a< k) :
   ((GPolyStd b)^a).coeff k=0:=by
 induction a generalizing k with
|zero=>
   rw [pow_zero,Polynomial.coeff_one,if_neg (by omega)]
|succ a ih=>
   have hba:b*(a+1)=b*a+b:=Nat.mul_succ b a
   rw [pow_succ,Polynomial.coeff_mul]
   refine Finset.sum_eq_zero fun x hx=>?_
   have ew:x.1+x.2=k:=by simpa using hx
   by_cases h1:b*a< x.1
   · rw [ih x.1 h1,zero_mul]
   · have h2:b< x.2:=by omega
     rw [bR,dif_neg (by omega),mul_zero]
lemma er (a b:ℕ) :
   cStd a b 0=MvPolynomial.X (0:Fin (b+1))^a:=by
 dsimp [cStd]
 rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,← Polynomial.coeff_zero_eq_eval_zero,
     bR,dif_pos (Nat.zero_lt_succ b)]
 rfl
lemma il (a b:ℕ) :
   cStd a b (Fin.last (b*a))=MvPolynomial.X (Fin.last b)^a:=by
 dsimp [cStd]
 induction a with
|zero=>simp
|succ a ih=>
   have hba:b*(a+1)=b*a+b:=Nat.mul_succ b a
   rw [pow_succ,Polynomial.coeff_mul,Finset.sum_eq_single (b*a,b)]
   · rw [ih,bR,dif_pos (Nat.lt_succ_self b),pow_succ]
     rfl
   · intro x hx hne
     have ew:x.1+x.2=b*(a+1):=by simpa using hx
     by_cases h1:b*a< x.1
     · rw [bh a b x.1 h1,zero_mul]
     · by_cases h2:b< x.2
       · rw [bR,dif_neg (by omega),mul_zero]
       · exfalso
         apply hne
         ext <;> dsimp <;> omega
   · intro ba
     exfalso
     apply ba
     simp [hba]
end StandardBinaryForm
section WronskianMatrix
noncomputable def Wmat (a b:ℕ) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)) :
   MvPolynomial (Fin (b+1)) ℂ:=
 if h:r.1≤ m.1+1∧m.1+1-r.1≤b then
   (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):ℂ)) •
     MvPolynomial.X ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
 else 0
lemma hH (a b:ℕ) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)) :
   Wmat a b m r∈eG b 1:=by
 dsimp [Wmat]
 split_ifs with h
 · refine Submodule.smul_mem _ _ ?_
   have hX:(MvPolynomial.X (⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩:Fin (b+1)) :
       MvPolynomial (Fin (b+1)) ℂ).IsHomogeneous 1:=
     MvPolynomial.isHomogeneous_X ℂ _
   exact aL.mp hX
 · exact Submodule.zero_mem _
lemma fA {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)->S) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)) :
   MvPolynomial.aeval g (Wmat a b m r) =
     if h:r.1≤ m.1+1∧m.1+1-r.1≤b then
       (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):S)) *
         g ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
     else 0:=by
 dsimp [Wmat]
 split_ifs with h
 · rw [map_smul,MvPolynomial.aeval_X,Algebra.smul_def]
   congr 1
   simp
 · exact map_zero _
lemma bg {S:Type*} [CommRing S]
   (c d:S) (r j k:ℕ) :
   (Polynomial.derivative (Polynomial.C c*Polynomial.X^r) *
     (Polynomial.C d*Polynomial.X^j)).coeff k =
     if r+j=k+1 then (r:S)*c*d else 0:=by
 cases r with
|zero=>
   simp only [pow_zero,mul_one,Polynomial.derivative_C,zero_mul,Polynomial.coeff_zero,
     Nat.cast_zero,zero_mul,ite_self]
|succ r=>
   have mq:Polynomial.derivative (Polynomial.C c*Polynomial.X^(r+1)) =
       Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r:=by
     rw [Polynomial.derivative_C_mul_X_pow,Nat.add_sub_cancel,Polynomial.C_mul]
   rw [mq]
   have dy:Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r *
       (Polynomial.C d*Polynomial.X^j) =
       Polynomial.C (((r+1:ℕ):S)*c*d)*Polynomial.X^(r+j):=by
     rw [Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_mul,pow_add]
     ring
   rw [dy,Polynomial.coeff_C_mul_X_pow]
   have iX:k=r+j↔r+1+j=k+1:=by omega
   by_cases h:r+1+j=k+1
   · rw [if_pos (iX.mpr h),if_pos h]
   · rw [if_neg (fun hk=>h (iX.mp hk)),if_neg h]
theorem bU {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)->S) (f:Fin (b*a+1)->S) :
   let G:Polynomial S:=∑j:Fin (b+1),Polynomial.C (g j)*Polynomial.X^j.1
   let F:Polynomial S:=∑r:Fin (b*a+1),Polynomial.C (f r)*Polynomial.X^r.1
   let W:Polynomial S:=
     Polynomial.C (b:S)*Polynomial.derivative F*G -
       Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G
   (∀m:Fin (b*a+b-1),
     W.coeff m.1=∑r:Fin (b*a+1),MvPolynomial.aeval g (Wmat a b m r)*f r) ∧
   (∀k:ℕ,b*a+b-1≤k->W.coeff k=0):=by
 intro G F W
 have eo:∀k:ℕ,W.coeff k =
     ∑r:Fin (b*a+1),∑j:Fin (b+1),
       if r.1+j.1=k+1 then
         (((b*r.1:ℤ)-((b*a)*j.1:ℤ):S)*g j)*f r
       else 0:=by
   intro k
   have h1:(Polynomial.C (b:S)*Polynomial.derivative F*G).coeff k =
       ∑r:Fin (b*a+1),∑j:Fin (b+1),
         if r.1+j.1=k+1 then (b:S)*((r.1:S)*f r*g j) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,Finset.sum_mul,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun r _=>?_
     rw [Finset.mul_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun j _=>?_
     rw [bg]
     split_ifs <;> simp
   have h2:(Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G).coeff k =
       ∑r:Fin (b*a+1),∑j:Fin (b+1),
         if r.1+j.1=k+1 then ((b*a:ℕ):S)*((j.1:S)*g j*f r) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,Finset.sum_mul,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun r _=>?_
     rw [Finset.mul_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
     refine Finset.sum_congr rfl fun j _=>?_
     rw [mul_comm (Polynomial.C (f r)*Polynomial.X^r.1),bg]
     have en:j.1+r.1=k+1↔r.1+j.1=k+1:=by omega
     by_cases h:r.1+j.1=k+1
     · rw [if_pos (en.mpr h),if_pos h]
     · rw [if_neg (fun hj=>h (en.mp hj)),if_neg h,mul_zero]
   dsimp [W]
   rw [Polynomial.coeff_sub,h1,h2,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun r _=>?_
   rw [← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   split_ifs with h
   · push_cast; ring
   · simp
 refine ⟨fun m=>?_,fun k hk=>?_⟩
 · rw [eo m.1]
   refine Finset.sum_congr rfl fun r _=>?_
   rw [fA]
   by_cases h:r.1≤ m.1+1∧m.1+1-r.1≤b
   · rw [dif_pos h]
     rw [Finset.sum_eq_single (⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩:Fin (b+1))]
     · rw [if_pos (by dsimp; omega)]
       push_cast [Nat.cast_sub h.1]
       ring
     · intro j _ hne
       rw [if_neg]
       intro heq; apply hne; apply Fin.ext; dsimp; omega
     · intro ba; exact absurd (Finset.mem_univ _) ba
   · rw [dif_neg h,zero_mul]
     refine Finset.sum_eq_zero fun j _=>?_
     rw [if_neg]
     intro heq
     apply h
     exact ⟨by omega,by have:=j.2; omega⟩
 · rw [eo k]
   refine Finset.sum_eq_zero fun r _=>Finset.sum_eq_zero fun j _=>?_
   split_ifs with h
   · have hr:r.1=b*a:=by have:=r.2; have:=j.2; omega
     have hj:j.1=b:=by have:=r.2; have:=j.2; omega
     rw [hr,hj]
     push_cast
     ring
   · rfl
lemma Wmat_mul_cStd (a b:ℕ) (m:Fin (b*a+b-1)) :
   ∑r:Fin (b*a+1),Wmat a b m r*cStd a b r=0:=by
 have hG:(∑j:Fin (b+1),Polynomial.C (MvPolynomial.X j)*Polynomial.X^j.1) =
     GPolyStd b:=rfl
 have hF:(∑r:Fin (b*a+1),Polynomial.C (cStd a b r)*Polynomial.X^r.1) =
     (GPolyStd b)^a:=by
   apply Polynomial.ext
   intro k
   rw [Polynomial.finsetSum_coeff]
   by_cases hk:k< b*a+1
   · rw [Finset.sum_eq_single (⟨k,hk⟩:Fin (b*a+1))]
     · simp [cStd]
     · intro r _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro ba; exact absurd (Finset.mem_univ _) ba
   · rw [bh a b k (by omega)]
     refine Finset.sum_eq_zero fun r _=>?_
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]; omega
 have hwr:=(bU a b
   (fun j:Fin (b+1)=>(MvPolynomial.X j:MvPolynomial (Fin (b+1)) ℂ))
   (cStd a b)).1 m
 have hae:∀r:Fin (b*a+1),
     MvPolynomial.aeval (fun j:Fin (b+1)=>(MvPolynomial.X j:MvPolynomial (Fin (b+1)) ℂ))
       (Wmat a b m r)=Wmat a b m r:=by
   intro r
   have hid:MvPolynomial.aeval (MvPolynomial.X:Fin (b+1)->MvPolynomial (Fin (b+1)) ℂ) =
       AlgHom.id ℂ (MvPolynomial (Fin (b+1)) ℂ):=by
     apply MvPolynomial.algHom_ext; intro j; simp
   exact DFunLike.congr_fun hid (Wmat a b m r)
 simp_rw [hae] at hwr
 rw [← hwr,hG,hF]
 have hW0 :
     Polynomial.C (b:MvPolynomial (Fin (b+1)) ℂ)*Polynomial.derivative ((GPolyStd b)^a) *
       GPolyStd b -
     Polynomial.C ((b*a:ℕ):MvPolynomial (Fin (b+1)) ℂ)*(GPolyStd b)^a *
       Polynomial.derivative (GPolyStd b)=0:=by
   cases a with
  |zero=>simp
  |succ a=>
     rw [Polynomial.derivative_pow]
     simp only [Nat.add_sub_cancel,Nat.cast_mul,Polynomial.C_mul]
     rw [show (GPolyStd b)^(a+1)=(GPolyStd b)^a*GPolyStd b by rw [pow_succ]]
     ring
 rw [hW0,Polynomial.coeff_zero]
end WronskianMatrix
section KoszulSigns
def aa {E V:Type*} {r:ℕ} (f:Fin r->E⊕V):Fs (Fin r):=
 Finset.univ.filter (fun j=>(f j).isLeft)
def af {r:ℕ} (S:Fs (Fin r)) (j:Fin r):ℕ:=
 (S.filter (fun t=>t< j)).card
abbrev ar (E V:Type) (r i:ℕ):Type:=
 { f:Fin r->E⊕V//(aa f).card=i }
def ap (L:Type*) [Ring L] (u:ℤˣ):L:=
 ((u:ℤ):L)
lemma aM (L:Type*) [Ring L]:ap L 1=1:=by simp [ap]
lemma aO (L:Type*) [Ring L]:ap L (-1)=-1:=by simp [ap]
lemma br (L:Type*) [Ring L] (u v:ℤˣ) :
   ap L (u*v)=ap L u*ap L v:=by simp [ap]
lemma io (L:Type*) [Ring L] (u:ℤˣ) (n:ℕ) :
   ap L (u^n)=(ap L u)^n:=by simp [ap]
def bK {i:ℕ} (a:Fin (i+1)):Equiv.Perm (Fin (i+1)) where
 toFun:=Fin.cons a a.succAbove
 invFun:=Fin.succAboveCases a 0 Fin.succ
 left_inv x:=Fin.cases (by simp) (fun t=>by simp) x
 right_inv z:=Fin.succAboveCases a (by simp) (fun t=>by simp) z
lemma ip {i:ℕ}:bK (0:Fin (i+1))=1:=by
 apply Equiv.Perm.ext; intro x
 refine Fin.cases ?_ (fun t=>?_) x
 · simp [bK]
 · simp [bK,Fin.succAbove_zero]
lemma iq {i:ℕ} (k:ℕ) (hk:k+1< i+1) :
   bK (⟨k+1,hk⟩:Fin (i+1)) =
     Equiv.swap (⟨k,by omega⟩:Fin (i+1)) ⟨k+1,hk⟩ *
     bK (⟨k,by omega⟩:Fin (i+1)):=by
 apply Equiv.Perm.ext; intro x
 refine Fin.cases ?_ (fun t=>?_) x
 · simp [bK,Equiv.Perm.mul_apply]
 · simp only [bK,Equiv.Perm.mul_apply,Equiv.coe_fn_mk,Fin.cons_succ]
   by_cases htk:t.1< k
   · have h1:(⟨k+1,hk⟩:Fin (i+1)).succAbove t=t.castSucc:=
       Fin.succAbove_of_castSucc_lt _ _ (by show t.1< k+1; omega)
     have h2:(⟨k,by omega⟩:Fin (i+1)).succAbove t=t.castSucc:=
       Fin.succAbove_of_castSucc_lt _ _ (by show t.1< k; omega)
     rw [h1,h2,Equiv.swap_apply_of_ne_of_ne]
     · intro h; have:=congrArg Fin.val h; dsimp at this; omega
     · intro h; have:=congrArg Fin.val h; dsimp at this; omega
   · by_cases hteq:t.1=k
     · have h1:(⟨k+1,hk⟩:Fin (i+1)).succAbove t=t.castSucc:=
         Fin.succAbove_of_castSucc_lt _ _ (by show t.1< k+1; omega)
       have h2:(⟨k,by omega⟩:Fin (i+1)).succAbove t=t.succ:=
         Fin.succAbove_of_le_castSucc _ _ (by show k≤t.1; omega)
       have ht1:t.castSucc=(⟨k,by omega⟩:Fin (i+1)):=Fin.ext hteq
       have ht2:t.succ=(⟨k+1,hk⟩:Fin (i+1)):=Fin.ext (by dsimp; omega)
       rw [h1,h2,ht1,ht2,Equiv.swap_apply_right]
     · have h1:(⟨k+1,hk⟩:Fin (i+1)).succAbove t=t.succ:=
         Fin.succAbove_of_le_castSucc _ _ (by show k+1≤t.1; omega)
       have h2:(⟨k,by omega⟩:Fin (i+1)).succAbove t=t.succ:=
         Fin.succAbove_of_le_castSucc _ _ (by show k≤t.1; omega)
       rw [h1,h2,Equiv.swap_apply_of_ne_of_ne]
       · intro h; have:=congrArg Fin.val h; dsimp at this; omega
       · intro h; have:=congrArg Fin.val h; dsimp at this; omega
lemma fD {i:ℕ} (a:Fin (i+1)) :
   Equiv.Perm.sign (bK a)=(-1:ℤˣ)^a.1:=by
 rcases a with ⟨k,hk⟩
 induction k with
|zero=>
   change Equiv.Perm.sign (bK (0:Fin (i+1)))=1
   rw [ip,map_one]
|succ k ih=>
   rw [iq k hk,map_mul,ih (by omega),Equiv.Perm.sign_swap]
   · rw [pow_succ,mul_comm]
   · intro h; have:=congrArg Fin.val h; dsimp at this; omega
def aN {i:ℕ} (π:Equiv.Perm (Fin i)):Equiv.Perm (Fin (i+1)) where
 toFun:=Fin.cons 0 (fun t=>(π t).succ)
 invFun:=Fin.cons 0 (fun t=>(π.symm t).succ)
 left_inv x:=Fin.cases rfl (fun t=>by simp) x
 right_inv x:=Fin.cases rfl (fun t=>by simp) x
lemma gf {i:ℕ}:aN (1:Equiv.Perm (Fin i))=1:=by
 apply Equiv.Perm.ext; intro x
 refine Fin.cases (by simp [aN]) (fun t=>by simp [aN]) x
lemma gg {i:ℕ} (σ τ:Equiv.Perm (Fin i)) :
   aN (σ*τ)=aN σ*aN τ:=by
 apply Equiv.Perm.ext; intro x
 refine Fin.cases (by simp [aN]) (fun t=>by simp [aN]) x
lemma fJ {i:ℕ} (x y:Fin i) :
   aN (Equiv.swap x y)=Equiv.swap x.succ y.succ:=by
 apply Equiv.Perm.ext; intro z
 refine Fin.cases ?_ (fun t=>?_) z
 · simp only [aN,Equiv.coe_fn_mk,Fin.cons_zero]
   symm
   exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm
 · simp only [aN,Equiv.coe_fn_mk,Fin.cons_succ]
   by_cases htx:t=x
   · subst htx; simp
   · by_cases hty:t=y
     · subst hty; simp
     · rw [Equiv.swap_apply_of_ne_of_ne htx hty,
           Equiv.swap_apply_of_ne_of_ne (fun h=>htx (Fin.succ_inj.mp h))
             (fun h=>hty (Fin.succ_inj.mp h))]
lemma fG {i:ℕ} (π:Equiv.Perm (Fin i)) :
   Equiv.Perm.sign (aN π)=Equiv.Perm.sign π:=by
 induction π using Equiv.Perm.swap_induction_on with
|one=>rw [gf,map_one,map_one]
|swap_mul f x y hxy ih=>
   rw [gg,fJ,map_mul,map_mul,ih,
       Equiv.Perm.sign_swap hxy,Equiv.Perm.sign_swap (fun h=>hxy (Fin.succ_inj.mp h))]
lemma fF {i:ℕ} (π:Equiv.Perm (Fin (i+1))) (π₀:Equiv.Perm (Fin i))
   (a b:Fin (i+1)) (hab:π a=b)
   (hs:∀t:Fin i,π (a.succAbove t)=b.succAbove (π₀ t)) :
   Equiv.Perm.sign π=(-1:ℤˣ)^(a.1+b.1)*Equiv.Perm.sign π₀:=by
 have jc:(bK b)⁻¹*π*bK a=aN π₀:=by
   apply Equiv.Perm.ext
   intro x
   apply (bK b).injective
   simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.apply_symm_apply]
   refine Fin.cases ?_ (fun t=>?_) x
   · simp [bK,aN,hab]
   · simp [bK,aN,hs]
 have dy:π=bK b*aN π₀*(bK a)⁻¹:=by
   rw [← jc]; group
 rw [dy,map_mul,map_mul,map_inv,fD,fD,fG]
 have fR:((-1:ℤˣ)^a.1)⁻¹=(-1:ℤˣ)^a.1:=by rw [← inv_pow]; simp
 rw [fR,pow_add]
 ac_rfl
lemma bS {i r:ℕ} (e₁ e₂:Fin i ↪o Fin r)
   (gj:Set.range e₁=Set.range e₂):e₁=e₂:=by
 apply RelEmbedding.ext; intro t
 suffices h:∀n:ℕ,∀t:Fin i,t.1=n->e₁ t=e₂ t from h t.1 t rfl
 intro n
 induction n using Nat.strong_induction_on with
|h n ih=>
   intro t ht
   have h1:e₁ t∈Set.range e₂:=gj▸⟨t,rfl⟩
   rcases h1 with ⟨s,hs⟩
   rcases lt_trichotomy s t with hlt|rfl|hgt
   · have heq:=ih s.1 (by omega) s rfl
     rw [← heq] at hs
     exact absurd (e₁.injective hs) (ne_of_lt hlt)
   · exact hs.symm
   · have h2:e₂ t∈Set.range e₁:=gj.symm▸⟨t,rfl⟩
     rcases h2 with ⟨u,hu⟩
     have hut:t≤u:=by
       by_contra hlt'
       push Not at hlt'
       have heq:=ih u.1 (by omega) u rfl
       rw [heq] at hu
       exact absurd (e₂.injective hu) (ne_of_lt hlt')
     have hle:e₁ t≤e₁ u:=e₁.monotone hut
     rw [← hs,hu] at hle
     have hst:s≤t:=e₂.le_iff_le.mp hle
     exact absurd hst (not_le_of_gt hgt)
def al {r i:ℕ} (σ:Equiv.Perm (Fin r)) (S:Fs (Fin r)) (hS:S.card=i) :
   Equiv.Perm (Fin i):=
 let e1:Fin i ≃o S:=S.orderIsoOfFin hS
 let e2:Fin i ≃o (S.map σ.toEmbedding):=
   (S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])
 let hσ:S≃(S.map σ.toEmbedding):=
   { toFun:=fun x=>⟨σ x.1,Finset.mem_map.mpr ⟨x.1,x.2,rfl⟩⟩
     invFun:=fun y=>⟨σ⁻¹ y.1,by
       rcases Finset.mem_map.mp y.2 with ⟨x,hx,hxy⟩
       have:σ⁻¹ y.1=x:=by rw [← hxy]; exact σ.symm_apply_apply x
       exact this▸hx⟩
     left_inv:=fun x=>Subtype.ext (σ.symm_apply_apply x.1)
     right_inv:=fun y=>Subtype.ext (σ.apply_symm_apply y.1) }
 (e1.toEquiv.trans hσ).trans e2.toEquiv.symm
def ae {r i:ℕ} (σ:Equiv.Perm (Fin r)) (S:Fs (Fin r)) (hS:S.card=i):ℤˣ:=
 Equiv.Perm.sign (al σ S hS)
lemma bq {r i:ℕ} (σ:Equiv.Perm (Fin r)) {S₁ S₂:Fs (Fin r)}
   (hS₁:S₁.card=i) (hS₂:S₂.card=i) (h:S₁=S₂) :
   ae σ S₁ hS₁=ae σ S₂ hS₂:=by
 subst h; rfl
lemma dU {r i:ℕ} (S:Fs (Fin r)) (hS:S.card=i) :
   ae 1 S hS=1:=by
 have h1:al (1:Equiv.Perm (Fin r)) S hS=1:=by
   apply Equiv.Perm.ext; intro t
   dsimp [al]
   apply ((S.map (1:Equiv.Perm (Fin r)).toEmbedding).orderIsoOfFin _).injective
   rw [OrderIso.apply_symm_apply]
   have ey:S.map (1:Equiv.Perm (Fin r)).toEmbedding=S:=by
     ext x; simp only [Finset.mem_map,Equiv.coe_toEmbedding,Equiv.Perm.one_apply,exists_eq_right]
   apply Subtype.ext
   have dj:∀(T₁ T₂:Fs (Fin r)) (h₁:T₁.card=i) (h₂:T₂.card=i) (hT:T₁=T₂),
       ((T₁.orderIsoOfFin h₁ t):Fin r)=((T₂.orderIsoOfFin h₂ t):Fin r):=by
     intro T₁ T₂ h₁ h₂ hT; subst hT; rfl
   exact (dj _ _ _ hS ey).symm
 rw [ae,h1,map_one]
lemma dV {r i:ℕ} (τ σ:Equiv.Perm (Fin r)) (S:Fs (Fin r)) (hS:S.card=i) :
   ae (τ*σ) S hS =
     ae τ (S.map σ.toEmbedding) (by rw [Finset.card_map,hS]) *
     ae σ S hS:=by
 have cO:al (τ*σ) S hS =
     al τ (S.map σ.toEmbedding) (by rw [Finset.card_map,hS]) *
     al σ S hS:=by
   apply Equiv.Perm.ext; intro t
   dsimp [al]
   have ey:(S.map σ.toEmbedding).map τ.toEmbedding=S.map (τ*σ).toEmbedding:=by
     ext x
     simp only [Finset.mem_map,Equiv.coe_toEmbedding,Equiv.Perm.coe_mul,Function.comp_apply]
     constructor
     · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz,rfl⟩
     · rintro ⟨z,hz,rfl⟩; exact ⟨σ z,⟨z,hz,rfl⟩,rfl⟩
   have dj:∀(T₁ T₂:Fs (Fin r)) (h₁:T₁.card=i) (h₂:T₂.card=i) (hT:T₁=T₂)
       (a:T₁) (b:T₂),a.1=b.1->
       (T₁.orderIsoOfFin h₁).symm a=(T₂.orderIsoOfFin h₂).symm b:=by
     intro T₁ T₂ h₁ h₂ hT a b hab
     subst hT
     exact congrArg _ (Subtype.ext hab)
   apply dj (S.map (τ*σ).toEmbedding) ((S.map σ.toEmbedding).map τ.toEmbedding)
     (by rw [Finset.card_map,hS]) (by rw [Finset.card_map,Finset.card_map,hS]) ey.symm
   change τ (σ (S.orderIsoOfFin hS t).1) =
     τ (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])
       (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])).symm _)).1)
   simp
 rw [ae,ae,ae,cO,map_mul]
lemma cs {r i:ℕ} {S:Fs (Fin r)} (hS:S.card=i)
   {j:Fin r} (hj:j∉S) :
   let hS':(insert j S).card=i+1:=by rw [Finset.card_insert_of_notMem hj,hS]
   let pos:Fin (i+1):=⟨af S j,by
     have:af S j≤S.card:=Finset.card_le_card (Finset.filter_subset _ _)
     omega⟩
   (((insert j S).orderIsoOfFin hS' pos).1)=j ∧
   ∀t:Fin i,
     (((insert j S).orderIsoOfFin hS' (pos.succAbove t)).1) =
       ((S.orderIsoOfFin hS t).1):=by
 intro hS' pos
 let e:Fin (i+1) ≃o ↥(insert j S):=(insert j S).orderIsoOfFin hS'
 let e₀:Fin i ≃o ↥S:=S.orderIsoOfFin hS
 have lF:∀x y:Fin (i+1),x< y↔(e x:Fin r)<(e y:Fin r):=
   fun x y=>e.lt_iff_lt.symm
 have iw:(e pos:Fin r)=j:=by
   let a:Fin (i+1):=e.symm ⟨j,Finset.mem_insert_self j S⟩
   have jA:(e a:Fin r)=j:=congrArg Subtype.val (e.apply_symm_apply ⟨j,Finset.mem_insert_self j S⟩)
   have lz:a.1=af S j:=by
     have h1:(Finset.univ.filter (fun x:Fin (i+1)=>x< a)).card=a.1:=by
       have lS:Finset.univ.filter (fun x:Fin (i+1)=>x< a)=Finset.Iio a:=by
         ext x; simp
       rw [lS,Fin.card_Iio]
     rw [← h1]
     dsimp [af]
     refine Finset.card_bij (fun x _=>(e x:Fin r)) ?_ ?_ ?_
     · intro x hx
       have hxa:x< a:=(Finset.mem_filter.mp hx).2
       have hlt:(e x:Fin r)< j:=by
         have h:=(lF x a).mp hxa
         rw [jA] at h
         exact h
       have cJ:(e x:Fin r)∈S:=by
         rcases Finset.mem_insert.mp (e x).2 with hxj|hxS
         · exact absurd hxj (ne_of_lt hlt)
         · exact hxS
       exact Finset.mem_filter.mpr ⟨cJ,hlt⟩
     · intro x₁ _ x₂ _ h
       exact e.injective (Subtype.ext h)
     · intro y hy
       rcases Finset.mem_filter.mp hy with ⟨hyS,hylt⟩
       let x:=e.symm ⟨y,Finset.mem_insert_of_mem hyS⟩
       have lE:(e x:Fin r)=y:=congrArg Subtype.val (e.apply_symm_apply _)
       refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lF x a).mpr (by rw [lE,jA]; exact hylt)⟩,lE⟩
   have lY:pos=a:=Fin.ext lz.symm
   rw [lY,jA]
 refine ⟨iw,?_⟩
 let nQ:Fin i ↪o Fin r:=
   { toFun:=fun t=>(e (pos.succAbove t):Fin r)
     inj':=fun t₁ t₂ h=>Fin.succAbove_right_injective (e.injective (Subtype.ext h))
     map_rel_iff':=by
       intro t₁ t₂
       change (e (pos.succAbove t₁):Fin r)≤(e (pos.succAbove t₂):Fin r)↔t₁≤t₂
       rw [show ((e (pos.succAbove t₁):Fin r)≤(e (pos.succAbove t₂):Fin r)) ↔
           e (pos.succAbove t₁)≤e (pos.succAbove t₂) from Iff.rfl,e.le_iff_le]
       exact Fin.succAbove_le_succAbove_iff }
 let nP:Fin i ↪o Fin r:=
   { toFun:=fun t=>(e₀ t:Fin r)
     inj':=fun t₁ t₂ h=>e₀.injective (Subtype.ext h)
     map_rel_iff':=by
       intro t₁ t₂
       change (e₀ t₁:Fin r)≤(e₀ t₂:Fin r)↔t₁≤t₂
       exact e₀.le_iff_le }
 have gj:Set.range nQ=Set.range nP:=by
   ext y
   constructor
   · rintro ⟨t,rfl⟩
     have hne:(e (pos.succAbove t):Fin r)≠j:=by
       intro h
       have heq:=e.injective (Subtype.ext (h.trans iw.symm))
       exact Fin.succAbove_ne pos t heq
     have hyS:(e (pos.succAbove t):Fin r)∈S:=
       (Finset.mem_insert.mp (e (pos.succAbove t)).2).resolve_left hne
     exact ⟨e₀.symm ⟨_,hyS⟩,congrArg Subtype.val (e₀.apply_symm_apply ⟨_,hyS⟩)⟩
   · rintro ⟨t,rfl⟩
     let x:=e.symm ⟨(e₀ t:Fin r),Finset.mem_insert_of_mem (e₀ t).2⟩
     have mM:x≠pos:=by
       intro h
       have dj:(e x:Fin r)=j:=by rw [h,iw]
       have mO:(e x:Fin r)=(e₀ t:Fin r):=congrArg Subtype.val (e.apply_symm_apply _)
       exact hj (dj▸mO▸(e₀ t).2)
     obtain ⟨s,hs⟩:=Fin.exists_succAbove_eq mM
     exact ⟨s,by
       change (e (pos.succAbove s):Fin r)=(e₀ t:Fin r)
       rw [hs]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩
 have or:=bS nQ nP gj
 intro t
 exact congrFun (congrArg DFunLike.coe or) t
lemma fb {r i:ℕ} (σ:Equiv.Perm (Fin r)) {S:Fs (Fin r)}
   (hS:S.card=i) {j:Fin r} (hj:j∉S) :
   (-1:ℤˣ)^af S j *
     ae σ (insert j S) (by rw [Finset.card_insert_of_notMem hj,hS]) =
   (-1:ℤˣ)^af (S.map σ.toEmbedding) (σ j)*ae σ S hS:=by
 have hσj:σ j∉S.map σ.toEmbedding:=by
   intro h; rcases Finset.mem_map.mp h with ⟨x,hx,hxj⟩
   exact hj (σ.injective hxj▸hx)
 have iS:(insert j S).map σ.toEmbedding=insert (σ j) (S.map σ.toEmbedding):=by
   ext x; simp [Finset.mem_map]
 have hS1:(insert j S).card=i+1:=by rw [Finset.card_insert_of_notMem hj,hS]
 have hS2:(S.map σ.toEmbedding).card=i:=by rw [Finset.card_map,hS]
 have hS2':(insert (σ j) (S.map σ.toEmbedding)).card=i+1:=by
   rw [Finset.card_insert_of_notMem hσj,hS2]
 have hr1:=cs hS hj
 have hr2:=cs hS2 hσj
 let a:Fin (i+1):=⟨af S j,by
   have:af S j≤S.card:=Finset.card_le_card (Finset.filter_subset _ _)
   omega⟩
 let b:Fin (i+1):=⟨af (S.map σ.toEmbedding) (σ j),by
   have:af (S.map σ.toEmbedding) (σ j)≤(S.map σ.toEmbedding).card:=
     Finset.card_le_card (Finset.filter_subset _ _)
   omega⟩
 have jK:∀(T₁ T₂:Fs (Fin r)) (h₁:T₁.card=i+1) (h₂:T₂.card=i+1)
     (hT:T₁=T₂) (t:Fin (i+1)),
     ((T₁.orderIsoOfFin h₁ t:T₁):Fin r)=((T₂.orderIsoOfFin h₂ t:T₂):Fin r):=by
   intro T₁ T₂ h₁ h₂ hT t; subst hT; rfl
 have hab:al σ (insert j S) hS1 a=b:=by
   dsimp [al]
   apply (((insert j S).map σ.toEmbedding).orderIsoOfFin _).injective
   rw [OrderIso.apply_symm_apply]
   apply Subtype.ext
   change σ (((insert j S).orderIsoOfFin hS1 a).1) =
     ((((insert j S).map σ.toEmbedding).orderIsoOfFin _ b).1)
   rw [hr1.1,jK _ _ _ hS2' iS b,hr2.1]
 have hs:∀t:Fin i,al σ (insert j S) hS1 (a.succAbove t) =
     b.succAbove (al σ S hS t):=by
   intro t
   dsimp [al]
   apply (((insert j S).map σ.toEmbedding).orderIsoOfFin _).injective
   rw [OrderIso.apply_symm_apply]
   apply Subtype.ext
   change σ (((insert j S).orderIsoOfFin hS1 (a.succAbove t)).1) =
     ((((insert j S).map σ.toEmbedding).orderIsoOfFin _
       (b.succAbove (((S.map σ.toEmbedding).orderIsoOfFin hS2).symm _))).1)
   rw [hr1.2 t,jK _ _ _ hS2' iS,hr2.2]
   change σ ((S.orderIsoOfFin hS t).1) =
     (((S.map σ.toEmbedding).orderIsoOfFin hS2 (((S.map σ.toEmbedding).orderIsoOfFin hS2).symm _)).1)
   simp
 have iM:=fF (al σ (insert j S) hS1) (al σ S hS) a b hab hs
 change (-1:ℤˣ)^a.1*Equiv.Perm.sign (al σ (insert j S) hS1) =
   (-1:ℤˣ)^b.1*Equiv.Perm.sign (al σ S hS)
 rw [iM,pow_add]
 have hsq:(-1:ℤˣ)^a.1*(-1:ℤˣ)^a.1=1:=by rw [← mul_pow]; simp
 calc (-1:ℤˣ)^a.1*((-1:ℤˣ)^a.1*(-1:ℤˣ)^b.1*Equiv.Perm.sign (al σ S hS))
    =((-1:ℤˣ)^a.1*(-1:ℤˣ)^a.1)*((-1:ℤˣ)^b.1*Equiv.Perm.sign (al σ S hS)):=by ac_rfl
   _=(-1:ℤˣ)^b.1*Equiv.Perm.sign (al σ S hS):=by rw [hsq,one_mul]
def ai {E V:Type} {r i:ℕ} (σ:Equiv.Perm (Fin r)) (f:ar E V r i):ar E V r i:=
 ⟨fun j=>f.1 (σ⁻¹ j),by
   have ey:aa (fun j=>f.1 (σ⁻¹ j))=(aa f.1).map σ.toEmbedding:=by
     ext j
     dsimp only [aa]
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
       Equiv.coe_toEmbedding]
     constructor
     · intro hj; exact ⟨σ⁻¹ j,hj,σ.apply_symm_apply j⟩
     · rintro ⟨x,hx,rfl⟩; simpa using hx
   rw [ey,Finset.card_map,f.2]⟩
lemma cb {E V:Type} {r i:ℕ} (σ:Equiv.Perm (Fin r)) (f:ar E V r i) :
   aa (ai σ f).1=(aa f.1).map σ.toEmbedding:=by
 ext j
 unfold aa ai
 simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Equiv.coe_toEmbedding]
 constructor
 · intro hj; exact ⟨σ⁻¹ j,hj,σ.apply_symm_apply j⟩
 · rintro ⟨x,hx,rfl⟩; simpa using hx
lemma bu {E V:Type} {r i:ℕ} (f:ar E V r i) :
   ai 1 f=f:=by
 apply Subtype.ext; funext j; rfl
lemma bv {E V:Type} {r i:ℕ} (τ σ:Equiv.Perm (Fin r)) (f:ar E V r i) :
   ai (τ*σ) f=ai τ (ai σ f):=by
 apply Subtype.ext; funext j; rfl
def ac {E V:Type} {r i:ℕ} (g:ar E V r i) (j:Fin r) (hj:¬(g.1 j).isLeft)
   (e:E):ar E V r (i+1):=
 ⟨Function.update g.1 j (Sum.inl e),by
   have np:j∉aa g.1:=by simp [aa,hj]
   have mi:aa (Function.update g.1 j (Sum.inl e))=insert j (aa g.1):=by
     ext t
     by_cases htj:t=j
     · subst htj; simp [aa]
     · simp [aa,htj]
   rw [mi,Finset.card_insert_of_notMem np,g.2]⟩
lemma bx {E V:Type} {r i:ℕ} (g:ar E V r i) (j:Fin r)
   (hj:¬(g.1 j).isLeft) (e:E) :
   aa (ac g j hj e).1=insert j (aa g.1):=by
 ext t
 unfold aa ac
 by_cases htj:t=j
 · subst htj; simp
 · simp [htj]
end KoszulSigns
section TensorAndSymComplex
variable (L:Type*) [CommRing L] [Algebra ℂ L]
abbrev be (E V:Type) (r i:ℕ):Type _:=
 ar E V r i->L
def bP {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) :
   be L E V r (i+1) →ₗ[L] be L E V r i where
 toFun u g:=
   ∑j:Fin r,
     match hg:g.1 j with
    |Sum.inl _=>0
    |Sum.inr v=>
       ((-1:L)^af (aa g.1) j) *
         ∑e:E,φ v e*u (ac g j (by rw [hg]; simp) e)
 map_add' u₁ u₂:=by
   funext g
   simp only [Pi.add_apply,← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   split
   · simp
   · simp [mul_add,Finset.sum_add_distrib]
 map_smul' c u:=by
   funext g
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   split
   · simp
   · rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun e _=>by ring
def aB {E V:Type} {r i:ℕ} (σ:Equiv.Perm (Fin r)) :
   be L E V r i →ₗ[L] be L E V r i where
 toFun u f:=ap L (ae σ⁻¹ (aa f.1) f.2)*u (ai σ⁻¹ f)
 map_add' _ _:=by funext f; simp [mul_add]
 map_smul' c u:=by funext f; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring
lemma jP {E V:Type} {r i:ℕ} (u:be L E V r i) :
   aB L (1:Equiv.Perm (Fin r)) u=u:=by
 funext f
 dsimp [aB]
 rw [inv_one,dU,aM,one_mul,bu]
lemma gb {E V:Type} {r i:ℕ} (τ σ:Equiv.Perm (Fin r)) (u:be L E V r i) :
   aB L (τ*σ) u=aB L τ (aB L σ u):=by
 funext f
 dsimp [aB]
 rw [_root_.mul_inv_rev,dV,br,bv]
 have gV:=bq σ⁻¹ (S₁:=(aa f.1).map τ⁻¹.toEmbedding)
   (S₂:=aa (ai τ⁻¹ f).1) (by rw [Finset.card_map,f.2]) (ai τ⁻¹ f).2
   (cb τ⁻¹ f).symm
 rw [gV]
 ring
lemma dZ {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (σ:Equiv.Perm (Fin r)) (u:be L E V r (i+1)) :
   bP L φ r i (aB L σ u)=aB L σ (bP L φ r i u):=by
 funext g
 dsimp [bP,aB]
 rw [Finset.mul_sum]
 rw [← Equiv.sum_comp σ]
 refine Finset.sum_congr rfl fun j _=>?_
 have kK:(ai σ⁻¹ g).1 j=g.1 (σ j):=by simp [ai]
 split
 · rename_i e₀ hgj
   have gm:(ai σ⁻¹ g).1 j=Sum.inl e₀:=by rw [kK,hgj]
   split
   · simp
   · rename_i _ ha; rw [gm] at ha; cases ha
 · rename_i v hgj
   have gm:(ai σ⁻¹ g).1 j=Sum.inr v:=by rw [kK,hgj]
   split
   · rename_i _ ha; rw [gm] at ha; cases ha
   · rename_i v' ha; rw [gm] at ha; injection ha with hv'; subst hv'
     simp only [Finset.mul_sum]
     refine Finset.sum_congr rfl fun e _=>?_
     have kq:ai σ⁻¹ (ac g (σ j) (by rw [hgj]; simp) e) =
         ac (ai σ⁻¹ g) j (by rw [gm]; simp) e:=by
       apply Subtype.ext
       funext t
       change (Function.update g.1 (σ j) (Sum.inl e)) (σ t) =
         Function.update (fun s=>g.1 (σ s)) j (Sum.inl e) t
       by_cases htj:t=j
       · subst htj; simp
       · have hne:σ t≠σ j:=fun h=>htj (σ.injective h)
         simp [Function.update,htj,hne]
     rw [kq]
     have iL:=fb σ⁻¹ g.2 (j:=σ j) (by simp [aa,hgj])
     have lx:=bq σ⁻¹
       (S₁:=aa (ac g (σ j) (by rw [hgj]; simp) e).1)
       (S₂:=insert (σ j) (aa g.1))
       (ac g (σ j) (by rw [hgj]; simp) e).2
       (by rw [Finset.card_insert_of_notMem (by simp [aa,hgj]),g.2])
       (bx g (σ j) (by rw [hgj]; simp) e)
     have kC:af ((aa g.1).map σ⁻¹.toEmbedding) (σ⁻¹ (σ j)) =
         af (aa (ai σ⁻¹ g).1) j:=by
       rw [← cb σ⁻¹ g]
       exact congrArg (af _) (by rw [Equiv.Perm.inv_def]; exact σ.symm_apply_apply j)
     rw [kC] at iL
     have kY:=congrArg (ap L) iL
     simp only [br,io,aO] at kY
     rw [lx]
     calc (-1:L)^af (aa g.1) (σ j) *
             (φ v e*(ap L (ae σ⁻¹ (insert (σ j) (aa g.1)) _) *
               u (ac (ai σ⁻¹ g) j (by rw [gm]; simp) e)))
        =((-1:L)^af (aa g.1) (σ j) *
             ap L (ae σ⁻¹ (insert (σ j) (aa g.1)) _)) *
             (φ v e*u (ac (ai σ⁻¹ g) j (by rw [gm]; simp) e)):=by ring
       _=((-1:L)^af (aa (ai σ⁻¹ g).1) j *
             ap L (ae σ⁻¹ (aa g.1) g.2)) *
             (φ v e*u (ac (ai σ⁻¹ g) j (by rw [gm]; simp) e)):=by rw [kY]
       _=ap L (ae σ⁻¹ (aa g.1) g.2) *
             ((-1:L)^af (aa (ai σ⁻¹ g).1) j *
               (φ v e*u (ac (ai σ⁻¹ g) j (by rw [gm]; simp) e))):=by ring
def SymMod (E V:Type) (r i:ℕ):Submodule L (be L E V r i) where
 carrier:={ u|∀σ:Equiv.Perm (Fin r),aB L σ u=u }
 zero_mem' σ:=map_zero _
 add_mem' {u v} hu hv σ:=by rw [map_add,hu σ,hv σ]
 smul_mem' c {u} hu σ:=by rw [map_smul,hu σ]
noncomputable def reynoldsT (E V:Type) (r i:ℕ) :
   be L E V r i →ₗ[L] SymMod L E V r i where
 toFun u:=
   ⟨algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Equiv.Perm (Fin r),aB L σ u,by
     intro τ
     rw [map_smul,map_sum]
     congr 1
     simp_rw [← gb]
     exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ=>aB L σ u)⟩
 map_add' u v:=Subtype.ext (by simp [Finset.sum_add_distrib])
 map_smul' c u:=Subtype.ext (by
   simp only [RingHom.id_apply,map_smul,← Finset.smul_sum]
   exact smul_comm _ c _)
lemma bj {E V:Type} {r i:ℕ} (u:SymMod L E V r i) :
   reynoldsT L E V r i u.1=u:=by
 apply Subtype.ext
 change algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Equiv.Perm (Fin r),aB L σ u.1=u.1
 have ew:(∑σ:Equiv.Perm (Fin r),aB L σ u.1)=(Nat.factorial r:ℕ)•u.1:=by
   calc ∑σ:Equiv.Perm (Fin r),aB L σ u.1
      =∑_σ:Equiv.Perm (Fin r),u.1:=Finset.sum_congr rfl fun σ _=>u.2 σ
     _=Fintype.card (Equiv.Perm (Fin r))•u.1:=by simp
     _=(Nat.factorial r:ℕ)•u.1:=by rw [Fintype.card_perm,Fintype.card_fin]
 rw [ew,← Nat.cast_smul_eq_nsmul L,smul_smul]
 have h1:algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)*(Nat.factorial r:L)=1:=by
   have fx:(Nat.factorial r:L)=algebraMap ℂ L (Nat.factorial r:ℂ):=by simp
   have hne:(Nat.factorial r:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
   rw [fx,← map_mul,inv_mul_cancel₀ hne,map_one]
 rw [h1,one_smul]
def diffSym {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) :
   SymMod L E V r (i+1) →ₗ[L] SymMod L E V r i where
 toFun u:=⟨bP L φ r i u.1,fun σ=>by rw [← dZ,u.2 σ]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma fm {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (u:be L E V r (i+1)) :
   diffSym L φ r i (reynoldsT L E V r (i+1) u)=reynoldsT L E V r i (bP L φ r i u):=by
 apply Subtype.ext
 change bP L φ r i (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ,aB L σ u) =
   algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ,aB L σ (bP L φ r i u)
 rw [map_smul,map_sum]
 congr 1
 refine Finset.sum_congr rfl fun σ _=>dZ L φ r i σ u
end TensorAndSymComplex
section FunctorialityAndHomotopy
variable (L:Type*) [CommRing L] [Algebra ℂ L]
def ab {E₁ V₁ E₂ V₂:Type} (FE:E₂->E₁->L) (FV:V₂->V₁->L) :
   (E₂⊕V₂)->(E₁⊕V₁)->L
|Sum.inl e₂,Sum.inl e₁=>FE e₂ e₁
|Sum.inr v₂,Sum.inr v₁=>FV v₂ v₁
|_,_=>0
def eX {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:E₂->E₁->L) (FV:V₂->V₁->L) (r i:ℕ) :
   be L E₁ V₁ r i →ₗ[L] be L E₂ V₂ r i where
 toFun u g:=∑f:ar E₁ V₁ r i,(∏j:Fin r,ab L FE FV (g.1 j) (f.1 j))*u f
 map_add' _ _:=by funext g; simp [mul_add,Finset.sum_add_distrib]
 map_smul' c u:=by
   funext g; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun f _=>by ring
lemma bf {E₁ V₁ E₂ V₂:Type}
   (FE:E₂->E₁->L) (FV:V₂->V₁->L) (x:E₂⊕V₂) (y:E₁⊕V₁)
   (h:x.isLeft≠y.isLeft):ab L FE FV x y=0:=by
 cases x <;> cases y <;> simp_all [ab]
lemma aW {E₁ V₁ E₂ V₂:Type} {r:ℕ}
   (FE:E₂->E₁->L) (FV:V₂->V₁->L) (g:Fin r->E₂⊕V₂) (f:Fin r->E₁⊕V₁)
   (h:aa g≠aa f) :
   (∏j:Fin r,ab L FE FV (g j) (f j))=0:=by
 have hex:∃j:Fin r,(g j).isLeft≠(f j).isLeft:=by
   by_contra dz
   push Not at dz
   apply h
   ext j; simp [aa,dz j]
 rcases hex with ⟨j,hj⟩
 exact Finset.prod_eq_zero (Finset.mem_univ j) (bf L FE FV _ _ hj)
lemma jl {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:E₂->E₁->L) (FV:V₂->V₁->L) (r i:ℕ) (σ:Equiv.Perm (Fin r))
   (u:be L E₁ V₁ r i) :
   eX L FE FV r i (aB L σ u)=aB L σ (eX L FE FV r i u):=by
 funext g
 dsimp [eX,aB]
 rw [Finset.mul_sum]
 let nR:ar E₁ V₁ r i≃ar E₁ V₁ r i:=
   { toFun:=ai σ
     invFun:=ai σ⁻¹
     left_inv:=fun f=>by rw [← bv,inv_mul_cancel,bu]
     right_inv:=fun f=>by rw [← bv,mul_inv_cancel,bu] }
 rw [← Equiv.sum_comp nR]
 refine Finset.sum_congr rfl fun f _=>?_
 dsimp [nR]
 rw [← bv,inv_mul_cancel,bu]
 have dK:(∏j:Fin r,ab L FE FV (g.1 j) ((ai σ f).1 j)) =
     ∏j:Fin r,ab L FE FV ((ai σ⁻¹ g).1 j) (f.1 j):=by
   rw [← Equiv.prod_comp σ]
   refine Finset.prod_congr rfl fun j _=>by simp [ai]
 rw [dK]
 by_cases hlp:aa (ai σ⁻¹ g).1=aa f.1
 · have hlp':aa g.1=aa (ai σ f).1:=by
     have h1:=congrArg (Finset.map σ.toEmbedding) hlp
     rw [cb] at h1
     rw [cb]
     have dW:((aa g.1).map σ⁻¹.toEmbedding).map σ.toEmbedding=aa g.1:=by
       ext x; simp only [Finset.mem_map,Equiv.coe_toEmbedding]
       constructor
       · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩; simpa using hz
       · intro hx; exact ⟨σ⁻¹ x,⟨x,hx,rfl⟩,σ.apply_symm_apply x⟩
     rw [dW] at h1
     exact h1
   have iM:=bq σ⁻¹ (S₁:=aa (ai σ f).1) (S₂:=aa g.1)
     (ai σ f).2 g.2 hlp'.symm
   rw [iM]; ring
 · rw [aW L FE FV _ _ hlp,zero_mul,zero_mul,mul_zero]
lemma jF {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (u:be L E V r i) :
   eX L (1:Matrix E E L) (1:Matrix V V L) r i u=u:=by
 funext g
 dsimp [eX]
 rw [Finset.sum_eq_single g]
 · have h1:(∏j:Fin r,ab L (1:Matrix E E L) (1:Matrix V V L) (g.1 j) (g.1 j))=1:=
     Finset.prod_eq_one fun j _=>by cases g.1 j <;> simp [ab,Matrix.one_apply]
   rw [h1,one_mul]
 · intro f _ hne
   have hex:∃j:Fin r,g.1 j≠f.1 j:=by
     by_contra dz; push Not at dz
     exact hne (Subtype.ext (funext fun j=>(dz j).symm))
   rcases hex with ⟨j,hj⟩
   have h0:ab L (1:Matrix E E L) (1:Matrix V V L) (g.1 j) (f.1 j)=0:=by
     cases hg:g.1 j <;> cases hf:f.1 j <;> simp_all [ab,Matrix.one_apply]
   rw [Finset.prod_eq_zero (Finset.mem_univ j) h0,zero_mul]
 · intro ba; exact absurd (Finset.mem_univ g) ba
lemma jR {E₁ V₁ E₂ V₂ E₃ V₃:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   [Fintype E₃] [DecidableEq E₃] [Fintype V₃] [DecidableEq V₃]
   (GE:Matrix E₃ E₂ L) (GV:Matrix V₃ V₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (r i:ℕ) (u:be L E₁ V₁ r i) :
   eX L GE GV r i (eX L FE FV r i u)=eX L (GE*FE) (GV*FV) r i u:=by
 funext h
 dsimp [eX]
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun f _=>?_
 have nz :
     (∑g:ar E₂ V₂ r i,
       (∏j:Fin r,ab L GE GV (h.1 j) (g.1 j)) *
       (∏j:Fin r,ab L FE FV (g.1 j) (f.1 j))) =
     ∏j:Fin r,ab L (GE*FE) (GV*FV) (h.1 j) (f.1 j):=by
   have ka:∀g:Fin r->E₂⊕V₂,
       (∏j:Fin r,ab L GE GV (h.1 j) (g j)) *
       (∏j:Fin r,ab L FE FV (g j) (f.1 j)) =
       ∏j:Fin r,(ab L GE GV (h.1 j) (g j)*ab L FE FV (g j) (f.1 j)):=
     fun g=>(Finset.prod_mul_distrib).symm
   have nr :
       (∑g:ar E₂ V₂ r i,
         ∏j:Fin r,(ab L GE GV (h.1 j) (g.1 j)*ab L FE FV (g.1 j) (f.1 j))) =
       ∑g:Fin r->E₂⊕V₂,
         ∏j:Fin r,(ab L GE GV (h.1 j) (g j)*ab L FE FV (g j) (f.1 j)):=by
     have dJ :
         (∑g:ar E₂ V₂ r i,
           ∏j:Fin r,(ab L GE GV (h.1 j) (g.1 j)*ab L FE FV (g.1 j) (f.1 j))) =
         ∑g∈Finset.univ.filter (fun g:Fin r->E₂⊕V₂=>(aa g).card=i),
           ∏j:Fin r,(ab L GE GV (h.1 j) (g j)*ab L FE FV (g j) (f.1 j)):=
       Finset.sum_bij (fun g _=>g.1)
         (fun g _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.2⟩)
         (fun _ _ _ _ heq=>Subtype.ext heq)
         (fun g hg=>⟨⟨g,(Finset.mem_filter.mp hg).2⟩,Finset.mem_univ _,rfl⟩)
         (fun _ _=>rfl)
     rw [dJ]
     refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg=>?_
     have kU:(aa g).card≠i:=by simpa using hg
     have md:aa h.1≠aa g:=fun heq=>kU (heq▸h.2)
     rw [Finset.prod_mul_distrib,aW L GE GV _ _ md,zero_mul]
   simp_rw [ka]
   rw [nr]
   symm
   calc ∏j:Fin r,ab L (GE*FE) (GV*FV) (h.1 j) (f.1 j)
      =∏j:Fin r,∑x:E₂⊕V₂,
           ab L GE GV (h.1 j) x*ab L FE FV x (f.1 j):=by
         refine Finset.prod_congr rfl fun j _=>?_
         rw [Fintype.sum_sum_type]
         cases hh:h.1 j <;> cases hf:f.1 j <;> simp [ab,Matrix.mul_apply]
     _=∑g:Fin r->E₂⊕V₂,
           ∏j:Fin r,(ab L GE GV (h.1 j) (g j)*ab L FE FV (g j) (f.1 j)):=
         Fintype.prod_sum (fun j x=>ab L GE GV (h.1 j) x*ab L FE FV x (f.1 j))
 calc ∑g:ar E₂ V₂ r i,
       (∏j:Fin r,ab L GE GV (h.1 j) (g.1 j)) *
       ((∏j:Fin r,ab L FE FV (g.1 j) (f.1 j))*u f)
    =(∑g:ar E₂ V₂ r i,
         (∏j:Fin r,ab L GE GV (h.1 j) (g.1 j)) *
         (∏j:Fin r,ab L FE FV (g.1 j) (f.1 j)))*u f:=by
       rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _=>by ring
   _=(∏j:Fin r,ab L (GE*FE) (GV*FV) (h.1 j) (f.1 j))*u f:=by rw [nz]
lemma gG {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (φ₁:Matrix V₁ E₁ L) (φ₂:Matrix V₂ E₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (en:φ₂*FE=FV*φ₁)
   (r i:ℕ) (u:be L E₁ V₁ r (i+1)) :
   bP L φ₂ r i (eX L FE FV r (i+1) u)=eX L FE FV r i (bP L φ₁ r i u):=by
 funext g
 dsimp [bP,eX]
 have kZ :
     (∑j:Fin r,
       match hg:g.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v₂=>
         ((-1:L)^af (aa g.1) j) *
           ∑e₂:E₂,φ₂ v₂ e₂ *
             ∑f:ar E₁ V₁ r (i+1),
               (∏t:Fin r,ab L FE FV ((ac g j (by rw [hg]; simp) e₂).1 t) (f.1 t))*u f) =
     ∑j:Fin r,∑f:ar E₁ V₁ r (i+1),
       match hg:g.1 j,hf:f.1 j with
      |Sum.inr v₂,Sum.inl e₁=>
         ((-1:L)^af (aa g.1) j) *
           (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t)) *
           ((φ₂*FE) v₂ e₁)*u f
      |_,_=>0:=by
   refine Finset.sum_congr rfl fun j _=>?_
   split
   · rename_i e₀ hg
     symm
     refine Finset.sum_eq_zero fun f _=>?_
     split
     · rename_i _ _ hg' _; rw [hg] at hg'; cases hg'
     · rfl
   · rename_i v₂ hg
     simp_rw [Finset.mul_sum]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun f _=>?_
     split
     · rename_i v₂' e₁ hg' hf
       rw [hg] at hg'; injection hg' with hg'; subst hg'
       simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
       refine Finset.sum_congr rfl fun e₂ _=>?_
       rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
       have da:(ac g j (by rw [hg]; simp) e₂).1 j=Sum.inl e₂:=by simp [ac]
       have her:(∏t∈Finset.univ.erase j,
           ab L FE FV ((ac g j (by rw [hg]; simp) e₂).1 t) (f.1 t)) =
           ∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t):=
         Finset.prod_congr rfl fun t ht=>by
           simp [ac,Finset.ne_of_mem_erase ht]
       rw [da,hf,her]
       change (-1:L)^af (aa g.1) j *
         (φ₂ v₂ e₂*((FE e₂ e₁*∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t))*u f))=_
       ring
     · rename_i ba
       refine Finset.sum_eq_zero fun e₂ _=>?_
       cases hf:f.1 j with
      |inl e₁=>exact (ba v₂ e₁ hg hf).elim
      |inr v₁=>
         have da:(ac g j (by rw [hg]; simp) e₂).1 j=Sum.inl e₂:=by simp [ac]
         have h0:ab L FE FV (Sum.inl e₂) (Sum.inr v₁)=0:=rfl
         have hp0:(∏t:Fin r,ab L FE FV ((ac g j (by rw [hg]; simp) e₂).1 t) (f.1 t))=0:=
           Finset.prod_eq_zero (Finset.mem_univ j) (by rw [da,hf]; exact h0)
         rw [hp0,zero_mul,mul_zero,mul_zero]
 have kX :
     (∑f₀:ar E₁ V₁ r i,
       (∏t:Fin r,ab L FE FV (g.1 t) (f₀.1 t)) *
         ∑j:Fin r,
           match hf₀:f₀.1 j with
          |Sum.inl _=>(0:L)
          |Sum.inr v₁=>
             ((-1:L)^af (aa f₀.1) j) *
               ∑e₁:E₁,φ₁ v₁ e₁*u (ac f₀ j (by rw [hf₀]; simp) e₁)) =
     ∑j:Fin r,∑f:ar E₁ V₁ r (i+1),
       match hg:g.1 j,hf:f.1 j with
      |Sum.inr v₂,Sum.inl e₁=>
         ((-1:L)^af (aa g.1) j) *
           (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t)) *
           ((FV*φ₁) v₂ e₁)*u f
      |_,_=>0:=by
   have mR :
       (∑f₀:ar E₁ V₁ r i,
         (∏t:Fin r,ab L FE FV (g.1 t) (f₀.1 t)) *
           ∑j:Fin r,
             match hf₀:f₀.1 j with
            |Sum.inl _=>(0:L)
            |Sum.inr v₁=>
               ((-1:L)^af (aa f₀.1) j) *
                 ∑e₁:E₁,φ₁ v₁ e₁*u (ac f₀ j (by rw [hf₀]; simp) e₁)) =
       ∑j:Fin r,∑f₀:ar E₁ V₁ r i,
         (∏t:Fin r,ab L FE FV (g.1 t) (f₀.1 t)) *
           match hf₀:f₀.1 j with
          |Sum.inl _=>(0:L)
          |Sum.inr v₁=>
             ((-1:L)^af (aa f₀.1) j) *
               ∑e₁:E₁,φ₁ v₁ e₁*u (ac f₀ j (by rw [hf₀]; simp) e₁):=by
     conv_lhs=>
       arg 2; ext f₀
       rw [Finset.mul_sum]
     exact Finset.sum_comm
   rw [mR]
   refine Finset.sum_congr rfl fun j _=>?_
   cases hg:g.1 j with
  |inl e₂=>
     have hr0:(∑f:ar E₁ V₁ r (i+1),
         match hg':(Sum.inl e₂:E₂⊕V₂),hf:f.1 j with
        |Sum.inr v₂,Sum.inl e₁=>
           ((-1:L)^af (aa g.1) j) *
             (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t)) *
             ((FV*φ₁) v₂ e₁)*u f
        |_,_=>(0:L))=0:=Finset.sum_const_zero
     rw [hr0]
     refine Finset.sum_eq_zero fun f₀ _=>?_
     split
     · simp
     · rename_i v₁ hf₀
       have hp0:(∏t:Fin r,ab L FE FV (g.1 t) (f₀.1 t))=0:=
         Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hg,hf₀]; rfl)
       rw [hp0,zero_mul]
  |inr v₂=>
     let G:ar E₁ V₁ r (i+1)->L:=fun f=>
       match hf:f.1 j with
      |Sum.inl e₁=>
         ((-1:L)^af (aa g.1) j) *
           (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t)) *
           ((FV*φ₁) v₂ e₁)*u f
      |Sum.inr _=>0
     have nN:(∑f:ar E₁ V₁ r (i+1),
         match hg':(Sum.inr v₂:E₂⊕V₂),hf:f.1 j with
        |Sum.inr v₂',Sum.inl e₁=>
           ((-1:L)^af (aa g.1) j) *
             (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f.1 t)) *
             ((FV*φ₁) v₂' e₁)*u f
        |_,_=>(0:L))=∑f:ar E₁ V₁ r (i+1),G f:=
       Finset.sum_congr rfl fun f _=>by dsimp [G]; cases f.1 j <;> rfl
     rw [nN]
     have lj :
         (∑f₀:ar E₁ V₁ r i,
           (∏t:Fin r,ab L FE FV (g.1 t) (f₀.1 t)) *
             match hf₀:f₀.1 j with
            |Sum.inl _=>(0:L)
            |Sum.inr v₁=>
               ((-1:L)^af (aa f₀.1) j) *
                 ∑e₁:E₁,φ₁ v₁ e₁*u (ac f₀ j (by rw [hf₀]; simp) e₁)) =
         ∑f₀:ar E₁ V₁ r i,
           ∑e₁:E₁,
             match hf₀:f₀.1 j with
            |Sum.inl _=>(0:L)
            |Sum.inr v₁=>
               ((-1:L)^af (aa g.1) j) *
                 (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (f₀.1 t)) *
                 (FV v₂ v₁*φ₁ v₁ e₁)*u (ac f₀ j (by rw [hf₀]; simp) e₁):=by
       refine Finset.sum_congr rfl fun f₀ _=>?_
       split
       · simp
       · rename_i v₁ hf₀
         by_cases hlp:aa g.1=aa f₀.1
         · rw [← hlp,Finset.mul_sum,Finset.mul_sum]
           refine Finset.sum_congr rfl fun e₁ _=>?_
           have mY:ab L FE FV (g.1 j) (f₀.1 j)=FV v₂ v₁:=by rw [hg,hf₀]; rfl
           rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),mY]
           ring
         · rw [aW L FE FV _ _ hlp,zero_mul]
           symm
           refine Finset.sum_eq_zero fun e₁ _=>?_
           have hex:∃t∈Finset.univ.erase j,(g.1 t).isLeft≠(f₀.1 t).isLeft:=by
             by_contra dz
             push Not at dz
             apply hlp
             ext t
             by_cases htj:t=j
             · subst htj; simp [aa,hg,hf₀]
             · simp [aa,dz t (Finset.mem_erase.mpr ⟨htj,Finset.mem_univ t⟩)]
           rcases hex with ⟨t,ht,hne⟩
           rw [Finset.prod_eq_zero ht (bf L FE FV _ _ hne),
               mul_zero,zero_mul,zero_mul]
     rw [lj]
     rw [← Fintype.sum_prod_type']
     have mG:(∑f:ar E₁ V₁ r (i+1),G f) =
         ∑p:ar E₁ V₁ r (i+1)×V₁,
           match hf:p.1.1 j with
          |Sum.inl e₁=>
             ((-1:L)^af (aa g.1) j) *
               (∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (p.1.1 t)) *
               (FV v₂ p.2*φ₁ p.2 e₁)*u p.1
          |Sum.inr _=>0:=by
       symm
       rw [Fintype.sum_prod_type]
       refine Finset.sum_congr rfl fun f _=>?_
       dsimp [G]
       cases hf:f.1 j with
      |inr _=>simp
      |inl e₁=>
         simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
     rw [mG]
     rw [← Finset.sum_subset (Finset.filter_subset (fun p:ar E₁ V₁ r i×E₁=>¬(p.1.1 j).isLeft) Finset.univ)
           (fun p _ hp=>by
             have hL:(p.1.1 j).isLeft:=by simpa using hp
             split
             · rfl
             · rename_i _ hf₀; simp [hf₀] at hL)]
     rw [← Finset.sum_subset (Finset.filter_subset (fun p:ar E₁ V₁ r (i+1)×V₁=>(p.1.1 j).isLeft) Finset.univ)
           (fun p _ hp=>by
             have hR:¬(p.1.1 j).isLeft:=by simpa using hp
             cases hf:p.1.1 j with
            |inr _=>rfl
            |inl _=>simp [hf] at hR)]
     refine Finset.sum_bij
       (fun p hp=>
         let hR:¬(p.1.1 j).isLeft:=(Finset.mem_filter.mp hp).2
         (ac p.1 j hR p.2,
           match hm:p.1.1 j with
          |Sum.inr v₁=>v₁
          |Sum.inl _=>(hR (by simp [hm])).elim))
       (fun p hp=>by
         refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
         simp [ac])
       (fun p₁ hp₁ p₂ hp₂ heq=>by
         have h1:=congrArg Prod.fst heq
         have h2:=congrArg Prod.snd heq
         dsimp only at h2
         have hR₁:¬(p₁.1.1 j).isLeft:=(Finset.mem_filter.mp hp₁).2
         have hR₂:¬(p₂.1.1 j).isLeft:=(Finset.mem_filter.mp hp₂).2
         have lM:p₁.1.1 j=p₂.1.1 j:=by
           split at h2
           · rename_i v₁ hm₁
             split at h2
             · rename_i v₂ hm₂; rw [hm₁,hm₂,h2]
             · rename_i _ hm₂; exact (hR₂ (by simp [hm₂])).elim
           · rename_i _ hm₁; exact (hR₁ (by simp [hm₁])).elim
         have nw:p₁.2=p₂.2:=by
           have hj:=congrFun (congrArg Subtype.val h1) j
           simp [ac] at hj
           exact hj
         apply Prod.ext
         · apply Subtype.ext
           funext t
           by_cases htj:t=j
           · subst htj; exact lM
           · have ht:=congrFun (congrArg Subtype.val h1) t
             simpa [ac,htj] using ht
         · exact nw)
       (fun q hq=>by
         have hL:(q.1.1 j).isLeft:=(Finset.mem_filter.mp hq).2
         cases hm:q.1.1 j with
        |inr _=>simp [hm] at hL
        |inl e₁=>
           let f₀:ar E₁ V₁ r i:=⟨Function.update q.1.1 j (Sum.inr q.2),by
             have fQ:j∈aa q.1.1:=by simp [aa,hm]
             have her:aa (Function.update q.1.1 j (Sum.inr q.2))=(aa q.1.1).erase j:=by
               ext t
               by_cases htj:t=j
               · subst htj; simp [aa]
               · simp [aa,htj]
             rw [her,Finset.card_erase_of_mem fQ,q.1.2]
             omega⟩
           refine ⟨(f₀,e₁),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [f₀]⟩,?_⟩
           apply Prod.ext
           · apply Subtype.ext; funext t
             by_cases htj:t=j
             · subst htj; simp [ac,hm]
             · simp [ac,f₀,htj]
           · change (match hm':f₀.1 j with|Sum.inr v₁=>v₁|Sum.inl _=>_)=q.2
             have nu:f₀.1 j=Sum.inr q.2:=by simp [f₀]
             split
             · rename_i v₁ h'; rw [nu] at h'; injection h' with h'; exact h'.symm
             · rename_i _ h'; rw [nu] at h'; cases h')
       (fun p hp=>by
         have hR:¬(p.1.1 j).isLeft:=(Finset.mem_filter.mp hp).2
         split
         · rename_i _ hm; exact (hR (by simp [hm])).elim
         · rename_i v₁ hm
           have da:(ac p.1 j hR p.2).1 j=Sum.inl p.2:=by simp [ac]
           dsimp only
           split
           · rename_i e' he'
             rw [da] at he'; injection he' with he'; subst he'
             have dj:(match hm':p.1.1 j with|Sum.inr v=>v|Sum.inl _=>(hR (by simp [hm'])).elim)=v₁:=by
               split
               · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
               · rename_i _ h'; rw [hm] at h'; cases h'
             rw [dj]
             have dK:(∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) (p.1.1 t)) =
                 ∏t∈Finset.univ.erase j,ab L FE FV (g.1 t) ((ac p.1 j hR p.2).1 t):=
               Finset.prod_congr rfl fun t ht=>by simp [ac,Finset.ne_of_mem_erase ht]
             rw [dK]
           · rename_i _ he'; rw [da] at he'; cases he')
 rw [kZ,kX,en]
def mapSym {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (r i:ℕ) :
   SymMod L E₁ V₁ r i →ₗ[L] SymMod L E₂ V₂ r i where
 toFun u:=⟨eX L FE FV r i u.1,fun σ=>by rw [← jl L FE FV r i σ u.1,u.2 σ]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma jS {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (u:SymMod L E V r i) :
   mapSym L (1:Matrix E E L) (1:Matrix V V L) r i u=u:=
 Subtype.ext (jF L r i u.1)
lemma gu {E₁ V₁ E₂ V₂ E₃ V₃:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   [Fintype E₃] [DecidableEq E₃] [Fintype V₃] [DecidableEq V₃]
   (GE:Matrix E₃ E₂ L) (GV:Matrix V₃ V₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (r i:ℕ) (u:SymMod L E₁ V₁ r i) :
   mapSym L GE GV r i (mapSym L FE FV r i u)=mapSym L (GE*FE) (GV*FV) r i u:=
 Subtype.ext (jR L GE GV FE FV r i u.1)
lemma eh {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (φ₁:Matrix V₁ E₁ L) (φ₂:Matrix V₂ E₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (en:φ₂*FE=FV*φ₁)
   (r i:ℕ) (u:SymMod L E₁ V₁ r (i+1)) :
   diffSym L φ₂ r i (mapSym L FE FV r (i+1) u)=mapSym L FE FV r i (diffSym L φ₁ r i u):=
 Subtype.ext (gG L φ₁ φ₂ FE FV en r i u.1)
def aw {E V:Type} {r i:ℕ} (f:ar E V r (i+1)) (j:Fin r) (hj:(f.1 j).isLeft)
   (v:V):ar E V r i:=
 ⟨Function.update f.1 j (Sum.inr v),by
   have fQ:j∈aa f.1:=by simp [aa,hj]
   have her:aa (Function.update f.1 j (Sum.inr v))=(aa f.1).erase j:=by
     ext t
     by_cases htj:t=j
     · subst htj; simp [aa]
     · simp [aa,htj]
   rw [her,Finset.card_erase_of_mem fQ,f.2]
   omega⟩
def cE {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ) :
   be L E V r i →ₗ[L] be L E V r (i+1) where
 toFun u f:=
   ∑j:Fin r,
     match hf:f.1 j with
    |Sum.inr _=>0
    |Sum.inl e=>
       ((-1:L)^af (aa f.1) j) *
         ∑g:ar E V r i,
           match hg:g.1 j with
          |Sum.inl _=>0
          |Sum.inr v=>
             (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
             Hmat e v *
             (∏t∈Finset.univ.filter (j<·),
               ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
             u g
 map_add' _ _:=by
   funext f
   simp only [Pi.add_apply,← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   cases f.1 j with
  |inr _=>simp
  |inl e=>
     rw [← mul_add,← Finset.sum_add_distrib]
     refine congrArg _ (Finset.sum_congr rfl fun g _=>?_)
     cases g.1 j with
    |inl _=>simp
    |inr v=>ring
 map_smul' c u:=by
   funext f
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   cases f.1 j with
  |inr _=>exact (mul_zero c).symm
  |inl e=>
     simp only
     rw [← mul_assoc,mul_comm c,mul_assoc]
     refine congrArg (((-1:L)^af (aa f.1) j)*·) ?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun g _=>?_
     cases g.1 j with
    |inl _=>exact (mul_zero c).symm
    |inr v=>ring
def aJ {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (r i k:ℕ) :
   be L E V r i →ₗ[L] be L E V r i where
 toFun u f:=
   ∑g:ar E V r i,
     (∏t:Fin r,
       if t.1< k then ab L QE QV (f.1 t) (g.1 t)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g
 map_add' _ _:=by funext f; simp [mul_add,Finset.sum_add_distrib]
 map_smul' c u:=by
   funext f; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun g _=>by ring
lemma gc {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (r i:ℕ) (u:be L E V r i) :
   aJ L QE QV r i 0 u=u:=by
 have h:aJ L QE QV r i 0 u=eX L (1:Matrix E E L) (1:Matrix V V L) r i u:=by
   funext f
   change (∑g:ar E V r i,(∏t:Fin r,
     if t.1<0 then ab L QE QV (f.1 t) (g.1 t)
     else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g) =
     ∑g:ar E V r i,(∏t:Fin r,ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g
   refine Finset.sum_congr rfl fun g _=>?_
   refine congrArg (·*u g) (Finset.prod_congr rfl fun t _=>by simp)
 rw [h,jF]
lemma gd {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (r i:ℕ) (u:be L E V r i) :
   aJ L QE QV r i r u=eX L QE QV r i u:=by
 funext f
 change (∑g:ar E V r i,(∏t:Fin r,
   if t.1< r then ab L QE QV (f.1 t) (g.1 t)
   else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g) =
   ∑g:ar E V r i,(∏t:Fin r,ab L QE QV (f.1 t) (g.1 t))*u g
 refine Finset.sum_congr rfl fun g _=>?_
 refine congrArg (·*u g) (Finset.prod_congr rfl fun t _=>if_pos t.2)
def bp {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ) (j:Fin r) :
   be L E V r i →ₗ[L] be L E V r (i+1) where
 toFun u f:=
   match hf:f.1 j with
  |Sum.inr _=>0
  |Sum.inl e=>
     ((-1:L)^af (aa f.1) j) *
       ∑g:ar E V r i,
         match hg:g.1 j with
        |Sum.inl _=>0
        |Sum.inr v=>
           (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
           Hmat e v *
           (∏t∈Finset.univ.filter (j<·),
             ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
           u g
 map_add' _ _:=by
   funext f
   simp only [Pi.add_apply]
   cases f.1 j with
  |inr _=>simp
  |inl e=>
     simp only
     rw [← mul_add,← Finset.sum_add_distrib]
     refine congrArg (((-1:L)^af (aa f.1) j)*·) (Finset.sum_congr rfl fun g _=>?_)
     cases g.1 j with
    |inl _=>simp
    |inr v=>ring
 map_smul' c u:=by
   funext f
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   cases f.1 j with
  |inr _=>exact (mul_zero c).symm
  |inl e=>
     simp only
     rw [← mul_assoc,mul_comm c,mul_assoc]
     refine congrArg (((-1:L)^af (aa f.1) j)*·) ?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun g _=>?_
     cases g.1 j with
    |inl _=>exact (mul_zero c).symm
    |inr v=>ring
lemma bX {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ) (u:be L E V r i) :
   cE L QE QV Hmat r i u=∑j:Fin r,bp L QE QV Hmat r i j u:=by
 funext f
 rw [Finset.sum_apply f Finset.univ (fun j=>bp L QE QV Hmat r i j u)]
 rfl
def bI {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (k:Fin r) :
   be L E V r (i+1) →ₗ[L] be L E V r i where
 toFun u g:=
   match hg:g.1 k with
  |Sum.inl _=>0
  |Sum.inr v=>
     ((-1:L)^af (aa g.1) k) *
       ∑e:E,φ v e*u (ac g k (by rw [hg]; simp) e)
 map_add' _ _:=by
   funext g
   simp only [Pi.add_apply]
   split
   · simp
   · simp [mul_add,Finset.sum_add_distrib]
 map_smul' c u:=by
   funext g
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   split
   · exact (mul_zero c).symm
   · rw [← mul_assoc,mul_comm c,mul_assoc]
     refine congrArg _ ?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun e _=>by ring
lemma cB {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (u:be L E V r (i+1)) :
   bP L φ r i u=∑k:Fin r,bI L φ r i k u:=by
 funext g
 rw [Finset.sum_apply g Finset.univ (fun k=>bI L φ r i k u)]
 rfl
lemma eL {r:ℕ} (S:Fs (Fin r)) {j k:Fin r}
   (hk:k∉S) (hkj:k< j) :
   af (insert k S) j=af S j+1:=by
 dsimp [af]
 have mi:(insert k S).filter (·< j)=insert k (S.filter (·< j)):=by
   ext t; simp only [Finset.mem_filter,Finset.mem_insert]
   exact ⟨fun ⟨h1,h2⟩=>h1.elim Or.inl (fun hs=>Or.inr ⟨hs,h2⟩),
          fun h=>h.elim (fun he=>⟨Or.inl he,he▸hkj⟩) (fun ⟨hs,hlt⟩=>⟨Or.inr hs,hlt⟩)⟩
 rw [mi,Finset.card_insert_of_notMem (fun h=>hk (Finset.mem_filter.mp h).1)]
lemma cV {r:ℕ} (S:Fs (Fin r)) {j k:Fin r}
   (hjk:j≤k) :
   af (insert k S) j=af S j:=by
 dsimp [af]
 refine congrArg Finset.card ?_
 ext t; simp only [Finset.mem_filter,Finset.mem_insert]
 exact ⟨fun ⟨h1,h2⟩=>⟨h1.resolve_left (fun he=>not_lt_of_ge hjk (he▸h2)),h2⟩,
        fun ⟨hs,hlt⟩=>⟨Or.inr hs,hlt⟩⟩
lemma di {r:ℕ} (S:Fs (Fin r)) {j k:Fin r}
   (hkj:k≤j) :
   af (S.erase j) k=af S k:=by
 dsimp [af]
 refine congrArg Finset.card ?_
 ext t; simp only [Finset.mem_filter,Finset.mem_erase]
 exact ⟨fun ⟨⟨_,hs⟩,hlt⟩=>⟨hs,hlt⟩,
        fun ⟨hs,hlt⟩=>⟨⟨ne_of_lt (lt_of_lt_of_le hlt hkj),hs⟩,hlt⟩⟩
lemma fa {r:ℕ} (S:Fs (Fin r)) {j k:Fin r}
   (hj:j∈S) (hjk:j< k) :
   af (S.erase j) k+1=af S k:=by
 dsimp [af]
 have her:(S.erase j).filter (·< k)=(S.filter (·< k)).erase j:=by
   ext t; simp only [Finset.mem_filter,Finset.mem_erase]; tauto
 rw [her]
 have cJ:j∈S.filter (·< k):=Finset.mem_filter.mpr ⟨hj,hjk⟩
 have fw:0<(S.filter (·< k)).card:=Finset.card_pos.mpr ⟨j,cJ⟩
 rw [Finset.card_erase_of_mem cJ]
 omega
lemma eK {r:ℕ} (S:Fs (Fin r)) {j k:Fin r}
   (hj:j∈S) (hk:k∉S) (hkj:k≠j) :
   ((-1:L)^af S k)*((-1:L)^af (insert k S) j) +
   ((-1:L)^af S j)*((-1:L)^af (S.erase j) k)=0:=by
 rw [← pow_add,← pow_add]
 rcases lt_or_gt_of_ne hkj with hlt|hgt
 · rw [eL S hk hlt,di S (le_of_lt hlt)]
   have kM:af S k+(af S j+1)=(af S j+af S k)+1:=by omega
   rw [kM,pow_succ]; ring
 · rw [cV S (le_of_lt hgt)]
   have heq:af S k=af (S.erase j) k+1:=(fa S hj hgt).symm
   have kM:af S k+af S j=(af S j+af (S.erase j) k)+1:=by omega
   rw [kM,pow_succ]; ring
lemma bE
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) {r:ℕ} (j:Fin r)
   (f g:Fin r->E⊕V) (hfg_r:¬(g j).isLeft)
   (dK:(∏t∈Finset.univ.filter (·< j),ab L QE QV (f t) (g t)) *
            (∏t∈Finset.univ.filter (j<·),
              ab L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))≠0) :
   aa g=(aa f).erase j:=by
 have h1:(∏t∈Finset.univ.filter (·< j),ab L QE QV (f t) (g t))≠0:=
   left_ne_zero_of_mul dK
 have h2:(∏t∈Finset.univ.filter (j<·),
     ab L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))≠0:=
   right_ne_zero_of_mul dK
 ext t
 simp only [Finset.mem_erase,aa,Finset.mem_filter,Finset.mem_univ,true_and]
 by_cases htj:t=j
 · subst htj; simp [hfg_r]
 · simp only [htj,ne_eq,not_false_eq_true,true_and]
   rcases lt_or_gt_of_ne htj with hlt|hgt
   · have hpw:ab L QE QV (f t) (g t)≠0:=
       fun h0=>h1 (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t,hlt⟩) h0)
     cases hf:f t <;> cases hg:g t <;> simp [hf,hg,ab] at hpw ⊢
   · have hpw:ab L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t)≠0:=
       fun h0=>h2 (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t,hgt⟩) h0)
     cases hf:f t <;> cases hg:g t <;> simp [hf,hg,ab] at hpw ⊢
def aT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) {r:ℕ} (j k:Fin r) (f g:Fin r->E⊕V):L:=
 (∏t∈(Finset.univ.filter (·< j)).erase k,ab L QE QV (f t) (g t)) *
 (∏t∈(Finset.univ.filter (j<·)).erase k,
   ab L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))
lemma bW {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) {r:ℕ} {j k:Fin r} (hkj:k≠j)
   (f g:Fin r->E⊕V) :
   (∏t∈Finset.univ.filter (·< j),ab L QE QV (f t) (g t)) *
   (∏t∈Finset.univ.filter (j<·),
     ab L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t)) =
   ab L (if k< j then QE else (1:Matrix E E L))
     (if k< j then QV else (1:Matrix V V L)) (f k) (g k) *
     aT L QE QV j k f g:=by
 dsimp [aT]
 rcases lt_or_gt_of_ne hkj with hlt|hgt
 · simp only [hlt,↓reduceIte]
   have cJ:k∈Finset.univ.filter (·< j):=Finset.mem_filter.mpr ⟨Finset.mem_univ k,hlt⟩
   have ba:k∉Finset.univ.filter (j<·):=by
     intro h; exact lt_asymm hlt (Finset.mem_filter.mp h).2
   rw [← Finset.mul_prod_erase _ _ cJ,Finset.erase_eq_of_notMem ba,mul_assoc]
 · simp only [not_lt_of_gt hgt,↓reduceIte]
   have cJ:k∈Finset.univ.filter (j<·):=Finset.mem_filter.mpr ⟨Finset.mem_univ k,hgt⟩
   have ba:k∉Finset.univ.filter (·< j):=by
     intro h; exact lt_asymm hgt (Finset.mem_filter.mp h).2
   rw [← Finset.mul_prod_erase _ _ cJ,Finset.erase_eq_of_notMem ba]; ring
lemma dB {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (j:Fin r) (F:ar E V r (i+1)->V->L) :
   (∑g:ar E V r i,
     match hg:g.1 j with
    |Sum.inl _=>(0:L)
    |Sum.inr v=>∑e:E,F (ac g j (by rw [hg]; simp) e) v) =
   ∑g':ar E V r (i+1),
     match g'.1 j with
    |Sum.inr _=>(0:L)
    |Sum.inl _=>∑v:V,F g' v:=by
 have kZ :
     (∑g:ar E V r i,
       match hg:g.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v=>∑e:E,F (ac g j (by rw [hg]; simp) e) v) =
     ∑p∈(Finset.univ:Fs (ar E V r i×E)).filter (fun p=>¬(p.1.1 j).isLeft),
       match hp:p.1.1 j with
      |Sum.inl _=>0
      |Sum.inr v=>F (ac p.1 j (by rw [hp]; simp) p.2) v:=by
   rw [Finset.sum_filter,Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun g _=>?_
   split
   · rename_i e hg; simp [hg]
   · rename_i v hg
     refine Finset.sum_congr rfl fun e _=>?_
     rw [if_pos (by simp [hg])]
     split
     · rename_i _ h'; rw [hg] at h'; cases h'
     · rename_i v' h'; rw [hg] at h'; injection h' with h'; subst h'; rfl
 have kX :
     (∑g':ar E V r (i+1),
       match g'.1 j with
      |Sum.inr _=>(0:L)
      |Sum.inl _=>∑v:V,F g' v) =
     ∑q∈(Finset.univ:Fs (ar E V r (i+1)×V)).filter (fun q=>(q.1.1 j).isLeft),
       F q.1 q.2:=by
   rw [Finset.sum_filter,Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun g' _=>?_
   cases hg':g'.1 j with
  |inr v=>simp [hg']
  |inl e=>simp [hg']
 rw [kZ,kX]
 refine Finset.sum_bij
   (fun p hp=>
     let hR:¬(p.1.1 j).isLeft:=(Finset.mem_filter.mp hp).2
     (ac p.1 j hR p.2,
       match hp':p.1.1 j with
      |Sum.inr v=>v
      |Sum.inl _=>(hR (by rw [hp']; simp)).elim))
   (fun p hp=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ac]⟩)
   (fun p₁ hp₁ p₂ hp₂ heq=>by
     have hR₁:¬(p₁.1.1 j).isLeft:=(Finset.mem_filter.mp hp₁).2
     have hR₂:¬(p₂.1.1 j).isLeft:=(Finset.mem_filter.mp hp₂).2
     have h1:ac p₁.1 j hR₁ p₁.2=ac p₂.1 j hR₂ p₂.2:=congrArg Prod.fst heq
     have h2:=congrArg Prod.snd heq
     have he:p₁.2=p₂.2:=by
       have hj:=congrFun (congrArg Subtype.val h1) j
       simp only [ac,Function.update_self,Sum.inl.injEq] at hj
       exact hj
     apply Prod.ext _ he
     apply Subtype.ext; funext t
     by_cases htj:t=j
     · subst htj
       cases hp₁':p₁.1.1 t with
      |inl _=>exact (hR₁ (by rw [hp₁']; simp)).elim
      |inr v₁=>
         cases hp₂':p₂.1.1 t with
        |inl _=>exact (hR₂ (by rw [hp₂']; simp)).elim
        |inr v₂=>
           have hv:v₁=v₂:=by
             have h2':(match hp':p₁.1.1 t with|Sum.inr v=>v|Sum.inl _=>_) =
                 (match hp':p₂.1.1 t with|Sum.inr v=>v|Sum.inl _=>_):=h2
             have hl:(match hp':p₁.1.1 t with|Sum.inr v=>v|Sum.inl _=>(hR₁ (by rw [hp']; simp)).elim)=v₁:=by
               split
               · rename_i v h'; rw [hp₁'] at h'; injection h' with h'; exact h'.symm
               · rename_i _ h'; rw [hp₁'] at h'; cases h'
             have hr:(match hp':p₂.1.1 t with|Sum.inr v=>v|Sum.inl _=>(hR₂ (by rw [hp']; simp)).elim)=v₂:=by
               split
               · rename_i v h'; rw [hp₂'] at h'; injection h' with h'; exact h'.symm
               · rename_i _ h'; rw [hp₂'] at h'; cases h'
             rw [← hl,← hr]; exact h2'
           rw [hv]
     · have ht:=congrFun (congrArg Subtype.val h1) t
       simp only [ac,Function.update_of_ne htj] at ht
       exact ht)
   (fun q hq=>by
     have hL:(q.1.1 j).isLeft:=(Finset.mem_filter.mp hq).2
     cases hqj:q.1.1 j with
    |inr _=>exact (by simp [hqj] at hL)
    |inl e₁=>
       let g₀:ar E V r i:=aw q.1 j hL q.2
       have hg₀j:g₀.1 j=Sum.inr q.2:=by simp [g₀,aw]
       refine ⟨(g₀,e₁),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hg₀j]⟩,?_⟩
       apply Prod.ext
       · apply Subtype.ext; funext t
         by_cases htj:t=j
         · subst htj; simp [ac,hqj]
         · simp [ac,g₀,aw,htj]
       · split
         · rename_i v h'; rw [hg₀j] at h'; injection h' with h'; exact h'.symm
         · rename_i _ h'; rw [hg₀j] at h'; cases h')
   (fun p hp=>by
     have hR:¬(p.1.1 j).isLeft:=(Finset.mem_filter.mp hp).2
     split
     · rename_i _ hm; exact (hR (by rw [hm]; simp)).elim
     · rename_i v hm
       have dj:(match hp':p.1.1 j with|Sum.inr v'=>v'|Sum.inl _=>(hR (by rw [hp']; simp)).elim)=v:=by
         split
         · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
         · rename_i _ h'; rw [hm] at h'; cases h'
       dsimp only
       rw [dj])
lemma eg {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (j:Fin r) (u:be L E V r i) :
   bI L φ r i j (bp L QE QV Hmat r i j u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>bp L QE QV Hmat r i' j (bI L φ r i' j u)) =
   aJ L QE QV r i j.1 u-aJ L QE QV r i (j.1+1) u:=by
 have hHE':Hmat*φ=1-QE:=eq_sub_of_add_eq hH_E
 have hHV':φ*Hmat=1-QV:=eq_sub_of_add_eq hH_V
 funext f
 have kg :
     (aJ L QE QV r i j.1 u-aJ L QE QV r i (j.1+1) u) f =
     ∑g:ar E V r i,
       (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
       ab L (1-QE) (1-QV) (f.1 j) (g.1 j) *
       (∏t∈Finset.univ.filter (j<·),
         ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g:=by
   change (aJ L QE QV r i j.1 u f)-(aJ L QE QV r i (j.1+1) u f)=_
   simp only [aJ,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun g _=>?_
   have ex:∀(P:Fin r->L),
       (∏t:Fin r,P t) =
       (∏t∈Finset.univ.filter (·< j),P t)*P j *
       (∏t∈Finset.univ.filter (j<·),P t):=by
     intro P
     rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
     have nx:Disjoint (Finset.univ.filter (·< j)) (Finset.univ.filter (j<·)):=by
       rw [Finset.disjoint_left]; intro t ht1 ht2
       exact lt_asymm (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
     have lN:Finset.univ.erase j =
         (Finset.univ.filter (·< j))∪(Finset.univ.filter (j<·)):=by
       ext t; simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,
         Finset.mem_filter,true_and]
       exact ⟨lt_or_gt_of_ne,fun h=>h.elim ne_of_lt ne_of_gt⟩
     rw [lN,Finset.prod_union nx]; ring
   rw [ex,ex]
   have oe:(∏t∈Finset.univ.filter (·< j),
       if t.1< j.1 then ab L QE QV (f.1 t) (g.1 t)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) =
     ∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t):=
     Finset.prod_congr rfl fun t ht=>if_pos (Finset.mem_filter.mp ht).2
   have od:(∏t∈Finset.univ.filter (·< j),
       if t.1< j.1+1 then ab L QE QV (f.1 t) (g.1 t)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) =
     ∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t):=
     Finset.prod_congr rfl fun t ht=>if_pos (Nat.lt_succ_of_lt (Finset.mem_filter.mp ht).2)
   have ol:(∏t∈Finset.univ.filter (j<·),
       if t.1< j.1 then ab L QE QV (f.1 t) (g.1 t)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) =
     ∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
     Finset.prod_congr rfl fun t ht=>if_neg (not_lt_of_gt (Finset.mem_filter.mp ht).2)
   have ok:(∏t∈Finset.univ.filter (j<·),
       if t.1< j.1+1 then ab L QE QV (f.1 t) (g.1 t)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) =
     ∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
     Finset.prod_congr rfl fun t ht=>if_neg (by
       have hlt:j.1< t.1:=(Finset.mem_filter.mp ht).2; omega)
   have ni:(if j.1< j.1 then ab L QE QV (f.1 j) (g.1 j)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j)) =
       ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j):=
     if_neg (lt_irrefl _)
   have nh:(if j.1< j.1+1 then ab L QE QV (f.1 j) (g.1 j)
       else ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j)) =
       ab L QE QV (f.1 j) (g.1 j):=
     if_pos (Nat.lt_succ_self _)
   have ln:ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j) -
       ab L QE QV (f.1 j) (g.1 j) =
       ab L (1-QE) (1-QV) (f.1 j) (g.1 j):=by
     cases f.1 j <;> cases g.1 j
     · rfl
     · simp [ab]
     · simp [ab]
     · rfl
   rw [oe,od,ol,ok,ni,nh,← ln]
   ring
 rw [kg]
 simp only [Pi.add_apply]
 cases hfj:f.1 j with
|inr v=>
   suffices h1main:bI L φ r i j (bp L QE QV Hmat r i j u) f =
       ∑g:ar E V r i,
         (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
         ab L (1-QE) (1-QV) (Sum.inr v) (g.1 j) *
         (∏t∈Finset.univ.filter (j<·),
           ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g by
     cases i with
    |zero=>simpa using h1main
    |succ i'=>
       dsimp only
       have hz:bp L QE QV Hmat r i' j (bI L φ r i' j u) f=0:=by
         change (match hf':f.1 j with|Sum.inr _=>(0:L)|Sum.inl _=>_)=0
         split
         · rfl
         · rename_i _ h'; rw [hfj] at h'; cases h'
       rw [hz,add_zero]; exact h1main
   have h1:bI L φ r i j (bp L QE QV Hmat r i j u) f =
       ((-1:L)^af (aa f.1) j) *
         ∑e:E,φ v e*(bp L QE QV Hmat r i j u) (ac f j (by simp [hfj]) e):=by
     change (match hf':f.1 j with|Sum.inl _=>(0:L)|Sum.inr _=>_)=_
     split
     · rename_i _ h'; rw [hfj] at h'; cases h'
     · rename_i v' h'; rw [hfj] at h'; injection h' with h'; subst h'; rfl
   rw [h1]
   have dI:∀e:E,
       (bp L QE QV Hmat r i j u) (ac f j (by simp [hfj]) e) =
       ((-1:L)^af (aa f.1) j) *
         ∑g:ar E V r i,
           match g.1 j with
          |Sum.inl _=>0
          |Sum.inr vg=>
             (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
             Hmat e vg *
             (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g:=by
     intro e
     have ds:(ac f j (by simp [hfj]) e).1 j=Sum.inl e:=by simp [ac]
     change (match hf':(ac f j (by simp [hfj]) e).1 j with
      |Sum.inr _=>(0:L)|Sum.inl _=>_)=_
     split
     · rename_i _ h'; rw [ds] at h'; cases h'
     · rename_i e' h'
       rw [ds] at h'; injection h' with h'; subst h'
       rw [bx,cV (aa f.1) (le_refl j)]
       refine congrArg _ (Finset.sum_congr rfl fun g _=>?_)
       cases g.1 j with
      |inl _=>rfl
      |inr vg=>
         have hp1:(∏t∈Finset.univ.filter (·< j),
             ab L QE QV ((ac f j (by simp [hfj]) e).1 t) (g.1 t)) =
           ∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t):=
           Finset.prod_congr rfl fun t ht=>by
             simp [ac,ne_of_lt (Finset.mem_filter.mp ht).2]
         have hp2:(∏t∈Finset.univ.filter (j<·),
             ab L (1:Matrix E E L) (1:Matrix V V L) ((ac f j (by simp [hfj]) e).1 t) (g.1 t)) =
           ∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
           Finset.prod_congr rfl fun t ht=>by
             simp [ac,ne_of_gt (Finset.mem_filter.mp ht).2]
         rw [hp1,hp2]
   simp_rw [dI]
   have kv:((-1:L)^af (aa f.1) j)*((-1:L)^af (aa f.1) j)=1:=by
     rw [← mul_pow]; norm_num
   trans (∑e:E,∑g:ar E V r i,
       match g.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr vg=>
         (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
         (φ v e*Hmat e vg) *
         (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g)
   · rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun e _=>?_
     have ng:((-1:L)^af (aa f.1) j) *
         (φ v e*(((-1:L)^af (aa f.1) j) *
           ∑g:ar E V r i,match g.1 j with
            |Sum.inl _=>0
            |Sum.inr vg=>
               (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
               Hmat e vg *
               (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g)) =
         φ v e*∑g:ar E V r i,match g.1 j with
          |Sum.inl _=>0
          |Sum.inr vg=>
             (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
             Hmat e vg *
             (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g:=by
       rw [mul_left_comm (φ v e),← mul_assoc,kv,one_mul]
     rw [ng,Finset.mul_sum]
     refine Finset.sum_congr rfl fun g _=>?_
     cases g.1 j with
    |inl _=>exact mul_zero _
    |inr vg=>ring
   · rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun g _=>?_
     cases hgj:g.1 j with
    |inl _=>simp [ab]
    |inr vg=>
       have hpw:ab L (1-QE) (1-QV) (Sum.inr v) (Sum.inr vg)=(1-QV) v vg:=rfl
       rw [hpw]
       have iR:(∑e:E,φ v e*Hmat e vg)=(1-QV) v vg:=by
         rw [← hHV']; rfl
       rw [← iR]
       simp only [Finset.mul_sum,Finset.sum_mul]
|inl e=>
   have h1:bI L φ r i j (bp L QE QV Hmat r i j u) f=0:=by
     change (match hf':f.1 j with|Sum.inl _=>(0:L)|Sum.inr _=>_)=0
     split
     · rfl
     · rename_i _ h'; rw [hfj] at h'; cases h'
   rw [h1,zero_add]
   cases i with
  |zero=>
     have fQ:j∈aa f.1:=by simp [aa,hfj]
     have fw:0<(aa f.1).card:=Finset.card_pos.mpr ⟨j,fQ⟩
     have h0:=f.2; omega
  |succ i'=>
     change (bp L QE QV Hmat r i' j (bI L φ r i' j u) f)=_
     have lR:bp L QE QV Hmat r i' j (bI L φ r i' j u) f =
         ((-1:L)^af (aa f.1) j) *
           ∑g:ar E V r i',
             match hg:g.1 j with
            |Sum.inl _=>0
            |Sum.inr v=>
               (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
               Hmat e v *
               (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
               (((-1:L)^af (aa g.1) j) *
                 ∑e':E,φ v e'*u (ac g j (by rw [hg]; simp) e')):=by
       change (match hf':f.1 j with|Sum.inr _=>(0:L)|Sum.inl _=>_)=_
       split
       · rename_i _ h'; rw [hfj] at h'; cases h'
       · rename_i e₀ h'
         rw [hfj] at h'; injection h' with h'; subst h'
         refine congrArg _ (Finset.sum_congr rfl fun g _=>?_)
         split
         · rfl
         · rename_i v hg
           congr 1
           change (match hg':g.1 j with|Sum.inl _=>(0:L)|Sum.inr _=>_)=_
           split
           · rename_i _ h''; rw [hg] at h''; cases h''
           · rename_i v' h''; rw [hg] at h''; injection h'' with h''; subst h''; rfl
     rw [lR,Finset.mul_sum]
     let F:ar E V r (i'+1)->V->L:=fun g' v=>
       match g'.1 j with
      |Sum.inr _=>0
      |Sum.inl e'=>
         (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g'.1 t)) *
         (Hmat e v*φ v e') *
         (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g'.1 t))*u g'
     have lU:(∑g:ar E V r i',
         ((-1:L)^af (aa f.1) j) *
           match hg:g.1 j with
          |Sum.inl _=>0
          |Sum.inr v=>
             (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
             Hmat e v *
             (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
             (((-1:L)^af (aa g.1) j) *
               ∑e':E,φ v e'*u (ac g j (by rw [hg]; simp) e'))) =
       ∑g:ar E V r i',
         match hg:g.1 j with
        |Sum.inl _=>0
        |Sum.inr v=>∑e':E,F (ac g j (by rw [hg]; simp) e') v:=by
       refine Finset.sum_congr rfl fun g _=>?_
       split
       · exact mul_zero _
       · rename_i v hg
         have iv :
             ((-1:L)^af (aa f.1) j) *
             ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
              (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
             ((-1:L)^af (aa g.1) j) =
             (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
             (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)):=by
           by_cases h0:(∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
               (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))=0
           · rw [h0]; ring
           · have hlp:=bE L QE QV j f.1 g.1 (by simp [hg]) h0
             have hrk:af (aa g.1) j=af (aa f.1) j:=by
               rw [hlp,di (aa f.1) (le_refl j)]
             rw [hrk]
             have hsq:((-1:L)^af (aa f.1) j) *
                 ((-1:L)^af (aa f.1) j)=1:=by
               rw [← mul_pow]; norm_num
             calc ((-1:L)^af (aa f.1) j) *
                   ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                    (∏t∈Finset.univ.filter (j<·),
                      ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                   ((-1:L)^af (aa f.1) j)
                =(((-1:L)^af (aa f.1) j) *
                     ((-1:L)^af (aa f.1) j)) *
                   ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                    (∏t∈Finset.univ.filter (j<·),
                      ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))):=by ring
               _=1*((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                    (∏t∈Finset.univ.filter (j<·),
                      ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))):=by rw [hsq]
               _=_:=one_mul _
         have gK:((-1:L)^af (aa f.1) j) *
             ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
              Hmat e v *
              (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
              (((-1:L)^af (aa g.1) j) *
                ∑e':E,φ v e'*u (ac g j (by rw [hg]; simp) e'))) =
             ∑e':E,
               (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
               (Hmat e v*φ v e') *
               (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
               u (ac g j (by rw [hg]; simp) e'):=by
           calc _=(((-1:L)^af (aa f.1) j) *
                 ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                  (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                 ((-1:L)^af (aa g.1) j)) *
                 (Hmat e v*∑e':E,φ v e'*u (ac g j (by rw [hg]; simp) e')):=by ring
             _=((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                  (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                 (Hmat e v*∑e':E,φ v e'*u (ac g j (by rw [hg]; simp) e')):=by
                   rw [iv]
             _=_:=by
               simp only [Finset.mul_sum]
               refine Finset.sum_congr rfl fun e' _=>by ring
         rw [gK]
         refine Finset.sum_congr rfl fun e' _=>?_
         dsimp [F]
         have ds:(ac g j (by rw [hg]; simp) e').1 j=Sum.inl e':=by simp [ac]
         rw [ds]
         have hp1:(∏t∈Finset.univ.filter (·< j),
             ab L QE QV (f.1 t) ((ac g j (by rw [hg]; simp) e').1 t)) =
           ∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t):=
           Finset.prod_congr rfl fun t ht=>by
             simp [ac,ne_of_lt (Finset.mem_filter.mp ht).2]
         have hp2:(∏t∈Finset.univ.filter (j<·),
             ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) ((ac g j (by rw [hg]; simp) e').1 t)) =
           ∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
           Finset.prod_congr rfl fun t ht=>by
             simp [ac,ne_of_gt (Finset.mem_filter.mp ht).2]
         rw [hp1,hp2]
     rw [lU,dB L j F]
     refine Finset.sum_congr rfl fun g' _=>?_
     cases hg':g'.1 j with
    |inr _=>simp [ab]
    |inl e'=>
       dsimp only [F]
       rw [hg']
       have hpw:ab L (1-QE) (1-QV) (Sum.inl e) (Sum.inl e')=(1-QE) e e':=rfl
       rw [hpw]
       have iR:(∑v:V,Hmat e v*φ v e')=(1-QE) e e':=by
         rw [← hHE']; rfl
       rw [← iR]
       simp only [Finset.mul_sum,Finset.sum_mul]
lemma eQ {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (r i:ℕ) {j k:Fin r} (hkj:k≠j) (u:be L E V r i) :
   bI L φ r i k (bp L QE QV Hmat r i j u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>bp L QE QV Hmat r i' j (bI L φ r i' k u))=0:=by
 let ME:Matrix E E L:=if k< j then QE else 1
 let MV:Matrix V V L:=if k< j then QV else 1
 have mB:φ*ME=MV*φ:=by
   dsimp [ME,MV]; split_ifs <;> simp [hQcomm]
 funext f
 simp only [Pi.add_apply,Pi.zero_apply]
 cases hfj:f.1 j with
|inr vj=>
   have h1:bI L φ r i k (bp L QE QV Hmat r i j u) f=0:=by
     change (match hf':f.1 k with|Sum.inl _=>(0:L)|Sum.inr _=>_)=0
     split
     · rfl
     · rename_i vk hfk
       have iK:(∑ek:E,φ vk ek *
           (bp L QE QV Hmat r i j u) (ac f k (by rw [hfk]; simp) ek))=0:=by
         refine Finset.sum_eq_zero fun ek _=>?_
         have ds:(ac f k (by rw [hfk]; simp) ek).1 j=Sum.inr vj:=by
           simp [ac,hkj.symm,hfj]
         have nY:(bp L QE QV Hmat r i j u) (ac f k (by rw [hfk]; simp) ek)=0:=by
           change (match hf':(ac f k (by rw [hfk]; simp) ek).1 j with
            |Sum.inr _=>(0:L)|Sum.inl _=>_)=0
           split
           · rfl
           · rename_i _ h'; rw [ds] at h'; cases h'
         rw [nY,mul_zero]
       rw [iK,mul_zero]
   rw [h1,zero_add]
   cases i with
  |zero=>rfl
  |succ i'=>
     change (match hf':f.1 j with|Sum.inr _=>(0:L)|Sum.inl _=>_)=0
     split
     · rfl
     · rename_i _ h'; rw [hfj] at h'; cases h'
|inl ej=>
   cases i with
  |zero=>
     have fQ:j∈aa f.1:=by simp [aa,hfj]
     have fw:0<(aa f.1).card:=Finset.card_pos.mpr ⟨j,fQ⟩
     have h0:=f.2; omega
  |succ i'=>
     dsimp only
     cases hfk:f.1 k with
    |inl ek=>
       have h1:bI L φ r (i'+1) k (bp L QE QV Hmat r (i'+1) j u) f=0:=by
         change (match hf':f.1 k with|Sum.inl _=>(0:L)|Sum.inr _=>_)=0
         split
         · rfl
         · rename_i _ h'; rw [hfk] at h'; cases h'
       have h2:bp L QE QV Hmat r i' j (bI L φ r i' k u) f=0:=by
         change (match hf':f.1 j with|Sum.inr _=>(0:L)|Sum.inl _=>_)=0
         split
         · rfl
         · rename_i e' h'
           have iK:(∑g:ar E V r i',
               match hg:g.1 j with
              |Sum.inl _=>(0:L)
              |Sum.inr v=>
                 (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                 Hmat e' v *
                 (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
                 (bI L φ r i' k u) g)=0:=by
             refine Finset.sum_eq_zero fun g _=>?_
             split
             · rfl
             · rename_i v hgj
               cases hgk:g.1 k with
              |inl _=>
                 have nZ:(bI L φ r i' k u) g=0:=by
                   change (match hg':g.1 k with|Sum.inl _=>(0:L)|Sum.inr _=>_)=0
                   split
                   · rfl
                   · rename_i _ h''; rw [hgk] at h''; cases h''
                 rw [nZ,mul_zero]
              |inr _=>
                 have hp0:(∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                     (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))=0:=by
                   rw [bW L QE QV hkj f.1 g.1,hfk,hgk]
                   simp [ab]
                 calc _=((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                       (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                       (Hmat e' v*(bI L φ r i' k u) g):=by ring
                   _=0*_:=by rw [hp0]
                   _=0:=zero_mul _
           rw [iK,mul_zero]
       rw [h1,h2,add_zero]
    |inr vk=>
       let S:L:=
         ∑g:ar E V r (i'+1),
           match g.1 j,g.1 k with
          |Sum.inr vj,Sum.inl ek'=>
             (φ*ME) vk ek'*aT L QE QV j k f.1 g.1*Hmat ej vj*u g
          |_,_=>0
       have h1:bI L φ r (i'+1) k (bp L QE QV Hmat r (i'+1) j u) f =
           (((-1:L)^af (aa f.1) k) *
            ((-1:L)^af (insert k (aa f.1)) j))*S:=by
         have hsd:bI L φ r (i'+1) k (bp L QE QV Hmat r (i'+1) j u) f =
             ((-1:L)^af (aa f.1) k) *
               ∑ek:E,φ vk ek *
                 (bp L QE QV Hmat r (i'+1) j u) (ac f k (by simp [hfk]) ek):=by
           change (match hf':f.1 k with|Sum.inl _=>(0:L)|Sum.inr _=>_)=_
           split
           · rename_i _ h'; rw [hfk] at h'; cases h'
           · rename_i v' h'; rw [hfk] at h'; injection h' with h'; subst h'; rfl
         rw [hsd]
         have hsh:∀ek:E,
             (bp L QE QV Hmat r (i'+1) j u) (ac f k (by simp [hfk]) ek) =
             ((-1:L)^af (insert k (aa f.1)) j) *
               ∑g:ar E V r (i'+1),
                 match g.1 j,g.1 k with
                |Sum.inr vj,Sum.inl ek'=>
                   ME ek ek'*aT L QE QV j k f.1 g.1*Hmat ej vj*u g
                |_,_=>0:=by
           intro ek
           have ds:(ac f k (by simp [hfk]) ek).1 j=Sum.inl ej:=by
             simp [ac,hkj.symm,hfj]
           change (match hf':(ac f k (by simp [hfk]) ek).1 j with
            |Sum.inr _=>(0:L)|Sum.inl _=>_)=_
           split
           · rename_i _ h'; rw [ds] at h'; cases h'
           · rename_i e' h'
             rw [ds] at h'; injection h' with h'; subst h'
             rw [bx]
             refine congrArg _ (Finset.sum_congr rfl fun g _=>?_)
             cases hgj:g.1 j with
            |inl _=>rfl
            |inr vj=>
               have hpe:aT L QE QV j k (ac f k (by simp [hfk]) ek).1 g.1 =
                   aT L QE QV j k f.1 g.1:=by
                 dsimp [aT]
                 congr 1
                 · exact Finset.prod_congr rfl fun t ht=>by
                     simp [ac,Finset.ne_of_mem_erase ht]
                 · exact Finset.prod_congr rfl fun t ht=>by
                     simp [ac,Finset.ne_of_mem_erase ht]
               have ko:(ac f k (by simp [hfk]) ek).1 k=Sum.inl ek:=by
                 simp [ac]
               have dK:=bW L QE QV hkj
                 (ac f k (by simp [hfk]) ek).1 g.1
               rw [ko,hpe] at dK
               cases hgk:g.1 k with
              |inr _=>
                 have hp0:(∏t∈Finset.univ.filter (·< j),
                     ab L QE QV ((ac f k (by simp [hfk]) ek).1 t) (g.1 t)) *
                   (∏t∈Finset.univ.filter (j<·),
                     ab L (1:Matrix E E L) (1:Matrix V V L) ((ac f k (by simp [hfk]) ek).1 t) (g.1 t))=0:=by
                   rw [dK,hgk]; simp [ab]
                 calc _=((∏t∈Finset.univ.filter (·< j),
                       ab L QE QV ((ac f k (by simp [hfk]) ek).1 t) (g.1 t)) *
                     (∏t∈Finset.univ.filter (j<·),
                       ab L (1:Matrix E E L) (1:Matrix V V L) ((ac f k (by simp [hfk]) ek).1 t) (g.1 t))) *
                     (Hmat ej vj*u g):=by ring
                   _=0*_:=by rw [hp0]
                   _=0:=zero_mul _
              |inl ek'=>
                 have hpw:ab L (if k< j then QE else (1:Matrix E E L))
                     (if k< j then QV else (1:Matrix V V L))
                     (Sum.inl ek) (Sum.inl ek')=ME ek ek':=by
                   dsimp [ME,ab]; by_cases hlt:k< j <;> simp [hlt]
                 calc _=((∏t∈Finset.univ.filter (·< j),
                       ab L QE QV ((ac f k (by simp [hfk]) ek).1 t) (g.1 t)) *
                     (∏t∈Finset.univ.filter (j<·),
                       ab L (1:Matrix E E L) (1:Matrix V V L) ((ac f k (by simp [hfk]) ek).1 t) (g.1 t))) *
                     (Hmat ej vj*u g):=by ring
                   _=(ME ek ek'*aT L QE QV j k f.1 g.1)*(Hmat ej vj*u g):=by
                     rw [dK,hgk,hpw]
                   _=_:=by ring
         simp_rw [hsh]
         have gK:((-1:L)^af (aa f.1) k) *
             (∑ek:E,φ vk ek*(((-1:L)^af (insert k (aa f.1)) j) *
               ∑g:ar E V r (i'+1),match g.1 j,g.1 k with
                |Sum.inr vj,Sum.inl ek'=>
                   ME ek ek'*aT L QE QV j k f.1 g.1*Hmat ej vj*u g
                |_,_=>0)) =
             (((-1:L)^af (aa f.1) k) *
              ((-1:L)^af (insert k (aa f.1)) j)) *
             (∑ek:E,∑g:ar E V r (i'+1),match g.1 j,g.1 k with
              |Sum.inr vj,Sum.inl ek'=>
                 (φ vk ek*ME ek ek')*aT L QE QV j k f.1 g.1*Hmat ej vj*u g
              |_,_=>0):=by
           rw [mul_assoc]; congr 1
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun ek _=>?_
           rw [← mul_assoc,mul_comm (φ vk ek),mul_assoc]
           congr 1
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun g _=>?_
           cases g.1 j with
          |inl _=>exact mul_zero _
          |inr vj=>
             cases g.1 k with
            |inr _=>exact mul_zero _
            |inl ek'=>ring
         rw [gK]
         congr 1
         rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun g _=>?_
         cases g.1 j with
        |inl _=>simp
        |inr vj=>
           cases g.1 k with
          |inr _=>simp
          |inl ek'=>
             change (∑ek:E,(φ vk ek*ME ek ek')*aT L QE QV j k f.1 g.1*Hmat ej vj*u g) =
               (∑ek:E,φ vk ek*ME ek ek')*aT L QE QV j k f.1 g.1*Hmat ej vj*u g
             simp only [Finset.sum_mul]
       have h2:bp L QE QV Hmat r i' j (bI L φ r i' k u) f =
           (((-1:L)^af (aa f.1) j) *
            ((-1:L)^af ((aa f.1).erase j) k))*S:=by
         have hsh:bp L QE QV Hmat r i' j (bI L φ r i' k u) f =
             ((-1:L)^af (aa f.1) j) *
               ∑g:ar E V r i',
                 match hgj:g.1 j with
                |Sum.inl _=>0
                |Sum.inr vj=>
                   (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                   Hmat ej vj *
                   (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
                   (bI L φ r i' k u) g:=by
           change (match hf':f.1 j with|Sum.inr _=>(0:L)|Sum.inl _=>_)=_
           split
           · rename_i _ h'; rw [hfj] at h'; cases h'
           · rename_i e' h'; rw [hfj] at h'; injection h' with h'; subst h'; rfl
         rw [hsh,mul_assoc]
         congr 1
         let F:ar E V r (i'+1)->V->L:=fun g' vk'=>
           match g'.1 j,g'.1 k with
          |Sum.inr vj,Sum.inl ek'=>
             (MV vk vk'*φ vk' ek')*aT L QE QV j k f.1 g'.1*Hmat ej vj*u g'
          |_,_=>0
         have lU:(∑g:ar E V r i',
             match hgj:g.1 j with
            |Sum.inl _=>(0:L)
            |Sum.inr vj=>
               (∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
               Hmat ej vj *
               (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)) *
               (bI L φ r i' k u) g) =
             ((-1:L)^af ((aa f.1).erase j) k) *
             ∑g:ar E V r i',
               match hgk:g.1 k with
              |Sum.inl _=>0
              |Sum.inr vk'=>∑ek':E,F (ac g k (by rw [hgk]; simp) ek') vk':=by
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun g _=>?_
           split
           · rename_i e_j hgj
             split
             · exact (mul_zero _).symm
             · rename_i vk' hgk
               have hs0:(∑ek':E,F (ac g k (by rw [hgk]; simp) ek') vk')=0:=by
                 refine Finset.sum_eq_zero fun ek' _=>?_
                 have ds:(ac g k (by rw [hgk]; simp) ek').1 j=Sum.inl e_j:=by
                   simp [ac,hkj.symm,hgj]
                 dsimp [F]; rw [ds]
               rw [hs0,mul_zero]
           · rename_i vj hgj
             have hsd:(bI L φ r i' k u) g =
                 match hgk:g.1 k with
                |Sum.inl _=>0
                |Sum.inr vk'=>
                   ((-1:L)^af (aa g.1) k) *
                     ∑ek':E,φ vk' ek'*u (ac g k (by rw [hgk]; simp) ek'):=rfl
             rw [hsd]
             split
             · rw [mul_zero,mul_zero]
             · rename_i vk' hgk
               have jp :
                   ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                    (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                   ((-1:L)^af (aa g.1) k) =
                   ((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                    (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                   ((-1:L)^af ((aa f.1).erase j) k):=by
                 by_cases h0:(∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                     (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))=0
                 · rw [h0]; ring
                 · rw [bE L QE QV j f.1 g.1 (by simp [hgj]) h0]
               have ex:=bW L QE QV hkj f.1 g.1
               rw [hfk,hgk] at ex
               have hpw:ab L (if k< j then QE else (1:Matrix E E L))
                   (if k< j then QV else (1:Matrix V V L))
                   (Sum.inr vk) (Sum.inr vk')=MV vk vk':=by
                 dsimp [MV,ab]; by_cases hlt:k< j <;> simp [hlt]
               rw [hpw] at ex
               calc _=(((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                     (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                     ((-1:L)^af (aa g.1) k)) *
                     (Hmat ej vj*∑ek':E,φ vk' ek'*u (ac g k (by rw [hgk]; simp) ek')):=by ring
                 _=(((∏t∈Finset.univ.filter (·< j),ab L QE QV (f.1 t) (g.1 t)) *
                     (∏t∈Finset.univ.filter (j<·),ab L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))) *
                     ((-1:L)^af ((aa f.1).erase j) k)) *
                     (Hmat ej vj*∑ek':E,φ vk' ek'*u (ac g k (by rw [hgk]; simp) ek')):=by
                       rw [jp]
                 _=((-1:L)^af ((aa f.1).erase j) k) *
                     ∑ek':E,(MV vk vk'*φ vk' ek')*aT L QE QV j k f.1 g.1 *
                       Hmat ej vj*u (ac g k (by rw [hgk]; simp) ek'):=by
                       rw [ex]
                       simp only [Finset.mul_sum]
                       refine Finset.sum_congr rfl fun ek' _=>by ring
                 _=((-1:L)^af ((aa f.1).erase j) k) *
                     ∑ek':E,F (ac g k (by rw [hgk]; simp) ek') vk':=by
                       congr 1
                       refine Finset.sum_congr rfl fun ek' _=>?_
                       dsimp [F]
                       have ds:(ac g k (by rw [hgk]; simp) ek').1 j=Sum.inr vj:=by
                         simp [ac,hkj.symm,hgj]
                       have ko:(ac g k (by rw [hgk]; simp) ek').1 k=Sum.inl ek':=by
                         simp [ac]
                       have hpe:aT L QE QV j k f.1 (ac g k (by rw [hgk]; simp) ek').1 =
                           aT L QE QV j k f.1 g.1:=by
                         dsimp [aT]
                         congr 1
                         · exact Finset.prod_congr rfl fun t ht=>by
                             simp [ac,Finset.ne_of_mem_erase ht]
                         · exact Finset.prod_congr rfl fun t ht=>by
                             simp [ac,Finset.ne_of_mem_erase ht]
                       rw [ds,ko,hpe]
         rw [lU,dB L k F]
         congr 1
         refine Finset.sum_congr rfl fun g' _=>?_
         cases hg'j:g'.1 j with
        |inl _=>
           cases hg'k:g'.1 k with
          |inr _=>rfl
          |inl _=>simp [F,hg'j]
        |inr vj=>
           cases hg'k:g'.1 k with
          |inr _=>rfl
          |inl ek'=>
             simp only [F,hg'j,hg'k]
             have iR:(∑vk':V,MV vk vk'*φ vk' ek')=(φ*ME) vk ek':=by
               rw [mB]; rfl
             rw [← iR]
             simp only [Finset.sum_mul]
       rw [h1,h2,← add_mul]
       have fQ:j∈aa f.1:=by simp [aa,hfj]
       have nl:k∉aa f.1:=by simp [aa,hfk]
       rw [eK L (aa f.1) fQ nl hkj,zero_mul]
lemma ce {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (j:Fin r) (u:be L E V r i) :
   bP L φ r i (bp L QE QV Hmat r i j u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>bp L QE QV Hmat r i' j (bP L φ r i' u)) =
   aJ L QE QV r i j.1 u-aJ L QE QV r i (j.1+1) u:=by
 cases i with
|zero=>
   rw [cB L φ,← Finset.add_sum_erase _ _ (Finset.mem_univ j),add_zero]
   have gw:(∑k∈Finset.univ.erase j,bI L φ r 0 k (bp L QE QV Hmat r 0 j u))=0:=
     Finset.sum_eq_zero fun k hk=>by
       simpa using eQ L φ QE QV Hmat hQcomm r 0 (Finset.ne_of_mem_erase hk) u
   rw [gw,add_zero]
   simpa using eg L φ QE QV Hmat hH_E hH_V r 0 j u
|succ i'=>
   dsimp only
   rw [cB L φ,cB L φ,map_sum,← Finset.sum_add_distrib,
      ←Finset.add_sum_erase _ _ (Finset.mem_univ j)]
   have gw:(∑k∈Finset.univ.erase j,
       (bI L φ r (i'+1) k (bp L QE QV Hmat r (i'+1) j u) +
        bp L QE QV Hmat r i' j (bI L φ r i' k u)))=0:=
     Finset.sum_eq_zero fun k hk=>
       eQ L φ QE QV Hmat hQcomm r (i'+1) (Finset.ne_of_mem_erase hk) u
   rw [gw,add_zero]
   exact eg L φ QE QV Hmat hH_E hH_V r (i'+1) j u
theorem ix {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (u:be L E V r i) :
   bP L φ r i (cE L QE QV Hmat r i u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>cE L QE QV Hmat r i' (bP L φ r i' u)) =
   u-eX L QE QV r i u:=by
 have ew :
     bP L φ r i (cE L QE QV Hmat r i u) +
       (match i,u with
       |0,_=>0
       |i'+1,u=>cE L QE QV Hmat r i' (bP L φ r i' u)) =
     ∑j:Fin r,(aJ L QE QV r i j.1 u-aJ L QE QV r i (j.1+1) u):=by
   rw [bX,map_sum]
   cases i with
  |zero=>
     simp only [add_zero]
     refine Finset.sum_congr rfl fun j _=>?_
     simpa using ce L φ QE QV Hmat hQcomm hH_E hH_V r 0 j u
  |succ i'=>
     dsimp only
     rw [bX,← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun j _=>
       ce L φ QE QV Hmat hQcomm hH_E hH_V r (i'+1) j u
 rw [ew,Fin.sum_univ_eq_sum_range (fun k=>aJ L QE QV r i k u-aJ L QE QV r i (k+1) u) r]
 have mQ:∀n:ℕ,
     (∑k∈Finset.range n,(aJ L QE QV r i k u-aJ L QE QV r i (k+1) u)) =
     aJ L QE QV r i 0 u-aJ L QE QV r i n u:=by
   intro n
   induction n with
  |zero=>simp
  |succ n ih=>rw [Finset.sum_range_succ,ih]; abel
 rw [mQ r,gc,gd]
noncomputable def homotopySym {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ) :
   SymMod L E V r i →ₗ[L] SymMod L E V r (i+1):=
 (reynoldsT L E V r (i+1)).comp ((cE L QE QV Hmat r i).comp (SymMod L E V r i).subtype)
theorem gN {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (u:SymMod L E V r i) :
   diffSym L φ r i (homotopySym L QE QV Hmat r i u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>homotopySym L QE QV Hmat r i' (diffSym L φ r i' u)) =
   u-mapSym L QE QV r i u:=by
 have h:=congrArg (reynoldsT L E V r i) (ix L φ QE QV Hmat hQcomm hH_E hH_V r i u.1)
 rw [map_add,map_sub,bj] at h
 have kF:reynoldsT L E V r i (eX L QE QV r i u.1)=mapSym L QE QV r i u:=
   bj L (mapSym L QE QV r i u)
 rw [kF] at h
 rw [← fm L φ r i] at h
 cases i with
|zero=>simpa [homotopySym] using h
|succ i'=>simpa [homotopySym,diffSym] using h
end FunctorialityAndHomotopy
section ContractionAndSplitModel
variable (L:Type*) [CommRing L] [Algebra ℂ L]
def ad {E V:Type} {r i:ℕ} (g:ar E V r i) (v:V):ar E V (r+1) i:=
 ⟨Fin.snoc g.1 (Sum.inr v),by
   have ey:aa (Fin.snoc g.1 (Sum.inr v))=(aa g.1).map Fin.castSuccEmb:=by
     ext j
     refine Fin.lastCases ?_ (fun t=>?_) j
     · simp [aa,Fin.snoc_last]
     · simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Fin.snoc_castSucc,
         Finset.mem_map,Fin.castSuccEmb_apply]
       exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩; exact Fin.castSucc_inj.mp hst▸hs⟩
   rw [ey,Finset.card_map,g.2]⟩
def go {E V:Type} [Fintype V] (θ:V->L) (r i:ℕ) :
   be L E V (r+1) i →ₗ[L] be L E V r i where
 toFun u g:=∑v:V,θ v*u (ad g v)
 map_add' _ _:=by funext g; simp [mul_add,Finset.sum_add_distrib]
 map_smul' c u:=by
   funext g; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun v _=>by ring
def ay {r:ℕ} (σ:Equiv.Perm (Fin r)):Equiv.Perm (Fin (r+1)) where
 toFun:=Fin.lastCases (Fin.last r) (fun t=>(σ t).castSucc)
 invFun:=Fin.lastCases (Fin.last r) (fun t=>(σ.symm t).castSucc)
 left_inv x:=Fin.lastCases (by simp) (fun t=>by simp) x
 right_inv x:=Fin.lastCases (by simp) (fun t=>by simp) x
lemma gh {r:ℕ} (σ:Equiv.Perm (Fin r)) :
   (ay σ)⁻¹=ay σ⁻¹:=by
 apply Equiv.Perm.ext; intro x
 apply (ay σ).injective
 rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply]
 refine Fin.lastCases (by simp [ay]) (fun t=>by simp [ay]) x
lemma dG {r i:ℕ} (σ:Equiv.Perm (Fin r)) (S:Fs (Fin r))
   (hS:S.card=i) :
   ae (ay σ) (S.map Fin.castSuccEmb) (by rw [Finset.card_map,hS]) =
     ae σ S hS:=by
 have cO:al (ay σ) (S.map Fin.castSuccEmb) (by rw [Finset.card_map,hS]) =
     al σ S hS:=by
   have nc:∀(T:Fs (Fin r)) (hT:T.card=i) (t:Fin i),
       (((T.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,hT]) t).1) =
       ((T.orderIsoOfFin hT t).1).castSucc:=by
     intro T hT t
     let hT':(T.map Fin.castSuccEmb).card=i:=by rw [Finset.card_map,hT]
     let e1:Fin i ↪o Fin (r+1):=
       { toFun:=fun k=>(((T.map Fin.castSuccEmb).orderIsoOfFin hT' k).1)
         inj':=fun a b h=>((T.map Fin.castSuccEmb).orderIsoOfFin hT').injective (Subtype.ext h)
         map_rel_iff':=fun {a b}=>((T.map Fin.castSuccEmb).orderIsoOfFin hT').le_iff_le }
     let e2:Fin i ↪o Fin (r+1):=
       { toFun:=fun k=>((T.orderIsoOfFin hT k).1).castSucc
         inj':=fun a b h=>(T.orderIsoOfFin hT).injective (Subtype.ext (Fin.castSucc_inj.mp h))
         map_rel_iff':=fun {a b}=>by
           change ((T.orderIsoOfFin hT a).1).castSucc≤((T.orderIsoOfFin hT b).1).castSucc↔a≤b
           rw [Fin.castSucc_le_castSucc_iff]
           exact (T.orderIsoOfFin hT).le_iff_le }
     have hr:Set.range e1=Set.range e2:=by
       ext x
       constructor
       · rintro ⟨k,rfl⟩
         have hx:=((T.map Fin.castSuccEmb).orderIsoOfFin hT' k).2
         rcases Finset.mem_map.mp hx with ⟨y,hy,hyx⟩
         refine ⟨(T.orderIsoOfFin hT).symm ⟨y,hy⟩,?_⟩
         have:((T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨y,hy⟩)).1)=y:=
           congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨y,hy⟩)
         change ((T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨y,hy⟩)).1).castSucc=_
         rw [this]; exact hyx
       · rintro ⟨k,rfl⟩
         have hx:((T.orderIsoOfFin hT k).1).castSucc∈T.map Fin.castSuccEmb:=
           Finset.mem_map.mpr ⟨_,(T.orderIsoOfFin hT k).2,rfl⟩
         refine ⟨((T.map Fin.castSuccEmb).orderIsoOfFin hT').symm ⟨_,hx⟩,?_⟩
         exact congrArg Subtype.val (((T.map Fin.castSuccEmb).orderIsoOfFin hT').apply_symm_apply ⟨_,hx⟩)
     exact congrFun (congrArg DFunLike.coe (bS e1 e2 hr)) t
   apply Equiv.Perm.ext; intro t
   dsimp [al]
   have ey:(S.map Fin.castSuccEmb).map (ay σ).toEmbedding =
       (S.map σ.toEmbedding).map Fin.castSuccEmb:=by
     ext x
     simp only [Finset.mem_map,Equiv.coe_toEmbedding,Fin.castSuccEmb_apply]
     constructor
     · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
       exact ⟨σ z,⟨z,hz,rfl⟩,by simp [ay]⟩
     · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
       exact ⟨z.castSucc,⟨z,hz,rfl⟩,by simp [ay]⟩
   apply Fin.castSucc_inj.mp
   have lh:∀(T₁ T₂:Fs (Fin (r+1))) (h₁:T₁.card=i) (h₂:T₂.card=i)
       (hT:T₁=T₂) (a:Fin i),
       ((T₁.orderIsoOfFin h₁ a).1)=((T₂.orderIsoOfFin h₂ a).1):=by
     intro T₁ T₂ h₁ h₂ hT a; subst hT; rfl
   have nb:=nc (S.map σ.toEmbedding) (by rw [Finset.card_map,hS])
   have h1:(((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,Finset.card_map,hS])
       ((((S.map Fin.castSuccEmb).map (ay σ).toEmbedding).orderIsoOfFin (by rw [Finset.card_map,Finset.card_map,hS])).symm
         ⟨(ay σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,hS]) t).1),
          Finset.mem_map.mpr ⟨_,((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,hS]) t).2,rfl⟩⟩)).1 =
       (ay σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,hS]) t).1):=by
     rw [← lh _ _ _ _ ey]
     exact congrArg Subtype.val (((S.map Fin.castSuccEmb).map (ay σ).toEmbedding).orderIsoOfFin (by rw [Finset.card_map,Finset.card_map,hS]) |>.apply_symm_apply _)
   have h2:(((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,Finset.card_map,hS])
       (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])).symm
         ⟨σ ((S.orderIsoOfFin hS t).1),Finset.mem_map.mpr ⟨_,(S.orderIsoOfFin hS t).2,rfl⟩⟩)).1 =
       (σ ((S.orderIsoOfFin hS t).1)).castSucc:=by
     rw [nb]
     congr 1
     exact congrArg Subtype.val ((S.map σ.toEmbedding).orderIsoOfFin _ |>.apply_symm_apply _)
   have h3:(ay σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map,hS]) t).1) =
       (σ ((S.orderIsoOfFin hS t).1)).castSucc:=by
     rw [nc S hS t]; simp [ay]
   have h4:=(h1.trans h3).trans h2.symm
   exact congrArg Fin.castSucc
     ((((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin
       (by rw [Finset.card_map,Finset.card_map,hS])).injective (Subtype.ext h4))
 rw [ae,ae,cO]
def bG {E V:Type} [Fintype V] (θ:V->L) (r i:ℕ) :
   SymMod L E V (r+1) i →ₗ[L] SymMod L E V r i where
 toFun u:=⟨go L θ r i u.1,fun σ=>by
   funext g
   dsimp [go,aB]
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun v _=>?_
   have hu:=congrFun (u.2 (ay σ)) (ad g v)
   dsimp [aB] at hu
   have gm:ai (ay σ)⁻¹ (ad g v)=ad (ai σ⁻¹ g) v:=by
     apply Subtype.ext; funext t
     dsimp only [ai,ad]
     rw [inv_inv,inv_inv]
     refine Fin.lastCases (by simp [ay]) (fun s=>by simp [ay]) t
   have hlp:aa (ad g v).1=(aa g.1).map Fin.castSuccEmb:=by
     ext t
     unfold aa ad
     refine Fin.lastCases (by simp [Fin.snoc_last]) (fun s=>?_) t
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.snoc_castSucc,
       Finset.mem_map,Fin.castSuccEmb_apply]
     exact ⟨fun h=>⟨s,h,rfl⟩,by rintro ⟨s',hs',he⟩; exact Fin.castSucc_inj.mp he▸hs'⟩
   have iM:ae (ay σ)⁻¹ (aa (ad g v).1) (ad g v).2 =
       ae σ⁻¹ (aa g.1) g.2:=by
     rw [gh]
     have hc:=bq (ay σ⁻¹) (S₁:=aa (ad g v).1)
       (S₂:=(aa g.1).map Fin.castSuccEmb) (ad g v).2 (by rw [Finset.card_map,g.2]) hlp
     rw [hc,dG]
   rw [gm,iM] at hu
   calc ap L (ae σ⁻¹ (aa g.1) g.2)*(θ v*u.1 (ad (ai σ⁻¹ g) v))
      =θ v*(ap L (ae σ⁻¹ (aa g.1) g.2)*u.1 (ad (ai σ⁻¹ g) v)):=by ring
     _=θ v*u.1 (ad g v):=by rw [hu]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma eM {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (θ:V->L) (hθφ:∀e:E,∑v:V,θ v*φ v e=0)
   (r i:ℕ) (u:SymMod L E V (r+1) (i+1)) :
   bG L θ r i (diffSym L φ (r+1) i u)=diffSym L φ r i (bG L θ r (i+1) u):=by
 apply Subtype.ext; funext g
 change (∑v:V,θ v *
     ∑j:Fin (r+1),
       match hg:(ad g v).1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v'=>
         ((-1:L)^af (aa (ad g v).1) j) *
           ∑e:E,φ v' e*u.1 (ac (ad g v) j (by rw [hg]; simp) e)) =
   ∑j:Fin r,
     match hg:g.1 j with
    |Sum.inl _=>(0:L)
    |Sum.inr v'=>
       ((-1:L)^af (aa g.1) j) *
         ∑e:E,φ v' e*∑v:V,θ v*u.1 (ad (ac g j (by rw [hg]; simp) e) v)
 have ex:∀v:V,
     (∑j:Fin (r+1),
       match hg:(ad g v).1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v'=>
         ((-1:L)^af (aa (ad g v).1) j) *
           ∑e:E,φ v' e*u.1 (ac (ad g v) j (by rw [hg]; simp) e)) =
     (∑j:Fin r,
       match hg:g.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v'=>
         ((-1:L)^af (aa g.1) j) *
           ∑e:E,φ v' e*u.1 (ad (ac g j (by rw [hg]; simp) e) v)) +
     ((-1:L)^i)*∑e:E,φ v e*u.1 (ac (ad g v) (Fin.last r) (by simp [ad]) e):=by
   intro v
   rw [Fin.sum_univ_castSucc]
   congr 1
   · refine Finset.sum_congr rfl fun j _=>?_
     have hgj:(ad g v).1 j.castSucc=g.1 j:=by simp [ad]
     split
     · rename_i e₀ hsn
       have hg:g.1 j=Sum.inl e₀:=by rw [← hgj,hsn]
       split
       · rfl
       · rename_i _ hg'; rw [hg] at hg'; cases hg'
     · rename_i v' hsn
       have hg:g.1 j=Sum.inr v':=by rw [← hgj,hsn]
       split
       · rename_i _ hg'; rw [hg] at hg'; cases hg'
       · rename_i v'' hg'; rw [hg] at hg'; injection hg' with hg'; subst hg'
         have hrk:af (aa (ad g v).1) j.castSucc=af (aa g.1) j:=by
           dsimp [af]
           refine Finset.card_bij (fun t _=>t.castSucc) ?_ (fun _ _ _ _ h=>Fin.castSucc_inj.mp h) ?_ |>.symm
           · intro t ht
             rcases Finset.mem_filter.mp ht with ⟨htL,htj⟩
             refine Finset.mem_filter.mpr ⟨?_,Fin.castSucc_lt_castSucc_iff.mpr htj⟩
             unfold aa ad
             simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.snoc_castSucc]
             exact (Finset.mem_filter.mp htL).2
           · intro x hx
             rcases Finset.mem_filter.mp hx with ⟨hxL,hxj⟩
             refine Fin.lastCases (fun h _=>absurd h (not_lt_of_gt (Fin.castSucc_lt_last j)))
               (fun t ht htL=>⟨t,Finset.mem_filter.mpr ⟨?_,Fin.castSucc_lt_castSucc_iff.mp ht⟩,rfl⟩) x hxj hxL
             have htL':=(Finset.mem_filter.mp htL).2
             unfold aa
             simp only [Finset.mem_filter,Finset.mem_univ,true_and]
             simpa [ad] using htL'
         rw [hrk]
         congr 1; refine Finset.sum_congr rfl fun e _=>?_
         congr 1
         have heq:ac (ad g v) j.castSucc (by rw [hsn]; simp) e =
             ad (ac g j (by rw [hg]; simp) e) v:=by
           apply Subtype.ext; funext t
           refine Fin.lastCases (by simp [ac,ad,(Fin.castSucc_lt_last j).ne'])
             (fun s=>by
               by_cases hsj:s=j
               · subst hsj; simp [ac,ad]
               · simp [ac,ad,hsj,fun h=>hsj (Fin.castSucc_inj.mp h)]) t
         rw [heq]
   · have fP:(ad g v).1 (Fin.last r)=Sum.inr v:=by simp [ad]
     split
     · rename_i _ hl; rw [fP] at hl; cases hl
     · rename_i v' hl; rw [fP] at hl; injection hl with hv'; subst hv'
       have hrk:af (aa (ad g v).1) (Fin.last r)=i:=by
         dsimp [af]
         have ns:(aa (ad g v).1).filter (·< Fin.last r)=aa (ad g v).1:=by
           ext t; simp only [Finset.mem_filter,and_iff_left_iff_imp]
           intro ht
           refine Fin.lastCases (fun h=>?_) (fun s _=>Fin.castSucc_lt_last s) t ht
           unfold aa ad at h
           simp [Fin.snoc_last] at h
         rw [ns,(ad g v).2]
       rw [hrk]
 simp_rw [ex]
 simp_rw [mul_add,Finset.sum_add_distrib]
 have mg :
     (∑v:V,θ v*(((-1:L)^i) *
       ∑e:E,φ v e*u.1 (ac (ad g v) (Fin.last r) (by simp [ad]) e)))=0:=by
   have mj:∀(v₁ v₂:V) (e:E),
       ac (ad g v₁) (Fin.last r) (by simp [ad]) e =
       ac (ad g v₂) (Fin.last r) (by simp [ad]) e:=by
     intro v₁ v₂ e; apply Subtype.ext; funext t
     refine Fin.lastCases (by simp [ac]) (fun s=>by simp [ac,ad,(Fin.castSucc_lt_last s).ne]) t
   by_cases hV:Nonempty V
   · obtain ⟨v₀⟩:=hV
     simp_rw [fun v e=>mj v v₀ e]
     simp_rw [Finset.mul_sum]
     rw [Finset.sum_comm]
     refine Finset.sum_eq_zero fun e _=>?_
     calc ∑v:V,θ v*((-1:L)^i*(φ v e*u.1 (ac (ad g v₀) (Fin.last r) (by simp [ad]) e)))
        =(∑v:V,θ v*φ v e) *
           ((-1:L)^i*u.1 (ac (ad g v₀) (Fin.last r) (by simp [ad]) e)):=by
           rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _=>by ring
       _=0:=by rw [hθφ e,zero_mul]
   · rw [Finset.sum_eq_zero]; intro v; exact (hV ⟨v⟩).elim
 rw [mg,add_zero]
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun j _=>?_
 split
 · simp
 · simp_rw [Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun e _=>?_
   refine Finset.sum_congr rfl fun v _=>by ring
lemma fo {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (θ₁:V₁->L) (θ₂:V₂->L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*FV v₂ v₁=θ₁ v₁)
   (r i:ℕ) (u:SymMod L E₁ V₁ (r+1) i) :
   bG L θ₂ r i (mapSym L FE FV (r+1) i u) =
     mapSym L FE FV r i (bG L θ₁ r i u):=by
 apply Subtype.ext; funext g
 change (∑v₂:V₂,θ₂ v₂ *
     ∑f:ar E₁ V₁ (r+1) i,(∏t:Fin (r+1),ab L FE FV ((ad g v₂).1 t) (f.1 t))*u.1 f) =
   ∑f:ar E₁ V₁ r i,(∏t:Fin r,ab L FE FV (g.1 t) (f.1 t))*(∑v₁:V₁,θ₁ v₁*u.1 (ad f v₁))
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 rw [← Finset.sum_subset (Finset.filter_subset (fun f:ar E₁ V₁ (r+1) i=>¬(f.1 (Fin.last r)).isLeft) Finset.univ)
       (fun f _ hf=>by
         have hL:(f.1 (Fin.last r)).isLeft:=by simpa using hf
         refine Finset.sum_eq_zero fun v₂ _=>?_
         have hp0:(∏t:Fin (r+1),ab L FE FV ((ad g v₂).1 t) (f.1 t))=0:=
           Finset.prod_eq_zero (Finset.mem_univ (Fin.last r))
             (bf L FE FV _ _ (by simp [ad,hL]))
         rw [hp0,zero_mul,mul_zero])]
 rw [← Fintype.sum_prod_type']
 refine Finset.sum_bij
   (fun f hf=>
     let hR:¬(f.1 (Fin.last r)).isLeft:=(Finset.mem_filter.mp hf).2
     (⟨fun t=>f.1 t.castSucc,by
       have ey:aa f.1=(aa (fun t=>f.1 t.castSucc)).map Fin.castSuccEmb:=by
         ext x
         refine Fin.lastCases (by simp [aa,hR]) (fun t=>?_) x
         simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
           Fin.castSuccEmb_apply]
         exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩; exact Fin.castSucc_inj.mp hst▸hs⟩
       have hc:=f.2; rw [ey,Finset.card_map] at hc; exact hc⟩,
      match hm:f.1 (Fin.last r) with|Sum.inr v₁=>v₁|Sum.inl _=>(hR (by simp [hm])).elim))
   (fun _ _=>Finset.mem_univ _)
   (fun f₁ hf₁ f₂ hf₂ heq=>by
     have h1:=congrArg Prod.fst heq; have h2:=congrArg Prod.snd heq
     dsimp only at h2
     have hR₁:¬(f₁.1 (Fin.last r)).isLeft:=(Finset.mem_filter.mp hf₁).2
     have hR₂:¬(f₂.1 (Fin.last r)).isLeft:=(Finset.mem_filter.mp hf₂).2
     have gP:f₁.1 (Fin.last r)=f₂.1 (Fin.last r):=by
       split at h2
       · rename_i v₁ hm₁
         split at h2
         · rename_i v₂ hm₂; rw [hm₁,hm₂,h2]
         · rename_i _ hm₂; exact (hR₂ (by simp [hm₂])).elim
       · rename_i _ hm₁; exact (hR₁ (by simp [hm₁])).elim
     apply Subtype.ext; funext x
     refine Fin.lastCases gP (fun t=>congrFun (congrArg Subtype.val h1) t) x)
   (fun p _=>⟨ad p.1 p.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ad]⟩,
     Prod.ext (Subtype.ext (funext fun t=>by simp [ad])) (by
       have hs:(ad p.1 p.2).1 (Fin.last r)=Sum.inr p.2:=by simp [ad]
       change (match hm:(ad p.1 p.2).1 (Fin.last r) with|Sum.inr v₁=>v₁|Sum.inl _=>_)=p.2
       split
       · rename_i v₁ h'; rw [hs] at h'; injection h' with h'; exact h'.symm
       · rename_i _ h'; rw [hs] at h'; cases h')⟩)
   (fun f hf=>by
     have hR:¬(f.1 (Fin.last r)).isLeft:=(Finset.mem_filter.mp hf).2
     have jy:(aa (fun t:Fin r=>f.1 t.castSucc)).card=i:=by
       have ey:aa f.1=(aa (fun t=>f.1 t.castSucc)).map Fin.castSuccEmb:=by
         ext x
         refine Fin.lastCases (by simp [aa,hR]) (fun t=>?_) x
         simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
           Fin.castSuccEmb_apply]
         exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩; exact Fin.castSucc_inj.mp hst▸hs⟩
       have hc:=f.2; rw [ey,Finset.card_map] at hc; exact hc
     dsimp only
     split
     · rename_i v₁ hm
       have ku:ad (⟨fun t=>f.1 t.castSucc,jy⟩:ar E₁ V₁ r i) v₁=f:=by
         apply Subtype.ext; funext x
         refine Fin.lastCases (by simp [ad,hm]) (fun t=>by simp [ad]) x
       rw [ku]
       calc ∑v₂:V₂,θ₂ v₂*((∏t:Fin (r+1),ab L FE FV ((ad g v₂).1 t) (f.1 t))*u.1 f)
          =(∏t:Fin r,ab L FE FV (g.1 t) (f.1 t.castSucc)) *
             ((∑v₂:V₂,θ₂ v₂*FV v₂ v₁)*u.1 f):=by
             rw [Finset.sum_mul,Finset.mul_sum]
             refine Finset.sum_congr rfl fun v₂ _=>?_
             rw [Fin.prod_univ_castSucc]
             have fP:ab L FE FV ((ad g v₂).1 (Fin.last r)) (f.1 (Fin.last r))=FV v₂ v₁:=by
               simp [ad,hm,ab]
             have gX:(∏t:Fin r,ab L FE FV ((ad g v₂).1 t.castSucc) (f.1 t.castSucc)) =
                 ∏t:Fin r,ab L FE FV (g.1 t) (f.1 t.castSucc):=
               Finset.prod_congr rfl fun t _=>by simp [ad]
             rw [fP,gX]; ring
         _=_:=by rw [hθ v₁]
     · rename_i _ hm; exact (hR (by simp [hm])).elim)
end ContractionAndSplitModel
section LocalQisAndHomotopyTransfer
def gr {A:Type*} [CommRing A]
   {C₀ C₁ C₂ D₀ D₁ D₂:Type*}
   [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
   [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
   (dC₀:C₀ →ₗ[A] C₁) (dC₁:C₁ →ₗ[A] C₂)
   (dD₀:D₀ →ₗ[A] D₁) (dD₁:D₁ →ₗ[A] D₂) (f₁:C₁ →ₗ[A] D₁):Prop:=
 (∀y:D₁,dD₁ y=0->∃(x:C₁) (w:D₀),dC₁ x=0∧f₁ x+dD₀ w=y) ∧
 (∀(x:C₁) (w:D₀),dC₁ x=0->f₁ x=dD₀ w->∃v:C₀,dC₀ v=x)
structure SplitModelData (L:Type*) [CommRing L] [Algebra ℂ L]
   (E V E' V':Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   (φ:Matrix V E L) where
 pE:Matrix E' E L
 iE:Matrix E E' L
 pV:Matrix V' V L
 iV:Matrix V V' L
 H:Matrix E V L
 hp:pV*φ=0
 hi:φ*iE=0
 hpiE:pE*iE=1
 hpiV:pV*iV=1
 hHE:H*φ+iE*pE=1
 hHV:φ*H+iV*pV=1
namespace SplitModelData
variable {L:Type*} [CommRing L] [Algebra ℂ L]
 {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
 [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
 {φ:Matrix V E L} (S:SplitModelData L E V E' V' φ)
lemma hQcomm:φ*(S.iE*S.pE)=(S.iV*S.pV)*φ:=by
 rw [← Matrix.mul_assoc,S.hi,Matrix.zero_mul,Matrix.mul_assoc,S.hp,Matrix.mul_zero]
lemma fX (r i:ℕ):diffSym L (0:Matrix V' E' L) r i=0:=by
 apply LinearMap.ext; intro u; apply Subtype.ext; funext f
 change (∑j:Fin r,
     match hg:f.1 j with
    |Sum.inl _=>(0:L)
    |Sum.inr v=>
       ((-1:L)^af (aa f.1) j) *
         ∑e:E',(0:Matrix V' E' L) v e*u.1 (ac f j (by rw [hg]; simp) e))=0
 refine Finset.sum_eq_zero fun j _=>?_
 split
 · rfl
 · simp only [Matrix.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero]
lemma mapP_comm_diff (r i:ℕ) (u:SymMod L E V r (i+1)) :
   mapSym L S.pE S.pV r i (diffSym L φ r i u)=0:=by
 have h:=eh L φ (0:Matrix V' E' L) S.pE S.pV (by simp [S.hp]) r i u
 rw [fX (L:=L) (E':=E') (V':=V') r i] at h
 exact h.symm
lemma mapI_comm_diff (r i:ℕ) (u:SymMod L E' V' r (i+1)) :
   diffSym L φ r i (mapSym L S.iE S.iV r (i+1) u)=0:=by
 have h:=eh L (0:Matrix V' E' L) φ S.iE S.iV (by simp [S.hi]) r i u
 rw [fX (L:=L) (E':=E') (V':=V') r i,LinearMap.zero_apply,map_zero] at h
 exact h
lemma mapP_comp_mapI (r i:ℕ) (u:SymMod L E' V' r i) :
   mapSym L S.pE S.pV r i (mapSym L S.iE S.iV r i u)=u:=by
 rw [gu,S.hpiE,S.hpiV,jS]
lemma homotopy_eq (r i:ℕ) (u:SymMod L E V r i) :
   diffSym L φ r i (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i' (diffSym L φ r i' u)) =
   u-mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u):=by
 rw [gu]
 exact gN L φ (S.iE*S.pE) (S.iV*S.pV) S.H S.hQcomm S.hHE S.hHV r i u
lemma dual_homotopy_eq (r i:ℕ) (α:Module.Dual L (SymMod L E V r i)) :
   (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i).dualMap ((diffSym L φ r i).dualMap α) +
     (match i,α with
     |0,_=>0
     |i'+1,α=>(diffSym L φ r i').dualMap
          ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i').dualMap α)) =
   α-(mapSym L S.pE S.pV r i).dualMap ((mapSym L S.iE S.iV r i).dualMap α):=by
 apply LinearMap.ext; intro u
 have h:=congrArg α (S.homotopy_eq r i u)
 cases i with
|zero=>
   simp only [LinearMap.add_apply,LinearMap.dualMap_apply,LinearMap.zero_apply,
     LinearMap.sub_apply,add_zero] at h ⊢
   rw [map_sub] at h; exact h
|succ i'=>
   simp only [LinearMap.add_apply,LinearMap.dualMap_apply,LinearMap.sub_apply] at h ⊢
   rw [map_add,map_sub] at h; exact h
end SplitModelData
end LocalQisAndHomotopyTransfer
section SymDualAndEval
variable (L:Type*) [CommRing L] [Algebra ℂ L]
def bd {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u v:be L E V r i):L:=
 ∑f:ar E V r i,u f*v f
lemma fr {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u₁ u₂ v:be L E V r i) :
   bd L (u₁+u₂) v=bd L u₁ v+bd L u₂ v:=by
 simp [bd,add_mul,Finset.sum_add_distrib]
lemma fd {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u v₁ v₂:be L E V r i) :
   bd L u (v₁+v₂)=bd L u v₁+bd L u v₂:=by
 simp [bd,mul_add,Finset.sum_add_distrib]
lemma dO {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (c:L) (u v:be L E V r i) :
   bd L (c•u) v=c*bd L u v:=by
 simp only [bd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
 refine Finset.sum_congr rfl fun f _=>by ring
lemma dq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (c:L) (u v:be L E V r i) :
   bd L u (c•v)=c*bd L u v:=by
 simp only [bd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
 refine Finset.sum_congr rfl fun f _=>by ring
lemma cG {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u v:be L E V r i) :
   bd L u v=bd L v u:=
 Finset.sum_congr rfl fun f _=>mul_comm _ _
lemma dY {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u:be L E V r i) (f:ar E V r i) :
   bd L u (Pi.single f 1)=u f:=by
 dsimp [bd]
 rw [Finset.sum_eq_single f]
 · simp
 · intro g _ hne; simp [Pi.single_eq_of_ne hne]
 · intro h; exact absurd (Finset.mem_univ f) h
lemma hW {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} {u₁ u₂:be L E V r i} (h:∀v,bd L u₁ v=bd L u₂ v) :
   u₁=u₂:=by
 funext f
 have hf:=h (Pi.single f 1)
 simpa [dY] using hf
lemma bB {E V:Type} {r i:ℕ}
   (σ:Equiv.Perm (Fin r)) (f:ar E V r i) :
   ae σ⁻¹ (aa (ai σ f).1) (ai σ f).2 =
     ae σ (aa f.1) f.2:=by
 have h1:=dV σ⁻¹ σ (aa f.1) f.2
 rw [inv_mul_cancel,dU] at h1
 have gV:=bq σ⁻¹
   (S₁:=(aa f.1).map σ.toEmbedding) (S₂:=aa (ai σ f).1)
   (by rw [Finset.card_map,f.2]) (ai σ f).2 (cb σ f).symm
 rw [gV] at h1
 have hsq:ae σ (aa f.1) f.2*ae σ (aa f.1) f.2=1:=by
   rcases Int.units_eq_one_or (ae σ (aa f.1) f.2) with h|h <;> simp [h]
 calc ae σ⁻¹ (aa (ai σ f).1) (ai σ f).2
    =ae σ⁻¹ (aa (ai σ f).1) (ai σ f).2 *
         (ae σ (aa f.1) f.2*ae σ (aa f.1) f.2):=by
         rw [hsq,mul_one]
   _=(ae σ⁻¹ (aa (ai σ f).1) (ai σ f).2 *
         ae σ (aa f.1) f.2)*ae σ (aa f.1) f.2:=by
         rw [mul_assoc]
   _=1*ae σ (aa f.1) f.2:=by rw [← h1]
   _=ae σ (aa f.1) f.2:=one_mul _
lemma fz {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (σ:Equiv.Perm (Fin r)) (u v:be L E V r i) :
   bd L (aB L σ u) v=bd L u (aB L σ⁻¹ v):=by
 dsimp [bd,aB]
 let e:ar E V r i≃ar E V r i:=
   { toFun:=ai σ⁻¹
     invFun:=ai σ
     left_inv:=fun f=>by rw [← bv,mul_inv_cancel,bu]
     right_inv:=fun f=>by rw [← bv,inv_mul_cancel,bu] }
 rw [← Equiv.sum_comp e.symm]
 refine Finset.sum_congr rfl fun f _=>?_
 change ap L (ae σ⁻¹ (aa (ai σ f).1) (ai σ f).2) *
     u (ai σ⁻¹ (ai σ f))*v (ai σ f) =
     u f*(ap L (ae σ⁻¹⁻¹ (aa f.1) f.2)*v (ai σ⁻¹⁻¹ f))
 rw [← bv,inv_mul_cancel,bu,inv_inv,bB]
 ring
lemma fc {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u v:be L E V r i) :
   bd L (reynoldsT L E V r i u).1 v=bd L u (reynoldsT L E V r i v).1:=by
 change bd L (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Equiv.Perm (Fin r),aB L σ u) v =
   bd L u (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Equiv.Perm (Fin r),aB L σ v)
 rw [dO,dq]
 congr 1
 simp only [bd,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
 rw [Finset.sum_comm]
 conv_rhs=>rw [Finset.sum_comm]
 rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
 refine Finset.sum_congr rfl fun σ _=>?_
 exact fz L σ⁻¹ u v
noncomputable def symDualEquiv (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ):SymMod L E V r i ≃ₗ[L] Module.Dual L (SymMod L E V r i) where
 toFun α:=
   { toFun:=fun u=>bd L α.1 u.1
     map_add':=fun u₁ u₂=>fd L α.1 u₁.1 u₂.1
     map_smul':=fun c u=>by simpa [smul_eq_mul] using dq L c α.1 u.1 }
 invFun φ:=reynoldsT L E V r i (fun f=>φ (reynoldsT L E V r i (Pi.single f 1)))
 map_add' α₁ α₂:=by
   apply LinearMap.ext; intro u; exact fr L α₁.1 α₂.1 u.1
 map_smul' c α:=by
   apply LinearMap.ext; intro u
   simpa [smul_eq_mul] using dO L c α.1 u.1
 left_inv α:=by
   have om:(fun f=>bd L α.1 (reynoldsT L E V r i (Pi.single f 1)).1)=α.1:=by
     funext f
     rw [← fc,bj,dY]
   change reynoldsT L E V r i (fun f=>bd L α.1 (reynoldsT L E V r i (Pi.single f 1)).1)=α
   rw [om,bj]
 right_inv φ:=by
   apply LinearMap.ext; intro u
   change bd L (reynoldsT L E V r i (fun f=>φ (reynoldsT L E V r i (Pi.single f 1)))).1 u.1=φ u
   rw [fc,bj]
   dsimp [bd]
   have me:(∑f:ar E V r i,φ (reynoldsT L E V r i (Pi.single f 1))*u.1 f) =
       φ (reynoldsT L E V r i (∑f:ar E V r i,u.1 f•Pi.single f 1)):=by
     rw [map_sum,map_sum]
     refine Finset.sum_congr rfl fun f _=>?_
     rw [map_smul,map_smul,smul_eq_mul,mul_comm]
   rw [me]
   have hu:(∑f:ar E V r i,u.1 f•Pi.single f (1:L))=u.1:=by
     funext g
     rw [Finset.sum_apply,Finset.sum_eq_single g]
     · simp
     · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h; exact absurd (Finset.mem_univ g) h
   rw [hu,bj]
def dc {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) :
   be L E V r i →ₗ[L] be L E V r (i+1) where
 toFun w f:=
   ∑j:Fin r,
     match hf:f.1 j with
    |Sum.inr _=>0
    |Sum.inl e=>
       ((-1:L)^af (aa f.1) j) *
         ∑v:V,φ v e*w (aw f j (by rw [hf]; simp) v)
 map_add' _ _:=by
   funext f; simp only [Pi.add_apply,← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   split
   · simp
   · simp [mul_add,Finset.sum_add_distrib]
 map_smul' c w:=by
   funext f; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   split
   · exact (mul_zero c).symm
   · rw [← mul_assoc,mul_comm c,mul_assoc]
     refine congrArg _ ?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun v _=>by ring
lemma cQ {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (u:be L E V r (i+1)) (w:be L E V r i) :
   bd L (bP L φ r i u) w=bd L u (dc L φ r i w):=by
 change (∑g:ar E V r i,(∑j:Fin r,match hg:g.1 j with
    |Sum.inl _=>(0:L)
    |Sum.inr v=>((-1:L)^af (aa g.1) j) *
         ∑e:E,φ v e*u (ac g j (by rw [hg]; simp) e))*w g) =
   ∑f:ar E V r (i+1),u f*(∑j:Fin r,match hf:f.1 j with
    |Sum.inr _=>(0:L)
    |Sum.inl e=>((-1:L)^af (aa f.1) j) *
         ∑v:V,φ v e*w (aw f j (by rw [hf]; simp) v))
 have nI:∀g:ar E V r i,
     (∑j:Fin r,match hg:g.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v=>((-1:L)^af (aa g.1) j) *
           ∑e:E,φ v e*u (ac g j (by rw [hg]; simp) e))*w g =
     ∑j:Fin r,(match hg:g.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v=>((-1:L)^af (aa g.1) j) *
           ∑e:E,φ v e*u (ac g j (by rw [hg]; simp) e))*w g:=
   fun g=>Finset.sum_mul _ _ _
 have nE:∀f:ar E V r (i+1),
     u f*(∑j:Fin r,match hf:f.1 j with
      |Sum.inr _=>(0:L)
      |Sum.inl e=>((-1:L)^af (aa f.1) j) *
           ∑v:V,φ v e*w (aw f j (by rw [hf]; simp) v)) =
     ∑j:Fin r,u f*(match hf:f.1 j with
      |Sum.inr _=>(0:L)
      |Sum.inl e=>((-1:L)^af (aa f.1) j) *
           ∑v:V,φ v e*w (aw f j (by rw [hf]; simp) v)):=
   fun f=>Finset.mul_sum _ _ _
 simp_rw [nI,nE]
 rw [Finset.sum_comm]
 conv_rhs=>rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun j _=>?_
 have kZ :
     (∑g:ar E V r i,
       (match hg:g.1 j with
        |Sum.inl _=>(0:L)
        |Sum.inr v=>((-1:L)^af (aa g.1) j) *
             ∑e:E,φ v e*u (ac g j (by rw [hg]; simp) e))*w g) =
     ∑p∈(Finset.univ:Fs (ar E V r i×E)).filter (fun p=>¬(p.1.1 j).isLeft),
       match hp:p.1.1 j with
      |Sum.inl _=>(0:L)
      |Sum.inr v=>((-1:L)^af (aa p.1.1) j) *
           φ v p.2*u (ac p.1 j (by rw [hp]; simp) p.2)*w p.1:=by
   rw [Finset.sum_filter,Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun g _=>?_
   split
   · rename_i e hg; simp [hg]
   · rename_i v hg
     rw [mul_comm _ (w g),← mul_assoc,mul_comm (w g),mul_assoc,Finset.mul_sum,Finset.mul_sum]
     refine Finset.sum_congr rfl fun e _=>?_
     rw [if_pos (by simp [hg])]
     split
     · rename_i _ h'; rw [hg] at h'; cases h'
     · rename_i v' h'; rw [hg] at h'; injection h' with h'; subst h'; ring
 have kX :
     (∑f:ar E V r (i+1),
       u f*match hf:f.1 j with
        |Sum.inr _=>(0:L)
        |Sum.inl e=>((-1:L)^af (aa f.1) j) *
             ∑v:V,φ v e*w (aw f j (by rw [hf]; simp) v)) =
     ∑q∈(Finset.univ:Fs (ar E V r (i+1)×V)).filter (fun q=>(q.1.1 j).isLeft),
       match hq:q.1.1 j with
      |Sum.inr _=>(0:L)
      |Sum.inl e=>((-1:L)^af (aa q.1.1) j) *
           φ q.2 e*u q.1*w (aw q.1 j (by rw [hq]; simp) q.2):=by
   rw [Finset.sum_filter,Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun f _=>?_
   split
   · rename_i v hf; simp [hf]
   · rename_i e hf
     rw [← mul_assoc,mul_comm (u f),mul_assoc,Finset.mul_sum,Finset.mul_sum]
     refine Finset.sum_congr rfl fun v _=>?_
     rw [if_pos (by simp [hf])]
     split
     · rename_i _ h'; rw [hf] at h'; cases h'
     · rename_i e' h'; rw [hf] at h'; injection h' with h'; subst h'; ring
 rw [kZ,kX]
 refine Finset.sum_bij
   (fun p hp=>
     let hR:¬(p.1.1 j).isLeft:=(Finset.mem_filter.mp hp).2
     (ac p.1 j hR p.2,
       match hp':p.1.1 j with
      |Sum.inr v=>v
      |Sum.inl _=>(hR (by rw [hp']; simp)).elim))
   (fun p hp=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ac]⟩)
   (fun p₁ hp₁ p₂ hp₂ heq=>by
     have hR₁:¬(p₁.1.1 j).isLeft:=(Finset.mem_filter.mp hp₁).2
     have hR₂:¬(p₂.1.1 j).isLeft:=(Finset.mem_filter.mp hp₂).2
     have h1:ac p₁.1 j hR₁ p₁.2=ac p₂.1 j hR₂ p₂.2:=congrArg Prod.fst heq
     have h2:=congrArg Prod.snd heq
     have he:p₁.2=p₂.2:=by
       have hj:=congrFun (congrArg Subtype.val h1) j
       simp only [ac,Function.update_self,Sum.inl.injEq] at hj; exact hj
     apply Prod.ext _ he; apply Subtype.ext; funext t
     by_cases htj:t=j
     · subst htj
       cases hp₁':p₁.1.1 t with
      |inl _=>exact (hR₁ (by rw [hp₁']; simp)).elim
      |inr v₁=>
         cases hp₂':p₂.1.1 t with
        |inl _=>exact (hR₂ (by rw [hp₂']; simp)).elim
        |inr v₂=>
           have hl:(match hp':p₁.1.1 t with|Sum.inr v=>v|Sum.inl _=>(hR₁ (by rw [hp']; simp)).elim)=v₁:=by
             split
             · rename_i v h'; rw [hp₁'] at h'; injection h' with h'; exact h'.symm
             · rename_i _ h'; rw [hp₁'] at h'; cases h'
           have hr:(match hp':p₂.1.1 t with|Sum.inr v=>v|Sum.inl _=>(hR₂ (by rw [hp']; simp)).elim)=v₂:=by
             split
             · rename_i v h'; rw [hp₂'] at h'; injection h' with h'; exact h'.symm
             · rename_i _ h'; rw [hp₂'] at h'; cases h'
           rw [hl.symm.trans (h2.trans hr)]
     · have ht:=congrFun (congrArg Subtype.val h1) t
       simp only [ac,Function.update_of_ne htj] at ht; exact ht)
   (fun q hq=>by
     have hL:(q.1.1 j).isLeft:=(Finset.mem_filter.mp hq).2
     cases hqj:q.1.1 j with
    |inr _=>exact (by simp [hqj] at hL)
    |inl e₁=>
       let g₀:ar E V r i:=aw q.1 j hL q.2
       have hg₀j:g₀.1 j=Sum.inr q.2:=by simp [g₀,aw]
       refine ⟨(g₀,e₁),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hg₀j]⟩,?_⟩
       apply Prod.ext
       · apply Subtype.ext; funext t
         by_cases htj:t=j
         · subst htj; simp [ac,hqj]
         · simp [ac,g₀,aw,htj]
       · split
         · rename_i v h'; rw [hg₀j] at h'; injection h' with h'; exact h'.symm
         · rename_i _ h'; rw [hg₀j] at h'; cases h')
   (fun p hp=>by
     have hR:¬(p.1.1 j).isLeft:=(Finset.mem_filter.mp hp).2
     dsimp only
     split
     · rename_i _ hm; exact (hR (by rw [hm]; simp)).elim
     · rename_i v hm
       have ds:(ac p.1 j hR p.2).1 j=Sum.inl p.2:=by simp [ac]
       split
       · rename_i _ h'; rw [ds] at h'; cases h'
       · rename_i e' h'
         rw [ds] at h'; injection h' with h'; subst h'
         have dj:(match hp':p.1.1 j with|Sum.inr v'=>v'|Sum.inl _=>(hR (by rw [hp']; simp)).elim)=v:=by
           split
           · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
           · rename_i _ h'; rw [hm] at h'; cases h'
         have nB:aw (ac p.1 j hR p.2) j (by simp [ac]) v=p.1:=by
           apply Subtype.ext; funext t
           by_cases htj:t=j
           · subst htj; simp [aw,hm]
           · simp [aw,ac,htj]
         have hrk:af (aa (ac p.1 j hR p.2).1) j=af (aa p.1.1) j:=by
           rw [bx]
           dsimp [af]
           refine congrArg Finset.card ?_
           ext t; simp only [Finset.mem_filter,Finset.mem_insert]
           exact ⟨fun ⟨h1,h2⟩=>⟨h1.resolve_left (fun he=>lt_irrefl j (he▸h2)),h2⟩,
                  fun ⟨hs,hlt⟩=>⟨Or.inr hs,hlt⟩⟩
         rw [dj,nB,hrk])
lemma gB {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (σ:Equiv.Perm (Fin r)) (w:be L E V r i) :
   dc L φ r i (aB L σ w)=aB L σ (dc L φ r i w):=by
 apply hW L; intro u
 rw [cG,← cQ,cG,fz,cG,← dZ,
     cQ,cG,← fz]
def diffSymDual {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) :
   SymMod L E V r i →ₗ[L] SymMod L E V r (i+1) where
 toFun w:=⟨dc L φ r i w.1,fun σ=>by rw [← gB,w.2 σ]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma bH {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (r i:ℕ) (w:SymMod L E V r i) :
   symDualEquiv L E V r (i+1) (diffSymDual L φ r i w) =
     (diffSym L φ r i).dualMap (symDualEquiv L E V r i w):=by
 apply LinearMap.ext; intro u
 change bd L (dc L φ r i w.1) u.1=bd L w.1 (bP L φ r i u.1)
 rw [cG,← cQ,cG]
def hZ {E V:Type} {r i:ℕ} (g:ar E V (r+1) i)
   (fP:¬(g.1 (Fin.last r)).isLeft):ar E V r i:=
 ⟨fun t=>g.1 t.castSucc,by
   have ey:aa g.1=(aa (fun t:Fin r=>g.1 t.castSucc)).map Fin.castSuccEmb:=by
     ext j
     refine Fin.lastCases ?_ (fun t=>?_) j
     · simp [aa,fP]
     · simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
         Fin.castSuccEmb_apply]
       exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩; exact Fin.castSucc_inj.mp hst▸hs⟩
   have hc:=g.2
   rw [ey,Finset.card_map] at hc
   exact hc⟩
end SymDualAndEval
section SymGradedSection
lemma hJ {R S:Type*} [CommRing R] [CommRing S] (ψ:R →+* S)
   {E V:Type} {r i:ℕ} (σ:Equiv.Perm (Fin r)) (u:be R E V r i) (f:ar E V r i) :
   aB S σ (fun g=>ψ (u g)) f=ψ (aB R σ u f):=by
 dsimp [aB]
 rw [map_mul]
 congr 1
 rcases Int.units_eq_one_or (ae σ⁻¹ (aa f.1) f.2) with h|h
 · rw [h,aM,aM,map_one]
 · rw [h,aO,aO,map_neg,map_one]
end SymGradedSection
section ChartAndGradedOps
abbrev bJ (a b:ℕ):=Fin (b*a+b-1)
abbrev eE (a b:ℕ):=Fin (b*a+1)
end ChartAndGradedOps
section PairingCore
variable (L:Type*) [CommRing L]
lemma cy {r k:ℕ} (σ:Equiv.Perm (Fin r)) (S:Fs (Fin r))
   (hS:S.card=k) (a:Fin k) :
   (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])) (al σ S hS a):Fin r) =
     σ ((S.orderIsoOfFin hS a):Fin r):=by
 dsimp only [al,Equiv.trans_apply]
 exact congrArg Subtype.val (((S.map σ.toEmbedding).orderIsoOfFin _).apply_symm_apply _)
lemma dw {r k:ℕ} (τ:Equiv.Perm (Fin r))
   (S:Fs (Fin r)) (hS:S.card=k) :
   ((ae τ S hS:ℤ)) =
     (-1:ℤ)^(Finset.univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈S∧p.2∈S∧τ p.2< τ p.1).card:=by
 let eS:=S.orderIsoOfFin hS
 let eT:=(S.map τ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])
 let π:=al τ S hS
 have hπ:∀a b:Fin k,π a< π b↔τ (eS a:Fin r)< τ (eS b:Fin r):=fun a b=>by
   have h1:(eT (π a):Fin r)=τ (eS a:Fin r):=cy τ S hS a
   have h2:(eT (π b):Fin r)=τ (eS b:Fin r):=cy τ S hS b
   rw [← h1,← h2]
   exact eT.lt_iff_lt.symm
 have bz:(Finset.univ.filter fun p:Fin k×Fin k=>p.1< p.2∧π p.2< π p.1).card =
     (Finset.univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈S∧p.2∈S∧τ p.2< τ p.1).card:=by
   refine Finset.card_bij (fun p _=>((eS p.1:Fin r),(eS p.2:Fin r))) ?_ ?_ ?_
   · intro ⟨a,b⟩ h
     simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
     exact ⟨eS.lt_iff_lt.mpr h.1,(eS a).2,(eS b).2,(hπ b a).mp h.2⟩
   · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ h
     have h1:a₁=a₂:=eS.injective (Subtype.ext (Prod.mk.inj h).1)
     have h2:b₁=b₂:=eS.injective (Subtype.ext (Prod.mk.inj h).2)
     exact Prod.ext h1 h2
   · intro ⟨x,y⟩ h
     simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h
     let a:=eS.symm ⟨x,h.2.1⟩
     let b:=eS.symm ⟨y,h.2.2.1⟩
     have ha:(eS a:Fin r)=x:=congrArg Subtype.val (eS.apply_symm_apply ⟨x,h.2.1⟩)
     have hb:(eS b:Fin r)=y:=congrArg Subtype.val (eS.apply_symm_apply ⟨y,h.2.2.1⟩)
     refine ⟨(a,b),?_,Prod.ext ha hb⟩
     simp only [Finset.mem_filter,Finset.mem_univ,true_and]
     rw [← ha,← hb] at h
     exact ⟨eS.lt_iff_lt.mp h.1,(hπ b a).mpr h.2.2.2⟩
 have jW:∀(π:Equiv.Perm (Fin k)),
     ((Equiv.Perm.sign π:ℤ)) =
       (-1:ℤ)^(Finset.univ.filter fun p:Fin k×Fin k=>p.1< p.2∧π p.2< π p.1).card:=by
   intro π
   have dK:((Equiv.Perm.sign π:ℤ)) =
       ∏p∈Finset.univ.filter (fun p:Fin k×Fin k=>p.1< p.2),
         if π p.2< π p.1 then (-1:ℤ) else 1:=by
     induction π using Equiv.Perm.swap_induction_on with
     |one=>
       simp only [map_one,Units.val_one,Equiv.Perm.coe_one,id_eq]
       symm
       refine Finset.prod_eq_one fun p hp=>?_
       have hlt:=(Finset.mem_filter.mp hp).2
       simp [not_lt.mpr (le_of_lt hlt)]
     |swap_mul π' a b hab ih=>
       rw [map_mul,Equiv.Perm.sign_swap hab,Units.val_mul,Units.val_neg,Units.val_one,
         neg_one_mul,ih]
       let P:=Finset.univ.filter (fun p:Fin k×Fin k=>p.1< p.2)
       let sgn:Equiv.Perm (Fin k)->ℤ:=fun ρ=>
         ∏p∈P,if ρ p.2< ρ p.1 then (-1:ℤ) else 1
       suffices hflip:sgn (Equiv.swap a b*π')=-sgn π' by exact hflip.symm
       let V:Equiv.Perm (Fin k)->ℤ:=fun ρ=>∏p∈P,((ρ p.2:ℤ)-(ρ p.1:ℤ))
       have lG:∀ρ:Equiv.Perm (Fin k),
           V ρ=sgn ρ*∏p∈P,|((ρ p.2:ℤ)-(ρ p.1:ℤ))|:=fun ρ=>by
         dsimp only [V,sgn]
         rw [← Finset.prod_mul_distrib]
         refine Finset.prod_congr rfl fun p _=>?_
         split_ifs with hlt
         · have hlt':(ρ p.2:ℤ)<(ρ p.1:ℤ):=Int.ofNat_lt.mpr hlt
           rw [abs_of_neg (sub_neg.mpr hlt')]; ring
         · have hle':(ρ p.1:ℤ)≤(ρ p.2:ℤ):=Int.ofNat_le.mpr (not_lt.mp hlt)
           rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hle')]
       have nD:(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|)≠0:=by
         rw [Finset.prod_ne_zero_iff]
         intro p hp
         have hlt:=(Finset.mem_filter.mp hp).2
         have hne:π' p.2≠π' p.1:=fun h=>ne_of_gt hlt (π'.injective h)
         exact abs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne))
       have mz:V (Equiv.swap a b*π')=-V π':=by
         wlog hxy:π'⁻¹ a< π'⁻¹ b generalizing a b
         · have hne:π'⁻¹ a≠π'⁻¹ b:=fun h=>hab (π'⁻¹.injective h)
           have hlt:π'⁻¹ b< π'⁻¹ a:=lt_of_le_of_ne (not_lt.mp hxy) hne.symm
           rw [Equiv.swap_comm]
           exact this b a hab.symm hlt
         let x:=π'⁻¹ a
         let y:=π'⁻¹ b
         let τ:Equiv.Perm (Fin k):=Equiv.swap x y
         have hτ_eq:∀z,(Equiv.swap a b*π') z=π' (τ z):=fun z=>by
           dsimp only [τ,x,y,Equiv.Perm.mul_apply]
           by_cases hz1:z=π'⁻¹ a
           · subst hz1; simp
           · by_cases hz2:z=π'⁻¹ b
             · subst hz2; simp
             · have h1:π' z≠a:=fun h=>hz1 (by rw [← h]; exact (π'.symm_apply_apply z).symm)
               have h2:π' z≠b:=fun h=>hz2 (by rw [← h]; exact (π'.symm_apply_apply z).symm)
               rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_of_ne_of_ne hz1 hz2]
         have jG:(x,y)∈P:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩
         dsimp only [V]
         rw [← Finset.mul_prod_erase _ _ jG,← Finset.mul_prod_erase _ _ jG]
         have mZ:(((Equiv.swap a b*π') y:ℤ)-((Equiv.swap a b*π') x:ℤ)) =
             -(((π' y:ℤ)-(π' x:ℤ))):=by
           rw [hτ_eq,hτ_eq]; simp [τ]
         rw [mZ,neg_mul]
         congr 1
         congr 1
         let Mid:=Finset.univ.filter fun i:Fin k=>x< i∧i< y
         let km:=Mid.biUnion fun i=>{(x,i),(i,y)}
         let Prest:=(P.erase (x,y))\km
         have ij:km⊆P.erase (x,y):=by
           intro p hp
           rcases Finset.mem_biUnion.mp hp with ⟨i,hi,hp'⟩
           have hi':=(Finset.mem_filter.mp hi).2
           simp only [Finset.mem_insert,Finset.mem_singleton] at hp'
           rcases hp' with rfl|rfl
           · exact Finset.mem_erase.mpr ⟨by intro h; cases h; exact ne_of_lt hi'.2 rfl,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.1⟩⟩
           · exact Finset.mem_erase.mpr ⟨by intro h; cases h; exact ne_of_lt hi'.1 rfl,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.2⟩⟩
         rw [← Finset.prod_sdiff ij,← Finset.prod_sdiff ij]
         have nF:(∏p∈P.erase (x,y)\km,(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ))) =
             ∏p∈P.erase (x,y)\km,((π' p.2:ℤ)-(π' p.1:ℤ)):=by
           refine Finset.prod_bij (fun (p:Fin k×Fin k) _=>(τ p.1,τ p.2)) ?_ ?_ ?_ ?_
           · intro ⟨u,v⟩ hp
             have cJ:=(Finset.mem_sdiff.mp hp).1
             have ba:=(Finset.mem_sdiff.mp hp).2
             have hne:(u,v)≠(x,y):=(Finset.mem_erase.mp cJ).1
             have hlt:u< v:=(Finset.mem_filter.mp (Finset.mem_erase.mp cJ).2).2
             have fN:∀i,x< i->i< y->(u,v)≠(x,i)∧(u,v)≠(i,y):=by
               intro i h1 h2
               refine ⟨fun h=>ba (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,by simp [h]⟩),
                 fun h=>ba (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,by simp [h]⟩)⟩
             have hτlt:τ u< τ v:=by
               by_cases hu:u=x
               · subst hu
                 have hvy:v≠y:=fun h=>hne (Prod.ext rfl h)
                 have hgv:y< v:=by
                   by_contra hle; exact (fN v hlt (lt_of_le_of_ne (not_lt.mp hle) hvy)).1 rfl
                 dsimp only [τ]
                 rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hgv)) (ne_of_gt hgv)]
                 exact hgv
               · by_cases hu2:u=y
                 · subst hu2
                   dsimp only [τ]
                   rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hlt)) (ne_of_gt hlt)]
                   exact lt_trans hxy hlt
                 · by_cases hv:v=x
                   · subst hv
                     dsimp only [τ]
                     rw [Equiv.swap_apply_of_ne_of_ne hu hu2,Equiv.swap_apply_left]
                     exact lt_trans hlt hxy
                   · by_cases hv2:v=y
                     · subst hv2
                       have hux:u< x:=by
                         by_contra hle; exact (fN u (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hu)) hlt).2 rfl
                       dsimp only [τ]
                       rw [Equiv.swap_apply_of_ne_of_ne hu hu2,Equiv.swap_apply_right]
                       exact hux
                     · dsimp only [τ]
                       rw [Equiv.swap_apply_of_ne_of_ne hu hu2,Equiv.swap_apply_of_ne_of_ne hv hv2]
                       exact hlt
             refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hτlt⟩⟩,?_⟩
             · intro h
               have h1:u=y:=by have:=congrArg τ (Prod.mk.inj h).1; simpa [τ] using this
               have h2:v=x:=by have:=congrArg τ (Prod.mk.inj h).2; simpa [τ] using this
               omega
             · intro hmid
               rcases Finset.mem_biUnion.mp hmid with ⟨i,hi,hp'⟩
               have hi':=(Finset.mem_filter.mp hi).2
               have fS:i≠x∧i≠y:=⟨ne_of_gt hi'.1,ne_of_lt hi'.2⟩
               simp only [Finset.mem_insert,Finset.mem_singleton] at hp'
               rcases hp' with h1|h1
               · have hu:u=y:=by
                   have:=congrArg τ (Prod.mk.inj h1).1; simpa [τ] using this
                 have hv:v=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).2
                   simpa [τ,Equiv.swap_apply_of_ne_of_ne fS.1 fS.2] using this
                 omega
               · have hu:u=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).1
                   simpa [τ,Equiv.swap_apply_of_ne_of_ne fS.1 fS.2] using this
                 have hv:v=x:=by
                   have:=congrArg τ (Prod.mk.inj h1).2; simpa [τ] using this
                 omega
           · intro p₁ _ p₂ _ h
             exact Prod.ext (τ.injective (Prod.mk.inj h).1) (τ.injective (Prod.mk.inj h).2)
           · intro q hq
             refine ⟨(τ q.1,τ q.2),?_,by simp [τ]⟩
             have cJ:=(Finset.mem_sdiff.mp hq).1
             have ba:=(Finset.mem_sdiff.mp hq).2
             have hne:q≠(x,y):=(Finset.mem_erase.mp cJ).1
             have hlt:q.1< q.2:=(Finset.mem_filter.mp (Finset.mem_erase.mp cJ).2).2
             have fN:∀i,x< i->i< y->q≠(x,i)∧q≠(i,y):=by
               intro i h1 h2
               refine ⟨fun h=>ba (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,by simp [h]⟩),
                 fun h=>ba (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩,by simp [h]⟩)⟩
             rcases q with ⟨u,v⟩
             dsimp only at hlt
             have hτlt:τ u< τ v:=by
               by_cases hu:u=x
               · subst hu
                 have hvy:v≠y:=fun h=>hne (Prod.ext rfl h)
                 have hgv:y< v:=by
                   by_contra hle; exact (fN v hlt (lt_of_le_of_ne (not_lt.mp hle) hvy)).1 rfl
                 dsimp only [τ]
                 rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hgv)) (ne_of_gt hgv)]
                 exact hgv
               · by_cases hu2:u=y
                 · subst hu2
                   dsimp only [τ]
                   rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hlt)) (ne_of_gt hlt)]
                   exact lt_trans hxy hlt
                 · by_cases hv:v=x
                   · subst hv
                     dsimp only [τ]
                     rw [Equiv.swap_apply_of_ne_of_ne hu hu2,Equiv.swap_apply_left]
                     exact lt_trans hlt hxy
                   · by_cases hv2:v=y
                     · subst hv2
                       have hux:u< x:=by
                         by_contra hle; exact (fN u (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hu)) hlt).2 rfl
                       dsimp only [τ]
                       rw [Equiv.swap_apply_of_ne_of_ne hu hu2,Equiv.swap_apply_right]
                       exact hux
                     · dsimp only [τ]
                       rw [Equiv.swap_apply_of_ne_of_ne hu hu2,Equiv.swap_apply_of_ne_of_ne hv hv2]
                       exact hlt
             refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hτlt⟩⟩,?_⟩
             · intro h
               have h1:u=y:=by have:=congrArg τ (Prod.mk.inj h).1; simpa [τ] using this
               have h2:v=x:=by have:=congrArg τ (Prod.mk.inj h).2; simpa [τ] using this
               omega
             · intro hmid
               rcases Finset.mem_biUnion.mp hmid with ⟨i,hi,hp'⟩
               have hi':=(Finset.mem_filter.mp hi).2
               have fS:i≠x∧i≠y:=⟨ne_of_gt hi'.1,ne_of_lt hi'.2⟩
               simp only [Finset.mem_insert,Finset.mem_singleton] at hp'
               rcases hp' with h1|h1
               · have hu:u=y:=by have:=congrArg τ (Prod.mk.inj h1).1; simpa [τ] using this
                 have hv:v=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).2
                   simpa [τ,Equiv.swap_apply_of_ne_of_ne fS.1 fS.2] using this
                 omega
               · have hu:u=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).1
                   simpa [τ,Equiv.swap_apply_of_ne_of_ne fS.1 fS.2] using this
                 have hv:v=x:=by have:=congrArg τ (Prod.mk.inj h1).2; simpa [τ] using this
                 omega
           · intro p _; simp only [hτ_eq]
         have oy:(∏p∈km,(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ))) =
             ∏p∈km,((π' p.2:ℤ)-(π' p.1:ℤ)):=by
           have ja:(Mid:Set (Fin k)).PairwiseDisjoint (fun i=>({(x,i),(i,y)}:Fs (Fin k×Fin k))):=by
             intro i₁ hi₁ i₂ hi₂ hne
             have h1:=(Finset.mem_filter.mp hi₁).2
             have h2:=(Finset.mem_filter.mp hi₂).2
             change Disjoint _ _
             rw [Finset.disjoint_left]; intro p hp1 hp2
             simp only [Finset.mem_insert,Finset.mem_singleton] at hp1 hp2
             rcases hp1 with rfl|rfl <;> rcases hp2 with h|h
             · exact hne (Prod.mk.inj h).2
             · exact ne_of_lt h2.1 (Prod.mk.inj h).1
             · exact ne_of_lt h1.1 (Prod.mk.inj h).1.symm
             · exact hne (Prod.mk.inj h).1
           rw [Finset.prod_biUnion ja,Finset.prod_biUnion ja]
           refine Finset.prod_congr rfl fun i hi=>?_
           have hi':=(Finset.mem_filter.mp hi).2
           have iQ:(x,i)≠(i,y):=fun h=>ne_of_lt hi'.1 (Prod.mk.inj h).1
           rw [Finset.prod_pair iQ,Finset.prod_pair iQ]
           simp only [hτ_eq,τ,Equiv.swap_apply_left,Equiv.swap_apply_right,
             Equiv.swap_apply_of_ne_of_ne (ne_of_gt hi'.1) (ne_of_lt hi'.2)]
           ring
         exact congrArg₂ (·*·) nF oy
       have ow:(∏p∈P,|(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ))|) =
           ∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|:=by
         let τ:Equiv.Perm (Fin k):=π'⁻¹*Equiv.swap a b*π'
         have hτ:∀x,(Equiv.swap a b*π') x=π' (τ x):=fun x=>by
           simp [τ,Equiv.Perm.mul_apply]
         refine Finset.prod_bij (fun (p:Fin k×Fin k) _=>if τ p.1< τ p.2 then (τ p.1,τ p.2) else (τ p.2,τ p.1))
           ?_ ?_ ?_ ?_
         · intro p hp
           have hne:τ p.1≠τ p.2:=fun h=>ne_of_lt (Finset.mem_filter.mp hp).2 (τ.injective h)
           simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
           split_ifs with h
           · exact h
           · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
         · intro p₁ hp₁ p₂ hp₂ heq
           have nf:τ p₁.1≠τ p₁.2:=fun h=>ne_of_lt (Finset.mem_filter.mp hp₁).2 (τ.injective h)
           have nd:τ p₂.1≠τ p₂.2:=fun h=>ne_of_lt (Finset.mem_filter.mp hp₂).2 (τ.injective h)
           split_ifs at heq with h1 h2
           · exact Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
           · exfalso
             have hfst := τ.injective (congrArg Prod.fst heq)
             have hsnd := τ.injective (congrArg Prod.snd heq)
             have hp1':=(Finset.mem_filter.mp hp₁).2
             have hp2':=(Finset.mem_filter.mp hp₂).2
             omega
           · exfalso
             have hfst := τ.injective (congrArg Prod.fst heq)
             have hsnd := τ.injective (congrArg Prod.snd heq)
             have hp1':=(Finset.mem_filter.mp hp₁).2
             have hp2':=(Finset.mem_filter.mp hp₂).2
             omega
           · exact Prod.ext (τ.injective (congrArg Prod.snd heq)) (τ.injective (congrArg Prod.fst heq))
         · intro q hq
           have mc:=(Finset.mem_filter.mp hq).2
           have hne:τ⁻¹ q.1≠τ⁻¹ q.2:=fun h=>ne_of_lt mc (τ⁻¹.injective h)
           rcases lt_or_gt_of_ne hne with h|h
           · refine ⟨(τ⁻¹ q.1,τ⁻¹ q.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
             simp [mc]
           · refine ⟨(τ⁻¹ q.2,τ⁻¹ q.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
             simp [not_lt.mpr (le_of_lt mc)]
         · intro p _
           simp only [hτ]
           split_ifs
           · rfl
           · exact abs_sub_comm _ _
       have dy:sgn (Equiv.swap a b*π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|) =
           (-sgn π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|):=by
         calc sgn (Equiv.swap a b*π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|)
            =sgn (Equiv.swap a b*π') *
                 (∏p∈P,|(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ))|):=by
               rw [ow]
           _=V (Equiv.swap a b*π'):=(lG _).symm
           _=-V π':=mz
           _=(-sgn π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|):=by rw [lG,neg_mul]
       exact mul_right_cancel₀ nD dy
   rw [dK]
   let P:=Finset.univ.filter (fun p:Fin k×Fin k=>p.1< p.2)
   let Q:=Finset.univ.filter (fun p:Fin k×Fin k=>p.1< p.2∧π p.2< π p.1)
   have hQP:Q⊆P:=fun p hp=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.1⟩
   rw [← Finset.prod_sdiff hQP]
   have h1:(∏p∈P\Q,if π p.2< π p.1 then (-1:ℤ) else 1)=1:=
     Finset.prod_eq_one fun p hp=>by
       have hlt:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
       have ba:¬(π p.2< π p.1):=fun h=>(Finset.mem_sdiff.mp hp).2
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,h⟩)
       rw [if_neg ba]
   have h2:(∏p∈Q,if π p.2< π p.1 then (-1:ℤ) else 1)=(-1:ℤ)^Q.card:=by
     rw [← Finset.prod_const]
     exact Finset.prod_congr rfl fun p hp=>if_pos (Finset.mem_filter.mp hp).2.2
   rw [h1,one_mul,h2]
 rw [← bz]
 exact jW π
def topIdx (n:ℕ):ar (Fin n) Unit n n:=
 ⟨fun t=>Sum.inl t,by simp [aa]⟩
def bl {n:ℕ} (f:ar (Fin n) Unit n n):Fin n->Fin n:=fun t=>
 match hf:f.1 t with
|Sum.inl e=>e
|Sum.inr _=>
   have hlt:(aa f.1).card< Fintype.card (Fin n):=
     Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
       ⟨Finset.subset_univ _,fun h=>by
         have ht:t∈aa f.1:=h▸Finset.mem_univ t
         simp [aa,hf] at ht⟩)
   (by rw [Fintype.card_fin,f.2] at hlt; omega:False).elim
lemma cf {n:ℕ} (f:ar (Fin n) Unit n n) (t:Fin n) :
   f.1 t=Sum.inl (bl f t):=by
 dsimp only [bl]
 split
 · rename_i e hf; exact hf
 · rename_i _ hf
   have hlt:(aa f.1).card< Fintype.card (Fin n):=
     Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
       ⟨Finset.subset_univ _,fun h=>by
         have ht:t∈aa f.1:=h▸Finset.mem_univ t
         simp [aa,hf] at ht⟩)
   rw [Fintype.card_fin,f.2] at hlt; omega
lemma bF {n:ℕ} (σ:Equiv.Perm (Fin n)) (h:(aa (topIdx n).1).card=n) :
   ae σ (aa (topIdx n).1) h=Equiv.Perm.sign σ:=by
 have fK:aa (topIdx n).1=Finset.univ:=by ext t; simp [aa,topIdx]
 have ey:(aa (topIdx n).1).map σ.toEmbedding=Finset.univ:=by
   rw [fK]; ext t; simp only [Finset.mem_map,Finset.mem_univ,true_and,iff_true]
   exact ⟨σ⁻¹ t,by simp⟩
 have ie:∀(S:Fs (Fin n)) (hS:S.card=n) (hU:S=Finset.univ) (t:Fin n),
     (S.orderIsoOfFin hS t:Fin n)=t:=by
   intro S hS hU t
   subst hU
   have heq:=Finset.orderEmbOfFin_unique (s:=(Finset.univ:Fs (Fin n))) (h:=hS)
     (f:=RelEmbedding.refl (·≤·)) (fun _=>Finset.mem_univ _) (fun _ _ h=>h)
   exact (congrFun heq t).symm
 have cO:al σ (aa (topIdx n).1) h=σ:=by
   apply Equiv.Perm.ext; intro t
   have hsp:=cy σ (aa (topIdx n).1) h t
   rw [ie _ _ ey,ie _ _ fK] at hsp
   exact hsp
 rw [ae,cO]
noncomputable def topGenSym (n:ℕ):SymMod L (Fin n) Unit n n:=
 ⟨fun f=>if h:Function.Bijective (bl f) then ap L (Equiv.Perm.sign (Equiv.ofBijective (bl f) h)) else 0,
  by
    intro σ; funext f
    dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk]
    have em:aa f.1=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin,f.2])
    have fL:aa f.1=aa (topIdx n).1:=by
      rw [em]; ext t; simp [aa,topIdx]
    have hks:ae σ⁻¹ (aa f.1) f.2=Equiv.Perm.sign σ⁻¹:=by
      have bt:∀(S:Fs (Fin n)) (hS:S.card=n),S=aa (topIdx n).1->
          ae σ⁻¹ S hS=Equiv.Perm.sign σ⁻¹:=by
        intro S hS hEq; subst hEq; exact bF σ⁻¹ hS
      exact bt (aa f.1) f.2 fL
    rw [hks,Equiv.Perm.sign_inv]
    have htf:bl (ai σ⁻¹ f)=bl f∘σ:=by
      funext t
      have h1:=cf (ai σ⁻¹ f) t
      have h2:=cf f (σ t)
      change f.1 (σ t)=Sum.inl (bl (ai σ⁻¹ f) t) at h1
      rw [h2] at h1; exact (Sum.inl.inj h1).symm
    by_cases hb:Function.Bijective (bl f)
    · have hb':Function.Bijective (bl (ai σ⁻¹ f)):=by
        rw [htf]; exact hb.comp σ.bijective
      rw [dif_pos hb,dif_pos hb']
      have kE:Equiv.ofBijective (bl (ai σ⁻¹ f)) hb' =
          (Equiv.ofBijective (bl f) hb)*σ:=by
        apply Equiv.Perm.ext; intro t; simp [htf,Equiv.Perm.mul_apply]
      rw [kE,map_mul,mul_comm (Equiv.Perm.sign _),
        br,← mul_assoc,← br]
      have hsq:Equiv.Perm.sign σ*Equiv.Perm.sign σ=1:=Int.units_mul_self _
      rw [hsq,aM,one_mul]
    · have hb':¬Function.Bijective (bl (ai σ⁻¹ f)):=by
        intro h; apply hb
        rw [htf] at h
        have:bl f=(bl f∘⇑σ)∘⇑σ⁻¹:=by funext t; simp
        rw [this]; exact h.comp σ⁻¹.bijective
      rw [dif_neg hb,dif_neg hb',mul_zero]⟩
lemma fZ (n:ℕ):(topGenSym L n).1 (topIdx n)=1:=by
 have hb:Function.Bijective (bl (topIdx n)):=by
   have:bl (topIdx n)=id:=by
     funext t; have:=cf (topIdx n) t; exact (Sum.inl.inj this).symm
   rw [this]; exact Function.bijective_id
 change (if h:Function.Bijective (bl (topIdx n)) then _ else 0)=1
 rw [dif_pos hb]
 have hid:Equiv.ofBijective (bl (topIdx n)) hb=1:=by
   apply Equiv.Perm.ext; intro t
   change bl (topIdx n) t=t
   have:=cf (topIdx n) t; exact (Sum.inl.inj this).symm
 rw [hid,map_one,aM]
lemma dX [Algebra ℂ L] (n:ℕ) (u:SymMod L (Fin n) Unit n n) :
   u=u.1 (topIdx n)•topGenSym L n:=by
 apply Subtype.ext; funext f
 change u.1 f=u.1 (topIdx n)*(topGenSym L n).1 f
 by_cases hb:Function.Bijective (bl f)
 · let π:Equiv.Perm (Fin n):=Equiv.ofBijective (bl f) hb
   have nt:f=ai π⁻¹ (topIdx n):=by
     apply Subtype.ext; funext t
     exact cf f t
   have cO:=congrFun (u.2 π) (topIdx n)
   dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk] at cO
   rw [bF,Equiv.Perm.sign_inv,← nt] at cO
   have hu:u.1 f=ap L (Equiv.Perm.sign π)*u.1 (topIdx n):=by
     have dy:=congrArg (ap L (Equiv.Perm.sign π)*·) cO
     rw [← mul_assoc,← br,Int.units_mul_self,aM,one_mul] at dy
     exact dy
   rw [hu]
   change _=u.1 (topIdx n)*(if h:Function.Bijective (bl f) then ap L (Equiv.Perm.sign (Equiv.ofBijective (bl f) h)) else 0)
   rw [dif_pos hb,mul_comm]
 ·
   have fO:¬Function.Injective (bl f):=fun hi=>hb (Finite.injective_iff_bijective.mp hi)
   rw [Function.Injective] at fO
   push Not at fO
   obtain ⟨t₁,t₂,heq,hne⟩:=fO
   let τ:Equiv.Perm (Fin n):=Equiv.swap t₁ t₂
   have oo:ai τ⁻¹ f=f:=by
     apply Subtype.ext; funext t
     change f.1 (τ t)=f.1 t
     rw [cf f (τ t),cf f t]
     by_cases h1:t=t₁
     · subst h1; simp [τ,heq]
     · by_cases h2:t=t₂
       · subst h2; simp [τ,heq]
       · simp [τ,Equiv.swap_apply_of_ne_of_ne h1 h2]
   have cO:=congrFun (u.2 τ) f
   dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk] at cO
   have em:aa f.1=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin,f.2])
   have fL:aa f.1=aa (topIdx n).1:=by
     rw [em]; ext t; simp [aa,topIdx]
   have hks:ae τ⁻¹ (aa f.1) f.2=Equiv.Perm.sign τ⁻¹:=by
     have bt:∀(S:Fs (Fin n)) (hS:S.card=n),S=aa (topIdx n).1->
         ae τ⁻¹ S hS=Equiv.Perm.sign τ⁻¹:=by
       intro S hS hEq; subst hEq; exact bF τ⁻¹ hS
     exact bt (aa f.1) f.2 fL
   rw [hks,oo,Equiv.Perm.sign_inv,Equiv.Perm.sign_swap hne,aO,neg_one_mul] at cO
   have h2u:(2:L)*u.1 f=0:=by
     calc (2:L)*u.1 f=u.1 f+u.1 f:=two_mul _
       _=(-u.1 f)+u.1 f:=congrArg (·+u.1 f) cO.symm
       _=0:=neg_add_cancel _
   have hu0:u.1 f=0:=by
     have fR:=congrArg (algebraMap ℂ L (2⁻¹:ℂ)*·) h2u
     simp only [mul_zero] at fR
     have oz:(2:L)=algebraMap ℂ L (2:ℂ):=by rw [map_ofNat]
     rw [oz,← mul_assoc,← map_mul] at fR
     norm_num at fR
     exact fR
   change u.1 f=u.1 (topIdx n)*(if h:Function.Bijective (bl f) then _ else 0)
   rw [hu0,dif_neg hb,mul_zero]
end PairingCore
section KernelHomotopy
variable (L:Type*) [CommRing L] [Algebra ℂ L]
theorem cU {E V:Type} [Fintype E] [DecidableEq E]
   [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V->L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v')
   (r i:ℕ) (u:SymMod L E V (r+1) i)
   (hu:bG L θ r i u=0) :
   bG L θ r (i+1) (homotopySym L QE QV Hmat (r+1) i u)=0:=by
 have iB:∀(k:Fin (r+1)) (f0:Fin (r+1)->E⊕V)
     (bz:((aa f0).erase k).card=i),
     (∑v:V,θ v*u.1 ⟨Function.update f0 k (Sum.inr v),by
       have:aa (Function.update f0 k (Sum.inr v))=(aa f0).erase k:=by
         ext t; by_cases ht:t=k
         · subst ht; simp [aa]
         · simp [aa,ht]
       rw [this,bz]⟩)=0:=by
   intro k f0 bz
   have kG:∀v:V,aa (Function.update f0 k (Sum.inr v))=(aa f0).erase k:=fun v=>by
     ext t; by_cases ht:t=k
     · subst ht; simp [aa]
     · simp [aa,ht]
   have bD:∀v:V,(aa (Function.update f0 k (Sum.inr v))).card=i:=fun v=>by
     rw [kG v,bz]
   let τ:Equiv.Perm (Fin (r+1)):=Equiv.swap k (Fin.last r)
   let g0:ar E V r i:=⟨fun t=>f0 (τ t.castSucc),by
     have ly:(aa (fun t:Fin r=>f0 (τ t.castSucc))).card=((aa f0).erase k).card:=by
       refine Finset.card_bij (fun t _=>τ t.castSucc) ?_ ?_ ?_
       · intro t ht
         simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and] at ht
         refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
         intro heq
         have:=τ.injective (heq.trans (by simp [τ]:k=τ (Fin.last r)))
         exact Fin.castSucc_ne_last t this
       · intro t₁ _ t₂ _ heq; exact Fin.castSucc_injective r (τ.injective heq)
       · intro s hs
         have nW:s≠k:=(Finset.mem_erase.mp hs).1
         have hsl:(f0 s).isLeft=true:=(Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2
         have hτne:τ s≠Fin.last r:=fun h=>
           nW (τ.injective (h.trans (by simp [τ]:Fin.last r=τ k)))
         refine ⟨(τ s).castPred hτne,?_,?_⟩
         · simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Fin.castSucc_castPred]
           simpa [τ] using hsl
         · simp [Fin.castSucc_castPred,τ]
     rw [ly,bz]⟩
   have jr:∀v:V,
       ai τ⁻¹ ⟨Function.update f0 k (Sum.inr v),bD v⟩=ad g0 v:=by
     intro v; apply Subtype.ext; funext t
     change Function.update f0 k (Sum.inr v) (τ t)=(ad g0 v).1 t
     refine Fin.lastCases ?_ ?_ t
     · simp [τ,ad]
     · intro s
       have hne:τ s.castSucc≠k:=fun h=>
         Fin.castSucc_ne_last s (τ.injective (h.trans (by simp [τ]:k=τ (Fin.last r))))
       simp [Function.update_of_ne hne,ad,g0]
   have kd:∀v:V,
       u.1 ⟨Function.update f0 k (Sum.inr v),bD v⟩ =
         ap L (ae τ⁻¹ ((aa f0).erase k) bz)*u.1 (ad g0 v):=by
     intro v
     have hp:=congrFun (u.2 τ) ⟨Function.update f0 k (Sum.inr v),bD v⟩
     dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk] at hp
     rw [jr v] at hp
     have mh:ae τ⁻¹ (aa (Function.update f0 k (Sum.inr v))) (bD v) =
         ae τ⁻¹ ((aa f0).erase k) bz:=by
       have bt:∀(S:Fs (Fin (r+1))) (hS:S.card=i),
           S=(aa f0).erase k->ae τ⁻¹ S hS=ae τ⁻¹ ((aa f0).erase k) bz:=by
         intro S hS hEq; subst hEq; rfl
       exact bt _ _ (kG v)
     rw [mh] at hp; exact hp.symm
   simp_rw [kd]
   calc ∑v:V,θ v*(ap L (ae τ⁻¹ ((aa f0).erase k) bz)*u.1 (ad g0 v))
      =ap L (ae τ⁻¹ ((aa f0).erase k) bz) *
           ∑v:V,θ v*u.1 (ad g0 v):=by
         rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _=>by ring
     _=ap L (ae τ⁻¹ ((aa f0).erase k) bz)*(bG L θ r i u).1 g0:=rfl
     _=0:=by rw [hu]; simp
 apply Subtype.ext; funext g
 simp only [bG,go,homotopySym,LinearMap.coe_comp,Function.comp_apply,
   Submodule.coe_subtype,reynoldsT,LinearMap.coe_mk,AddHom.coe_mk,
   Submodule.coe_zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,aB]
 simp_rw [mul_left_comm (θ _)]
 rw [← Finset.mul_sum]; refine mul_eq_zero_of_right _ ?_
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_eq_zero fun σ _=>?_
 let Sg:Fs (Fin (r+1)):=(aa g.1).map ⟨Fin.castSucc,Fin.castSucc_injective r⟩
 have jB:∀v:V,aa (ad g v).1=Sg:=fun v=>by
   ext t; refine Fin.lastCases ?_ ?_ t
   · dsimp only [aa,ad,Sg]
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
       Function.Embedding.coeFn_mk,Fin.snoc_last,Sum.isLeft_inr,Bool.false_eq_true,
       false_iff,not_exists,not_and]
     intro s _; exact Fin.castSucc_ne_last s
   · intro s
     dsimp only [aa,ad,Sg]
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
       Function.Embedding.coeFn_mk,Fin.snoc_castSucc]
     exact ⟨fun hs=>⟨s,hs,rfl⟩,by rintro ⟨s',hs',h⟩; exact Fin.castSucc_injective r h▸hs'⟩
 have fW:Sg.card=i+1:=by rw [Finset.card_map,g.2]
 have ke:∀v:V,
     ae σ⁻¹ (aa (ad g v).1) (ad g v).2 =
       ae σ⁻¹ Sg fW:=fun v=>by
   have bt:∀(S:Fs (Fin (r+1))) (hS:S.card=i+1),
       S=Sg->ae σ⁻¹ S hS=ae σ⁻¹ Sg fW:=by
     intro S hS hEq; subst hEq; rfl
   exact bt _ _ (jB v)
 simp_rw [ke]
 have gK:(∑v:V,θ v*(ap L (ae σ⁻¹ Sg fW) *
     cE L QE QV Hmat (r+1) i u.1 (ai σ⁻¹ (ad g v)))) =
     ap L (ae σ⁻¹ Sg fW) *
       ∑v:V,θ v*cE L QE QV Hmat (r+1) i u.1 (ai σ⁻¹ (ad g v)):=by
   rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _=>by ring
 rw [gK]
 refine mul_eq_zero_of_right _ ?_
 simp_rw [bX,Finset.sum_apply,Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_eq_zero fun j _=>?_
 let k:Fin (r+1):=σ⁻¹ (Fin.last r)
 by_cases hkj:k=j
 ·
   refine Finset.sum_eq_zero fun v _=>?_
   have dj:(ai σ⁻¹ (ad g v)).1 j=Sum.inr v:=by
     change (ad g v).1 (σ j)=Sum.inr v
     rw [← hkj,show σ k=Fin.last r from σ.apply_symm_apply _]; simp [ad]
   have jo:bp L QE QV Hmat (r+1) i j u.1 (ai σ⁻¹ (ad g v))=0:=by
     change (match hf:(ai σ⁻¹ (ad g v)).1 j with
      |Sum.inr _=>(0:L)
      |Sum.inl _=>_)=0
     rw [dj]
   rw [jo,mul_zero]
 · by_cases hV:Nonempty V
   swap
   · exact Finset.sum_eq_zero fun v _=>(hV ⟨v⟩).elim
   have:Nonempty V:=hV
   have ig:∀v:V,(ai σ⁻¹ (ad g v)).1 j =
       (ad g (Classical.arbitrary V)).1 (σ j):=fun v=>by
     have hne:σ j≠Fin.last r:=fun h=>hkj (by dsimp only [k]; rw [← h]; exact σ.symm_apply_apply j)
     change (ad g v).1 (σ j)=_
     obtain ⟨s,hs⟩:=Fin.exists_castSucc_eq.mpr hne
     rw [← hs]; simp [ad]
   cases hfj:(ad g (Classical.arbitrary V)).1 (σ j) with
  |inr _=>
     refine Finset.sum_eq_zero fun v _=>?_
     have dj:(ai σ⁻¹ (ad g v)).1 j=Sum.inr _:=(ig v).trans hfj
     have jo:bp L QE QV Hmat (r+1) i j u.1 (ai σ⁻¹ (ad g v))=0:=by
       change (match hf:(ai σ⁻¹ (ad g v)).1 j with
        |Sum.inr _=>(0:L)
        |Sum.inl _=>_)=0
       rw [dj]
     rw [jo,mul_zero]
  |inl ej=>
     let Sg':Fs (Fin (r+1)):=Sg.map σ⁻¹.toEmbedding
     have nk:∀v:V,aa (ai σ⁻¹ (ad g v)).1=Sg':=fun v=>by
       ext t
       simp only [aa,Sg',Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
         Equiv.coe_toEmbedding]
       constructor
       · intro ht
         refine ⟨σ t,?_,σ.symm_apply_apply t⟩
         rw [← jB v]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
       · rintro ⟨x,hx,rfl⟩
         rw [← jB v] at hx
         change ((ad g v).1 (σ (σ⁻¹ x))).isLeft=true
         rw [show σ (σ⁻¹ x)=x from σ.apply_symm_apply x]
         exact (Finset.mem_filter.mp hx).2
     have jV:∀v:V,
         bp L QE QV Hmat (r+1) i j u.1 (ai σ⁻¹ (ad g v)) =
         ((-1:L)^af Sg' j) *
           ∑q:ar E V (r+1) i,
             match q.1 j with
            |Sum.inl _=>0
            |Sum.inr vj=>
               (∏t∈Finset.univ.filter (·< j),
                 ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
               Hmat ej vj *
               (∏t∈Finset.univ.filter (j<·),
                 ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
               u.1 q:=by
       intro v
       have dj:(ai σ⁻¹ (ad g v)).1 j=Sum.inl ej:=(ig v).trans hfj
       change (match hf:(ai σ⁻¹ (ad g v)).1 j with
        |Sum.inr _=>(0:L)
        |Sum.inl e=>((-1:L)^af (aa (ai σ⁻¹ (ad g v)).1) j)*_)=_
       rw [dj,nk v]; dsimp only
       congr 1; refine Finset.sum_congr rfl fun q _=>?_
       cases q.1 j <;> rfl
     simp_rw [jV]
     let ga:V->ar E V (r+1) i->L:=fun v q=>
       match q.1 j with
      |Sum.inl _=>0
      |Sum.inr vj=>
         (∏t∈Finset.univ.filter (·< j),
           ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
         Hmat ej vj *
         (∏t∈Finset.univ.filter (j<·),
           ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
         u.1 q
     have lX:(∑v:V,θ v*(((-1:L)^af Sg' j)*∑q:ar E V (r+1) i,ga v q)) =
         ((-1:L)^af Sg' j)*∑q:ar E V (r+1) i,∑v:V,θ v*ga v q:=by
       calc (∑v:V,θ v*(((-1:L)^af Sg' j)*∑q:ar E V (r+1) i,ga v q))
          =∑v:V,((-1:L)^af Sg' j)*(θ v*∑q:ar E V (r+1) i,ga v q):=
             Finset.sum_congr rfl fun v _=>by ring
         _=((-1:L)^af Sg' j)*∑v:V,∑q:ar E V (r+1) i,θ v*ga v q:=by
             rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun v _=>Finset.mul_sum _ _ _
         _=_:=by rw [Finset.sum_comm]
     rw [lX]
     refine mul_eq_zero_of_right _ ?_
     let v₀:V:=Classical.arbitrary V
     let hE:Fin (r+1)->E⊕V:=fun t=>(ad g v₀).1 (σ t)
     have fT:∀(v:V) (t:Fin (r+1)),t≠k->
         (ai σ⁻¹ (ad g v)).1 t=hE t:=fun v t ht=>by
       have hne:σ t≠Fin.last r:=fun h=>ht (by dsimp only [k]; rw [← h]; exact (σ.symm_apply_apply t).symm)
       change (ad g v).1 (σ t)=(ad g v₀).1 (σ t)
       obtain ⟨s,hs⟩:=Fin.exists_castSucc_eq.mpr hne
       rw [← hs]; simp [ad]
     have jI:∀v:V,(ai σ⁻¹ (ad g v)).1 k=Sum.inr v:=fun v=>by
       change (ad g v).1 (σ (σ⁻¹ (Fin.last r)))=Sum.inr v
       rw [show σ (σ⁻¹ (Fin.last r))=Fin.last r from σ.apply_symm_apply _]; simp [ad]
     let gp:ar E V (r+1) i->L:=fun q=>
       match q.1 j with
      |Sum.inl _=>0
      |Sum.inr vj=>
         (∏t∈(Finset.univ.filter (·< j)).erase k,ab L QE QV (hE t) (q.1 t)) *
         Hmat ej vj *
         (∏t∈(Finset.univ.filter (j<·)).erase k,
           ab L (1:Matrix E E L) (1:Matrix V V L) (hE t) (q.1 t))
     have kI:∀q:ar E V (r+1) i,
         (∑v:V,θ v *
           match q.1 j with
          |Sum.inl _=>0
          |Sum.inr vj=>
             (∏t∈Finset.univ.filter (·< j),
               ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
             Hmat ej vj *
             (∏t∈Finset.univ.filter (j<·),
               ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
             u.1 q) =
         gp q*(match q.1 k with|Sum.inl _=>0|Sum.inr vk=>θ vk)*u.1 q:=by
       intro q
       cases hqj:q.1 j with
      |inl _=>simp [gp,hqj]
      |inr vj=>
         rcases lt_or_gt_of_ne hkj with hlt|hgt
         ·
           have ju:k∈Finset.univ.filter (·< j):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
           have gQ:k∉Finset.univ.filter (j<·):=by
             simp [not_lt.mpr (le_of_lt hlt)]
           have dI:∀v:V,
               θ v*((∏t∈Finset.univ.filter (·< j),
                   ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
                 Hmat ej vj *
                 (∏t∈Finset.univ.filter (j<·),
                   ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
                 u.1 q) =
               (gp q*u.1 q)*(θ v*ab L QE QV (Sum.inr v) (q.1 k)):=by
             intro v
             rw [← Finset.mul_prod_erase _ _ ju,jI v]
             have hp1:(∏t∈(Finset.univ.filter (·< j)).erase k,
                 ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) =
                 ∏t∈(Finset.univ.filter (·< j)).erase k,ab L QE QV (hE t) (q.1 t):=
               Finset.prod_congr rfl fun t ht=>by rw [fT v t (Finset.ne_of_mem_erase ht)]
             have hp2:(∏t∈Finset.univ.filter (j<·),
                 ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) =
                 ∏t∈(Finset.univ.filter (j<·)).erase k,
                   ab L (1:Matrix E E L) (1:Matrix V V L) (hE t) (q.1 t):=by
               rw [Finset.erase_eq_of_notMem gQ]
               refine Finset.prod_congr rfl fun t ht=>?_
               have hne:t≠k:=fun h=>gQ (h▸ht)
               rw [fT v t hne]
             rw [hp1,hp2]; dsimp only [gp]; rw [hqj]; ring
           simp_rw [dI,← Finset.mul_sum]
           cases hqk:q.1 k with
          |inl _=>simp [ab]
          |inr vk=>
             have hs:(∑v:V,θ v*ab L QE QV (Sum.inr v) (Sum.inr vk))=θ vk:=hθQV vk
             rw [hs]; ring
         ·
           have ju:k∈Finset.univ.filter (j<·):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt⟩
           have gQ:k∉Finset.univ.filter (·< j):=by
             simp [not_lt.mpr (le_of_lt hgt)]
           have dI:∀v:V,
               θ v*((∏t∈Finset.univ.filter (·< j),
                   ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
                 Hmat ej vj *
                 (∏t∈Finset.univ.filter (j<·),
                   ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) *
                 u.1 q) =
               (gp q*u.1 q)*(θ v*ab L (1:Matrix E E L) (1:Matrix V V L) (Sum.inr v) (q.1 k)):=by
             intro v
             rw [← Finset.mul_prod_erase _ _ ju,jI v]
             have hp1:(∏t∈Finset.univ.filter (·< j),
                 ab L QE QV ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) =
                 ∏t∈(Finset.univ.filter (·< j)).erase k,ab L QE QV (hE t) (q.1 t):=by
               rw [Finset.erase_eq_of_notMem gQ]
               refine Finset.prod_congr rfl fun t ht=>?_
               have hne:t≠k:=fun h=>gQ (h▸ht)
               rw [fT v t hne]
             have hp2:(∏t∈(Finset.univ.filter (j<·)).erase k,
                 ab L (1:Matrix E E L) (1:Matrix V V L) ((ai σ⁻¹ (ad g v)).1 t) (q.1 t)) =
                 ∏t∈(Finset.univ.filter (j<·)).erase k,
                   ab L (1:Matrix E E L) (1:Matrix V V L) (hE t) (q.1 t):=
               Finset.prod_congr rfl fun t ht=>by rw [fT v t (Finset.ne_of_mem_erase ht)]
             rw [hp1,hp2]; dsimp only [gp]; rw [hqj]; ring
           simp_rw [dI,← Finset.mul_sum]
           cases hqk:q.1 k with
          |inl _=>simp [ab]
          |inr vk=>
             have hs:(∑v:V,θ v*ab L (1:Matrix E E L) (1:Matrix V V L) (Sum.inr v) (Sum.inr vk))=θ vk:=by
               change ∑v:V,θ v*(1:Matrix V V L) v vk=θ vk
               simp [Matrix.one_apply]
             rw [hs]; ring
     dsimp only [ga]
     simp_rw [kI]
     let cx:ar E V (r+1) i->(Fin (r+1)->E⊕V):=fun q=>Function.update q.1 k (Sum.inr v₀)
     rw [← Finset.sum_fiberwise_of_maps_to (t:=Finset.univ.image cx)
       (fun q _=>Finset.mem_image_of_mem cx (Finset.mem_univ q))]
     refine Finset.sum_eq_zero fun f0 hf0=>?_
     rcases Finset.mem_image.mp hf0 with ⟨q₀,_,rfl⟩
     by_cases hex:∃q:ar E V (r+1) i,cx q=cx q₀∧(q.1 k).isLeft=false
     · rcases hex with ⟨q₁,hq1_proj,hq1_right⟩
       have gY:((aa (cx q₀)).erase k).card=i:=by
         have hl:aa q₁.1=(aa (cx q₀)).erase k:=by
           ext t; by_cases ht:t=k
           · subst ht; simp [aa,hq1_right]
           · have hpt:q₁.1 t=cx q₀ t:=by
               rw [← hq1_proj]; simp [cx,Function.update_of_ne ht]
             simp [aa,ht,hpt]
         rw [← hl,q₁.2]
       have kW:∀q:ar E V (r+1) i,cx q=cx q₀->gp q=gp q₁:=fun q hqp=>by
         have hpt:∀t≠k,q.1 t=q₁.1 t:=fun t ht=>by
           have h1:cx q t=q.1 t:=by simp [cx,Function.update_of_ne ht]
           have h2:cx q₁ t=q₁.1 t:=by simp [cx,Function.update_of_ne ht]
           rw [← h1,← h2,hqp,hq1_proj]
         dsimp only [gp]
         rw [hpt j (Ne.symm hkj)]
         cases q₁.1 j with
        |inl _=>rfl
        |inr vj=>
           dsimp only
           congr 1
           · congr 1
             exact Finset.prod_congr rfl fun t ht=>by rw [hpt t (Finset.ne_of_mem_erase ht)]
           · exact Finset.prod_congr rfl fun t ht=>by rw [hpt t (Finset.ne_of_mem_erase ht)]
       let mkQ:V->ar E V (r+1) i:=fun vk=>
         ⟨Function.update (cx q₀) k (Sum.inr vk),by
           have:aa (Function.update (cx q₀) k (Sum.inr vk))=(aa (cx q₀)).erase k:=by
             ext t; by_cases ht:t=k
             · subst ht; simp [aa]
             · simp [aa,ht]
           rw [this,gY]⟩
       have kL:(∑q∈Finset.univ.filter (fun q:ar E V (r+1) i=>cx q=cx q₀),
           gp q*(match q.1 k with|Sum.inl _=>0|Sum.inr vk=>θ vk)*u.1 q) =
           gp q₁*∑vk:V,θ vk*u.1 (mkQ vk):=by
         rw [Finset.mul_sum]
         have dJ:(∑q∈Finset.univ.filter (fun q:ar E V (r+1) i=>cx q=cx q₀),
             gp q*(match q.1 k with|Sum.inl _=>0|Sum.inr vk=>θ vk)*u.1 q) =
             ∑q∈Finset.univ.filter (fun q:ar E V (r+1) i=>cx q=cx q₀∧(q.1 k).isLeft=false),
               gp q*(match q.1 k with|Sum.inl _=>0|Sum.inr vk=>θ vk)*u.1 q:=by
           symm
           refine Finset.sum_subset (fun q hq=>by
             have h:=(Finset.mem_filter.mp hq).2
             exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩) fun q hq ba=>?_
           have hqp:=(Finset.mem_filter.mp hq).2
           cases hqk:q.1 k with
          |inl _=>simp
          |inr vk=>
             exfalso; exact ba (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqp,by simp [hqk]⟩)
         rw [dJ]
         symm
         refine Finset.sum_bij (fun vk _=>mkQ vk) ?_ ?_ ?_ ?_
         · intro vk _
           refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,by simp [mkQ]⟩
           funext t; by_cases ht:t=k
           · subst ht; simp [cx,mkQ]
           · simp [cx,mkQ,Function.update_of_ne ht]
         · intro v1 _ v2 _ heq
           have:=congrFun (congrArg Subtype.val heq) k
           simp only [mkQ,Function.update_self] at this
           exact Sum.inr.inj this
         · intro q hq
           have hq2:=(Finset.mem_filter.mp hq).2
           cases hqk:q.1 k with
          |inl _=>exfalso; have:=hq2.2; simp [hqk] at this
          |inr vk=>
             refine ⟨vk,Finset.mem_univ _,?_⟩
             apply Subtype.ext; funext t
             by_cases ht:t=k
             · subst ht; simp [mkQ,hqk]
             · simp only [mkQ,Function.update_of_ne ht]
               rw [← hq2.1]; simp [cx,Function.update_of_ne ht]
         · intro vk _
           have hqp:cx (mkQ vk)=cx q₀:=by
             funext t; by_cases ht:t=k
             · subst ht; simp [cx,mkQ]
             · simp [cx,mkQ,Function.update_of_ne ht]
           rw [kW (mkQ vk) hqp]
           simp only [mkQ,Function.update_self]; ring
       rw [kL,iB k (cx q₀) gY,mul_zero]
     · push Not at hex
       refine Finset.sum_eq_zero fun q hq=>?_
       have hqp:=(Finset.mem_filter.mp hq).2
       have hL:(q.1 k).isLeft=true:=by
         have:=hex q hqp; cases hb:(q.1 k).isLeft <;> simp_all
       cases hqk:q.1 k with
      |inl _=>simp
      |inr _=>simp [hqk] at hL
end KernelHomotopy
section DetGenerator
noncomputable def divByX0Pow {b:ℕ} (a:ℕ) (p:MvPolynomial (Fin (b+1)) ℂ) :
   MvPolynomial (Fin (b+1)) ℂ:=
 ∑μ∈p.support,MvPolynomial.monomial (μ-Finsupp.single 0 a) (p.coeff μ)
lemma eN {b:ℕ} (a:ℕ) (p:MvPolynomial (Fin (b+1)) ℂ)
   (jx:∀μ∈p.support,a≤μ 0) :
   (MvPolynomial.X (0:Fin (b+1)))^a*divByX0Pow a p=p:=by
 dsimp only [divByX0Pow]
 rw [Finset.mul_sum]
 conv_rhs=>rw [p.as_sum]
 refine Finset.sum_congr rfl fun μ hμ=>?_
 rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,one_mul]
 apply congrArg (fun e=>MvPolynomial.monomial e (p.coeff μ))
 ext j
 by_cases hj:j=0
 · subst hj; simp only [Finsupp.add_apply,Finsupp.tsub_apply,
     Finsupp.single_eq_same]; have:=jx μ hμ; omega
 · simp only [Finsupp.add_apply,Finsupp.tsub_apply,
     Finsupp.single_apply,if_neg (Ne.symm hj),zero_add,Nat.sub_zero]
lemma ff {b:ℕ} (a d:ℕ) (p:MvPolynomial (Fin (b+1)) ℂ)
   (hp:p∈eG b (d:ℤ)) (jx:∀μ∈p.support,a≤μ 0) :
   divByX0Pow a p∈eG b ((d:ℤ)-(a:ℤ)):=by
 by_cases had:a≤d
 · have heq:((d:ℤ)-(a:ℤ))=((d-a:ℕ):ℤ):=by omega
   rw [heq,← aL]
   have hpH:p.IsHomogeneous d:=aL.mpr hp
   dsimp only [divByX0Pow]
   refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ=>?_
   intro m hm
   rw [MvPolynomial.coeff_monomial] at hm
   split_ifs at hm with hmeq
   · subst hmeq
     have gU:=hpH (MvPolynomial.mem_support_iff.mp hμ)
     have ew:(μ.sum fun _ k=>k)=d:=by simpa [Finsupp.weight_apply,Finsupp.sum] using gU
     have h0:a≤μ 0:=jx μ hμ
     have ov:(μ-Finsupp.single 0 a)+Finsupp.single 0 a=μ:=by
       ext j; by_cases hj:j=0
       · subst hj; simp only [Finsupp.add_apply,Finsupp.tsub_apply,
           Finsupp.single_eq_same]; omega
       · simp only [Finsupp.add_apply,Finsupp.tsub_apply,
           Finsupp.single_apply,if_neg (Ne.symm hj),add_zero,Nat.sub_zero]
     have hs:=Finsupp.sum_add_index' (f:=μ-Finsupp.single 0 a) (g:=Finsupp.single 0 a)
       (h:=fun (_:Fin (b+1)) (k:ℕ)=>k) (fun _=>rfl) (fun _ _ _=>rfl)
     rw [ov,ew,Finsupp.sum_single_index rfl] at hs
     have:((μ-Finsupp.single 0 a).sum fun _ k=>k)=d-a:=by omega
     simpa [Finsupp.weight_apply,Finsupp.sum,Finsupp.tsub_apply] using this
   · exact absurd rfl hm
 ·
   have hp0:p=0:=by
     by_contra hne
     obtain ⟨μ,hμ⟩:=MvPolynomial.support_nonempty.mpr hne
     have hpH:p.IsHomogeneous d:=aL.mpr hp
     have gU:=hpH (MvPolynomial.mem_support_iff.mp hμ)
     have ew:(μ.sum fun _ k=>k)=d:=by simpa [Finsupp.weight_apply,Finsupp.sum] using gU
     have hle:μ 0≤μ.sum (fun _ k=>k):=by
       by_cases h0:(0:Fin (b+1))∈μ.support
       · exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) h0
       · simp [Finsupp.notMem_support_iff.mp h0]
     have:=jx μ hμ
     omega
   rw [hp0]; simp [divByX0Pow]
def am {a b:ℕ} (f:ar (bJ a b) (eE a b) (b-1) (b-1)):Fin (b-1)->bJ a b:=
 fun t=>match hf:f.1 t with
|Sum.inl e=>e
|Sum.inr _=>
   have hlt:(aa f.1).card< Fintype.card (Fin (b-1)):=
     Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
       ⟨Finset.subset_univ _,fun h=>by
         have ht:t∈aa f.1:=h▸Finset.mem_univ t
         simp [aa,hf] at ht⟩)
   (by rw [Fintype.card_fin,f.2] at hlt; omega:False).elim
lemma cg {a b:ℕ} (f:ar (bJ a b) (eE a b) (b-1) (b-1)) (t:Fin (b-1)) :
   f.1 t=Sum.inl (am f t):=by
 dsimp only [am]; split
 · rename_i e hf; exact hf
 · rename_i _ hf
   have hlt:(aa f.1).card< Fintype.card (Fin (b-1)):=
     Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
       ⟨Finset.subset_univ _,fun h=>by
         have ht:t∈aa f.1:=h▸Finset.mem_univ t
         simp [aa,hf] at ht⟩)
   rw [Fintype.card_fin,f.2] at hlt; omega
def bw (a b:ℕ) (hb:2≤b):Fin (b-1)⊕Fin (b*a)≃bJ a b:=
 finSumFinEquiv.trans (finCongr (by omega))
noncomputable def compEmb {a b:ℕ} (hb:2≤b) (e:Fin (b-1)->bJ a b)
   (he:Function.Injective e):Fin (b*a) ↪o bJ a b:=
 (Finset.univ.image e)ᶜ.orderEmbOfFin (by
   rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ he,Finset.card_univ,
     Fintype.card_fin]; omega)
noncomputable def shufEquiv {a b:ℕ} (hb:2≤b) (e:Fin (b-1)->bJ a b)
   (he:Function.Injective e):Fin (b-1)⊕Fin (b*a)≃bJ a b:=
 Equiv.ofBijective (Sum.elim e (compEmb hb e he))
   (by
     have hP:Function.Injective (Sum.elim e (compEmb hb e he)):=by
       intro x y hxy
       cases x with
      |inl i=>
         cases y with
        |inl j=>exact congrArg Sum.inl (he hxy)
        |inr j=>
           exfalso
           have hj:=Finset.orderEmbOfFin_mem (Finset.univ.image e)ᶜ
             (by rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ he,
               Finset.card_univ,Fintype.card_fin]; omega) j
           rw [Finset.mem_compl] at hj
           dsimp only [Sum.elim_inl,Sum.elim_inr] at hxy
           exact hj (hxy▸Finset.mem_image_of_mem e (Finset.mem_univ i))
      |inr i=>
         cases y with
        |inl j=>
           exfalso
           have hi:=Finset.orderEmbOfFin_mem (Finset.univ.image e)ᶜ
             (by rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ he,
               Finset.card_univ,Fintype.card_fin]; omega) i
           rw [Finset.mem_compl] at hi
           dsimp only [Sum.elim_inl,Sum.elim_inr] at hxy
           exact hi (hxy.symm▸Finset.mem_image_of_mem e (Finset.mem_univ j))
        |inr j=>exact congrArg Sum.inr ((compEmb hb e he).injective hxy)
     have bz:Fintype.card (Fin (b-1)⊕Fin (b*a))=Fintype.card (bJ a b):=by
       simp only [Fintype.card_sum,Fintype.card_fin]; omega
     exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hP,bz⟩)
noncomputable def shufSign {a b:ℕ} (hb:2≤b) (e:Fin (b-1)->bJ a b)
   (he:Function.Injective e):ℤˣ:=
 Equiv.Perm.sign ((bw a b hb).symm.trans (shufEquiv hb e he))
noncomputable def minorMat {a b:ℕ} (hb:2≤b) (e:Fin (b-1)->bJ a b)
   (he:Function.Injective e) (r:Fin (b*a+1)) :
   Matrix (Fin (b*a)) (Fin (b*a)) (MvPolynomial (Fin (b+1)) ℂ):=
 fun i j=>Wmat a b (compEmb hb e he j) (r.succAbove i)
lemma eF {a b:ℕ} (hb:2≤b) (e:Fin (b-1)->bJ a b)
   (he:Function.Injective e) (r₁ r₂:Fin (b*a+1)) :
   cStd a b r₁*((-1:MvPolynomial (Fin (b+1)) ℂ)^(r₂:ℕ)*(minorMat hb e he r₂).det) =
   cStd a b r₂*((-1:MvPolynomial (Fin (b+1)) ℂ)^(r₁:ℕ)*(minorMat hb e he r₁).det):=by
 let R:=MvPolynomial (Fin (b+1)) ℂ
 let v:Fin (b*a+1)->R:=fun r=>
   (if r=r₂ then cStd a b r₁ else 0)-(if r=r₁ then cStd a b r₂ else 0)
 let B:Matrix (Fin (b*a+1)) (Fin (b*a+1)) R:=
   fun r=>Fin.cases (v r) (fun j=>Wmat a b (compEmb hb e he j) r)
 let E:Matrix (Fin (b*a+1)) (Fin (b*a+1)) R:=
   Fin.cases (cStd a b) (fun i r=>if r=i.succ then 1 else 0)
 have mH:E.det=cStd a b 0:=by
   have nU:E.BlockTriangular id:=by
     intro r s
     refine Fin.cases ?_ ?_ r
     · intro hrs; exfalso; exact not_lt_of_ge (Fin.zero_le s) hrs
     · intro i hrs
       dsimp only [id] at hrs
       change (if s=i.succ then (1:R) else 0)=0
       rw [if_neg (ne_of_lt hrs)]
   rw [Matrix.det_of_isUpperTriangular nU,Fin.prod_univ_succ]
   have gw:(∏i:Fin (b*a),E i.succ i.succ)=1:=
     Finset.prod_eq_one fun i _=>by simp [E]
   rw [gw,mul_one]; rfl
 have lf:∀j:Fin (b*a+1),(E*B) 0 j=0:=fun j=>by
   rw [Matrix.mul_apply]
   refine Fin.cases ?_ ?_ j
   · change ∑r:Fin (b*a+1),cStd a b r *
       ((if r=r₂ then cStd a b r₁ else 0)-(if r=r₁ then cStd a b r₂ else 0))=0
     simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
       Finset.mem_univ,↓reduceIte]
     ring
   · intro k
     change ∑r:Fin (b*a+1),cStd a b r*Wmat a b (compEmb hb e he k) r=0
     have li:=Wmat_mul_cStd a b (compEmb hb e he k)
     calc ∑r:Fin (b*a+1),cStd a b r*Wmat a b (compEmb hb e he k) r
        =∑r:Fin (b*a+1),Wmat a b (compEmb hb e he k) r*cStd a b r:=
           Finset.sum_congr rfl fun r _=>mul_comm _ _
       _=0:=li
 have jh:(E*B).det=0:=Matrix.det_eq_zero_of_row_eq_zero 0 lf
 rw [Matrix.det_mul,mH] at jh
 have jz:cStd a b 0≠0:=by
   rw [er]; exact pow_ne_zero a (MvPolynomial.X_ne_zero 0)
 have gD:B.det=0:=(mul_eq_zero.mp jh).resolve_left jz
 rw [Matrix.det_succ_column_zero] at gD
 have iu:∀r:Fin (b*a+1),
     (B.submatrix r.succAbove Fin.succ).det=(minorMat hb e he r).det:=fun r=>by
   congr 1
 simp_rw [iu] at gD
 have kM:(∑r:Fin (b*a+1),
     (-1:R)^(r:ℕ)*B r 0*(minorMat hb e he r).det) =
     cStd a b r₁*((-1:R)^(r₂:ℕ)*(minorMat hb e he r₂).det) -
     cStd a b r₂*((-1:R)^(r₁:ℕ)*(minorMat hb e he r₁).det):=by
   have hB0:∀r:Fin (b*a+1),B r 0=v r:=fun _=>rfl
   simp only [hB0,v,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,ite_mul,zero_mul,mul_zero,
     Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
   ring
 rw [kM] at gD
 exact sub_eq_zero.mp gD
lemma cu {a b:ℕ} (hb:2≤b) (e:Fin (b-1)->bJ a b)
   (he:Function.Injective e) :
   ∀μ∈(minorMat hb e he 0).det.support,a≤μ 0:=by
 intro μ hμ
 have hcr:=eF hb e he 0 (Fin.last (b*a))
 rw [er,il] at hcr
 simp only [Fin.val_zero,pow_zero,one_mul] at hcr
 have ez:=congrArg (MvPolynomial.coeff (μ+Finsupp.single (Fin.last b) a)) hcr
 have oA:(0:Fin (b+1))≠Fin.last b:=by
   intro h; have:=congrArg Fin.val h; simp at this; omega
 have hR:MvPolynomial.coeff (μ+Finsupp.single (Fin.last b) a)
     (MvPolynomial.X (Fin.last b)^a*(minorMat hb e he 0).det) =
     (minorMat hb e he 0).det.coeff μ:=by
   rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial_mul']
   have hle:Finsupp.single (Fin.last b) a≤μ+Finsupp.single (Fin.last b) a:=le_add_self
   rw [if_pos hle,add_tsub_cancel_right,one_mul]
 rw [hR] at ez
 by_contra hlt
 have hlt':μ 0< a:=not_le.mp hlt
 have hL0:MvPolynomial.coeff (μ+Finsupp.single (Fin.last b) a)
     (MvPolynomial.X (0:Fin (b+1))^a *
       ((-1:MvPolynomial (Fin (b+1)) ℂ)^(Fin.last (b*a):ℕ) *
         (minorMat hb e he (Fin.last (b*a))).det))=0:=by
   rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial_mul']
   have ma:¬(Finsupp.single (0:Fin (b+1)) a≤μ+Finsupp.single (Fin.last b) a):=by
     intro hle
     have h0:=hle 0
     simp only [Finsupp.single_eq_same,Finsupp.coe_add,Pi.add_apply,
       Finsupp.single_apply,if_neg oA.symm,add_zero] at h0
     omega
   rw [if_neg ma]
 rw [hL0] at ez
 exact (MvPolynomial.mem_support_iff.mp hμ) ez.symm
noncomputable def ηPoly (a b:ℕ) (hb:2≤b)
   (f:ar (bJ a b) (eE a b) (b-1) (b-1)):MvPolynomial (Fin (b+1)) ℂ:=
 if he:Function.Injective (am f) then
   ap (MvPolynomial (Fin (b+1)) ℂ) (shufSign hb (am f) he) *
     divByX0Pow a (minorMat hb (am f) he 0).det
 else 0
lemma cStd_mul_ηPoly {a b:ℕ} (hb:2≤b)
   (f:ar (bJ a b) (eE a b) (b-1) (b-1))
   (he:Function.Injective (am f)) (r:Fin (b*a+1)) :
   cStd a b r*ηPoly a b hb f =
     ap (MvPolynomial (Fin (b+1)) ℂ) (shufSign hb (am f) he) *
       ((-1:MvPolynomial (Fin (b+1)) ℂ)^(r:ℕ)*(minorMat hb (am f) he r).det):=by
 dsimp only [ηPoly]
 rw [dif_pos he]
 have jz:cStd a b 0≠0:=by rw [er]; exact pow_ne_zero a (MvPolynomial.X_ne_zero 0)
 apply mul_left_cancel₀ jz
 have jx:=eN a (minorMat hb (am f) he 0).det (cu hb (am f) he)
 rw [← er a b] at jx
 have hcr:=eF hb (am f) he 0 r
 simp only [Fin.val_zero,pow_zero,one_mul] at hcr
 calc cStd a b 0*(cStd a b r*(ap _ (shufSign hb (am f) he)*divByX0Pow a (minorMat hb (am f) he 0).det))
    =ap _ (shufSign hb (am f) he)*(cStd a b r*(cStd a b 0*divByX0Pow a (minorMat hb (am f) he 0).det)):=by ring
   _=ap _ (shufSign hb (am f) he)*(cStd a b r*(minorMat hb (am f) he 0).det):=by rw [jx]
   _=ap _ (shufSign hb (am f) he)*(cStd a b 0*((-1)^(r:ℕ)*(minorMat hb (am f) he r).det)):=by rw [← hcr]
   _=cStd a b 0*(ap _ (shufSign hb (am f) he)*((-1)^(r:ℕ)*(minorMat hb (am f) he r).det)):=by ring
lemma ηPoly_mem_Homog {a b:ℕ} (hb:2≤b)
   (f:ar (bJ a b) (eE a b) (b-1) (b-1)) :
   ηPoly a b hb f∈eG b (((b-1)*a:ℕ):ℤ):=by
 dsimp only [ηPoly]
 split_ifs with he
 · have kQ:(minorMat hb (am f) he 0).det∈eG b ((b*a:ℕ):ℤ):=by
     rw [Matrix.det_apply]
     refine Submodule.sum_mem _ fun σ _=>?_
     have dK:(∏i:Fin (b*a),minorMat hb (am f) he 0 (σ i) i)∈eG b ((b*a:ℕ):ℤ):=by
       have bt:∀(S:Fs (Fin (b*a))),
           (∏i∈S,minorMat hb (am f) he 0 (σ i) i)∈eG b (S.card:ℤ):=by
         intro S
         induction S using Finset.induction_on with
        |empty=>
           simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero]
           exact aL.mp (MvPolynomial.isHomogeneous_one _ _)
        |@insert i S hi ih=>
           rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
           have dy:=hO (hH a b (compEmb hb (am f) he i) ((0:Fin (b*a+1)).succAbove (σ i))) ih
           have gU:(1:ℤ)+(S.card:ℤ)=((S.card+1:ℕ):ℤ):=by push_cast; ring
           exact gU▸dy
       simpa using bt Finset.univ
     rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
     · rw [h]; simpa using dK
     · rw [h]; simpa using Submodule.neg_mem _ dK
   have gS:=ff a (b*a) _ kQ (cu hb (am f) he)
   have gU:((b*a:ℕ):ℤ)-(a:ℤ)=(((b-1)*a:ℕ):ℤ):=by
     have:b*a=(b-1)*a+a:=by
       calc b*a=((b-1)+1)*a:=by congr 1; omega
         _=(b-1)*a+a:=by ring
     omega
   rw [gU] at gS
   rcases Int.units_eq_one_or (shufSign hb (am f) he) with h|h
   · rw [h,aM,one_mul]; exact gS
   · rw [h,aO,neg_one_mul]; exact Submodule.neg_mem _ gS
 · exact Submodule.zero_mem _
noncomputable def ηSym (a b:ℕ) (hb:2≤b) :
   SymMod (MvPolynomial (Fin (b+1)) ℂ) (bJ a b) (eE a b) (b-1) (b-1):=
 ⟨ηPoly a b hb,by
   intro σ; funext f
   dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk]
   have em:aa f.1=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin,f.2])
   have fL:aa f.1=aa (topIdx (b-1)).1:=by
     rw [em]; ext t; simp [aa,topIdx]
   have hks:ae σ⁻¹ (aa f.1) f.2=Equiv.Perm.sign σ⁻¹:=by
     have bt:∀(S:Fs (Fin (b-1))) (hS:S.card=b-1),S=aa (topIdx (b-1)).1->
         ae σ⁻¹ S hS=Equiv.Perm.sign σ⁻¹:=by
       intro S hS hEq; subst hEq; exact bF σ⁻¹ hS
     exact bt (aa f.1) f.2 fL
   rw [hks,Equiv.Perm.sign_inv]
   have hte:am (ai σ⁻¹ f)=am f∘σ:=by
     funext t
     have h1:=cg (ai σ⁻¹ f) t
     have h2:=cg f (σ t)
     change f.1 (σ t)=Sum.inl (am (ai σ⁻¹ f) t) at h1
     rw [h2] at h1; exact (Sum.inl.inj h1).symm
   by_cases he:Function.Injective (am f)
   · have he':Function.Injective (am (ai σ⁻¹ f)):=by
       rw [hte]; exact he.comp σ.injective
     dsimp only [ηPoly]
     rw [dif_pos he,dif_pos he']
     have oi:Finset.univ.image (am (ai σ⁻¹ f))=Finset.univ.image (am f):=by
       rw [hte]; ext x; simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
       exact ⟨fun ⟨t,ht⟩=>⟨σ t,ht⟩,fun ⟨t,ht⟩=>⟨σ⁻¹ t,by simpa using ht⟩⟩
     have jd:compEmb hb (am (ai σ⁻¹ f)) he'=compEmb hb (am f) he:=by
       have bt:∀(S₁ S₂:Fs (bJ a b)) (h1:S₁.card=b*a) (h2:S₂.card=b*a),
           S₁=S₂->S₁.orderEmbOfFin h1=S₂.orderEmbOfFin h2:=by
         intro S₁ S₂ h1 h2 hEq; subst hEq; rfl
       exact bt _ _ _ _ (congrArg Compl.compl oi)
     have kc:minorMat hb (am (ai σ⁻¹ f)) he' 0=minorMat hb (am f) he 0:=by
       ext i j; simp only [minorMat,jd]
     let τE:Equiv.Perm (bJ a b):=
       Equiv.permCongr (bw a b hb) (Equiv.sumCongr σ (Equiv.refl (Fin (b*a))))
     have kw:(bw a b hb).symm.trans (shufEquiv hb (am (ai σ⁻¹ f)) he') =
         ((bw a b hb).symm.trans (shufEquiv hb (am f) he))*τE:=by
       apply Equiv.Perm.ext; intro x
       simp only [Equiv.Perm.mul_apply,Equiv.trans_apply,τE,Equiv.permCongr_apply]
       have h1:(bw a b hb).symm x=(bw a b hb).symm x:=rfl
       cases hx:(bw a b hb).symm x with
      |inl t=>
         simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
         change am (ai σ⁻¹ f) t=am f (σ t); rw [hte]; rfl
      |inr j=>
         simp only [Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply,Equiv.symm_apply_apply]
         change compEmb hb (am (ai σ⁻¹ f)) he' j=compEmb hb (am f) he j; rw [jd]
     have hsgn_τE:Equiv.Perm.sign τE=Equiv.Perm.sign σ:=by
       dsimp only [τE]
       rw [Equiv.Perm.sign_permCongr]
       change Equiv.Perm.sign (Equiv.sumCongr σ (1:Equiv.Perm (Fin (b*a))))=Equiv.Perm.sign σ
       rw [Equiv.Perm.sign_sumCongr,map_one,mul_one]
     have jX:shufSign hb (am (ai σ⁻¹ f)) he' =
         Equiv.Perm.sign σ*shufSign hb (am f) he:=by
       dsimp only [shufSign]
       rw [kw,map_mul,hsgn_τE,mul_comm]
     rw [kc,jX,br,← mul_assoc,← mul_assoc,← br,
       Int.units_mul_self,aM,one_mul]
   · have he':¬Function.Injective (am (ai σ⁻¹ f)):=by
       intro h; apply he
       rw [hte] at h
       intro t₁ t₂ h12
       have:=h (by simpa using h12:(am f∘σ) (σ⁻¹ t₁)=(am f∘σ) (σ⁻¹ t₂))
       exact σ⁻¹.injective this
     dsimp only [ηPoly]
     rw [dif_neg he,dif_neg he',mul_zero]⟩
def ji {L:Type*} [CommRing L] {E V:Type} {r i₁ i₂:ℕ} (h:i₁=i₂)
   (u:SymMod L E V r i₁):SymMod L E V r i₂:=
 ⟨fun f=>u.1 ⟨f.1,h▸f.2⟩,fun σ=>by
   subst h; exact u.2 σ⟩
theorem diffSym_ηSym_eq_zero {a b:ℕ} (ha:1≤a) (hb:2≤b) :
   diffSym (MvPolynomial (Fin (b+1)) ℂ) (fun v e=>Wmat a b e v) (b-1) (b-2)
     (ji (by omega:b-1=(b-2)+1) (ηSym a b hb))=0:=by
 let R:=MvPolynomial (Fin (b+1)) ℂ
 have hbm:b-1=(b-2)+1:=by omega
 apply Subtype.ext; funext g
 have nv:∃j₀:Fin (b-1),¬(g.1 j₀).isLeft=true:=by
   by_contra dz; push Not at dz
   have fK:aa g.1=Finset.univ:=by ext t; simp [aa,dz t]
   have bz:(aa g.1).card=b-1:=by rw [fK,Finset.card_univ,Fintype.card_fin]
   rw [g.2] at bz; omega
 obtain ⟨j₀,hj₀⟩:=nv
 have hj₀_uniq:∀j:Fin (b-1),j≠j₀->(g.1 j).isLeft=true:=by
   intro j hj
   by_contra ba
   have dJ:aa g.1⊆(Finset.univ.erase j₀).erase j:=by
     intro t ht
     refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ t⟩⟩
     · intro h; subst h; exact ba (Finset.mem_filter.mp ht).2
     · intro h; subst h; exact hj₀ (Finset.mem_filter.mp ht).2
   have hle:=Finset.card_le_card dJ
   rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),
     Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,g.2] at hle
   omega
 simp only [diffSym,bP,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,Pi.zero_apply]
 rw [Finset.sum_eq_single j₀]
 · split
   · rename_i _ hgs; exfalso; exact hj₀ (by simp [hgs])
   · rename_i s hgs
     refine mul_eq_zero_of_right _ ?_
     have gX':∀e:bJ a b,
         (ji hbm (ηSym a b hb)).1 (ac g j₀ (by rw [hgs]; simp) e) =
         ηPoly a b hb ⟨(ac g j₀ (by rw [hgs]; simp) e).1,by
           have hc:=(ac g j₀ (by rw [hgs]; simp) e).2; omega⟩:=
       fun _=>rfl
     simp_rw [gX']
     let j₀':Fin ((b-2)+1):=j₀.cast hbm
     let bo:Fin (b-2)->Fin (b-1):=fun i=>(j₀'.succAbove i).cast hbm.symm
     have cD:∀i:Fin (b-2),bo i≠j₀:=fun i h=>
       Fin.succAbove_ne j₀' i (by simpa [bo,j₀'] using congrArg (Fin.cast hbm) h)
     have jn:Function.Injective bo:=fun i₁ i₂ h=>
       Fin.succAbove_right_injective (p:=j₀') (by simpa [bo] using congrArg (Fin.cast hbm) h)
     have cp:∀{P:Fin (b-1)->Prop},P j₀->(∀i,P (bo i))->∀t,P t:=by
       intro P h0 hs t
       by_cases ht:t=j₀
       · exact ht▸h0
       · have hne:t.cast hbm≠j₀':=fun h=>ht (by simpa [j₀'] using congrArg (Fin.cast hbm.symm) h)
         obtain ⟨i,hi⟩:=Fin.exists_succAbove_eq hne
         have hti:t=bo i:=by simpa [bo] using congrArg (Fin.cast hbm.symm) hi.symm
         exact hti▸hs i
     let cF:Fin (b-2)->bJ a b:=fun i=>
       match h:g.1 (bo i) with
      |Sum.inl e=>e
      |Sum.inr _=>
         have hL:=hj₀_uniq (bo i) (cD i)
         (by simp [h] at hL:False).elim
     by_cases hRest_inj:Function.Injective cF
     ·
       let r₀:Fin (b*a+1):=if s=0 then Fin.last (b*a) else 0
       have hr₀_ne_s:r₀≠s:=by
         dsimp only [r₀]; split_ifs with hs
         · subst hs; intro h
           have fw:0< b*a:=by nlinarith
           have dj:b*a=0:=by simpa using congrArg Fin.val h
           omega
         · exact Ne.symm hs
       have lw:cStd a b r₀≠0:=by
         dsimp only [r₀]; split_ifs
         · rw [il]; exact pow_ne_zero a (MvPolynomial.X_ne_zero _)
         · rw [er]; exact pow_ne_zero a (MvPolynomial.X_ne_zero _)
       apply mul_left_cancel₀ lw
       rw [mul_zero,Finset.mul_sum]
       have db:(Finset.univ.image cF)ᶜ.card=b*a+1:=by
         rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ hRest_inj,
           Finset.card_univ,Fintype.card_fin]; omega
       let bY:Fin (b*a+1) ↪o bJ a b:=(Finset.univ.image cF)ᶜ.orderEmbOfFin db
       let C:Matrix (Fin (b*a+1)) (Fin (b*a+1)) R:=
         Fin.cases (fun q=>Wmat a b (bY q) s) (fun i q=>Wmat a b (bY q) (r₀.succAbove i))
       have jN:C.det=0:=by
         obtain ⟨i₀,hi₀⟩:=Fin.exists_succAbove_eq hr₀_ne_s.symm
         exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i₀).symm (funext fun q=>by
           simp only [C,Fin.cases_zero,Fin.cases_succ,hi₀])
       rw [Matrix.det_succ_row_zero] at jN
       let fOf:bJ a b->ar (bJ a b) (eE a b) (b-1) (b-1):=fun e=>
         ⟨(ac g j₀ (by rw [hgs]; simp) e).1,by
           have hc:=(ac g j₀ (by rw [hgs]; simp) e).2; omega⟩
       have fj:∀e,am (fOf e) j₀=e:=fun e=>by
         have:=cg (fOf e) j₀
         simp only [fOf,ac,Function.update_self] at this
         exact (Sum.inl.inj this).symm
       have cC:∀(e:bJ a b) (i:Fin (b-2)),am (fOf e) (bo i)=cF i:=fun e i=>by
         have:=cg (fOf e) (bo i)
         simp only [fOf,ac,Function.update_of_ne (cD i)] at this
         dsimp only [cF]
         split
         · rename_i e' hh; rw [hh] at this; exact (Sum.inl.inj this).symm
         · rename_i _ hh; exfalso; have hL:=hj₀_uniq (bo i) (cD i); simp [hh] at hL
       have cP:∀e:bJ a b,Function.Injective (am (fOf e))↔e∈(Finset.univ.image cF)ᶜ:=fun e=>by
         rw [Finset.mem_compl,Finset.mem_image]
         constructor
         · rintro hP ⟨i,_,hi⟩
           have h1:=hP (by rw [cC e i,fj e,hi]:am (fOf e) (bo i)=am (fOf e) j₀)
           exact cD i h1
         · intro ba t₁ t₂ h12
           refine cp (P:=fun t₁=>am (fOf e) t₁=am (fOf e) t₂->t₁=t₂) ?_ ?_ t₁ h12
           · refine cp (P:=fun t₂=>am (fOf e) j₀=am (fOf e) t₂->j₀=t₂) ?_ ?_ t₂
             · intro _; rfl
             · intro i h12; exfalso; rw [fj,cC] at h12; exact ba ⟨i,Finset.mem_univ _,h12.symm⟩
           · intro i₁
             refine cp (P:=fun t₂=>am (fOf e) (bo i₁)=am (fOf e) t₂->bo i₁=t₂) ?_ ?_ t₂
             · intro h12; exfalso; rw [fj,cC] at h12; exact ba ⟨i₁,Finset.mem_univ _,h12⟩
             · intro i₂ h12; rw [cC,cC] at h12; rw [hRest_inj h12]
       let ep:Fin (b-2)⊕Fin (b*a+1)≃bJ a b:=
         Equiv.ofBijective (Sum.elim cF bY) (by
           have hP:Function.Injective (Sum.elim cF bY):=by
             intro x y hxy
             cases x with
            |inl i=>
               cases y with
              |inl j=>exact congrArg Sum.inl (hRest_inj hxy)
              |inr j=>
                 exfalso
                 have hxy':cF i=bY j:=hxy
                 have hj:=Finset.orderEmbOfFin_mem (Finset.univ.image cF)ᶜ db j
                 rw [Finset.mem_compl] at hj
                 exact hj (hxy'▸Finset.mem_image_of_mem cF (Finset.mem_univ i))
            |inr i=>
               cases y with
              |inl j=>
                 exfalso
                 have hxy':bY i=cF j:=hxy
                 have hi:=Finset.orderEmbOfFin_mem (Finset.univ.image cF)ᶜ db i
                 rw [Finset.mem_compl] at hi
                 exact hi (hxy'.symm▸Finset.mem_image_of_mem cF (Finset.mem_univ j))
              |inr j=>exact congrArg Sum.inr (bY.injective hxy)
           have bz:Fintype.card (Fin (b-2)⊕Fin (b*a+1))=Fintype.card (bJ a b):=by
             simp only [Fintype.card_sum,Fintype.card_fin]; omega
           exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hP,bz⟩)
       let π₀:Fin (b-1)⊕Fin (b*a)≃Fin (b-2)⊕Fin (b*a+1):=
         { toFun:=Sum.elim (fun t=>Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl (t.cast hbm)) (fun k=>Sum.inr k.succ)
           invFun:=Sum.elim (fun i=>Sum.inl (bo i)) (Fin.cases (Sum.inl j₀) Sum.inr)
           left_inv:=fun x=>by
             cases x with
            |inl t=>
               refine cp
                 (P:=fun t=>Sum.elim (fun i=>Sum.inl (bo i)) (Fin.cases (Sum.inl j₀) Sum.inr)
                   (Sum.elim (fun t=>Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl (t.cast hbm))
                     (fun (k:Fin (b*a))=>Sum.inr k.succ) (Sum.inl t))=Sum.inl t) ?_ ?_ t
               · change Sum.elim (fun i=>Sum.inl (bo i)) (Fin.cases (Sum.inl j₀) Sum.inr)
                   (Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl j₀')=Sum.inl j₀
                 simp
               · intro i
                 have hc:(bo i).cast hbm=j₀'.succAbove i:=by simp [bo]
                 simp only [Sum.elim_inl,hc]
                 simp
            |inr k=>simp
           right_inv:=fun y=>by
             cases y with
            |inl i=>
               have hc:(bo i).cast hbm=j₀'.succAbove i:=by simp [bo]
               simp [hc]
            |inr q=>
               cases q using Fin.cases with
              |zero=>
                 change Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl j₀'=Sum.inr 0
                 simp
              |succ k=>simp }
       let cS:Fin (b*a+1)->Equiv.Perm (Fin (b*a+1)):=fun q=>
         Equiv.ofBijective (Fin.cases q q.succAbove) (by
           have hP:Function.Injective (Fin.cases q q.succAbove):=by
             intro x y
             refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
             · intro _; rfl
             · intro j hxy; exfalso; exact Fin.succAbove_ne q j hxy.symm
             · intro i hxy; exfalso; exact Fin.succAbove_ne q i hxy
             · intro i j hxy; exact congrArg Fin.succ (Fin.succAbove_right_injective hxy)
           exact Finite.injective_iff_bijective.mp hP)
       have iA:∀q:Fin (b*a+1),
           ap R (Equiv.Perm.sign (cS q))=(-1:R)^(q:ℕ):=fun q=>by
         have fR:=dw (cS q) (aa (topIdx (b*a+1)).1) (topIdx (b*a+1)).2
         rw [bF] at fR
         have fK:∀x:Fin (b*a+1),x∈aa (topIdx (b*a+1)).1:=fun x=>by simp [aa,topIdx]
         have kk:(Finset.univ.filter fun p:Fin (b*a+1)×Fin (b*a+1)=>
             p.1< p.2∧p.1∈aa (topIdx (b*a+1)).1∧p.2∈aa (topIdx (b*a+1)).1 ∧
             cS q p.2< cS q p.1).card=(q:ℕ):=by
           rw [← Finset.card_range (q:ℕ)]
           refine Finset.card_bij (fun p _=>p.2.1-1) ?_ ?_ ?_
           · intro ⟨x,y⟩ hp
             have h:=(Finset.mem_filter.mp hp).2
             dsimp only at h
             have hx0:x=0:=by
               cases x using Fin.cases with
              |zero=>rfl
              |succ i=>
                 cases y using Fin.cases with
                |zero=>exfalso; exact not_lt_of_ge (Fin.zero_le _) h.1
                |succ j=>
                   exfalso
                   have hlt:i< j:=Fin.succ_lt_succ_iff.mp h.1
                   have hc:q.succAbove j< q.succAbove i:=h.2.2.2
                   exact not_lt_of_gt hc ((Fin.succAboveOrderEmb q).lt_iff_lt.mpr hlt)
             subst hx0
             cases y using Fin.cases with
            |zero=>exfalso; exact not_lt_of_ge (Fin.zero_le _) h.1
            |succ j=>
               have hc:q.succAbove j< q:=h.2.2.2
               have og:(j:ℕ)<(q:ℕ):=by
                 by_contra hge
                 have hle:q≤j.castSucc:=not_lt.mp hge
                 have hsq:q.succAbove j=j.succ:=Fin.succAbove_of_le_castSucc q j hle
                 rw [hsq] at hc
                 have:(q:ℕ)<(j:ℕ)+1:=Nat.lt_succ_of_le (not_lt.mp hge)
                 exact not_lt_of_gt hc this
               simp only [Fin.val_succ,Nat.add_sub_cancel,Finset.mem_range]
               exact og
           · intro ⟨x₁,y₁⟩ hp1 ⟨x₂,y₂⟩ hp2 heq
             have h1:=(Finset.mem_filter.mp hp1).2
             have h2:=(Finset.mem_filter.mp hp2).2
             dsimp only at h1 h2
             have hx1:x₁=0:=by
               cases x₁ using Fin.cases with
              |zero=>rfl
              |succ i=>
                 cases y₁ using Fin.cases with
                |zero=>exfalso; exact not_lt_of_ge (Fin.zero_le _) h1.1
                |succ j=>
                   exfalso
                   exact not_lt_of_gt h1.2.2.2 ((Fin.succAboveOrderEmb q).lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mp h1.1))
             have hx2:x₂=0:=by
               cases x₂ using Fin.cases with
              |zero=>rfl
              |succ i=>
                 cases y₂ using Fin.cases with
                |zero=>exfalso; exact not_lt_of_ge (Fin.zero_le _) h2.1
                |succ j=>
                   exfalso
                   exact not_lt_of_gt h2.2.2.2 ((Fin.succAboveOrderEmb q).lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mp h2.1))
             have hy1:1≤y₁.1:=Nat.pos_of_ne_zero fun h0=>by
               have hy:y₁=0:=Fin.ext h0; rw [hx1,hy] at h1; exact lt_irrefl _ h1.1
             have hy2:1≤y₂.1:=Nat.pos_of_ne_zero fun h0=>by
               have hy:y₂=0:=Fin.ext h0; rw [hx2,hy] at h2; exact lt_irrefl _ h2.1
             have heq':y₁.1-1=y₂.1-1:=heq
             have nT:y₁.1=y₂.1:=by omega
             exact Prod.ext (hx1.trans hx2.symm) (Fin.ext nT)
           · intro m hm
             have hmq:m<(q:ℕ):=Finset.mem_range.mp hm
             have mX:(q:ℕ)≤b*a:=Nat.lt_succ_iff.mp q.2
             let j:Fin (b*a):=⟨m,lt_of_lt_of_le hmq mX⟩
             refine ⟨(0,j.succ),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.succ_pos j,fK _,fK _,?_⟩,?_⟩
             · change q.succAbove j< q
               have hlt:j.castSucc< q:=hmq
               rw [Fin.succAbove_of_castSucc_lt q j hlt]; exact hlt
             · simp [j]
         rw [kk] at fR
         have lO:∀s:ℤˣ,ap R s=((s:ℤ):R):=fun s=>by
           rcases Int.units_eq_one_or s with rfl|rfl <;> simp [ap]
         rw [lO,fR]; push_cast; rfl
       have gW:∀q:Fin (b*a+1),
           compEmb hb (am (fOf (bY q))) ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q)) =
             (Fin.succAboveOrderEmb q).trans bY:=fun q=>by
         have lS:(Finset.univ.image (am (fOf (bY q))))ᶜ =
             (Finset.univ.image cF)ᶜ.erase (bY q):=by
           ext x; simp only [Finset.mem_compl,Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and]
           constructor
           · intro h
             refine ⟨fun hxq=>h ⟨j₀,by rw [fj,hxq]⟩,?_⟩
             rintro ⟨i,rfl⟩; exact h ⟨bo i,cC _ i⟩
           · rintro ⟨hne,ba⟩ ⟨t,ht⟩
             refine cp (P:=fun t=>am (fOf (bY q)) t=x->False) ?_ ?_ t ht
             · intro h0; rw [fj] at h0; exact hne h0.symm
             · intro i hi; rw [cC] at hi; exact ba ⟨i,hi⟩
         apply RelEmbedding.ext; intro k
         have mP:=Finset.orderEmbOfFin_unique
           (s:=(Finset.univ.image (am (fOf (bY q))))ᶜ)
           (h:=by rw [Finset.card_compl,Fintype.card_fin,
             Finset.card_image_of_injective _ ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q)),
             Finset.card_univ,Fintype.card_fin]; omega)
           (f:=⇑((Fin.succAboveOrderEmb q).trans bY))
           (fun i=>by
             rw [lS]
             exact Finset.mem_erase.mpr ⟨fun h=>Fin.succAbove_ne q i (bY.injective h),
               Finset.orderEmbOfFin_mem _ db (q.succAbove i)⟩)
           (OrderEmbedding.strictMono ((Fin.succAboveOrderEmb q).trans bY))
         exact (congrFun mP k).symm
       have jY:∀q:Fin (b*a+1),
           shufEquiv hb (am (fOf (bY q))) ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q)) =
           (π₀.trans (Equiv.sumCongr (Equiv.refl (Fin (b-2))) (cS q))).trans ep:=fun q=>by
         apply Equiv.ext; intro x; cases x with
        |inl t=>
           refine cp
             (P:=fun t=>(shufEquiv hb (am (fOf (bY q)))
                 ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q))) (Sum.inl t) =
               ((π₀.trans (Equiv.sumCongr (Equiv.refl (Fin (b-2))) (cS q))).trans ep) (Sum.inl t))
             ?_ ?_ t
           · change am (fOf (bY q)) j₀ =
               ep ((Equiv.sumCongr (Equiv.refl (Fin (b-2))) (cS q))
                 (Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl j₀'))
             rw [fj]; simp [ep,cS]
           · intro i
             have hc:(bo i).cast hbm=j₀'.succAbove i:=by simp [bo]
             change am (fOf (bY q)) (bo i) =
               ep ((Equiv.sumCongr (Equiv.refl (Fin (b-2))) (cS q))
                 (Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl ((bo i).cast hbm)))
             rw [hc,cC]; simp [ep]
        |inr k=>
           change compEmb hb (am (fOf (bY q)))
               ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q)) k=bY (cS q k.succ)
           rw [gW q]; rfl
       let jj:ℤˣ:=Equiv.Perm.sign ((bw a b hb).symm.trans (π₀.trans ep))
       have iN:∀q:Fin (b*a+1),
           ap R (shufSign hb (am (fOf (bY q)))
             ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q))) =
           ap R jj*(-1:R)^(q:ℕ):=fun q=>by
         have cO:(bw a b hb).symm.trans
               (shufEquiv hb (am (fOf (bY q))) ((cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q))) =
             (ep.symm.trans ((Equiv.sumCongr (Equiv.refl _) (cS q)).trans ep)) *
               ((bw a b hb).symm.trans (π₀.trans ep)):=by
           apply Equiv.ext; intro x; simp [Equiv.Perm.mul_apply,jY q]
         dsimp only [shufSign]
         rw [cO,map_mul,mul_comm (Equiv.Perm.sign _),br]
         congr 1
         have jc:Equiv.Perm.sign (ep.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin (b-2))) (cS q)).trans ep)) =
             Equiv.Perm.sign (cS q):=by
           change Equiv.Perm.sign (ep.permCongr (Equiv.sumCongr (1:Equiv.Perm (Fin (b-2))) (cS q)))=_
           rw [Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr,map_one,one_mul]
         rw [jc,iA q]
       have it:(∑e:bJ a b,cStd a b r₀*(Wmat a b e s*ηPoly a b hb (fOf e))) =
           (ap R jj*(-1:R)^(r₀:ℕ)) *
             ∑q:Fin (b*a+1),(-1:R)^(q:ℕ)*C 0 q*(C.submatrix Fin.succ q.succAbove).det:=by
         rw [Finset.mul_sum]
         have dJ:(∑e:bJ a b,cStd a b r₀*(Wmat a b e s*ηPoly a b hb (fOf e))) =
             ∑e∈(Finset.univ.image cF)ᶜ,cStd a b r₀*(Wmat a b e s*ηPoly a b hb (fOf e)):=by
           symm
           refine Finset.sum_subset (Finset.subset_univ _) fun e _ ba=>?_
           have hni:¬Function.Injective (am (fOf e)):=fun hi=>ba ((cP e).mp hi)
           simp [ηPoly,hni]
         rw [dJ]
         symm
         refine Finset.sum_bij (fun q _=>bY q) (fun q _=>Finset.orderEmbOfFin_mem _ db q)
           (fun _ _ _ _ h=>bY.injective h) ?_ ?_
         · intro e he
           have he':e∈Set.range bY:=by
             rw [Finset.range_orderEmbOfFin]; exact he
           obtain ⟨q,hq⟩:=he'
           exact ⟨q,Finset.mem_univ _,hq⟩
         · intro q _
           have kD:=(cP (bY q)).mpr (Finset.orderEmbOfFin_mem _ db q)
           have hcm:=cStd_mul_ηPoly hb (fOf (bY q)) kD r₀
           have hC0:C 0 q=Wmat a b (bY q) s:=rfl
           have nO:C.submatrix Fin.succ q.succAbove=minorMat hb (am (fOf (bY q))) kD r₀:=by
             ext i k; simp only [C,minorMat,gW q]; rfl
           rw [hC0,nO,mul_left_comm (cStd a b r₀),hcm,iN q]; ring
       rw [it,jN,mul_zero]
     ·
       refine Finset.sum_eq_zero fun e _=>?_
       let fe:ar (bJ a b) (eE a b) (b-1) (b-1):=
         ⟨(ac g j₀ (by rw [hgs]; simp) e).1,by
           have hc:=(ac g j₀ (by rw [hgs]; simp) e).2; omega⟩
       have fO:¬Function.Injective (am fe):=by
         intro hi; apply hRest_inj; intro i₁ i₂ h12
         have h1:am fe (bo i₁)=cF i₁:=by
           have:=cg fe (bo i₁)
           simp only [fe,ac,Function.update_of_ne (cD i₁)] at this
           dsimp only [cF]; split
           · rename_i e' hh; rw [hh] at this; exact (Sum.inl.inj this).symm
           · rename_i _ hh; exfalso; have hL:=hj₀_uniq (bo i₁) (cD i₁); simp [hh] at hL
         have h2:am fe (bo i₂)=cF i₂:=by
           have:=cg fe (bo i₂)
           simp only [fe,ac,Function.update_of_ne (cD i₂)] at this
           dsimp only [cF]; split
           · rename_i e' hh; rw [hh] at this; exact (Sum.inl.inj this).symm
           · rename_i _ hh; exfalso; have hL:=hj₀_uniq (bo i₂) (cD i₂); simp [hh] at hL
         exact jn (hi (by rw [h1,h2,h12]))
       dsimp only [ηPoly]; rw [dif_neg fO,mul_zero]
 · intro j _ hne
   have hL:=hj₀_uniq j hne
   split
   · rfl
   · rename_i _ hg; simp [hg] at hL
 · intro h; exact absurd (Finset.mem_univ j₀) h
noncomputable def ηSymMap {a b:ℕ} (hb:2≤b) {L:Type*} [CommRing L]
   (ψ:MvPolynomial (Fin (b+1)) ℂ →+* L) :
   SymMod L (bJ a b) (eE a b) (b-1) (b-1):=
 ⟨fun f=>ψ (ηPoly a b hb f),fun σ=>by
   have h:=(ηSym a b hb).2 σ
   funext f
   have hf:=congrFun h f
   have h1:=congrArg ψ hf
   rw [← hJ ψ σ (ηSym a b hb).1] at h1
   exact h1⟩
end DetGenerator
section HomologicalHelpers
lemma cd {L:Type*} [CommRing L]
   {C₀ C₁ C₂ D₀ D₁ D₂ C'₁ D'₁:Type*}
   [AddCommGroup C₀] [Module L C₀] [AddCommGroup C₁] [Module L C₁] [AddCommGroup C₂] [Module L C₂]
   [AddCommGroup D₀] [Module L D₀] [AddCommGroup D₁] [Module L D₁] [AddCommGroup D₂] [Module L D₂]
   [AddCommGroup C'₁] [Module L C'₁] [AddCommGroup D'₁] [Module L D'₁]
   {dC₀:C₀ →ₗ[L] C₁} {dC₁:C₁ →ₗ[L] C₂}
   {dD₀:D₀ →ₗ[L] D₁} {dD₁:D₁ →ₗ[L] D₂}
   {f₁:C₁ →ₗ[L] D₁} {f'₁:C'₁ →ₗ[L] D'₁}
   (pC₁:C₁ →ₗ[L] C'₁) (iC₁:C'₁ →ₗ[L] C₁) (hC₁:C₁ →ₗ[L] C₀) (hC₂:C₂ →ₗ[L] C₁)
   (pD₁:D₁ →ₗ[L] D'₁) (iD₁:D'₁ →ₗ[L] D₁) (hD₁:D₁ →ₗ[L] D₀) (hD₂:D₂ →ₗ[L] D₁)
   (hdC_iC:∀x',dC₁ (iC₁ x')=0)
   (hpC_iC:∀x',pC₁ (iC₁ x')=x')
   (hhC:∀x,dC₀ (hC₁ x)+hC₂ (dC₁ x)=x-iC₁ (pC₁ x))
   (hpD_dD:∀w,pD₁ (dD₀ w)=0)
   (hhD:∀y,dD₀ (hD₁ y)+hD₂ (dD₁ y)=y-iD₁ (pD₁ y))
   (hf_ker:∀x,dC₁ x=0->dD₁ (f₁ x)=0)
   (hp_comm:∀x,pD₁ (f₁ x)=f'₁ (pC₁ x))
   (hbij:Function.Bijective f'₁) :
   gr dC₀ dC₁ dD₀ dD₁ f₁:=by
 constructor
 · intro y hy
   obtain ⟨x',hx'⟩:=hbij.2 (pD₁ y)
   let x:=iC₁ x'
   have hdx:dC₁ x=0:=hdC_iC x'
   have hdz:dD₁ (y-f₁ x)=0:=by rw [map_sub,hy,hf_ker x hdx,sub_self]
   have hpz:pD₁ (y-f₁ x)=0:=by rw [map_sub,hp_comm,hpC_iC,hx',sub_self]
   have hh:=hhD (y-f₁ x)
   rw [hdz,hpz,map_zero,map_zero,add_zero,sub_zero] at hh
   exact ⟨x,hD₁ (y-f₁ x),hdx,by rw [hh,add_sub_cancel]⟩
 · intro x w hdx hfw
   have oa:f'₁ (pC₁ x)=0:=by rw [← hp_comm,hfw,hpD_dD]
   have hp0:pC₁ x=0:=hbij.1 (oa.trans (map_zero f'₁).symm)
   have hh:=hhC x
   rw [hdx,hp0,map_zero,map_zero,add_zero,sub_zero] at hh
   exact ⟨hC₁ x,hh⟩
def aC (L:Type*) [CommRing L] (q:ℤ):L:=
 if q % 2=0 then 1 else -1
lemma gv (L:Type*) [CommRing L] (q:ℤ) :
   aC L q*aC L q=1:=by
 dsimp only [aC]; split_ifs <;> ring
lemma el (L:Type*) [CommRing L] (q:ℤ) :
   aC L (q+1)=-aC L q:=by
 dsimp only [aC]
 by_cases h1:q % 2=0
 · rw [if_neg (by omega),if_pos h1]
 · rw [if_pos (by omega),if_neg h1]; ring
lemma ei (L:Type*) [CommRing L] (q:ℤ) :
   aC L (q-1)=-aC L q:=by
 have h:=el L (q-1)
 rw [sub_add_cancel] at h
 calc aC L (q-1)=-(-aC L (q-1)):=(neg_neg _).symm
   _=-aC L q:=by rw [← h]
lemma gi (L:Type*) [CommRing L] (j:ℕ) :
   aC L (-(j:ℤ))=(-1:L)^j:=by
 induction j with
|zero=>simp [aC]
|succ j ih=>
   have h:-((j+1:ℕ):ℤ)=-(j:ℤ)-1:=by omega
   rw [h,ei,ih,pow_succ]; ring
def bc (L:Type*) [CommRing L] (j:ℕ):L:=
 (-1:L)^(j*(j-1)/2)
lemma gy {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (j:ℕ) :
   f (bc R j)=bc S j:=by
 simp [bc]
lemma eb (L:Type*) [CommRing L] (j':ℕ) :
   -(aC L (-((j'+1:ℕ):ℤ))*bc L (j'+1))=bc L j':=by
 rw [gi]
 dsimp only [bc]
 have h1:(j'+1)*(j'+1-1)/2=j'*(j'-1)/2+j':=by
   have dy:(j'+1)*j'=j'*(j'-1)+2*j':=by
     cases j' with
    |zero=>rfl
    |succ m=>simp only [Nat.add_sub_cancel]; ring
   have hev:Even (j'*(j'-1)):=by
     cases j' with
    |zero=>exact ⟨0,rfl⟩
    |succ m=>
       rcases Nat.even_or_odd m with ⟨k,rfl⟩|⟨k,rfl⟩
       · exact ⟨(2*k+1)*k,by simp only [Nat.add_sub_cancel]; ring⟩
       · exact ⟨(k+1)*(2*k+1),by simp only [Nat.add_sub_cancel]; ring⟩
   rcases hev with ⟨m,hm⟩
   have hm':j'*(j'-1)=2*m:=by omega
   simp only [Nat.add_sub_cancel]
   rw [dy,hm']; omega
 rw [h1,pow_succ (-1:L) j',pow_add (-1:L) (j'*(j'-1)/2) j']
 have hsq:(-1:L)^j'*(-1:L)^j'=1:=by
   rw [← pow_add,← two_mul,pow_mul]; norm_num
 calc -((-1:L)^j'*(-1:L)*((-1:L)^(j'*(j'-1)/2)*(-1:L)^j'))
    =((-1:L)^j'*(-1:L)^j')*(-1:L)^(j'*(j'-1)/2):=by ring
   _=(-1:L)^(j'*(j'-1)/2):=by rw [hsq,one_mul]
lemma gJ (L:Type*) [CommRing L] (j:ℕ):IsUnit (bc L j):=
 ((isUnit_one (M:=L)).neg).pow _
end HomologicalHelpers
section KernelComplex
variable (L:Type) [CommRing L] [Algebra ℂ L]
def castSymMod {E V:Type} {r i₁ i₂:ℕ} (h:i₁=i₂) :
   SymMod L E V r i₁ ≃ₗ[L] SymMod L E V r i₂:=
 h▸LinearEquiv.refl L _
omit [Algebra ℂ L] in
lemma cm {E V:Type} {r i₁ i₂:ℕ} (h:i₁=i₂)
   (u:SymMod L E V r i₁) (f:ar E V r i₂) :
   (castSymMod L h u).1 f=u.1 ⟨f.1,h▸f.2⟩:=by
 subst h; rfl
abbrev dS (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r' k:ℕ):Submodule L (SymMod L E V (r'+1) k):=
 LinearMap.ker (bG L θ r' k)
def dP {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {r' k₁ k₂:ℕ} (h:k₁=k₂) :
   dS L E V θ r' k₁ ≃ₗ[L] dS L E V θ r' k₂:=
 h▸LinearEquiv.refl L _
def ik {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (r' k:ℕ) :
   dS L E V θ r' (k+1) →ₗ[L] dS L E V θ r' k where
 toFun u:=
   ⟨diffSym L φ (r'+1) k u.1,by
     rw [LinearMap.mem_ker,eM L φ θ hθφ r' k u.1,
       LinearMap.mem_ker.mp u.2,map_zero]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
def mL {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁->L) (θ₂:V₂->L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r' k:ℕ) :
   dS L E₁ V₁ θ₁ r' k →ₗ[L] dS L E₂ V₂ θ₂ r' k where
 toFun u:=
   ⟨mapSym L fE fV (r'+1) k u.1,by
     rw [LinearMap.mem_ker,fo L fE fV θ₁ θ₂ hθ r' k u.1,
       LinearMap.mem_ker.mp u.2,map_zero]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
noncomputable def homotopyK {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V->L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v') (r' k:ℕ) :
   dS L E V θ r' k →ₗ[L] dS L E V θ r' (k+1) where
 toFun u:=
   ⟨homotopySym L QE QV Hmat (r'+1) k u.1,
     cU L QE QV Hmat θ hθQV r' k u.1 (LinearMap.mem_ker.mp u.2)⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
omit [Algebra ℂ L] in
lemma es (r' k:ℕ) (hk:k≤r') :
   Subsingleton (dS L (Fin (r'+1)) Unit (fun _=>1) r' k):=by
 refine ⟨fun u v=>Subtype.ext (Subtype.ext (funext fun f=>?_))⟩
 have lD:∀w:dS L (Fin (r'+1)) Unit (fun _=>1) r' k,w.1.1 f=0:=by
   intro w
   have hex:∃t₀:Fin (r'+1),¬(f.1 t₀).isLeft=true:=by
     by_contra dz; push Not at dz
     have fK:aa f.1=Finset.univ:=by ext t; simp [aa,dz t]
     have hc:(aa f.1).card=r'+1:=by rw [fK,Finset.card_univ,Fintype.card_fin]
     rw [f.2] at hc; omega
   obtain ⟨t₀,ht₀⟩:=hex
   let σ:Equiv.Perm (Fin (r'+1)):=Equiv.swap t₀ (Fin.last r')
   have fP:¬((ai σ⁻¹ f).1 (Fin.last r')).isLeft=true:=by
     change ¬(f.1 (σ (Fin.last r'))).isLeft=true
     rw [show σ (Fin.last r')=t₀ from Equiv.swap_apply_right t₀ (Fin.last r')]
     exact ht₀
   have gP:(ai σ⁻¹ f).1 (Fin.last r')=Sum.inr ():=by
     cases h:(ai σ⁻¹ f).1 (Fin.last r') with
    |inl _=>exfalso; exact fP (by simp [h])
    |inr u=>cases u; rfl
   let g:ar (Fin (r'+1)) Unit r' k:=hZ (ai σ⁻¹ f) (by simpa using fP)
   have ku:ad g ()=ai σ⁻¹ f:=by
     apply Subtype.ext; funext t
     refine Fin.lastCases ?_ ?_ t
     · simp [ad,gP]
     · intro s; simp [ad,g,hZ]
   have hcw:=congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp w.2)) g
   change ∑_v:Unit,(1:L)*w.1.1 (ad g ())=0 at hcw
   simp only [Fintype.sum_unique,one_mul,ku] at hcw
   have is:=congrFun (w.1.2 σ) f
   dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk] at is
   rw [hcw,mul_zero] at is
   exact is.symm
 rw [lD u,lD v]
noncomputable def KMod_split_topEquiv (r':ℕ) :
   dS L (Fin (r'+1)) Unit (fun _=>1) r' (r'+1) ≃ₗ[L] L where
 toFun u:=u.1.1 (topIdx (r'+1))
 invFun c:=
   ⟨c•topGenSym L (r'+1),by
     rw [LinearMap.mem_ker]
     apply Subtype.ext; funext g
     have hle:(aa g.1).card≤Fintype.card (Fin r'):=Finset.card_le_univ _
     rw [Fintype.card_fin,g.2] at hle; omega⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv u:=Subtype.ext (dX L (r'+1) u.1).symm
 right_inv c:=by
   change (c•topGenSym L (r'+1)).1 (topIdx (r'+1))=c
   simp [fZ]
def cn (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r':ℕ) (p:ℤ):Type:=
 PLift (-((r'+1:ℕ):ℤ)≤p∧p≤0)->dS L E V θ r' (-p).toNat
instance instAddCommGroupKObj (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r':ℕ) (p:ℤ):AddCommGroup (cn L E V θ r' p):=
 Pi.addCommGroup
instance instModuleKObj (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r':ℕ) (p:ℤ):Module L (cn L E V θ r' p):=
 Pi.module _ _ _
def aq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {r':ℕ} {p₁ p₂:ℤ} (h:p₁=p₂) :
   cn L E V θ r' p₁ ≃ₗ[L] cn L E V θ r' p₂:=
 h▸LinearEquiv.refl L _
omit [Algebra ℂ L] in
lemma eA {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {r':ℕ} {p:ℤ} (h:p=p) (x:cn L E V θ r' p) :
   aq L h x=x:=rfl
omit [Algebra ℂ L] in
lemma aU {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {r':ℕ} {p₁ p₂ p₃:ℤ} (h₁:p₁=p₂) (h₂:p₂=p₃)
   (x:cn L E V θ r' p₁) :
   aq L h₂ (aq L h₁ x)=aq L (h₁.trans h₂) x:=by
 subst h₁; subst h₂; rfl
def ak {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r' k:ℕ) {p:ℤ} (hp:-((r'+1:ℕ):ℤ)≤p∧p≤0)
   (hk:(-p).toNat=k) :
   cn L E V θ r' p ≃ₗ[L] dS L E V θ r' k where
 toFun x:=dP L hk (x (PLift.up hp))
 invFun u _:=dP L hk.symm u
 map_add' _ _:=map_add _ _ _
 map_smul' c x:=by
   change dP L hk (c•x (PLift.up hp))=c•dP L hk (x (PLift.up hp))
   exact map_smul _ _ _
 left_inv x:=funext fun _=>by subst hk; rfl
 right_inv u:=by subst hk; rfl
omit [Algebra ℂ L] in
lemma ct {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r' k₁ k₂:ℕ) {p:ℤ} (hp:-((r'+1:ℕ):ℤ)≤p∧p≤0)
   (hk₁:(-p).toNat=k₁) (hk₂:(-p).toNat=k₂) (u:dS L E V θ r' k₁) :
   ak L θ r' k₂ hp hk₂ ((ak L θ r' k₁ hp hk₁).symm u) =
     dP L (hk₁.symm.trans hk₂) u:=by
 subst hk₁; subst hk₂
 exact (ak L θ r' (-p).toNat hp rfl).apply_symm_apply u
omit [Algebra ℂ L] in
lemma bi {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r' k:ℕ) {p₁ p₂:ℤ} (hp:p₁=p₂)
   (h1:-((r'+1:ℕ):ℤ)≤p₁∧p₁≤0) (h2:-((r'+1:ℕ):ℤ)≤p₂∧p₂≤0)
   (hk1:(-p₁).toNat=k) (hk2:(-p₂).toNat=k) (x:cn L E V θ r' p₁) :
   ak L θ r' k h2 hk2 (aq L hp x)=ak L θ r' k h1 hk1 x:=by
 subst hp; rfl
omit [Algebra ℂ L] in
lemma bb {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r':ℕ) {p:ℤ} (hp:¬(-((r'+1:ℕ):ℤ)≤p∧p≤0)) :
   Subsingleton (cn L E V θ r' p):=
 ⟨fun _ _=>funext fun h=>absurd h.down hp⟩
omit [Algebra ℂ L] in
lemma cH (r':ℕ) {p:ℤ} (hp:p≠-((r'+1:ℕ):ℤ)) :
   Subsingleton (cn L (Fin (r'+1)) Unit (fun _=>1) r' p):=by
 by_cases hrg:-((r'+1:ℕ):ℤ)≤p∧p≤0
 · let e:=ak L (E:=Fin (r'+1)) (V:=Unit) (fun _=>1) r' (-p).toNat hrg rfl
   have:=es L r' (-p).toNat (by omega)
   exact e.injective.subsingleton
 · exact bb L (fun _=>1) r' hrg
def bk {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ) (p:ℤ) :
   cn L E V θ r' p →ₗ[L] cn L E V θ r' (p+1):=
 if h:-((r'+1:ℕ):ℤ)≤p∧p<0 then
   (ak L θ r' (-(p+1)).toNat (by omega) rfl).symm.toLinearMap.comp
     ((ik L φ θ hθφ r' (-(p+1)).toNat).comp
       (ak L θ r' ((-(p+1)).toNat+1) (by omega) (by omega)).toLinearMap)
 else 0
lemma bn {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (r' k:ℕ) {p:ℤ}
   (hp:-((r'+1:ℕ):ℤ)≤p∧p<0) (hk:(-(p+1)).toNat=k) (x:cn L E V θ r' p) :
   ak L θ r' k (by omega) hk (bk L φ θ hθφ r' p x) =
     ik L φ θ hθφ r' k (ak L θ r' (k+1) (by omega) (by omega) x):=by
 subst hk
 unfold bk; rw [dif_pos hp]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
lemma fi {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ) {p₁ p₂:ℤ}
   (h:p₁=p₂) (x:cn L E V θ r' p₁) :
   bk L φ θ hθφ r' p₂ (aq L h x)=aq L (congrArg (·+1) h) (bk L φ θ hθφ r' p₁ x):=by
 subst h; rfl
def cr {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁->L) (θ₂:V₂->L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r':ℕ) (p:ℤ) :
   cn L E₁ V₁ θ₁ r' p →ₗ[L] cn L E₂ V₂ θ₂ r' p:=
 if h:-((r'+1:ℕ):ℤ)≤p∧p≤0 then
   (ak L θ₂ r' (-p).toNat h rfl).symm.toLinearMap.comp
     ((mL L fE fV θ₁ θ₂ hθ r' (-p).toNat).comp
       (ak L θ₁ r' (-p).toNat h rfl).toLinearMap)
 else 0
lemma co {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁->L) (θ₂:V₂->L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r' k:ℕ) {p:ℤ}
   (hp:-((r'+1:ℕ):ℤ)≤p∧p≤0) (hk:(-p).toNat=k) (x:cn L E₁ V₁ θ₁ r' p) :
   ak L θ₂ r' k hp hk (cr L fE fV θ₁ θ₂ hθ r' p x) =
     mL L fE fV θ₁ θ₂ hθ r' k (ak L θ₁ r' k hp hk x):=by
 subst hk
 unfold cr; rw [dif_pos hp]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
lemma de {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁->L) (θ₂:V₂->L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r':ℕ) {p₁ p₂:ℤ}
   (h:p₁=p₂) (x:cn L E₁ V₁ θ₁ r' p₁) :
   cr L fE fV θ₁ θ₂ hθ r' p₂ (aq L h x)=aq L h (cr L fE fV θ₁ θ₂ hθ r' p₁ x):=by
 subst h; rfl
noncomputable def KHomotopy {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V->L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v') (r':ℕ) (p:ℤ) :
   cn L E V θ r' p →ₗ[L] cn L E V θ r' (p-1):=
 if h:-((r'+1:ℕ):ℤ)< p∧p≤0 then
   (ak L θ r' ((-p).toNat+1) (by omega) (by omega)).symm.toLinearMap.comp
     ((homotopyK L QE QV Hmat θ hθQV r' (-p).toNat).comp
       (ak L θ r' (-p).toNat (by omega) rfl).toLinearMap)
 else 0
lemma dR {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V->L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v') (r':ℕ) {p₁ p₂:ℤ}
   (h:p₁=p₂) (x:cn L E V θ r' p₁) :
   KHomotopy L QE QV Hmat θ hθQV r' p₂ (aq L h x) =
     aq L (congrArg (·-1) h) (KHomotopy L QE QV Hmat θ hθQV r' p₁ x):=by
 subst h; rfl
lemma eP {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   {φ:V->E->L} (S:SplitModelData L E V E' V' (Matrix.of φ)) (r i:ℕ) (u:SymMod L E V r (i+1)) :
   mapSym L S.pE S.pV r i (diffSym L φ r i u)=0:=S.mapP_comm_diff r i u
lemma fC {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   {φ:V->E->L} (S:SplitModelData L E V E' V' (Matrix.of φ)) (r i:ℕ) (u:SymMod L E V r i) :
   diffSym L φ r i (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i u) +
     (match i,u with
     |0,_=>0
     |i'+1,u=>homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i' (diffSym L φ r i' u)) =
   u-mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u):=S.homotopy_eq r i u
lemma eu {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   {φ:V->E->L} (S:SplitModelData L E V E' V' (Matrix.of φ)) (r i:ℕ) (α:Module.Dual L (SymMod L E V r i)) :
   (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i).dualMap ((diffSym L φ r i).dualMap α) +
     (match i,α with
     |0,_=>0
     |i'+1,α=>(diffSym L φ r i').dualMap
          ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i').dualMap α)) =
   α-(mapSym L S.pE S.pV r i).dualMap ((mapSym L S.iE S.iV r i).dualMap α):=S.dual_homotopy_eq r i α
lemma bA {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0)
   (hθL:∀v,S.pV () v=θ v) :
   let hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v:=fun v=>by simp [hθL]
   let hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L):=fun _=>by
     have:=congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply,hθL] using this
   let hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v':=fun v'=>by
     calc ∑v:V,θ v*(S.iV*S.pV) v v'
        =∑v:V,(θ v*S.iV v ())*θ v':=
           Finset.sum_congr rfl fun v _=>by simp [Matrix.mul_apply,hθL]; ring
       _=(∑v:V,θ v*S.iV v ())*θ v':=(Finset.sum_mul _ _ _).symm
       _=θ v':=by rw [hθI (),one_mul]
   (∀p x,cr L S.pE S.pV θ (fun _=>1) hθP r' (p+1) (bk L φ θ hθφ r' p x)=0) ∧
   (∀p x',bk L φ θ hθφ r' p (cr L S.iE S.iV (fun _=>1) θ hθI r' p x')=0) ∧
   (∀p x,
     aq L (sub_add_cancel p 1) (bk L φ θ hθφ r' (p-1)
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' p x)) +
     aq L (add_sub_cancel_right p 1) (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1)
       (bk L φ θ hθφ r' p x)) =
     x-cr L S.iE S.iV (fun _=>1) θ hθI r' p (cr L S.pE S.pV θ (fun _=>1) hθP r' p x)):=by
 intro hθP hθI hθQV
 refine ⟨?_,?_,?_⟩
 · intro p x
   by_cases h:-((r'+1:ℕ):ℤ)≤p∧p<0
   · apply (ak L (fun _=>1) r' (-(p+1)).toNat (by omega) rfl).injective
     rw [map_zero,co L S.pE S.pV θ (fun _=>1) hθP r' _ (by omega) rfl,
         bn L φ θ hθφ r' _ h rfl]
     exact Subtype.ext (S.mapP_comm_diff (r'+1) (-(p+1)).toNat _)
   · unfold bk; rw [dif_neg h,LinearMap.zero_apply,map_zero]
 · intro p x'
   by_cases h:-((r'+1:ℕ):ℤ)≤p∧p<0
   · apply (ak L θ r' (-(p+1)).toNat (by omega) rfl).injective
     rw [map_zero,bn L φ θ hθφ r' _ h rfl,
         co L S.iE S.iV (fun _=>1) θ hθI r' _ (by omega) (by omega)]
     exact Subtype.ext (S.mapI_comm_diff (r'+1) (-(p+1)).toNat _)
   · unfold bk; rw [dif_neg h]; rfl
 · intro p x
   by_cases hrg:-((r'+1:ℕ):ℤ)≤p∧p≤0
   · have nj:∀(k:ℕ) (hk:(-p).toNat=k),
         ak L θ r' k hrg hk
           (aq L (sub_add_cancel p 1) (bk L φ θ hθφ r' (p-1)
             (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' p x)) +
           aq L (add_sub_cancel_right p 1) (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1)
             (bk L φ θ hθφ r' p x))) =
         ak L θ r' k hrg hk
           (x-cr L S.iE S.iV (fun _=>1) θ hθI r' p (cr L S.pE S.pV θ (fun _=>1) hθP r' p x)):=by
       intro k hk
       rw [map_add,map_sub,
           bi L θ r' k (sub_add_cancel p 1) (by omega) hrg (by omega) hk,
           bi L θ r' k (add_sub_cancel_right p 1) (by omega) hrg (by omega) hk,
           co L S.iE S.iV (fun _=>1) θ hθI r' k hrg hk,
           co L S.pE S.pV θ (fun _=>1) hθP r' k hrg hk]
       let u:dS L E V θ r' k:=ak L θ r' k hrg hk x
       have hT1:ak L θ r' k (by omega) (by omega)
           (bk L φ θ hθφ r' (p-1) (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' p x)) =
           ik L φ θ hθφ r' k (homotopyK L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' k u):=by
         by_cases hgt:-((r'+1:ℕ):ℤ)< p
         · rw [bn L φ θ hθφ r' k (by omega) (by omega)]
           congr 1
           unfold KHomotopy; rw [dif_pos ⟨hgt,hrg.2⟩]
           simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
           rw [ct L θ r' ((-p).toNat+1) (k+1) (by omega) (by omega) (by omega)]
           subst hk; rfl
         · have hp_top:p=-((r'+1:ℕ):ℤ):=by omega
           have dJ:Subsingleton (cn L E V θ r' (p-1)):=bb L θ r' (by omega)
           rw [dJ.elim (KHomotopy _ _ _ _ _ _ _ _ x) 0,map_zero,map_zero]
           symm
           apply Subtype.ext
           have h0:homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k u.1=0:=by
             apply Subtype.ext; funext f
             have hle:(aa f.1).card≤Fintype.card (Fin (r'+1)):=Finset.card_le_univ _
             rw [Fintype.card_fin,f.2] at hle; omega
           change diffSym L φ (r'+1) k (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k u.1)=0
           rw [h0,map_zero]
       rw [hT1]
       cases k with
      |zero=>
         have hp0:p=0:=by omega
         have hT2:ak L θ r' 0 (by omega) (by omega)
             (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1) (bk L φ θ hθφ r' p x))=0:=by
           unfold bk; rw [dif_neg (by omega),LinearMap.zero_apply,map_zero,map_zero]
         rw [hT2]
         apply Subtype.ext
         exact S.homotopy_eq (r'+1) 0 u.1
      |succ k'=>
         have na:p<0:=by omega
         have h1:-((r'+1:ℕ):ℤ)< p+1∧p+1≤0:=by omega
         have hT2:ak L θ r' (k'+1) (by omega) (by omega)
             (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1) (bk L φ θ hθφ r' p x)) =
             homotopyK L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' k' (ik L φ θ hθφ r' k' u):=by
           unfold KHomotopy; rw [dif_pos h1]
           simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
           rw [ct L θ r' ((-(p+1)).toNat+1) (k'+1) (by omega) (by omega) (by omega)]
           have hk':(-(p+1)).toNat=k':=by omega
           subst hk'
           dsimp only [dP,LinearEquiv.refl_apply]
           congr 1
           exact bn L φ θ hθφ r' (-(p+1)).toNat ⟨hrg.1,na⟩ rfl x
         rw [hT2]
         apply Subtype.ext
         exact S.homotopy_eq (r'+1) (k'+1) u.1
     exact (ak L θ r' (-p).toNat hrg rfl).injective (nj (-p).toNat rfl)
   · exact (bb L θ r' hrg).elim _ _
end KernelComplex
section SymValAndHomMod
variable (L:Type) [CommRing L] [Algebra ℂ L]
def im (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (M:Type*) [AddCommGroup M] [Module L M]:Submodule L (ar E V r i->M) where
 carrier:={ α|∀(σ:Equiv.Perm (Fin r)) (f:ar E V r i),
   ap L (ae σ⁻¹ (aa f.1) f.2)•α (ai σ⁻¹ f)=α f }
 zero_mem' _ _:=smul_zero _
 add_mem' {α β} hα hβ σ f:=by
   simp only [Pi.add_apply,smul_add,hα σ f,hβ σ f]
 smul_mem' c {α} hα σ f:=by
   simp only [Pi.smul_apply,smul_comm _ c,hα σ f]
lemma fI {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (σ:Equiv.Perm (Fin r)) (g:ar E V r i) :
   aB L σ (Pi.single g (1:L)) =
     ap L (ae σ (aa g.1) g.2)•Pi.single (ai σ g) (1:L):=by
 funext h
 dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
 by_cases hh:h=ai σ g
 · subst hh
   rw [← bv,inv_mul_cancel,bu,Pi.single_eq_same,Pi.single_eq_same,
       mul_one,mul_one,bB]
 · have hne:ai σ⁻¹ h≠g:=fun heq=>hh (by rw [← heq,← bv,mul_inv_cancel,bu])
   rw [Pi.single_eq_of_ne hne,Pi.single_eq_of_ne hh,mul_zero,mul_zero]
lemma gz {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (σ:Equiv.Perm (Fin r)) (u:be L E V r i) :
   reynoldsT L E V r i (aB L σ u)=reynoldsT L E V r i u:=by
 apply Subtype.ext; funext f
 change (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑τ:Equiv.Perm (Fin r),aB L τ (aB L σ u)) f =
   (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑τ:Equiv.Perm (Fin r),aB L τ u) f
 simp only [Pi.smul_apply,Finset.sum_apply]
 congr 1
 simp_rw [← gb]
 exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ=>aB L τ u f)
noncomputable def symValEquiv (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (M:Type*) [AddCommGroup M] [Module L M] :
   im L E V r i M ≃ₗ[L] (SymMod L E V r i →ₗ[L] M) where
 toFun α:=
   { toFun:=fun u=>∑f:ar E V r i,u.1 f•α.1 f
     map_add':=fun u₁ u₂=>by simp [add_smul,Finset.sum_add_distrib]
     map_smul':=fun c u=>by
       simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
         Finset.smul_sum,mul_smul] }
 invFun Φ:=
   ⟨fun f=>Φ (reynoldsT L E V r i (Pi.single f (1:L))),fun σ f=>by
     have h1:=gz L σ (Pi.single (ai σ⁻¹ f) (1:L))
     rw [fI,map_smul,← bv,mul_inv_cancel,bu] at h1
     have hks:ae σ (aa (ai σ⁻¹ f).1) (ai σ⁻¹ f).2 =
         ae σ⁻¹ (aa f.1) f.2:=by
       have:=bB σ⁻¹ f
       simpa using this
     rw [hks] at h1
     have h2:=congrArg Φ h1
     rw [map_smul] at h2
     have hsq:ap L (ae σ⁻¹ (aa f.1) f.2) *
         ap L (ae σ⁻¹ (aa f.1) f.2)=1:=by
       rw [← br,Int.units_mul_self,aM]
     calc ap L (ae σ⁻¹ (aa f.1) f.2)•Φ (reynoldsT L E V r i (Pi.single (ai σ⁻¹ f) 1))
        =ap L (ae σ⁻¹ (aa f.1) f.2) •
             (ap L (ae σ⁻¹ (aa f.1) f.2)•Φ (reynoldsT L E V r i (Pi.single f 1))):=by
             rw [h2]
       _=(ap L (ae σ⁻¹ (aa f.1) f.2) *
             ap L (ae σ⁻¹ (aa f.1) f.2))•Φ (reynoldsT L E V r i (Pi.single f 1)):=by
             rw [smul_smul]
       _=Φ (reynoldsT L E V r i (Pi.single f 1)):=by rw [hsq,one_smul]⟩
 map_add' α₁ α₂:=LinearMap.ext fun u=>by simp [smul_add,Finset.sum_add_distrib]
 map_smul' c α:=LinearMap.ext fun u=>by
   simp only [RingHom.id_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
     Submodule.coe_smul_of_tower,Pi.smul_apply,Finset.smul_sum,smul_comm _ c]
 left_inv α:=by
   apply Subtype.ext; funext f
   change ∑g:ar E V r i,(reynoldsT L E V r i (Pi.single f (1:L))).1 g•α.1 g=α.1 f
   have ll:∀g,(reynoldsT L E V r i (Pi.single f (1:L))).1 g =
       algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)*∑σ:Equiv.Perm (Fin r),aB L σ (Pi.single f 1) g:=fun g=>by
     change (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Equiv.Perm (Fin r),aB L σ (Pi.single f 1)) g=_
     simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
   simp_rw [ll,mul_smul,← Finset.smul_sum,Finset.sum_smul]
   rw [Finset.sum_comm]
   have gR:∀σ:Equiv.Perm (Fin r),
       (∑g:ar E V r i,aB L σ (Pi.single f (1:L)) g•α.1 g)=α.1 f:=fun σ=>by
     simp_rw [fI,Pi.smul_apply,smul_eq_mul]
     rw [Finset.sum_eq_single (ai σ f)]
     · rw [Pi.single_eq_same,mul_one]
       have:=α.2 σ⁻¹ f
       simpa using this
     · intro g _ hne; rw [Pi.single_eq_of_ne hne,mul_zero,zero_smul]
     · intro h; exact absurd (Finset.mem_univ _) h
   simp_rw [gR]
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      ←Nat.cast_smul_eq_nsmul L,smul_smul]
   have h1:algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)*(Nat.factorial r:L)=1:=by
     have fx:(Nat.factorial r:L)=algebraMap ℂ L (Nat.factorial r:ℂ):=by simp
     rw [fx,← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)),map_one]
   rw [h1,one_smul]
 right_inv Φ:=by
   apply LinearMap.ext; intro u
   change ∑f:ar E V r i,u.1 f•Φ (reynoldsT L E V r i (Pi.single f (1:L)))=Φ u
   have me:(∑f:ar E V r i,u.1 f•Φ (reynoldsT L E V r i (Pi.single f (1:L)))) =
       Φ (reynoldsT L E V r i (∑f:ar E V r i,u.1 f•Pi.single f (1:L))):=by
     rw [map_sum,map_sum]
     refine Finset.sum_congr rfl fun f _=>by rw [map_smul,map_smul]
   rw [me]
   have hu:(∑f:ar E V r i,u.1 f•Pi.single f (1:L))=u.1:=by
     funext g
     rw [Finset.sum_apply,Finset.sum_eq_single g]
     · simp
     · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h; exact absurd (Finset.mem_univ g) h
   rw [hu,bj]
lemma dg {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {M:Type*} [AddCommGroup M] [Module L M]
   (φ:V->E->L) (r i:ℕ) (Φ:SymMod L E V r i →ₗ[L] M) (f:ar E V r (i+1)) :
   ((symValEquiv L E V r (i+1) M).symm (Φ.comp (diffSym L φ r i))).1 f =
     ∑j:Fin r,match hf:f.1 j with
      |Sum.inr _=>(0:M)
      |Sum.inl e=>((-1:L)^af (aa f.1) j) •
           ∑v:V,φ v e•((symValEquiv L E V r i M).symm Φ).1 (aw f j (by rw [hf]; simp) v):=by
 let α:=(symValEquiv L E V r i M).symm Φ
 have hΦ:Φ=symValEquiv L E V r i M α:=((symValEquiv L E V r i M).apply_symm_apply Φ).symm
 change Φ (diffSym L φ r i (reynoldsT L E V r (i+1) (Pi.single f 1)))=_
 rw [hΦ]
 change ∑g:ar E V r i,(bP L φ r i (reynoldsT L E V r (i+1) (Pi.single f 1)).1 g)•α.1 g=_
 have en:bP L φ r i (reynoldsT L E V r (i+1) (Pi.single f 1)).1 =
     (reynoldsT L E V r i (bP L φ r i (Pi.single f 1))).1:=by
   have ll:∀(k:ℕ) (w:be L E V r k),
       (reynoldsT L E V r k w).1 =
       algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Equiv.Perm (Fin r),aB L σ w:=fun _ _=>rfl
   rw [ll,ll,map_smul,map_sum]
   congr 1
   exact Finset.sum_congr rfl fun σ _=>dZ L φ r i σ (Pi.single f 1)
 rw [en]
 have jZ:∀w:be L E V r i,
     (∑g:ar E V r i,(reynoldsT L E V r i w).1 g•α.1 g)=∑g:ar E V r i,w g•α.1 g:=by
   intro w
   have hw:w=∑h:ar E V r i,w h•Pi.single h (1:L):=by
     funext g; rw [Finset.sum_apply,Finset.sum_eq_single g]
     · simp
     · intro h _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h; exact absurd (Finset.mem_univ g) h
   conv_lhs=>rw [hw,map_sum]
   simp_rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_smul]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun h _=>?_
   simp_rw [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
   congr 1
   exact congrFun (congrArg Subtype.val ((symValEquiv L E V r i M).left_inv α)) h
 rw [jZ]
 have lk:∀g:ar E V r i,
     bP L φ r i (Pi.single (M:=fun _=>L) f (1:L)) g =
       ∑j:Fin r,match hg:g.1 j with
        |Sum.inl _=>(0:L)
        |Sum.inr v=>((-1:L)^af (aa g.1) j) *
             ∑e:E,φ v e*(Pi.single (M:=fun _=>L) f (1:L) (ac g j (by rw [hg]; simp) e)):=
   fun _=>rfl
 simp_rw [lk,Finset.sum_smul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun j _=>?_
 split
 · rename_i _ hfj
   refine Finset.sum_eq_zero fun g _=>?_
   split
   · exact zero_smul L _
   · rename_i v hg
     have h0:∑e:E,φ v e*Pi.single (M:=fun _=>L) f (1:L) (ac g j (by rw [hg]; simp) e)=0:=by
       refine Finset.sum_eq_zero fun e _=>?_
       have hne:ac g j (by rw [hg]; simp) e≠f:=fun heq=>by
         have:=congrFun (congrArg Subtype.val heq) j
         simp only [ac,Function.update_self,hfj] at this; cases this
       rw [Pi.single_eq_of_ne hne,mul_zero]
     rw [h0,mul_zero,zero_smul]
 · rename_i e₀ hfj
   rw [Finset.smul_sum]
   have dI:∀g:ar E V r i,
       (match hg:g.1 j with
        |Sum.inl _=>(0:L)
        |Sum.inr v=>((-1:L)^af (aa g.1) j) *
             ∑e:E,φ v e*Pi.single (M:=fun _=>L) f (1:L) (ac g j (by rw [hg]; simp) e))•α.1 g =
       match hg:g.1 j with
        |Sum.inl _=>(0:M)
        |Sum.inr v=>
           if g=aw f j (by rw [hfj]; simp) v then
             ((-1:L)^af (aa f.1) j)•(φ v e₀•α.1 (aw f j (by rw [hfj]; simp) v))
           else 0:=fun g=>by
     split
     · exact zero_smul L _
     · rename_i v hg
       by_cases hgf:g=aw f j (by rw [hfj]; simp) v
       · rw [if_pos hgf]
         have da:ac g j (by rw [hg]; simp) e₀=f:=by
           apply Subtype.ext; funext t
           by_cases htj:t=j
           · subst htj; simp [ac,hfj]
           · have hgt:g.1 t=(aw f j (by rw [hfj]; simp) v).1 t:=congrFun (congrArg Subtype.val hgf) t
             simp only [ac,Function.update_of_ne htj,hgt,aw]
         have hrk:af (aa g.1) j=af (aa f.1) j:=by
           rw [← da,bx]
           dsimp only [af]
           refine congrArg Finset.card ?_
           ext t; simp only [Finset.mem_filter,Finset.mem_insert]
           exact ⟨fun ⟨h1,h2⟩=>⟨Or.inr h1,h2⟩,
             fun ⟨h1,h2⟩=>⟨h1.resolve_left (fun he=>lt_irrefl j (he▸h2)),h2⟩⟩
         rw [Finset.sum_eq_single e₀]
         · rw [da,Pi.single_eq_same,mul_one,hrk,hgf,mul_smul]
         · intro e _ hne
           have hne':ac g j (by rw [hg]; simp) e≠f:=fun heq=>by
             have:=congrFun (congrArg Subtype.val heq) j
             simp only [ac,Function.update_self,hfj] at this
             exact hne (Sum.inl.inj this)
           rw [Pi.single_eq_of_ne hne',mul_zero]
         · intro h; exact absurd (Finset.mem_univ e₀) h
       · rw [if_neg hgf]
         have h0:∑e:E,φ v e*Pi.single (M:=fun _=>L) f (1:L) (ac g j (by rw [hg]; simp) e)=0:=by
           refine Finset.sum_eq_zero fun e _=>?_
           have hne:ac g j (by rw [hg]; simp) e≠f:=fun heq=>hgf (by
             apply Subtype.ext; funext t
             by_cases htj:t=j
             · subst htj; simp [aw,hg]
             · have:=congrFun (congrArg Subtype.val heq) t
               simp only [ac,Function.update_of_ne htj] at this
               simp [aw,htj,this])
           rw [Pi.single_eq_of_ne hne,mul_zero]
         rw [h0,mul_zero,zero_smul]
   simp_rw [dI]
   let upd:V->ar E V r i:=fun v=>aw f j (by rw [hfj]; simp) v
   have kp:Function.Injective upd:=fun v₁ v₂ heq=>by
     have:=congrFun (congrArg Subtype.val heq) j
     simp only [upd,aw,Function.update_self] at this
     exact Sum.inr.inj this
   have dJ:(∑g:ar E V r i,match hg:g.1 j with
      |Sum.inl _=>(0:M)
      |Sum.inr v=>
         if g=upd v then
           ((-1:L)^af (aa f.1) j)•(φ v e₀•α.1 (upd v))
         else 0) =
       ∑g∈Finset.univ.image upd,match hg:g.1 j with
        |Sum.inl _=>(0:M)
        |Sum.inr v=>
           if g=upd v then
             ((-1:L)^af (aa f.1) j)•(φ v e₀•α.1 (upd v))
           else 0:=by
     symm
     refine Finset.sum_subset (Finset.subset_univ _) fun g _ ba=>?_
     split
     · rfl
     · rename_i v hg
       rw [if_neg (fun heq=>ba (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,heq.symm⟩))]
   rw [dJ]
   symm
   refine Finset.sum_bij (fun v _=>upd v) (fun v _=>Finset.mem_image_of_mem upd (Finset.mem_univ v))
     (fun _ _ _ _ h=>kp h)
     (fun g hg=>by rcases Finset.mem_image.mp hg with ⟨v,_,rfl⟩; exact ⟨v,Finset.mem_univ _,rfl⟩)
     fun v _=>?_
   have hgj:(upd v).1 j=Sum.inr v:=by simp [upd,aw]
   split
   · rename_i _ h; rw [hgj] at h; cases h
   · rename_i v' h; rw [hgj] at h; injection h with hv; subst hv
     rw [if_pos rfl,LinearEquiv.symm_apply_apply]
abbrev HomMod (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r':ℕ) (q:ℤ):Type:=
 ∀i:Fin (r'+2),SymMod L E V (r'+1) i.1 →ₗ[L] cn L E V θ r' (q-(i.1:ℤ))
def HomModDiff {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ) (q:ℤ) :
   HomMod L E V θ r' q →ₗ[L] HomMod L E V θ r' (q+1) where
 toFun α i:=
   (aq L (by omega:(q-(i.1:ℤ))+1=(q+1)-(i.1:ℤ))).toLinearMap.comp
     ((bk L φ θ hθφ r' (q-(i.1:ℤ))).comp (α i)) -
   (aC L q) •
     (if hi:0< i.1 then
       (aq L (by omega:q-((i.1-1:ℕ):ℤ)=(q+1)-(i.1:ℤ))).toLinearMap.comp
         ((α ⟨i.1-1,by omega⟩).comp
           ((diffSym L φ (r'+1) (i.1-1)).comp (castSymMod L (by omega:i.1=(i.1-1)+1)).toLinearMap))
     else 0)
 map_add' α β:=by
   funext i; apply LinearMap.ext; intro u
   simp only [Pi.add_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
     LinearMap.smul_apply,map_add]
   split_ifs <;> simp [smul_add]; abel
 map_smul' c α:=by
   funext i; apply LinearMap.ext; intro u
   simp only [RingHom.id_apply,Pi.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
     LinearMap.smul_apply,map_smul,smul_sub]
   congr 1
   split_ifs
   · simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,smul_comm _ c]
   · simp
def df {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit φ)
   (θ:V->L) (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v) (q:ℤ) :
   HomMod L E V θ r' q →ₗ[L] HomMod L (Fin (r'+1)) Unit (fun _=>1) r' q where
 toFun α i:=
   (cr L S.pE S.pV θ (fun _=>1) hθP r' (q-(i.1:ℤ))).comp
     ((α i).comp (mapSym L S.iE S.iV (r'+1) i.1))
 map_add' _ _:=by funext i; apply LinearMap.ext; intro u; simp
 map_smul' _ _:=by funext i; apply LinearMap.ext; intro u; simp
def gE {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit φ)
   (θ:V->L) (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L)) (q:ℤ) :
   HomMod L (Fin (r'+1)) Unit (fun _=>1) r' q →ₗ[L] HomMod L E V θ r' q where
 toFun β i:=
   (cr L S.iE S.iV (fun _=>1) θ hθI r' (q-(i.1:ℤ))).comp
     ((β i).comp (mapSym L S.pE S.pV (r'+1) i.1))
 map_add' _ _:=by funext i; apply LinearMap.ext; intro u; simp
 map_smul' _ _:=by funext i; apply LinearMap.ext; intro u; simp
noncomputable def HomModH {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit φ)
   (θ:V->L) (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v') (q:ℤ) :
   HomMod L E V θ r' q →ₗ[L] HomMod L E V θ r' (q-1) where
 toFun α i:=
   (aq L (by omega:(q-(i.1:ℤ))-1=(q-1)-(i.1:ℤ))).toLinearMap.comp
     ((KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-(i.1:ℤ))).comp (α i)) +
   (aC L q) •
     (if hi:i.1+1< r'+2 then
       (aq L (by omega:q-((i.1+1:ℕ):ℤ)=(q-1)-(i.1:ℤ))).toLinearMap.comp
         ((cr L S.iE S.iV (fun _=>1) θ hθI r' (q-((i.1+1:ℕ):ℤ))).comp
           ((cr L S.pE S.pV θ (fun _=>1) hθP r' (q-((i.1+1:ℕ):ℤ))).comp
             ((α ⟨i.1+1,hi⟩).comp
               (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1))))
     else 0)
 map_add' α β:=by
   funext i; apply LinearMap.ext; intro u
   simp only [Pi.add_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,map_add]
   split_ifs <;> simp [smul_add]; abel
 map_smul' c α:=by
   funext i; apply LinearMap.ext; intro u
   simp only [RingHom.id_apply,Pi.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
     LinearMap.smul_apply,map_smul,smul_add]
   congr 1
   split_ifs
   · simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,smul_comm _ c]
   · simp
lemma cI {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v) (q:ℤ) (α:HomMod L E V θ r' q) :
   df L S θ hθP (q+1) (HomModDiff L φ θ hθφ r' q α)=0:=by
 have hK:=(bA L S θ hθφ hθL).1
 funext i; apply LinearMap.ext; intro u'
 change cr L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-(i.1:ℤ))
   (HomModDiff L φ θ hθφ r' q α i (mapSym L S.iE S.iV (r'+1) i.1 u'))=0
 change cr L S.pE S.pV θ (fun _=>1) hθP r' _
   (aq L _ (bk L φ θ hθφ r' _ _)-aC L q•_)=0
 rw [map_sub,map_smul,de,hK,map_zero,zero_sub]
 have h2:(if hi:0< i.1 then
     ((aq L (by omega:q-((i.1-1:ℕ):ℤ)=(q+1)-(i.1:ℤ))).toLinearMap.comp
       ((α ⟨i.1-1,by omega⟩).comp
         ((diffSym L φ (r'+1) (i.1-1)).comp (castSymMod L (by omega:i.1=(i.1-1)+1)).toLinearMap)))
     else 0) (mapSym L S.iE S.iV (r'+1) i.1 u')=0:=by
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     have en:diffSym L φ (r'+1) (i.1-1)
         (castSymMod L (by omega:i.1=(i.1-1)+1) (mapSym L S.iE S.iV (r'+1) i.1 u'))=0:=by
       have bt:∀(k:ℕ) (hk:k=(i.1-1)+1) (w:SymMod L (Fin (r'+1)) Unit (r'+1) k),
           diffSym L φ (r'+1) (i.1-1) (castSymMod L hk (mapSym L S.iE S.iV (r'+1) k w))=0:=by
         intro k hk w; subst hk; exact S.mapI_comm_diff (r'+1) (i.1-1) w
       exact bt i.1 (by omega) u'
     rw [en,map_zero,map_zero]
   · rfl
 rw [h2,map_zero,smul_zero,neg_zero]
def castHomMod {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {r':ℕ} {q₁ q₂:ℤ} (h:q₁=q₂) :
   HomMod L E V θ r' q₁ ≃ₗ[L] HomMod L E V θ r' q₂ where
 toFun α i:=(aq L (by omega:q₁-(i.1:ℤ)=q₂-(i.1:ℤ))).toLinearMap.comp (α i)
 invFun α i:=(aq L (by omega:q₂-(i.1:ℤ)=q₁-(i.1:ℤ))).toLinearMap.comp (α i)
 map_add' _ _:=by funext i; apply LinearMap.ext; intro u; simp
 map_smul' _ _:=by funext i; apply LinearMap.ext; intro u; simp
 left_inv α:=by funext i; apply LinearMap.ext; intro u; simp [aU,eA]
 right_inv α:=by funext i; apply LinearMap.ext; intro u; simp [aU,eA]
lemma cW {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ)
   {q₁ q₂:ℤ} (h:q₁=q₂) (α:HomMod L E V θ r' q₁) :
   HomModDiff L φ θ hθφ r' q₂ (castHomMod L h α) =
     castHomMod L (congrArg (·+1) h) (HomModDiff L φ θ hθφ r' q₁ α):=by
 subst h; funext i; apply LinearMap.ext; intro u; rfl
lemma gt {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (q:ℤ) (α:HomMod L E V θ r' q) (i:Fin (r'+2)) (u:SymMod L E V (r'+1) i.1) :
   aq L (by omega:(q-1+1)-(i.1:ℤ)=q-(i.1:ℤ))
     (HomModDiff L φ θ hθφ r' (q-1) (HomModH L S θ hθP hθI hθQV q α) i u) =
     aq L (by omega:((q-(i.1:ℤ))-1)+1=q-(i.1:ℤ))
       (bk L φ θ hθφ r' ((q-(i.1:ℤ))-1)
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-(i.1:ℤ)) (α i u))) +
     aC L q•(if hi:0< i.1 then
       aq L (by omega:(q-((i.1-1:ℕ):ℤ))-1=q-(i.1:ℤ))
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-((i.1-1:ℕ):ℤ))
           (α ⟨i.1-1,by omega⟩ (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u))))
     else 0) +
     (if hi:0< i.1 then
       ((cr L S.iE S.iV (fun _=>1) θ hθI r' (q-(i.1:ℤ))).comp
         (cr L S.pE S.pV θ (fun _=>1) hθP r' (q-(i.1:ℤ))))
         (α i (castSymMod L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u)))))
     else 0):=by
 have nM:=(bA L S θ hθφ hθL).2.1
 let QK:∀p,cn L E V θ r' p →ₗ[L] cn L E V θ r' p:=fun p=>
   (cr L S.iE S.iV (fun _=>1) θ hθI r' p).comp (cr L S.pE S.pV θ (fun _=>1) hθP r' p)
 change aq L _ (aq L _ (bk L φ θ hθφ r' _ (aq L _ (KHomotopy _ _ _ _ _ _ _ _ (α i u))+aC L q•_)) -
     aC L (q-1)•_)=_
 rw [map_sub,aU,map_add,map_add,map_smul,map_smul,map_smul,fi,aU]
 have nm:(bk L φ θ hθφ r' ((q-1)-(i.1:ℤ))
     ((show SymMod L E V (r'+1) i.1 →ₗ[L] cn L E V θ r' ((q-1)-(i.1:ℤ)) from
       if hi:i.1+1< r'+2 then
         (aq L (by omega:q-((i.1+1:ℕ):ℤ)=(q-1)-(i.1:ℤ))).toLinearMap.comp
           ((cr L S.iE S.iV (fun _=>1) θ hθI r' (q-((i.1+1:ℕ):ℤ))).comp
             ((cr L S.pE S.pV θ (fun _=>1) hθP r' (q-((i.1+1:ℕ):ℤ))).comp
               ((α ⟨i.1+1,hi⟩).comp
                 (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1))))
       else 0) u))=0:=by
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [fi,nM,map_zero]
   · exact map_zero _
 rw [nm,map_zero,smul_zero,add_zero,ei,neg_smul,sub_neg_eq_add]
 by_cases hi:0< i.1
 · rw [dif_pos hi,dif_pos hi,dif_pos hi]
   have ks:(i.1-1)+1< r'+2:=by omega
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.coe_mk,AddHom.coe_mk,
     LinearMap.add_apply,LinearMap.smul_apply,HomModH,map_add,map_smul,aU,
     smul_add,smul_smul]
   rw [dif_pos ks,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
       LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
       aU,gv,one_smul]
   rw [add_assoc]
   congr 2
   have mm:(⟨(i.1-1)+1,ks⟩:Fin (r'+2))=i:=Fin.ext (by dsimp; omega)
   have bt:∀(j:Fin (r'+2)) (hj:j=i) (w:SymMod L E V (r'+1) j.1),
       aq L (by rw [hj]:q-(j.1:ℤ)=q-(i.1:ℤ)) (QK (q-(j.1:ℤ)) (α j w)) =
       QK (q-(i.1:ℤ)) (α i (castSymMod L (congrArg Fin.val hj) w)):=by
     intro j hj w; subst hj; rfl
   exact bt ⟨(i.1-1)+1,ks⟩ mm _
 · rw [dif_neg hi,dif_neg hi,dif_neg hi]; simp
lemma gs {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (q:ℤ) (α:HomMod L E V θ r' q) (i:Fin (r'+2)) (u:SymMod L E V (r'+1) i.1) :
   aq L (by omega:((q+1)-1)-(i.1:ℤ)=q-(i.1:ℤ))
     (HomModH L S θ hθP hθI hθQV (q+1) (HomModDiff L φ θ hθφ r' q α) i u) =
     aq L (by omega:((q-(i.1:ℤ))+1)-1=q-(i.1:ℤ))
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q-(i.1:ℤ))+1)
         (bk L φ θ hθφ r' (q-(i.1:ℤ)) (α i u))) -
     aC L q•(if hi:0< i.1 then
       aq L (by omega:(q-((i.1-1:ℕ):ℤ))-1=q-(i.1:ℤ))
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-((i.1-1:ℕ):ℤ))
           (α ⟨i.1-1,by omega⟩ (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u))))
     else 0) +
     ((cr L S.iE S.iV (fun _=>1) θ hθI r' (q-(i.1:ℤ))).comp
       (cr L S.pE S.pV θ (fun _=>1) hθP r' (q-(i.1:ℤ))))
       (α i (diffSym L φ (r'+1) i.1
         (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u))):=by
 have nK:=(bA L S θ hθφ hθL).1
 let QK:∀p,cn L E V θ r' p →ₗ[L] cn L E V θ r' p:=fun p=>
   (cr L S.iE S.iV (fun _=>1) θ hθI r' p).comp (cr L S.pE S.pV θ (fun _=>1) hθP r' p)
 change aq L _ (aq L _ (KHomotopy _ _ _ _ _ _ _ _ (HomModDiff _ _ _ _ _ _ α i u)) +
     aC L (q+1)•_)=_
 rw [map_add,aU,map_smul]
 have hA:aq L (by omega:(((q+1)-(i.1:ℤ))-1)=q-(i.1:ℤ))
     (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q+1)-(i.1:ℤ))
       (HomModDiff L φ θ hθφ r' q α i u)) =
     aq L (by omega:((q-(i.1:ℤ))+1)-1=q-(i.1:ℤ))
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q-(i.1:ℤ))+1)
         (bk L φ θ hθφ r' (q-(i.1:ℤ)) (α i u))) -
     aC L q•(if hi:0< i.1 then
       aq L (by omega:(q-((i.1-1:ℕ):ℤ))-1=q-(i.1:ℤ))
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-((i.1-1:ℕ):ℤ))
           (α ⟨i.1-1,by omega⟩ (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u))))
     else 0):=by
   change aq L _ (KHomotopy _ _ _ _ _ _ _ _ (aq L _ (bk _ _ _ _ _ _ (α i u))-aC L q•_))=_
   rw [map_sub,map_sub,dR,aU,map_smul,map_smul]
   congr 1; congr 1
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [dR,aU]
   · simp
 have hB:aC L (q+1)•aq L (by omega:((q+1)-1)-(i.1:ℤ)=q-(i.1:ℤ))
     ((show SymMod L E V (r'+1) i.1 →ₗ[L] cn L E V θ r' ((q+1)-1-(i.1:ℤ)) from
       if hi:i.1+1< r'+2 then
         (aq L (by omega:(q+1)-((i.1+1:ℕ):ℤ)=((q+1)-1)-(i.1:ℤ))).toLinearMap.comp
           ((cr L S.iE S.iV (fun _=>1) θ hθI r' ((q+1)-((i.1+1:ℕ):ℤ))).comp
             ((cr L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-((i.1+1:ℕ):ℤ))).comp
               ((HomModDiff L φ θ hθφ r' q α ⟨i.1+1,hi⟩).comp
                 (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1))))
       else 0) u) =
     QK (q-(i.1:ℤ)) (α i (diffSym L φ (r'+1) i.1
       (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u))):=by
   by_cases hi:i.1+1< r'+2
   · rw [dif_pos hi]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,aU]
     have fw:0< i.1+1:=Nat.succ_pos _
     let hu:=homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u
     have hHD:HomModDiff L φ θ hθφ r' q α ⟨i.1+1,hi⟩ hu =
         aq L (by omega:(q-((i.1+1:ℕ):ℤ))+1=(q+1)-((i.1+1:ℕ):ℤ))
           (bk L φ θ hθφ r' (q-((i.1+1:ℕ):ℤ)) (α ⟨i.1+1,hi⟩ hu)) -
         aC L q •
           aq L (by omega:q-(i.1:ℤ)=(q+1)-((i.1+1:ℕ):ℤ))
             (α i (diffSym L φ (r'+1) i.1 hu)):=by
       dsimp only [HomModDiff,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,
         LinearMap.comp_apply,LinearMap.smul_apply,LinearEquiv.coe_toLinearMap]
       rw [dif_pos fw]; rfl
     have ox:cr L S.iE S.iV (fun _=>1) θ hθI r' ((q+1)-((i.1+1:ℕ):ℤ))
         (cr L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-((i.1+1:ℕ):ℤ))
           (aq L (by omega:(q-((i.1+1:ℕ):ℤ))+1=(q+1)-((i.1+1:ℕ):ℤ))
             (bk L φ θ hθφ r' (q-((i.1+1:ℕ):ℤ)) (α ⟨i.1+1,hi⟩ hu))))=0:=by
       rw [de,nK,map_zero,map_zero]
     change aC L (q+1)•aq L (by omega:(q+1)-((i.1+1:ℕ):ℤ)=q-(i.1:ℤ))
         (cr L S.iE S.iV (fun _=>1) θ hθI r' ((q+1)-((i.1+1:ℕ):ℤ))
           (cr L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-((i.1+1:ℕ):ℤ))
             (HomModDiff L φ θ hθφ r' q α ⟨i.1+1,hi⟩ hu)))=_
     rw [hHD,map_sub,map_sub,ox,zero_sub,map_smul,map_smul,map_neg,map_smul,
         smul_neg,smul_smul,el,neg_mul,gv,neg_smul,one_smul,neg_neg]
     dsimp only [QK]; rw [LinearMap.comp_apply,de,de,aU,eA]
   · rw [dif_neg hi,LinearMap.zero_apply,map_zero,smul_zero]
     have kr:homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u=0:=by
       apply Subtype.ext; funext f
       have hle:(aa f.1).card≤Fintype.card (Fin (r'+1)):=Finset.card_le_univ _
       rw [Fintype.card_fin,f.2] at hle; omega
     rw [kr,map_zero,map_zero,map_zero]
 rw [hA,hB]
lemma jE {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (q:ℤ) (α:HomMod L E V θ r' q) :
   castHomMod L (sub_add_cancel q 1)
     (HomModDiff L φ θ hθφ r' (q-1) (HomModH L S θ hθP hθI hθQV q α)) +
   castHomMod L (add_sub_cancel_right q 1)
     (HomModH L S θ hθP hθI hθQV (q+1) (HomModDiff L φ θ hθφ r' q α)) =
   α-gE L S θ hθI q (df L S θ hθP q α):=by
 have nL:=(bA L S θ hθφ hθL).2.2
 let QK:∀p,cn L E V θ r' p →ₗ[L] cn L E V θ r' p:=fun p=>
   (cr L S.iE S.iV (fun _=>1) θ hθI r' p).comp (cr L S.pE S.pV θ (fun _=>1) hθP r' p)
 funext i; apply LinearMap.ext; intro u
 have hL1:=gt L S θ hθφ hθL hθP hθI hθQV q α i u
 have hL2:=gs L S θ hθφ hθL hθP hθI hθQV q α i u
 change aq L (by omega:(q-1+1)-(i.1:ℤ)=q-(i.1:ℤ))
     (HomModDiff L φ θ hθφ r' (q-1) (HomModH L S θ hθP hθI hθQV q α) i u) +
     aq L (by omega:((q+1)-1)-(i.1:ℤ)=q-(i.1:ℤ))
       (HomModH L S θ hθP hθI hθQV (q+1) (HomModDiff L φ θ hθφ r' q α) i u) =
     α i u-QK (q-(i.1:ℤ)) (α i (mapSym L S.iE S.iV (r'+1) i.1 (mapSym L S.pE S.pV (r'+1) i.1 u)))
 rw [hL1,hL2]
 have lA:(if hi:0< i.1 then
       QK (q-(i.1:ℤ)) (α i (castSymMod L (by omega:(i.1-1)+1=i.1)
         (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
           (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u)))))
     else 0) +
     QK (q-(i.1:ℤ)) (α i (diffSym L φ (r'+1) i.1
       (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u))) =
     QK (q-(i.1:ℤ)) (α i u) -
       QK (q-(i.1:ℤ)) (α i (mapSym L S.iE S.iV (r'+1) i.1 (mapSym L S.pE S.pV (r'+1) i.1 u))):=by
   have it:(if hi:0< i.1 then
         castSymMod L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u)))
       else 0) +
       diffSym L φ (r'+1) i.1 (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u) =
       u-mapSym L S.iE S.iV (r'+1) i.1 (mapSym L S.pE S.pV (r'+1) i.1 u):=by
     have bt:∀(k:ℕ) (w:SymMod L E V (r'+1) k),
         (if hi:0< k then
           castSymMod L (by omega:(k-1)+1=k)
             (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (k-1)
               (diffSym L φ (r'+1) (k-1) (castSymMod L (by omega) w)))
         else 0) +
         diffSym L φ (r'+1) k (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k w) =
         w-mapSym L S.iE S.iV (r'+1) k (mapSym L S.pE S.pV (r'+1) k w):=by
       intro k w
       have hSh:=fC L S (r'+1) k w
       cases k with
      |zero=>
         rw [dif_neg (Nat.lt_irrefl 0),zero_add]
         exact (add_zero _).symm.trans hSh
      |succ k'=>exact (add_comm _ _).trans hSh
     exact bt i.1 u
   have kJ:(if hi:0< i.1 then
         QK (q-(i.1:ℤ)) (α i (castSymMod L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u)))))
       else 0) =
       QK (q-(i.1:ℤ)) (α i (if hi:0< i.1 then
         castSymMod L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) u)))
       else 0)):=by
     split_ifs <;> simp
   rw [kJ,← map_add,← map_add,it,map_sub,map_sub]
 have lB:aq L (sub_add_cancel (q-(i.1:ℤ)) 1)
       (bk L φ θ hθφ r' ((q-(i.1:ℤ))-1)
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-(i.1:ℤ)) (α i u))) +
     aq L (add_sub_cancel_right (q-(i.1:ℤ)) 1)
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q-(i.1:ℤ))+1)
         (bk L φ θ hθφ r' (q-(i.1:ℤ)) (α i u))) =
     α i u-QK (q-(i.1:ℤ)) (α i u):=
   nL (q-(i.1:ℤ)) (α i u)
 have hab:∀a b c d e:cn L E V θ r' (q-(i.1:ℤ)),
     (a+b+c)+(d-b+e)=(a+d)+(c+e):=fun _ _ _ _ _=>by abel
 rw [hab,lB,lA]; abel
end SymValAndHomMod
section PhiMapsAndSplitBijectivity
variable (L:Type) [CommRing L] [Algebra ℂ L]
def phiW_Mod {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (r' j:ℕ) (hj:j≤r'+1) (η:SymMod L E V (r'+1) (r'+1)) :
   SymMod L E V (r'+1) (r'+1-j) →ₗ[L] HomMod L E V θ r' (-(j:ℤ)) where
 toFun w i:=
   if hi:i.1=r'+1-j then
     let ηK:dS L E V θ r' (r'+1):=
       ⟨η,by
         rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
         have hle:(aa g.1).card≤Fintype.card (Fin r'):=Finset.card_le_univ _
         rw [Fintype.card_fin,g.2] at hle; omega⟩
     (ak L θ r' (r'+1) (by omega) (by omega)).symm.toLinearMap.comp
       (show SymMod L E V (r'+1) i.1 →ₗ[L] dS L E V θ r' (r'+1) from
         { toFun:=fun v=>(bc L j*bd L w.1 (castSymMod L hi v).1)•ηK
           map_add':=fun v₁ v₂=>by
             rw [map_add]; change (bc L j*bd L w.1 (_+_))•ηK=_
             rw [fd,mul_add,add_smul]
           map_smul':=fun c v=>by
             rw [RingHom.id_apply,map_smul]; change (bc L j*bd L w.1 (c•_))•ηK=_
             rw [dq,mul_left_comm,mul_smul] })
   else 0
 map_add' w₁ w₂:=by
   funext i; apply LinearMap.ext; intro v
   dsimp only [Pi.add_apply,LinearMap.add_apply]
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_toLinearMap,
      ←map_add]
     congr 1
     apply Subtype.ext
     change (bc L j*bd L (w₁.1+w₂.1) (castSymMod L hi v).1)•η =
       (bc L j*bd L w₁.1 (castSymMod L hi v).1)•η +
       (bc L j*bd L w₂.1 (castSymMod L hi v).1)•η
     rw [fr,mul_add,add_smul]
   · simp
 map_smul' c w:=by
   funext i; apply LinearMap.ext; intro v
   dsimp only [RingHom.id_apply,Pi.smul_apply,LinearMap.smul_apply]
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
       LinearEquiv.coe_toLinearMap,← map_smul]
     congr 1
     apply Subtype.ext
     change (bc L j*bd L (c•w.1) (castSymMod L hi v).1)•η =
       c•(bc L j*bd L w.1 (castSymMod L hi v).1)•η
     rw [dO,mul_left_comm,mul_smul]
   · simp
lemma HomModDiff_phiW_Mod {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0)
   (r' j':ℕ) (hj:j'+1≤r'+1)
   (η:SymMod L E V (r'+1) (r'+1)) (hη0:diffSym L φ (r'+1) r' η=0)
   (w:SymMod L E V (r'+1) (r'+1-(j'+1))) :
   HomModDiff L φ θ hθφ r' (-((j'+1:ℕ):ℤ)) (phiW_Mod L θ r' (j'+1) hj η w) =
     (fun i=>(aq L (by omega:-(j':ℤ)-(i.1:ℤ)=(-((j'+1:ℕ):ℤ)+1)-(i.1:ℤ))).toLinearMap.comp
       (phiW_Mod L θ r' j' (by omega) η
         (castSymMod L (by omega:(r'+1-(j'+1))+1=r'+1-j')
           (diffSymDual L φ (r'+1) (r'+1-(j'+1)) w)) i)):=by
 funext i; apply LinearMap.ext; intro v
 have hT1:bk L φ θ hθφ r' (-((j'+1:ℕ):ℤ)-(i.1:ℤ))
     (phiW_Mod L θ r' (j'+1) hj η w i v)=0:=by
   by_cases hi:i.1=r'+1-(j'+1)
   · apply (ak L θ r' r' (by omega) (by omega)).injective
     rw [map_zero,bn L φ θ hθφ r' r' (by omega) (by omega)]
     simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hi,LinearMap.comp_apply,
       LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,map_smul]
     have hηK:η∈dS L E V θ r' (r'+1):=by
       rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
       have hle:(aa g.1).card≤Fintype.card (Fin r'):=Finset.card_le_univ _
       rw [Fintype.card_fin,g.2] at hle; omega
     have hd0:ik L φ θ hθφ r' r' ⟨η,hηK⟩=0:=Subtype.ext hη0
     rw [hd0,smul_zero]
   · simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hi,LinearMap.zero_apply,map_zero]
 change aq L _ (bk L φ θ hθφ r' _ (phiW_Mod L θ r' (j'+1) hj η w i v)) -
     aC L (-((j'+1:ℕ):ℤ))•_=_
 rw [hT1,map_zero,zero_sub]
 by_cases hi:i.1=r'+1-j'
 · have fw:0< i.1:=by omega
   have jw:i.1-1=r'+1-(j'+1):=by omega
   apply (ak L θ r' (r'+1) (by omega) (by omega)).injective
   rw [map_neg,map_smul,dif_pos fw]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
   rw [bi L θ r' (r'+1) (by omega) (by omega) (by omega) (by omega) (by omega),
       bi L θ r' (r'+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
   simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,dif_pos jw,dif_pos hi,
     LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
   rw [← neg_one_smul L,smul_smul,smul_smul,neg_one_mul,← mul_assoc,neg_mul,eb]
   congr 1; congr 1
   have kO:bd L w.1 (castSymMod L jw (diffSym L φ (r'+1) (i.1-1) (castSymMod L (by omega) v))).1 =
       bd L (castSymMod L (by omega:(r'+1-(j'+1))+1=r'+1-j')
         (diffSymDual L φ (r'+1) (r'+1-(j'+1)) w)).1 (castSymMod L hi v).1:=by
     have bt:∀(k m:ℕ) (hk1:k=r'+1-(j'+1)) (hk2:k+1=m)
         (hm:(r'+1-(j'+1))+1=m) (u:SymMod L E V (r'+1) (k+1)),
         bd L w.1 (castSymMod L hk1 (diffSym L φ (r'+1) k u)).1 =
         bd L (castSymMod L hm
           (diffSymDual L φ (r'+1) (r'+1-(j'+1)) w)).1 (castSymMod L hk2 u).1:=by
       intro k m hk1 hk2 hm u; subst hk1; subst hk2
       simp only [castSymMod,LinearEquiv.refl_apply]
       rw [cG]
       change bd L (bP L φ (r'+1) (r'+1-(j'+1)) u.1) w.1 =
         bd L (dc L φ (r'+1) (r'+1-(j'+1)) w.1) u.1
       rw [cQ,cG]
     have h:=bt (i.1-1) (r'+1-j') jw (by omega) (by omega) (castSymMod L (by omega:i.1=(i.1-1)+1) v)
     have iF:castSymMod L (by omega:(i.1-1)+1=r'+1-j')
         (castSymMod L (by omega:i.1=(i.1-1)+1) v)=castSymMod L hi v:=by
       apply Subtype.ext; funext f; rw [cm,cm,cm]
     rwa [iF] at h
   exact kO
 · simp only [LinearMap.comp_apply,phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hi,
     LinearMap.zero_apply,map_zero]
   by_cases fw:0< i.1
   · rw [dif_pos fw]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [dif_neg (by omega),LinearMap.zero_apply,map_zero,smul_zero,neg_zero]
   · rw [dif_neg fw]; simp
lemma HomModDiff_phiW_Mod_zero {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0)
   (r':ℕ) (η:SymMod L E V (r'+1) (r'+1)) (hη0:diffSym L φ (r'+1) r' η=0)
   (w:SymMod L E V (r'+1) (r'+1-0)) :
   HomModDiff L φ θ hθφ r' 0 (phiW_Mod L θ r' 0 (Nat.zero_le _) η w)=0:=by
 funext i; apply LinearMap.ext; intro v
 have hT1:bk L φ θ hθφ r' (-((0:ℕ):ℤ)-(i.1:ℤ))
     (phiW_Mod L θ r' 0 (Nat.zero_le _) η w i v)=0:=by
   by_cases hi:i.1=r'+1-0
   · apply (ak L θ r' r' (by omega) (by omega)).injective
     rw [map_zero,bn L φ θ hθφ r' r' (by omega) (by omega)]
     simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hi,LinearMap.comp_apply,
       LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,map_smul]
     have hηK:η∈dS L E V θ r' (r'+1):=by
       rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
       have hle:(aa g.1).card≤Fintype.card (Fin r'):=Finset.card_le_univ _
       rw [Fintype.card_fin,g.2] at hle; omega
     have hd0:ik L φ θ hθφ r' r' ⟨η,hηK⟩=0:=Subtype.ext hη0
     rw [hd0,smul_zero]
   · simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hi,LinearMap.zero_apply,map_zero]
 change aq L _ (bk L φ θ hθφ r' _ (phiW_Mod L θ r' 0 (Nat.zero_le _) η w i v)) -
     aC L 0•_=0
 rw [hT1,map_zero,zero_sub]
 by_cases fw:0< i.1
 · rw [dif_pos fw]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,phiW_Mod,LinearMap.coe_mk,
     AddHom.coe_mk]
   rw [dif_neg (by omega),LinearMap.zero_apply,map_zero,smul_zero,neg_zero]
 · rw [dif_neg fw]; simp
noncomputable def splitHomEquiv (r' j:ℕ) (hj:j≤r'+1) :
   HomMod L (Fin (r'+1)) Unit (fun _=>1) r' (-(j:ℤ)) ≃ₗ[L]
     Module.Dual L (SymMod L (Fin (r'+1)) Unit (r'+1) (r'+1-j)) where
 toFun β:=
   (KMod_split_topEquiv L r').toLinearMap.comp
     ((ak L (fun _=>1) r' (r'+1) (by dsimp; omega) (by dsimp; omega)).toLinearMap.comp
       (β ⟨r'+1-j,by omega⟩))
 invFun α i:=
   if hi:i.1=r'+1-j then
     (ak L (fun _=>1) r' (r'+1) (by omega) (by omega)).symm.toLinearMap.comp
       ((KMod_split_topEquiv L r').symm.toLinearMap.comp
         (α.comp (castSymMod L hi).toLinearMap))
   else 0
 map_add' _ _:=LinearMap.ext fun _=>by simp
 map_smul' _ _:=LinearMap.ext fun _=>by simp
 left_inv β:=by
   funext i; apply LinearMap.ext; intro v
   dsimp only
   by_cases hi:i.1=r'+1-j
   · rw [dif_pos hi]
     have mm:(⟨r'+1-j,by omega⟩:Fin (r'+2))=i:=Fin.ext hi.symm
     have bt:∀(m:Fin (r'+2)) (hm:m=i) (hm':m.1=r'+1-j),
         (ak L (fun _=>1) r' (r'+1) (by omega) (by omega)).symm
           ((KMod_split_topEquiv L r').symm
             ((KMod_split_topEquiv L r')
               ((ak L (fun _=>1) r' (r'+1) (by omega) (by omega))
                 (β m (castSymMod L (congrArg Fin.val hm.symm) v)))))=β i v:=by
       intro m hm hm'; subst hm; simp [castSymMod]
     exact bt ⟨r'+1-j,by omega⟩ mm rfl
   · rw [dif_neg hi,LinearMap.zero_apply]
     exact (cH L r' (by omega)).elim _ _
 right_inv α:=by
   apply LinearMap.ext; intro v
   change (KMod_split_topEquiv L r')
     ((ak L (fun _=>1) r' (r'+1) (by dsimp; omega) (by dsimp; omega))
       ((if hi:(r'+1-j:ℕ)=r'+1-j then
         (ak L (fun _=>1) r' (r'+1) (by dsimp; omega) (by dsimp; omega)).symm.toLinearMap.comp
           ((KMod_split_topEquiv L r').symm.toLinearMap.comp
             (α.comp (castSymMod L hi).toLinearMap))
       else 0) v))=α v
   rw [dif_pos rfl]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
   rfl
lemma eV (r' j:ℕ) (hj:j≤r'+1)
   (η':SymMod L (Fin (r'+1)) Unit (r'+1) (r'+1))
   (hunit:IsUnit (η'.1 (topIdx (r'+1)))) :
   Function.Bijective (phiW_Mod L (E:=Fin (r'+1)) (V:=Unit) (fun _=>1) r' j hj η'):=by
 let c:L:=bc L j*η'.1 (topIdx (r'+1))
 have hc:IsUnit c:=(gJ L j).mul hunit
 have dW:∀w:SymMod L (Fin (r'+1)) Unit (r'+1) (r'+1-j),
     splitHomEquiv L r' j hj (phiW_Mod L (fun _=>1) r' j hj η' w) =
       c•symDualEquiv L (Fin (r'+1)) Unit (r'+1) (r'+1-j) w:=fun w=>by
   apply LinearMap.ext; intro v
   simp only [splitHomEquiv,phiW_Mod,LinearEquiv.coe_mk,LinearMap.comp_apply,
     LinearEquiv.coe_toLinearMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
     smul_eq_mul,symDualEquiv,KMod_split_topEquiv,dite_true,LinearEquiv.apply_symm_apply]
   change (bc L j*bd L w.1 (castSymMod L rfl v).1)*η'.1 (topIdx (r'+1)) =
     (bc L j*η'.1 (topIdx (r'+1)))*bd L w.1 v.1
   change (bc L j*bd L w.1 v.1)*η'.1 (topIdx (r'+1))=_
   ring
 obtain ⟨u,hu⟩:=hc
 have kl:Function.Bijective (fun w=>splitHomEquiv L r' j hj (phiW_Mod L (fun _=>1) r' j hj η' w)):=by
   refine Function.bijective_iff_has_inverse.mpr
     ⟨fun α=>(symDualEquiv L (Fin (r'+1)) Unit (r'+1) (r'+1-j)).symm (((u⁻¹:Lˣ):L)•α),
      fun w=>by
       dsimp only
       rw [dW,← hu,smul_smul,Units.inv_mul,one_smul,LinearEquiv.symm_apply_apply],
      fun α=>by
       dsimp only
       rw [dW,LinearEquiv.apply_symm_apply,← hu,smul_smul,Units.mul_inv,one_smul]⟩
 exact ((Function.Bijective.of_comp_iff' (splitHomEquiv L r' j hj).bijective _).mp kl)
lemma eO {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r' j:ℕ} (hj:j≤r'+1)
   (S:SplitModelData L E V (Fin (r'+1)) Unit φ)
   (θ:V->L) (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (η:SymMod L E V (r'+1) (r'+1)) (w:SymMod L E V (r'+1) (r'+1-j)) :
   df L S θ hθP (-(j:ℤ)) (phiW_Mod L θ r' j hj η w) =
     phiW_Mod L (fun _=>1) r' j hj (mapSym L S.pE S.pV (r'+1) (r'+1) η)
       ((symDualEquiv L (Fin (r'+1)) Unit (r'+1) (r'+1-j)).symm
         ((mapSym L S.iE S.iV (r'+1) (r'+1-j)).dualMap
           (symDualEquiv L E V (r'+1) (r'+1-j) w))):=by
 funext i; apply LinearMap.ext; intro v'
 by_cases hi:i.1=r'+1-j
 · apply (ak L (fun _=>1) r' (r'+1) (by omega) (by omega)).injective
   simp only [df,phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,
     LinearEquiv.coe_toLinearMap,dif_pos hi]
   rw [co L S.pE S.pV θ (fun _=>1) hθP r' (r'+1) (by omega) (by omega),
       LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,map_smul]
   congr 1
   have kO:bd L w.1 (castSymMod L hi (mapSym L S.iE S.iV (r'+1) i.1 v')).1 =
       bd L ((symDualEquiv L (Fin (r'+1)) Unit (r'+1) (r'+1-j)).symm
         ((mapSym L S.iE S.iV (r'+1) (r'+1-j)).dualMap
           (symDualEquiv L E V (r'+1) (r'+1-j) w))).1 (castSymMod L hi v').1:=by
     have mw:=LinearMap.congr_fun
       ((symDualEquiv L (Fin (r'+1)) Unit (r'+1) (r'+1-j)).apply_symm_apply
         ((mapSym L S.iE S.iV (r'+1) (r'+1-j)).dualMap
           (symDualEquiv L E V (r'+1) (r'+1-j) w))) (castSymMod L hi v')
     have kj:castSymMod L hi (mapSym L S.iE S.iV (r'+1) i.1 v') =
         mapSym L S.iE S.iV (r'+1) (r'+1-j) (castSymMod L hi v'):=by
       have bt:∀(k:ℕ) (hk:k=r'+1-j) (u:SymMod L (Fin (r'+1)) Unit (r'+1) k),
           castSymMod L hk (mapSym L S.iE S.iV (r'+1) k u) =
           mapSym L S.iE S.iV (r'+1) (r'+1-j) (castSymMod L hk u):=by
         intro k hk u; subst hk; rfl
       exact bt i.1 hi v'
     rw [kj]
     exact mw.symm
   rw [kO]
 · simp only [df,phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,
     dif_neg hi,LinearMap.zero_apply,map_zero]
end PhiMapsAndSplitBijectivity
section AffineQisTheorems
lemma eH (L:Type) [CommRing L] [Algebra ℂ L]
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (p:ℤ) (y:HomMod L E V θ r' (p+1)) :
   HomModDiff L φ θ hθφ r' p (castHomMod L (by omega:(p+1)-1=p) (HomModH L S θ hθP hθI hθQV (p+1) y)) +
   castHomMod L (by omega:(p+1+1)-1=p+1)
     (HomModH L S θ hθP hθI hθQV (p+1+1) (HomModDiff L φ θ hθφ r' (p+1) y)) =
   y-gE L S θ hθI (p+1) (df L S θ hθP (p+1) y):=by
 rw [cW]
 exact jE L S θ hθφ hθL hθP hθI hθQV (p+1) y
lemma HomMod_split_exact_below (L:Type) [CommRing L] [Algebra ℂ L]
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (p:ℤ) (hp:p+1< -((r'+1:ℕ):ℤ)) :
   gr
     (0:PUnit →ₗ[L] PUnit) (0:PUnit →ₗ[L] PUnit)
     (HomModDiff L φ θ hθφ r' p) (HomModDiff L φ θ hθφ r' (p+1))
     (0:PUnit →ₗ[L] HomMod L E V θ r' (p+1)):=by
 have hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v:=fun v=>by simp [hθL]
 have hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L):=fun _=>by
   have:=congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply,hθL] using this
 have hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v':=fun v'=>by
   calc ∑v,θ v*(S.iV*S.pV) v v'
      =∑v,(θ v*S.iV v ())*θ v':=
         Finset.sum_congr rfl fun v _=>by simp [Matrix.mul_apply,hθL]; ring
     _=(∑v,θ v*S.iV v ())*θ v':=(Finset.sum_mul _ _ _).symm
     _=θ v':=by rw [hθI (),one_mul]
 have mS':Subsingleton (HomMod L (Fin (r'+1)) Unit (fun _=>1) r' (p+1)):=
   ⟨fun α β=>funext fun i=>LinearMap.ext fun u=>
     (cH L r' (by omega)).elim _ _⟩
 exact cd
   (f'₁:=(0:PUnit →ₗ[L] HomMod L (Fin (r'+1)) Unit (fun _=>1) r' (p+1)))
   LinearMap.id LinearMap.id 0 0
   (df L S θ hθP (p+1))
   (gE L S θ hθI (p+1))
   ((castHomMod L (by omega:(p+1)-1=p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1)))
   ((castHomMod L (by omega:(p+1+1)-1=p+1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1+1)))
   (fun _=>rfl) (fun _=>rfl) (fun _=>Subsingleton.elim _ _)
   (fun w=>cI L S θ hθφ hθL hθP p w)
   (fun y=>eH L S θ hθφ hθL hθP hθI hθQV p y)
   (fun _ _=>map_zero _) (fun _=>map_zero _)
   ⟨fun _ _ _=>Subsingleton.elim _ _,fun y=>⟨0,mS'.elim _ _⟩⟩
lemma phiW_split_qis (L:Type) [CommRing L] [Algebra ℂ L]
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V->E->L} {r':ℕ} (S:SplitModelData L E V (Fin (r'+1)) Unit (Matrix.of φ))
   (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (p:ℤ) (j':ℕ) (hp:p+1=-((j'+1:ℕ):ℤ)) (hj:j'+1≤r'+1)
   (ηL:SymMod L E V (r'+1) (r'+1)) (hη0:diffSym L φ (r'+1) r' ηL=0)
   (hunit_η:IsUnit ((mapSym L S.pE S.pV (r'+1) (r'+1) ηL).1 (topIdx (r'+1)))) :
   gr
     (if h:j'+1< r'+1 then
       (castSymMod L (by omega:(r'+1-(j'+2))+1=r'+1-(j'+1))).toLinearMap.comp
         (diffSymDual L φ (r'+1) (r'+1-(j'+2)))
     else 0)
     ((castSymMod L (by omega:(r'+1-(j'+1))+1=r'+1-j')).toLinearMap.comp
       (diffSymDual L φ (r'+1) (r'+1-(j'+1))))
     (HomModDiff L φ θ hθφ r' p)
     (HomModDiff L φ θ hθφ r' (p+1))
     ((castHomMod L hp.symm).toLinearMap.comp (phiW_Mod L θ r' (j'+1) hj ηL)):=by
 have hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v:=fun v=>by simp [hθL]
 have hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L):=fun _=>by
   have:=congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply,hθL] using this
 have hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v':=fun v'=>by
   calc ∑v,θ v*(S.iV*S.pV) v v'
      =∑v,(θ v*S.iV v ())*θ v':=
         Finset.sum_congr rfl fun v _=>by simp [Matrix.mul_apply,hθL]; ring
     _=(∑v,θ v*S.iV v ())*θ v':=(Finset.sum_mul _ _ _).symm
     _=θ v':=by rw [hθI (),one_mul]
 let i0:ℕ:=r'+1-(j'+2)
 let i1:ℕ:=r'+1-(j'+1)
 let i2:ℕ:=r'+1-j'
 have hi2:i1+1=i2:=by omega
 let eW:=fun m=>symDualEquiv L E V (r'+1) m
 let eW':=fun m=>symDualEquiv L (Fin (r'+1)) Unit (r'+1) m
 let pW:SymMod L E V (r'+1) i1 →ₗ[L] SymMod L (Fin (r'+1)) Unit (r'+1) i1:=
   (eW' i1).symm.toLinearMap.comp ((mapSym L S.iE S.iV (r'+1) i1).dualMap.comp (eW i1).toLinearMap)
 let iW:SymMod L (Fin (r'+1)) Unit (r'+1) i1 →ₗ[L] SymMod L E V (r'+1) i1:=
   (eW i1).symm.toLinearMap.comp ((mapSym L S.pE S.pV (r'+1) i1).dualMap.comp (eW' i1).toLinearMap)
 let hW1:SymMod L E V (r'+1) i1 →ₗ[L] SymMod L E V (r'+1) i0:=
   if h:j'+1< r'+1 then
     (eW i0).symm.toLinearMap.comp
       ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i0).dualMap.comp
         ((eW (i0+1)).toLinearMap.comp (castSymMod L (by omega:i1=i0+1)).toLinearMap))
   else 0
 let hW2:SymMod L E V (r'+1) i2 →ₗ[L] SymMod L E V (r'+1) i1:=
   (eW i1).symm.toLinearMap.comp
     ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i1).dualMap.comp
       ((eW (i1+1)).toLinearMap.comp (castSymMod L hi2.symm).toLinearMap))
 refine cd
   (f'₁:=(castHomMod L hp.symm).toLinearMap.comp
     (phiW_Mod L (fun _=>1) r' (j'+1) hj (mapSym L S.pE S.pV (r'+1) (r'+1) ηL)))
   pW iW hW1 hW2
   (df L S θ hθP (p+1))
   (gE L S θ hθI (p+1))
   ((castHomMod L (by omega:(p+1)-1=p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1)))
   ((castHomMod L (by omega:(p+1+1)-1=p+1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1+1)))
   ?_ ?_ ?_
   (fun w=>cI L S θ hθφ hθL hθP p w)
   (fun y=>eH L S θ hθφ hθL hθP hθI hθQV p y)
   ?_ ?_
   ((castHomMod L hp.symm).bijective.comp (eV L r' (j'+1) hj _ hunit_η))
 · intro x'
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,iW]
   apply (castSymMod L hi2).symm.injective
   rw [map_zero,LinearEquiv.symm_apply_apply]
   apply (eW (i1+1)).injective
   rw [map_zero,bH,LinearEquiv.apply_symm_apply]
   apply LinearMap.ext; intro u
   change (eW' i1 x') (mapSym L S.pE S.pV (r'+1) i1 (diffSym L φ (r'+1) i1 u))=0
   rw [eP L S,map_zero]
 · intro x'
   simp only [pW,iW,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
   apply (eW' i1).injective; rw [LinearEquiv.apply_symm_apply]
   apply LinearMap.ext; intro u'
   change (eW' i1 x') (mapSym L S.pE S.pV (r'+1) i1 (mapSym L S.iE S.iV (r'+1) i1 u'))=_
   rw [S.mapP_comp_mapI]
 · intro x
   apply (eW i1).injective
   rw [map_add,map_sub]
   have h2:eW i1 (hW2 ((castSymMod L hi2).toLinearMap.comp (diffSymDual L φ (r'+1) i1) x)) =
       (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i1).dualMap
         ((diffSym L φ (r'+1) i1).dualMap (eW i1 x)):=by
     simp only [hW2,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
     have kS:castSymMod L hi2.symm (castSymMod L hi2 (diffSymDual L φ (r'+1) i1 x)) =
         diffSymDual L φ (r'+1) i1 x:=by
       apply Subtype.ext; funext f; rw [cm,cm]
     rw [kS,bH]
   have hpi:eW i1 (iW (pW x)) =
       (mapSym L S.pE S.pV (r'+1) i1).dualMap ((mapSym L S.iE S.iV (r'+1) i1).dualMap (eW i1 x)):=by
     simp only [iW,pW,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
   rw [h2,hpi]
   have bt:∀(k:ℕ) (hk:k=i1) (z:SymMod L E V (r'+1) k),
       eW k ((if h:j'+1< r'+1 then
         (castSymMod L (by omega:i0+1=k)).toLinearMap.comp (diffSymDual L φ (r'+1) i0)
       else 0) ((if h:j'+1< r'+1 then
         (eW i0).symm.toLinearMap.comp
           ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i0).dualMap.comp
             ((eW (i0+1)).toLinearMap.comp (castSymMod L (by omega:k=i0+1)).toLinearMap))
       else 0) z)) +
       (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k).dualMap ((diffSym L φ (r'+1) k).dualMap (eW k z)) =
       eW k z-(mapSym L S.pE S.pV (r'+1) k).dualMap ((mapSym L S.iE S.iV (r'+1) k).dualMap (eW k z)):=by
     intro k hk z
     have hdh:=eu L S (r'+1) k (eW k z)
     cases k with
    |zero=>
       have ba:¬(j'+1< r'+1):=by omega
       rw [dif_neg ba]; simpa [add_comm] using hdh
    |succ k'=>
       have hlt:j'+1< r'+1:=by omega
       have oj:i0=k':=by omega
       rw [dif_pos hlt,dif_pos hlt]
       have kt:∀(m:ℕ) (hm:m=k'),
           eW (k'+1) ((castSymMod L (by rw [hm])).toLinearMap
             (diffSymDual L φ (r'+1) m
               ((eW m).symm ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) m).dualMap
                 (eW (m+1) ((castSymMod L (by rw [hm])).toLinearMap z)))))) =
           (diffSym L φ (r'+1) k').dualMap
             ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k').dualMap (eW (k'+1) z)):=by
         intro m hm; subst hm
         dsimp only [eW,castSymMod,LinearEquiv.refl_toLinearMap,LinearMap.id_apply]
         rw [bH,LinearEquiv.apply_symm_apply]
       change eW (k'+1) ((castSymMod L (by omega:i0+1=k'+1)).toLinearMap
           (diffSymDual L φ (r'+1) i0
             ((eW i0).symm ((homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i0).dualMap
               (eW (i0+1) ((castSymMod L (by omega:k'+1=i0+1)).toLinearMap z))))))+_=_
       rw [kt i0 oj]
       exact (add_comm _ _).trans hdh
   exact bt i1 rfl x
 · intro x hx
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at hx ⊢
   rw [cW,HomModDiff_phiW_Mod L φ θ hθφ r' j' hj ηL hη0 x,hx,map_zero]
   funext i; apply LinearMap.ext; intro v; simp [castHomMod]
 · intro x
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
   have hpc:∀(q₁ q₂:ℤ) (hq:q₁=q₂) (α:HomMod L E V θ r' q₁),
       df L S θ hθP q₂ (castHomMod L hq α)=castHomMod L hq (df L S θ hθP q₁ α):=by
     intro q₁ q₂ hq; subst hq; intro α; funext i; apply LinearMap.ext; intro v'; rfl
   rw [hpc,eO L hj S θ hθP ηL x]; rfl
end AffineQisTheorems
section H4Bridge
open Finset Matrix
section SymVecBridge
lemma cN {b i:ℕ} (s:Fin b) (S:Fs (Fin (b+1))) (hS:S.card=i) :
   ae (Equiv.swap s.castSucc s.succ) S hS =
     if s.castSucc∈S∧s.succ∈S then -1 else 1:=by
 let σ:Equiv.Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
 have hne:s.castSucc≠s.succ:=ne_of_lt Fin.castSucc_lt_succ
 by_cases hboth:s.castSucc∈S∧s.succ∈S
 · rw [if_pos hboth]
   have ey:S.map σ.toEmbedding=S:=by
     ext x; simp only [Finset.mem_map,Equiv.coe_toEmbedding]
     constructor
     · rintro ⟨y,hy,rfl⟩
       by_cases hy1:y=s.castSucc
       · subst hy1; simp [σ,hboth.2]
       · by_cases hy2:y=s.succ
         · subst hy2; simp [σ,hboth.1]
         · rwa [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
     · intro hx
       refine ⟨σ x,?_,by simp [σ]⟩
       by_cases hx1:x=s.castSucc
       · subst hx1; simp [σ,hboth.2]
       · by_cases hx2:x=s.succ
         · subst hx2; simp [σ,hboth.1]
         · rwa [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
   let eS:=S.orderIsoOfFin hS
   let p₁:Fin i:=eS.symm ⟨s.castSucc,hboth.1⟩
   let p₂:Fin i:=eS.symm ⟨s.succ,hboth.2⟩
   have oc:p₁≠p₂:=fun h=>hne (congrArg Subtype.val (eS.symm.injective h))
   have cO:al σ S hS=Equiv.swap p₁ p₂:=by
     apply Equiv.Perm.ext; intro t
     have dj:∀(T₁ T₂:Fs (Fin (b+1))) (h₁:T₁.card=i) (h₂:T₂.card=i) (hT:T₁=T₂) (q:Fin i),
         ((T₁.orderIsoOfFin h₁ q):Fin (b+1))=((T₂.orderIsoOfFin h₂ q):Fin (b+1)):=by
       intro _ _ _ _ hT _; subst hT; rfl
     apply eS.injective
     apply Subtype.ext
     have hL:((eS (al σ S hS t)):Fin (b+1))=σ (eS t).1:=by
       have h1:=dj (S.map σ.toEmbedding) S (by rw [Finset.card_map,hS]) hS ey (al σ S hS t)
       rw [← h1]
       exact congrArg Subtype.val (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map,hS])).apply_symm_apply _)
     rw [hL]
     by_cases ht1:t=p₁
     · subst ht1
       rw [Equiv.swap_apply_left]
       dsimp [p₁,p₂]
       rw [OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
       exact Equiv.swap_apply_left _ _
     · by_cases ht2:t=p₂
       · subst ht2
         rw [Equiv.swap_apply_right]
         dsimp [p₁,p₂]
         rw [OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
         exact Equiv.swap_apply_right _ _
       · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]
         have h1:(eS t).1≠s.castSucc:=fun h=>ht1 (eS.injective (Subtype.ext (by dsimp [p₁]; rw [OrderIso.apply_symm_apply]; exact h)))
         have h2:(eS t).1≠s.succ:=fun h=>ht2 (eS.injective (Subtype.ext (by dsimp [p₂]; rw [OrderIso.apply_symm_apply]; exact h)))
         exact Equiv.swap_apply_of_ne_of_ne h1 h2
   rw [ae,cO,Equiv.Perm.sign_swap oc]
 · rw [if_neg hboth]
   have gO:StrictMono (al σ S hS):=by
     intro t₁ t₂ hlt
     have mJ:(S.orderIsoOfFin hS t₁).1<(S.orderIsoOfFin hS t₂).1:=(S.orderIsoOfFin hS).strictMono hlt
     have hσlt:σ (S.orderIsoOfFin hS t₁).1< σ (S.orderIsoOfFin hS t₂).1:=by
       let x:=(S.orderIsoOfFin hS t₁).1
       let y:=(S.orderIsoOfFin hS t₂).1
       have hxS:x∈S:=(S.orderIsoOfFin hS t₁).2
       have hyS:y∈S:=(S.orderIsoOfFin hS t₂).2
       have hxy:x.1< y.1:=Fin.lt_def.mp mJ
       have ba:¬(x=s.castSucc∧y=s.succ):=fun ⟨hx,hy⟩=>hboth ⟨hx▸hxS,hy▸hyS⟩
       refine Fin.lt_def.mpr ?_
       change (σ x).1<(σ y).1
       by_cases hx1:x=s.castSucc
       · have hy2:y≠s.succ:=fun hy=>ba ⟨hx1,hy⟩
         have hy1:y≠s.castSucc:=fun hy=>by have:=congrArg Fin.val hx1; have:=congrArg Fin.val hy; omega
         rw [hx1,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hy1 hy2]
         have:y.1≠s.1+1:=fun h=>hy2 (Fin.ext h)
         have:x.1=s.1:=congrArg Fin.val hx1
         simp only [Fin.val_succ]; omega
       · by_cases hx2:x=s.succ
         · have hy1:y≠s.castSucc:=fun hy=>by have:x.1=s.1+1:=congrArg Fin.val hx2; have:y.1=s.1:=congrArg Fin.val hy; omega
           have hy2:y≠s.succ:=fun hy=>by have:=congrArg Fin.val hx2; have:=congrArg Fin.val hy; omega
           rw [hx2,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hy1 hy2]
           have:x.1=s.1+1:=congrArg Fin.val hx2
           simp only [Fin.val_castSucc]; omega
         · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
           by_cases hy1:y=s.castSucc
           · rw [hy1,Equiv.swap_apply_left]
             have:y.1=s.1:=congrArg Fin.val hy1
             simp only [Fin.val_succ]; omega
           · by_cases hy2:y=s.succ
             · rw [hy2,Equiv.swap_apply_right]
               have:x.1≠s.1:=fun h=>hx1 (Fin.ext h)
               have:y.1=s.1+1:=congrArg Fin.val hy2
               simp only [Fin.val_castSucc]; omega
             · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxy
     exact ((S.map σ.toEmbedding).orderIsoOfFin _).symm.strictMono hσlt
   have hid:al σ S hS=1:=by
     let π:Equiv.Perm (Fin i):=al σ S hS
     have hge:∀k:ℕ,∀t:Fin i,t.1=k->t≤π t:=by
       intro k; induction k using Nat.strong_induction_on with
      |h k ih=>
         intro t htk
         cases k with
        |zero=>exact Fin.le_def.mpr (by omega)
        |succ k'=>
           let t':Fin i:=⟨k',by omega⟩
           have hlt:t'< t:=Fin.lt_def.mpr (by dsimp [t']; omega)
           have h1:t'≤π t':=ih k' (Nat.lt_succ_self k') t' rfl
           have h2:π t'< π t:=gO hlt
           have h1':k'≤(π t').1:=Fin.le_def.mp h1
           have h2':(π t').1<(π t).1:=Fin.lt_def.mp h2
           exact Fin.le_def.mpr (by omega)
     have hle:∀t:Fin i,π t≤t:=by
       intro t
       have iy:StrictMono π.symm:=fun a b hab=>by
         by_contra h
         have hba:π.symm b≤π.symm a:=not_lt.mp h
         rcases eq_or_lt_of_le hba with heq|hlt'
         · exact ne_of_lt hab (π.symm.injective heq).symm
         · have hlt'':π (π.symm b)< π (π.symm a):=gO hlt'
           simp only [Equiv.apply_symm_apply] at hlt''
           exact not_lt.mpr (le_of_lt hab) hlt''
       have iz:∀k:ℕ,∀q:Fin i,q.1=k->q≤π.symm q:=by
         intro k; induction k using Nat.strong_induction_on with
        |h k ih=>
           intro q hqk
           cases k with
          |zero=>exact Fin.le_def.mpr (by omega)
          |succ k'=>
             let q':Fin i:=⟨k',by omega⟩
             have hlt:q'< q:=Fin.lt_def.mpr (by dsimp [q']; omega)
             have h1:q'≤π.symm q':=ih k' (Nat.lt_succ_self k') q' rfl
             have h2:π.symm q'< π.symm q:=iy hlt
             have h1':k'≤(π.symm q').1:=Fin.le_def.mp h1
             have h2':(π.symm q').1<(π.symm q).1:=Fin.lt_def.mp h2
             exact Fin.le_def.mpr (by omega)
       have h1:π t≤π.symm (π t):=iz (π t).1 (π t) rfl
       simpa using h1
     apply Equiv.Perm.ext; intro t
     exact le_antisymm (hle t) (hge t.1 t rfl)
   rw [ae,hid,map_one]
lemma ev {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} (u:be L E V (b+1) i)
   (hadj:∀s:Fin b,aB L (Equiv.swap s.castSucc s.succ) u=u) :
   ∀σ:Equiv.Perm (Fin (b+1)),aB L σ u=u:=by
 have dy:∀τ σ,aB L τ u=u->aB L σ u=u->aB L (τ*σ) u=u:=fun τ σ hτ hσ=>by
   rw [gb,hσ,hτ]
 have iJ:∀(d:ℕ) (x y:Fin (b+1)),x.1< y.1->y.1-x.1=d->aB L (Equiv.swap x y) u=u:=by
   intro d; induction d using Nat.strong_induction_on with
  |h d ih=>
     intro x y hxy hd
     by_cases hd1:y.1=x.1+1
     · let s:Fin b:=⟨x.1,by omega⟩
       have hx:x=s.castSucc:=Fin.ext rfl
       have hy:y=s.succ:=Fin.ext (by dsimp [s]; omega)
       rw [hx,hy]; exact hadj s
     · let z:Fin (b+1):=⟨x.1+1,by omega⟩
       have hxz:aB L (Equiv.swap x z) u=u:=by
         let s:Fin b:=⟨x.1,by omega⟩
         have hx:x=s.castSucc:=Fin.ext rfl
         have hz:z=s.succ:=Fin.ext rfl
         rw [hx,hz]; exact hadj s
       have hzy:aB L (Equiv.swap z y) u=u:=
         ih (y.1-z.1) (by dsimp [z]; omega) z y (by dsimp [z]; omega) rfl
       have jc:Equiv.swap x y=Equiv.swap x z*Equiv.swap z y*Equiv.swap x z:=by
         apply Equiv.Perm.ext; intro t
         have h1:x≠z:=fun h=>by have:=congrArg Fin.val h; dsimp [z] at this; omega
         have h2:z≠y:=fun h=>by have:=congrArg Fin.val h; dsimp [z] at this; omega
         have h3:x≠y:=fun h=>by have:=congrArg Fin.val h; omega
         simp only [Equiv.Perm.mul_apply]
         by_cases ht1:t=x
         · subst ht1; simp [Equiv.swap_apply_of_ne_of_ne,h3.symm,h2.symm]
         · by_cases ht2:t=y
           · subst ht2; simp [Equiv.swap_apply_of_ne_of_ne,h3.symm,h2.symm]
           · by_cases ht3:t=z
             · subst ht3; simp [Equiv.swap_apply_of_ne_of_ne,h1.symm,h2,h1,h3]
             · simp [Equiv.swap_apply_of_ne_of_ne,ht1,ht2,ht3]
       rw [jc]; exact dy _ _ (dy _ _ hxz hzy) hxz
 intro σ
 induction σ using Equiv.Perm.swap_induction_on with
|one=>exact jP L u
|swap_mul f x y hne ih=>
   refine dy (Equiv.swap x y) f ?_ ih
   rcases lt_or_gt_of_ne (fun h=>hne (Fin.ext h)) with hlt|hgt
   · exact iJ (y.1-x.1) x y hlt rfl
   · rw [Equiv.swap_comm]; exact iJ (x.1-y.1) y x hgt rfl
def symToVec {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} :
   SymMod L E V (b+1) i →ₗ[L] ((Fin (b+1)->E⊕V)->L) where
 toFun u f:=if h:(aa f).card=i then u.1 ⟨f,h⟩ else 0
 map_add' u v:=funext fun f=>by by_cases h:(aa f).card=i <;> simp [h]
 map_smul' c u:=funext fun f=>by by_cases h:(aa f).card=i <;> simp [h]
lemma symToVec_injective {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} :
   Function.Injective (symToVec (L:=L) (E:=E) (V:=V) (b:=b) (i:=i)):=by
 intro u v h
 apply Subtype.ext; funext f
 have hf:=congrFun h f.1
 dsimp [symToVec] at hf
 rwa [dif_pos f.2,dif_pos f.2] at hf
lemma symToVec_mem_SL {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} (u:SymMod L E V (b+1) i) :
   (∀f,(aa f).card≠i->symToVec u f=0) ∧
   (∀f (s:Fin b),symToVec u (f∘Equiv.swap s.castSucc s.succ) =
     if (f s.castSucc).isLeft∧(f s.succ).isLeft then -symToVec u f else symToVec u f):=by
 constructor
 · intro f hf; dsimp [symToVec]; rw [dif_neg hf]
 · intro f s
   let σ:Equiv.Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
   have bz:(aa (f∘σ)).card=(aa f).card:=by
     refine Finset.card_bij (fun t _=>σ t) ?_ ?_ ?_
     · intro t ht; simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] at ht ⊢; exact ht
     · intro _ _ _ _ h; exact σ.injective h
     · intro t ht; simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and] at ht
       exact ⟨σ t,by simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.swap_apply_self,σ]; exact ht,by simp [σ]⟩
   dsimp [symToVec]
   by_cases hfi:(aa f).card=i
   · have hfi':(aa (f∘σ)).card=i:=bz.trans hfi
     rw [dif_pos hfi',dif_pos hfi]
     have hpu:=congrFun (u.2 σ) ⟨f,hfi⟩
     dsimp [aB] at hpu
     have fR:σ⁻¹=σ:=Equiv.swap_inv _ _
     rw [fR,cN s (aa f) hfi] at hpu
     have cJ:(s.castSucc∈aa f∧s.succ∈aa f)↔((f s.castSucc).isLeft∧(f s.succ).isLeft):=by
       simp [aa]
     have hpa:ai σ ⟨f,hfi⟩=⟨f∘σ,hfi'⟩:=by
       apply Subtype.ext; funext t; simp [ai,σ]
     rw [hpa] at hpu
     by_cases hboth:(f s.castSucc).isLeft∧(f s.succ).isLeft
     · rw [if_pos hboth]; rw [if_pos (cJ.mpr hboth),aO,neg_one_mul] at hpu
       exact neg_eq_iff_eq_neg.mp hpu
     · rw [if_neg hboth]; rw [if_neg (mt cJ.mp hboth),aM,one_mul] at hpu
       exact hpu
   · have hfi':(aa (f∘σ)).card≠i:=fun h=>hfi (bz.symm.trans h)
     rw [dif_neg hfi',dif_neg hfi]; split_ifs <;> simp
lemma vec_mem_SL_iff {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} (v:(Fin (b+1)->E⊕V)->L) :
   ((∀f,(aa f).card≠i->v f=0) ∧
    (∀f (s:Fin b),v (f∘Equiv.swap s.castSucc s.succ) =
      if (f s.castSucc).isLeft∧(f s.succ).isLeft then -v f else v f)) ↔
   ∃u:SymMod L E V (b+1) i,symToVec u=v:=by
 constructor
 · rintro ⟨hsupp,is⟩
   have cO:∀σ:Equiv.Perm (Fin (b+1)),aB L σ (fun f:ar E V (b+1) i=>v f.1)=(fun f=>v f.1):=by
     refine ev _ fun s=>?_
     funext f
     let σ:Equiv.Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
     change ap L (ae σ⁻¹ (aa f.1) f.2)*v (ai σ⁻¹ f).1=v f.1
     have fR:σ⁻¹=σ:=Equiv.swap_inv _ _
     rw [fR,cN s (aa f.1) f.2]
     have hpa:(ai σ f).1=f.1∘σ:=funext fun t=>by simp [ai,σ]
     rw [hpa,is f.1 s]
     have cJ:(s.castSucc∈aa f.1∧s.succ∈aa f.1)↔((f.1 s.castSucc).isLeft∧(f.1 s.succ).isLeft):=by
       simp [aa]
     by_cases hboth:(f.1 s.castSucc).isLeft∧(f.1 s.succ).isLeft
     · rw [if_pos (cJ.mpr hboth),if_pos hboth,aO]; ring
     · rw [if_neg (mt cJ.mp hboth),if_neg hboth,aM,one_mul]
   refine ⟨⟨fun f=>v f.1,cO⟩,funext fun f=>?_⟩
   dsimp [symToVec]
   split_ifs with h
   · rfl
   · exact (hsupp f h).symm
 · rintro ⟨u,rfl⟩
   exact symToVec_mem_SL u
def Mmat {L E V:Type} [CommRing L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {b:ℕ} (φ:V->E->L):Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L:=
 fun f f'=>∑t:Fin (b+1),match f t,f' t with
  |.inr v,.inl e=>if f'=Function.update f t (.inl e) then
       (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
  |_,_=>0
lemma fg {L E V:Type} [CommRing L] [Algebra ℂ L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {b i:ℕ} (φ:V->E->L) (u:SymMod L E V (b+1) (i+1)) :
   Matrix.mulVecLin (Mmat φ) (symToVec u)=symToVec (diffSym L φ (b+1) i u):=by
 funext f
 change ∑f':Fin (b+1)->E⊕V,Mmat φ f f'*symToVec u f'=symToVec (diffSym L φ (b+1) i u) f
 have hM:∀f':Fin (b+1)->E⊕V,Mmat φ f f'*symToVec u f' =
     ∑t:Fin (b+1),(match f t,f' t with
      |.inr v,.inl e=>if f'=Function.update f t (.inl e) then
           (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
      |_,_=>0)*symToVec u f':=fun f'=>Finset.sum_mul _ _ _
 simp_rw [hM]; rw [Finset.sum_comm]
 have gR:∀t:Fin (b+1),(∑f':Fin (b+1)->E⊕V,(match f t,f' t with
    |.inr v,.inl e=>if f'=Function.update f t (.inl e) then
         (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
    |_,_=>0)*symToVec u f') =
     match f t with
    |.inl _=>0
    |.inr v=>(-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card *
         ∑e:E,φ v e*symToVec u (Function.update f t (.inl e)):=by
   intro t; cases hft:f t with
  |inl _=>simp
  |inr v=>
     dsimp only; rw [Finset.mul_sum]
     have dI:∀f':Fin (b+1)->E⊕V,(match (Sum.inr v:E⊕V),f' t with
        |.inr v,.inl e=>if f'=Function.update f t (.inl e) then
             (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
        |_,_=>0)*symToVec u f' =
         ∑e:E,if f'=Function.update f t (.inl e) then
           (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*(φ v e*symToVec u (Function.update f t (.inl e))) else 0:=by
       intro f'; cases hf't:f' t with
      |inr _=>
         dsimp only; rw [zero_mul]; symm; refine Finset.sum_eq_zero fun e _=>?_
         rw [if_neg]; intro h; have h0:=congrFun h t; rw [hf't,Function.update_self] at h0; cases h0
      |inl e0=>
         dsimp only; rw [Finset.sum_eq_single e0]
         · by_cases da:f'=Function.update f t (.inl e0)
           · rw [if_pos da,if_pos da]; subst da; ring
           · rw [if_neg da,if_neg da,zero_mul]
         · intro e _ hne; rw [if_neg]; intro h; have h0:=congrFun h t; rw [hf't,Function.update_self] at h0; exact hne (Sum.inl.inj h0).symm
         · intro ba; exact absurd (Finset.mem_univ _) ba
     refine (Finset.sum_congr rfl fun f' _=>dI f').trans ?_
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun e _=>?_
     rw [Finset.sum_eq_single (Function.update f t (.inl e))]
     · rw [if_pos rfl]
     · intro f' _ hne; exact if_neg hne
     · intro ba; exact absurd (Finset.mem_univ _) ba
 rw [Finset.sum_congr rfl fun t _=>gR t]
 dsimp [symToVec]
 by_cases hfi:(aa f).card=i
 · rw [dif_pos hfi]
   dsimp [diffSym,bP]
   refine Finset.sum_congr rfl fun t _=>?_
   cases hft:f t with
  |inl e=>
     dsimp only; split
     · rfl
     · rename_i v h'; rw [hft] at h'; cases h'
  |inr v=>
     dsimp only; split
     · rename_i e h'; rw [hft] at h'; cases h'
     · rename_i v' h'; rw [hft] at h'; cases Sum.inr.inj h'
       have bD:∀e:E,(aa (Function.update f t (.inl e))).card=i+1:=fun e=>by
         have ba:t∉aa f:=by simp [aa,hft]
         have heq:aa (Function.update f t (.inl e))=insert t (aa f):=by
           ext s; simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
           by_cases hs:s=t
           · subst hs; simp
           · simp [hs]
         rw [heq,Finset.card_insert_of_notMem ba,hfi]
       have iO:(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card=af (aa f) t:=by
         dsimp [af,aa]; congr 1; ext s; simp [and_comm]
       rw [iO]; congr 1
       refine Finset.sum_congr rfl fun e _=>?_
       rw [dif_pos (bD e)]; rfl
 · rw [dif_neg hfi]
   refine Finset.sum_eq_zero fun t _=>?_
   cases hft:f t with
  |inl _=>rfl
  |inr v=>
     dsimp only
     rw [Finset.sum_eq_zero,mul_zero]; intro e _
     have bD:(aa (Function.update f t (.inl e))).card≠i+1:=by
       have ba:t∉aa f:=by simp [aa,hft]
       have heq:aa (Function.update f t (.inl e))=insert t (aa f):=by
         ext s; simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
         by_cases hs:s=t
         · subst hs; simp
         · simp [hs]
       rw [heq,Finset.card_insert_of_notMem ba]; omega
     rw [dif_neg bD,mul_zero]
lemma Mmat_transpose_mulVec_symToVec {L E V:Type} [CommRing L] [Algebra ℂ L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {b i:ℕ} (φ:V->E->L) (u:SymMod L E V (b+1) i) :
   Matrix.mulVecLin (Mmat φ).transpose (symToVec u)=symToVec (diffSymDual L φ (b+1) i u):=by
 funext f
 change ∑f':Fin (b+1)->E⊕V,Mmat φ f' f*symToVec u f'=symToVec (diffSymDual L φ (b+1) i u) f
 have hM:∀f':Fin (b+1)->E⊕V,Mmat φ f' f*symToVec u f' =
     ∑t:Fin (b+1),(match f' t,f t with
      |.inr v,.inl e=>if f=Function.update f' t (.inl e) then
           (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card*φ v e else 0
      |_,_=>0)*symToVec u f':=fun f'=>Finset.sum_mul _ _ _
 simp_rw [hM]; rw [Finset.sum_comm]
 have gR:∀t:Fin (b+1),(∑f':Fin (b+1)->E⊕V,(match f' t,f t with
    |.inr v,.inl e=>if f=Function.update f' t (.inl e) then
         (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card*φ v e else 0
    |_,_=>0)*symToVec u f') =
     match f t with
    |.inr _=>0
    |.inl e=>(-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card *
         ∑v:V,φ v e*symToVec u (Function.update f t (.inr v)):=by
   intro t; cases hft:f t with
  |inr _=>refine Finset.sum_eq_zero fun f' _=>by cases f' t <;> simp
  |inl e=>
     dsimp only; rw [Finset.mul_sum]
     have dI:∀f':Fin (b+1)->E⊕V,(match f' t,(Sum.inl e:E⊕V) with
        |.inr v,.inl e=>if f=Function.update f' t (.inl e) then
             (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card*φ v e else 0
        |_,_=>0)*symToVec u f' =
         ∑v:V,if f'=Function.update f t (.inr v) then
           (-1:L)^(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*(φ v e*symToVec u (Function.update f t (.inr v))) else 0:=by
       intro f'; cases hf't:f' t with
      |inl _=>
         dsimp only; rw [zero_mul]; symm; refine Finset.sum_eq_zero fun v _=>?_
         rw [if_neg]; intro h; have h0:=congrFun h t; rw [hf't,Function.update_self] at h0; cases h0
      |inr v0=>
         dsimp only; rw [Finset.sum_eq_single v0]
         · have iX:f=Function.update f' t (.inl e)↔f'=Function.update f t (.inr v0):=by
             constructor
             · intro hf; ext s; by_cases hs:s=t
               · subst hs; rw [Function.update_self,hf't]
               · rw [Function.update_of_ne hs,hf,Function.update_of_ne hs]
             · intro hf'; ext s; by_cases hs:s=t
               · subst hs; rw [Function.update_self,hft]
               · rw [Function.update_of_ne hs,hf',Function.update_of_ne hs]
           by_cases da:f'=Function.update f t (.inr v0)
           · rw [if_pos (iX.mpr da),if_pos da]
             have bz:(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card=(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card:=by
               congr 1; ext s; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
               constructor <;> rintro ⟨hlt,hl⟩ <;> exact ⟨hlt,by rw [da,Function.update_of_ne (ne_of_lt hlt)] at *; exact hl⟩
             rw [bz]; subst da; ring
           · rw [if_neg (fun h=>da (iX.mp h)),if_neg da,zero_mul]
         · intro v _ hne; rw [if_neg]; intro h; have h0:=congrFun h t; rw [hf't,Function.update_self] at h0; exact hne (Sum.inr.inj h0).symm
         · intro ba; exact absurd (Finset.mem_univ _) ba
     refine (Finset.sum_congr rfl fun f' _=>dI f').trans ?_
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun v _=>?_
     rw [Finset.sum_eq_single (Function.update f t (.inr v))]
     · rw [if_pos rfl]
     · intro f' _ hne; exact if_neg hne
     · intro ba; exact absurd (Finset.mem_univ _) ba
 rw [Finset.sum_congr rfl fun t _=>gR t]
 dsimp [symToVec]
 by_cases hfi:(aa f).card=i+1
 · rw [dif_pos hfi]
   dsimp [diffSymDual,dc]
   refine Finset.sum_congr rfl fun t _=>?_
   cases hft:f t with
  |inr v=>
     dsimp only; split
     · rfl
     · rename_i e h'; rw [hft] at h'; cases h'
  |inl e=>
     dsimp only; split
     · rename_i v h'; rw [hft] at h'; cases h'
     · rename_i e' h'; rw [hft] at h'; cases Sum.inl.inj h'
       have bD:∀v:V,(aa (Function.update f t (.inr v))).card=i:=fun v=>by
         have cJ:t∈aa f:=by simp [aa,hft]
         have heq:aa (Function.update f t (.inr v))=(aa f).erase t:=by
           ext s; simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
           by_cases hs:s=t
           · subst hs; simp
           · simp [hs]
         rw [heq,Finset.card_erase_of_mem cJ,hfi]; omega
       have iO:(Finset.univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card=af (aa f) t:=by
         dsimp [af,aa]; congr 1; ext s; simp [and_comm]
       rw [iO]; congr 1
       refine Finset.sum_congr rfl fun v _=>?_
       rw [dif_pos (bD v)]; rfl
 · rw [dif_neg hfi]
   refine Finset.sum_eq_zero fun t _=>?_
   cases hft:f t with
  |inr _=>rfl
  |inl e=>
     dsimp only
     rw [Finset.sum_eq_zero,mul_zero]; intro v _
     have bD:(aa (Function.update f t (.inr v))).card≠i:=by
       have cJ:t∈aa f:=by simp [aa,hft]
       have heq:aa (Function.update f t (.inr v))=(aa f).erase t:=by
         ext s; simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
         by_cases hs:s=t
         · subst hs; simp
         · simp [hs]
       rw [heq,Finset.card_erase_of_mem cJ]
       have fw:0<(aa f).card:=Finset.card_pos.mpr ⟨t,cJ⟩
       omega
     rw [dif_neg bD,mul_zero]
end SymVecBridge
section HomMatBridge
lemma cZ (L:Type*) [CommRing L] (q:ℤ) :
   aC L q=(-1:L)^q.natAbs:=by
 dsimp [aC]
 by_cases h:q % 2=0
 · rw [if_pos h]
   exact (even_iff_two_dvd.mpr (by omega:2 ∣ q.natAbs)).neg_one_pow.symm
 · rw [if_neg h]
   exact (Nat.odd_iff.mpr (by omega:q.natAbs % 2=1)).neg_one_pow.symm
lemma et {n:ℕ} (π:Equiv.Perm (Fin n)) (gO:StrictMono π):π=1:=by
 have hge:∀k:ℕ,∀t:Fin n,t.1=k->t≤π t:=by
   intro k; induction k using Nat.strong_induction_on with
  |h k ih=>
     intro t htk
     cases k with
    |zero=>exact Fin.le_def.mpr (by omega)
    |succ k'=>
       let t':Fin n:=⟨k',by omega⟩
       have hlt:t'< t:=Fin.lt_def.mpr (by dsimp [t']; omega)
       have h1:k'≤(π t').1:=Fin.le_def.mp (ih k' (Nat.lt_succ_self k') t' rfl)
       have h2:(π t').1<(π t).1:=Fin.lt_def.mp (gO hlt)
       exact Fin.le_def.mpr (by omega)
 have iy:StrictMono π.symm:=fun a b hab=>by
   by_contra h
   rcases eq_or_lt_of_le (not_lt.mp h) with heq|hlt'
   · exact ne_of_lt hab (π.symm.injective heq).symm
   · have hlt'':π (π.symm b)< π (π.symm a):=gO hlt'
     simp only [Equiv.apply_symm_apply] at hlt''
     exact not_lt.mpr (le_of_lt hab) hlt''
 have iz:∀k:ℕ,∀q:Fin n,q.1=k->q≤π.symm q:=by
   intro k; induction k using Nat.strong_induction_on with
  |h k ih=>
     intro q hqk
     cases k with
    |zero=>exact Fin.le_def.mpr (by omega)
    |succ k'=>
       let q':Fin n:=⟨k',by omega⟩
       have hlt:q'< q:=Fin.lt_def.mpr (by dsimp [q']; omega)
       have h1:k'≤(π.symm q').1:=Fin.le_def.mp (ih k' (Nat.lt_succ_self k') q' rfl)
       have h2:(π.symm q').1<(π.symm q).1:=Fin.lt_def.mp (iy hlt)
       exact Fin.le_def.mpr (by omega)
 apply Equiv.Perm.ext; intro t
 have hle:π t≤t:=by simpa using iz (π t).1 (π t) rfl
 exact le_antisymm hle (hge t.1 t rfl)
lemma bM {E V:Type} {b:ℕ} (v:V) (g:Fin b->E⊕V) :
   (aa (Fin.cons (.inr v) g)).card=(aa g).card:=by
 refine Finset.card_bij (fun t _=>t.pred (by
   intro h0; subst h0; simp [aa] at *)) ?_ ?_ ?_
 · intro t ht
   simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
   cases t using Fin.cases with
  |zero=>simp at ht
  |succ s=>simpa using ht
 · intro t₁ h1 t₂ h2 heq
   cases t₁ using Fin.cases with
  |zero=>simp [aa] at h1
  |succ s₁=>
     cases t₂ using Fin.cases with
    |zero=>simp [aa] at h2
    |succ s₂=>simp only [Fin.pred_succ] at heq; rw [heq]
 · intro s hs
   simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and] at hs
   exact ⟨s.succ,by simp [aa,hs],Fin.pred_succ s⟩
lemma bZ {L E V:Type} [CommRing L] [Algebra ℂ L]
   {b j:ℕ} (w:SymMod L E V (b+1) j) (g:ar E V b j) (v:V) :
   w.1 ⟨Fin.cons (.inr v) g.1,(bM v g.1).trans g.2⟩=w.1 (ad g v):=by
 let σ:Equiv.Perm (Fin (b+1)):=
   { toFun:=Fin.lastCases 0 Fin.succ
     invFun:=Fin.cases (Fin.last b) Fin.castSucc
     left_inv:=Fin.lastCases (by simp) (fun i=>by simp)
     right_inv:=Fin.cases (by simp) (fun i=>by simp) }
 let f:ar E V (b+1) j:=⟨Fin.cons (.inr v) g.1,(bM v g.1).trans g.2⟩
 have gm:ai σ⁻¹ f=ad g v:=by
   apply Subtype.ext; funext t
   change f.1 (σ t)=(ad g v).1 t
   refine Fin.lastCases ?_ (fun s=>?_) t
   · simp [σ,f,ad]
   · simp [σ,f,ad]
 have gO:StrictMono (al σ⁻¹ (aa f.1) f.2):=by
   intro t₁ t₂ hlt
   have mJ:(aa f.1).orderIsoOfFin f.2 t₁<(aa f.1).orderIsoOfFin f.2 t₂:=
     (aa f.1).orderIsoOfFin f.2 |>.strictMono hlt
   have kn:∀t:Fin j,((aa f.1).orderIsoOfFin f.2 t).1≠0:=fun t h0=>by
     have hm:=((aa f.1).orderIsoOfFin f.2 t).2
     rw [h0] at hm; simp [aa,f] at hm
   have hσlt:σ⁻¹ ((aa f.1).orderIsoOfFin f.2 t₁).1< σ⁻¹ ((aa f.1).orderIsoOfFin f.2 t₂).1:=by
     generalize hx1:((aa f.1).orderIsoOfFin f.2 t₁).1=x₁
     generalize hx2:((aa f.1).orderIsoOfFin f.2 t₂).1=x₂
     have h12:x₁< x₂:=by rw [← hx1,← hx2]; exact mJ
     have nf:x₁≠0:=hx1▸kn t₁
     have nd:x₂≠0:=hx2▸kn t₂
     cases x₁ using Fin.cases with
    |zero=>exact absurd rfl nf
    |succ s₁=>
       cases x₂ using Fin.cases with
      |zero=>exact absurd rfl nd
      |succ s₂=>
         have hs:s₁< s₂:=Fin.succ_lt_succ_iff.mp h12
         change s₁.castSucc< s₂.castSucc
         exact Fin.castSucc_lt_castSucc_iff.mpr hs
   exact (((aa f.1).map σ⁻¹.toEmbedding).orderIsoOfFin _).symm.strictMono hσlt
 have hks:ae σ⁻¹ (aa f.1) f.2=1:=by
   rw [ae,et _ gO,map_one]
 have is:=congrFun (w.2 σ) f
 dsimp [aB] at is
 rw [hks,aM,one_mul,gm] at is
 exact is.symm
def IsHomL {L E V:Type} [CommRing L] [Fintype V] {b:ℕ}
   (θ:V->L) (q:ℤ) (α:Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L):Prop:=
 (∀f' f,((aa f').card:ℤ)≠((aa f).card:ℤ)-q->α f' f=0) ∧
 (∀f f' (s:Fin b),α (f'∘Equiv.swap s.castSucc s.succ) f =
   if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -α f' f else α f' f) ∧
 (∀f' f (s:Fin b),α f' (f∘Equiv.swap s.castSucc s.succ) =
   if (f s.castSucc).isLeft∧(f s.succ).isLeft then -α f' f else α f' f) ∧
 (∀f (g:Fin b->E⊕V),∑v:V,θ v*α (Fin.cons (.inr v) g) f=0)
noncomputable def homModToMat {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ} :
   HomMod L E V θ b q →ₗ[L] Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L where
 toFun ψ:=Matrix.of fun f' f=>
   if h:((aa f').card:ℤ)=((aa f).card:ℤ)-q then
     let i:ℕ:=(aa f).card
     have hi:i< b+2:=by
       have:i≤Fintype.card (Fin (b+1)):=Finset.card_le_univ _
       rw [Fintype.card_fin] at this; omega
     let j:ℕ:=(aa f').card
     have hj:j≤b+1:=by
       have:j≤Fintype.card (Fin (b+1)):=Finset.card_le_univ _
       rwa [Fintype.card_fin] at this
     let u:SymMod L E V (b+1) i:=reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))
     (ak L θ b j (p:=q-(i:ℤ)) (by omega) (by omega) (ψ ⟨i,hi⟩ u)).1.1 ⟨f',rfl⟩
   else 0
 map_add' ψ₁ ψ₂:=by
   ext f' f
   simp only [Matrix.add_apply,Matrix.of_apply]
   split_ifs with h
   · simp only [Pi.add_apply,LinearMap.add_apply,map_add]; rfl
   · simp
 map_smul' c ψ:=by
   ext f' f
   simp only [Matrix.smul_apply,Matrix.of_apply,RingHom.id_apply,smul_eq_mul]
   split_ifs with h
   · simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul]; rfl
   · simp
lemma aK {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b i j:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q)
   (f:ar E V (b+1) i) (f':ar E V (b+1) j)
   (hi:i< b+2) (h:(j:ℤ)=(i:ℤ)-q) (hrg:-((b+1:ℕ):ℤ)≤q-(i:ℤ)∧q-(i:ℤ)≤0) :
   homModToMat ψ f'.1 f.1 =
     (ak L θ b j hrg (by omega) (ψ ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single f (1:L))))).1.1 f':=by
 have bt:∀(i₁ i₂ j₁ j₂:ℕ) (hi₁:i₁=i₂) (hj₁:j₁=j₂)
     (f₁:ar E V (b+1) i₁) (f₂:ar E V (b+1) i₂) (hf:f₁.1=f₂.1)
     (g₁:ar E V (b+1) j₁) (g₂:ar E V (b+1) j₂) (hg:g₁.1=g₂.1)
     (hi1:i₁< b+2) (hi2:i₂< b+2)
     (hrg1:-((b+1:ℕ):ℤ)≤q-(i₁:ℤ)∧q-(i₁:ℤ)≤0)
     (hrg2:-((b+1:ℕ):ℤ)≤q-(i₂:ℤ)∧q-(i₂:ℤ)≤0)
     (hk1:(-(q-(i₁:ℤ))).toNat=j₁) (hk2:(-(q-(i₂:ℤ))).toNat=j₂),
     (ak L θ b j₁ hrg1 hk1 (ψ ⟨i₁,hi1⟩ (reynoldsT L E V (b+1) i₁ (Pi.single f₁ (1:L))))).1.1 g₁ =
     (ak L θ b j₂ hrg2 hk2 (ψ ⟨i₂,hi2⟩ (reynoldsT L E V (b+1) i₂ (Pi.single f₂ (1:L))))).1.1 g₂:=by
   intro i₁ i₂ j₁ j₂ hi₁ hj₁; subst hi₁; subst hj₁
   intro f₁ f₂ hf g₁ g₂ hg _ _ _ _ _ _
   have hf':f₁=f₂:=Subtype.ext hf
   have hg':g₁=g₂:=Subtype.ext hg
   subst hf'; subst hg'; rfl
 simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
 rw [dif_pos (by rw [f'.2,f.2]; exact h)]
 exact bt _ i _ j f.2 f'.2 ⟨f.1,rfl⟩ f rfl ⟨f'.1,rfl⟩ f' rfl _ hi _ hrg _ (by omega)
lemma dx {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q)
   (i:Fin (b+2)) (u:SymMod L E V (b+1) i.1)
   (hrg:-((b+1:ℕ):ℤ)≤q-(i.1:ℤ)∧q-(i.1:ℤ)≤0) :
   Matrix.mulVecLin (homModToMat ψ) (symToVec u) =
     symToVec (ak L θ b (-(q-(i.1:ℤ))).toNat hrg rfl (ψ i u)).1:=by
 let j:ℕ:=(-(q-(i.1:ℤ))).toNat
 have iU:(j:ℤ)=(i.1:ℤ)-q:=by omega
 funext f'
 change ∑f:Fin (b+1)->E⊕V,homModToMat ψ f' f*symToVec u f=symToVec _ f'
 by_cases hf':(aa f').card=j
 · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_pos hf']
   let f't:ar E V (b+1) j:=⟨f',hf'⟩
   have dJ:(∑f:Fin (b+1)->E⊕V,homModToMat ψ f' f *
       (if h:(aa f).card=i.1 then u.1 ⟨f,h⟩ else 0)) =
       ∑f:ar E V (b+1) i.1,homModToMat ψ f' f.1*u.1 f:=by
     have h1:(∑f:Fin (b+1)->E⊕V,homModToMat ψ f' f *
         (if h:(aa f).card=i.1 then u.1 ⟨f,h⟩ else 0)) =
         ∑f∈Finset.univ.filter (fun f:Fin (b+1)->E⊕V=>(aa f).card=i.1),
           homModToMat ψ f' f*(if h:(aa f).card=i.1 then u.1 ⟨f,h⟩ else 0):=by
       symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ ba=>?_
       have hne:(aa f).card≠i.1:=fun h=>ba (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
       rw [dif_neg hne,mul_zero]
     rw [h1]
     refine Finset.sum_bij (fun f hf=>⟨f,(Finset.mem_filter.mp hf).2⟩) (fun _ _=>Finset.mem_univ _)
       (fun _ _ _ _ h=>congrArg Subtype.val h)
       (fun f _=>⟨f.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩,rfl⟩)
       (fun f hf=>by rw [dif_pos (Finset.mem_filter.mp hf).2])
   rw [dJ]
   have dj:∀f:ar E V (b+1) i.1,
       homModToMat ψ f' f.1*u.1 f =
         u.1 f*(ak L θ b j hrg rfl (ψ i (reynoldsT L E V (b+1) i.1 (Pi.single f (1:L))))).1.1 f't:=fun f=>by
     rw [mul_comm,aK ψ f f't i.2 iU hrg]
   simp_rw [dj]
   let Φ:SymMod L E V (b+1) i.1 →ₗ[L] L:=
     { toFun:=fun v=>(ak L θ b j hrg rfl (ψ i v)).1.1 f't
       map_add':=fun v₁ v₂=>by simp only [map_add]; rfl
       map_smul':=fun c v=>by simp only [map_smul,RingHom.id_apply]; rfl }
   exact LinearMap.congr_fun ((symValEquiv L E V (b+1) i.1 L).right_inv Φ) u
 · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_neg hf']
   refine Finset.sum_eq_zero fun f _=>?_
   by_cases hf:(aa f).card=i.1
   · have hne:((aa f').card:ℤ)≠((aa f).card:ℤ)-q:=by omega
     simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
     rw [dif_neg hne,zero_mul]
   · rw [dif_neg hf,mul_zero]
lemma homModToMat_mulVec_symToVec_zero {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q)
   (i:Fin (b+2)) (u:SymMod L E V (b+1) i.1)
   (hrg:¬(-((b+1:ℕ):ℤ)≤q-(i.1:ℤ)∧q-(i.1:ℤ)≤0)) :
   Matrix.mulVecLin (homModToMat ψ) (symToVec u)=0:=by
 funext f'
 change ∑f:Fin (b+1)->E⊕V,homModToMat ψ f' f*symToVec u f=0
 refine Finset.sum_eq_zero fun f _=>?_
 dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]
 by_cases hf:(aa f).card=i.1
 · have hle:(aa f').card≤b+1:=by
     have:=Finset.card_le_univ (aa f'); rwa [Fintype.card_fin] at this
   have hne:((aa f').card:ℤ)≠((aa f).card:ℤ)-q:=by omega
   simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
   rw [dif_neg hne,zero_mul]
 · rw [dif_neg hf,mul_zero]
lemma homModToMat_mem_IsHomL {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q) :
   IsHomL θ q (homModToMat ψ):=by
 refine ⟨?_,?_,?_,?_⟩
 · intro f' f hne
   simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
   rw [dif_neg hne]
 · intro f
   let i:ℕ:=(aa f).card
   have hi:i< b+2:=by
     have:i≤Fintype.card (Fin (b+1)):=Finset.card_le_univ _
     rw [Fintype.card_fin] at this; omega
   by_cases hrg:-((b+1:ℕ):ℤ)≤q-(i:ℤ)∧q-(i:ℤ)≤0
   · let j:ℕ:=(-(q-(i:ℤ))).toNat
     let w:SymMod L E V (b+1) j:=
       (ak L θ b j hrg rfl (ψ ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))))).1
     have mr:(fun f'=>homModToMat ψ f' f)=symToVec w:=funext fun f'=>by
       by_cases hf':(aa f').card=j
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_pos hf']
         exact aK ψ ⟨f,rfl⟩ ⟨f',hf'⟩ hi (by omega) hrg
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_neg hf']
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
         rw [dif_neg (by omega)]
     intro f' s
     have:=(symToVec_mem_SL w).2 f' s
     rwa [← mr] at this
   · have kR:∀f',homModToMat ψ f' f=0:=fun f'=>by
       have hle:(aa f').card≤b+1:=by
         have:=Finset.card_le_univ (aa f'); rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
       rw [dif_neg (by omega)]
     intro f' s; simp [kR]
 · intro f'
   let j:ℕ:=(aa f').card
   have hj:j≤b+1:=by
     have:=Finset.card_le_univ (aa f'); rwa [Fintype.card_fin] at this
   by_cases hrg:0≤(j:ℤ)+q∧(j:ℤ)+q≤b+1
   · let i:ℕ:=((j:ℤ)+q).toNat
     have hi:i< b+2:=by omega
     have hrg':-((b+1:ℕ):ℤ)≤q-(i:ℤ)∧q-(i:ℤ)≤0:=by omega
     let Φ:SymMod L E V (b+1) i →ₗ[L] L:=
       { toFun:=fun v=>(ak L θ b j hrg' (by omega) (ψ ⟨i,hi⟩ v)).1.1 ⟨f',rfl⟩
         map_add':=fun v₁ v₂=>by simp only [map_add]; rfl
         map_smul':=fun c v=>by simp only [map_smul,RingHom.id_apply]; rfl }
     let αv:=(symValEquiv L E V (b+1) i L).symm Φ
     let w:SymMod L E V (b+1) i:=⟨αv.1,fun σ=>funext fun g=>αv.2 σ g⟩
     have lT:(fun f=>homModToMat ψ f' f)=symToVec w:=funext fun f=>by
       by_cases hf:(aa f).card=i
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_pos hf]
         exact aK ψ ⟨f,hf⟩ ⟨f',rfl⟩ hi (by omega) hrg'
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_neg hf]
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
         rw [dif_neg (by omega)]
     intro f s
     have:=(symToVec_mem_SL w).2 f s
     rwa [← lT] at this
   · have kx:∀f,homModToMat ψ f' f=0:=fun f=>by
       have hle:(aa f).card≤b+1:=by
         have:=Finset.card_le_univ (aa f); rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
       rw [dif_neg (by omega)]
     intro f s; simp [kx]
 · intro f g
   let i:ℕ:=(aa f).card
   have hi:i< b+2:=by
     have:=Finset.card_le_univ (aa f); rw [Fintype.card_fin] at this; omega
   let j:ℕ:=(aa g).card
   by_cases iU:(j:ℤ)=(i:ℤ)-q
   · have hj:j≤b+1:=by
       have:=Finset.card_le_univ (aa g); rw [Fintype.card_fin] at this; omega
     have hrg:-((b+1:ℕ):ℤ)≤q-(i:ℤ)∧q-(i:ℤ)≤0:=by omega
     let wK:dS L E V θ b j:=
       ak L θ b j hrg (by omega) (ψ ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))))
     have dI:∀v:V,homModToMat ψ (Fin.cons (.inr v) g) f=wK.1.1 (ad ⟨g,rfl⟩ v):=fun v=>by
       have h1:=aK ψ ⟨f,rfl⟩ ⟨Fin.cons (.inr v) g,bM v g⟩ hi iU hrg
       exact h1.trans (bZ wK.1 ⟨g,rfl⟩ v)
     simp_rw [dI]
     exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp wK.2)) ⟨g,rfl⟩
   · refine Finset.sum_eq_zero fun v _=>?_
     simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
     rw [dif_neg (by rw [bM]; exact iU),mul_zero]
noncomputable def matToHomMod {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ}
   (α:Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L) (hα:IsHomL θ q α) :
   HomMod L E V θ b q:=fun i=>
 if hrg:-((b+1:ℕ):ℤ)≤q-(i.1:ℤ)∧q-(i.1:ℤ)≤0 then
   let j:ℕ:=(-(q-(i.1:ℤ))).toNat
   have iU:(j:ℤ)=(i.1:ℤ)-q:=by omega
   have cJ:∀u:SymMod L E V (b+1) i.1,
       (∀f',(aa f').card≠j->Matrix.mulVecLin α (symToVec u) f'=0) ∧
       (∀f' (s:Fin b),Matrix.mulVecLin α (symToVec u) (f'∘Equiv.swap s.castSucc s.succ) =
         if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -Matrix.mulVecLin α (symToVec u) f'
         else Matrix.mulVecLin α (symToVec u) f'):=fun u=>by
     constructor
     · intro f' hf'
       change ∑f,α f' f*symToVec u f=0
       refine Finset.sum_eq_zero fun f _=>?_
       by_cases hf:(aa f).card=i.1
       · rw [hα.1 f' f (by omega),zero_mul]
       · rw [(symToVec_mem_SL u).1 f hf,mul_zero]
     · intro f' s
       change ∑f,α (f'∘Equiv.swap s.castSucc s.succ) f*symToVec u f =
         if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then -(∑f,α f' f*symToVec u f)
         else ∑f,α f' f*symToVec u f
       by_cases hb:(f' s.castSucc).isLeft∧(f' s.succ).isLeft
       · rw [if_pos hb,← Finset.sum_neg_distrib]
         refine Finset.sum_congr rfl fun f _=>?_
         rw [hα.2.1 f f' s,if_pos hb,neg_mul]
       · rw [if_neg hb]
         refine Finset.sum_congr rfl fun f _=>?_
         rw [hα.2.1 f f' s,if_neg hb]
   have fv:∀u:SymMod L E V (b+1) i.1,
       ∃w:SymMod L E V (b+1) j,symToVec w=Matrix.mulVecLin α (symToVec u):=
     fun u=>(vec_mem_SL_iff _).mp (cJ u)
   let iH:SymMod L E V (b+1) i.1 →ₗ[L] SymMod L E V (b+1) j:=
     { toFun:=fun u=>Classical.choose (fv u)
       map_add':=fun u₁ u₂=>symToVec_injective (by
         have h12:=Classical.choose_spec (fv (u₁+u₂))
         have h1:=Classical.choose_spec (fv u₁)
         have h2:=Classical.choose_spec (fv u₂)
         rw [h12,map_add,map_add,map_add,h1,h2])
       map_smul':=fun c u=>symToVec_injective (by
         have hcu:=Classical.choose_spec (fv (c•u))
         have hu:=Classical.choose_spec (fv u)
         rw [RingHom.id_apply,hcu,map_smul,map_smul,map_smul,hu]) }
   (ak L θ b j hrg rfl).symm.toLinearMap.comp
     (show SymMod L E V (b+1) i.1 →ₗ[L] dS L E V θ b j from
       { toFun:=fun u=>⟨iH u,by
           rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
           change ∑v:V,θ v*(iH u).1 (ad g v)=0
           have dI:∀v:V,(iH u).1 (ad g v) =
               Matrix.mulVecLin α (symToVec u) (Fin.cons (.inr v) g.1):=fun v=>by
             rw [← bZ (iH u) g v]
             have fM:=congrFun (Classical.choose_spec (fv u)) (Fin.cons (.inr v) g.1)
             dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk] at fM
             rw [dif_pos ((bM v g.1).trans g.2)] at fM
             exact fM
           simp_rw [dI]
           change ∑v:V,θ v*(∑f,α (Fin.cons (.inr v) g.1) f*symToVec u f)=0
           simp_rw [Finset.mul_sum]
           rw [Finset.sum_comm]
           refine Finset.sum_eq_zero fun f _=>?_
           have gK:(∑v:V,θ v*(α (Fin.cons (.inr v) g.1) f*symToVec u f)) =
               (∑v:V,θ v*α (Fin.cons (.inr v) g.1) f)*symToVec u f:=by
             rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _=>by ring
           rw [gK,hα.2.2.2 f g.1,zero_mul]⟩
         map_add':=fun u₁ u₂=>Subtype.ext (map_add iH u₁ u₂)
         map_smul':=fun c u=>Subtype.ext (by simp [map_smul]) })
 else 0
lemma dh {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ}
   (α:Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L) (hα:IsHomL θ q α)
   (i:Fin (b+2)) (u:SymMod L E V (b+1) i.1)
   (hrg:-((b+1:ℕ):ℤ)≤q-(i.1:ℤ)∧q-(i.1:ℤ)≤0) :
   symToVec (ak L θ b (-(q-(i.1:ℤ))).toNat hrg rfl (matToHomMod α hα i u)).1 =
     Matrix.mulVecLin α (symToVec u):=by
 dsimp only [matToHomMod]
 rw [dif_pos hrg]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
   LinearMap.coe_mk,AddHom.coe_mk]
 exact Classical.choose_spec (p:=fun w=>symToVec w=Matrix.mulVecLin α (symToVec u)) _
lemma matToHomMod_homModToMat {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q) :
   matToHomMod (homModToMat ψ) (homModToMat_mem_IsHomL ψ)=ψ:=by
 funext i; apply LinearMap.ext; intro u
 by_cases hrg:-((b+1:ℕ):ℤ)≤q-(i.1:ℤ)∧q-(i.1:ℤ)≤0
 · apply (ak L θ b (-(q-(i.1:ℤ))).toNat hrg rfl).injective
   apply Subtype.ext; apply symToVec_injective
   rw [dh,dx ψ i u hrg]
 · exact (bb L θ b hrg).elim _ _
lemma homModToMat_matToHomMod {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q:ℤ}
   (α:Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L) (hα:IsHomL θ q α) :
   homModToMat (matToHomMod α hα)=α:=by
 ext f' f
 by_cases h:((aa f').card:ℤ)=((aa f).card:ℤ)-q
 · let i:ℕ:=(aa f).card
   have hi:i< b+2:=by
     have:=Finset.card_le_univ (aa f); rw [Fintype.card_fin] at this; omega
   let j:ℕ:=(aa f').card
   have hj:j≤b+1:=by
     have:=Finset.card_le_univ (aa f'); rwa [Fintype.card_fin] at this
   have hrg:-((b+1:ℕ):ℤ)≤q-(i:ℤ)∧q-(i:ℤ)≤0:=by omega
   have h1:=aK (matToHomMod α hα) ⟨f,rfl⟩ ⟨f',rfl⟩ hi h hrg
   rw [h1]
   have dy:(ak L θ b j hrg (by omega)
       (matToHomMod α hα ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))))).1.1 ⟨f',rfl⟩ =
       Matrix.mulVecLin α (symToVec (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L)))) f':=by
     have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂)
         (h1:(-(q-(i:ℤ))).toNat=k₁) (h2:(-(q-(i:ℤ))).toNat=k₂)
         (g₁:ar E V (b+1) k₁) (g₂:ar E V (b+1) k₂) (hg:g₁.1=g₂.1)
         (x:cn L E V θ b (q-(i:ℤ))),
         (ak L θ b k₁ hrg h1 x).1.1 g₁=(ak L θ b k₂ hrg h2 x).1.1 g₂:=by
       intro k₁ k₂ hk; subst hk; intro _ _ g₁ g₂ hg x
       have:g₁=g₂:=Subtype.ext hg; subst this; rfl
     rw [bt j (-(q-(i:ℤ))).toNat (by omega) (by omega) rfl ⟨f',rfl⟩ ⟨f',by omega⟩ rfl]
     have fM:=congrFun (dh α hα ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) hrg) f'
     dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk] at fM
     rw [dif_pos (by omega)] at fM
     exact fM
   rw [dy]
   let iI:(Fin (b+1)->E⊕V)->L:=fun g=>if (aa g).card=i then α f' g else 0
   have lW:(∀g,(aa g).card≠i->iI g=0) ∧
       (∀g (s:Fin b),iI (g∘Equiv.swap s.castSucc s.succ) =
         if (g s.castSucc).isLeft∧(g s.succ).isLeft then -iI g else iI g):=by
     refine ⟨fun g hg=>if_neg hg,fun g s=>?_⟩
     let σ:Equiv.Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
     have bz:(aa (g∘σ)).card=(aa g).card:=by
       refine Finset.card_bij (fun t _=>σ t)
         (fun t ht=>by simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] at ht ⊢; exact ht)
         (fun _ _ _ _ h=>σ.injective h)
         (fun t ht=>⟨σ t,by simp only [aa,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.swap_apply_self,σ] at ht ⊢; exact ht,by simp [σ]⟩)
     dsimp only [iI]
     by_cases hg:(aa g).card=i
     · rw [if_pos (bz.trans hg),if_pos hg]; exact hα.2.2.1 f' g s
     · rw [if_neg (fun h'=>hg (bz.symm.trans h')),if_neg hg]; split_ifs <;> simp
   obtain ⟨w,hw⟩:=(vec_mem_SL_iff iI).mp lW
   have hwf:w.1 ⟨f,rfl⟩=α f' f:=by
     have:=congrFun hw f
     dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk,iI] at this
     rwa [dif_pos rfl,if_pos rfl] at this
   have ew:Matrix.mulVecLin α (symToVec (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L)))) f' =
       ∑g:ar E V (b+1) i,(reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))).1 g•w.1 g:=by
     change ∑g:Fin (b+1)->E⊕V,α f' g*symToVec (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) g=_
     have h1:(∑g:Fin (b+1)->E⊕V,α f' g*symToVec (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) g) =
         ∑g∈Finset.univ.filter (fun g:Fin (b+1)->E⊕V=>(aa g).card=i),
           α f' g*symToVec (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) g:=by
       symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ ba=>?_
       have hne:(aa g).card≠i:=fun h'=>ba (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
       dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]
       rw [dif_neg hne,mul_zero]
     rw [h1]
     refine Finset.sum_bij (fun g hg=>⟨g,(Finset.mem_filter.mp hg).2⟩) (fun _ _=>Finset.mem_univ _)
       (fun _ _ _ _ h'=>congrArg Subtype.val h')
       (fun g _=>⟨g.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.2⟩,rfl⟩)
       (fun g hg=>?_)
     have hg':(aa g).card=i:=(Finset.mem_filter.mp hg).2
     have hwg:w.1 ⟨g,hg'⟩=α f' g:=by
       have:=congrFun hw g
       dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk,iI] at this
       rwa [dif_pos hg',if_pos hg'] at this
     dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]
     rw [dif_pos hg',hwg,smul_eq_mul,mul_comm]
   rw [ew,← hwf]
   let nS:im L E V (b+1) i L:=⟨w.1,fun σ g=>by simpa [aB,smul_eq_mul] using congrFun (w.2 σ) g⟩
   exact congrFun (congrArg Subtype.val ((symValEquiv L E V (b+1) i L).left_inv nS)) ⟨f,rfl⟩
 · simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
   rw [dif_neg h,hα.1 f' f h]
lemma dH_homModToMat {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V->E->L) (θ:V->L) (hθφ:∀e,∑v,θ v*φ v e=0)
   {b:ℕ} (q:ℤ) (ψ:HomMod L E V θ b q) :
   Mmat (b:=b) φ*homModToMat ψ-(-1:L)^q.natAbs•(homModToMat ψ*Mmat (b:=b) φ) =
     homModToMat (HomModDiff L φ θ hθφ b q ψ):=by
 ext f' f
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,← cZ]
 let i:ℕ:=(aa f).card
 let j:ℕ:=(aa f').card
 have hi:i< b+2:=by
   have:=Finset.card_le_univ (aa f); rw [Fintype.card_fin] at this; omega
 have hj:j≤b+1:=by
   have:=Finset.card_le_univ (aa f'); rwa [Fintype.card_fin] at this
 let u_f:SymMod L E V (b+1) i:=reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))
 have hT1:(Mmat (b:=b) φ*homModToMat ψ) f' f =
     if h:(j:ℤ)=(i:ℤ)-(q+1) then
       (ak L θ b j (p:=(q-(i:ℤ))+1) (by omega) (by omega)
         (bk L φ θ hθφ b (q-(i:ℤ)) (ψ ⟨i,hi⟩ u_f))).1.1 ⟨f',rfl⟩
     else 0:=by
   change Matrix.mulVecLin (Mmat (b:=b) φ) (fun h=>homModToMat ψ h f) f'=_
   by_cases hrg:-((b+1:ℕ):ℤ)≤q-(i:ℤ)∧q-(i:ℤ)≤0
   · let j₀:ℕ:=(-(q-(i:ℤ))).toNat
     have mr:(fun h=>homModToMat ψ h f)=symToVec (ak L θ b j₀ hrg rfl (ψ ⟨i,hi⟩ u_f)).1:=by
       funext h
       by_cases hh:(aa h).card=j₀
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_pos hh]
         exact aK ψ ⟨f,rfl⟩ ⟨h,hh⟩ hi (by omega) hrg
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_neg hh]
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]; rw [dif_neg (by omega)]
     rw [mr]
     by_cases hj0:j₀=0
     · have h0:Matrix.mulVecLin (Mmat (b:=b) φ) (symToVec (ak L θ b j₀ hrg rfl (ψ ⟨i,hi⟩ u_f)).1) f'=0:=by
         change ∑h,Mmat (b:=b) φ f' h*symToVec _ h=0
         refine Finset.sum_eq_zero fun h _=>?_
         by_cases hh:(aa h).card=0
         · have hM0:Mmat (b:=b) φ f' h=0:=by
             dsimp only [Mmat]; refine Finset.sum_eq_zero fun t _=>?_
             cases f' t <;> cases hht:h t <;> try rfl
             rename_i e
             have fw:0<(aa h).card:=Finset.card_pos.mpr ⟨t,by simp [aa,hht]⟩
             omega
           rw [hM0,zero_mul]
         · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_neg (by omega),mul_zero]
       rw [h0]; split_ifs with h
       · omega
       · rfl
     · let j₁:ℕ:=j₀-1
       have jv:j₀=j₁+1:=by omega
       have gX:symToVec (ak L θ b j₀ hrg rfl (ψ ⟨i,hi⟩ u_f)).1 =
           symToVec (ak L θ b (j₁+1) hrg jv (ψ ⟨i,hi⟩ u_f)).1:=by
         have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (h1:(-(q-(i:ℤ))).toNat=k₁) (h2:(-(q-(i:ℤ))).toNat=k₂),
             symToVec (ak L θ b k₁ hrg h1 (ψ ⟨i,hi⟩ u_f)).1 =
             symToVec (ak L θ b k₂ hrg h2 (ψ ⟨i,hi⟩ u_f)).1:=by
           intro k₁ k₂ hk; subst hk; intro _ _; rfl
         exact bt j₀ (j₁+1) jv rfl jv
       rw [gX,fg]
       dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]
       by_cases h:(j:ℤ)=(i:ℤ)-(q+1)
       · have hj1:j=j₁:=by omega
         rw [dif_pos h,dif_pos hj1]
         have hkd:=bn L φ θ hθφ b j₁ (p:=q-(i:ℤ)) (by omega) (by omega) (ψ ⟨i,hi⟩ u_f)
         have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂)
             (h1:(-((q-(i:ℤ))+1)).toNat=k₁) (h2:(-((q-(i:ℤ))+1)).toNat=k₂)
             (g₁:ar E V (b+1) k₁) (g₂:ar E V (b+1) k₂) (hg:g₁.1=g₂.1)
             (x:cn L E V θ b ((q-(i:ℤ))+1)),
             (ak L θ b k₁ (by omega) h1 x).1.1 g₁=(ak L θ b k₂ (by omega) h2 x).1.1 g₂:=by
           intro k₁ k₂ hk; subst hk; intro _ _ g₁ g₂ hg x
           have:g₁=g₂:=Subtype.ext hg; subst this; rfl
         rw [bt j j₁ hj1 (by omega) (by omega) ⟨f',rfl⟩ ⟨f',hj1⟩ rfl,hkd]; rfl
       · rw [dif_neg h,dif_neg (by omega)]
   · have kR:(fun h=>homModToMat ψ h f)=0:=funext fun h=>by
       have hle:(aa h).card≤b+1:=by
         have:=Finset.card_le_univ (aa h); rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]; rw [dif_neg (by omega)]; rfl
     rw [kR,map_zero,Pi.zero_apply]
     split_ifs with h
     · symm
       have dJ:Subsingleton (cn L E V θ b (q-(i:ℤ))):=bb L θ b hrg
       rw [dJ.elim (ψ ⟨i,hi⟩ u_f) 0,map_zero,map_zero]; rfl
     · rfl
 have hT2:(homModToMat ψ*Mmat (b:=b) φ) f' f =
     if h:(j:ℤ)=(i:ℤ)-(q+1) then
       if hi0:0< i then
         (ak L θ b j (p:=q-((i-1:ℕ):ℤ)) (by omega) (by omega)
           (ψ ⟨i-1,by omega⟩ (diffSym L φ (b+1) (i-1) (castSymMod L (by omega:i=(i-1)+1) u_f)))).1.1 ⟨f',rfl⟩
       else 0
     else 0:=by
   have lo:(homModToMat ψ*Mmat (b:=b) φ) f' f =
       Matrix.mulVecLin (Mmat (b:=b) φ).transpose (fun h=>homModToMat ψ f' h) f:=by
     change ∑h,homModToMat ψ f' h*Mmat (b:=b) φ h f=∑h,Mmat (b:=b) φ h f*homModToMat ψ f' h
     exact Finset.sum_congr rfl fun h _=>mul_comm _ _
   rw [lo]
   by_cases hrg:0≤(j:ℤ)+q∧(j:ℤ)+q≤b+1
   · let i₀:ℕ:=((j:ℤ)+q).toNat
     have hi0:i₀< b+2:=by omega
     have hrg':-((b+1:ℕ):ℤ)≤q-(i₀:ℤ)∧q-(i₀:ℤ)≤0:=by omega
     let Φ:SymMod L E V (b+1) i₀ →ₗ[L] L:=
       { toFun:=fun v=>(ak L θ b j hrg' (by omega) (ψ ⟨i₀,hi0⟩ v)).1.1 ⟨f',rfl⟩
         map_add':=fun v₁ v₂=>by simp only [map_add]; rfl
         map_smul':=fun c v=>by simp only [map_smul,RingHom.id_apply]; rfl }
     let αv:=(symValEquiv L E V (b+1) i₀ L).symm Φ
     let mK:SymMod L E V (b+1) i₀:=⟨αv.1,fun σ=>funext fun g=>αv.2 σ g⟩
     have lT:(fun h=>homModToMat ψ f' h)=symToVec mK:=funext fun h=>by
       by_cases hh:(aa h).card=i₀
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_pos hh]
         exact aK ψ ⟨h,hh⟩ ⟨f',rfl⟩ hi0 (by omega) hrg'
       · dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]; rw [dif_neg hh]
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]; rw [dif_neg (by omega)]
     rw [lT,Mmat_transpose_mulVec_symToVec]
     dsimp only [symToVec,LinearMap.coe_mk,AddHom.coe_mk]
     by_cases h:(j:ℤ)=(i:ℤ)-(q+1)
     · have fk:i=i₀+1:=by omega
       have ml:0< i:=by omega
       rw [dif_pos fk,dif_pos h,dif_pos ml]
       have dW:=dg L φ (b+1) i₀ Φ ⟨f,fk⟩
       have kP:(diffSymDual L φ (b+1) i₀ mK).1 ⟨f,fk⟩ =
           ((symValEquiv L E V (b+1) (i₀+1) L).symm (Φ.comp (diffSym L φ (b+1) i₀))).1 ⟨f,fk⟩:=by
         rw [dW]; rfl
       rw [kP]
       change (ak L θ b j hrg' (by omega)
         (ψ ⟨i₀,hi0⟩ (diffSym L φ (b+1) i₀ (reynoldsT L E V (b+1) (i₀+1) (Pi.single ⟨f,fk⟩ (1:L)))))).1.1 ⟨f',rfl⟩=_
       have bt:∀(k₁ k₂ k₃:ℕ) (hk1:k₁=k₃) (hk2:k₂=k₃+1)
           (f₁:ar E V (b+1) (k₁+1)) (f₂:ar E V (b+1) k₂) (hf:f₁.1=f₂.1)
           (h1:k₁< b+2) (h3:k₃< b+2)
           (hrg1:-((b+1:ℕ):ℤ)≤q-(k₁:ℤ)∧q-(k₁:ℤ)≤0)
           (hrg3:-((b+1:ℕ):ℤ)≤q-(k₃:ℤ)∧q-(k₃:ℤ)≤0)
           (heq1:(-(q-(k₁:ℤ))).toNat=j) (heq3:(-(q-(k₃:ℤ))).toNat=j),
           (ak L θ b j hrg1 heq1
             (ψ ⟨k₁,h1⟩ (diffSym L φ (b+1) k₁ (reynoldsT L E V (b+1) (k₁+1) (Pi.single f₁ (1:L)))))).1.1 ⟨f',rfl⟩ =
           (ak L θ b j hrg3 heq3
             (ψ ⟨k₃,h3⟩ (diffSym L φ (b+1) k₃ (castSymMod L hk2 (reynoldsT L E V (b+1) k₂ (Pi.single f₂ (1:L))))))).1.1 ⟨f',rfl⟩:=by
         intro k₁ k₂ k₃ hk1 hk2
         subst hk1; subst hk2
         intro f₁ f₂ hf _ _ _ _ _ _
         have op:f₁=f₂:=Subtype.ext hf; subst op
         rfl
       exact bt i₀ i (i-1) (by omega) (by omega) ⟨f,fk⟩ ⟨f,rfl⟩ rfl hi0 (by omega) hrg' (by omega) (by omega) (by omega)
     · rw [dif_neg (by omega),dif_neg h]
   · have kx:(fun h=>homModToMat ψ f' h)=0:=funext fun h=>by
       have hle:(aa h).card≤b+1:=by
         have:=Finset.card_le_univ (aa h); rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]; rw [dif_neg (by omega)]; rfl
     rw [kx,map_zero,Pi.zero_apply]
     split_ifs with h hi0
     · omega
     · rfl
     · rfl
 rw [hT1,hT2]
 by_cases h:(j:ℤ)=(i:ℤ)-(q+1)
 · rw [dif_pos h,dif_pos h]
   have hrg:-((b+1:ℕ):ℤ)≤(q+1)-(i:ℤ)∧(q+1)-(i:ℤ)≤0:=by omega
   rw [aK (HomModDiff L φ θ hθφ b q ψ) ⟨f,rfl⟩ ⟨f',rfl⟩ hi h hrg]
   change _-_=(ak L θ b j hrg (by omega)
     (aq L (by omega:(q-(i:ℤ))+1=(q+1)-(i:ℤ)) (bk L φ θ hθφ b (q-(i:ℤ)) (ψ ⟨i,hi⟩ u_f)) -
      aC L q•(if hi0:0< i then
        (aq L (by omega:q-((i-1:ℕ):ℤ)=(q+1)-(i:ℤ))).toLinearMap.comp
          ((ψ ⟨i-1,by omega⟩).comp
            ((diffSym L φ (b+1) (i-1)).comp (castSymMod L (by omega:i=(i-1)+1)).toLinearMap))
      else 0) u_f)).1.1 ⟨f',rfl⟩
   rw [map_sub,map_smul,bi L θ b j (by omega) (by omega) hrg (by omega) (by omega)]
   change _-aC L q*_=_-aC L q*_
   congr 2
   by_cases hi0:0< i
   · rw [dif_pos hi0,dif_pos hi0]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [bi L θ b j (by omega) (by omega) hrg (by omega) (by omega)]
   · rw [dif_neg hi0,dif_neg hi0,LinearMap.zero_apply,map_zero]; rfl
 · rw [dif_neg h,dif_neg h,mul_zero,sub_zero]
   simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]; rw [dif_neg h]
end HomMatBridge
section PhiWSplitLeaf
def aR {L E V:Type} [CommRing L] {b i:ℕ} :
   ((Fin (b+1)->E⊕V)->L) →ₗ[L] be L E V (b+1) i where
 toFun u f:=u f.1
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma dn {L E V:Type} [CommRing L] [Algebra ℂ L]
   {b i:ℕ} (u:SymMod L E V (b+1) i) :
   reynoldsT L E V (b+1) i (aR (symToVec u))=u:=by
 have h:aR (symToVec u)=u.1:=by
   funext f; dsimp [aR,symToVec]; rw [dif_pos f.2]
 rw [h,bj]
lemma ft {L₁ L₂:Type*} [CommRing L₁] [CommRing L₂] (σ:L₁ →+* L₂)
   {E V:Type} {r i:ℕ} (τ:Equiv.Perm (Fin r)) (u:be L₁ E V r i) (f:ar E V r i) :
   aB L₂ τ (fun g=>σ (u g)) f=σ (aB L₁ τ u f):=by
 dsimp [aB]; rw [map_mul]; congr 1
 rcases Int.units_eq_one_or (ae τ⁻¹ (aa f.1) f.2) with h|h
 · rw [h,aM,aM,map_one]
 · rw [h,aO,aO,map_neg,map_one]
lemma dT {L₁ L₂:Type*} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
   (σ:L₁ →ₐ[ℂ] L₂) {E V:Type} {r i:ℕ} (u:be L₁ E V r i) (f:ar E V r i) :
   (reynoldsT L₂ E V r i (fun g=>σ (u g))).1 f=σ ((reynoldsT L₁ E V r i u).1 f):=by
 change (algebraMap ℂ L₂ ((Nat.factorial r:ℂ)⁻¹)•∑τ:Equiv.Perm (Fin r),aB L₂ τ (fun g=>σ (u g))) f =
   σ ((algebraMap ℂ L₁ ((Nat.factorial r:ℂ)⁻¹)•∑τ:Equiv.Perm (Fin r),aB L₁ τ u) f)
 simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,map_mul,map_sum,AlgHom.commutes]
 congr 1; refine Finset.sum_congr rfl fun τ _=>ft σ.toRingHom τ u f
lemma hY {L₁ L₂:Type*} [CommRing L₁] [CommRing L₂] (σ:L₁ →+* L₂)
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {r i:ℕ}
   (u v:be L₁ E V r i) :
   σ (bd L₁ u v)=bd L₂ (fun f=>σ (u f)) (fun f=>σ (v f)):=by
 simp only [bd,map_sum,map_mul]
lemma bO {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V->L} {b:ℕ} {q₁ q₂:ℤ} (hq:q₁=q₂) (ψ:HomMod L E V θ b q₁) :
   homModToMat (castHomMod L hq ψ)=homModToMat ψ:=by
 subst hq; rfl
noncomputable def phiW_mat {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (b:ℕ) (η:SymMod L E V (b+1) (b+1)) (q:ℤ) :
   ((Fin (b+1)->E⊕V)->L) →ₗ[L] Matrix (Fin (b+1)->E⊕V) (Fin (b+1)->E⊕V) L:=
 if h:-((b+1:ℕ):ℤ)≤q∧q≤0 then
   homModToMat.comp
     ((castHomMod L (by omega:-((-q).toNat:ℤ)=q)).toLinearMap.comp
       ((phiW_Mod L θ b (-q).toNat (by omega) η).comp
         ((reynoldsT L E V (b+1) (b+1-(-q).toNat)).comp aR)))
 else 0
lemma phiW_mat_symToVec {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (b j:ℕ) (hj:j≤b+1) (η:SymMod L E V (b+1) (b+1))
   (q:ℤ) (hq:-(j:ℤ)=q) (w:SymMod L E V (b+1) (b+1-j)) :
   phiW_mat θ b η q (symToVec w)=homModToMat (castHomMod L hq (phiW_Mod L θ b j hj η w)):=by
 have hrg:-((b+1:ℕ):ℤ)≤q∧q≤0:=by omega
 dsimp only [phiW_mat]; rw [dif_pos hrg]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
 rw [bO,bO]
 have bt:∀(j₁ j₂:ℕ) (hj12:j₁=j₂) (h1:j₁≤b+1) (h2:j₂≤b+1)
     (u:SymMod L E V (b+1) (b+1-j₂)),
     homModToMat (phiW_Mod L θ b j₁ h1 η (reynoldsT L E V (b+1) (b+1-j₁) (aR (symToVec u)))) =
     homModToMat (phiW_Mod L θ b j₂ h2 η u):=by
   intro j₁ j₂ hj12; subst hj12; intro _ _ u
   rw [dn]
 exact bt (-q).toNat j (by omega) (by omega) hj w
lemma ci {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V->L) (b:ℕ) (η:SymMod L E V (b+1) (b+1)) (q:ℤ)
   (u:(Fin (b+1)->E⊕V)->L) (f' g:Fin (b+1)->E⊕V) :
   phiW_mat θ b η q u f' g =
     if h:-((b+1:ℕ):ℤ)≤q∧q≤0∧(aa f').card=b+1∧(aa g).card=b+1-(-q).toNat then
       let j:ℕ:=(-q).toNat
       (bc L j *
         bd L (reynoldsT L E V (b+1) (b+1-j) (aR u)).1
           (reynoldsT L E V (b+1) (b+1-j) (Pi.single ⟨g,h.2.2.2⟩ (1:L))).1) *
         η.1 ⟨f',h.2.2.1⟩
     else 0:=by
 by_cases hrg:-((b+1:ℕ):ℤ)≤q∧q≤0
 · dsimp only [phiW_mat]; rw [dif_pos hrg]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
   rw [bO]
   let j:ℕ:=(-q).toNat
   let i:ℕ:=(aa g).card
   have hi:i< b+2:=by
     have:=Finset.card_le_univ (aa g); rw [Fintype.card_fin] at this; omega
   by_cases gU:((aa f').card:ℤ)=(i:ℤ)- -(j:ℤ)
   · have mV:-((b+1:ℕ):ℤ)≤-(j:ℤ)-(i:ℤ)∧-(j:ℤ)-(i:ℤ)≤0:=by
       have:=Finset.card_le_univ (aa f'); rw [Fintype.card_fin] at this; omega
     rw [aK _ ⟨g,rfl⟩ ⟨f',rfl⟩ hi gU mV]
     by_cases hi_top:i=b+1-j
     · have hf'_top:(aa f').card=b+1:=by omega
       rw [dif_pos ⟨hrg.1,hrg.2,hf'_top,hi_top⟩]
       simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk]
       rw [dif_pos (by omega:(aa g).card=b+1-(-q).toNat)]
       simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.coe_mk,AddHom.coe_mk]
       rw [ct L θ b (b+1) (aa f').card mV (by omega) (by omega)]
       have hcv:∀(m₁ m₂:ℕ) (hm:m₁=m₂) (z:dS L E V θ b m₁) (q':ar E V (b+1) m₂),
           (dP L hm z).1.1 q'=z.1.1 ⟨q'.1,hm▸q'.2⟩:=by
         intro m₁ m₂ hm; subst hm; intro z q'; rfl
       rw [hcv]
       have iF:∀(i₁ i₂:ℕ) (hi12:i₁=i₂) (g₁:ar E V (b+1) i₁) (g₂:ar E V (b+1) i₂)
           (hg:g₁.1=g₂.1),
           castSymMod L hi12 (reynoldsT L E V (b+1) i₁ (Pi.single g₁ (1:L))) =
           reynoldsT L E V (b+1) i₂ (Pi.single g₂ (1:L)):=by
         intro i₁ i₂ hi12; subst hi12; intro g₁ g₂ hg
         have:g₁=g₂:=Subtype.ext hg; subst this; rfl
       change (bc L j*bd L (reynoldsT L E V (b+1) (b+1-j) (aR u)).1
           (castSymMod L hi_top (reynoldsT L E V (b+1) i (Pi.single ⟨g,rfl⟩ (1:L)))).1) *
           η.1 ⟨f',hf'_top⟩=_
       rw [iF i (b+1-j) hi_top ⟨g,rfl⟩ ⟨g,hi_top⟩ rfl]
     · rw [dif_neg (fun h=>hi_top h.2.2.2)]
       simp only [phiW_Mod,LinearMap.coe_mk,AddHom.coe_mk]
       rw [dif_neg (by omega:¬(aa g).card=b+1-(-q).toNat)]
       simp only [LinearMap.zero_apply,map_zero]; rfl
   · rw [dif_neg (fun h=>gU (by omega))]
     simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
     rw [dif_neg gU]
 · dsimp only [phiW_mat]; rw [dif_neg hrg,dif_neg (fun h=>hrg ⟨h.1,h.2.1⟩)]; rfl
lemma fn {L₁ L₂ E V:Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (σ:L₁ →ₐ[ℂ] L₂) (θ:V->L₁) (b:ℕ)
   (η₁:SymMod L₁ E V (b+1) (b+1)) (η₂:SymMod L₂ E V (b+1) (b+1))
   (hη:∀h,η₂.1 h=σ (η₁.1 h)) (q:ℤ) (f:Fin (b+1)->E⊕V) :
   (phiW_mat θ b η₁ q (Pi.single f (1:L₁))).map σ =
     phiW_mat (fun v=>σ (θ v)) b η₂ q (Pi.single f (1:L₂)):=by
 refine Matrix.ext fun f' g=>?_
 rw [Matrix.map_apply,ci,ci]
 split_ifs with h
 · dsimp only
   rw [map_mul,map_mul,
     show σ (bc L₁ (-q).toNat)=bc L₂ (-q).toNat from gy σ.toRingHom _,
     show σ (bd L₁ _ _)=_ from hY σ.toRingHom _ _,← hη]
   congr 2; congr 1
   · funext h₁; change σ _=_; rw [← dT σ]
     refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b+1) (b+1-(-q).toNat)) ?_)) h₁
     funext x; dsimp [aR]
     by_cases hx:x.1=f
     · subst hx; simp
     · simp [Pi.single_eq_of_ne hx]
   · funext h₁; change σ _=_; rw [← dT σ]
     refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b+1) (b+1-(-q).toNat)) ?_)) h₁
     funext x
     by_cases hx:x=⟨g,h.2.2.2⟩
     · subst hx; simp
     · simp [Pi.single_eq_of_ne hx]
 · exact map_zero σ
lemma phiW_mat_sum_single {L₁ L₂ E V:Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (σ:L₁ →ₐ[ℂ] L₂) (θ:V->L₁) (b:ℕ)
   (η₁:SymMod L₁ E V (b+1) (b+1)) (η₂:SymMod L₂ E V (b+1) (b+1))
   (hη:∀h,η₂.1 h=σ (η₁.1 h)) (q:ℤ) (u:(Fin (b+1)->E⊕V)->L₂) :
   (∑f,u f•(phiW_mat θ b η₁ q (Pi.single f (1:L₁))).map σ) =
     phiW_mat (fun v=>σ (θ v)) b η₂ q u:=by
 have hu:u=∑f,u f•Pi.single f (1:L₂):=by
   funext g; rw [Finset.sum_apply,Finset.sum_eq_single g]
   · simp
   · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
   · intro h; exact absurd (Finset.mem_univ g) h
 conv_rhs=>rw [hu,map_sum]
 refine Finset.sum_congr rfl fun f _=>?_
 rw [map_smul,fn σ θ b η₁ η₂ hη]
lemma bT {m:ℕ} {E V:Type} {r i:ℕ}
   (u:be (MvPolynomial (Fin (m+1)) ℂ) E V r i)
   (hu:∀f,(u f).IsHomogeneous 0) (g:ar E V r i) :
   ((reynoldsT (MvPolynomial (Fin (m+1)) ℂ) E V r i u).1 g).IsHomogeneous 0:=by
 have dj:(reynoldsT (MvPolynomial (Fin (m+1)) ℂ) E V r i u).1 g =
     MvPolynomial.C ((Nat.factorial r:ℂ)⁻¹) *
       ∑τ:Equiv.Perm (Fin r),aB (MvPolynomial (Fin (m+1)) ℂ) τ u g:=by
   simp only [reynoldsT,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,Finset.sum_apply,
     smul_eq_mul,MvPolynomial.algebraMap_eq]
 rw [dj,show (0:ℕ)=0+0 from rfl]
 refine (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _=>?_)
 dsimp only [aB,LinearMap.coe_mk,AddHom.coe_mk]
 rcases Int.units_eq_one_or (ae τ⁻¹ (aa g.1) g.2) with h|h
 · rw [h,aM,one_mul]; exact hu _
 · rw [h,aO,neg_one_mul]; exact (hu _).neg
lemma phiW_mat_cStd_isHomogeneous (a b:ℕ) (p:ℤ)
   (f f' g:Fin (b+1)->bJ a (b+2)⊕eE a (b+2)) :
   (phiW_mat (cStd a (b+2)) b (ηSym a (b+2) (by omega)) p (Pi.single f 1) f' g).IsHomogeneous ((b+1)*a):=by
 let R:=MvPolynomial (Fin ((b+2)+1)) ℂ
 rw [ci]
 split_ifs with h
 · have ht:(bc R (-p).toNat).IsHomogeneous 0:=by
     dsimp only [bc]
     rcases Nat.even_or_odd ((-p).toNat*((-p).toNat-1)/2) with hev|hodd
     · rw [hev.neg_one_pow]; exact MvPolynomial.isHomogeneous_one _ _
     · rw [hodd.neg_one_pow]; exact (MvPolynomial.isHomogeneous_one _ _).neg
   have kO:(bd R
       (reynoldsT R (bJ a (b+2)) (eE a (b+2)) (b+1) (b+1-(-p).toNat)
         (aR (Pi.single f (1:R)))).1
       (reynoldsT R (bJ a (b+2)) (eE a (b+2)) (b+1) (b+1-(-p).toNat)
         (Pi.single ⟨g,h.2.2.2⟩ (1:R))).1).IsHomogeneous 0:=by
     dsimp only [bd]
     refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _=>?_
     have h1:((reynoldsT R (bJ a (b+2)) (eE a (b+2)) (b+1) (b+1-(-p).toNat)
         (aR (Pi.single f (1:R)))).1 x).IsHomogeneous 0:=
       bT _ (fun y=>by
         dsimp [aR]; by_cases hy:y.1=f
         · subst hy; simp [MvPolynomial.isHomogeneous_one]
         · simp [Pi.single_eq_of_ne hy,MvPolynomial.isHomogeneous_zero]) x
     have h2:((reynoldsT R (bJ a (b+2)) (eE a (b+2)) (b+1) (b+1-(-p).toNat)
         (Pi.single ⟨g,h.2.2.2⟩ (1:R))).1 x).IsHomogeneous 0:=
       bT _ (fun y=>by
         by_cases hy:y=⟨g,h.2.2.2⟩
         · subst hy; simp [MvPolynomial.isHomogeneous_one]
         · simp [Pi.single_eq_of_ne hy,MvPolynomial.isHomogeneous_zero]) x
     simpa using h1.mul h2
   have hη:((ηSym a (b+2) (by omega)).1 ⟨f',h.2.2.1⟩).IsHomogeneous ((b+1)*a):=by
     have hm:=ηPoly_mem_Homog (a:=a) (b:=b+2) (by omega) ⟨f',h.2.2.1⟩
     exact aL.mpr hm
   have hm:=(ht.mul kO).mul hη
   simpa using hm
 · exact MvPolynomial.isHomogeneous_zero _ _ _
lemma Wmat_eq_M_entry_H4W (a b:ℕ) (e:bJ a (b+2)) (v:eE a (b+2)) :
   let m:=b+2; let K:=m*a; let R:=MvPolynomial (Fin (m+1)) ℂ
   Wmat a m e v =
     let q:=e.1+1-v.1
     if h:v.1≤e.1+1∧q≤ m then
       (((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R))
     else 0:=by
 intro m K R
 dsimp [Wmat]
 split_ifs with h
 · rw [← MvPolynomial.C_mul']
   congr 1
   rw [Nat.cast_sub h.1]
   simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
     map_sub,map_mul,map_add,map_one,map_natCast,m,K]
   push_cast; ring
 · rfl
lemma Mmat_mapRing_H4W {L₁ L₂ E V:Type} [CommRing L₁] [CommRing L₂]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {b:ℕ}
   (σ:L₁ →+* L₂) (φ:V->E->L₁) :
   (Mmat (b:=b) φ).map σ=Mmat (b:=b) (fun v e=>σ (φ v e)):=by
 refine Matrix.ext fun f f'=>?_
 rw [Matrix.map_apply]
 dsimp only [Mmat]; rw [map_sum]
 refine Finset.sum_congr rfl fun t _=>?_
 cases f t <;> cases f' t <;> try exact map_zero σ
 dsimp only
 split_ifs
 · simp [map_mul,map_pow,map_neg,map_one]
 · exact map_zero σ
lemma diffSym_ηSymMap_zero {a b:ℕ} (ha:1≤a) {L:Type} [CommRing L] [Algebra ℂ L]
   (σ:MvPolynomial (Fin ((b+2)+1)) ℂ →+* L) :
   diffSym L (fun v e=>σ (Wmat a (b+2) e v)) (b+1) b (ηSymMap (by omega) σ)=0:=by
 apply Subtype.ext; funext g
 have nq:=congrFun (congrArg Subtype.val (diffSym_ηSym_eq_zero ha (by omega:2≤b+2))) g
 have hσ0:=congrArg σ nq
 simp only [Submodule.coe_zero,Pi.zero_apply,map_zero] at hσ0
 change (diffSym L (fun v e=>σ (Wmat a (b+2) e v)) (b+1) b (ηSymMap (by omega) σ)).1 g=0
 rw [← hσ0]
 simp only [diffSym,bP,LinearMap.coe_mk,AddHom.coe_mk]
 rw [map_sum]
 refine Finset.sum_congr rfl fun t _=>?_
 split
 · rename_i _ hg
   split
   · exact (map_zero σ).symm
   · rename_i _ hg'; rw [hg] at hg'; cases hg'
 · rename_i v hg
   split
   · rename_i _ hg'; rw [hg] at hg'; cases hg'
   · rename_i v' hg'; rw [hg] at hg'; injection hg' with hv; subst hv
     simp only [map_mul,map_pow,map_neg,map_one,map_sum]; rfl
lemma isUnit_mapSym_ηSymMap_top {a b:ℕ} (ha:1≤a) {L:Type} [CommRing L] [Algebra ℂ L]
   (σ:MvPolynomial (Fin ((b+2)+1)) ℂ →+* L)
   (S:SplitModelData L (bJ a (b+2)) (eE a (b+2)) (Fin (b+1)) Unit
     (Matrix.of (fun v e=>σ (Wmat a (b+2) e v))))
   (eC:Fin (b+1)⊕Fin ((b+2)*a)≃bJ a (b+2)) (r₀:eE a (b+2))
   (hunit:IsUnit ((Matrix.of (fun v e=>σ (Wmat a (b+2) e v))).submatrix r₀.succAbove (eC∘.inr)).det) :
   IsUnit ((mapSym L S.pE S.pV (b+1) (b+1) (ηSymMap (by omega) σ)).1 (topIdx (b+1))):=by
 let m:=b+2
 let ηL:=ηSymMap (a:=a) (b:=m) (by omega) σ
 let f₀:ar (bJ a m) (eE a m) (b+1) (b+1):=
   ⟨fun t=>Sum.inl (eC (Sum.inl t)),by simp [aa]⟩
 have jH:am f₀=fun t=>eC (Sum.inl t):=by
   funext t; exact (Sum.inl.inj (cg f₀ t)).symm
 have cq:Function.Injective (am f₀):=by
   rw [jH]; intro t₁ t₂ h; exact Sum.inl.inj (eC.injective h)
 have hηf0_unit:IsUnit (ηL.1 f₀):=by
   have hcm:=congrArg σ (cStd_mul_ηPoly (a:=a) (b:=m) (by omega) f₀ cq r₀)
   simp only [map_mul,map_pow,map_neg,map_one] at hcm
   have ii:∀j:Fin (m*a),∃j':Fin (m*a),compEmb (by omega) (am f₀) cq j=eC (Sum.inr j'):=by
     intro j
     have cJ:=Finset.orderEmbOfFin_mem (Finset.univ.image (am f₀))ᶜ
       (by rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ cq,
         Finset.card_univ,Fintype.card_fin]; omega) j
     rw [Finset.mem_compl,Finset.mem_image] at cJ
     cases hx:eC.symm (compEmb (by omega) (am f₀) cq j) with
    |inl t=>
       exfalso; apply cJ; refine ⟨t,Finset.mem_univ _,?_⟩
       rw [congrFun jH t]; simpa [compEmb] using (congrArg eC hx).symm
    |inr j'=>exact ⟨j',by simpa using congrArg eC hx⟩
   let πFun:Fin (m*a)->Fin (m*a):=fun j=>Classical.choose (ii j)
   have hπSpec:∀j,compEmb (by omega) (am f₀) cq j=eC (Sum.inr (πFun j)):=
     fun j=>Classical.choose_spec (ii j)
   have hπInj:Function.Injective πFun:=fun j₁ j₂ h12=>
     (compEmb (by omega) (am f₀) cq).injective (by rw [hπSpec j₁,hπSpec j₂,h12])
   let π:Equiv.Perm (Fin (m*a)):=Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπInj)
   have lp:σ.mapMatrix (minorMat (by omega) (am f₀) cq r₀) =
       ((Matrix.of (fun v e=>σ (Wmat a m e v))).submatrix r₀.succAbove (eC∘.inr)).submatrix id π:=by
     ext i j
     simp only [RingHom.mapMatrix_apply,Matrix.map_apply,minorMat,Matrix.submatrix_apply,
       Function.comp_apply,id_eq,Matrix.of_apply,hπSpec j]
     rfl
   have lr:σ (minorMat (by omega) (am f₀) cq r₀).det =
       (Equiv.Perm.sign π:ℤ)•((Matrix.of (fun v e=>σ (Wmat a m e v))).submatrix r₀.succAbove (eC∘.inr)).det:=by
     rw [RingHom.map_det,lp,Matrix.det_permute',zsmul_eq_mul]
   have ia:IsUnit (σ (ap (MvPolynomial (Fin (m+1)) ℂ) (shufSign (by omega) (am f₀) cq)) *
       ((-1:L)^(r₀:ℕ)*σ (minorMat (by omega) (am f₀) cq r₀).det)):=by
     have hu1:IsUnit (σ (ap (MvPolynomial (Fin (m+1)) ℂ) (shufSign (by omega) (am f₀) cq))):=by
       rcases Int.units_eq_one_or (shufSign (by omega) (am f₀) cq) with h|h
       · rw [h,aM,map_one]; exact isUnit_one
       · rw [h,aO,map_neg,map_one]; exact (isUnit_one (M:=L)).neg
     have hu2:IsUnit ((-1:L)^(r₀:ℕ)):=((isUnit_one (M:=L)).neg).pow _
     have hu3:IsUnit (σ (minorMat (by omega) (am f₀) cq r₀).det):=by
       rw [lr]
       rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h
       · rw [h,Units.val_one,one_zsmul]; exact hunit
       · rw [h,Units.val_neg,Units.val_one,neg_one_zsmul]; exact hunit.neg
     exact hu1.mul (hu2.mul hu3)
   rw [← hcm] at ia
   exact isUnit_of_mul_isUnit_right ia
 have mn:diffSym L (Matrix.of (fun v e=>σ (Wmat a (b+2) e v))) (b+1) b ηL=0:=
   diffSym_ηSymMap_zero ha σ
 have ky:ηL=mapSym L S.iE S.iV (b+1) (b+1) (mapSym L S.pE S.pV (b+1) (b+1) ηL):=by
   have hh:=S.homotopy_eq (b+1) (b+1) ηL
   have kr:homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (b+1) (b+1) ηL=0:=by
     apply Subtype.ext; funext f
     have hle:(aa f.1).card≤Fintype.card (Fin (b+1)):=Finset.card_le_univ _
     rw [Fintype.card_fin,f.2] at hle; omega
   dsimp only at hh
   rw [kr,map_zero,mn,map_zero,add_zero] at hh
   exact sub_eq_zero.mp hh.symm
 let c:L:=(mapSym L S.pE S.pV (b+1) (b+1) ηL).1 (topIdx (b+1))
 have mU:=dX L (b+1) (mapSym L S.pE S.pV (b+1) (b+1) ηL)
 have lq:ηL.1 f₀=c*(mapSym L S.iE S.iV (b+1) (b+1) (topGenSym L (b+1))).1 f₀:=by
   have h1:=congrArg (fun z:SymMod L (bJ a m) (eE a m) (b+1) (b+1)=>z.1 f₀) ky
   rw [mU,map_smul] at h1; exact h1
 rw [lq] at hηf0_unit
 exact isUnit_of_mul_isUnit_left hηf0_unit
end PhiWSplitLeaf
end H4Bridge
end MO181518
open Finset Matrix in
theorem cj:OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1.H2:=by
 intro a b ha
 dsimp only
 let m:=b+2
 let K:=m*a
 let R:=MvPolynomial (Fin (m+1)) ℂ
 let E:=Fin (K+b+1)
 let V:=Fin (K+1)
 let I:=Fin (b+1)->E⊕V
 let φR:V->E->R:=fun v e=>MO181518.Wmat a m e v
 let cR:V->R:=MO181518.cStd a m
 let ηR:MO181518.SymMod R E V (b+1) (b+1):=MO181518.ηSym a m (by omega)
 have hηR0:MO181518.diffSym R φR (b+1) b ηR=0:=MO181518.diffSym_ηSym_eq_zero ha (by omega)
 have hθφR:∀e:E,∑v:V,cR v*φR v e=0:=fun e=>by
   have h:=MO181518.Wmat_mul_cStd a m e
   calc ∑v:V,cR v*φR v e=∑v:V,φR v e*cR v:=Finset.sum_congr rfl fun v _=>mul_comm _ _
     _=0:=h
 have jL:(fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
     if h:v.1≤e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R) else 0) =
     Matrix.of φR:=by
   refine Matrix.ext fun v e=>(MO181518.Wmat_eq_M_entry_H4W a b e v).symm
 have lH:(fun f f':I=>∑t:Fin (b+1),match f t,f' t with
    |.inr v,.inl e=>if f'=Function.update f t (.inl e) then
         (-1:R)^#{s:Fin (b+1)|s< t∧(f s).isLeft} *
           (let q:=e.1+1-v.1
            if h:v.1≤e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R) else 0) else 0
    |_,_=>0)=MO181518.Mmat (b:=b) φR:=by
   refine Matrix.ext fun f f'=>Finset.sum_congr rfl fun t _=>?_
   cases f t with
  |inl _=>cases f' t <;> rfl
  |inr v=>
     cases f' t with
    |inr _=>rfl
    |inl e=>
       dsimp only
       by_cases da:f'=Function.update f t (.inl e)
       · rw [if_pos da,if_pos da,← MO181518.Wmat_eq_M_entry_H4W a b e v]
       · rw [if_neg da,if_neg da]
 refine ⟨MO181518.phiW_mat cR b ηR,MO181518.phiW_mat_cStd_isHomogeneous a b,?_,?_⟩
 ·
   intro p u hu
   by_cases hrg:-(b+1:ℤ)≤p∧p≤0
   · rw [if_pos hrg] at hu
     obtain ⟨u₀,rfl⟩:=(MO181518.vec_mem_SL_iff u).mp hu
     let j:ℕ:=(-p).toNat
     have hj:j≤b+1:=by omega
     have hΦu:=MO181518.phiW_mat_symToVec cR b j hj ηR p (by omega) u₀
     refine ⟨?_,?_⟩
     · rw [hΦu]; exact MO181518.homModToMat_mem_IsHomL _
     · change _*MO181518.phiW_mat cR b ηR p (MO181518.symToVec u₀)-_=_
       have gk:∀(M₁:Matrix I I R),M₁=MO181518.Mmat (b:=b) φR->
           (M₁*MO181518.phiW_mat cR b ηR p (MO181518.symToVec u₀) -
             (-1:R)^p.natAbs•(MO181518.phiW_mat cR b ηR p (MO181518.symToVec u₀)*M₁) =
             MO181518.phiW_mat cR b ηR (p+1) (M₁.transpose *ᵥ MO181518.symToVec u₀)):=by
         intro M₁ hM₁; subst hM₁
         rw [hΦu,MO181518.dH_homModToMat φR cR hθφR p]
         by_cases hj0:j=0
         · have hp0:p=0:=by omega
           subst hp0
           have h0:=MO181518.HomModDiff_phiW_Mod_zero R φR cR hθφR b ηR hηR0 u₀
           have oq:MO181518.castHomMod R (by omega:-(((- (0:ℤ)).toNat:ℕ):ℤ)=0)
               (MO181518.phiW_Mod R cR b (- (0:ℤ)).toNat hj ηR u₀) =
               MO181518.phiW_Mod R cR b 0 (Nat.zero_le _) ηR u₀:=rfl
           rw [oq,h0,map_zero]
           dsimp only [MO181518.phiW_mat]; rw [dif_neg (by omega)]; rfl
         · obtain ⟨j',hj'⟩:=Nat.exists_eq_succ_of_ne_zero hj0
           have bt:∀(k:ℕ) (hk:k=j'+1) (hk_le:k≤b+1)
               (w:MO181518.SymMod R E V (b+1) (b+1-k)) (hq:-(k:ℤ)=p),
               MO181518.homModToMat (MO181518.HomModDiff R φR cR hθφR b p
                 (MO181518.castHomMod R hq (MO181518.phiW_Mod R cR b k hk_le ηR w))) =
               MO181518.phiW_mat cR b ηR (p+1) ((MO181518.Mmat (b:=b) φR).transpose *ᵥ MO181518.symToVec w):=by
             intro k hk hk_le w hq; subst hk; subst hq
             have hcm:=MO181518.HomModDiff_phiW_Mod R φR cR hθφR b j' hk_le ηR hηR0 w
             change MO181518.homModToMat (MO181518.HomModDiff R φR cR hθφR b (-((j'+1:ℕ):ℤ))
               (MO181518.phiW_Mod R cR b (j'+1) hk_le ηR w))=_
             rw [hcm]
             have dy:(MO181518.Mmat (b:=b) φR).transpose *ᵥ MO181518.symToVec w =
                 MO181518.symToVec (MO181518.castSymMod R (by omega:(b+1-(j'+1))+1=b+1-j')
                   (MO181518.diffSymDual R φR (b+1) (b+1-(j'+1)) w)):=by
               have h1:=MO181518.Mmat_transpose_mulVec_symToVec φR w
               have h2:∀(k₁ k₂:ℕ) (hk12:k₁=k₂) (z:MO181518.SymMod R E V (b+1) k₁),
                   MO181518.symToVec z=MO181518.symToVec (MO181518.castSymMod R hk12 z):=by
                 intro k₁ k₂ hk12; subst hk12; intro z; rfl
               exact h1.trans (h2 _ _ (by omega) _)
             rw [dy,MO181518.phiW_mat_symToVec cR b j' (by omega) ηR (-((j'+1:ℕ):ℤ)+1) (by omega)]
             congr 1
           exact bt j hj' hj u₀ (by omega)
       exact gk _ lH
   · rw [if_neg hrg,Set.mem_singleton_iff] at hu; subst hu
     refine ⟨?_,?_⟩
     · rw [map_zero]
       exact ⟨fun _ _ _=>rfl,fun _ _ _=>by split_ifs <;> simp,fun _ _ _=>by split_ifs <;> simp,fun _ _=>by simp⟩
     · have h0:∀(M₁:Matrix I I R),M₁*(MO181518.phiW_mat cR b ηR p 0) -
           (-1:R)^p.natAbs•((MO181518.phiW_mat cR b ηR p 0)*M₁) =
           MO181518.phiW_mat cR b ηR (p+1) (M₁.transpose *ᵥ 0):=fun M₁=>by
         simp only [map_zero,Matrix.mul_zero,Matrix.zero_mul,smul_zero,sub_zero,Matrix.mulVec_zero]
       exact h0 _
 ·
   intro L _ _ σ pE iE iV H eC r₀ hp1 hp2 hp3 hp4 hp5 hp6 hp7
   let φL:V->E->L:=fun v e=>σ (φR v e)
   let cL:V->L:=fun v=>σ (cR v)
   let ηL:MO181518.SymMod L E V (b+1) (b+1):=MO181518.ηSymMap (by omega) σ.toRingHom
   have hηL0:MO181518.diffSym L φL (b+1) b ηL=0:=MO181518.diffSym_ηSymMap_zero ha σ.toRingHom
   have hθφL:∀e:E,∑v:V,cL v*φL v e=0:=fun e=>by
     have:=congrArg σ (hθφR e); simpa [φL,cL,map_sum,map_mul] using this
   have hn:Matrix.map (fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
       if h:v.1≤e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R) else 0) σ =
       Matrix.of φL:=by
     rw [jL]; refine Matrix.ext fun v e=>by rw [Matrix.map_apply]; rfl
   have mC:Matrix.map (fun f f':I=>∑t:Fin (b+1),match f t,f' t with
      |.inr v,.inl e=>if f'=Function.update f t (.inl e) then
           (-1:R)^#{s:Fin (b+1)|s< t∧(f s).isLeft} *
             (let q:=e.1+1-v.1
              if h:v.1≤e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(MvPolynomial.X ⟨q,by omega⟩:R) else 0) else 0
      |_,_=>0) σ=MO181518.Mmat (b:=b) φL:=by
     rw [lH]; exact MO181518.Mmat_mapRing_H4W σ.toRingHom φR
   let S:MO181518.SplitModelData L E V (Fin (b+1)) Unit (Matrix.of φL):=
     { pE:=pE,iE:=iE,pV:=fun _=>cL,iV:=iV,H:=H
       hp:=by rwa [hn] at hp1
       hi:=by rwa [hn] at hp2
       hpiE:=hp3,hpiV:=hp4
       hHE:=by rwa [hn] at hp5
       hHV:=by rwa [hn] at hp6 }
   have jT:IsUnit ((Matrix.of φL).submatrix r₀.succAbove (eC∘.inr)).det:=by
     rwa [hn] at hp7
   have hunit_η:IsUnit ((MO181518.mapSym L S.pE S.pV (b+1) (b+1) ηL).1 (MO181518.topIdx (b+1))):=
     MO181518.isUnit_mapSym_ηSymMap_top ha σ.toRingHom S eC r₀ jT
   have fy:∀(N:Matrix I I L),N=MO181518.Mmat (b:=b) φL->
       (∀p≤-2,
         (∀u∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-(p+1)).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘Equiv.swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
           ∀β∈{α:Matrix I I L|MO181518.IsHomL cL p α},
           N.transpose *ᵥ u=0->MO181518.phiW_mat cL b ηL (p+1) u=N*β-(-1:L)^p.natAbs•(β*N)->
           ∃w∈(if -(b+1:ℤ)≤p∧p≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-p).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘Equiv.swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
             u=N.transpose *ᵥ w) ∧
         (∀γ∈{α:Matrix I I L|MO181518.IsHomL cL (p+1) α},
           N*γ-(-1:L)^(p+1).natAbs•(γ*N)=0->
           ∃u∈(if -(b+1:ℤ)≤p+1∧p+1≤0 then {u:I->L|(∀f,#{t|(f t).isLeft}≠b+1-(-(p+1)).toNat->u f=0) ∧
             ∀f (s:Fin b),u (f∘Equiv.swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then -u f else u f} else {0}),
           ∃β∈{α:Matrix I I L|MO181518.IsHomL cL p α},
             N.transpose *ᵥ u=0∧γ=MO181518.phiW_mat cL b ηL (p+1) u+(N*β-(-1:L)^p.natAbs•(β*N)))):=by
     intro N hN; subst hN
     intro p hp
     by_cases hrg1:-(b+1:ℤ)≤p+1
     · let j':ℕ:=(-(p+1)).toNat-1
       have ic:p+1=-((j'+1:ℕ):ℤ):=by omega
       have hj:j'+1≤b+1:=by omega
       have mW:=MO181518.phiW_split_qis L S cL hθφL (fun _=>rfl) p j' ic hj ηL hηL0 hunit_η
       constructor
       · intro u hu β hβ hMu hΦu
         rw [if_pos (by omega:-(b+1:ℤ)≤p+1∧p+1≤0)] at hu
         obtain ⟨u₀,rfl⟩:=(MO181518.vec_mem_SL_iff u).mp hu
         let u₁:MO181518.SymMod L E V (b+1) (b+1-(j'+1)):=MO181518.castSymMod L (by omega) u₀
         have ib:MO181518.symToVec u₀=MO181518.symToVec u₁:=by
           have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁),
               MO181518.symToVec z=MO181518.symToVec (MO181518.castSymMod L hk z):=by
             intro k₁ k₂ hk; subst hk; intro z; rfl
           exact bt _ _ (by omega) u₀
         rw [ib] at hMu hΦu ⊢
         have hdu:(MO181518.castSymMod L (by omega:(b+1-(j'+1))+1=b+1-j')).toLinearMap.comp
             (MO181518.diffSymDual L φL (b+1) (b+1-(j'+1))) u₁=0:=by
           have h1:MO181518.diffSymDual L φL (b+1) (b+1-(j'+1)) u₁=0:=
             MO181518.symToVec_injective (by rw [← MO181518.Mmat_transpose_mulVec_symToVec φL u₁,map_zero]; exact hMu)
           simp [h1]
         let β₀:=MO181518.matToHomMod β hβ
         have hβ_eq:MO181518.homModToMat β₀=β:=MO181518.homModToMat_matToHomMod β hβ
         have hΦ_eq:MO181518.castHomMod L ic.symm (MO181518.phiW_Mod L cL b (j'+1) hj ηL u₁) =
             MO181518.HomModDiff L φL cL hθφL b p β₀:=by
           rw [← MO181518.matToHomMod_homModToMat (MO181518.castHomMod L ic.symm (MO181518.phiW_Mod L cL b (j'+1) hj ηL u₁)),
              ←MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b p β₀)]
           have iR:MO181518.homModToMat (MO181518.castHomMod L ic.symm (MO181518.phiW_Mod L cL b (j'+1) hj ηL u₁)) =
               MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b p β₀):=by
             rw [← MO181518.phiW_mat_symToVec cL b (j'+1) hj ηL (p+1) ic.symm u₁,
                ←MO181518.dH_homModToMat φL cL hθφL p β₀,hβ_eq]
             exact hΦu
           congr 1
         obtain ⟨w₁,hw₁⟩:=mW.2 u₁ β₀ hdu hΦ_eq
         by_cases hlt:j'+1< b+1
         · rw [if_pos (by omega:-(b+1:ℤ)≤p∧p≤0)]
           rw [dif_pos hlt] at hw₁
           have gY:b+1-(j'+2)=b+1-(-p).toNat:=by omega
           let w₀:MO181518.SymMod L E V (b+1) (b+1-(-p).toNat):=MO181518.castSymMod L gY w₁
           refine ⟨MO181518.symToVec w₀,MO181518.symToVec_mem_SL w₀,?_⟩
           have mN:MO181518.symToVec w₀=MO181518.symToVec w₁:=by
             have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁),
                 MO181518.symToVec (MO181518.castSymMod L hk z)=MO181518.symToVec z:=by
               intro k₁ k₂ hk; subst hk; intro z; rfl
             exact bt _ _ gY w₁
           have kT:MO181518.symToVec u₁ =
               MO181518.symToVec (MO181518.diffSymDual L φL (b+1) (b+1-(j'+2)) w₁):=by
             rw [← hw₁]
             simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
             have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁),
                 MO181518.symToVec (MO181518.castSymMod L hk z)=MO181518.symToVec z:=by
               intro k₁ k₂ hk; subst hk; intro z; rfl
             exact bt _ _ (by omega) _
           rw [mN,kT]
           exact (MO181518.Mmat_transpose_mulVec_symToVec φL w₁).symm
         · rw [if_neg (by omega:¬(-(b+1:ℤ)≤p∧p≤0))]
           rw [dif_neg hlt,LinearMap.zero_apply] at hw₁
           refine ⟨0,rfl,?_⟩
           rw [← hw₁,map_zero,Matrix.mulVec_zero]
       · intro γ hγ hdγ
         let γ₀:=MO181518.matToHomMod γ hγ
         have hγ_eq:MO181518.homModToMat γ₀=γ:=MO181518.homModToMat_matToHomMod γ hγ
         have hdγ₀:MO181518.HomModDiff L φL cL hθφL b (p+1) γ₀=0:=by
           have h1:MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b (p+1) γ₀) =
               MO181518.homModToMat (0:MO181518.HomMod L E V cL b (p+1+1)):=by
             rw [← MO181518.dH_homModToMat φL cL hθφL (p+1) γ₀,hγ_eq,map_zero]; exact hdγ
           rw [← MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b (p+1) γ₀),
              ←MO181518.matToHomMod_homModToMat (0:MO181518.HomMod L E V cL b (p+1+1))]
           congr 1
         obtain ⟨u₁,β₀,hdu₁,hγ_dec⟩:=mW.1 γ₀ hdγ₀
         have kV:b+1-(j'+1)=b+1-(-(p+1)).toNat:=by omega
         let u₀:MO181518.SymMod L E V (b+1) (b+1-(-(p+1)).toNat):=MO181518.castSymMod L kV u₁
         have ib:MO181518.symToVec u₀=MO181518.symToVec u₁:=by
           have bt:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁),
               MO181518.symToVec (MO181518.castSymMod L hk z)=MO181518.symToVec z:=by
             intro k₁ k₂ hk; subst hk; intro z; rfl
           exact bt _ _ kV u₁
         have hdu₁':MO181518.diffSymDual L φL (b+1) (b+1-(j'+1)) u₁=0:=by
           apply (MO181518.castSymMod L (by omega:(b+1-(j'+1))+1=b+1-j')).injective
           rw [map_zero]; exact hdu₁
         refine ⟨MO181518.symToVec u₀,?_,MO181518.homModToMat β₀,MO181518.homModToMat_mem_IsHomL β₀,?_,?_⟩
         · rw [if_pos (by omega:-(b+1:ℤ)≤p+1∧p+1≤0)]
           exact MO181518.symToVec_mem_SL u₀
         · rw [ib]
           change (MO181518.Mmat (b:=b) φL).transpose.mulVecLin (MO181518.symToVec u₁)=0
           rw [MO181518.Mmat_transpose_mulVec_symToVec,hdu₁',map_zero]
         · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at hγ_dec
           rw [ib,MO181518.phiW_mat_symToVec cL b (j'+1) hj ηL (p+1) ic.symm u₁,
               MO181518.dH_homModToMat φL cL hθφL p β₀,← map_add,hγ_dec,hγ_eq]
     · have hex:=MO181518.HomMod_split_exact_below L S cL hθφL (fun _=>rfl) p (by omega)
       constructor
       · intro u hu β hβ hMu hΦu
         rw [if_neg (by omega:¬(-(b+1:ℤ)≤p+1∧p+1≤0)),Set.mem_singleton_iff] at hu
         rw [if_neg (by omega:¬(-(b+1:ℤ)≤p∧p≤0))]
         exact ⟨0,rfl,by rw [hu,Matrix.mulVec_zero]⟩
       · intro γ hγ hdγ
         let γ₀:=MO181518.matToHomMod γ hγ
         have hγ_eq:MO181518.homModToMat γ₀=γ:=MO181518.homModToMat_matToHomMod γ hγ
         have hdγ₀:MO181518.HomModDiff L φL cL hθφL b (p+1) γ₀=0:=by
           have h1:MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b (p+1) γ₀) =
               MO181518.homModToMat (0:MO181518.HomMod L E V cL b (p+1+1)):=by
             rw [← MO181518.dH_homModToMat φL cL hθφL (p+1) γ₀,hγ_eq,map_zero]; exact hdγ
           rw [← MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b (p+1) γ₀),
              ←MO181518.matToHomMod_homModToMat (0:MO181518.HomMod L E V cL b (p+1+1))]
           congr 1
         obtain ⟨_,β₀,_,hγ_dec⟩:=hex.1 γ₀ hdγ₀
         rw [LinearMap.zero_apply,zero_add] at hγ_dec
         refine ⟨0,by rw [if_neg (by omega)]; rfl,MO181518.homModToMat β₀,MO181518.homModToMat_mem_IsHomL β₀,
           by simp,?_⟩
         rw [map_zero,zero_add,MO181518.dH_homModToMat φL cL hθφL p β₀,hγ_dec,hγ_eq]
   intro p hp
   have hq:=fy _ mC p hp
   refine ⟨fun u hu β hβ hMu hΦu=>hq.1 u hu β hβ hMu ?_,fun γ hγ hdγ=>?_⟩
   · rw [← MO181518.phiW_mat_sum_single σ cR b ηR ηL (fun _=>rfl) (p+1) u]; exact hΦu
   · obtain ⟨u,hu,β,hβ,hMu,hγ_eq⟩:=hq.2 γ hγ hdγ
     refine ⟨u,hu,β,hβ,hMu,?_⟩
     rw [MO181518.phiW_mat_sum_single σ cR b ηR ηL (fun _=>rfl) (p+1) u]; exact hγ_eq
end OMACombCase2
theorem OMA.solution:OMA.R_mo_181518_R1_H2_R1_H4_R1.H2:=
 OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1.main OMACombCase1.ck OMACombCase2.cj
