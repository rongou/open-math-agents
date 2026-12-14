import OMAReductions.R_mo_181518_R1_H2_R1_H4_R1
import Mathlib

/-Combined proof assembled from the merged child components.Credits to the original authors.-/

open MvPolynomial Finset Function Equiv Matrix

namespace OMA.R_mo_181518_R1_H2_R1_H4_R1_H1_R1

def H1:Prop:=
 ∀a b:ℕ,1≤ a→∀k:Fin (b+3),∀(𝔪:Ideal (MvPolynomial (Fin (b+2)) ℂ)) [𝔪.IsMaximal], let m:=b+2;let K:=m*a;let R:=MvPolynomial (Fin (m+1)) ℂ;let A:=MvPolynomial (Fin m) ℂ
 let L:=Localization 𝔪.primeCompl
 let σ:R→ₐ[ℂ] L:=(IsScalarTower.toAlgHom ℂ A L).comp (aeval (k.insertNth (α:=fun _=>A) 1 X))
 let W:Matrix (Fin (K+1)) (Fin (K+b+1)) L:=fun v e=>let q:=e.1+1-v.1
   if h:v.1≤ e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0
 let pV:Matrix Unit (Fin (K+1)) L:=fun _ v=>σ (((∑j,Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1)
 ∃(pE:Matrix (Fin (b+1)) (Fin (K+b+1)) L) (iE:Matrix (Fin (K+b+1)) (Fin (b+1)) L)
   (iV:Matrix (Fin (K+1)) Unit L) (H:Matrix (Fin (K+b+1)) (Fin (K+1)) L), pV*W=0∧W*iE=0∧pE*iE=1∧pV*iV=1∧H*W+iE*pE=1∧W*H+iV*pV=1

def H2:Prop:=
 ∀a b:ℕ,1≤ a→ let m:=b+2;let K:=m*a;let R:=MvPolynomial (Fin (m+1)) ℂ
 let F:=Fin (b+1);let E:=Fin (K+b+1);let V:=Fin (K+1);let I:=F→ E⊕V;let Q:=Matrix
 let lc (f:I):=#{t| (f t).isLeft}
 let W:Q V E R:=fun v e=>let q:=e.1+1-v.1
   if h:v.1≤ e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0
 let M:Q I I R:=fun f f'=>∑t,match f t,f' t with
 | .inr v,.inl e=>if f'=update f t (.inl e) then (-1)^#{s| s< t∧(f s).isLeft}*W v e else 0| _,_=>0
 let cR (v:V):=((∑j,Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1
 let P {T:Type} [CommRing T] (u:I→ T):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f
 let S {T} [CommRing T] (p:ℤ):=if-(b+1:ℤ)≤ p∧p≤ 0 then {u:I→ T| (∀f,lc f≠(-p).toNat→ u f=0)∧P u} else {0}
 let J {T} [CommRing T] (c:V→ T) (q:ℤ):={α:Q I I T| (∀f' f,(lc f':ℤ)≠lc f-q→ α f' f=0)∧(∀f,P (α · f))∧(∀f',P (α f'))∧∀f g,∑v,c v*α (Fin.cons (.inr v) g) f=0}
 let d {T} [CommRing T] (N:Q I I T) (q:ℤ) α:=N*α-(-1:T)^q.natAbs•(α*N)
 ∃Φ:ℤ→ (I→ R)→ₗ[R] Q I I R,(∀p f f' g,(Φ p (Pi.single f 1) f' g).IsHomogeneous ((b+1)*a))∧ (∀p u,u∈S p→ Φ p u∈J cR p∧d M p (Φ p u)=Φ (p+1) (M*ᵥ u))∧ ∀(L:Type) [CommRing L] [Algebra ℂ L] (σ:R→ₐ[ℂ] L) (pE:Q F E L) (iE:Q E F L) (iV:Q V Unit L) (H:Q E V L), let Z:=W.map σ;let N:=M.map σ;let c:=σ∘cR;let v:Q Unit V L:=fun _=>c
 let G q (u:I→ L):=∑f,u f•(Φ q (Pi.single f 1)).map σ
 v*Z=0→ Z*iE=0→ pE*iE=1→ v*iV=1→ H*Z+iE*pE=1→ Z*H+iV*v=1→ ∀p≤-2,(∀u∈S (p+1),∀β∈J c p,N*ᵥ u=0→ G (p+1) u=d N p β→∃w∈S p,u=N*ᵥ w)∧ (∀γ∈J c (p+1),d N (p+1) γ=0→∃u∈S (p+1),∃β∈J c p,N*ᵥ u=0∧γ=G (p+1) u+d N p β)

lemma loc_clear_fin {A:Type} [CommRing A] {ι:Type} [Fintype ι]
   (𝔪:Ideal A) [𝔪.IsPrime] (v:ι→ Localization 𝔪.primeCompl):
   ∃s:𝔪.primeCompl,∃w:ι→ A,∀i,algebraMap A (Localization 𝔪.primeCompl) (w i)=algebraMap A (Localization 𝔪.primeCompl) s.1*v i:=by
 classical
 have h1:∀i:ι,∃p:A×𝔪.primeCompl,v i=IsLocalization.mk' (Localization 𝔪.primeCompl) p.1 p.2:=fun i=>by
   obtain ⟨⟨a,s⟩,h⟩:=IsLocalization.mk'_surjective 𝔪.primeCompl (v i)
   exact ⟨(a,s),h.symm⟩
 let aOf:ι→ A:=fun i=>(Classical.choose (h1 i)).1
 let sOf:ι→ 𝔪.primeCompl:=fun i=>(Classical.choose (h1 i)).2
 have hspec:∀i,v i=IsLocalization.mk' (Localization 𝔪.primeCompl) (aOf i) (sOf i):=
   fun i=>Classical.choose_spec (h1 i)
 let s:𝔪.primeCompl:=∏j:ι,sOf j
 let w:ι→ A:=fun i=>(∏j∈univ.erase i,(sOf j).1)*aOf i
 refine ⟨s,w,fun i=>?_⟩
 rw [hspec i]
 have hs:s.1=(∏j∈univ.erase i,(sOf j).1)*(sOf i).1:=by
   have:s.1=∏j:ι,(sOf j).1:=by simp [s]
   rw [this,←prod_erase_mul univ (fun j=>(sOf j).1) (mem_univ i)]
 dsimp only [w]
 rw [map_mul,hs,map_mul,mul_assoc,IsLocalization.mk'_spec' (Localization 𝔪.primeCompl)]

lemma loc_annih_fin {A:Type} [CommRing A] {ι:Type} [Fintype ι]
   (𝔪:Ideal A) [𝔪.IsPrime] (e:ι→ A) (h0:∀i,algebraMap A (Localization 𝔪.primeCompl) (e i)=0):
   ∃t:𝔪.primeCompl,∀i,t.1*e i=0:=by
 classical
 have h1:∀i:ι,∃t:𝔪.primeCompl,t.1*e i=0:=fun i=>by
   obtain ⟨t,ht⟩:=(IsLocalization.map_eq_zero_iff 𝔪.primeCompl (Localization 𝔪.primeCompl) (e i)).mp (h0 i)
   exact ⟨t,by simpa [mul_comm] using ht⟩
 let tOf:ι→ 𝔪.primeCompl:=fun i=>Classical.choose (h1 i)
 have htSpec:∀i,(tOf i).1*e i=0:=fun i=>Classical.choose_spec (h1 i)
 refine ⟨∏j:ι,tOf j,fun i=>?_⟩
 have ht:(∏j:ι,tOf j:𝔪.primeCompl).1=(∏j∈univ.erase i,(tOf j).1)*(tOf i).1:=by
   have h1:(∏j:ι,tOf j:𝔪.primeCompl).1=∏j:ι,(tOf j).1:=by simp
   rw [h1,←prod_erase_mul univ (fun j=>(tOf j).1) (mem_univ i)]
 rw [ht,mul_assoc,htSpec i,mul_zero]

lemma qis_of_localized_mat
   {A:Type} [CommRing A] (b K:ℕ) (targetLeft:ℤ→ ℕ)
   (MA DA:Matrix (Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)) (Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)) A)
   (cA:Fin (K+1)→ A)
   (Φ0:ℤ→ (Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1))→ Matrix (Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)) (Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)) A)
   (hloc:∀(𝔪:Ideal A) [𝔪.IsMaximal], let L:=Localization 𝔪.primeCompl
     let ι:A→+*L:=algebraMap A L
     let I:=Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)
     let ML:Matrix I I L:=MA.map ι
     let DL:Matrix I I L:=DA.map ι
     let cL:Fin (K+1)→ L:=ι∘cA
     let ΦL:ℤ→ (I→ L)→ Matrix I I L:=fun q u=>∑f,u f•(Φ0 q f).map ι
     let P (u:I→ L):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f
     let SL (p:ℤ):Set (I→ L):=if-(b+1:ℤ)≤ p∧p≤ 0 then {u| (∀f,#{t| (f t).isLeft}≠targetLeft p→ u f=0)∧P u} else {0}
     let HL (q:ℤ):Set (Matrix I I L):={α| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-q→ α f' f=0)∧ (∀f,P (α · f))∧(∀f',P (α f'))∧∀f g,∑v,cL v*α (Fin.cons (.inr v) g) f=0}
     let dH (q:ℤ) (α:Matrix I I L):=ML*α-(-1:L)^q.natAbs•(α*ML)
     ∀p≤-2, (∀u β,u∈SL (p+1)→ β∈HL p→ DL*ᵥ u=0→ ΦL (p+1) u=dH p β→∃w∈SL p,u=DL*ᵥ w)∧ (∀γ∈HL (p+1),dH (p+1) γ=0→∃u∈SL (p+1),∃β∈HL p,DL*ᵥ u=0∧γ=ΦL (p+1) u+dH p β)):
   let I:=Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)
   let ΦA:ℤ→ (I→ A)→ Matrix I I A:=fun q u=>∑f,u f•Φ0 q f
   let P (u:I→ A):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f
   let SA (p:ℤ):Set (I→ A):=if-(b+1:ℤ)≤ p∧p≤ 0 then {u| (∀f,#{t| (f t).isLeft}≠targetLeft p→ u f=0)∧P u} else {0}
   let HA (q:ℤ):Set (Matrix I I A):={α| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-q→ α f' f=0)∧ (∀f,P (α · f))∧(∀f',P (α f'))∧∀f g,∑v,cA v*α (Fin.cons (.inr v) g) f=0}
   let dA (q:ℤ) (α:Matrix I I A):=MA*α-(-1:A)^q.natAbs•(α*MA)
   ∀p≤-2, (∀u β,u∈SA (p+1)→ β∈HA p→ DA*ᵥ u=0→ ΦA (p+1) u=dA p β→∃w∈SA p,u=DA*ᵥ w)∧ (∀γ∈HA (p+1),dA (p+1) γ=0→∃u∈SA (p+1),∃β∈HA p,DA*ᵥ u=0∧γ=ΦA (p+1) u+dA p β):=by
 classical
 dsimp only
 let I:=Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)
 let ΦA:ℤ→ (I→ A)→ Matrix I I A:=fun q u=>∑f,u f•Φ0 q f
 let PA (u:I→ A):=∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f
 let SA (p:ℤ):Set (I→ A):=if-(b+1:ℤ)≤ p∧p≤ 0 then {u| (∀f,#{t| (f t).isLeft}≠targetLeft p→ u f=0)∧PA u} else {0}
 let HA (q:ℤ):Set (Matrix I I A):={α| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-q→ α f' f=0)∧ (∀f,PA (α · f))∧(∀f',PA (α f'))∧∀f g,∑v,cA v*α (Fin.cons (.inr v) g) f=0}
 let dA (q:ℤ) (α:Matrix I I A):=MA*α-(-1:A)^q.natAbs•(α*MA)
 have hSA_zero:∀q,(0:I→ A)∈SA q:=fun q=>by
   dsimp only [SA];split_ifs
   · exact ⟨fun _ _=>rfl,fun _ _=>by split_ifs<;>simp⟩
   · rfl
 have hSA_add:∀q u₁ u₂,u₁∈SA q→ u₂∈SA q→ u₁+u₂∈SA q:=fun q u₁ u₂ hu₁ hu₂=>by
   dsimp only [SA] at hu₁ hu₂⊢;split_ifs at hu₁ hu₂⊢
   · refine ⟨fun f hf=>by simp [hu₁.1 f hf,hu₂.1 f hf],fun f s=>?_⟩
     simp only [Pi.add_apply,hu₁.2 f s,hu₂.2 f s];split_ifs<;>ring
   · rw [Set.mem_singleton_iff] at hu₁ hu₂⊢;rw [hu₁,hu₂,add_zero]
 have hSA_smul:∀q (r:A) u,u∈SA q→ r•u∈SA q:=fun q r u hu=>by
   dsimp only [SA] at hu⊢;split_ifs at hu⊢
   · refine ⟨fun f hf=>by simp [hu.1 f hf],fun f s=>?_⟩
     simp only [Pi.smul_apply,smul_eq_mul,hu.2 f s];split_ifs<;>ring
   · rw [Set.mem_singleton_iff] at hu⊢;rw [hu,smul_zero]
 have hHA_zero:∀q,(0:Matrix I I A)∈HA q:=fun q=>
   ⟨fun _ _ _=>rfl,fun _ _ _=>by split_ifs<;>simp,fun _ _ _=>by split_ifs<;>simp,fun _ _=>by simp⟩
 have hHA_add:∀q α₁ α₂,α₁∈HA q→ α₂∈HA q→ α₁+α₂∈HA q:=fun q α₁ α₂ hα₁ hα₂=>
   ⟨fun f' f h=>by simp [hα₁.1 f' f h,hα₂.1 f' f h], fun f f' s=>by simp only [Matrix.add_apply,hα₁.2.1 f f' s,hα₂.2.1 f f' s];split_ifs<;>ring, fun f' f s=>by simp only [Matrix.add_apply,hα₁.2.2.1 f' f s,hα₂.2.2.1 f' f s];split_ifs<;>ring, fun f g=>by simp only [Matrix.add_apply,mul_add,sum_add_distrib,hα₁.2.2.2 f g,hα₂.2.2.2 f g,add_zero]⟩
 have hHA_smul:∀q (r:A) α,α∈HA q→ r•α∈HA q:=fun q r α hα=>
   ⟨fun f' f h=>by simp [hα.1 f' f h], fun f f' s=>by simp only [Matrix.smul_apply,smul_eq_mul,hα.2.1 f f' s];split_ifs<;>ring, fun f' f s=>by simp only [Matrix.smul_apply,smul_eq_mul,hα.2.2.1 f' f s];split_ifs<;>ring, fun f g=>by
      calc∑v,cA v*(r•α) (Fin.cons (.inr v) g) f
          =r*∑v,cA v*α (Fin.cons (.inr v) g) f:=by
            rw [mul_sum];refine sum_congr rfl fun v _=>by simp [smul_eq_mul];ring
        _=0:=by rw [hα.2.2.2 f g,mul_zero]⟩
 have hΦA_add:∀q u₁ u₂,ΦA q (u₁+u₂)=ΦA q u₁+ΦA q u₂:=fun q u₁ u₂=>by
   dsimp only [ΦA];simp only [Pi.add_apply,add_smul,sum_add_distrib]
 have hΦA_smul:∀q (r:A) u,ΦA q (r•u)=r•ΦA q u:=fun q r u=>by
   dsimp only [ΦA];simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]
 have hdA_add:∀q α₁ α₂,dA q (α₁+α₂)=dA q α₁+dA q α₂:=fun q α₁ α₂=>by
   dsimp only [dA];rw [Matrix.mul_add,Matrix.add_mul,smul_add];abel
 have hdA_smul:∀q (r:A) α,dA q (r•α)=r•dA q α:=fun q r α=>by
   dsimp only [dA];rw [Matrix.mul_smul,smul_mul,smul_comm _ r,smul_sub]
 intro p hp
 constructor
 · --Injectivity on`H^{p+1}`
   intro u β hu hβ hDu hΦu
   let J:Ideal A:=
     {carrier:={s:A| ∃w∈SA p,s•u=DA*ᵥ w}
      add_mem':=fun {s₁ s₂} ⟨w₁,hw₁,he₁⟩ ⟨w₂,hw₂,he₂⟩=>
         ⟨w₁+w₂,hSA_add p w₁ w₂ hw₁ hw₂,by rw [add_smul,he₁,he₂,mulVec_add]⟩
      zero_mem':=⟨0,hSA_zero p,by simp⟩
      smul_mem':=fun r {s} ⟨w,hw,he⟩=>
         ⟨r•w,hSA_smul p r w hw,by rw [smul_eq_mul,mul_smul,he,mulVec_smul]⟩}
   have hJ_top:J=⊤:=by
     by_contra hne
     obtain ⟨𝔪,hmax,hle⟩:=Ideal.exists_le_maximal J hne
     let L:=Localization 𝔪.primeCompl
     let ι:A→+*L:=algebraMap A L
     let ML:Matrix I I L:=MA.map ι
     let DL:Matrix I I L:=DA.map ι
     let cL:Fin (K+1)→ L:=ι∘cA
     let ΦL:ℤ→ (I→ L)→ Matrix I I L:=fun q v=>∑f,v f•(Φ0 q f).map ι
     let dL (q:ℤ) (α:Matrix I I L):=ML*α-(-1:L)^q.natAbs•(α*ML)
     have hDm:∀v:I→ A,DL*ᵥ (ι∘v)=ι∘(DA*ᵥ v):=fun v=>by
       funext f';change∑f,ι (DA f' f)*ι (v f)=ι (∑f,DA f' f*v f)
       rw [map_sum];refine sum_congr rfl fun f _=>(map_mul ι _ _).symm
     have hdLm:∀q (α:Matrix I I A),dL q (α.map ι)=(dA q α).map ι:=fun q α=>by
       ext f' f
       simp only [dL,dA,ML,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul, map_sub,map_mul,map_pow,map_neg,map_one,Matrix.mul_apply,map_sum]
     have hΦm:∀q (v:I→ A),ΦL q (ι∘v)=(ΦA q v).map ι:=fun q v=>by
       ext f' f
       simp only [ΦL,ΦA,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul, map_sum,map_mul,Function.comp_apply]
     have huL:(ι∘u)∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {v:I→ L| (∀f,#{t| (f t).isLeft}≠targetLeft (p+1)→ v f=0)∧ ∀f (s:Fin b),v (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-v f else v f} else {0}):=by
       split_ifs at hu⊢
       · refine ⟨fun f hf=>by simp [Function.comp_apply,hu.1 f hf],fun f s=>?_⟩
         simp only [Function.comp_apply,hu.2 f s];split_ifs<;>simp
       · rw [Set.mem_singleton_iff] at hu⊢;funext f;simp [hu]
     have hβL:β.map ι∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-p→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,cL v*α (Fin.cons (.inr v) g) f=0}:=
       ⟨fun f' f h=>by simp [Matrix.map_apply,hβ.1 f' f h], fun f f' s=>by simp only [Matrix.map_apply,hβ.2.1 f f' s];split_ifs<;>simp, fun f' f s=>by simp only [Matrix.map_apply,hβ.2.2.1 f' f s];split_ifs<;>simp, fun f g=>by
          have:=congrArg ι (hβ.2.2.2 f g)
          simpa [map_sum,map_mul,cL,Function.comp_apply] using this⟩
     have hDuL:DL*ᵥ (ι∘u)=0:=by rw [hDm u,hDu];funext f;exact map_zero ι
     have hΦuL:ΦL (p+1) (ι∘u)=dL p (β.map ι):=
       (hΦm (p+1) u).trans ((congrArg (Matrix.map · ι) hΦu).trans (hdLm p β).symm)
     obtain ⟨wL,hwL,hu_eq⟩:=(hloc 𝔪 p hp).1 (ι∘u) (β.map ι) huL hβL hDuL hΦuL
     dsimp only at hwL
     obtain ⟨s,w₀,hw₀⟩:=loc_clear_fin 𝔪 wL
     let errType:=(I⊕(I×Fin b))⊕I
     let err:errType→ A:=fun x=>match x with
       | .inl (.inl f)=>if-(b+1:ℤ)≤ p∧p≤ 0 then (if#{t| (f t).isLeft}≠targetLeft p then w₀ f else 0) else w₀ f
       | .inl (.inr (f,s'))=>w₀ (f∘swap s'.castSucc s'.succ)- (if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then-w₀ f else w₀ f)
       | .inr f=>s.1*u f-(DA*ᵥ w₀) f
     have herr0:∀x,ι (err x)=0:=fun x=>by
       cases x with
       | inl x=>
         cases x with
         | inl f=>
           dsimp only [err]
           split_ifs with hrg hne
           · rw [if_pos hrg] at hwL;rw [hw₀ f,hwL.1 f hne,mul_zero]
           · exact map_zero ι
           · rw [if_neg hrg,Set.mem_singleton_iff] at hwL;rw [hw₀ f,hwL,Pi.zero_apply,mul_zero]
         | inr fs=>
           rcases fs with ⟨f,s'⟩
           dsimp only [err];rw [map_sub]
           by_cases hrg:-(b+1:ℤ)≤ p∧p≤ 0
           · rw [if_pos hrg] at hwL
             have hs':wL (f∘swap s'.castSucc s'.succ)= if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then-wL f else wL f:=hwL.2 f s'
             rw [hw₀]
             by_cases hb:(f s'.castSucc).isLeft∧(f s'.succ).isLeft
             · rw [if_pos hb,map_neg,hw₀ f];rw [if_pos hb] at hs';rw [hs'];ring
             · rw [if_neg hb,hw₀ f];rw [if_neg hb] at hs';rw [hs'];ring
           · rw [if_neg hrg,Set.mem_singleton_iff] at hwL
             have h1:ι (w₀ (f∘swap s'.castSucc s'.succ))=0:=by rw [hw₀,hwL,Pi.zero_apply,mul_zero]
             have h2:ι (w₀ f)=0:=by rw [hw₀,hwL,Pi.zero_apply,mul_zero]
             rw [h1,zero_sub]
             split_ifs
             · rw [map_neg,h2,neg_zero,neg_zero]
             · rw [h2,neg_zero]
       | inr f=>
         dsimp only [err];rw [map_sub,map_mul]
         have hDw:ι ((DA*ᵥ w₀) f)=ι s.1*(DL*ᵥ wL) f:=by
           have h1:(DL*ᵥ (ι∘w₀)) f=ι ((DA*ᵥ w₀) f):=congrFun (hDm w₀) f
           rw [←h1]
           change∑g,DL f g*ι (w₀ g)=ι s.1*∑g,DL f g*wL g
           rw [mul_sum];refine sum_congr rfl fun g _=>by rw [hw₀ g];ring
         rw [hDw,←hu_eq];dsimp only [Function.comp_apply];ring
     obtain ⟨t,ht⟩:=loc_annih_fin 𝔪 err herr0
     have hts_mem:(t*s).1∈J:=by
       refine ⟨t.1•w₀,?_,?_⟩
       · dsimp only [SA];split_ifs with hrg
         · refine ⟨fun f hf=>?_,fun f s'=>?_⟩
           · have h0:=ht (.inl (.inl f));simp only [err,if_pos hrg,if_pos hf] at h0
             simpa [Pi.smul_apply,smul_eq_mul] using h0
           · have h0:=ht (.inl (.inr (f,s')));simp only [err] at h0
             simp only [Pi.smul_apply,smul_eq_mul];split_ifs at h0⊢<;>linear_combination h0
         · rw [Set.mem_singleton_iff];funext f
           have h0:=ht (.inl (.inl f));simp only [err,if_neg hrg] at h0
           simpa [Pi.smul_apply,smul_eq_mul] using h0
       · funext f
         have h0:=ht (.inr f);simp only [err] at h0
         change (t.1*s.1)*u f=(DA*ᵥ (t.1•w₀)) f
         rw [mulVec_smul,Pi.smul_apply,smul_eq_mul];linear_combination h0
     exact (t*s).2 (hle hts_mem)
   have h1J:(1:A)∈J:=hJ_top.symm▸Submodule.mem_top
   rcases h1J with ⟨w,hw,he⟩
   rw [one_smul] at he
   exact ⟨w,hw,he⟩
 · --Surjectivity on`H^{p+1}`
   intro γ hγ hdγ
   let J:Ideal A:=
     {carrier:={s:A| ∃u∈SA (p+1),∃β∈HA p,DA*ᵥ u=0∧s•γ=ΦA (p+1) u+dA p β}
      add_mem':=fun {s₁ s₂} ⟨u₁,hu₁,β₁,hβ₁,hDu₁,he₁⟩ ⟨u₂,hu₂,β₂,hβ₂,hDu₂,he₂⟩=>
         ⟨u₁+u₂,hSA_add (p+1) u₁ u₂ hu₁ hu₂,β₁+β₂,hHA_add p β₁ β₂ hβ₁ hβ₂, by rw [mulVec_add,hDu₁,hDu₂,add_zero], by rw [add_smul,he₁,he₂,hΦA_add,hdA_add];abel⟩
      zero_mem':=⟨0,hSA_zero (p+1),0,hHA_zero p,by simp,by simp [ΦA,dA]⟩
      smul_mem':=fun r {s} ⟨u,hu,β,hβ,hDu,he⟩=>
         ⟨r•u,hSA_smul (p+1) r u hu,r•β,hHA_smul p r β hβ, by rw [mulVec_smul,hDu,smul_zero], by rw [smul_eq_mul,mul_smul,he,smul_add,hΦA_smul,hdA_smul]⟩}
   have hJ_top:J=⊤:=by
     by_contra hne
     obtain ⟨𝔪,hmax,hle⟩:=Ideal.exists_le_maximal J hne
     let L:=Localization 𝔪.primeCompl
     let ι:A→+*L:=algebraMap A L
     let ML:Matrix I I L:=MA.map ι
     let DL:Matrix I I L:=DA.map ι
     let cL:Fin (K+1)→ L:=ι∘cA
     let ΦL:ℤ→ (I→ L)→ Matrix I I L:=fun q v=>∑f,v f•(Φ0 q f).map ι
     let dL (q:ℤ) (α:Matrix I I L):=ML*α-(-1:L)^q.natAbs•(α*ML)
     have hDm:∀v:I→ A,DL*ᵥ (ι∘v)=ι∘(DA*ᵥ v):=fun v=>by
       funext f';change∑f,ι (DA f' f)*ι (v f)=ι (∑f,DA f' f*v f)
       rw [map_sum];refine sum_congr rfl fun f _=>(map_mul ι _ _).symm
     have hdLm:∀q (α:Matrix I I A),dL q (α.map ι)=(dA q α).map ι:=fun q α=>by
       ext f' f
       simp only [dL,dA,ML,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul, map_sub,map_mul,map_pow,map_neg,map_one,Matrix.mul_apply,map_sum]
     have hΦm:∀q (v:I→ A),ΦL q (ι∘v)=(ΦA q v).map ι:=fun q v=>by
       ext f' f
       simp only [ΦL,ΦA,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul, map_sum,map_mul,Function.comp_apply]
     have hγL:γ.map ι∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-(p+1)→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,cL v*α (Fin.cons (.inr v) g) f=0}:=
       ⟨fun f' f h=>by simp [Matrix.map_apply,hγ.1 f' f h], fun f f' s=>by simp only [Matrix.map_apply,hγ.2.1 f f' s];split_ifs<;>simp, fun f' f s=>by simp only [Matrix.map_apply,hγ.2.2.1 f' f s];split_ifs<;>simp, fun f g=>by
          have:=congrArg ι (hγ.2.2.2 f g)
          simpa [map_sum,map_mul,cL,Function.comp_apply] using this⟩
     have hdγL:dL (p+1) (γ.map ι)=0:=by
       rw [hdLm (p+1) γ,show dA (p+1) γ=0 from hdγ];ext f' f;exact map_zero ι
     obtain ⟨uL,huL,βL,hβL,hDuL,hγ_eq⟩:=(hloc 𝔪 p hp).2 (γ.map ι) hγL hdγL
     dsimp only at huL hβL hγ_eq
     obtain ⟨s,uv₀,huv₀⟩:=loc_clear_fin 𝔪 (Sum.elim uL (fun x:I×I=>βL x.1 x.2))
     let u₀:I→ A:=fun f=>uv₀ (.inl f)
     let β₀:Matrix I I A:=of fun f' f=>uv₀ (.inr (f',f))
     have hu₀:∀f,ι (u₀ f)=ι s.1*uL f:=fun f=>huv₀ (.inl f)
     have hβ₀:∀f' f,ι (β₀ f' f)=ι s.1*βL f' f:=fun f' f=>huv₀ (.inr (f',f))
     let errType:=((I⊕(I×Fin b))⊕((I×I)⊕((I×I×Fin b)⊕(I×I×Fin b)⊕(I×(Fin b→ Fin (K+b+1)⊕Fin (K+1))))))⊕(I⊕(I×I))
     let err:errType→ A:=fun x=>match x with
       | .inl (.inl (.inl f))=>if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then (if#{t| (f t).isLeft}≠targetLeft (p+1) then u₀ f else 0) else u₀ f
       | .inl (.inl (.inr (f,s')))=>u₀ (f∘swap s'.castSucc s'.succ)- (if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then-u₀ f else u₀ f)
       | .inl (.inr (.inl (f',f)))=>if (#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-p then β₀ f' f else 0
       | .inl (.inr (.inr (.inl (f,f',s'))))=>β₀ (f'∘swap s'.castSucc s'.succ) f- (if (f' s'.castSucc).isLeft∧(f' s'.succ).isLeft then-β₀ f' f else β₀ f' f)
       | .inl (.inr (.inr (.inr (.inl (f',f,s')))))=>β₀ f' (f∘swap s'.castSucc s'.succ)- (if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then-β₀ f' f else β₀ f' f)
       | .inl (.inr (.inr (.inr (.inr (f,g)))))=>∑v,cA v*β₀ (Fin.cons (.inr v) g) f
       | .inr (.inl f)=>(DA*ᵥ u₀) f
       | .inr (.inr (f',f))=>s.1*γ f' f-(ΦA (p+1) u₀+dA p β₀) f' f
     have herr0:∀x,ι (err x)=0:=fun x=>by
       rcases x with (⟨f| ⟨f,s'⟩⟩| ⟨⟨f',f⟩| ⟨⟨f,f',s'⟩| ⟨⟨f',f,s'⟩| ⟨f,g⟩⟩⟩⟩)| (f| ⟨f',f⟩)
       · dsimp only [err]
         split_ifs with hrg hne
         · rw [if_pos hrg] at huL;rw [hu₀ f,huL.1 f hne,mul_zero]
         · exact map_zero ι
         · rw [if_neg hrg,Set.mem_singleton_iff] at huL;rw [hu₀ f,huL,Pi.zero_apply,mul_zero]
       · dsimp only [err];rw [map_sub]
         by_cases hrg:-(b+1:ℤ)≤ p+1∧p+1≤ 0
         · rw [if_pos hrg] at huL
           have hs':uL (f∘swap s'.castSucc s'.succ)= if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then-uL f else uL f:=huL.2 f s'
           rw [hu₀]
           by_cases hb:(f s'.castSucc).isLeft∧(f s'.succ).isLeft
           · rw [if_pos hb,map_neg,hu₀ f];rw [if_pos hb] at hs';rw [hs'];ring
           · rw [if_neg hb,hu₀ f];rw [if_neg hb] at hs';rw [hs'];ring
         · rw [if_neg hrg,Set.mem_singleton_iff] at huL
           have h1:ι (u₀ (f∘swap s'.castSucc s'.succ))=0:=by rw [hu₀,huL,Pi.zero_apply,mul_zero]
           have h2:ι (u₀ f)=0:=by rw [hu₀,huL,Pi.zero_apply,mul_zero]
           rw [h1,zero_sub]
           split_ifs
           · rw [map_neg,h2,neg_zero,neg_zero]
           · rw [h2,neg_zero]
       · dsimp only [err];split_ifs with hne
         · rw [hβ₀ f' f,hβL.1 f' f hne,mul_zero]
         · exact map_zero ι
       · dsimp only [err];rw [map_sub,hβ₀]
         have hs':βL (f'∘swap s'.castSucc s'.succ) f= if (f' s'.castSucc).isLeft∧(f' s'.succ).isLeft then-βL f' f else βL f' f:=hβL.2.1 f f' s'
         by_cases hb:(f' s'.castSucc).isLeft∧(f' s'.succ).isLeft
         · rw [if_pos hb,map_neg,hβ₀];rw [if_pos hb] at hs';rw [hs'];ring
         · rw [if_neg hb,hβ₀];rw [if_neg hb] at hs';rw [hs'];ring
       · dsimp only [err];rw [map_sub,hβ₀]
         have hs':βL f' (f∘swap s'.castSucc s'.succ)= if (f s'.castSucc).isLeft∧(f s'.succ).isLeft then-βL f' f else βL f' f:=hβL.2.2.1 f' f s'
         by_cases hb:(f s'.castSucc).isLeft∧(f s'.succ).isLeft
         · rw [if_pos hb,map_neg,hβ₀];rw [if_pos hb] at hs';rw [hs'];ring
         · rw [if_neg hb,hβ₀];rw [if_neg hb] at hs';rw [hs'];ring
       · dsimp only [err];rw [map_sum]
         calc∑v,ι (cA v*β₀ (Fin.cons (.inr v) g) f)
             =ι s.1*∑v,cL v*βL (Fin.cons (.inr v) g) f:=by
               rw [mul_sum];refine sum_congr rfl fun v _=>?_
               rw [map_mul,hβ₀];dsimp only [cL,Function.comp_apply];ring
           _=0:=by rw [hβL.2.2.2 f g,mul_zero]
       · dsimp only [err]
         have h1:(DL*ᵥ (ι∘u₀)) f=ι ((DA*ᵥ u₀) f):=congrFun (hDm u₀) f
         rw [←h1]
         calc (DL*ᵥ (ι∘u₀)) f
             =ι s.1*(DL*ᵥ uL) f:=by
               change∑g,DL f g*ι (u₀ g)=ι s.1*∑g,DL f g*uL g
               rw [mul_sum];refine sum_congr rfl fun g _=>by rw [hu₀ g];ring
           _=0:=by rw [hDuL,Pi.zero_apply,mul_zero]
       · dsimp only [err];rw [map_sub,map_mul,Matrix.add_apply,map_add]
         have hΦ0:ι (ΦA (p+1) u₀ f' f)=ι s.1*ΦL (p+1) uL f' f:=by
           have h1:ΦL (p+1) (ι∘u₀) f' f=ι (ΦA (p+1) u₀ f' f):=
             congrFun (congrFun (hΦm (p+1) u₀) f') f
           rw [←h1]
           simp only [ΦL,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
           rw [mul_sum]
           refine sum_congr rfl fun g _=>by rw [hu₀ g];ring
         have hd0:ι (dA p β₀ f' f)=ι s.1*dL p βL f' f:=by
           have h1:dL p (β₀.map ι) f' f=ι (dA p β₀ f' f):=
             congrFun (congrFun (hdLm p β₀) f') f
           rw [←h1]
           have hβmap:β₀.map ι=ι s.1•βL:=by ext r c;exact hβ₀ r c
           rw [hβmap]
           simp only [dL,Matrix.mul_smul,smul_mul,smul_comm _ (ι s.1),←smul_sub, Matrix.smul_apply,smul_eq_mul]
         rw [hΦ0,hd0,←mul_add]
         have hγf:=congrFun (congrFun hγ_eq f') f
         change ι s.1*(γ.map ι) f' f-ι s.1*_=0
         rw [hγf]
         change ι s.1*(ΦL (p+1) uL f' f+dL p βL f' f)-ι s.1*(ΦL (p+1) uL f' f+dL p βL f' f)=0
         ring
     obtain ⟨t,ht⟩:=loc_annih_fin 𝔪 err herr0
     have hts_mem:(t*s).1∈J:=by
       refine ⟨t.1•u₀,?_,t.1•β₀,?_,?_,?_⟩
       · dsimp only [SA];split_ifs with hrg
         · refine ⟨fun f hf=>?_,fun f s'=>?_⟩
           · have h0:=ht (.inl (.inl (.inl f)));simp only [err,if_pos hrg,if_pos hf] at h0
             simpa [Pi.smul_apply,smul_eq_mul] using h0
           · have h0:=ht (.inl (.inl (.inr (f,s'))));simp only [err] at h0
             simp only [Pi.smul_apply,smul_eq_mul];split_ifs at h0⊢<;>linear_combination h0
         · rw [Set.mem_singleton_iff];funext f
           have h0:=ht (.inl (.inl (.inl f)));simp only [err,if_neg hrg] at h0
           simpa [Pi.smul_apply,smul_eq_mul] using h0
       · refine ⟨fun f' f hne=>?_,fun f f' s'=>?_,fun f' f s'=>?_,fun f g=>?_⟩
         · have h0:=ht (.inl (.inr (.inl (f',f))));simp only [err,if_pos hne] at h0
           simpa [Matrix.smul_apply,smul_eq_mul] using h0
         · have h0:=ht (.inl (.inr (.inr (.inl (f,f',s')))));simp only [err] at h0
           simp only [Matrix.smul_apply,smul_eq_mul];split_ifs at h0⊢<;>linear_combination h0
         · have h0:=ht (.inl (.inr (.inr (.inr (.inl (f',f,s'))))));simp only [err] at h0
           simp only [Matrix.smul_apply,smul_eq_mul];split_ifs at h0⊢<;>linear_combination h0
         · have h0:=ht (.inl (.inr (.inr (.inr (.inr (f,g))))));simp only [err] at h0
           calc∑v,cA v*(t.1•β₀) (Fin.cons (.inr v) g) f
               =t.1*∑v,cA v*β₀ (Fin.cons (.inr v) g) f:=by
                 rw [mul_sum];refine sum_congr rfl fun v _=>by simp [smul_eq_mul];ring
             _=0:=h0
       · funext f
         have h0:=ht (.inr (.inl f));simp only [err] at h0
         rw [mulVec_smul,Pi.smul_apply,smul_eq_mul];exact h0
       · ext f' f
         have h0:=ht (.inr (.inr (f',f)));simp only [err] at h0
         rw [hΦA_smul,hdA_smul,←smul_add]
         change (t.1*s.1)*γ f' f=t.1*(ΦA (p+1) u₀+dA p β₀) f' f
         linear_combination h0
     exact (t*s).2 (hle hts_mem)
   have h1J:(1:A)∈J:=hJ_top.symm▸Submodule.mem_top
   rcases h1J with ⟨u,hu,β,hβ,hDu,he⟩
   rw [one_smul] at he
   exact ⟨u,hu,β,hβ,hDu,he⟩

theorem main:H1→ H2→ OMA.R_mo_181518_R1_H2_R1_H4_R1.H1:=by
 intro h1 h2 a b ha
 dsimp only
 let m:=b+2
 let K:=m*a
 let R:=MvPolynomial (Fin (m+1)) ℂ
 let A:=MvPolynomial (Fin m) ℂ
 let I:=Fin (b+1)→ Fin (K+b+1)⊕Fin (K+1)
 let W:Matrix (Fin (K+1)) (Fin (K+b+1)) R:=fun v e=>let q:=e.1+1-v.1
   if h:v.1≤ e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0
 let M_R:Matrix I I R:=fun f f'=>∑t,match f t,f' t with
   | .inr v,.inl e=>let q:=e.1+1-v.1;if h:f'=update f t (.inl e)∧v.1≤ e.1+1∧q≤ m then (-1:R)^#{s| s< t∧(f s).isLeft}*(((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0| _,_=>0
 obtain ⟨Φ,hΦ_hom,hΦ_ch,hΦ_qis⟩:=h2 a b ha
 refine ⟨Φ,hΦ_hom,?_,?_⟩
 · intro p u hu
   have hch:=hΦ_ch p u hu
   have hch_congr:∀(M₁ M₂:Matrix I I R),M₁=M₂→ (M₁*Φ p u-(-1:R)^p.natAbs•(Φ p u*M₁)=Φ (p+1) (M₁*ᵥ u))→ (M₂*Φ p u-(-1:R)^p.natAbs•(Φ p u*M₂)=Φ (p+1) (mulVecLin M₂ u)):=by
     intro M₁ M₂ h;subst h;intro hh;exact hh
   refine ⟨hch.1,hch_congr _ M_R ?_ hch.2⟩
   refine Matrix.ext fun f f'=>sum_congr rfl fun t _=>?_
   cases f t<;>cases f' t<;>try rfl
   rename_i v e;dsimp only
   by_cases h1:f'=update f t (.inl e)
   · by_cases h2:v.1≤ e.1+1∧e.1+1-v.1≤ m
     · rw [if_pos h1,dif_pos h2,dif_pos ⟨h1,h2⟩]
     · rw [if_pos h1,dif_neg h2,mul_zero,dif_neg (fun h=>h2 ⟨h.2.1,h.2.2⟩)]
   · rw [if_neg h1,dif_neg (fun h=>h1 h.1)]
 · intro k
   let ρ:R→ₐ[ℂ] A:=aeval (k.insertNth (α:=fun _=>A) 1 X)
   let MA:Matrix I I A:=M_R.map ρ
   let cR:Fin (K+1)→ R:=fun v=>((∑j,Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1
   let cA:Fin (K+1)→ A:=ρ∘cR
   let Φ0:ℤ→ I→ Matrix I I A:=fun q f=>(Φ q (Pi.single f 1)).map ρ
   refine qis_of_localized_mat (A:=MvPolynomial (Fin m) ℂ) b K (fun p=>(-p).toNat) MA MA cA Φ0 ?_
   intro 𝔪 hmax
   let L:=Localization 𝔪.primeCompl
   let ι:A→+*L:=algebraMap A L
   let σ:R→ₐ[ℂ] L:=(IsScalarTower.toAlgHom ℂ A L).comp ρ
   obtain ⟨pE,iE,iV,H,hp1,hp2,hp3,hp4,hp5,hp6⟩:=h1 a b ha k 𝔪
   have hW_map:(fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
       if h:v.1≤ e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0)=W.map σ:=by
     refine Matrix.ext fun v e=>?_
     rw [Matrix.map_apply];dsimp only [W];split_ifs with h
     · rfl
     · exact (map_zero σ).symm
   rw [hW_map] at hp1 hp2 hp5 hp6
   have hq:=hΦ_qis L σ pE iE iV H hp1 hp2 hp3 hp4 hp5 hp6
   have hQis_congr:∀(M₁:Matrix I I R),M₁=M_R→ (∀p≤-2, (∀u∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-(p+1)).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), ∀β∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-p→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,(σ∘cR) v*α (Fin.cons (.inr v) g) f=0}, (M₁.map σ)*ᵥ u=0→ (∑f,u f•(Φ (p+1) (Pi.single f 1)).map σ)=(M₁.map σ)*β-(-1:L)^p.natAbs•(β*(M₁.map σ))→ ∃w∈(if-(b+1:ℤ)≤ p∧p≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-p).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), u=(M₁.map σ)*ᵥ w)∧ (∀γ∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-(p+1)→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,(σ∘cR) v*α (Fin.cons (.inr v) g) f=0}, (M₁.map σ)*γ-(-1:L)^(p+1).natAbs•(γ*(M₁.map σ))=0→ ∃u∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-(p+1)).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), ∃β∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-p→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,(σ∘cR) v*α (Fin.cons (.inr v) g) f=0}, (M₁.map σ)*ᵥ u=0∧γ=(∑f,u f•(Φ (p+1) (Pi.single f 1)).map σ)+((M₁.map σ)*β-(-1:L)^p.natAbs•(β*(M₁.map σ)))))→ (∀p≤-2, (∀u β,u∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-(p+1)).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0})→ β∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-p→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,(ι∘cA) v*α (Fin.cons (.inr v) g) f=0}→ (MA.map ι)*ᵥ u=0→ (∑f,u f•(Φ0 (p+1) f).map ι)=(MA.map ι)*β-(-1:L)^p.natAbs•(β*(MA.map ι))→ ∃w∈(if-(b+1:ℤ)≤ p∧p≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-p).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), u=(MA.map ι)*ᵥ w)∧ (∀γ∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-(p+1)→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,(ι∘cA) v*α (Fin.cons (.inr v) g) f=0}, (MA.map ι)*γ-(-1:L)^(p+1).natAbs•(γ*(MA.map ι))=0→ ∃u∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-(p+1)).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), ∃β∈{α:Matrix I I L| (∀f' f,(#{t| (f' t).isLeft}:ℤ)≠#{t| (f t).isLeft}-p→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘swap s.castSucc s.succ) f=if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ ∀f g,∑v,(ι∘cA) v*α (Fin.cons (.inr v) g) f=0}, (MA.map ι)*ᵥ u=0∧γ=(∑f,u f•(Φ0 (p+1) f).map ι)+((MA.map ι)*β-(-1:L)^p.natAbs•(β*(MA.map ι))))):=by
     intro M₁ hM₁ hqN;subst hM₁
     exact fun p hp=>⟨fun u β hu hβ=>(hqN p hp).1 u hu β hβ,(hqN p hp).2⟩
   refine hQis_congr _ ?_ hq
   refine Matrix.ext fun f f'=>sum_congr rfl fun t _=>?_
   cases f t<;>cases f' t<;>try rfl
   rename_i v e;dsimp only
   by_cases h1:f'=update f t (.inl e)
   · by_cases h2:v.1≤ e.1+1∧e.1+1-v.1≤ m
     · rw [if_pos h1,dif_pos h2,dif_pos ⟨h1,h2⟩]
     · rw [if_pos h1,dif_neg h2,mul_zero,dif_neg (fun h=>h2 ⟨h.2.1,h.2.2⟩)]
   · rw [if_neg h1,dif_neg (fun h=>h1 h.1)]

end OMA.R_mo_181518_R1_H2_R1_H4_R1_H1_R1

namespace OMACombCase1

open scoped BigOperators
open MvPolynomial

namespace MO181518

section GradedModules
structure qh (b:ℕ) where
 comp:ℤ→ Type
 addCommGroup:∀n,AddCommGroup (comp n)
 module:∀n,Module ℂ (comp n)
 mulZ:∀(_k:Fin (b+1)) (n:ℤ), letI:=addCommGroup n;letI:=module n
   letI:=addCommGroup (n+1);letI:=module (n+1)
   comp n→ₗ[ℂ] comp (n+1)
 mulZ_comm:∀(i j:Fin (b+1)) (n:ℤ) (x:comp n), mulZ i (n+1) (mulZ j n x)=mulZ j (n+1) (mulZ i n x)
instance instAddCommGroupGradedMod {b:ℕ} (M:qh b) (n:ℤ):
   AddCommGroup (M.comp n):=M.addCommGroup n
instance instModuleGradedMod {b:ℕ} (M:qh b) (n:ℤ):
   Module ℂ (M.comp n):=M.module n
def qA {b:ℕ} (M:qh b) {n₁ n₂:ℤ} (h:n₁=n₂):
   M.comp n₁→ₗ[ℂ] M.comp n₂:=
 h▸LinearMap.id
lemma castComp_rfl {b:ℕ} (M:qh b) (n:ℤ) (x:M.comp n):
   qA M rfl x=x:=rfl
lemma castComp_self {b:ℕ} (M:qh b) {n:ℤ} (h:n=n) (x:M.comp n):
   qA M h x=x:=rfl
lemma qz {b:ℕ} (M:qh b) {n₁ n₂ n₃:ℤ} (h₁:n₁=n₂) (h₂:n₂=n₃)
   (x:M.comp n₁):qA M h₂ (qA M h₁ x)=qA M (h₁.trans h₂) x:=by
 subst h₁;subst h₂;rfl
lemma castComp_mulZ {b:ℕ} (M:qh b) (k:Fin (b+1)) {n₁ n₂:ℤ} (h:n₁=n₂)
   (x:M.comp n₁):
   M.mulZ k n₂ (qA M h x)=qA M (congrArg (· +1) h) (M.mulZ k n₁ x):=by
 subst h;rfl
structure qP {b:ℕ} (M N:qh b) where
 toFun:∀n:ℤ,M.comp n→ₗ[ℂ] N.comp n
 comm_mulZ:∀(k:Fin (b+1)) (n:ℤ) (x:M.comp n), toFun (n+1) (M.mulZ k n x)=N.mulZ k n (toFun n x)
namespace qP
def id {b:ℕ} (M:qh b):qP M M where
 toFun _:=LinearMap.id
 comm_mulZ _ _ _:=rfl
def comp {b:ℕ} {M N P:qh b} (g:qP N P) (f:qP M N):
   qP M P where
 toFun n:=(g.toFun n).comp (f.toFun n)
 comm_mulZ k n x:=by
   simp only [LinearMap.comp_apply,f.comm_mulZ,g.comm_mulZ]
def zero {b:ℕ} (M N:qh b):qP M N where
 toFun _:=0
 comm_mulZ _ _ _:=by simp
end qP
end GradedModules
section Localization
def mulList {b:ℕ} (M:qh b):
   ∀(l:List (Fin (b+1))) (n:ℤ),M.comp n→ₗ[ℂ] M.comp (n+l.length)
 | [],n=>qA M (by simp)
 | k::l,n=>
   (qA M (by simp;omega)).comp ((M.mulZ k (n+l.length)).comp (mulList M l n))
lemma mulList_castComp {b:ℕ} (M:qh b) (l:List (Fin (b+1)))
   {n₁ n₂:ℤ} (h:n₁=n₂) (x:M.comp n₁):
   mulList M l n₂ (qA M h x)=qA M (by omega) (mulList M l n₁ x):=by
 subst h;rfl
lemma mulList_append {b:ℕ} (M:qh b) (l₁ l₂:List (Fin (b+1))) (n:ℤ)
   (x:M.comp n):
   mulList M (l₁++l₂) n x= qA M (by simp;omega) (mulList M l₁ (n+l₂.length) (mulList M l₂ n x)):=by
 induction l₁ with
 | nil=>
   simp [mulList,qz,castComp_rfl]
 | cons k l₁ ih=>
   simp only [List.cons_append,mulList,LinearMap.comp_apply,ih,castComp_mulZ,qz]
lemma zi {b:ℕ} (M:qh b) {l₁ l₂:List (Fin (b+1))} (h:l₁=l₂)
   (n:ℤ) (x:M.comp n):
   mulList M l₁ n x=qA M (by rw [h]) (mulList M l₂ n x):=by
 subst h;rfl
def listOf {b:ℕ} (I:Finset (Fin (b+1))):List (Fin (b+1)):=
 I.sort (· ≤ ·)
lemma zH {b:ℕ} (I:Finset (Fin (b+1))):(listOf I).length=I.card:=
 length_sort _
def repList {α:Type*}:ℕ→ List α→ List α
 | 0,_=>[]
 | t+1,l=>l++repList t l
lemma zD {α:Type*} (t:ℕ) (l:List α):
   (repList t l).length=t*l.length:=by
 induction t with
 | zero=>simp [repList]
 | succ t ih=>simp [repList,ih,add_mul,add_comm]
lemma repList_add {α:Type*} (t₁ t₂:ℕ) (l:List α):
   repList (t₁+t₂) l=repList t₁ l++repList t₂ l:=by
 induction t₁ with
 | zero=>simp [repList]
 | succ t₁ ih=>
   rw [Nat.succ_add]
   simp [repList,ih,List.append_assoc]
def locStep {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))) {t₁ N:ℕ} (h:t₁≤ N):
   M.comp ((t₁:ℤ)*I.card)→ₗ[ℂ] M.comp ((N:ℤ)*I.card):=
 (qA M (by
   rw [zD,zH]
   have hnat:t₁*I.card+(N-t₁)*I.card=N*I.card:=by
     rw [←add_mul,Nat.add_sub_of_le h]
   exact_mod_cast hnat)).comp (mulList M (repList (N-t₁) (listOf I)) ((t₁:ℤ)*I.card))
lemma locStep_refl {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))) (t:ℕ)
   (x:M.comp ((t:ℤ)*I.card)):
   locStep M I (le_refl t) x=x:=by
 dsimp [locStep]
 have hsub:t-t=0:=Nat.sub_self t
 have hnil:repList (t-t) (listOf I)=[]:=by rw [hsub];rfl
 rw [zi M hnil,mulList,qz,qz,castComp_self]
lemma qt {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   {t₁ t₂ t₃:ℕ} (h₁:t₁≤ t₂) (h₂:t₂≤ t₃) (x:M.comp ((t₁:ℤ)*I.card)):
   locStep M I h₂ (locStep M I h₁ x)=locStep M I (le_trans h₁ h₂) x:=by
 simp only [locStep,LinearMap.comp_apply,mulList_castComp,qz]
 have hrep:repList (t₃-t₂) (listOf I)++repList (t₂-t₁) (listOf I)= repList (t₃-t₁) (listOf I):=by
   rw [←repList_add];congr 1;omega
 have happ:=mulList_append M (repList (t₃-t₂) (listOf I))
   (repList (t₂-t₁) (listOf I)) ((t₁:ℤ)*I.card) x
 have heq:=zi M hrep ((t₁:ℤ)*I.card) x
 have hlen:(t₁:ℤ)*I.card+(repList (t₃-t₂) (listOf I)++repList (t₂-t₁) (listOf I)).length= (t₃:ℤ)*I.card:=by
   rw [hrep,zD,zH]
   have hnat:t₁*I.card+(t₃-t₁)*I.card=t₃*I.card:=by
     rw [←add_mul,Nat.add_sub_of_le (le_trans h₁ h₂)]
   exact_mod_cast hnat
 calc
   _=qA M hlen (mulList M (repList (t₃-t₂) (listOf I)++ repList (t₂-t₁) (listOf I)) ((t₁:ℤ)*I.card) x):=by
     rw [happ,qz]
   _=_:=by
     rw [heq,qz]
abbrev PreLoc {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):=
 Σ t:ℕ,M.comp ((t:ℤ)*I.card)
def locRel {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (a c:PreLoc M I):Prop:=
 ∃N:ℕ,∃h₁:a.1≤ N,∃h₂:c.1≤ N,locStep M I h₁ a.2=locStep M I h₂ c.2
def locSetoid {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):Setoid (PreLoc M I) where
 r:=locRel M I
 iseqv:=
   {refl:=fun a=>⟨a.1,le_rfl,le_rfl,rfl⟩
    symm:=fun ⟨N,h₁,h₂,heq⟩=>⟨N,h₂,h₁,heq.symm⟩
    trans:=fun {a c e} ⟨N₁,h₁,h₂,heq₁⟩ ⟨N₂,h₃,h₄,heq₂⟩=>by
       refine ⟨max N₁ N₂,le_trans h₁ (le_max_left _ _),le_trans h₄ (le_max_right _ _),?_⟩
       rw [←qt M I h₁ (le_max_left N₁ N₂),heq₁, qt M I h₂ (le_max_left N₁ N₂), ←qt M I h₃ (le_max_right N₁ N₂),heq₂, qt M I h₄ (le_max_right N₁ N₂)]}
def Loc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):Type:=
 Quotient (locSetoid M I)
def locMk {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):Loc0 M I:=
 Quotient.mk (locSetoid M I) ⟨t,x⟩
lemma qL {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   {t₁ t₂:ℕ} {x₁:M.comp ((t₁:ℤ)*I.card)} {x₂:M.comp ((t₂:ℤ)*I.card)}:
   locMk M I t₁ x₁=locMk M I t₂ x₂↔
     ∃N:ℕ,∃h₁:t₁≤ N,∃h₂:t₂≤ N,locStep M I h₁ x₁=locStep M I h₂ x₂:=
 Quotient.eq (r:=locSetoid M I)
lemma qE {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   {t N:ℕ} (h:t≤ N) (x:M.comp ((t:ℤ)*I.card)):
   locMk M I N (locStep M I h x)=locMk M I t x:=by
 rw [qL]
 exact ⟨N,le_rfl,h,locStep_refl M I N _⟩
instance instZeroLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Zero (Loc0 M I):=⟨locMk M I 0 0⟩
instance instAddLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Add (Loc0 M I):=
 ⟨Quotient.lift₂
   (fun a c:PreLoc M I=>
     locMk M I (max a.1 c.1) (locStep M I (le_max_left _ _) a.2+locStep M I (le_max_right _ _) c.2))
   (fun a₁ c₁ a₂ c₂ ⟨N₁,ha₁,ha₂,hha⟩ ⟨N₂,hc₁,hc₂,hhc⟩=>by
     rw [qL]
     refine ⟨max N₁ N₂,max_le (le_trans ha₁ (le_max_left _ _)) (le_trans hc₁ (le_max_right _ _)), max_le (le_trans ha₂ (le_max_left _ _)) (le_trans hc₂ (le_max_right _ _)),?_⟩
     simp only [map_add,qt]
     rw [←qt M I ha₁ (le_max_left N₁ N₂),hha,qt, ←qt M I hc₁ (le_max_right N₁ N₂),hhc,qt])⟩
instance instNegLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Neg (Loc0 M I):=
 ⟨Quotient.lift (fun a:PreLoc M I=>locMk M I a.1 (-a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [qL]
     exact ⟨N,h₁,h₂,by simp only [map_neg,hh]⟩)⟩
instance instSMulLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   SMul ℂ (Loc0 M I):=
 ⟨fun c=>Quotient.lift (fun a:PreLoc M I=>locMk M I a.1 (c•a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [qL]
     exact ⟨N,h₁,h₂,by simp only [map_smul,hh]⟩)⟩
lemma qy {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (t:ℕ) (x y:M.comp ((t:ℤ)*I.card)):
   locMk M I t x+locMk M I t y=locMk M I t (x+y):=by
 change locMk M I (max t t) _=locMk M I t (x+y)
 rw [qL]
 refine ⟨t,max_le le_rfl le_rfl,le_rfl,?_⟩
 simp [map_add,qt,locStep_refl]
lemma locMk_zero {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))) (t:ℕ):
   locMk M I t 0=(0:Loc0 M I):=by
 change locMk M I t 0=locMk M I 0 0
 rw [qL]
 exact ⟨t,le_rfl,Nat.zero_le t,by simp⟩
lemma locMk_neg {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):
   -(locMk M I t x)=locMk M I t (-x):=rfl
lemma locMk_smul {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (c:ℂ) (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):
   c•(locMk M I t x)=locMk M I t (c•x):=rfl
instance instAddCommGroupLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   AddCommGroup (Loc0 M I) where
 add_assoc x y z:=by
   induction x using Quotient.inductionOn' with| h a=>
   induction y using Quotient.inductionOn' with| h c=>
   induction z using Quotient.inductionOn' with| h e=>
   let N:=max (max a.1 c.1) e.1
   have ha:a.1≤ N:=le_trans (le_max_left _ _) (le_max_left _ _)
   have hc:c.1≤ N:=le_trans (le_max_right _ _) (le_max_left _ _)
   have he:e.1≤ N:=le_max_right _ _
   change locMk M I a.1 a.2+locMk M I c.1 c.2+locMk M I e.1 e.2= locMk M I a.1 a.2+(locMk M I c.1 c.2+locMk M I e.1 e.2)
   rw [←qE M I ha,←qE M I hc,←qE M I he]
   simp only [qy,add_assoc]
 zero_add x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I 0 0+locMk M I a.1 a.2=locMk M I a.1 a.2
   rw [←qE M I (Nat.zero_le a.1),map_zero,qy,zero_add]
 add_zero x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 a.2+locMk M I 0 0=locMk M I a.1 a.2
   rw [←qE M I (Nat.zero_le a.1),map_zero,qy,add_zero]
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 neg_add_cancel x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change-(locMk M I a.1 a.2)+locMk M I a.1 a.2=0
   rw [locMk_neg,qy,neg_add_cancel,locMk_zero]
 add_comm x y:=by
   induction x using Quotient.inductionOn' with| h a=>
   induction y using Quotient.inductionOn' with| h c=>
   change locMk M I a.1 a.2+locMk M I c.1 c.2=locMk M I c.1 c.2+locMk M I a.1 a.2
   rw [←qE M I (le_max_left a.1 c.1),←qE M I (le_max_right a.1 c.1)]
   simp only [qy,add_comm]
instance instModuleLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Module ℂ (Loc0 M I) where
 one_smul x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((1:ℂ)•a.2)=locMk M I a.1 a.2;rw [one_smul]
 mul_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((c₁*c₂)•a.2)=locMk M I a.1 (c₁•(c₂•a.2));rw [mul_smul]
 smul_zero c:=by
   change locMk M I 0 (c•(0:M.comp _))=locMk M I 0 0;rw [smul_zero]
 smul_add c x y:=by
   induction x using Quotient.inductionOn' with| h a=>
   induction y using Quotient.inductionOn' with| h e=>
   change c•(locMk M I a.1 a.2+locMk M I e.1 e.2)= c•locMk M I a.1 a.2+c•locMk M I e.1 e.2
   rw [←qE M I (le_max_left a.1 e.1),←qE M I (le_max_right a.1 e.1)]
   simp only [qy,locMk_smul,smul_add]
 add_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((c₁+c₂)•a.2)=locMk M I a.1 (c₁•a.2)+locMk M I a.1 (c₂•a.2)
   rw [qy,add_smul]
 zero_smul x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((0:ℂ)•a.2)=0
   rw [zero_smul,locMk_zero]
end Localization

section StandardBinaryForm
noncomputable def GPolyStd (b:ℕ):Polynomial (MvPolynomial (Fin (b+1)) ℂ):=
 ∑j:Fin (b+1),Polynomial.C (X j)*Polynomial.X^j.1
noncomputable def cStd (a b:ℕ) (r:Fin (b*a+1)):MvPolynomial (Fin (b+1)) ℂ:=
 ((GPolyStd b)^a).coeff r.1
lemma coeff_GPolyStd (b:ℕ) (k:ℕ):
   (GPolyStd b).coeff k=if hk:k< b+1 then X ⟨k,hk⟩ else 0:=by
 dsimp [GPolyStd]
 rw [Polynomial.finsetSum_coeff]
 by_cases hk:k< b+1
 · rw [dif_pos hk,sum_eq_single (⟨k,hk⟩:Fin (b+1))]
   · simp
   · intro j _ hne
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]
     exact fun h=>hne (Fin.ext h.symm)
   · intro hnot;exact absurd (mem_univ _) hnot
 · rw [dif_neg hk]
   refine sum_eq_zero fun j _=>?_
   rw [Polynomial.coeff_C_mul_X_pow,if_neg]
   omega
lemma ze (a b k:ℕ) (hk:b*a< k):
   ((GPolyStd b)^a).coeff k=0:=by
 induction a generalizing k with
 | zero=>
   rw [pow_zero,Polynomial.coeff_one,if_neg (by omega)]
 | succ a ih=>
   have hba:b*(a+1)=b*a+b:=Nat.mul_succ b a
   rw [pow_succ,Polynomial.coeff_mul]
   refine sum_eq_zero fun x hx=>?_
   have hsum:x.1+x.2=k:=by simpa using hx
   by_cases h1:b*a< x.1
   · rw [ih x.1 h1,zero_mul]
   · have h2:b< x.2:=by omega
     rw [coeff_GPolyStd,dif_neg (by omega),mul_zero]
end StandardBinaryForm
section WronskianMatrix
noncomputable def Wmat (a b:ℕ) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)):
   MvPolynomial (Fin (b+1)) ℂ:=
 if h:r.1≤ m.1+1∧m.1+1-r.1≤ b then (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):ℂ))• X ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
 else 0
lemma aeval_Wmat {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)→ S) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)):
   aeval g (Wmat a b m r)= if h:r.1≤ m.1+1∧m.1+1-r.1≤ b then (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):S))* g ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
     else 0:=by
 dsimp [Wmat]
 split_ifs with h
 · rw [map_smul,aeval_X,Algebra.smul_def]
   congr 1
   simp
 · exact map_zero _
private lemma qT {S:Type*} [CommRing S]
   (c d:S) (r j k:ℕ):
   (Polynomial.derivative (Polynomial.C c*Polynomial.X^r)* (Polynomial.C d*Polynomial.X^j)).coeff k= if r+j=k+1 then (r:S)*c*d else 0:=by
 cases r with
 | zero=>
   simp only [pow_zero,mul_one,Polynomial.derivative_C,zero_mul,Polynomial.coeff_zero, Nat.cast_zero,zero_mul,ite_self]
 | succ r=>
   have hder:Polynomial.derivative (Polynomial.C c*Polynomial.X^(r+1))= Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r:=by
     rw [Polynomial.derivative_C_mul_X_pow,Nat.add_sub_cancel,Polynomial.C_mul]
   rw [hder]
   have hmul:Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r* (Polynomial.C d*Polynomial.X^j)= Polynomial.C (((r+1:ℕ):S)*c*d)*Polynomial.X^(r+j):=by
     rw [Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_mul,pow_add]
     ring
   rw [hmul,Polynomial.coeff_C_mul_X_pow]
   have hiff:k=r+j↔r+1+j=k+1:=by omega
   by_cases h:r+1+j=k+1
   · rw [if_pos (hiff.mpr h),if_pos h]
   · rw [if_neg (fun hk=>h (hiff.mp hk)),if_neg h]
theorem zo {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)→ S) (f:Fin (b*a+1)→ S):
   let G:Polynomial S:=∑j:Fin (b+1),Polynomial.C (g j)*Polynomial.X^j.1
   let F:Polynomial S:=∑r:Fin (b*a+1),Polynomial.C (f r)*Polynomial.X^r.1
   let W:Polynomial S:=
     Polynomial.C (b:S)*Polynomial.derivative F*G- Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G
   (∀m:Fin (b*a+b-1), W.coeff m.1=∑r:Fin (b*a+1),aeval g (Wmat a b m r)*f r)∧ (∀k:ℕ,b*a+b-1≤ k→ W.coeff k=0):=by
 intro G F W
 have hW_double:∀k:ℕ,W.coeff k= ∑r:Fin (b*a+1),∑j:Fin (b+1), if r.1+j.1=k+1 then (((b*r.1:ℤ)-((b*a)*j.1:ℤ):S)*g j)*f r
       else 0:=by
   intro k
   have h1:(Polynomial.C (b:S)*Polynomial.derivative F*G).coeff k= ∑r:Fin (b*a+1),∑j:Fin (b+1), if r.1+j.1=k+1 then (b:S)*((r.1:S)*f r*g j) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,sum_mul,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun r _=>?_
     rw [mul_sum,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun j _=>?_
     rw [qT]
     split_ifs<;>simp
   have h2:(Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G).coeff k= ∑r:Fin (b*a+1),∑j:Fin (b+1), if r.1+j.1=k+1 then ((b*a:ℕ):S)*((j.1:S)*g j*f r) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,sum_mul,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun r _=>?_
     rw [mul_sum,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun j _=>?_
     rw [mul_comm (Polynomial.C (f r)*Polynomial.X^r.1),qT]
     have hcomm:j.1+r.1=k+1↔r.1+j.1=k+1:=by omega
     by_cases h:r.1+j.1=k+1
     · rw [if_pos (hcomm.mpr h),if_pos h]
     · rw [if_neg (fun hj=>h (hcomm.mp hj)),if_neg h,mul_zero]
   dsimp [W]
   rw [Polynomial.coeff_sub,h1,h2,←sum_sub_distrib]
   refine sum_congr rfl fun r _=>?_
   rw [←sum_sub_distrib]
   refine sum_congr rfl fun j _=>?_
   split_ifs with h
   · push_cast;ring
   · simp
 refine ⟨fun m=>?_,fun k hk=>?_⟩
 · rw [hW_double m.1]
   refine sum_congr rfl fun r _=>?_
   rw [aeval_Wmat]
   by_cases h:r.1≤ m.1+1∧m.1+1-r.1≤ b
   · rw [dif_pos h]
     rw [sum_eq_single (⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩:Fin (b+1))]
     · rw [if_pos (by dsimp;omega)]
       push_cast [Nat.cast_sub h.1]
       ring
     · intro j _ hne
       rw [if_neg]
       intro heq;apply hne;apply Fin.ext;dsimp;omega
     · intro hnot;exact absurd (mem_univ _) hnot
   · rw [dif_neg h,zero_mul]
     refine sum_eq_zero fun j _=>?_
     rw [if_neg]
     intro heq
     apply h
     exact ⟨by omega,by have:=j.2;omega⟩
 · rw [hW_double k]
   refine sum_eq_zero fun r _=>sum_eq_zero fun j _=>?_
   split_ifs with h
   · have hr:r.1=b*a:=by have:=r.2;have:=j.2;omega
     have hj:j.1=b:=by have:=r.2;have:=j.2;omega
     rw [hr,hj]
     push_cast
     ring
   · rfl
lemma Wmat_mul_cStd (a b:ℕ) (m:Fin (b*a+b-1)):
   ∑r:Fin (b*a+1),Wmat a b m r*cStd a b r=0:=by
 have hG:(∑j:Fin (b+1),Polynomial.C (X j)*Polynomial.X^j.1)= GPolyStd b:=rfl
 have hF:(∑r:Fin (b*a+1),Polynomial.C (cStd a b r)*Polynomial.X^r.1)= (GPolyStd b)^a:=by
   apply Polynomial.ext
   intro k
   rw [Polynomial.finsetSum_coeff]
   by_cases hk:k< b*a+1
   · rw [sum_eq_single (⟨k,hk⟩:Fin (b*a+1))]
     · simp [cStd]
     · intro r _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro hnot;exact absurd (mem_univ _) hnot
   · rw [ze a b k (by omega)]
     refine sum_eq_zero fun r _=>?_
     rw [Polynomial.coeff_C_mul_X_pow,if_neg];omega
 have hwr:=(zo a b
   (fun j:Fin (b+1)=>(X j:MvPolynomial (Fin (b+1)) ℂ))
   (cStd a b)).1 m
 have hae:∀r:Fin (b*a+1), aeval (fun j:Fin (b+1)=>(X j:MvPolynomial (Fin (b+1)) ℂ))
       (Wmat a b m r)=Wmat a b m r:=by
   intro r
   have hid:aeval (X:Fin (b+1)→ MvPolynomial (Fin (b+1)) ℂ)= AlgHom.id ℂ (MvPolynomial (Fin (b+1)) ℂ):=by
     apply algHom_ext;intro j;simp
   exact DFunLike.congr_fun hid (Wmat a b m r)
 simp_rw [hae] at hwr
 rw [←hwr,hG,hF]
 have hW0:
     Polynomial.C (b:MvPolynomial (Fin (b+1)) ℂ)*Polynomial.derivative ((GPolyStd b)^a)* GPolyStd b- Polynomial.C ((b*a:ℕ):MvPolynomial (Fin (b+1)) ℂ)*(GPolyStd b)^a* Polynomial.derivative (GPolyStd b)=0:=by
   cases a with
   | zero=>simp
   | succ a=>
     rw [Polynomial.derivative_pow]
     simp only [Nat.add_sub_cancel,Nat.cast_mul,Polynomial.C_mul]
     rw [show (GPolyStd b)^(a+1)=(GPolyStd b)^a*GPolyStd b by rw [pow_succ]]
     ring
 rw [hW0,Polynomial.coeff_zero]
end WronskianMatrix
section CharZeroDerivative
private lemma zB {κ:Type*} [Field κ] [CharZero κ]
   {F:Polynomial κ} (hF:Polynomial.derivative F=0):
   F=Polynomial.C (F.coeff 0):=by
 apply Polynomial.ext
 intro n
 cases n with
 | zero=>simp
 | succ n=>
   rw [Polynomial.coeff_C,if_neg (Nat.succ_ne_zero n)]
   have hc:=congrArg (fun p:Polynomial κ=>p.coeff n) hF
   rw [Polynomial.coeff_zero,Polynomial.coeff_derivative] at hc
   have hne:(n:κ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
   exact (mul_eq_zero.mp hc).resolve_right hne
private lemma zL {κ:Type*} [Field κ] {p F:Polynomial κ}
   (hp:0< p.natDegree) (hF:F≠0):
   ∃r:ℕ,p^r∣F∧¬p^(r+1)∣F:=by
 classical
 have hex:∃n:ℕ,¬p^(n+1)∣F:=by
   refine ⟨F.natDegree,fun hdvd=>?_⟩
   have hle:=Polynomial.natDegree_le_of_dvd hdvd hF
   have hpow:(p^(F.natDegree+1)).natDegree=(F.natDegree+1)*p.natDegree:=
     Polynomial.natDegree_pow p (F.natDegree+1)
   rw [hpow] at hle
   have h1:F.natDegree+1≤(F.natDegree+1)*p.natDegree:=
     Nat.le_mul_of_pos_right _ hp
   omega
 let r:=Nat.find hex
 refine ⟨r,?_,Nat.find_spec hex⟩
 cases hr:r with
 | zero=>simp
 | succ m=>
   have hlt:m< Nat.find hex:=by omega
   exact not_not.mp (Nat.find_min hex hlt)
theorem poly_deriv_eq_mul_pow {κ:Type*} [Field κ] [CharZero κ]
   (a:ℕ) {F G:Polynomial κ} (hG:G≠0)
   (h:Polynomial.derivative F*G=Polynomial.C (a:κ)*F*Polynomial.derivative G):
   ∃c:κ,F=Polynomial.C c*G^a:=by
 classical
 induction a generalizing F with
 | zero=>
   simp only [Nat.cast_zero,map_zero,zero_mul] at h
   have hF':Polynomial.derivative F=0:=(mul_eq_zero.mp h).resolve_right hG
   refine ⟨F.coeff 0,?_⟩
   rw [pow_zero,mul_one]
   exact zB hF'
 | succ a ih=>
   by_cases hF0:F=0
   · exact ⟨0,by rw [hF0,map_zero,zero_mul]⟩
   have hGdvdF:G∣F:=by
     let D:=EuclideanDomain.gcd F G
     have hDF:D∣F:=EuclideanDomain.gcd_dvd_left F G
     have hDG:D∣G:=EuclideanDomain.gcd_dvd_right F G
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
             intro hz;apply hG₀0;rw [hC,hz,map_zero]
           exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
         rw [Polynomial.degree_eq_natDegree hG₀0]
         exact_mod_cast hnd
       obtain ⟨p,hp_irr,hp_dvd_G₀⟩:=Polynomial.exists_irreducible_of_degree_pos hposG₀
       have hp_prime:Prime p:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
       have hp_deg:0< p.natDegree:=by
         by_contra h0
         have h0':p.natDegree=0:=by omega
         have hC:=Polynomial.eq_C_of_natDegree_eq_zero h0'
         apply hp_irr.not_isUnit
         rw [hC]
         have hc0:p.coeff 0≠0:=fun hz=>hp_irr.ne_zero (by rw [hC,hz,map_zero])
         exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
       have hp_not_F₀:¬p∣F₀:=by
         intro hpF₀
         have hbez:=EuclideanDomain.gcd_eq_gcd_ab F G
         have h1:D*(1:Polynomial κ)=D*(F₀*EuclideanDomain.gcdA F G+G₀*EuclideanDomain.gcdB F G):=by
           calc D*1=D:=mul_one D
             _=F*EuclideanDomain.gcdA F G+G*EuclideanDomain.gcdB F G:=hbez
             _=D*(F₀*EuclideanDomain.gcdA F G+G₀*EuclideanDomain.gcdB F G):=by
               rw [hF₀,hG₀];ring
         have hcop:F₀*EuclideanDomain.gcdA F G+G₀*EuclideanDomain.gcdB F G=1:=
           (mul_left_cancel₀ hD0 h1).symm
         have hp1:p∣1:=by
           rw [←hcop]
           exact dvd_add (dvd_mul_of_dvd_left hpF₀ _) (dvd_mul_of_dvd_left hp_dvd_G₀ _)
         exact hp_irr.not_isUnit (isUnit_of_dvd_one hp1)
       obtain ⟨r,⟨F₁,hF₁⟩,hr_max⟩:=zL hp_deg hF0
       obtain ⟨e,⟨G₁,hG₁⟩,he_max⟩:=zL hp_deg hG
       have hp_not_F₁:¬p∣F₁:=fun ⟨q,hq⟩=>hr_max ⟨q,by rw [hF₁,hq,pow_succ];ring⟩
       have hp_not_G₁:¬p∣G₁:=fun ⟨q,hq⟩=>he_max ⟨q,by rw [hG₁,hq,pow_succ];ring⟩
       have hr_lt_e:r< e:=by
         by_contra hge
         have he_le_r:e≤ r:=Nat.le_of_not_lt hge
         obtain ⟨d,⟨D₁,hD₁⟩,hd_max⟩:=zL hp_deg hD0
         have hp_not_D₁:¬p∣D₁:=fun ⟨q,hq⟩=>hd_max ⟨q,by rw [hD₁,hq,pow_succ];ring⟩
         have hr_eq_d:r=d:=by
           have hd_le_r:d≤ r:=by
             by_contra hlt
             have hr1:r+1≤ d:=by omega
             apply hr_max
             exact dvd_trans (pow_dvd_pow p hr1) (dvd_trans ⟨D₁,hD₁⟩ ⟨F₀,hF₀⟩)
           have hr_le_d:r≤ d:=by
             by_contra hlt
             have hd1:d+1≤ r:=by omega
             have hdvd:p^(d+1)∣D*F₀:=by
               rw [←hF₀];exact dvd_trans (pow_dvd_pow p hd1) ⟨F₁,hF₁⟩
             rw [hD₁,pow_succ,mul_assoc] at hdvd
             have hdvd':p∣D₁*F₀:=by
               rcases hdvd with ⟨q,hq⟩
               refine ⟨q,mul_left_cancel₀ (pow_ne_zero d hp_irr.ne_zero) ?_⟩
               calc p^d*(D₁*F₀)=p^d*p*q:=hq
                 _=p^d*(p*q):=by ring
             rcases hp_prime.dvd_or_dvd hdvd' with h1| h2
             · exact hp_not_D₁ h1
             · exact hp_not_F₀ h2
           omega
         have hd1_dvd_G:p^(d+1)∣G:=by
           rw [hG₀,hD₁,pow_succ]
           rcases hp_dvd_G₀ with ⟨q,hq⟩
           refine ⟨D₁*q,?_⟩
           rw [hq];ring
         have hd1_le_e:d+1≤ e:=by
           by_contra hlt
           have he1:e+1≤ d+1:=by omega
           exact he_max (dvd_trans (pow_dvd_pow p he1) hd1_dvd_G)
         omega
       have he_pos:1≤ e:=by omega
       have hderiv_pow:∀(n:ℕ) (Q:Polynomial κ), Polynomial.derivative (p^n*Q)= Polynomial.C (n:κ)*p^(n-1)*Polynomial.derivative p*Q+ p^n*Polynomial.derivative Q:=by
         intro n Q
         rw [Polynomial.derivative_mul,Polynomial.derivative_pow]
       have hstep:
           p^(r+e-1)*(p*(Polynomial.derivative F₁*G₁- Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁))= p^(r+e-1)*(Polynomial.C (((a+1)*e-r:ℕ):κ)* Polynomial.derivative p*F₁*G₁):=by
         have hsub_cast:((((a+1)*e-r:ℕ):κ))= ((a+1:ℕ):κ)*(e:κ)-(r:κ):=by
           have hle:r≤(a+1)*e:=by
             have:e≤(a+1)*e:=Nat.le_mul_of_pos_left e (Nat.succ_pos a)
             omega
           rw [Nat.cast_sub hle,Nat.cast_mul]
         rw [hsub_cast,map_sub,map_mul]
         have hL:Polynomial.derivative F*G= p^(r+e-1)*(Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁+ p*(Polynomial.derivative F₁*G₁)):=by
           rw [hF₁,hG₁,hderiv_pow r F₁]
           cases r with
           | zero=>
             have heq:(0+e-1)+1=e:=by omega
             simp only [Nat.cast_zero,map_zero,zero_mul,zero_add,pow_zero,one_mul]
             have heq':e=(e-1)+1:=by omega
             conv_lhs=>rw [heq']
             rw [pow_succ];ring
           | succ r'=>
             have h1:(r'+1-1)+e=(r'+1)+e-1:=by omega
             have h2:(r'+1)+e=((r'+1)+e-1)+1:=by omega
             set K:ℕ:=(r'+1)+e-1
             calc (Polynomial.C ((r'+1:ℕ):κ)*p^(r'+1-1)*Polynomial.derivative p*F₁+ p^(r'+1)*Polynomial.derivative F₁)*(p^e*G₁)
                 =p^((r'+1-1)+e)*(Polynomial.C ((r'+1:ℕ):κ)*Polynomial.derivative p*F₁*G₁)+ p^((r'+1)+e)*(Polynomial.derivative F₁*G₁):=by
                     rw [pow_add,pow_add];ring
               _=p^K*(Polynomial.C ((r'+1:ℕ):κ)*Polynomial.derivative p*F₁*G₁+ p*(Polynomial.derivative F₁*G₁)):=by
                     rw [h1,h2,pow_succ];ring
         have hR:Polynomial.C ((a+1:ℕ):κ)*F*Polynomial.derivative G= p^(r+e-1)*(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ)* Polynomial.derivative p*F₁*G₁+ p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)):=by
           rw [hF₁,hG₁,hderiv_pow e G₁]
           have h1:r+(e-1)=r+e-1:=by omega
           have h2:r+e=(r+e-1)+1:=by omega
           set K:ℕ:=r+e-1
           calc Polynomial.C ((a+1:ℕ):κ)*(p^r*F₁)* (Polynomial.C (e:κ)*p^(e-1)*Polynomial.derivative p*G₁+ p^e*Polynomial.derivative G₁)
               =p^(r+(e-1))*(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ)* Polynomial.derivative p*F₁*G₁)+ p^(r+e)*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁):=by
                   rw [pow_add,pow_add];ring
             _=p^K*(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ)* Polynomial.derivative p*F₁*G₁+ p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)):=by
                   rw [h1,h2,pow_succ];ring
         rw [hL,hR] at h
         have hcanc:=mul_left_cancel₀ (pow_ne_zero (r+e-1) hp_irr.ne_zero) h
         congr 1
         calc p*(Polynomial.derivative F₁*G₁- Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁)
             =(Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁+ p*(Polynomial.derivative F₁*G₁))- Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁- p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁):=by ring
           _=(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ)* Polynomial.derivative p*F₁*G₁+ p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁))- Polynomial.C (r:κ)*Polynomial.derivative p*F₁*G₁- p*(Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁):=by rw [hcanc]
           _=(Polynomial.C ((a+1:ℕ):κ)*Polynomial.C (e:κ)-Polynomial.C (r:κ))* Polynomial.derivative p*F₁*G₁:=by ring
       have hcanc2:=mul_left_cancel₀ (pow_ne_zero (r+e-1) hp_irr.ne_zero) hstep
       have hp_dvd_rhs:p∣Polynomial.C (((a+1)*e-r:ℕ):κ)* Polynomial.derivative p*F₁*G₁:=
         ⟨Polynomial.derivative F₁*G₁-Polynomial.C ((a+1:ℕ):κ)*F₁*Polynomial.derivative G₁, hcanc2.symm⟩
       have hpos_coeff:0<(a+1)*e-r:=by
         have:e≤(a+1)*e:=Nat.le_mul_of_pos_left e (Nat.succ_pos a)
         omega
       have hcoeff_ne:(((a+1)*e-r:ℕ):κ)≠0:=
         Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_coeff)
       have hp_dvd_prod:p∣Polynomial.derivative p*F₁*G₁:=by
         rcases hp_dvd_rhs with ⟨q,hq⟩
         refine ⟨Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)*q,?_⟩
         have h1:Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)* Polynomial.C (((a+1)*e-r:ℕ):κ)=1:=by
           rw [←map_mul,inv_mul_cancel₀ hcoeff_ne,map_one]
         calc Polynomial.derivative p*F₁*G₁
             =(Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)* Polynomial.C (((a+1)*e-r:ℕ):κ))* (Polynomial.derivative p*F₁*G₁):=by rw [h1,one_mul]
           _=Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)* (Polynomial.C (((a+1)*e-r:ℕ):κ)*Polynomial.derivative p*F₁*G₁):=by ring
           _=Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)*(p*q):=by rw [hq]
           _=p*(Polynomial.C (((((a+1)*e-r:ℕ):κ))⁻¹)*q):=by ring
       rcases hp_prime.dvd_or_dvd hp_dvd_prod with h1| hpG₁
       · rcases hp_prime.dvd_or_dvd h1 with hp_der| hpF₁
         · have hder_ne:Polynomial.derivative p≠0:=by
             intro h0
             have hC:=zB h0
             have:p.natDegree=0:=by rw [hC,Polynomial.natDegree_C]
             omega
           have hle:=Polynomial.natDegree_le_of_dvd hp_der hder_ne
           have hlt:(Polynomial.derivative p).natDegree< p.natDegree:=by
             have h1:=Polynomial.natDegree_derivative_le p
             omega
           omega
         · exact hp_not_F₁ hpF₁
       · exact hp_not_G₁ hpG₁
   rcases hGdvdF with ⟨Q,hQ⟩
   have hQ_eq:Polynomial.derivative Q*G=Polynomial.C (a:κ)*Q*Polynomial.derivative G:=by
     rw [hQ,Polynomial.derivative_mul] at h
     have h1:G*(Polynomial.derivative Q*G)= G*(Polynomial.C (a:κ)*Q*Polynomial.derivative G):=by
       have hcast:Polynomial.C ((a+1:ℕ):κ)=Polynomial.C (a:κ)+1:=by
         push_cast;rw [map_add,map_one]
       rw [hcast] at h
       calc G*(Polynomial.derivative Q*G)
           =(Polynomial.derivative G*Q+G*Polynomial.derivative Q)*G- Polynomial.derivative G*Q*G:=by ring
         _=(Polynomial.C (a:κ)+1)*(G*Q)*Polynomial.derivative G- Polynomial.derivative G*Q*G:=by rw [h]
         _=G*(Polynomial.C (a:κ)*Q*Polynomial.derivative G):=by ring
     exact mul_left_cancel₀ hG h1
   obtain ⟨c,hc⟩:=ih hQ_eq
   refine ⟨c,?_⟩
   rw [hQ,hc,pow_succ]
   ring
theorem ker_Wmat_field {κ:Type*} [Field κ] [Algebra ℂ κ]
   {a b:ℕ} (hb:1≤ b) (g:Fin (b+1)→ κ) (hg:∃j,g j≠0):
   let cκ:Fin (b*a+1)→ κ:=fun r=>aeval g (cStd a b r)
   (∃r₀,cκ r₀≠0)∧ (∀f:Fin (b*a+1)→ κ, (∀m:Fin (b*a+b-1),∑r:Fin (b*a+1),aeval g (Wmat a b m r)*f r=0)→ ∃c:κ,f=c•cκ):=by
 intro cκ
 have:CharZero κ:=charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
 let G:Polynomial κ:=∑j:Fin (b+1),Polynomial.C (g j)*Polynomial.X^j.1
 have hG_coeff:∀k:ℕ,G.coeff k=if hk:k< b+1 then g ⟨k,hk⟩ else 0:=by
   intro k
   dsimp [G]
   rw [Polynomial.finsetSum_coeff]
   by_cases hk:k< b+1
   · rw [dif_pos hk,sum_eq_single (⟨k,hk⟩:Fin (b+1))]
     · simp
     · intro j _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro hnot;exact absurd (mem_univ _) hnot
   · rw [dif_neg hk]
     refine sum_eq_zero fun j _=>?_
     rw [Polynomial.coeff_C_mul_X_pow,if_neg];omega
 have hG_ne:G≠0:=by
   rcases hg with ⟨j,hj⟩
   intro h0
   have hc:=congrArg (fun p:Polynomial κ=>p.coeff j.1) h0
   rw [hG_coeff,dif_pos j.2,Polynomial.coeff_zero] at hc
   exact hj hc
 have hG_map:Polynomial.map (aeval g).toRingHom (GPolyStd b)=G:=by
   dsimp [GPolyStd,G]
   rw [Polynomial.map_sum]
   refine sum_congr rfl fun j _=>?_
   simp [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
 have hcκ_eq:∀r:Fin (b*a+1),cκ r=(G^a).coeff r.1:=by
   intro r
   dsimp [cκ,cStd]
   have h1:=congrArg (fun p:Polynomial κ=>p.coeff r.1)
     (congrArg (· ^a) hG_map)
   rw [←Polynomial.map_pow,Polynomial.coeff_map] at h1
   exact h1
 have hGa_gt:∀k:ℕ,b*a< k→ (G^a).coeff k=0:=by
   intro k hk
   have h1:=congrArg (fun p:Polynomial κ=>p.coeff k)
     (congrArg (· ^a) hG_map)
   rw [←Polynomial.map_pow,Polynomial.coeff_map,ze a b k hk,map_zero] at h1
   exact h1.symm
 refine ⟨?_,?_⟩
 · have hGa_ne:G^a≠0:=pow_ne_zero a hG_ne
   by_contra hall
   push Not at hall
   apply hGa_ne
   apply Polynomial.ext
   intro k
   rw [Polynomial.coeff_zero]
   by_cases hk:k< b*a+1
   · rw [←hcκ_eq ⟨k,hk⟩];exact hall ⟨k,hk⟩
   · exact hGa_gt k (by omega)
 · intro f hf
   let F:Polynomial κ:=∑r:Fin (b*a+1),Polynomial.C (f r)*Polynomial.X^r.1
   have hW0:Polynomial.C (b:κ)*Polynomial.derivative F*G- Polynomial.C ((b*a:ℕ):κ)*F*Polynomial.derivative G=0:=by
     have hwr:=zo a b g f
     apply Polynomial.ext
     intro k
     rw [Polynomial.coeff_zero]
     by_cases hk:k< b*a+b-1
     · rw [hwr.1 ⟨k,hk⟩,hf ⟨k,hk⟩]
     · exact hwr.2 k (by omega)
   have hderiv:Polynomial.derivative F*G=Polynomial.C (a:κ)*F*Polynomial.derivative G:=by
     have hb_ne:Polynomial.C (b:κ)≠0:=
       Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
     apply mul_left_cancel₀ hb_ne
     have h1:=sub_eq_zero.mp hW0
     simpa only [Nat.cast_mul,Polynomial.C_mul,mul_assoc] using h1
   obtain ⟨c,hc⟩:=poly_deriv_eq_mul_pow a hG_ne hderiv
   refine ⟨c,?_⟩
   funext r
   have hFc:F.coeff r.1=f r:=by
     dsimp [F]
     rw [Polynomial.finsetSum_coeff,sum_eq_single r]
     · simp
     · intro r' _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro hnot;exact absurd (mem_univ _) hnot
   have hcoeff:=congrArg (fun p:Polynomial κ=>p.coeff r.1) hc
   rw [hFc,Polynomial.coeff_C_mul,←hcκ_eq r] at hcoeff
   exact hcoeff
end CharZeroDerivative
section Dehomogenization
abbrev AffRing (b:ℕ):=MvPolynomial (Fin b) ℂ
end Dehomogenization
section LocalSplitting
structure LocalSplittingData (a b:ℕ) (L:Type*) [CommRing L] [Algebra ℂ L]
   (g:Fin (b+1)→ L) where
 φL:(Fin (b*a+b-1)→ L)→ₗ[L] (Fin (b*a+1)→ L)
 θL:(Fin (b*a+1)→ L)→ₗ[L] L
 r₀:Fin (b*a+1)
 hc_unit:IsUnit (aeval g (cStd a b r₀))
 eCol:Fin (b-1)⊕Fin (b*a)≃Fin (b*a+b-1)
 M_sub:Matrix (Fin (b*a)) (Fin (b*a)) L
 hM_sub_eq:∀(i j:Fin (b*a)), M_sub i j=aeval g (Wmat a b (eCol (Sum.inr j)) (r₀.succAbove i))
 hM_unit:IsUnit M_sub.det
 p1:(Fin (b*a+b-1)→ L)→ₗ[L] (Fin (b-1)→ L)
 i1:(Fin (b-1)→ L)→ₗ[L] (Fin (b*a+b-1)→ L)
 p0:(Fin (b*a+1)→ L)→ₗ[L] L
 i0:L→ₗ[L] (Fin (b*a+1)→ L)
 h:(Fin (b*a+1)→ L)→ₗ[L] (Fin (b*a+b-1)→ L)
 hp0_eq:p0=θL
 hφ_def:∀u r,φL u r=∑m:Fin (b*a+b-1),aeval g (Wmat a b m r)*u m
 hθ_def:∀v,θL v=∑r:Fin (b*a+1),aeval g (cStd a b r)*v r
 hθ_comp_φ:∀u,θL (φL u)=0
 hφ_comp_i1:∀u,φL (i1 u)=0
 hp1_comp_i1:∀u,p1 (i1 u)=u
 hp0_comp_i0:∀t,p0 (i0 t)=t
 hhomotopy_neg1:∀u,h (φL u)+i1 (p1 u)=u
 hhomotopy_0:∀v,φL (h v)+i0 (p0 v)=v
private lemma exists_det_ne_zero_submatrix {κ:Type*} [Field κ] {m d:ℕ}
   (M:Matrix (Fin d) (Fin m) κ) (hsurj:Function.Surjective M.mulVec):
   ∃(k:ℕ) (hk:k+d=m) (e:Fin k⊕Fin d≃Fin m), (M.submatrix id (fun j:Fin d=>e (Sum.inr j))).det≠0:=by
 classical
 have hspan:Submodule.span κ (Set.range (fun j:Fin m=>fun i:Fin d=>M i j))=⊤:=by
   rw [eq_top_iff]
   intro v _
   obtain ⟨u,hu⟩:=hsurj v
   have hv:v=∑j:Fin m,u j•(fun i:Fin d=>M i j):=by
     funext i
     rw [←congrFun hu i,mulVec,dotProduct]
     simp [Finset.sum_apply,mul_comm]
   rw [hv]
   exact Submodule.sum_mem _ fun j _=>
     Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
 let col:Fin m→ (Fin d→ κ):=fun j i=>M i j
 obtain ⟨bSet,hb_sub,hb_span,hb_li⟩:=exists_linearIndependent κ (Set.range col)
 have hb_top:⊤≤ Submodule.span κ bSet:=by rw [hb_span,hspan]
 have hb_fin:bSet.Finite:=Set.Finite.subset (Set.finite_range col) hb_sub
 let bFin:Finset (Fin d→ κ):=hb_fin.toFinset
 have hbFin_eq:(bFin:Set (Fin d→ κ))=bSet:=Set.Finite.coe_toFinset hb_fin
 let pickCol:bFin→ Fin m:=fun v=>Classical.choose (hb_sub (hb_fin.mem_toFinset.mp v.2))
 have hpick_spec:∀v:bFin,col (pickCol v)=v.1:=
   fun v=>Classical.choose_spec (hb_sub (hb_fin.mem_toFinset.mp v.2))
 have hpick_inj:Function.Injective pickCol:=by
   intro v₁ v₂ h
   apply Subtype.ext
   rw [←hpick_spec v₁,←hpick_spec v₂,h]
 let Ifin:Finset (Fin m):=univ.image pickCol
 let eB:bFin≃Ifin:=ofBijective
   (fun v=>⟨pickCol v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩)
   ⟨fun v₁ v₂ h=>hpick_inj (congrArg Subtype.val h), fun ⟨j,hj⟩=>by
      obtain ⟨v,_,hv⟩:=mem_image.mp hj
      exact ⟨v,Subtype.ext hv⟩⟩
 have hli_Ifin:LinearIndependent κ (fun j:Ifin=>col j.1):=by
   have hcomp:(fun j:Ifin=>col j.1)=(fun v:bFin=>v.1)∘eB.symm:=by
     funext j
     have heq:(eB (eB.symm j)).1=j.1:=congrArg Subtype.val (eB.apply_symm_apply j)
     rw [←heq]
     exact hpick_spec (eB.symm j)
   rw [hcomp]
   have hli':LinearIndependent κ (fun v:bFin=>v.1):=by
     have:(fun v:bFin=>v.1)=Subtype.val∘(setCongr hbFin_eq):=rfl
     rw [this]
     exact hb_li.comp _ (setCongr hbFin_eq).injective
   exact hli'.comp eB.symm eB.symm.injective
 let hbas:Module.Basis Ifin κ (Fin d→ κ):=
   Module.Basis.mk hli_Ifin
     (by
       have hrange:Set.range (fun j:Ifin=>col j.1)=bSet:=by
         ext w
         constructor
         · rintro ⟨j,rfl⟩
           dsimp only
           have heq:(eB (eB.symm j)).1=j.1:=congrArg Subtype.val (eB.apply_symm_apply j)
           have hval:(eB (eB.symm j)).1=pickCol (eB.symm j):=rfl
           rw [←heq,hval,hpick_spec (eB.symm j)]
           exact hb_fin.mem_toFinset.mp (eB.symm j).2
         · intro hw
           let v:bFin:=⟨w,hb_fin.mem_toFinset.mpr hw⟩
           exact ⟨eB v,hpick_spec v⟩
       rw [hrange]
       exact hb_top)
 have hcard:Ifin.card=d:=by
   have h1:=Module.finrank_eq_card_basis hbas
   rw [Module.finrank_fin_fun] at h1
   simpa [Fintype.card_coe] using h1.symm
 have hle:d≤ m:=by
   rw [←hcard]
   calc Ifin.card≤(univ:Finset (Fin m)).card:=card_le_univ _
     _=m:=Fintype.card_fin m
 refine ⟨m-d,Nat.sub_add_cancel hle,?_,?_⟩
 · let eI:Fin d≃Ifin:=(Fintype.equivFinOfCardEq (by simp [hcard])).symm
   let IfinC:Finset (Fin m):=Ifinᶜ
   have hcardC:IfinC.card=m-d:=by
     have:=card_compl Ifin
     rw [Fintype.card_fin,hcard] at this
     exact this
   let eC:Fin (m-d)≃IfinC:=(Fintype.equivFinOfCardEq (by simp [hcardC])).symm
   refine
     {toFun:=Sum.elim (fun i=>(eC i).1) (fun j=>(eI j).1)
      invFun:=fun x=>
         if hx:x∈Ifin then Sum.inr (eI.symm ⟨x,hx⟩)
         else Sum.inl (eC.symm ⟨x,mem_compl.mpr hx⟩)
      left_inv:=fun s=>by
         cases s with
         | inl i=>
           have hni:(eC i).1∉Ifin:=mem_compl.mp (eC i).2
           simp [hni]
         | inr j=>
           have hi:(eI j).1∈Ifin:=(eI j).2
           simp [hi]
      right_inv:=fun x=>by
         by_cases hx:x∈Ifin
         · simp [hx]
         · simp [hx]}
 · let eI:Fin d≃Ifin:=(Fintype.equivFinOfCardEq (by simp [hcard])).symm
   let B:Matrix (Fin d) (Fin d) κ:=M.submatrix id (fun j:Fin d=>(eI j).1)
   change B.det≠0
   have hli:LinearIndependent κ (fun j:Fin d=>fun i:Fin d=>B i j):=
     hli_Ifin.comp eI eI.injective
   have hker:B.mulVecLin.ker=⊥:=by
     rw [Submodule.eq_bot_iff]
     intro u hu
     have hsum:(∑j:Fin d,u j•(fun i:Fin d=>B i j))=0:=by
       funext i
       have hi:=congrFun hu i
       simpa [mulVecLin_apply,mulVec,dotProduct,mul_comm] using hi
     have hz:=Fintype.linearIndependent_iff.mp hli u hsum
     funext j;exact hz j
   have hinj:Function.Injective B.mulVecLin:=LinearMap.ker_eq_bot.mp hker
   have hsurjB:Function.Surjective B.mulVecLin:=LinearMap.injective_iff_surjective.mp hinj
   let eBlin:(Fin d→ κ)≃ₗ[κ] (Fin d→ κ):=LinearEquiv.ofBijective B.mulVecLin ⟨hinj,hsurjB⟩
   let C:Matrix (Fin d) (Fin d) κ:=LinearMap.toMatrix' eBlin.symm.toLinearMap
   have hBC:B*C=1:=by
     apply toLin'.injective
     apply LinearMap.ext;intro u;funext i
     have h:=congrFun (eBlin.apply_symm_apply u) i
     simp only [toLin'_mul,toLin'_one,LinearMap.comp_apply,LinearMap.id_apply, C,toLin'_toMatrix',LinearEquiv.coe_toLinearMap]
     exact h
   intro hdet0
   have h1:=congrArg det hBC
   rw [det_mul,hdet0,zero_mul,det_one] at h1
   exact zero_ne_one h1
noncomputable def buildLocalSplitting {a b:ℕ} (_ha:1≤ a) (hb:2≤ b)
   (k:Fin (b+1)) (𝔪:Ideal (AffRing b)) [𝔪.IsMaximal]:
   LocalSplittingData a b (Localization.AtPrime 𝔪)
     (fun j=>algebraMap (AffRing b) (Localization.AtPrime 𝔪)
       (k.insertNth (α:=fun _=>AffRing b) (1:AffRing b) (fun i:Fin b=>X i) j)):=by
 classical
 let L:=Localization.AtPrime 𝔪
 let gA:Fin (b+1)→ AffRing b:=
   k.insertNth (1:AffRing b) (fun i:Fin b=>X i)
 let gL:Fin (b+1)→ L:=fun j=>algebraMap (AffRing b) L (gA j)
 let κ:=IsLocalRing.ResidueField L
 let res:L→+*κ:=IsLocalRing.residue L
 letI:Algebra ℂ κ:=RingHom.toAlgebra (res.comp (algebraMap ℂ L))
 let gκ:Fin (b+1)→ κ:=fun j=>res (gL j)
 have hgk:gκ k=1:=by
   dsimp [gκ,gL,gA]
   rw [Fin.insertNth_apply_same,map_one,map_one]
 have haeval_res:∀P:MvPolynomial (Fin (b+1)) ℂ, res (aeval (R:=ℂ) (S₁:=L) gL P)=aeval gκ P:=by
   intro P
   have hcomp:res.comp (aeval (R:=ℂ) (S₁:=L) gL).toRingHom= (aeval gκ).toRingHom:=by
     apply ringHom_ext
     · intro c;simp [RingHom.algebraMap_toAlgebra]
     · intro j;simp [gκ]
   exact DFunLike.congr_fun hcomp P
 have hker:=ker_Wmat_field (a:=a) (b:=b) (by omega) gκ ⟨k,by rw [hgk];exact one_ne_zero⟩
 let r₀:Fin (b*a+1):=Classical.choose hker.1
 have hr₀_ne:aeval gκ (cStd a b r₀)≠0:=Classical.choose_spec hker.1
 have hc_unit:IsUnit (aeval gL (cStd a b r₀)):=by
   have hres_ne:res (aeval gL (cStd a b r₀))≠0:=by
     rw [haeval_res];exact hr₀_ne
   exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_ne
 let cL:Fin (b*a+1)→ L:=fun r=>aeval gL (cStd a b r)
 let cκ:Fin (b*a+1)→ κ:=fun r=>aeval gκ (cStd a b r)
 let Mκ:Matrix (Fin (b*a)) (Fin (b*a+b-1)) κ:=
   fun i m=>aeval gκ (Wmat a b m (r₀.succAbove i))
 have hMκ_surj:Function.Surjective Mκ.mulVec:=by
   let Wκ:Matrix (Fin (b*a+b-1)) (Fin (b*a+1)) κ:=
     fun m r=>aeval gκ (Wmat a b m r)
   have hkerW:∀v:Fin (b*a+1)→ κ,Wκ.mulVec v=0→∃c:κ,v=c•cκ:=
     fun v hv=>hker.2 v (fun m=>congrFun hv m)
   have hT_inj:Function.Injective Mκ.transpose.mulVecLin:=by
     rw [←LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
     intro y hy
     let yExt:Fin (b*a+1)→ κ:=r₀.insertNth (0:κ) y
     have hWy:Wκ.mulVec yExt=0:=by
       funext m
       have hm:=congrFun hy m
       simp only [mulVecLin_apply,mulVec,dotProduct, Mκ,Pi.zero_apply] at hm
       change∑r:Fin (b*a+1),aeval gκ (Wmat a b m r)*yExt r=0
       rw [Fin.sum_univ_succAbove _ r₀]
       simp only [yExt,Fin.insertNth_apply_same,mul_zero,zero_add, Fin.insertNth_apply_succAbove]
       exact hm
     obtain ⟨c,hc⟩:=hkerW yExt hWy
     have hc0:c=0:=by
       have h0:=congrFun hc r₀
       simp only [yExt,Fin.insertNth_apply_same,Pi.smul_apply,smul_eq_mul] at h0
       exact (mul_eq_zero.mp h0.symm).resolve_right hr₀_ne
     funext i
     have hi:=congrFun hc (r₀.succAbove i)
     simp only [yExt,Fin.insertNth_apply_succAbove,hc0,zero_smul,Pi.zero_apply] at hi
     exact hi
   have hrankT:Mκ.transpose.rank=b*a:=by
     have:=LinearMap.finrank_range_of_inj hT_inj
     simpa [rank,Module.finrank_fin_fun] using this
   have hrank:Module.finrank κ (LinearMap.range Mκ.mulVecLin)=b*a:=by
     change Mκ.rank=b*a
     rw [←rank_transpose,hrankT]
   have htop:LinearMap.range Mκ.mulVecLin=⊤:=
     Submodule.eq_top_of_finrank_eq (by rw [hrank,Module.finrank_fin_fun])
   exact LinearMap.range_eq_top.mp htop
 have hex_sub:=exists_det_ne_zero_submatrix Mκ hMκ_surj
 let kcol:ℕ:=Classical.choose hex_sub
 have hex_sub1:=Classical.choose_spec hex_sub
 have hkcol:kcol+b*a=b*a+b-1:=Classical.choose hex_sub1
 have hex_sub2:=Classical.choose_spec hex_sub1
 let eCol0:Fin kcol⊕Fin (b*a)≃Fin (b*a+b-1):=Classical.choose hex_sub2
 have hdetκ:(Mκ.submatrix id (fun j:Fin (b*a)=>eCol0 (Sum.inr j))).det≠0:=
   Classical.choose_spec hex_sub2
 have hk_eq:kcol=b-1:=by omega
 let eCol:Fin (b-1)⊕Fin (b*a)≃Fin (b*a+b-1):=
   (sumCongr (finCongr hk_eq.symm) (Equiv.refl _)).trans eCol0
 let M_sub:Matrix (Fin (b*a)) (Fin (b*a)) L:=
   fun i j=>aeval gL (Wmat a b (eCol (Sum.inr j)) (r₀.succAbove i))
 have hM_unit:IsUnit M_sub.det:=by
   have hres_det:res M_sub.det≠0:=by
     rw [RingHom.map_det]
     have hmat:res.mapMatrix M_sub=Mκ.submatrix id (fun j=>eCol0 (Sum.inr j)):=by
       ext i j
       simp only [M_sub,Mκ,eCol,trans_apply,sumCongr_apply,Sum.map_inr]
       exact haeval_res _
     rw [hmat]
     exact hdetκ
   exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_det
 let φL:(Fin (b*a+b-1)→ L)→ₗ[L] (Fin (b*a+1)→ L):=
   (of (fun r m=>aeval gL (Wmat a b m r))).mulVecLin
 let θL:(Fin (b*a+1)→ L)→ₗ[L] L:=
   {toFun:=fun v=>∑r:Fin (b*a+1),cL r*v r
    map_add':=fun v₁ v₂=>by simp [mul_add,sum_add_distrib]
    map_smul':=fun t v=>by
       simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
       rw [mul_sum]
       refine sum_congr rfl fun r _=>by ring}
 have hθ_comp_φ:∀u,θL (φL u)=0:=by
   intro u
   dsimp [θL,φL,cL]
   simp only [mulVec,dotProduct,of_apply,mul_sum]
   rw [sum_comm]
   refine sum_eq_zero fun m _=>?_
   have hsyz:=congrArg (aeval gL) (Wmat_mul_cStd a b m)
   rw [map_sum,map_zero] at hsyz
   calc∑r:Fin (b*a+1),aeval gL (cStd a b r)* (aeval gL (Wmat a b m r)*u m)
       =(∑r:Fin (b*a+1),aeval gL (Wmat a b m r)* aeval gL (cStd a b r))*u m:=by
         rw [sum_mul]
         refine sum_congr rfl fun r _=>by ring
     _=0*u m:=by rw [←hsyz];congr 1;refine sum_congr rfl fun r _=>(map_mul _ _ _).symm
     _=0:=zero_mul _
 let M_left:Matrix (Fin (b*a)) (Fin (b-1)) L:=
   fun i j=>aeval gL (Wmat a b (eCol (Sum.inl j)) (r₀.succAbove i))
 let M_inv:Matrix (Fin (b*a)) (Fin (b*a)) L:=M_sub⁻¹
 have hM_mul_inv:M_sub*M_inv=1:=mul_nonsing_inv M_sub hM_unit
 have hM_inv_mul:M_inv*M_sub=1:=nonsing_inv_mul M_sub hM_unit
 let c₀_inv:L:=(hc_unit.unit⁻¹:Lˣ)
 have hc₀_mul:cL r₀*c₀_inv=1:=hc_unit.mul_val_inv
 have hφ_rest:∀u i,φL u (r₀.succAbove i)= M_left.mulVec (fun j=>u (eCol (Sum.inl j))) i+ M_sub.mulVec (fun j=>u (eCol (Sum.inr j))) i:=by
   intro u i
   change∑m:Fin (b*a+b-1),aeval gL (Wmat a b m (r₀.succAbove i))*u m=_
   rw [←Equiv.sum_comp eCol,Fintype.sum_sum_type]
   rfl
 have hzero_of_rest_and_θ:∀w:Fin (b*a+1)→ L, θL w=0→ (∀i:Fin (b*a),w (r₀.succAbove i)=0)→ w=0:=by
   intro w hθw hrest
   funext r
   refine Fin.succAboveCases r₀ ?_ ?_ r
   · have h1:=hθw
     dsimp [θL] at h1
     rw [Fin.sum_univ_succAbove _ r₀] at h1
     have hsum0:(∑i:Fin (b*a),cL (r₀.succAbove i)*w (r₀.succAbove i))=0:=
       sum_eq_zero fun i _=>by rw [hrest i,mul_zero]
     rw [hsum0,add_zero] at h1
     calc w r₀=1*w r₀:=(one_mul _).symm
       _=(c₀_inv*cL r₀)*w r₀:=by rw [mul_comm c₀_inv,hc₀_mul]
       _=c₀_inv*(cL r₀*w r₀):=by ring
       _=0:=by rw [h1,mul_zero]
   · exact hrest
 let splitVec:(Fin (b-1)→ L)→ (Fin (b*a)→ L)→ (Fin (b*a+b-1)→ L):=
   fun uL uR m=>Sum.elim uL uR (eCol.symm m)
 let p1:(Fin (b*a+b-1)→ L)→ₗ[L] (Fin (b-1)→ L):=
   {toFun:=fun u j=>u (eCol (Sum.inl j))
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
 let i1:(Fin (b-1)→ L)→ₗ[L] (Fin (b*a+b-1)→ L):=
   {toFun:=fun u=>splitVec u (-(M_inv.mulVec (M_left.mulVec u)))
    map_add':=fun u₁ u₂=>by
       funext m;dsimp [splitVec]
       cases eCol.symm m with
       | inl j=>rfl
       | inr j=>
         simp only [Sum.elim_inr,mulVec_add,Pi.neg_apply,Pi.add_apply]
         ring
    map_smul':=fun t u=>by
       funext m;dsimp [splitVec]
       cases eCol.symm m with
       | inl j=>rfl
       | inr j=>
         simp only [Sum.elim_inr,mulVec_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
         ring}
 let i0:L→ₗ[L] (Fin (b*a+1)→ L):=
   {toFun:=fun t=>(t*c₀_inv)•Pi.single r₀ (1:L)
    map_add':=fun t₁ t₂=>by simp [add_mul,add_smul]
    map_smul':=fun s t=>by simp [mul_assoc,mul_smul]}
 let h:(Fin (b*a+1)→ L)→ₗ[L] (Fin (b*a+b-1)→ L):=
   {toFun:=fun v=>splitVec 0 (M_inv.mulVec (fun i=>(v-i0 (θL v)) (r₀.succAbove i)))
    map_add':=fun v₁ v₂=>by
       funext m;dsimp [splitVec]
       cases eCol.symm m with
       | inl j=>simp
       | inr j=>
         simp only [Sum.elim_inr]
         have hsub:(fun i=>v₁ (r₀.succAbove i)+v₂ (r₀.succAbove i)- i0 (θL (v₁+v₂)) (r₀.succAbove i))= (fun i=>v₁ (r₀.succAbove i)-i0 (θL v₁) (r₀.succAbove i))+ (fun i=>v₂ (r₀.succAbove i)-i0 (θL v₂) (r₀.succAbove i)):=by
           funext i;simp only [map_add,Pi.add_apply];ring
         rw [hsub,mulVec_add];rfl
    map_smul':=fun t v=>by
       funext m;dsimp [splitVec]
       cases eCol.symm m with
       | inl j=>simp
       | inr j=>
         simp only [Sum.elim_inr]
         have hsub:(fun i=>t*v (r₀.succAbove i)-i0 (θL (t•v)) (r₀.succAbove i))= t•(fun i=>v (r₀.succAbove i)-i0 (θL v) (r₀.succAbove i)):=by
           funext i
           rw [map_smul,map_smul]
           simp only [Pi.smul_apply,smul_eq_mul]
           ring
         rw [hsub,mulVec_smul];rfl}
 have hp0_comp_i0:∀t,θL (i0 t)=t:=by
   intro t
   dsimp [θL,i0]
   rw [sum_eq_single r₀]
   · simp only [Pi.single_eq_same]
     calc cL r₀*(t*c₀_inv*1)=t*(cL r₀*c₀_inv):=by ring
       _=t:=by rw [hc₀_mul,mul_one]
   · intro r _ hr;simp [Pi.single_eq_of_ne hr]
   · intro hnot;exact absurd (mem_univ _) hnot
 refine
   {φL:=φL
    θL:=θL
    r₀:=r₀
    hc_unit:=hc_unit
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
       have hL_eq:(fun j=>i1 u (eCol (Sum.inl j)))=u:=by
         funext j;simp [i1,splitVec]
       have hR_eq:(fun j=>i1 u (eCol (Sum.inr j)))=-(M_inv.mulVec (M_left.mulVec u)):=by
         funext j;simp [i1,splitVec]
       rw [hL_eq,hR_eq,mulVec_neg,mulVec_mulVec,hM_mul_inv,one_mulVec]
       simp
    hp1_comp_i1:=fun u=>by funext j;simp [p1,i1,splitVec]
    hp0_comp_i0:=hp0_comp_i0
    hhomotopy_neg1:=fun u=>by
       funext m
       have hrest_eq:(fun i=>(φL u-i0 (θL (φL u))) (r₀.succAbove i))= M_left.mulVec (fun j=>u (eCol (Sum.inl j)))+ M_sub.mulVec (fun j=>u (eCol (Sum.inr j))):=by
         funext i
         rw [hθ_comp_φ,map_zero,sub_zero,hφ_rest]
         rfl
       have hmul:M_inv.mulVec (fun i=>(φL u-i0 (θL (φL u))) (r₀.succAbove i))= M_inv.mulVec (M_left.mulVec (fun j=>u (eCol (Sum.inl j))))+ (fun j=>u (eCol (Sum.inr j))):=by
         rw [hrest_eq,mulVec_add]
         congr 1
         rw [mulVec_mulVec,hM_inv_mul,one_mulVec]
       simp only [Pi.add_apply,h,i1,p1,LinearMap.coe_mk,AddHom.coe_mk,splitVec,hmul]
       cases he:eCol.symm m with
       | inl j=>
         have hm:m=eCol (Sum.inl j):=(symm_apply_eq eCol).mp he
         subst hm;simp
       | inr j=>
         have hm:m=eCol (Sum.inr j):=(symm_apply_eq eCol).mp he
         subst hm;simp
    hhomotopy_0:=fun v=>by
       have hdiff:φL (h v)-(v-i0 (θL v))=0:=by
         apply hzero_of_rest_and_θ
         · rw [map_sub,map_sub,hθ_comp_φ,hp0_comp_i0];ring
         · intro i
           rw [Pi.sub_apply,hφ_rest]
           have hL0:(fun j=>h v (eCol (Sum.inl j)))=0:=by
             funext j;simp [h,splitVec]
           have hR:(fun j=>h v (eCol (Sum.inr j)))= M_inv.mulVec (fun i'=>(v-i0 (θL v)) (r₀.succAbove i')):=by
             funext j;simp [h,splitVec]
           rw [hL0,mulVec_zero,hR,mulVec_mulVec,hM_mul_inv,one_mulVec]
           simp
       have:=sub_eq_zero.mp hdiff
       rw [this];abel}
end LocalSplitting

section LocalQisAndHomotopyTransfer
structure qp (L:Type*) [CommRing L] [Algebra ℂ L]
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
namespace qp
variable {L:Type*} [CommRing L] [Algebra ℂ L]
 {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
 [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
 {φ:Matrix V E L} (S:qp L E V E' V' φ)
noncomputable def ofLocalSplitting {a b:ℕ} {g:Fin (b+1)→ L}
   (D:LocalSplittingData a b L g):
   qp L (Fin (b*a+b-1)) (Fin (b*a+1)) (Fin (b-1)) Unit
     (fun r m=>aeval g (Wmat a b m r)) where
 pE:=LinearMap.toMatrix' D.p1
 iE:=LinearMap.toMatrix' D.i1
 pV:=fun _ r=>D.p0 (Pi.single r 1)
 iV:=fun r _=>D.i0 1 r
 H:=LinearMap.toMatrix' D.h
 hp:=by
   ext _ m
   change∑r:Fin (b*a+1),D.p0 (Pi.single r 1)*aeval g (Wmat a b m r)=0
   have hφ:D.φL (Pi.single m 1)=fun r=>aeval g (Wmat a b m r):=by
     funext r;rw [D.hφ_def,sum_eq_single m]
     · simp
     · intro m' _ hne;simp [Pi.single_eq_of_ne hne]
     · intro h;exact absurd (mem_univ m) h
   have h0:=D.hθ_comp_φ (Pi.single m 1)
   rw [←D.hp0_eq,hφ] at h0
   have hsum:(fun r=>aeval g (Wmat a b m r))= ∑r:Fin (b*a+1),aeval g (Wmat a b m r)•Pi.single r (1:L):=by
     funext r;rw [Finset.sum_apply,sum_eq_single r]
     · simp
     · intro r' _ hne;simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h;exact absurd (mem_univ r) h
   rw [hsum,map_sum] at h0
   simpa [map_smul,smul_eq_mul,mul_comm] using h0
 hi:=by
   ext r j
   change∑m:Fin (b*a+b-1), aeval g (Wmat a b m r)*D.i1 (Pi.single j 1) m=0
   rw [←D.hφ_def]
   exact congrFun (D.hφ_comp_i1 (Pi.single j 1)) r
 hpiE:=by
   rw [←LinearMap.toMatrix'_comp]
   have hcomp:D.p1.comp D.i1=LinearMap.id:=LinearMap.ext D.hp1_comp_i1
   rw [hcomp,LinearMap.toMatrix'_id]
 hpiV:=by
   ext _ _
   change∑r:Fin (b*a+1),D.p0 (Pi.single r 1)*D.i0 1 r=1
   have hsum:D.i0 1=∑r:Fin (b*a+1),D.i0 1 r•Pi.single r (1:L):=by
     funext r;rw [Finset.sum_apply,sum_eq_single r]
     · simp
     · intro r' _ hne;simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h;exact absurd (mem_univ r) h
   have h1:=D.hp0_comp_i0 1
   rw [hsum,map_sum] at h1
   simpa [map_smul,smul_eq_mul,mul_comm] using h1
 hHE:=by
   have hφmat:(fun r m=>aeval g (Wmat a b m r))=LinearMap.toMatrix' D.φL:=by
     ext r m;simp only [LinearMap.toMatrix'_apply,D.hφ_def]
     rw [sum_eq_single m]
     · simp
     · intro m' _ hne;simp [Pi.single_eq_of_ne hne]
     · intro h;exact absurd (mem_univ m) h
   rw [hφmat,←LinearMap.toMatrix'_comp,←LinearMap.toMatrix'_comp,←map_add]
   have h1:D.h.comp D.φL+D.i1.comp D.p1=LinearMap.id:=LinearMap.ext D.hhomotopy_neg1
   rw [h1,LinearMap.toMatrix'_id]
 hHV:=by
   ext r₁ r₂
   have h1:=congrFun (D.hhomotopy_0 (Pi.single r₂ 1)) r₁
   simp only [Pi.add_apply,D.hφ_def] at h1
   change (∑m:Fin (b*a+b-1),aeval g (Wmat a b m r₁)*D.h (Pi.single r₂ 1) m)+ (∑_:Unit,D.i0 1 r₁*D.p0 (Pi.single r₂ 1))=(1:Matrix (Fin (b*a+1)) (Fin (b*a+1)) L) r₁ r₂
   have hio:D.i0 (D.p0 (Pi.single r₂ 1)) r₁=D.i0 1 r₁*D.p0 (Pi.single r₂ 1):=by
     have:D.p0 (Pi.single r₂ 1)=D.p0 (Pi.single r₂ 1)•(1:L):=by simp
     conv_lhs=>rw [this,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
   rw [sum_const,card_univ,Fintype.card_unique,one_smul,←hio,h1]
   by_cases h:r₁=r₂
   · subst h;simp
   · simp [one_apply_ne h,Pi.single_eq_of_ne h]
end qp
end LocalQisAndHomotopyTransfer

lemma Wmat_eq_M_entry (a b:ℕ) (e:Fin ((b+2)*a+b+1)) (v:Fin ((b+2)*a+1)):
   let m:=b+2;let K:=m*a;let R:=MvPolynomial (Fin (m+1)) ℂ
   Wmat a m e v= let q:=e.1+1-v.1
     if h:v.1≤ e.1+1∧q≤ m then (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R))
     else 0:=by
 intro m K R
 dsimp [Wmat]
 split_ifs with h
 · rw [←C_mul']
   congr 1
   rw [Nat.cast_sub h.1]
   simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast, map_sub,map_mul,map_add,map_one,map_natCast,m,K]
   push_cast;ring
 · rfl

end MO181518

theorem mo_181518_R1_H2_R1_H4_R1_H1_case1Proof:OMA.R_mo_181518_R1_H2_R1_H4_R1_H1_R1.H1:=by
 intro a b ha k 𝔪 hmax
 dsimp only
 let m:=b+2
 let K:=m*a
 let R:=MvPolynomial (Fin (m+1)) ℂ
 let A:=MO181518.AffRing m
 let L:=Localization.AtPrime 𝔪
 let σ:R→ₐ[ℂ] L:=(IsScalarTower.toAlgHom ℂ A L).comp (aeval (k.insertNth (α:=fun _=>A) 1 X))
 let D:=MO181518.buildLocalSplitting (a:=a) (b:=m) ha (by omega) k 𝔪
 let S:=MO181518.qp.ofLocalSplitting D
 have hσ_eq:∀P:R,aeval (R:=ℂ)
     (fun j=>algebraMap A L (k.insertNth (α:=fun _=>A) (1:A) (fun i:Fin m=>X i) j)) P=σ P:=by
   intro P
   have hcomp:aeval (R:=ℂ)
       (fun j=>algebraMap A L (k.insertNth (α:=fun _=>A) (1:A) (fun i:Fin m=>X i) j))=σ:=by
     apply algHom_ext;intro j
     simp [σ];rfl
   exact congrArg (fun f=>f P) hcomp
 have hW_eq:(fun (r:Fin (m*a+1)) (m_1:Fin (m*a+m-1))=>
     aeval (R:=ℂ)
       (fun j=>algebraMap A L (k.insertNth (α:=fun _=>A) (1:A) (fun i:Fin m=>X i) j))
       (MO181518.Wmat a m m_1 r):Matrix (Fin (m*a+1)) (Fin (m*a+m-1)) L)= (fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
       if h:v.1≤ e.1+1∧q≤ m then σ (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R)) else 0):=by
   refine Matrix.ext fun v e=>?_
   rw [hσ_eq,MO181518.Wmat_eq_M_entry a b e v]
   dsimp only;split_ifs with h
   · rfl
   · exact map_zero σ
 have hpV_eq:S.pV=(fun (_:Unit) (v:Fin (K+1))=>
     σ (((∑j:Fin (m+1),Polynomial.C (X j:R)*Polynomial.X^j.1)^a).coeff v.1)):=by
   refine Matrix.ext fun _ v=>?_
   change D.p0 (Pi.single v 1)=_
   rw [D.hp0_eq,D.hθ_def,sum_eq_single v]
   · simp only [Pi.single_eq_same,mul_one]
     rw [hσ_eq];rfl
   · intro r _ hne;simp [Pi.single_eq_of_ne hne]
   · intro h;exact absurd (mem_univ v) h
 have hcongr:∀{W₁ W₂:Matrix (Fin (m*a+1)) (Fin (m*a+m-1)) L} {p₁ p₂:Matrix Unit (Fin (m*a+1)) L}, W₁=W₂→ p₁=p₂→ (p₁*W₁=0∧W₁*S.iE=0∧S.pE*S.iE=1∧p₁*S.iV=1∧S.H*W₁+S.iE*S.pE=1∧W₁*S.H+S.iV*p₁=1)→ (p₂*W₂=0∧W₂*S.iE=0∧S.pE*S.iE=1∧p₂*S.iV=1∧S.H*W₂+S.iE*S.pE=1∧W₂*S.H+S.iV*p₂=1):=by
   intro W₁ W₂ p₁ p₂ h1 h2;subst h1;subst h2;exact id
 have hall:=hcongr hW_eq hpV_eq ⟨S.hp,S.hi,S.hpiE,S.hpiV,S.hHE,S.hHV⟩
 exact ⟨S.pE,S.iE,S.iV,S.H,hall⟩

end OMACombCase1

namespace OMACombCase2

open scoped BigOperators
open MvPolynomial

namespace MO181518

section PowerEvaluation
noncomputable def GPoly (N:ℕ):Polynomial (MvPolynomial (Fin (N+1)) ℂ):=
 ∑j:Fin (N+1),Polynomial.C (X j)*Polynomial.X^(N-j.1)
noncomputable def cCoeff (m N:ℕ) (r:Fin (N*m+1)):MvPolynomial (Fin (N+1)) ℂ:=
 ((GPoly N)^m).coeff (N*m-r.1)
lemma coeff_GPoly_isHomogeneous (N k:ℕ):
   ((GPoly N).coeff k).IsHomogeneous 1:=by
 dsimp [GPoly]
 rw [Polynomial.finsetSum_coeff]
 refine IsHomogeneous.sum _ _ _ fun j _=>?_
 rw [Polynomial.coeff_C_mul_X_pow]
 split_ifs
 · exact isHomogeneous_X ℂ j
 · exact isHomogeneous_zero _ _ _
lemma coeff_GPoly_pow_isHomogeneous (m N k:ℕ):
   (((GPoly N)^m).coeff k).IsHomogeneous m:=by
 induction m generalizing k with
 | zero=>
   simp only [pow_zero,Polynomial.coeff_one]
   split_ifs
   · exact isHomogeneous_one _ _
   · exact isHomogeneous_zero _ _ _
 | succ m ih=>
   rw [pow_succ,Polynomial.coeff_mul]
   refine IsHomogeneous.sum _ _ _ fun x _=>?_
   exact (ih x.1).mul (coeff_GPoly_isHomogeneous N x.2)
lemma cCoeff_isHomogeneous (m N:ℕ) (r:Fin (N*m+1)):
   (cCoeff m N r).IsHomogeneous m:=
 coeff_GPoly_pow_isHomogeneous m N (N*m-r.1)
end PowerEvaluation

section HomogPoly
def Homog (b:ℕ) (m:ℤ):Submodule ℂ (MvPolynomial (Fin (b+1)) ℂ) where
 carrier:={p| ∀s∈p.support,(∑i:Fin (b+1),(s i:ℤ))=m}
 zero_mem' s hs:=by simp at hs
 add_mem' {p q} hp hq s hs:=by
   rcases mem_union.mp (support_add hs) with hsp| hsq
   · exact hp s hsp
   · exact hq s hsq
 smul_mem' c {p} hp s hs:=by
   have hsp:s∈p.support:=by
     have hc:coeff s (c•p)≠0:=mem_support_iff.mp hs
     rw [coeff_smul,smul_eq_mul] at hc
     exact mem_support_iff.mpr (right_ne_zero_of_mul hc)
   exact hp s hsp
lemma mem_Homog {b:ℕ} {m:ℤ} {p:MvPolynomial (Fin (b+1)) ℂ}:
   p∈Homog b m↔∀s∈p.support,(∑i:Fin (b+1),(s i:ℤ))=m:=Iff.rfl
lemma zy {b n:ℕ} {p:MvPolynomial (Fin (b+1)) ℂ}:
   p.IsHomogeneous n↔p∈Homog b (n:ℤ):=by
 rw [mem_Homog]
 constructor
 · intro h s hs
   have hd:=h (mem_support_iff.mp hs)
   have hnat:(∑i:Fin (b+1),s i)=n:=by
     simpa [Finsupp.weight_apply,Finsupp.degree,Finsupp.sum_fintype] using hd
   exact_mod_cast hnat
 · intro h s hcs
   have hs:s∈p.support:=mem_support_iff.mpr hcs
   have hint:=h s hs
   have hnat:(∑i:Fin (b+1),s i)=n:=by exact_mod_cast hint
   simpa [Finsupp.weight_apply,Finsupp.degree,Finsupp.sum_fintype] using hnat
end HomogPoly
section GradedModules
structure qh (b:ℕ) where
 comp:ℤ→ Type
 addCommGroup:∀n,AddCommGroup (comp n)
 module:∀n,Module ℂ (comp n)
 mulZ:∀(_k:Fin (b+1)) (n:ℤ), letI:=addCommGroup n;letI:=module n
   letI:=addCommGroup (n+1);letI:=module (n+1)
   comp n→ₗ[ℂ] comp (n+1)
 mulZ_comm:∀(i j:Fin (b+1)) (n:ℤ) (x:comp n), mulZ i (n+1) (mulZ j n x)=mulZ j (n+1) (mulZ i n x)
instance instAddCommGroupGradedMod {b:ℕ} (M:qh b) (n:ℤ):
   AddCommGroup (M.comp n):=M.addCommGroup n
instance instModuleGradedMod {b:ℕ} (M:qh b) (n:ℤ):
   Module ℂ (M.comp n):=M.module n
def qA {b:ℕ} (M:qh b) {n₁ n₂:ℤ} (h:n₁=n₂):
   M.comp n₁→ₗ[ℂ] M.comp n₂:=
 h▸LinearMap.id
lemma castComp_rfl {b:ℕ} (M:qh b) (n:ℤ) (x:M.comp n):
   qA M rfl x=x:=rfl
lemma castComp_self {b:ℕ} (M:qh b) {n:ℤ} (h:n=n) (x:M.comp n):
   qA M h x=x:=rfl
lemma qz {b:ℕ} (M:qh b) {n₁ n₂ n₃:ℤ} (h₁:n₁=n₂) (h₂:n₂=n₃)
   (x:M.comp n₁):qA M h₂ (qA M h₁ x)=qA M (h₁.trans h₂) x:=by
 subst h₁;subst h₂;rfl
lemma castComp_mulZ {b:ℕ} (M:qh b) (k:Fin (b+1)) {n₁ n₂:ℤ} (h:n₁=n₂)
   (x:M.comp n₁):
   M.mulZ k n₂ (qA M h x)=qA M (congrArg (· +1) h) (M.mulZ k n₁ x):=by
 subst h;rfl
structure qP {b:ℕ} (M N:qh b) where
 toFun:∀n:ℤ,M.comp n→ₗ[ℂ] N.comp n
 comm_mulZ:∀(k:Fin (b+1)) (n:ℤ) (x:M.comp n), toFun (n+1) (M.mulZ k n x)=N.mulZ k n (toFun n x)
namespace qP
def id {b:ℕ} (M:qh b):qP M M where
 toFun _:=LinearMap.id
 comm_mulZ _ _ _:=rfl
def comp {b:ℕ} {M N P:qh b} (g:qP N P) (f:qP M N):
   qP M P where
 toFun n:=(g.toFun n).comp (f.toFun n)
 comm_mulZ k n x:=by
   simp only [LinearMap.comp_apply,f.comm_mulZ,g.comm_mulZ]
def zero {b:ℕ} (M N:qh b):qP M N where
 toFun _:=0
 comm_mulZ _ _ _:=by simp
def neg {b:ℕ} {M N:qh b} (f:qP M N):qP M N where
 toFun n:=-f.toFun n
 comm_mulZ k n x:=by
   simp only [LinearMap.neg_apply,map_neg,f.comm_mulZ]
end qP
end GradedModules
section Localization
def mulList {b:ℕ} (M:qh b):
   ∀(l:List (Fin (b+1))) (n:ℤ),M.comp n→ₗ[ℂ] M.comp (n+l.length)
 | [],n=>qA M (by simp)
 | k::l,n=>
   (qA M (by simp;omega)).comp ((M.mulZ k (n+l.length)).comp (mulList M l n))
lemma mulList_castComp {b:ℕ} (M:qh b) (l:List (Fin (b+1)))
   {n₁ n₂:ℤ} (h:n₁=n₂) (x:M.comp n₁):
   mulList M l n₂ (qA M h x)=qA M (by omega) (mulList M l n₁ x):=by
 subst h;rfl
lemma mulList_append {b:ℕ} (M:qh b) (l₁ l₂:List (Fin (b+1))) (n:ℤ)
   (x:M.comp n):
   mulList M (l₁++l₂) n x= qA M (by simp;omega) (mulList M l₁ (n+l₂.length) (mulList M l₂ n x)):=by
 induction l₁ with
 | nil=>
   simp [mulList,qz,castComp_rfl]
 | cons k l₁ ih=>
   simp only [List.cons_append,mulList,LinearMap.comp_apply,ih,castComp_mulZ,qz]
lemma zi {b:ℕ} (M:qh b) {l₁ l₂:List (Fin (b+1))} (h:l₁=l₂)
   (n:ℤ) (x:M.comp n):
   mulList M l₁ n x=qA M (by rw [h]) (mulList M l₂ n x):=by
 subst h;rfl
def listOf {b:ℕ} (I:Finset (Fin (b+1))):List (Fin (b+1)):=
 I.sort (· ≤ ·)
lemma zH {b:ℕ} (I:Finset (Fin (b+1))):(listOf I).length=I.card:=
 length_sort _
def repList {α:Type*}:ℕ→ List α→ List α
 | 0,_=>[]
 | t+1,l=>l++repList t l
lemma zD {α:Type*} (t:ℕ) (l:List α):
   (repList t l).length=t*l.length:=by
 induction t with
 | zero=>simp [repList]
 | succ t ih=>simp [repList,ih,add_mul,add_comm]
lemma repList_add {α:Type*} (t₁ t₂:ℕ) (l:List α):
   repList (t₁+t₂) l=repList t₁ l++repList t₂ l:=by
 induction t₁ with
 | zero=>simp [repList]
 | succ t₁ ih=>
   rw [Nat.succ_add]
   simp [repList,ih,List.append_assoc]
def locStep {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))) {t₁ N:ℕ} (h:t₁≤ N):
   M.comp ((t₁:ℤ)*I.card)→ₗ[ℂ] M.comp ((N:ℤ)*I.card):=
 (qA M (by
   rw [zD,zH]
   have hnat:t₁*I.card+(N-t₁)*I.card=N*I.card:=by
     rw [←add_mul,Nat.add_sub_of_le h]
   exact_mod_cast hnat)).comp (mulList M (repList (N-t₁) (listOf I)) ((t₁:ℤ)*I.card))
lemma locStep_refl {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))) (t:ℕ)
   (x:M.comp ((t:ℤ)*I.card)):
   locStep M I (le_refl t) x=x:=by
 dsimp [locStep]
 have hsub:t-t=0:=Nat.sub_self t
 have hnil:repList (t-t) (listOf I)=[]:=by rw [hsub];rfl
 rw [zi M hnil,mulList,qz,qz,castComp_self]
lemma qt {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   {t₁ t₂ t₃:ℕ} (h₁:t₁≤ t₂) (h₂:t₂≤ t₃) (x:M.comp ((t₁:ℤ)*I.card)):
   locStep M I h₂ (locStep M I h₁ x)=locStep M I (le_trans h₁ h₂) x:=by
 simp only [locStep,LinearMap.comp_apply,mulList_castComp,qz]
 have hrep:repList (t₃-t₂) (listOf I)++repList (t₂-t₁) (listOf I)= repList (t₃-t₁) (listOf I):=by
   rw [←repList_add];congr 1;omega
 have happ:=mulList_append M (repList (t₃-t₂) (listOf I))
   (repList (t₂-t₁) (listOf I)) ((t₁:ℤ)*I.card) x
 have heq:=zi M hrep ((t₁:ℤ)*I.card) x
 have hlen:(t₁:ℤ)*I.card+(repList (t₃-t₂) (listOf I)++repList (t₂-t₁) (listOf I)).length= (t₃:ℤ)*I.card:=by
   rw [hrep,zD,zH]
   have hnat:t₁*I.card+(t₃-t₁)*I.card=t₃*I.card:=by
     rw [←add_mul,Nat.add_sub_of_le (le_trans h₁ h₂)]
   exact_mod_cast hnat
 calc
   _=qA M hlen (mulList M (repList (t₃-t₂) (listOf I)++ repList (t₂-t₁) (listOf I)) ((t₁:ℤ)*I.card) x):=by
     rw [happ,qz]
   _=_:=by
     rw [heq,qz]
abbrev PreLoc {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):=
 Σ t:ℕ,M.comp ((t:ℤ)*I.card)
def locRel {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (a c:PreLoc M I):Prop:=
 ∃N:ℕ,∃h₁:a.1≤ N,∃h₂:c.1≤ N,locStep M I h₁ a.2=locStep M I h₂ c.2
def locSetoid {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):Setoid (PreLoc M I) where
 r:=locRel M I
 iseqv:=
   {refl:=fun a=>⟨a.1,le_rfl,le_rfl,rfl⟩
    symm:=fun ⟨N,h₁,h₂,heq⟩=>⟨N,h₂,h₁,heq.symm⟩
    trans:=fun {a c e} ⟨N₁,h₁,h₂,heq₁⟩ ⟨N₂,h₃,h₄,heq₂⟩=>by
       refine ⟨max N₁ N₂,le_trans h₁ (le_max_left _ _),le_trans h₄ (le_max_right _ _),?_⟩
       rw [←qt M I h₁ (le_max_left N₁ N₂),heq₁, qt M I h₂ (le_max_left N₁ N₂), ←qt M I h₃ (le_max_right N₁ N₂),heq₂, qt M I h₄ (le_max_right N₁ N₂)]}
def Loc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):Type:=
 Quotient (locSetoid M I)
def locMk {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):Loc0 M I:=
 Quotient.mk (locSetoid M I) ⟨t,x⟩
lemma qL {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   {t₁ t₂:ℕ} {x₁:M.comp ((t₁:ℤ)*I.card)} {x₂:M.comp ((t₂:ℤ)*I.card)}:
   locMk M I t₁ x₁=locMk M I t₂ x₂↔
     ∃N:ℕ,∃h₁:t₁≤ N,∃h₂:t₂≤ N,locStep M I h₁ x₁=locStep M I h₂ x₂:=
 Quotient.eq (r:=locSetoid M I)
lemma qE {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   {t N:ℕ} (h:t≤ N) (x:M.comp ((t:ℤ)*I.card)):
   locMk M I N (locStep M I h x)=locMk M I t x:=by
 rw [qL]
 exact ⟨N,le_rfl,h,locStep_refl M I N _⟩
instance instZeroLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Zero (Loc0 M I):=⟨locMk M I 0 0⟩
instance instAddLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Add (Loc0 M I):=
 ⟨Quotient.lift₂
   (fun a c:PreLoc M I=>
     locMk M I (max a.1 c.1) (locStep M I (le_max_left _ _) a.2+locStep M I (le_max_right _ _) c.2))
   (fun a₁ c₁ a₂ c₂ ⟨N₁,ha₁,ha₂,hha⟩ ⟨N₂,hc₁,hc₂,hhc⟩=>by
     rw [qL]
     refine ⟨max N₁ N₂,max_le (le_trans ha₁ (le_max_left _ _)) (le_trans hc₁ (le_max_right _ _)), max_le (le_trans ha₂ (le_max_left _ _)) (le_trans hc₂ (le_max_right _ _)),?_⟩
     simp only [map_add,qt]
     rw [←qt M I ha₁ (le_max_left N₁ N₂),hha,qt, ←qt M I hc₁ (le_max_right N₁ N₂),hhc,qt])⟩
instance instNegLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Neg (Loc0 M I):=
 ⟨Quotient.lift (fun a:PreLoc M I=>locMk M I a.1 (-a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [qL]
     exact ⟨N,h₁,h₂,by simp only [map_neg,hh]⟩)⟩
instance instSMulLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   SMul ℂ (Loc0 M I):=
 ⟨fun c=>Quotient.lift (fun a:PreLoc M I=>locMk M I a.1 (c•a.2))
   (fun a₁ a₂ ⟨N,h₁,h₂,hh⟩=>by
     rw [qL]
     exact ⟨N,h₁,h₂,by simp only [map_smul,hh]⟩)⟩
lemma qy {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (t:ℕ) (x y:M.comp ((t:ℤ)*I.card)):
   locMk M I t x+locMk M I t y=locMk M I t (x+y):=by
 change locMk M I (max t t) _=locMk M I t (x+y)
 rw [qL]
 refine ⟨t,max_le le_rfl le_rfl,le_rfl,?_⟩
 simp [map_add,qt,locStep_refl]
lemma locMk_zero {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))) (t:ℕ):
   locMk M I t 0=(0:Loc0 M I):=by
 change locMk M I t 0=locMk M I 0 0
 rw [qL]
 exact ⟨t,le_rfl,Nat.zero_le t,by simp⟩
lemma locMk_neg {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):
   -(locMk M I t x)=locMk M I t (-x):=rfl
lemma locMk_smul {b:ℕ} (M:qh b) (I:Finset (Fin (b+1)))
   (c:ℂ) (t:ℕ) (x:M.comp ((t:ℤ)*I.card)):
   c•(locMk M I t x)=locMk M I t (c•x):=rfl
instance instAddCommGroupLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   AddCommGroup (Loc0 M I) where
 add_assoc x y z:=by
   induction x using Quotient.inductionOn' with| h a=>
   induction y using Quotient.inductionOn' with| h c=>
   induction z using Quotient.inductionOn' with| h e=>
   let N:=max (max a.1 c.1) e.1
   have ha:a.1≤ N:=le_trans (le_max_left _ _) (le_max_left _ _)
   have hc:c.1≤ N:=le_trans (le_max_right _ _) (le_max_left _ _)
   have he:e.1≤ N:=le_max_right _ _
   change locMk M I a.1 a.2+locMk M I c.1 c.2+locMk M I e.1 e.2= locMk M I a.1 a.2+(locMk M I c.1 c.2+locMk M I e.1 e.2)
   rw [←qE M I ha,←qE M I hc,←qE M I he]
   simp only [qy,add_assoc]
 zero_add x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I 0 0+locMk M I a.1 a.2=locMk M I a.1 a.2
   rw [←qE M I (Nat.zero_le a.1),map_zero,qy,zero_add]
 add_zero x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 a.2+locMk M I 0 0=locMk M I a.1 a.2
   rw [←qE M I (Nat.zero_le a.1),map_zero,qy,add_zero]
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 neg_add_cancel x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change-(locMk M I a.1 a.2)+locMk M I a.1 a.2=0
   rw [locMk_neg,qy,neg_add_cancel,locMk_zero]
 add_comm x y:=by
   induction x using Quotient.inductionOn' with| h a=>
   induction y using Quotient.inductionOn' with| h c=>
   change locMk M I a.1 a.2+locMk M I c.1 c.2=locMk M I c.1 c.2+locMk M I a.1 a.2
   rw [←qE M I (le_max_left a.1 c.1),←qE M I (le_max_right a.1 c.1)]
   simp only [qy,add_comm]
instance instModuleLoc0 {b:ℕ} (M:qh b) (I:Finset (Fin (b+1))):
   Module ℂ (Loc0 M I) where
 one_smul x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((1:ℂ)•a.2)=locMk M I a.1 a.2;rw [one_smul]
 mul_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((c₁*c₂)•a.2)=locMk M I a.1 (c₁•(c₂•a.2));rw [mul_smul]
 smul_zero c:=by
   change locMk M I 0 (c•(0:M.comp _))=locMk M I 0 0;rw [smul_zero]
 smul_add c x y:=by
   induction x using Quotient.inductionOn' with| h a=>
   induction y using Quotient.inductionOn' with| h e=>
   change c•(locMk M I a.1 a.2+locMk M I e.1 e.2)= c•locMk M I a.1 a.2+c•locMk M I e.1 e.2
   rw [←qE M I (le_max_left a.1 e.1),←qE M I (le_max_right a.1 e.1)]
   simp only [qy,locMk_smul,smul_add]
 add_smul c₁ c₂ x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((c₁+c₂)•a.2)=locMk M I a.1 (c₁•a.2)+locMk M I a.1 (c₂•a.2)
   rw [qy,add_smul]
 zero_smul x:=by
   induction x using Quotient.inductionOn' with| h a=>
   change locMk M I a.1 ((0:ℂ)•a.2)=0
   rw [zero_smul,locMk_zero]
end Localization

section StandardBinaryForm
noncomputable def GPolyStd (b:ℕ):Polynomial (MvPolynomial (Fin (b+1)) ℂ):=
 ∑j:Fin (b+1),Polynomial.C (X j)*Polynomial.X^j.1
noncomputable def cStd (a b:ℕ) (r:Fin (b*a+1)):MvPolynomial (Fin (b+1)) ℂ:=
 ((GPolyStd b)^a).coeff r.1
lemma GPolyStd_map_rev (b:ℕ):
   Polynomial.map (rename (Fin.rev:Fin (b+1)→ Fin (b+1))).toRingHom
     (GPolyStd b)=GPoly b:=by
 dsimp [GPolyStd,GPoly]
 rw [Polynomial.map_sum]
 refine Fintype.sum_equiv (Fin.revPerm (n:=b+1)) _ _ fun j=>?_
 simp only [Fin.revPerm_apply,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow, Polynomial.map_X,RingHom.coe_coe,rename_X]
 congr 2
 simp [Fin.val_rev]
 omega
lemma rename_rev_cStd (a b:ℕ) (r:Fin (b*a+1)):
   rename (Fin.rev:Fin (b+1)→ Fin (b+1)) (cStd a b r)= cCoeff a b (Fin.rev r):=by
 change rename Fin.rev (((GPolyStd b)^a).coeff r.1)= ((GPoly b)^a).coeff (b*a-(Fin.rev r).1)
 have hmap:=congrArg (fun f:Polynomial (MvPolynomial (Fin (b+1)) ℂ)=>f.coeff r.1)
   (congrArg (· ^a) (GPolyStd_map_rev b))
 rw [←Polynomial.map_pow,Polynomial.coeff_map] at hmap
 have hrev:b*a-(Fin.rev r).1=r.1:=by simp [Fin.val_rev];omega
 rw [hrev]
 exact hmap
lemma isHomogeneous_rename_rev {n d:ℕ} {P:MvPolynomial (Fin n) ℂ} (hP:P.IsHomogeneous d):
   (rename (Fin.rev:Fin n→ Fin n) P).IsHomogeneous d:=by
 intro s hs
 obtain ⟨t,ht_eq,ht_ne⟩:=coeff_rename_ne_zero _ _ _ hs
 have hdeg:=hP ht_ne
 have hsum:∀u:Fin n→₀ ℕ,(Finsupp.weight (1:Fin n→ ℕ)) u=∑i:Fin n,u i:=by
   intro u;simp [Finsupp.weight_apply,Finsupp.sum_fintype]
 rw [hsum] at hdeg⊢
 rw [←ht_eq,←Equiv.sum_comp (Fin.revPerm (n:=n))]
 simpa [Fin.revPerm_apply,Finsupp.mapDomain_apply Fin.rev_injective] using hdeg
lemma rename_rev_involutive {n:ℕ} (P:MvPolynomial (Fin n) ℂ):
   rename (Fin.rev:Fin n→ Fin n) (rename Fin.rev P)=P:=by
 rw [rename_rename]
 have hcomp:(Fin.rev:Fin n→ Fin n)∘Fin.rev=id:=by
   funext i;exact Fin.rev_rev i
 rw [hcomp,rename_id]
 rfl
lemma cStd_isHomogeneous (a b:ℕ) (r:Fin (b*a+1)):
   (cStd a b r).IsHomogeneous a:=by
 have h1:=isHomogeneous_rename_rev (cCoeff_isHomogeneous a b (Fin.rev r))
 rw [←rename_rev_cStd,rename_rev_involutive] at h1
 exact h1
lemma cStd_mem_Homog (a b:ℕ) (r:Fin (b*a+1)):
   cStd a b r∈Homog b (a:ℤ):=
 zy.mp (cStd_isHomogeneous a b r)
lemma coeff_GPolyStd (b:ℕ) (k:ℕ):
   (GPolyStd b).coeff k=if hk:k< b+1 then X ⟨k,hk⟩ else 0:=by
 dsimp [GPolyStd]
 rw [Polynomial.finsetSum_coeff]
 by_cases hk:k< b+1
 · rw [dif_pos hk,sum_eq_single (⟨k,hk⟩:Fin (b+1))]
   · simp
   · intro j _ hne
     rw [Polynomial.coeff_C_mul_X_pow,if_neg]
     exact fun h=>hne (Fin.ext h.symm)
   · intro hnot;exact absurd (mem_univ _) hnot
 · rw [dif_neg hk]
   refine sum_eq_zero fun j _=>?_
   rw [Polynomial.coeff_C_mul_X_pow,if_neg]
   omega
lemma ze (a b k:ℕ) (hk:b*a< k):
   ((GPolyStd b)^a).coeff k=0:=by
 induction a generalizing k with
 | zero=>
   rw [pow_zero,Polynomial.coeff_one,if_neg (by omega)]
 | succ a ih=>
   have hba:b*(a+1)=b*a+b:=Nat.mul_succ b a
   rw [pow_succ,Polynomial.coeff_mul]
   refine sum_eq_zero fun x hx=>?_
   have hsum:x.1+x.2=k:=by simpa using hx
   by_cases h1:b*a< x.1
   · rw [ih x.1 h1,zero_mul]
   · have h2:b< x.2:=by omega
     rw [coeff_GPolyStd,dif_neg (by omega),mul_zero]
end StandardBinaryForm
section WronskianMatrix
noncomputable def Wmat (a b:ℕ) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)):
   MvPolynomial (Fin (b+1)) ℂ:=
 if h:r.1≤ m.1+1∧m.1+1-r.1≤ b then (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):ℂ))• X ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
 else 0
lemma aeval_Wmat {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)→ S) (m:Fin (b*a+b-1)) (r:Fin (b*a+1)):
   aeval g (Wmat a b m r)= if h:r.1≤ m.1+1∧m.1+1-r.1≤ b then (((b*r.1:ℤ)-((b*a)*(m.1+1-r.1):ℤ):S))* g ⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩
     else 0:=by
 dsimp [Wmat]
 split_ifs with h
 · rw [map_smul,aeval_X,Algebra.smul_def]
   congr 1
   simp
 · exact map_zero _
private lemma qT {S:Type*} [CommRing S]
   (c d:S) (r j k:ℕ):
   (Polynomial.derivative (Polynomial.C c*Polynomial.X^r)* (Polynomial.C d*Polynomial.X^j)).coeff k= if r+j=k+1 then (r:S)*c*d else 0:=by
 cases r with
 | zero=>
   simp only [pow_zero,mul_one,Polynomial.derivative_C,zero_mul,Polynomial.coeff_zero, Nat.cast_zero,zero_mul,ite_self]
 | succ r=>
   have hder:Polynomial.derivative (Polynomial.C c*Polynomial.X^(r+1))= Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r:=by
     rw [Polynomial.derivative_C_mul_X_pow,Nat.add_sub_cancel,Polynomial.C_mul]
   rw [hder]
   have hmul:Polynomial.C (c*((r+1:ℕ):S))*Polynomial.X^r* (Polynomial.C d*Polynomial.X^j)= Polynomial.C (((r+1:ℕ):S)*c*d)*Polynomial.X^(r+j):=by
     rw [Polynomial.C_mul,Polynomial.C_mul,Polynomial.C_mul,pow_add]
     ring
   rw [hmul,Polynomial.coeff_C_mul_X_pow]
   have hiff:k=r+j↔r+1+j=k+1:=by omega
   by_cases h:r+1+j=k+1
   · rw [if_pos (hiff.mpr h),if_pos h]
   · rw [if_neg (fun hk=>h (hiff.mp hk)),if_neg h]
theorem zo {S:Type*} [CommRing S] [Algebra ℂ S]
   (a b:ℕ) (g:Fin (b+1)→ S) (f:Fin (b*a+1)→ S):
   let G:Polynomial S:=∑j:Fin (b+1),Polynomial.C (g j)*Polynomial.X^j.1
   let F:Polynomial S:=∑r:Fin (b*a+1),Polynomial.C (f r)*Polynomial.X^r.1
   let W:Polynomial S:=
     Polynomial.C (b:S)*Polynomial.derivative F*G- Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G
   (∀m:Fin (b*a+b-1), W.coeff m.1=∑r:Fin (b*a+1),aeval g (Wmat a b m r)*f r)∧ (∀k:ℕ,b*a+b-1≤ k→ W.coeff k=0):=by
 intro G F W
 have hW_double:∀k:ℕ,W.coeff k= ∑r:Fin (b*a+1),∑j:Fin (b+1), if r.1+j.1=k+1 then (((b*r.1:ℤ)-((b*a)*j.1:ℤ):S)*g j)*f r
       else 0:=by
   intro k
   have h1:(Polynomial.C (b:S)*Polynomial.derivative F*G).coeff k= ∑r:Fin (b*a+1),∑j:Fin (b+1), if r.1+j.1=k+1 then (b:S)*((r.1:S)*f r*g j) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,sum_mul,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun r _=>?_
     rw [mul_sum,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun j _=>?_
     rw [qT]
     split_ifs<;>simp
   have h2:(Polynomial.C ((b*a:ℕ):S)*F*Polynomial.derivative G).coeff k= ∑r:Fin (b*a+1),∑j:Fin (b+1), if r.1+j.1=k+1 then ((b*a:ℕ):S)*((j.1:S)*g j*f r) else 0:=by
     rw [mul_assoc,Polynomial.coeff_C_mul]
     dsimp [F,G]
     rw [map_sum,sum_mul,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun r _=>?_
     rw [mul_sum,Polynomial.finsetSum_coeff,mul_sum]
     refine sum_congr rfl fun j _=>?_
     rw [mul_comm (Polynomial.C (f r)*Polynomial.X^r.1),qT]
     have hcomm:j.1+r.1=k+1↔r.1+j.1=k+1:=by omega
     by_cases h:r.1+j.1=k+1
     · rw [if_pos (hcomm.mpr h),if_pos h]
     · rw [if_neg (fun hj=>h (hcomm.mp hj)),if_neg h,mul_zero]
   dsimp [W]
   rw [Polynomial.coeff_sub,h1,h2,←sum_sub_distrib]
   refine sum_congr rfl fun r _=>?_
   rw [←sum_sub_distrib]
   refine sum_congr rfl fun j _=>?_
   split_ifs with h
   · push_cast;ring
   · simp
 refine ⟨fun m=>?_,fun k hk=>?_⟩
 · rw [hW_double m.1]
   refine sum_congr rfl fun r _=>?_
   rw [aeval_Wmat]
   by_cases h:r.1≤ m.1+1∧m.1+1-r.1≤ b
   · rw [dif_pos h]
     rw [sum_eq_single (⟨m.1+1-r.1,Nat.lt_succ_of_le h.2⟩:Fin (b+1))]
     · rw [if_pos (by dsimp;omega)]
       push_cast [Nat.cast_sub h.1]
       ring
     · intro j _ hne
       rw [if_neg]
       intro heq;apply hne;apply Fin.ext;dsimp;omega
     · intro hnot;exact absurd (mem_univ _) hnot
   · rw [dif_neg h,zero_mul]
     refine sum_eq_zero fun j _=>?_
     rw [if_neg]
     intro heq
     apply h
     exact ⟨by omega,by have:=j.2;omega⟩
 · rw [hW_double k]
   refine sum_eq_zero fun r _=>sum_eq_zero fun j _=>?_
   split_ifs with h
   · have hr:r.1=b*a:=by have:=r.2;have:=j.2;omega
     have hj:j.1=b:=by have:=r.2;have:=j.2;omega
     rw [hr,hj]
     push_cast
     ring
   · rfl
lemma Wmat_mul_cStd (a b:ℕ) (m:Fin (b*a+b-1)):
   ∑r:Fin (b*a+1),Wmat a b m r*cStd a b r=0:=by
 have hG:(∑j:Fin (b+1),Polynomial.C (X j)*Polynomial.X^j.1)= GPolyStd b:=rfl
 have hF:(∑r:Fin (b*a+1),Polynomial.C (cStd a b r)*Polynomial.X^r.1)= (GPolyStd b)^a:=by
   apply Polynomial.ext
   intro k
   rw [Polynomial.finsetSum_coeff]
   by_cases hk:k< b*a+1
   · rw [sum_eq_single (⟨k,hk⟩:Fin (b*a+1))]
     · simp [cStd]
     · intro r _ hne
       rw [Polynomial.coeff_C_mul_X_pow,if_neg]
       exact fun h=>hne (Fin.ext h.symm)
     · intro hnot;exact absurd (mem_univ _) hnot
   · rw [ze a b k (by omega)]
     refine sum_eq_zero fun r _=>?_
     rw [Polynomial.coeff_C_mul_X_pow,if_neg];omega
 have hwr:=(zo a b
   (fun j:Fin (b+1)=>(X j:MvPolynomial (Fin (b+1)) ℂ))
   (cStd a b)).1 m
 have hae:∀r:Fin (b*a+1), aeval (fun j:Fin (b+1)=>(X j:MvPolynomial (Fin (b+1)) ℂ))
       (Wmat a b m r)=Wmat a b m r:=by
   intro r
   have hid:aeval (X:Fin (b+1)→ MvPolynomial (Fin (b+1)) ℂ)= AlgHom.id ℂ (MvPolynomial (Fin (b+1)) ℂ):=by
     apply algHom_ext;intro j;simp
   exact DFunLike.congr_fun hid (Wmat a b m r)
 simp_rw [hae] at hwr
 rw [←hwr,hG,hF]
 have hW0:
     Polynomial.C (b:MvPolynomial (Fin (b+1)) ℂ)*Polynomial.derivative ((GPolyStd b)^a)* GPolyStd b- Polynomial.C ((b*a:ℕ):MvPolynomial (Fin (b+1)) ℂ)*(GPolyStd b)^a* Polynomial.derivative (GPolyStd b)=0:=by
   cases a with
   | zero=>simp
   | succ a=>
     rw [Polynomial.derivative_pow]
     simp only [Nat.add_sub_cancel,Nat.cast_mul,Polynomial.C_mul]
     rw [show (GPolyStd b)^(a+1)=(GPolyStd b)^a*GPolyStd b by rw [pow_succ]]
     ring
 rw [hW0,Polynomial.coeff_zero]
end WronskianMatrix

section KoszulSigns
def leftPos {E V:Type*} {r:ℕ} (f:Fin r→ E⊕V):Finset (Fin r):=
 univ.filter (fun j=>(f j).isLeft)
def qd {r:ℕ} (S:Finset (Fin r)) (j:Fin r):ℕ:=
 (S.filter (fun t=>t< j)).card
abbrev TIdx (E V:Type) (r i:ℕ):Type:=
 {f:Fin r→ E⊕V // (leftPos f).card=i}
def qr (L:Type*) [Ring L] (u:ℤˣ):L:=
 ((u:ℤ):L)
lemma qN (L:Type*) [Ring L]:qr L 1=1:=by simp [qr]
lemma qO (L:Type*) [Ring L]:qr L (-1)=-1:=by simp [qr]
lemma zF (L:Type*) [Ring L] (u v:ℤˣ):
   qr L (u*v)=qr L u*qr L v:=by simp [qr]
lemma unitSign_pow (L:Type*) [Ring L] (u:ℤˣ) (n:ℕ):
   qr L (u^n)=(qr L u)^n:=by simp [qr]
def shiftUp {i:ℕ} (a:Fin (i+1)):Perm (Fin (i+1)) where
 toFun:=Fin.cons a a.succAbove
 invFun:=Fin.succAboveCases a 0 Fin.succ
 left_inv x:=Fin.cases (by simp) (fun t=>by simp) x
 right_inv z:=Fin.succAboveCases a (by simp) (fun t=>by simp) z
lemma shiftUp_zero {i:ℕ}:shiftUp (0:Fin (i+1))=1:=by
 apply Perm.ext;intro x
 refine Fin.cases ?_ (fun t=>?_) x
 · simp [shiftUp]
 · simp [shiftUp,Fin.succAbove_zero]
lemma shiftUp_step {i:ℕ} (k:ℕ) (hk:k+1< i+1):
   shiftUp (⟨k+1,hk⟩:Fin (i+1))= Equiv.swap (⟨k,by omega⟩:Fin (i+1)) ⟨k+1,hk⟩* shiftUp (⟨k,by omega⟩:Fin (i+1)):=by
 apply Perm.ext;intro x
 refine Fin.cases ?_ (fun t=>?_) x
 · simp [shiftUp,Perm.mul_apply]
 · simp only [shiftUp,Perm.mul_apply,coe_fn_mk,Fin.cons_succ]
   by_cases htk:t.1< k
   · have h1:(⟨k+1,hk⟩:Fin (i+1)).succAbove t=t.castSucc:=
       Fin.succAbove_of_castSucc_lt _ _ (by show t.1< k+1;omega)
     have h2:(⟨k,by omega⟩:Fin (i+1)).succAbove t=t.castSucc:=
       Fin.succAbove_of_castSucc_lt _ _ (by show t.1< k;omega)
     rw [h1,h2,swap_apply_of_ne_of_ne]
     · intro h;have:=congrArg Fin.val h;dsimp at this;omega
     · intro h;have:=congrArg Fin.val h;dsimp at this;omega
   · by_cases hteq:t.1=k
     · have h1:(⟨k+1,hk⟩:Fin (i+1)).succAbove t=t.castSucc:=
         Fin.succAbove_of_castSucc_lt _ _ (by show t.1< k+1;omega)
       have h2:(⟨k,by omega⟩:Fin (i+1)).succAbove t=t.succ:=
         Fin.succAbove_of_le_castSucc _ _ (by show k≤ t.1;omega)
       have ht1:t.castSucc=(⟨k,by omega⟩:Fin (i+1)):=Fin.ext hteq
       have ht2:t.succ=(⟨k+1,hk⟩:Fin (i+1)):=Fin.ext (by dsimp;omega)
       rw [h1,h2,ht1,ht2,swap_apply_right]
     · have h1:(⟨k+1,hk⟩:Fin (i+1)).succAbove t=t.succ:=
         Fin.succAbove_of_le_castSucc _ _ (by show k+1≤ t.1;omega)
       have h2:(⟨k,by omega⟩:Fin (i+1)).succAbove t=t.succ:=
         Fin.succAbove_of_le_castSucc _ _ (by show k≤ t.1;omega)
       rw [h1,h2,swap_apply_of_ne_of_ne]
       · intro h;have:=congrArg Fin.val h;dsimp at this;omega
       · intro h;have:=congrArg Fin.val h;dsimp at this;omega
lemma sign_shiftUp {i:ℕ} (a:Fin (i+1)):
   Perm.sign (shiftUp a)=(-1:ℤˣ)^a.1:=by
 rcases a with ⟨k,hk⟩
 induction k with
 | zero=>
   change Perm.sign (shiftUp (0:Fin (i+1)))=1
   rw [shiftUp_zero,map_one]
 | succ k ih=>
   rw [shiftUp_step k hk,map_mul,ih (by omega),Perm.sign_swap]
   · rw [pow_succ,mul_comm]
   · intro h;have:=congrArg Fin.val h;dsimp at this;omega
def qD {i:ℕ} (π:Perm (Fin i)):Perm (Fin (i+1)) where
 toFun:=Fin.cons 0 (fun t=>(π t).succ)
 invFun:=Fin.cons 0 (fun t=>(π.symm t).succ)
 left_inv x:=Fin.cases rfl (fun t=>by simp) x
 right_inv x:=Fin.cases rfl (fun t=>by simp) x
lemma liftPermSucc_one {i:ℕ}:qD (1:Perm (Fin i))=1:=by
 apply Perm.ext;intro x
 refine Fin.cases (by simp [qD]) (fun t=>by simp [qD]) x
lemma liftPermSucc_mul {i:ℕ} (σ τ:Perm (Fin i)):
   qD (σ*τ)=qD σ*qD τ:=by
 apply Perm.ext;intro x
 refine Fin.cases (by simp [qD]) (fun t=>by simp [qD]) x
lemma liftPermSucc_swap {i:ℕ} (x y:Fin i):
   qD (Equiv.swap x y)=Equiv.swap x.succ y.succ:=by
 apply Perm.ext;intro z
 refine Fin.cases ?_ (fun t=>?_) z
 · simp only [qD,coe_fn_mk,Fin.cons_zero]
   symm
   exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm
 · simp only [qD,coe_fn_mk,Fin.cons_succ]
   by_cases htx:t=x
   · subst htx;simp
   · by_cases hty:t=y
     · subst hty;simp
     · rw [swap_apply_of_ne_of_ne htx hty, swap_apply_of_ne_of_ne (fun h=>htx (Fin.succ_inj.mp h))
             (fun h=>hty (Fin.succ_inj.mp h))]
lemma sign_liftPermSucc {i:ℕ} (π:Perm (Fin i)):
   Perm.sign (qD π)=Perm.sign π:=by
 induction π using Perm.swap_induction_on with
 | one=>rw [liftPermSucc_one,map_one,map_one]
 | swap_mul f x y hxy ih=>
   rw [liftPermSucc_mul,liftPermSucc_swap,map_mul,map_mul,ih, Perm.sign_swap hxy,Perm.sign_swap (fun h=>hxy (Fin.succ_inj.mp h))]
lemma sign_of_succAbove {i:ℕ} (π:Perm (Fin (i+1))) (π₀:Perm (Fin i))
   (a b:Fin (i+1)) (hab:π a=b)
   (hs:∀t:Fin i,π (a.succAbove t)=b.succAbove (π₀ t)):
   Perm.sign π=(-1:ℤˣ)^(a.1+b.1)*Perm.sign π₀:=by
 have hconj:(shiftUp b)⁻¹*π*shiftUp a=qD π₀:=by
   apply Perm.ext
   intro x
   apply (shiftUp b).injective
   simp only [Perm.mul_apply,Perm.inv_def,apply_symm_apply]
   refine Fin.cases ?_ (fun t=>?_) x
   · simp [shiftUp,qD,hab]
   · simp [shiftUp,qD,hs]
 have hmul:π=shiftUp b*qD π₀*(shiftUp a)⁻¹:=by
   rw [←hconj];group
 rw [hmul,map_mul,map_mul,map_inv,sign_shiftUp,sign_shiftUp,sign_liftPermSucc]
 have hinv:((-1:ℤˣ)^a.1)⁻¹=(-1:ℤˣ)^a.1:=by rw [←inv_pow];simp
 rw [hinv,pow_add]
 ac_rfl
private lemma zn {i r:ℕ} (e₁ e₂:Fin i↪o Fin r)
   (hrange:Set.range e₁=Set.range e₂):e₁=e₂:=by
 apply RelEmbedding.ext;intro t
 suffices h:∀n:ℕ,∀t:Fin i,t.1=n→ e₁ t=e₂ t from h t.1 t rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
   intro t ht
   have h1:e₁ t∈Set.range e₂:=hrange▸⟨t,rfl⟩
   rcases h1 with ⟨s,hs⟩
   rcases lt_trichotomy s t with hlt| rfl| hgt
   · have heq:=ih s.1 (by omega) s rfl
     rw [←heq] at hs
     exact absurd (e₁.injective hs) (ne_of_lt hlt)
   · exact hs.symm
   · have h2:e₂ t∈Set.range e₁:=hrange.symm▸⟨t,rfl⟩
     rcases h2 with ⟨u,hu⟩
     have hut:t≤ u:=by
       by_contra hlt'
       push Not at hlt'
       have heq:=ih u.1 (by omega) u rfl
       rw [heq] at hu
       exact absurd (e₂.injective hu) (ne_of_lt hlt')
     have hle:e₁ t≤ e₁ u:=e₁.monotone hut
     rw [←hs,hu] at hle
     have hst:s≤ t:=e₂.le_iff_le.mp hle
     exact absurd hst (not_le_of_gt hgt)
def ql {r i:ℕ} (σ:Perm (Fin r)) (S:Finset (Fin r)) (hS:S.card=i):
   Perm (Fin i):=
 let e1:Fin i≃o S:=S.orderIsoOfFin hS
 let e2:Fin i≃o (S.map σ.toEmbedding):=
   (S.map σ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])
 let hσ:S≃(S.map σ.toEmbedding):=
   {toFun:=fun x=>⟨σ x.1,mem_map.mpr ⟨x.1,x.2,rfl⟩⟩
    invFun:=fun y=>⟨σ⁻¹ y.1,by
       rcases mem_map.mp y.2 with ⟨x,hx,hxy⟩
       have:σ⁻¹ y.1=x:=by rw [←hxy];exact σ.symm_apply_apply x
       exact this▸hx⟩
    left_inv:=fun x=>Subtype.ext (σ.symm_apply_apply x.1)
    right_inv:=fun y=>Subtype.ext (σ.apply_symm_apply y.1)}
 (e1.toEquiv.trans hσ).trans e2.toEquiv.symm
def qc {r i:ℕ} (σ:Perm (Fin r)) (S:Finset (Fin r)) (hS:S.card=i):ℤˣ:=
 Perm.sign (ql σ S hS)
lemma qW {r i:ℕ} (σ:Perm (Fin r)) {S₁ S₂:Finset (Fin r)}
   (hS₁:S₁.card=i) (hS₂:S₂.card=i) (h:S₁=S₂):
   qc σ S₁ hS₁=qc σ S₂ hS₂:=by
 subst h;rfl
lemma koszulSignSet_one {r i:ℕ} (S:Finset (Fin r)) (hS:S.card=i):
   qc 1 S hS=1:=by
 have h1:ql (1:Perm (Fin r)) S hS=1:=by
   apply Perm.ext;intro t
   dsimp [ql]
   apply ((S.map (1:Perm (Fin r)).toEmbedding).orderIsoOfFin _).injective
   rw [OrderIso.apply_symm_apply]
   have hmap:S.map (1:Perm (Fin r)).toEmbedding=S:=by
     ext x;simp only [mem_map,coe_toEmbedding,Perm.one_apply,exists_eq_right]
   apply Subtype.ext
   have hval:∀(T₁ T₂:Finset (Fin r)) (h₁:T₁.card=i) (h₂:T₂.card=i) (hT:T₁=T₂), ((T₁.orderIsoOfFin h₁ t):Fin r)=((T₂.orderIsoOfFin h₂ t):Fin r):=by
     intro T₁ T₂ h₁ h₂ hT;subst hT;rfl
   exact (hval _ _ _ hS hmap).symm
 rw [qc,h1,map_one]
lemma koszulSignSet_mul {r i:ℕ} (τ σ:Perm (Fin r)) (S:Finset (Fin r)) (hS:S.card=i):
   qc (τ*σ) S hS= qc τ (S.map σ.toEmbedding) (by rw [card_map,hS])* qc σ S hS:=by
 have hperm:ql (τ*σ) S hS= ql τ (S.map σ.toEmbedding) (by rw [card_map,hS])* ql σ S hS:=by
   apply Perm.ext;intro t
   dsimp [ql]
   have hmap:(S.map σ.toEmbedding).map τ.toEmbedding=S.map (τ*σ).toEmbedding:=by
     ext x
     simp only [mem_map,coe_toEmbedding,Perm.coe_mul,Function.comp_apply]
     constructor
     · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩;exact ⟨z,hz,rfl⟩
     · rintro ⟨z,hz,rfl⟩;exact ⟨σ z,⟨z,hz,rfl⟩,rfl⟩
   have hval:∀(T₁ T₂:Finset (Fin r)) (h₁:T₁.card=i) (h₂:T₂.card=i) (hT:T₁=T₂)
       (a:T₁) (b:T₂),a.1=b.1→ (T₁.orderIsoOfFin h₁).symm a=(T₂.orderIsoOfFin h₂).symm b:=by
     intro T₁ T₂ h₁ h₂ hT a b hab
     subst hT
     exact congrArg _ (Subtype.ext hab)
   apply hval (S.map (τ*σ).toEmbedding) ((S.map σ.toEmbedding).map τ.toEmbedding)
     (by rw [card_map,hS]) (by rw [card_map,card_map,hS]) hmap.symm
   change τ (σ (S.orderIsoOfFin hS t).1)= τ (((S.map σ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])
       (((S.map σ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])).symm _)).1)
   simp
 rw [qc,qc,qc,hperm,map_mul]
private lemma zG {r i:ℕ} {S:Finset (Fin r)} (hS:S.card=i)
   {j:Fin r} (hj:j∉S):
   let hS':(insert j S).card=i+1:=by rw [card_insert_of_notMem hj,hS]
   let pos:Fin (i+1):=⟨qd S j,by
     have:qd S j≤ S.card:=card_le_card (filter_subset _ _)
     omega⟩
   (((insert j S).orderIsoOfFin hS' pos).1)=j∧ ∀t:Fin i, (((insert j S).orderIsoOfFin hS' (pos.succAbove t)).1)= ((S.orderIsoOfFin hS t).1):=by
 intro hS' pos
 let e:Fin (i+1)≃o↥(insert j S):=(insert j S).orderIsoOfFin hS'
 let e₀:Fin i≃o↥S:=S.orderIsoOfFin hS
 have he_lt:∀x y:Fin (i+1),x< y↔(e x:Fin r)<(e y:Fin r):=
   fun x y=>e.lt_iff_lt.symm
 have hpos_eq:(e pos:Fin r)=j:=by
   let a:Fin (i+1):=e.symm ⟨j,mem_insert_self j S⟩
   have ha_val:(e a:Fin r)=j:=congrArg Subtype.val (e.apply_symm_apply ⟨j,mem_insert_self j S⟩)
   have ha_card:a.1=qd S j:=by
     have h1:(univ.filter (fun x:Fin (i+1)=>x< a)).card=a.1:=by
       have hset:univ.filter (fun x:Fin (i+1)=>x< a)=Iio a:=by
         ext x;simp
       rw [hset,Fin.card_Iio]
     rw [←h1]
     dsimp [qd]
     refine card_bij (fun x _=>(e x:Fin r)) ?_ ?_ ?_
     · intro x hx
       have hxa:x< a:=(mem_filter.mp hx).2
       have hlt:(e x:Fin r)< j:=by
         have h:=(he_lt x a).mp hxa
         rw [ha_val] at h
         exact h
       have hmem:(e x:Fin r)∈S:=by
         rcases mem_insert.mp (e x).2 with hxj| hxS
         · exact absurd hxj (ne_of_lt hlt)
         · exact hxS
       exact mem_filter.mpr ⟨hmem,hlt⟩
     · intro x₁ _ x₂ _ h
       exact e.injective (Subtype.ext h)
     · intro y hy
       rcases mem_filter.mp hy with ⟨hyS,hylt⟩
       let x:=e.symm ⟨y,mem_insert_of_mem hyS⟩
       have hxval:(e x:Fin r)=y:=congrArg Subtype.val (e.apply_symm_apply _)
       refine ⟨x,mem_filter.mpr ⟨mem_univ _,(he_lt x a).mpr (by rw [hxval,ha_val];exact hylt)⟩,hxval⟩
   have hpos_a:pos=a:=Fin.ext ha_card.symm
   rw [hpos_a,ha_val]
 refine ⟨hpos_eq,?_⟩
 let emb1:Fin i↪o Fin r:=
   {toFun:=fun t=>(e (pos.succAbove t):Fin r)
    inj':=fun t₁ t₂ h=>Fin.succAbove_right_injective (e.injective (Subtype.ext h))
    map_rel_iff':=by
       intro t₁ t₂
       change (e (pos.succAbove t₁):Fin r)≤(e (pos.succAbove t₂):Fin r)↔t₁≤ t₂
       rw [show ((e (pos.succAbove t₁):Fin r)≤(e (pos.succAbove t₂):Fin r))↔
           e (pos.succAbove t₁)≤ e (pos.succAbove t₂) from Iff.rfl,e.le_iff_le]
       exact Fin.succAbove_le_succAbove_iff}
 let emb2:Fin i↪o Fin r:=
   {toFun:=fun t=>(e₀ t:Fin r)
    inj':=fun t₁ t₂ h=>e₀.injective (Subtype.ext h)
    map_rel_iff':=by
       intro t₁ t₂
       change (e₀ t₁:Fin r)≤(e₀ t₂:Fin r)↔t₁≤ t₂
       exact e₀.le_iff_le}
 have hrange:Set.range emb1=Set.range emb2:=by
   ext y
   constructor
   · rintro ⟨t,rfl⟩
     have hne:(e (pos.succAbove t):Fin r)≠j:=by
       intro h
       have heq:=e.injective (Subtype.ext (h.trans hpos_eq.symm))
       exact Fin.succAbove_ne pos t heq
     have hyS:(e (pos.succAbove t):Fin r)∈S:=
       (mem_insert.mp (e (pos.succAbove t)).2).resolve_left hne
     exact ⟨e₀.symm ⟨_,hyS⟩,congrArg Subtype.val (e₀.apply_symm_apply ⟨_,hyS⟩)⟩
   · rintro ⟨t,rfl⟩
     let x:=e.symm ⟨(e₀ t:Fin r),mem_insert_of_mem (e₀ t).2⟩
     have hx_ne:x≠pos:=by
       intro h
       have hval:(e x:Fin r)=j:=by rw [h,hpos_eq]
       have hval2:(e x:Fin r)=(e₀ t:Fin r):=congrArg Subtype.val (e.apply_symm_apply _)
       exact hj (hval▸hval2▸(e₀ t).2)
     obtain ⟨s,hs⟩:=Fin.exists_succAbove_eq hx_ne
     exact ⟨s,by
       change (e (pos.succAbove s):Fin r)=(e₀ t:Fin r)
       rw [hs];exact congrArg Subtype.val (e.apply_symm_apply _)⟩
 have hemb:=zn emb1 emb2 hrange
 intro t
 exact congrFun (congrArg DFunLike.coe hemb) t
lemma koszulSignSet_insert {r i:ℕ} (σ:Perm (Fin r)) {S:Finset (Fin r)}
   (hS:S.card=i) {j:Fin r} (hj:j∉S):
   (-1:ℤˣ)^qd S j* qc σ (insert j S) (by rw [card_insert_of_notMem hj,hS])= (-1:ℤˣ)^qd (S.map σ.toEmbedding) (σ j)*qc σ S hS:=by
 have hσj:σ j∉S.map σ.toEmbedding:=by
   intro h;rcases mem_map.mp h with ⟨x,hx,hxj⟩
   exact hj (σ.injective hxj▸hx)
 have hmap_ins:(insert j S).map σ.toEmbedding=insert (σ j) (S.map σ.toEmbedding):=by
   ext x;simp [mem_map]
 have hS1:(insert j S).card=i+1:=by rw [card_insert_of_notMem hj,hS]
 have hS2:(S.map σ.toEmbedding).card=i:=by rw [card_map,hS]
 have hS2':(insert (σ j) (S.map σ.toEmbedding)).card=i+1:=by
   rw [card_insert_of_notMem hσj,hS2]
 have hr1:=zG hS hj
 have hr2:=zG hS2 hσj
 let a:Fin (i+1):=⟨qd S j,by
   have:qd S j≤ S.card:=card_le_card (filter_subset _ _)
   omega⟩
 let b:Fin (i+1):=⟨qd (S.map σ.toEmbedding) (σ j),by
   have:qd (S.map σ.toEmbedding) (σ j)≤(S.map σ.toEmbedding).card:=
     card_le_card (filter_subset _ _)
   omega⟩
 have heq_val:∀(T₁ T₂:Finset (Fin r)) (h₁:T₁.card=i+1) (h₂:T₂.card=i+1)
     (hT:T₁=T₂) (t:Fin (i+1)), ((T₁.orderIsoOfFin h₁ t:T₁):Fin r)=((T₂.orderIsoOfFin h₂ t:T₂):Fin r):=by
   intro T₁ T₂ h₁ h₂ hT t;subst hT;rfl
 have hab:ql σ (insert j S) hS1 a=b:=by
   dsimp [ql]
   apply (((insert j S).map σ.toEmbedding).orderIsoOfFin _).injective
   rw [OrderIso.apply_symm_apply]
   apply Subtype.ext
   change σ (((insert j S).orderIsoOfFin hS1 a).1)= ((((insert j S).map σ.toEmbedding).orderIsoOfFin _ b).1)
   rw [hr1.1,heq_val _ _ _ hS2' hmap_ins b,hr2.1]
 have hs:∀t:Fin i,ql σ (insert j S) hS1 (a.succAbove t)= b.succAbove (ql σ S hS t):=by
   intro t
   dsimp [ql]
   apply (((insert j S).map σ.toEmbedding).orderIsoOfFin _).injective
   rw [OrderIso.apply_symm_apply]
   apply Subtype.ext
   change σ (((insert j S).orderIsoOfFin hS1 (a.succAbove t)).1)= ((((insert j S).map σ.toEmbedding).orderIsoOfFin _
       (b.succAbove (((S.map σ.toEmbedding).orderIsoOfFin hS2).symm _))).1)
   rw [hr1.2 t,heq_val _ _ _ hS2' hmap_ins,hr2.2]
   change σ ((S.orderIsoOfFin hS t).1)= (((S.map σ.toEmbedding).orderIsoOfFin hS2 (((S.map σ.toEmbedding).orderIsoOfFin hS2).symm _)).1)
   simp
 have hsign:=sign_of_succAbove (ql σ (insert j S) hS1) (ql σ S hS) a b hab hs
 change (-1:ℤˣ)^a.1*Perm.sign (ql σ (insert j S) hS1)= (-1:ℤˣ)^b.1*Perm.sign (ql σ S hS)
 rw [hsign,pow_add]
 have hsq:(-1:ℤˣ)^a.1*(-1:ℤˣ)^a.1=1:=by rw [←mul_pow];simp
 calc (-1:ℤˣ)^a.1*((-1:ℤˣ)^a.1*(-1:ℤˣ)^b.1*Perm.sign (ql σ S hS))
     =((-1:ℤˣ)^a.1*(-1:ℤˣ)^a.1)*((-1:ℤˣ)^b.1*Perm.sign (ql σ S hS)):=by ac_rfl
   _=(-1:ℤˣ)^b.1*Perm.sign (ql σ S hS):=by rw [hsq,one_mul]
def permAct {E V:Type} {r i:ℕ} (σ:Perm (Fin r)) (f:TIdx E V r i):TIdx E V r i:=
 ⟨fun j=>f.1 (σ⁻¹ j),by
   have hmap:leftPos (fun j=>f.1 (σ⁻¹ j))=(leftPos f.1).map σ.toEmbedding:=by
     ext j
     dsimp only [leftPos]
     simp only [mem_filter,mem_univ,true_and,mem_map, coe_toEmbedding]
     constructor
     · intro hj;exact ⟨σ⁻¹ j,hj,σ.apply_symm_apply j⟩
     · rintro ⟨x,hx,rfl⟩;simpa using hx
   rw [hmap,card_map,f.2]⟩
lemma zu {E V:Type} {r i:ℕ} (σ:Perm (Fin r)) (f:TIdx E V r i):
   leftPos (permAct σ f).1=(leftPos f.1).map σ.toEmbedding:=by
 ext j
 unfold leftPos permAct
 simp only [mem_filter,mem_univ,true_and,mem_map,coe_toEmbedding]
 constructor
 · intro hj;exact ⟨σ⁻¹ j,hj,σ.apply_symm_apply j⟩
 · rintro ⟨x,hx,rfl⟩;simpa using hx
lemma qZ {E V:Type} {r i:ℕ} (f:TIdx E V r i):
   permAct 1 f=f:=by
 apply Subtype.ext;funext j;rfl
lemma za {E V:Type} {r i:ℕ} (τ σ:Perm (Fin r)) (f:TIdx E V r i):
   permAct (τ*σ) f=permAct τ (permAct σ f):=by
 apply Subtype.ext;funext j;rfl
def qb {E V:Type} {r i:ℕ} (g:TIdx E V r i) (j:Fin r) (hj:¬(g.1 j).isLeft)
   (e:E):TIdx E V r (i+1):=
 ⟨Function.update g.1 j (Sum.inl e),by
   have hjnot:j∉leftPos g.1:=by simp [leftPos,hj]
   have hins:leftPos (Function.update g.1 j (Sum.inl e))=insert j (leftPos g.1):=by
     ext t
     by_cases htj:t=j
     · subst htj;simp [leftPos]
     · simp [leftPos,htj]
   rw [hins,card_insert_of_notMem hjnot,g.2]⟩
lemma zb {E V:Type} {r i:ℕ} (g:TIdx E V r i) (j:Fin r)
   (hj:¬(g.1 j).isLeft) (e:E):
   leftPos (qb g j hj e).1=insert j (leftPos g.1):=by
 ext t
 unfold leftPos qb
 by_cases htj:t=j
 · subst htj;simp
 · simp [htj]
end KoszulSigns
section TensorAndSymComplex
variable (L:Type*) [CommRing L] [Algebra ℂ L]
abbrev TMod (E V:Type) (r i:ℕ):Type _:=
 TIdx E V r i→ L
def diffT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ):
   TMod L E V r (i+1)→ₗ[L] TMod L E V r i where
 toFun u g:=
   ∑j:Fin r, match hg:g.1 j with
     | Sum.inl _=>0
     | Sum.inr v=>
       ((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*u (qb g j (by rw [hg];simp) e)
 map_add' u₁ u₂:=by
   funext g
   simp only [Pi.add_apply,←sum_add_distrib]
   refine sum_congr rfl fun j _=>?_
   split
   · simp
   · simp [mul_add,sum_add_distrib]
 map_smul' c u:=by
   funext g
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
   refine sum_congr rfl fun j _=>?_
   split
   · simp
   · rw [mul_sum]
     refine sum_congr rfl fun e _=>by ring
def permT {E V:Type} {r i:ℕ} (σ:Perm (Fin r)):
   TMod L E V r i→ₗ[L] TMod L E V r i where
 toFun u f:=qr L (qc σ⁻¹ (leftPos f.1) f.2)*u (permAct σ⁻¹ f)
 map_add' _ _:=by funext f;simp [mul_add]
 map_smul' c u:=by funext f;simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul];ring
lemma permT_one {E V:Type} {r i:ℕ} (u:TMod L E V r i):
   permT L (1:Perm (Fin r)) u=u:=by
 funext f
 dsimp [permT]
 rw [inv_one,koszulSignSet_one,qN,one_mul,qZ]
lemma permT_mul {E V:Type} {r i:ℕ} (τ σ:Perm (Fin r)) (u:TMod L E V r i):
   permT L (τ*σ) u=permT L τ (permT L σ u):=by
 funext f
 dsimp [permT]
 rw [_root_.mul_inv_rev,koszulSignSet_mul,zF,za]
 have hcongr:=qW σ⁻¹ (S₁:=(leftPos f.1).map τ⁻¹.toEmbedding)
   (S₂:=leftPos (permAct τ⁻¹ f).1) (by rw [card_map,f.2]) (permAct τ⁻¹ f).2
   (zu τ⁻¹ f).symm
 rw [hcongr]
 ring
lemma diffT_permT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ) (σ:Perm (Fin r)) (u:TMod L E V r (i+1)):
   diffT L φ r i (permT L σ u)=permT L σ (diffT L φ r i u):=by
 funext g
 dsimp [diffT,permT]
 rw [mul_sum]
 rw [←Equiv.sum_comp σ]
 refine sum_congr rfl fun j _=>?_
 have hg_act:(permAct σ⁻¹ g).1 j=g.1 (σ j):=by simp [permAct]
 split
 · rename_i e₀ hgj
   have hact:(permAct σ⁻¹ g).1 j=Sum.inl e₀:=by rw [hg_act,hgj]
   split
   · simp
   · rename_i _ ha;rw [hact] at ha;cases ha
 · rename_i v hgj
   have hact:(permAct σ⁻¹ g).1 j=Sum.inr v:=by rw [hg_act,hgj]
   split
   · rename_i _ ha;rw [hact] at ha;cases ha
   · rename_i v' ha;rw [hact] at ha;injection ha with hv';subst hv'
     simp only [mul_sum]
     refine sum_congr rfl fun e _=>?_
     have hupd_act:permAct σ⁻¹ (qb g (σ j) (by rw [hgj];simp) e)= qb (permAct σ⁻¹ g) j (by rw [hact];simp) e:=by
       apply Subtype.ext
       funext t
       change (Function.update g.1 (σ j) (Sum.inl e)) (σ t)= Function.update (fun s=>g.1 (σ s)) j (Sum.inl e) t
       by_cases htj:t=j
       · subst htj;simp
       · have hne:σ t≠σ j:=fun h=>htj (σ.injective h)
         simp [Function.update,htj,hne]
     rw [hupd_act]
     have hsign_eq:=koszulSignSet_insert σ⁻¹ g.2 (j:=σ j) (by simp [leftPos,hgj])
     have hcongr1:=qW σ⁻¹
       (S₁:=leftPos (qb g (σ j) (by rw [hgj];simp) e).1)
       (S₂:=insert (σ j) (leftPos g.1))
       (qb g (σ j) (by rw [hgj];simp) e).2
       (by rw [card_insert_of_notMem (by simp [leftPos,hgj]),g.2])
       (zb g (σ j) (by rw [hgj];simp) e)
     have hrank_eq:qd ((leftPos g.1).map σ⁻¹.toEmbedding) (σ⁻¹ (σ j))= qd (leftPos (permAct σ⁻¹ g).1) j:=by
       rw [←zu σ⁻¹ g]
       exact congrArg (qd _) (by rw [Perm.inv_def];exact σ.symm_apply_apply j)
     rw [hrank_eq] at hsign_eq
     have hLsign:=congrArg (qr L) hsign_eq
     simp only [zF,unitSign_pow,qO] at hLsign
     rw [hcongr1]
     calc (-1:L)^qd (leftPos g.1) (σ j)* (φ v e*(qr L (qc σ⁻¹ (insert (σ j) (leftPos g.1)) _)* u (qb (permAct σ⁻¹ g) j (by rw [hact];simp) e)))
         =((-1:L)^qd (leftPos g.1) (σ j)* qr L (qc σ⁻¹ (insert (σ j) (leftPos g.1)) _))* (φ v e*u (qb (permAct σ⁻¹ g) j (by rw [hact];simp) e)):=by ring
       _=((-1:L)^qd (leftPos (permAct σ⁻¹ g).1) j* qr L (qc σ⁻¹ (leftPos g.1) g.2))* (φ v e*u (qb (permAct σ⁻¹ g) j (by rw [hact];simp) e)):=by rw [hLsign]
       _=qr L (qc σ⁻¹ (leftPos g.1) g.2)* ((-1:L)^qd (leftPos (permAct σ⁻¹ g).1) j* (φ v e*u (qb (permAct σ⁻¹ g) j (by rw [hact];simp) e))):=by ring
def SymMod (E V:Type) (r i:ℕ):Submodule L (TMod L E V r i) where
 carrier:={u| ∀σ:Perm (Fin r),permT L σ u=u}
 zero_mem' σ:=map_zero _
 add_mem' {u v} hu hv σ:=by rw [map_add,hu σ,hv σ]
 smul_mem' c {u} hu σ:=by rw [map_smul,hu σ]
noncomputable def reynoldsT (E V:Type) (r i:ℕ):
   TMod L E V r i→ₗ[L] SymMod L E V r i where
 toFun u:=
   ⟨algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Perm (Fin r),permT L σ u,by
     intro τ
     rw [map_smul,map_sum]
     congr 1
     simp_rw [←permT_mul]
     exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ=>permT L σ u)⟩
 map_add' u v:=Subtype.ext (by simp [sum_add_distrib])
 map_smul' c u:=Subtype.ext (by
   simp only [RingHom.id_apply,map_smul,←smul_sum]
   exact smul_comm _ c _)
lemma reynoldsT_incl {E V:Type} {r i:ℕ} (u:SymMod L E V r i):
   reynoldsT L E V r i u.1=u:=by
 apply Subtype.ext
 change algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Perm (Fin r),permT L σ u.1=u.1
 have hsum:(∑σ:Perm (Fin r),permT L σ u.1)=(Nat.factorial r:ℕ)•u.1:=by
   calc∑σ:Perm (Fin r),permT L σ u.1
       =∑_σ:Perm (Fin r),u.1:=sum_congr rfl fun σ _=>u.2 σ
     _=Fintype.card (Perm (Fin r))•u.1:=by simp
     _=(Nat.factorial r:ℕ)•u.1:=by rw [Fintype.card_perm,Fintype.card_fin]
 rw [hsum,←Nat.cast_smul_eq_nsmul L,smul_smul]
 have h1:algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)*(Nat.factorial r:L)=1:=by
   have hnat:(Nat.factorial r:L)=algebraMap ℂ L (Nat.factorial r:ℂ):=by simp
   have hne:(Nat.factorial r:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
   rw [hnat,←map_mul,inv_mul_cancel₀ hne,map_one]
 rw [h1,one_smul]
def diffSym {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ):
   SymMod L E V r (i+1)→ₗ[L] SymMod L E V r i where
 toFun u:=⟨diffT L φ r i u.1,fun σ=>by rw [←diffT_permT,u.2 σ]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma reynoldsT_comm_diff {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ) (u:TMod L E V r (i+1)):
   diffSym L φ r i (reynoldsT L E V r (i+1) u)=reynoldsT L E V r i (diffT L φ r i u):=by
 apply Subtype.ext
 change diffT L φ r i (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ,permT L σ u)= algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ,permT L σ (diffT L φ r i u)
 rw [map_smul,map_sum]
 congr 1
 refine sum_congr rfl fun σ _=>diffT_permT L φ r i σ u
end TensorAndSymComplex
section FunctorialityAndHomotopy
variable (L:Type*) [CommRing L] [Algebra ℂ L]
def qa {E₁ V₁ E₂ V₂:Type} (FE:E₂→ E₁→ L) (FV:V₂→ V₁→ L):
   (E₂⊕V₂)→ (E₁⊕V₁)→ L
 | Sum.inl e₂,Sum.inl e₁=>FE e₂ e₁
 | Sum.inr v₂,Sum.inr v₁=>FV v₂ v₁
 | _,_=>0
def mapT {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:E₂→ E₁→ L) (FV:V₂→ V₁→ L) (r i:ℕ):
   TMod L E₁ V₁ r i→ₗ[L] TMod L E₂ V₂ r i where
 toFun u g:=∑f:TIdx E₁ V₁ r i,(∏j:Fin r,qa L FE FV (g.1 j) (f.1 j))*u f
 map_add' _ _:=by funext g;simp [mul_add,sum_add_distrib]
 map_smul' c u:=by
   funext g;simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
   refine sum_congr rfl fun f _=>by ring
lemma qS {E₁ V₁ E₂ V₂:Type}
   (FE:E₂→ E₁→ L) (FV:V₂→ V₁→ L) (x:E₂⊕V₂) (y:E₁⊕V₁)
   (h:x.isLeft≠y.isLeft):qa L FE FV x y=0:=by
 cases x<;>cases y<;>simp_all [qa]
lemma qK {E₁ V₁ E₂ V₂:Type} {r:ℕ}
   (FE:E₂→ E₁→ L) (FV:V₂→ V₁→ L) (g:Fin r→ E₂⊕V₂) (f:Fin r→ E₁⊕V₁)
   (h:leftPos g≠leftPos f):
   (∏j:Fin r,qa L FE FV (g j) (f j))=0:=by
 have hex:∃j:Fin r,(g j).isLeft≠(f j).isLeft:=by
   by_contra hall
   push Not at hall
   apply h
   ext j;simp [leftPos,hall j]
 rcases hex with ⟨j,hj⟩
 exact prod_eq_zero (mem_univ j) (qS L FE FV _ _ hj)
lemma mapT_permT {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:E₂→ E₁→ L) (FV:V₂→ V₁→ L) (r i:ℕ) (σ:Perm (Fin r))
   (u:TMod L E₁ V₁ r i):
   mapT L FE FV r i (permT L σ u)=permT L σ (mapT L FE FV r i u):=by
 funext g
 dsimp [mapT,permT]
 rw [mul_sum]
 let eAct:TIdx E₁ V₁ r i≃TIdx E₁ V₁ r i:=
   {toFun:=permAct σ
    invFun:=permAct σ⁻¹
    left_inv:=fun f=>by rw [←za,inv_mul_cancel,qZ]
    right_inv:=fun f=>by rw [←za,mul_inv_cancel,qZ]}
 rw [←Equiv.sum_comp eAct]
 refine sum_congr rfl fun f _=>?_
 dsimp [eAct]
 rw [←za,inv_mul_cancel,qZ]
 have hprod:(∏j:Fin r,qa L FE FV (g.1 j) ((permAct σ f).1 j))= ∏j:Fin r,qa L FE FV ((permAct σ⁻¹ g).1 j) (f.1 j):=by
   rw [←Equiv.prod_comp σ]
   refine prod_congr rfl fun j _=>by simp [permAct]
 rw [hprod]
 by_cases hlp:leftPos (permAct σ⁻¹ g).1=leftPos f.1
 · have hlp':leftPos g.1=leftPos (permAct σ f).1:=by
     have h1:=congrArg (Finset.map σ.toEmbedding) hlp
     rw [zu] at h1
     rw [zu]
     have hcomp:((leftPos g.1).map σ⁻¹.toEmbedding).map σ.toEmbedding=leftPos g.1:=by
       ext x;simp only [mem_map,coe_toEmbedding]
       constructor
       · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩;simpa using hz
       · intro hx;exact ⟨σ⁻¹ x,⟨x,hx,rfl⟩,σ.apply_symm_apply x⟩
     rw [hcomp] at h1
     exact h1
   have hsign:=qW σ⁻¹ (S₁:=leftPos (permAct σ f).1) (S₂:=leftPos g.1)
     (permAct σ f).2 g.2 hlp'.symm
   rw [hsign];ring
 · rw [qK L FE FV _ _ hlp,zero_mul,zero_mul,mul_zero]
lemma mapT_id {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (u:TMod L E V r i):
   mapT L (1:Matrix E E L) (1:Matrix V V L) r i u=u:=by
 funext g
 dsimp [mapT]
 rw [sum_eq_single g]
 · have h1:(∏j:Fin r,qa L (1:Matrix E E L) (1:Matrix V V L) (g.1 j) (g.1 j))=1:=
     prod_eq_one fun j _=>by cases g.1 j<;>simp [qa,one_apply]
   rw [h1,one_mul]
 · intro f _ hne
   have hex:∃j:Fin r,g.1 j≠f.1 j:=by
     by_contra hall;push Not at hall
     exact hne (Subtype.ext (funext fun j=>(hall j).symm))
   rcases hex with ⟨j,hj⟩
   have h0:qa L (1:Matrix E E L) (1:Matrix V V L) (g.1 j) (f.1 j)=0:=by
     cases hg:g.1 j<;>cases hf:f.1 j<;>simp_all [qa,one_apply]
   rw [prod_eq_zero (mem_univ j) h0,zero_mul]
 · intro hnot;exact absurd (mem_univ g) hnot
lemma mapT_comp {E₁ V₁ E₂ V₂ E₃ V₃:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   [Fintype E₃] [DecidableEq E₃] [Fintype V₃] [DecidableEq V₃]
   (GE:Matrix E₃ E₂ L) (GV:Matrix V₃ V₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (r i:ℕ) (u:TMod L E₁ V₁ r i):
   mapT L GE GV r i (mapT L FE FV r i u)=mapT L (GE*FE) (GV*FV) r i u:=by
 funext h
 dsimp [mapT]
 simp_rw [mul_sum]
 rw [sum_comm]
 refine sum_congr rfl fun f _=>?_
 have hcoef:
     (∑g:TIdx E₂ V₂ r i, (∏j:Fin r,qa L GE GV (h.1 j) (g.1 j))* (∏j:Fin r,qa L FE FV (g.1 j) (f.1 j)))= ∏j:Fin r,qa L (GE*FE) (GV*FV) (h.1 j) (f.1 j):=by
   have hprod_mul:∀g:Fin r→ E₂⊕V₂, (∏j:Fin r,qa L GE GV (h.1 j) (g j))* (∏j:Fin r,qa L FE FV (g j) (f.1 j))= ∏j:Fin r,(qa L GE GV (h.1 j) (g j)*qa L FE FV (g j) (f.1 j)):=
     fun g=>(prod_mul_distrib).symm
   have hfull:
       (∑g:TIdx E₂ V₂ r i, ∏j:Fin r,(qa L GE GV (h.1 j) (g.1 j)*qa L FE FV (g.1 j) (f.1 j)))= ∑g:Fin r→ E₂⊕V₂, ∏j:Fin r,(qa L GE GV (h.1 j) (g j)*qa L FE FV (g j) (f.1 j)):=by
     have hsub:
         (∑g:TIdx E₂ V₂ r i, ∏j:Fin r,(qa L GE GV (h.1 j) (g.1 j)*qa L FE FV (g.1 j) (f.1 j)))= ∑g∈univ.filter (fun g:Fin r→ E₂⊕V₂=>(leftPos g).card=i), ∏j:Fin r,(qa L GE GV (h.1 j) (g j)*qa L FE FV (g j) (f.1 j)):=
       sum_bij (fun g _=>g.1)
         (fun g _=>mem_filter.mpr ⟨mem_univ _,g.2⟩)
         (fun _ _ _ _ heq=>Subtype.ext heq)
         (fun g hg=>⟨⟨g,(mem_filter.mp hg).2⟩,mem_univ _,rfl⟩)
         (fun _ _=>rfl)
     rw [hsub]
     refine sum_subset (filter_subset _ _) fun g _ hg=>?_
     have hcard_ne:(leftPos g).card≠i:=by simpa using hg
     have hlp_ne:leftPos h.1≠leftPos g:=fun heq=>hcard_ne (heq▸h.2)
     rw [prod_mul_distrib,qK L GE GV _ _ hlp_ne,zero_mul]
   simp_rw [hprod_mul]
   rw [hfull]
   symm
   calc∏j:Fin r,qa L (GE*FE) (GV*FV) (h.1 j) (f.1 j)
       =∏j:Fin r,∑x:E₂⊕V₂, qa L GE GV (h.1 j) x*qa L FE FV x (f.1 j):=by
         refine prod_congr rfl fun j _=>?_
         rw [Fintype.sum_sum_type]
         cases hh:h.1 j<;>cases hf:f.1 j<;>simp [qa,Matrix.mul_apply]
     _=∑g:Fin r→ E₂⊕V₂, ∏j:Fin r,(qa L GE GV (h.1 j) (g j)*qa L FE FV (g j) (f.1 j)):=
         Fintype.prod_sum (fun j x=>qa L GE GV (h.1 j) x*qa L FE FV x (f.1 j))
 calc∑g:TIdx E₂ V₂ r i, (∏j:Fin r,qa L GE GV (h.1 j) (g.1 j))* ((∏j:Fin r,qa L FE FV (g.1 j) (f.1 j))*u f)
     =(∑g:TIdx E₂ V₂ r i, (∏j:Fin r,qa L GE GV (h.1 j) (g.1 j))* (∏j:Fin r,qa L FE FV (g.1 j) (f.1 j)))*u f:=by
       rw [sum_mul];refine sum_congr rfl fun g _=>by ring
   _=(∏j:Fin r,qa L (GE*FE) (GV*FV) (h.1 j) (f.1 j))*u f:=by rw [hcoef]
lemma mapT_comm_diff {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (φ₁:Matrix V₁ E₁ L) (φ₂:Matrix V₂ E₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (hcomm:φ₂*FE=FV*φ₁)
   (r i:ℕ) (u:TMod L E₁ V₁ r (i+1)):
   diffT L φ₂ r i (mapT L FE FV r (i+1) u)=mapT L FE FV r i (diffT L φ₁ r i u):=by
 funext g
 dsimp [diffT,mapT]
 have hLHS:
     (∑j:Fin r, match hg:g.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v₂=>
         ((-1:L)^qd (leftPos g.1) j)* ∑e₂:E₂,φ₂ v₂ e₂* ∑f:TIdx E₁ V₁ r (i+1), (∏t:Fin r,qa L FE FV ((qb g j (by rw [hg];simp) e₂).1 t) (f.1 t))*u f)= ∑j:Fin r,∑f:TIdx E₁ V₁ r (i+1), match hg:g.1 j,hf:f.1 j with
       | Sum.inr v₂,Sum.inl e₁=>
         ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t))* ((φ₂*FE) v₂ e₁)*u f
       | _,_=>0:=by
   refine sum_congr rfl fun j _=>?_
   split
   · rename_i e₀ hg
     symm
     refine sum_eq_zero fun f _=>?_
     split
     · rename_i _ _ hg' _;rw [hg] at hg';cases hg'
     · rfl
   · rename_i v₂ hg
     simp_rw [mul_sum]
     rw [sum_comm]
     refine sum_congr rfl fun f _=>?_
     split
     · rename_i v₂' e₁ hg' hf
       rw [hg] at hg';injection hg' with hg';subst hg'
       simp only [Matrix.mul_apply,mul_sum,sum_mul]
       refine sum_congr rfl fun e₂ _=>?_
       rw [←mul_prod_erase _ _ (mem_univ j)]
       have hupd:(qb g j (by rw [hg];simp) e₂).1 j=Sum.inl e₂:=by simp [qb]
       have her:(∏t∈univ.erase j, qa L FE FV ((qb g j (by rw [hg];simp) e₂).1 t) (f.1 t))= ∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t):=
         prod_congr rfl fun t ht=>by
           simp [qb,ne_of_mem_erase ht]
       rw [hupd,hf,her]
       change (-1:L)^qd (leftPos g.1) j* (φ₂ v₂ e₂*((FE e₂ e₁*∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t))*u f))=_
       ring
     · rename_i hnot
       refine sum_eq_zero fun e₂ _=>?_
       cases hf:f.1 j with
       | inl e₁=>exact (hnot v₂ e₁ hg hf).elim
       | inr v₁=>
         have hupd:(qb g j (by rw [hg];simp) e₂).1 j=Sum.inl e₂:=by simp [qb]
         have h0:qa L FE FV (Sum.inl e₂) (Sum.inr v₁)=0:=rfl
         have hp0:(∏t:Fin r,qa L FE FV ((qb g j (by rw [hg];simp) e₂).1 t) (f.1 t))=0:=
           prod_eq_zero (mem_univ j) (by rw [hupd,hf];exact h0)
         rw [hp0,zero_mul,mul_zero,mul_zero]
 have hRHS:
     (∑f₀:TIdx E₁ V₁ r i, (∏t:Fin r,qa L FE FV (g.1 t) (f₀.1 t))* ∑j:Fin r, match hf₀:f₀.1 j with
           | Sum.inl _=>(0:L)
           | Sum.inr v₁=>
             ((-1:L)^qd (leftPos f₀.1) j)* ∑e₁:E₁,φ₁ v₁ e₁*u (qb f₀ j (by rw [hf₀];simp) e₁))= ∑j:Fin r,∑f:TIdx E₁ V₁ r (i+1), match hg:g.1 j,hf:f.1 j with
       | Sum.inr v₂,Sum.inl e₁=>
         ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t))* ((FV*φ₁) v₂ e₁)*u f
       | _,_=>0:=by
   have hswap:
       (∑f₀:TIdx E₁ V₁ r i, (∏t:Fin r,qa L FE FV (g.1 t) (f₀.1 t))* ∑j:Fin r, match hf₀:f₀.1 j with
             | Sum.inl _=>(0:L)
             | Sum.inr v₁=>
               ((-1:L)^qd (leftPos f₀.1) j)* ∑e₁:E₁,φ₁ v₁ e₁*u (qb f₀ j (by rw [hf₀];simp) e₁))= ∑j:Fin r,∑f₀:TIdx E₁ V₁ r i, (∏t:Fin r,qa L FE FV (g.1 t) (f₀.1 t))* match hf₀:f₀.1 j with
           | Sum.inl _=>(0:L)
           | Sum.inr v₁=>
             ((-1:L)^qd (leftPos f₀.1) j)* ∑e₁:E₁,φ₁ v₁ e₁*u (qb f₀ j (by rw [hf₀];simp) e₁):=by
     conv_lhs=>
       arg 2;ext f₀
       rw [mul_sum]
     exact sum_comm
   rw [hswap]
   refine sum_congr rfl fun j _=>?_
   cases hg:g.1 j with
   | inl e₂=>
     have hr0:(∑f:TIdx E₁ V₁ r (i+1), match hg':(Sum.inl e₂:E₂⊕V₂),hf:f.1 j with
         | Sum.inr v₂,Sum.inl e₁=>
           ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t))* ((FV*φ₁) v₂ e₁)*u f
         | _,_=>(0:L))=0:=sum_const_zero
     rw [hr0]
     refine sum_eq_zero fun f₀ _=>?_
     split
     · simp
     · rename_i v₁ hf₀
       have hp0:(∏t:Fin r,qa L FE FV (g.1 t) (f₀.1 t))=0:=
         prod_eq_zero (mem_univ j) (by rw [hg,hf₀];rfl)
       rw [hp0,zero_mul]
   | inr v₂=>
     let G:TIdx E₁ V₁ r (i+1)→ L:=fun f=>
       match hf:f.1 j with
       | Sum.inl e₁=>
         ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t))* ((FV*φ₁) v₂ e₁)*u f
       | Sum.inr _=>0
     have hG_eq:(∑f:TIdx E₁ V₁ r (i+1), match hg':(Sum.inr v₂:E₂⊕V₂),hf:f.1 j with
         | Sum.inr v₂',Sum.inl e₁=>
           ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (f.1 t))* ((FV*φ₁) v₂' e₁)*u f
         | _,_=>(0:L))=∑f:TIdx E₁ V₁ r (i+1),G f:=
       sum_congr rfl fun f _=>by dsimp [G];cases f.1 j<;>rfl
     rw [hG_eq]
     have hsum_f0:
         (∑f₀:TIdx E₁ V₁ r i, (∏t:Fin r,qa L FE FV (g.1 t) (f₀.1 t))* match hf₀:f₀.1 j with
             | Sum.inl _=>(0:L)
             | Sum.inr v₁=>
               ((-1:L)^qd (leftPos f₀.1) j)* ∑e₁:E₁,φ₁ v₁ e₁*u (qb f₀ j (by rw [hf₀];simp) e₁))= ∑f₀:TIdx E₁ V₁ r i, ∑e₁:E₁, match hf₀:f₀.1 j with
             | Sum.inl _=>(0:L)
             | Sum.inr v₁=>
               ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (f₀.1 t))* (FV v₂ v₁*φ₁ v₁ e₁)*u (qb f₀ j (by rw [hf₀];simp) e₁):=by
       refine sum_congr rfl fun f₀ _=>?_
       split
       · simp
       · rename_i v₁ hf₀
         by_cases hlp:leftPos g.1=leftPos f₀.1
         · rw [←hlp,mul_sum,mul_sum]
           refine sum_congr rfl fun e₁ _=>?_
           have hpw_j:qa L FE FV (g.1 j) (f₀.1 j)=FV v₂ v₁:=by rw [hg,hf₀];rfl
           rw [←mul_prod_erase _ _ (mem_univ j),hpw_j]
           ring
         · rw [qK L FE FV _ _ hlp,zero_mul]
           symm
           refine sum_eq_zero fun e₁ _=>?_
           have hex:∃t∈univ.erase j,(g.1 t).isLeft≠(f₀.1 t).isLeft:=by
             by_contra hall
             push Not at hall
             apply hlp
             ext t
             by_cases htj:t=j
             · subst htj;simp [leftPos,hg,hf₀]
             · simp [leftPos,hall t (mem_erase.mpr ⟨htj,mem_univ t⟩)]
           rcases hex with ⟨t,ht,hne⟩
           rw [prod_eq_zero ht (qS L FE FV _ _ hne), mul_zero,zero_mul,zero_mul]
     rw [hsum_f0]
     rw [←Fintype.sum_prod_type']
     have hG_exp:(∑f:TIdx E₁ V₁ r (i+1),G f)= ∑p:TIdx E₁ V₁ r (i+1)×V₁, match hf:p.1.1 j with
           | Sum.inl e₁=>
             ((-1:L)^qd (leftPos g.1) j)* (∏t∈univ.erase j,qa L FE FV (g.1 t) (p.1.1 t))* (FV v₂ p.2*φ₁ p.2 e₁)*u p.1
           | Sum.inr _=>0:=by
       symm
       rw [Fintype.sum_prod_type]
       refine sum_congr rfl fun f _=>?_
       dsimp [G]
       cases hf:f.1 j with
       | inr _=>simp
       | inl e₁=>
         simp only [Matrix.mul_apply,mul_sum,sum_mul]
     rw [hG_exp]
     rw [←sum_subset (filter_subset (fun p:TIdx E₁ V₁ r i×E₁=>¬(p.1.1 j).isLeft) univ)
           (fun p _ hp=>by
             have hL:(p.1.1 j).isLeft:=by simpa using hp
             split
             · rfl
             · rename_i _ hf₀;simp [hf₀] at hL)]
     rw [←sum_subset (filter_subset (fun p:TIdx E₁ V₁ r (i+1)×V₁=>(p.1.1 j).isLeft) univ)
           (fun p _ hp=>by
             have hR:¬(p.1.1 j).isLeft:=by simpa using hp
             cases hf:p.1.1 j with
             | inr _=>rfl
             | inl _=>simp [hf] at hR)]
     refine sum_bij
       (fun p hp=>
         let hR:¬(p.1.1 j).isLeft:=(mem_filter.mp hp).2
         (qb p.1 j hR p.2, match hm:p.1.1 j with
           | Sum.inr v₁=>v₁
           | Sum.inl _=>(hR (by simp [hm])).elim))
       (fun p hp=>by
         refine mem_filter.mpr ⟨mem_univ _,?_⟩
         simp [qb])
       (fun p₁ hp₁ p₂ hp₂ heq=>by
         have h1:=congrArg Prod.fst heq
         have h2:=congrArg Prod.snd heq
         dsimp only at h2
         have hR₁:¬(p₁.1.1 j).isLeft:=(mem_filter.mp hp₁).2
         have hR₂:¬(p₂.1.1 j).isLeft:=(mem_filter.mp hp₂).2
         have hval_j:p₁.1.1 j=p₂.1.1 j:=by
           split at h2
           · rename_i v₁ hm₁
             split at h2
             · rename_i v₂ hm₂;rw [hm₁,hm₂,h2]
             · rename_i _ hm₂;exact (hR₂ (by simp [hm₂])).elim
           · rename_i _ hm₁;exact (hR₁ (by simp [hm₁])).elim
         have he_eq:p₁.2=p₂.2:=by
           have hj:=congrFun (congrArg Subtype.val h1) j
           simp [qb] at hj
           exact hj
         apply Prod.ext
         · apply Subtype.ext
           funext t
           by_cases htj:t=j
           · subst htj;exact hval_j
           · have ht:=congrFun (congrArg Subtype.val h1) t
             simpa [qb,htj] using ht
         · exact he_eq)
       (fun q hq=>by
         have hL:(q.1.1 j).isLeft:=(mem_filter.mp hq).2
         cases hm:q.1.1 j with
         | inr _=>simp [hm] at hL
         | inl e₁=>
           let f₀:TIdx E₁ V₁ r i:=⟨Function.update q.1.1 j (Sum.inr q.2),by
             have hjmem:j∈leftPos q.1.1:=by simp [leftPos,hm]
             have her:leftPos (Function.update q.1.1 j (Sum.inr q.2))=(leftPos q.1.1).erase j:=by
               ext t
               by_cases htj:t=j
               · subst htj;simp [leftPos]
               · simp [leftPos,htj]
             rw [her,card_erase_of_mem hjmem,q.1.2]
             omega⟩
           refine ⟨(f₀,e₁),mem_filter.mpr ⟨mem_univ _,by simp [f₀]⟩,?_⟩
           apply Prod.ext
           · apply Subtype.ext;funext t
             by_cases htj:t=j
             · subst htj;simp [qb,hm]
             · simp [qb,f₀,htj]
           · change (match hm':f₀.1 j with| Sum.inr v₁=>v₁| Sum.inl _=>_)=q.2
             have hf0j:f₀.1 j=Sum.inr q.2:=by simp [f₀]
             split
             · rename_i v₁ h';rw [hf0j] at h';injection h' with h';exact h'.symm
             · rename_i _ h';rw [hf0j] at h';cases h')
       (fun p hp=>by
         have hR:¬(p.1.1 j).isLeft:=(mem_filter.mp hp).2
         split
         · rename_i _ hm;exact (hR (by simp [hm])).elim
         · rename_i v₁ hm
           have hupd:(qb p.1 j hR p.2).1 j=Sum.inl p.2:=by simp [qb]
           dsimp only
           split
           · rename_i e' he'
             rw [hupd] at he';injection he' with he';subst he'
             have hval:(match hm':p.1.1 j with| Sum.inr v=>v| Sum.inl _=>(hR (by simp [hm'])).elim)=v₁:=by
               split
               · rename_i v' h';rw [hm] at h';injection h' with h';exact h'.symm
               · rename_i _ h';rw [hm] at h';cases h'
             rw [hval]
             have hprod:(∏t∈univ.erase j,qa L FE FV (g.1 t) (p.1.1 t))= ∏t∈univ.erase j,qa L FE FV (g.1 t) ((qb p.1 j hR p.2).1 t):=
               prod_congr rfl fun t ht=>by simp [qb,ne_of_mem_erase ht]
             rw [hprod]
           · rename_i _ he';rw [hupd] at he';cases he')
 rw [hLHS,hRHS,hcomm]
def mapSym {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (r i:ℕ):
   SymMod L E₁ V₁ r i→ₗ[L] SymMod L E₂ V₂ r i where
 toFun u:=⟨mapT L FE FV r i u.1,fun σ=>by rw [←mapT_permT L FE FV r i σ u.1,u.2 σ]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma mapSym_id {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (u:SymMod L E V r i):
   mapSym L (1:Matrix E E L) (1:Matrix V V L) r i u=u:=
 Subtype.ext (mapT_id L r i u.1)
lemma mapSym_comp {E₁ V₁ E₂ V₂ E₃ V₃:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   [Fintype E₃] [DecidableEq E₃] [Fintype V₃] [DecidableEq V₃]
   (GE:Matrix E₃ E₂ L) (GV:Matrix V₃ V₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (r i:ℕ) (u:SymMod L E₁ V₁ r i):
   mapSym L GE GV r i (mapSym L FE FV r i u)=mapSym L (GE*FE) (GV*FV) r i u:=
 Subtype.ext (mapT_comp L GE GV FE FV r i u.1)
lemma mapSym_comm_diff {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (φ₁:Matrix V₁ E₁ L) (φ₂:Matrix V₂ E₂ L)
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (hcomm:φ₂*FE=FV*φ₁)
   (r i:ℕ) (u:SymMod L E₁ V₁ r (i+1)):
   diffSym L φ₂ r i (mapSym L FE FV r (i+1) u)=mapSym L FE FV r i (diffSym L φ₁ r i u):=
 Subtype.ext (mapT_comm_diff L φ₁ φ₂ FE FV hcomm r i u.1)
def qq {E V:Type} {r i:ℕ} (f:TIdx E V r (i+1)) (j:Fin r) (hj:(f.1 j).isLeft)
   (v:V):TIdx E V r i:=
 ⟨Function.update f.1 j (Sum.inr v),by
   have hjmem:j∈leftPos f.1:=by simp [leftPos,hj]
   have her:leftPos (Function.update f.1 j (Sum.inr v))=(leftPos f.1).erase j:=by
     ext t
     by_cases htj:t=j
     · subst htj;simp [leftPos]
     · simp [leftPos,htj]
   rw [her,card_erase_of_mem hjmem,f.2]
   omega⟩
def homotopyT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ):
   TMod L E V r i→ₗ[L] TMod L E V r (i+1) where
 toFun u f:=
   ∑j:Fin r, match hf:f.1 j with
     | Sum.inr _=>0
     | Sum.inl e=>
       ((-1:L)^qd (leftPos f.1) j)* ∑g:TIdx E V r i, match hg:g.1 j with
           | Sum.inl _=>0
           | Sum.inr v=>
             (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e v* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* u g
 map_add' _ _:=by
   funext f
   simp only [Pi.add_apply,←sum_add_distrib]
   refine sum_congr rfl fun j _=>?_
   cases f.1 j with
   | inr _=>simp
   | inl e=>
     rw [←mul_add,←sum_add_distrib]
     refine congrArg _ (sum_congr rfl fun g _=>?_)
     cases g.1 j with
     | inl _=>simp
     | inr v=>ring
 map_smul' c u:=by
   funext f
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   rw [mul_sum]
   refine sum_congr rfl fun j _=>?_
   cases f.1 j with
   | inr _=>exact (mul_zero c).symm
   | inl e=>
     simp only
     rw [←mul_assoc,mul_comm c,mul_assoc]
     refine congrArg (((-1:L)^qd (leftPos f.1) j)* ·) ?_
     rw [mul_sum]
     refine sum_congr rfl fun g _=>?_
     cases g.1 j with
     | inl _=>exact (mul_zero c).symm
     | inr v=>ring
def qB {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (r i k:ℕ):
   TMod L E V r i→ₗ[L] TMod L E V r i where
 toFun u f:=
   ∑g:TIdx E V r i, (∏t:Fin r, if t.1< k then qa L QE QV (f.1 t) (g.1 t)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g
 map_add' _ _:=by funext f;simp [mul_add,sum_add_distrib]
 map_smul' c u:=by
   funext f;simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
   refine sum_congr rfl fun g _=>by ring
lemma partialMapT_zero {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (r i:ℕ) (u:TMod L E V r i):
   qB L QE QV r i 0 u=u:=by
 have h:qB L QE QV r i 0 u=mapT L (1:Matrix E E L) (1:Matrix V V L) r i u:=by
   funext f
   change (∑g:TIdx E V r i,(∏t:Fin r, if t.1< 0 then qa L QE QV (f.1 t) (g.1 t)
     else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g)= ∑g:TIdx E V r i,(∏t:Fin r,qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g
   refine sum_congr rfl fun g _=>?_
   refine congrArg (· *u g) (prod_congr rfl fun t _=>by simp)
 rw [h,mapT_id]
lemma partialMapT_full {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (r i:ℕ) (u:TMod L E V r i):
   qB L QE QV r i r u=mapT L QE QV r i u:=by
 funext f
 change (∑g:TIdx E V r i,(∏t:Fin r, if t.1< r then qa L QE QV (f.1 t) (g.1 t)
   else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g)= ∑g:TIdx E V r i,(∏t:Fin r,qa L QE QV (f.1 t) (g.1 t))*u g
 refine sum_congr rfl fun g _=>?_
 refine congrArg (· *u g) (prod_congr rfl fun t _=>if_pos t.2)
def slotH {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ) (j:Fin r):
   TMod L E V r i→ₗ[L] TMod L E V r (i+1) where
 toFun u f:=
   match hf:f.1 j with
   | Sum.inr _=>0
   | Sum.inl e=>
     ((-1:L)^qd (leftPos f.1) j)* ∑g:TIdx E V r i, match hg:g.1 j with
         | Sum.inl _=>0
         | Sum.inr v=>
           (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e v* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* u g
 map_add' _ _:=by
   funext f
   simp only [Pi.add_apply]
   cases f.1 j with
   | inr _=>simp
   | inl e=>
     simp only
     rw [←mul_add,←sum_add_distrib]
     refine congrArg (((-1:L)^qd (leftPos f.1) j)* ·) (sum_congr rfl fun g _=>?_)
     cases g.1 j with
     | inl _=>simp
     | inr v=>ring
 map_smul' c u:=by
   funext f
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   cases f.1 j with
   | inr _=>exact (mul_zero c).symm
   | inl e=>
     simp only
     rw [←mul_assoc,mul_comm c,mul_assoc]
     refine congrArg (((-1:L)^qd (leftPos f.1) j)* ·) ?_
     rw [mul_sum]
     refine sum_congr rfl fun g _=>?_
     cases g.1 j with
     | inl _=>exact (mul_zero c).symm
     | inr v=>ring
lemma zr {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ) (u:TMod L E V r i):
   homotopyT L QE QV Hmat r i u=∑j:Fin r,slotH L QE QV Hmat r i j u:=by
 funext f
 rw [Finset.sum_apply f univ (fun j=>slotH L QE QV Hmat r i j u)]
 rfl
def slotD {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ) (k:Fin r):
   TMod L E V r (i+1)→ₗ[L] TMod L E V r i where
 toFun u g:=
   match hg:g.1 k with
   | Sum.inl _=>0
   | Sum.inr v=>
     ((-1:L)^qd (leftPos g.1) k)* ∑e:E,φ v e*u (qb g k (by rw [hg];simp) e)
 map_add' _ _:=by
   funext g
   simp only [Pi.add_apply]
   split
   · simp
   · simp [mul_add,sum_add_distrib]
 map_smul' c u:=by
   funext g
   simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   split
   · exact (mul_zero c).symm
   · rw [←mul_assoc,mul_comm c,mul_assoc]
     refine congrArg _ ?_
     rw [mul_sum]
     refine sum_congr rfl fun e _=>by ring
lemma diffT_eq_sum_slotD {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ) (u:TMod L E V r (i+1)):
   diffT L φ r i u=∑k:Fin r,slotD L φ r i k u:=by
 funext g
 rw [Finset.sum_apply g univ (fun k=>slotD L φ r i k u)]
 rfl
private lemma leftRank_insert_of_lt {r:ℕ} (S:Finset (Fin r)) {j k:Fin r}
   (hk:k∉S) (hkj:k< j):
   qd (insert k S) j=qd S j+1:=by
 dsimp [qd]
 have hins:(insert k S).filter (· < j)=insert k (S.filter (· < j)):=by
   ext t;simp only [mem_filter,mem_insert]
   exact ⟨fun ⟨h1,h2⟩=>h1.elim Or.inl (fun hs=>Or.inr ⟨hs,h2⟩), fun h=>h.elim (fun he=>⟨Or.inl he,he▸hkj⟩) (fun ⟨hs,hlt⟩=>⟨Or.inr hs,hlt⟩)⟩
 rw [hins,card_insert_of_notMem (fun h=>hk (mem_filter.mp h).1)]
private lemma leftRank_insert_of_le {r:ℕ} (S:Finset (Fin r)) {j k:Fin r}
   (hjk:j≤ k):
   qd (insert k S) j=qd S j:=by
 dsimp [qd]
 refine congrArg card ?_
 ext t;simp only [mem_filter,mem_insert]
 exact ⟨fun ⟨h1,h2⟩=>⟨h1.resolve_left (fun he=>not_lt_of_ge hjk (he▸h2)),h2⟩, fun ⟨hs,hlt⟩=>⟨Or.inr hs,hlt⟩⟩
private lemma leftRank_erase_of_le {r:ℕ} (S:Finset (Fin r)) {j k:Fin r}
   (hkj:k≤ j):
   qd (S.erase j) k=qd S k:=by
 dsimp [qd]
 refine congrArg card ?_
 ext t;simp only [mem_filter,mem_erase]
 exact ⟨fun ⟨⟨_,hs⟩,hlt⟩=>⟨hs,hlt⟩, fun ⟨hs,hlt⟩=>⟨⟨ne_of_lt (lt_of_lt_of_le hlt hkj),hs⟩,hlt⟩⟩
private lemma leftRank_erase_of_lt {r:ℕ} (S:Finset (Fin r)) {j k:Fin r}
   (hj:j∈S) (hjk:j< k):
   qd (S.erase j) k+1=qd S k:=by
 dsimp [qd]
 have her:(S.erase j).filter (· < k)=(S.filter (· < k)).erase j:=by
   ext t;simp only [mem_filter,mem_erase];tauto
 rw [her]
 have hmem:j∈S.filter (· < k):=mem_filter.mpr ⟨hj,hjk⟩
 have hpos:0<(S.filter (· < k)).card:=card_pos.mpr ⟨j,hmem⟩
 rw [card_erase_of_mem hmem]
 omega
private lemma neg_one_pow_sign_anti {r:ℕ} (S:Finset (Fin r)) {j k:Fin r}
   (hj:j∈S) (hk:k∉S) (hkj:k≠j):
   ((-1:L)^qd S k)*((-1:L)^qd (insert k S) j)+ ((-1:L)^qd S j)*((-1:L)^qd (S.erase j) k)=0:=by
 rw [←pow_add,←pow_add]
 rcases lt_or_gt_of_ne hkj with hlt| hgt
 · rw [leftRank_insert_of_lt S hk hlt,leftRank_erase_of_le S (le_of_lt hlt)]
   have hexp:qd S k+(qd S j+1)=(qd S j+qd S k)+1:=by omega
   rw [hexp,pow_succ];ring
 · rw [leftRank_insert_of_le S (le_of_lt hgt)]
   have heq:qd S k=qd (S.erase j) k+1:=(leftRank_erase_of_lt S hj hgt).symm
   have hexp:qd S k+qd S j=(qd S j+qd (S.erase j) k)+1:=by omega
   rw [hexp,pow_succ];ring
private lemma zh
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) {r:ℕ} (j:Fin r)
   (f g:Fin r→ E⊕V) (hfg_r:¬(g j).isLeft)
   (hprod:(∏t∈univ.filter (· < j),qa L QE QV (f t) (g t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))≠0):
   leftPos g=(leftPos f).erase j:=by
 have h1:(∏t∈univ.filter (· < j),qa L QE QV (f t) (g t))≠0:=
   left_ne_zero_of_mul hprod
 have h2:(∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))≠0:=
   right_ne_zero_of_mul hprod
 ext t
 simp only [mem_erase,leftPos,mem_filter,mem_univ,true_and]
 by_cases htj:t=j
 · subst htj;simp [hfg_r]
 · simp only [htj,ne_eq,not_false_eq_true,true_and]
   rcases lt_or_gt_of_ne htj with hlt| hgt
   · have hpw:qa L QE QV (f t) (g t)≠0:=
       fun h0=>h1 (prod_eq_zero (mem_filter.mpr ⟨mem_univ t,hlt⟩) h0)
     cases hf:f t<;>cases hg:g t<;>simp [hf,hg,qa] at hpw⊢
   · have hpw:qa L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t)≠0:=
       fun h0=>h2 (prod_eq_zero (mem_filter.mpr ⟨mem_univ t,hgt⟩) h0)
     cases hf:f t<;>cases hg:g t<;>simp [hf,hg,qa] at hpw⊢
private def qI {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) {r:ℕ} (j k:Fin r) (f g:Fin r→ E⊕V):L:=
 (∏t∈(univ.filter (· < j)).erase k,qa L QE QV (f t) (g t))* (∏t∈(univ.filter (j< ·)).erase k, qa L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))
private lemma zq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) {r:ℕ} {j k:Fin r} (hkj:k≠j)
   (f g:Fin r→ E⊕V):
   (∏t∈univ.filter (· < j),qa L QE QV (f t) (g t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f t) (g t))= qa L (if k< j then QE else (1:Matrix E E L))
     (if k< j then QV else (1:Matrix V V L)) (f k) (g k)* qI L QE QV j k f g:=by
 dsimp [qI]
 rcases lt_or_gt_of_ne hkj with hlt| hgt
 · simp only [hlt,↓reduceIte]
   have hmem:k∈univ.filter (· < j):=mem_filter.mpr ⟨mem_univ k,hlt⟩
   have hnot:k∉univ.filter (j< ·):=by
     intro h;exact lt_asymm hlt (mem_filter.mp h).2
   rw [←mul_prod_erase _ _ hmem,erase_eq_of_notMem hnot,mul_assoc]
 · simp only [not_lt_of_gt hgt,↓reduceIte]
   have hmem:k∈univ.filter (j< ·):=mem_filter.mpr ⟨mem_univ k,hgt⟩
   have hnot:k∉univ.filter (· < j):=by
     intro h;exact lt_asymm hgt (mem_filter.mp h).2
   rw [←mul_prod_erase _ _ hmem,erase_eq_of_notMem hnot];ring
private lemma sum_tidx_inr_sum_E {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (j:Fin r) (F:TIdx E V r (i+1)→ V→ L):
   (∑g:TIdx E V r i, match hg:g.1 j with
     | Sum.inl _=>(0:L)
     | Sum.inr v=>∑e:E,F (qb g j (by rw [hg];simp) e) v)= ∑g':TIdx E V r (i+1), match g'.1 j with
     | Sum.inr _=>(0:L)
     | Sum.inl _=>∑v:V,F g' v:=by
 have hLHS:
     (∑g:TIdx E V r i, match hg:g.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v=>∑e:E,F (qb g j (by rw [hg];simp) e) v)= ∑p∈(univ:Finset (TIdx E V r i×E)).filter (fun p=>¬(p.1.1 j).isLeft), match hp:p.1.1 j with
       | Sum.inl _=>0
       | Sum.inr v=>F (qb p.1 j (by rw [hp];simp) p.2) v:=by
   rw [sum_filter,Fintype.sum_prod_type]
   refine sum_congr rfl fun g _=>?_
   split
   · rename_i e hg;simp [hg]
   · rename_i v hg
     refine sum_congr rfl fun e _=>?_
     rw [if_pos (by simp [hg])]
     split
     · rename_i _ h';rw [hg] at h';cases h'
     · rename_i v' h';rw [hg] at h';injection h' with h';subst h';rfl
 have hRHS:
     (∑g':TIdx E V r (i+1), match g'.1 j with
       | Sum.inr _=>(0:L)
       | Sum.inl _=>∑v:V,F g' v)= ∑q∈(univ:Finset (TIdx E V r (i+1)×V)).filter (fun q=>(q.1.1 j).isLeft), F q.1 q.2:=by
   rw [sum_filter,Fintype.sum_prod_type]
   refine sum_congr rfl fun g' _=>?_
   cases hg':g'.1 j with
   | inr v=>simp [hg']
   | inl e=>simp [hg']
 rw [hLHS,hRHS]
 refine sum_bij
   (fun p hp=>
     let hR:¬(p.1.1 j).isLeft:=(mem_filter.mp hp).2
     (qb p.1 j hR p.2, match hp':p.1.1 j with
       | Sum.inr v=>v
       | Sum.inl _=>(hR (by rw [hp'];simp)).elim))
   (fun p hp=>mem_filter.mpr ⟨mem_univ _,by simp [qb]⟩)
   (fun p₁ hp₁ p₂ hp₂ heq=>by
     have hR₁:¬(p₁.1.1 j).isLeft:=(mem_filter.mp hp₁).2
     have hR₂:¬(p₂.1.1 j).isLeft:=(mem_filter.mp hp₂).2
     have h1:qb p₁.1 j hR₁ p₁.2=qb p₂.1 j hR₂ p₂.2:=congrArg Prod.fst heq
     have h2:=congrArg Prod.snd heq
     have he:p₁.2=p₂.2:=by
       have hj:=congrFun (congrArg Subtype.val h1) j
       simp only [qb,Function.update_self,Sum.inl.injEq] at hj
       exact hj
     apply Prod.ext _ he
     apply Subtype.ext;funext t
     by_cases htj:t=j
     · subst htj
       cases hp₁':p₁.1.1 t with
       | inl _=>exact (hR₁ (by rw [hp₁'];simp)).elim
       | inr v₁=>
         cases hp₂':p₂.1.1 t with
         | inl _=>exact (hR₂ (by rw [hp₂'];simp)).elim
         | inr v₂=>
           have hv:v₁=v₂:=by
             have h2':(match hp':p₁.1.1 t with| Sum.inr v=>v| Sum.inl _=>_)= (match hp':p₂.1.1 t with| Sum.inr v=>v| Sum.inl _=>_):=h2
             have hl:(match hp':p₁.1.1 t with| Sum.inr v=>v| Sum.inl _=>(hR₁ (by rw [hp'];simp)).elim)=v₁:=by
               split
               · rename_i v h';rw [hp₁'] at h';injection h' with h';exact h'.symm
               · rename_i _ h';rw [hp₁'] at h';cases h'
             have hr:(match hp':p₂.1.1 t with| Sum.inr v=>v| Sum.inl _=>(hR₂ (by rw [hp'];simp)).elim)=v₂:=by
               split
               · rename_i v h';rw [hp₂'] at h';injection h' with h';exact h'.symm
               · rename_i _ h';rw [hp₂'] at h';cases h'
             rw [←hl,←hr];exact h2'
           rw [hv]
     · have ht:=congrFun (congrArg Subtype.val h1) t
       simp only [qb,Function.update_of_ne htj] at ht
       exact ht)
   (fun q hq=>by
     have hL:(q.1.1 j).isLeft:=(mem_filter.mp hq).2
     cases hqj:q.1.1 j with
     | inr _=>exact (by simp [hqj] at hL)
     | inl e₁=>
       let g₀:TIdx E V r i:=qq q.1 j hL q.2
       have hg₀j:g₀.1 j=Sum.inr q.2:=by simp [g₀,qq]
       refine ⟨(g₀,e₁),mem_filter.mpr ⟨mem_univ _,by simp [hg₀j]⟩,?_⟩
       apply Prod.ext
       · apply Subtype.ext;funext t
         by_cases htj:t=j
         · subst htj;simp [qb,hqj]
         · simp [qb,g₀,qq,htj]
       · split
         · rename_i v h';rw [hg₀j] at h';injection h' with h';exact h'.symm
         · rename_i _ h';rw [hg₀j] at h';cases h')
   (fun p hp=>by
     have hR:¬(p.1.1 j).isLeft:=(mem_filter.mp hp).2
     split
     · rename_i _ hm;exact (hR (by rw [hm];simp)).elim
     · rename_i v hm
       have hval:(match hp':p.1.1 j with| Sum.inr v'=>v'| Sum.inl _=>(hR (by rw [hp'];simp)).elim)=v:=by
         split
         · rename_i v' h';rw [hm] at h';injection h' with h';exact h'.symm
         · rename_i _ h';rw [hm] at h';cases h'
       dsimp only
       rw [hval])
private lemma slotD_slotH_same {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (j:Fin r) (u:TMod L E V r i):
   slotD L φ r i j (slotH L QE QV Hmat r i j u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>slotH L QE QV Hmat r i' j (slotD L φ r i' j u))= qB L QE QV r i j.1 u-qB L QE QV r i (j.1+1) u:=by
 have hHE':Hmat*φ=1-QE:=eq_sub_of_add_eq hH_E
 have hHV':φ*Hmat=1-QV:=eq_sub_of_add_eq hH_V
 funext f
 have hdiff_rhs:
     (qB L QE QV r i j.1 u-qB L QE QV r i (j.1+1) u) f= ∑g:TIdx E V r i, (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* qa L (1-QE) (1-QV) (f.1 j) (g.1 j)* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g:=by
   change (qB L QE QV r i j.1 u f)-(qB L QE QV r i (j.1+1) u f)=_
   simp only [qB,LinearMap.coe_mk,AddHom.coe_mk,←sum_sub_distrib]
   refine sum_congr rfl fun g _=>?_
   have hsplit:∀(P:Fin r→ L), (∏t:Fin r,P t)= (∏t∈univ.filter (· < j),P t)*P j* (∏t∈univ.filter (j< ·),P t):=by
     intro P
     rw [←mul_prod_erase _ _ (mem_univ j)]
     have hdisj:Disjoint (univ.filter (· < j)) (univ.filter (j< ·)):=by
       rw [disjoint_left];intro t ht1 ht2
       exact lt_asymm (mem_filter.mp ht1).2 (mem_filter.mp ht2).2
     have hunion:univ.erase j= (univ.filter (· < j))∪(univ.filter (j< ·)):=by
       ext t;simp only [mem_erase,mem_univ,and_true,mem_union, mem_filter,true_and]
       exact ⟨lt_or_gt_of_ne,fun h=>h.elim ne_of_lt ne_of_gt⟩
     rw [hunion,prod_union hdisj];ring
   rw [hsplit,hsplit]
   have hlt1:(∏t∈univ.filter (· < j), if t.1< j.1 then qa L QE QV (f.1 t) (g.1 t)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))= ∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t):=
     prod_congr rfl fun t ht=>if_pos (mem_filter.mp ht).2
   have hlt2:(∏t∈univ.filter (· < j), if t.1< j.1+1 then qa L QE QV (f.1 t) (g.1 t)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))= ∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t):=
     prod_congr rfl fun t ht=>if_pos (Nat.lt_succ_of_lt (mem_filter.mp ht).2)
   have hgt1:(∏t∈univ.filter (j< ·), if t.1< j.1 then qa L QE QV (f.1 t) (g.1 t)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))= ∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
     prod_congr rfl fun t ht=>if_neg (not_lt_of_gt (mem_filter.mp ht).2)
   have hgt2:(∏t∈univ.filter (j< ·), if t.1< j.1+1 then qa L QE QV (f.1 t) (g.1 t)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))= ∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
     prod_congr rfl fun t ht=>if_neg (by
       have hlt:j.1< t.1:=(mem_filter.mp ht).2;omega)
   have hmid1:(if j.1< j.1 then qa L QE QV (f.1 j) (g.1 j)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j))= qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j):=
     if_neg (lt_irrefl _)
   have hmid2:(if j.1< j.1+1 then qa L QE QV (f.1 j) (g.1 j)
       else qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j))= qa L QE QV (f.1 j) (g.1 j):=
     if_pos (Nat.lt_succ_self _)
   have hpw_sub:qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 j) (g.1 j)- qa L QE QV (f.1 j) (g.1 j)= qa L (1-QE) (1-QV) (f.1 j) (g.1 j):=by
     cases f.1 j<;>cases g.1 j
     · rfl
     · simp [qa]
     · simp [qa]
     · rfl
   rw [hlt1,hlt2,hgt1,hgt2,hmid1,hmid2,←hpw_sub]
   ring
 rw [hdiff_rhs]
 simp only [Pi.add_apply]
 cases hfj:f.1 j with
 | inr v=>
   suffices h1main:slotD L φ r i j (slotH L QE QV Hmat r i j u) f= ∑g:TIdx E V r i, (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* qa L (1-QE) (1-QV) (Sum.inr v) (g.1 j)* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g by
     cases i with
     | zero=>simpa using h1main
     | succ i'=>
       dsimp only
       have hz:slotH L QE QV Hmat r i' j (slotD L φ r i' j u) f=0:=by
         change (match hf':f.1 j with| Sum.inr _=>(0:L)| Sum.inl _=>_)=0
         split
         · rfl
         · rename_i _ h';rw [hfj] at h';cases h'
       rw [hz,add_zero];exact h1main
   have h1:slotD L φ r i j (slotH L QE QV Hmat r i j u) f= ((-1:L)^qd (leftPos f.1) j)* ∑e:E,φ v e*(slotH L QE QV Hmat r i j u) (qb f j (by simp [hfj]) e):=by
     change (match hf':f.1 j with| Sum.inl _=>(0:L)| Sum.inr _=>_)=_
     split
     · rename_i _ h';rw [hfj] at h';cases h'
     · rename_i v' h';rw [hfj] at h';injection h' with h';subst h';rfl
   rw [h1]
   have hterm:∀e:E, (slotH L QE QV Hmat r i j u) (qb f j (by simp [hfj]) e)= ((-1:L)^qd (leftPos f.1) j)* ∑g:TIdx E V r i, match g.1 j with
           | Sum.inl _=>0
           | Sum.inr vg=>
             (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e vg* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g:=by
     intro e
     have hupdj:(qb f j (by simp [hfj]) e).1 j=Sum.inl e:=by simp [qb]
     change (match hf':(qb f j (by simp [hfj]) e).1 j with
       | Sum.inr _=>(0:L)| Sum.inl _=>_)=_
     split
     · rename_i _ h';rw [hupdj] at h';cases h'
     · rename_i e' h'
       rw [hupdj] at h';injection h' with h';subst h'
       rw [zb,leftRank_insert_of_le (leftPos f.1) (le_refl j)]
       refine congrArg _ (sum_congr rfl fun g _=>?_)
       cases g.1 j with
       | inl _=>rfl
       | inr vg=>
         have hp1:(∏t∈univ.filter (· < j), qa L QE QV ((qb f j (by simp [hfj]) e).1 t) (g.1 t))= ∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t):=
           prod_congr rfl fun t ht=>by
             simp [qb,ne_of_lt (mem_filter.mp ht).2]
         have hp2:(∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((qb f j (by simp [hfj]) e).1 t) (g.1 t))= ∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
           prod_congr rfl fun t ht=>by
             simp [qb,ne_of_gt (mem_filter.mp ht).2]
         rw [hp1,hp2]
   simp_rw [hterm]
   have hsign_sq:((-1:L)^qd (leftPos f.1) j)*((-1:L)^qd (leftPos f.1) j)=1:=by
     rw [←mul_pow];norm_num
   trans (∑e:E,∑g:TIdx E V r i, match g.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr vg=>
         (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (φ v e*Hmat e vg)* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g)
   · rw [mul_sum]
     refine sum_congr rfl fun e _=>?_
     have hmove:((-1:L)^qd (leftPos f.1) j)* (φ v e*(((-1:L)^qd (leftPos f.1) j)* ∑g:TIdx E V r i,match g.1 j with
             | Sum.inl _=>0
             | Sum.inr vg=>
               (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e vg* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g))= φ v e*∑g:TIdx E V r i,match g.1 j with
           | Sum.inl _=>0
           | Sum.inr vg=>
             (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e vg* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))*u g:=by
       rw [mul_left_comm (φ v e),←mul_assoc,hsign_sq,one_mul]
     rw [hmove,mul_sum]
     refine sum_congr rfl fun g _=>?_
     cases g.1 j with
     | inl _=>exact mul_zero _
     | inr vg=>ring
   · rw [sum_comm]
     refine sum_congr rfl fun g _=>?_
     cases hgj:g.1 j with
     | inl _=>simp [qa]
     | inr vg=>
       have hpw:qa L (1-QE) (1-QV) (Sum.inr v) (Sum.inr vg)=(1-QV) v vg:=rfl
       rw [hpw]
       have hmat:(∑e:E,φ v e*Hmat e vg)=(1-QV) v vg:=by
         rw [←hHV'];rfl
       rw [←hmat]
       simp only [mul_sum,sum_mul]
 | inl e=>
   have h1:slotD L φ r i j (slotH L QE QV Hmat r i j u) f=0:=by
     change (match hf':f.1 j with| Sum.inl _=>(0:L)| Sum.inr _=>_)=0
     split
     · rfl
     · rename_i _ h';rw [hfj] at h';cases h'
   rw [h1,zero_add]
   cases i with
   | zero=>
     have hjmem:j∈leftPos f.1:=by simp [leftPos,hfj]
     have hpos:0<(leftPos f.1).card:=card_pos.mpr ⟨j,hjmem⟩
     have h0:=f.2;omega
   | succ i'=>
     change (slotH L QE QV Hmat r i' j (slotD L φ r i' j u) f)=_
     have hslotH:slotH L QE QV Hmat r i' j (slotD L φ r i' j u) f= ((-1:L)^qd (leftPos f.1) j)* ∑g:TIdx E V r i', match hg:g.1 j with
             | Sum.inl _=>0
             | Sum.inr v=>
               (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e v* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* (((-1:L)^qd (leftPos g.1) j)* ∑e':E,φ v e'*u (qb g j (by rw [hg];simp) e')):=by
       change (match hf':f.1 j with| Sum.inr _=>(0:L)| Sum.inl _=>_)=_
       split
       · rename_i _ h';rw [hfj] at h';cases h'
       · rename_i e₀ h'
         rw [hfj] at h';injection h' with h';subst h'
         refine congrArg _ (sum_congr rfl fun g _=>?_)
         split
         · rfl
         · rename_i v hg
           congr 1
           change (match hg':g.1 j with| Sum.inl _=>(0:L)| Sum.inr _=>_)=_
           split
           · rename_i _ h'';rw [hg] at h'';cases h''
           · rename_i v' h'';rw [hg] at h'';injection h'' with h'';subst h'';rfl
     rw [hslotH,mul_sum]
     let F:TIdx E V r (i'+1)→ V→ L:=fun g' v=>
       match g'.1 j with
       | Sum.inr _=>0
       | Sum.inl e'=>
         (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g'.1 t))* (Hmat e v*φ v e')* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g'.1 t))*u g'
     have hrew:(∑g:TIdx E V r i', ((-1:L)^qd (leftPos f.1) j)* match hg:g.1 j with
           | Sum.inl _=>0
           | Sum.inr v=>
             (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e v* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* (((-1:L)^qd (leftPos g.1) j)* ∑e':E,φ v e'*u (qb g j (by rw [hg];simp) e')))= ∑g:TIdx E V r i', match hg:g.1 j with
         | Sum.inl _=>0
         | Sum.inr v=>∑e':E,F (qb g j (by rw [hg];simp) e') v:=by
       refine sum_congr rfl fun g _=>?_
       split
       · exact mul_zero _
       · rename_i v hg
         have hsign_cancel:
             ((-1:L)^qd (leftPos f.1) j)* ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd (leftPos g.1) j)= (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)):=by
           by_cases h0:(∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))=0
           · rw [h0];ring
           · have hlp:=zh L QE QV j f.1 g.1 (by simp [hg]) h0
             have hrk:qd (leftPos g.1) j=qd (leftPos f.1) j:=by
               rw [hlp,leftRank_erase_of_le (leftPos f.1) (le_refl j)]
             rw [hrk]
             have hsq:((-1:L)^qd (leftPos f.1) j)* ((-1:L)^qd (leftPos f.1) j)=1:=by
               rw [←mul_pow];norm_num
             calc ((-1:L)^qd (leftPos f.1) j)* ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd (leftPos f.1) j)
                 =(((-1:L)^qd (leftPos f.1) j)* ((-1:L)^qd (leftPos f.1) j))* ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))):=by ring
               _=1*((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))):=by rw [hsq]
               _=_:=one_mul _
         have hpull:((-1:L)^qd (leftPos f.1) j)* ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e v* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* (((-1:L)^qd (leftPos g.1) j)* ∑e':E,φ v e'*u (qb g j (by rw [hg];simp) e')))= ∑e':E, (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (Hmat e v*φ v e')* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* u (qb g j (by rw [hg];simp) e'):=by
           calc _=(((-1:L)^qd (leftPos f.1) j)* ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd (leftPos g.1) j))* (Hmat e v*∑e':E,φ v e'*u (qb g j (by rw [hg];simp) e')):=by ring
             _=((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* (Hmat e v*∑e':E,φ v e'*u (qb g j (by rw [hg];simp) e')):=by
                   rw [hsign_cancel]
             _=_:=by
               simp only [mul_sum]
               refine sum_congr rfl fun e' _=>by ring
         rw [hpull]
         refine sum_congr rfl fun e' _=>?_
         dsimp [F]
         have hupdj:(qb g j (by rw [hg];simp) e').1 j=Sum.inl e':=by simp [qb]
         rw [hupdj]
         have hp1:(∏t∈univ.filter (· < j), qa L QE QV (f.1 t) ((qb g j (by rw [hg];simp) e').1 t))= ∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t):=
           prod_congr rfl fun t ht=>by
             simp [qb,ne_of_lt (mem_filter.mp ht).2]
         have hp2:(∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) ((qb g j (by rw [hg];simp) e').1 t))= ∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t):=
           prod_congr rfl fun t ht=>by
             simp [qb,ne_of_gt (mem_filter.mp ht).2]
         rw [hp1,hp2]
     rw [hrew,sum_tidx_inr_sum_E L j F]
     refine sum_congr rfl fun g' _=>?_
     cases hg':g'.1 j with
     | inr _=>simp [qa]
     | inl e'=>
       dsimp only [F]
       rw [hg']
       have hpw:qa L (1-QE) (1-QV) (Sum.inl e) (Sum.inl e')=(1-QE) e e':=rfl
       rw [hpw]
       have hmat:(∑v:V,Hmat e v*φ v e')=(1-QE) e e':=by
         rw [←hHE'];rfl
       rw [←hmat]
       simp only [mul_sum,sum_mul]
private lemma slotD_slotH_ne {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (r i:ℕ) {j k:Fin r} (hkj:k≠j) (u:TMod L E V r i):
   slotD L φ r i k (slotH L QE QV Hmat r i j u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>slotH L QE QV Hmat r i' j (slotD L φ r i' k u))=0:=by
 let ME:Matrix E E L:=if k< j then QE else 1
 let MV:Matrix V V L:=if k< j then QV else 1
 have hMcomm:φ*ME=MV*φ:=by
   dsimp [ME,MV];split_ifs<;>simp [hQcomm]
 funext f
 simp only [Pi.add_apply,Pi.zero_apply]
 cases hfj:f.1 j with
 | inr vj=>
   have h1:slotD L φ r i k (slotH L QE QV Hmat r i j u) f=0:=by
     change (match hf':f.1 k with| Sum.inl _=>(0:L)| Sum.inr _=>_)=0
     split
     · rfl
     · rename_i vk hfk
       have hsum0:(∑ek:E,φ vk ek* (slotH L QE QV Hmat r i j u) (qb f k (by rw [hfk];simp) ek))=0:=by
         refine sum_eq_zero fun ek _=>?_
         have hupdj:(qb f k (by rw [hfk];simp) ek).1 j=Sum.inr vj:=by
           simp [qb,hkj.symm,hfj]
         have hsh0:(slotH L QE QV Hmat r i j u) (qb f k (by rw [hfk];simp) ek)=0:=by
           change (match hf':(qb f k (by rw [hfk];simp) ek).1 j with
             | Sum.inr _=>(0:L)| Sum.inl _=>_)=0
           split
           · rfl
           · rename_i _ h';rw [hupdj] at h';cases h'
         rw [hsh0,mul_zero]
       rw [hsum0,mul_zero]
   rw [h1,zero_add]
   cases i with
   | zero=>rfl
   | succ i'=>
     change (match hf':f.1 j with| Sum.inr _=>(0:L)| Sum.inl _=>_)=0
     split
     · rfl
     · rename_i _ h';rw [hfj] at h';cases h'
 | inl ej=>
   cases i with
   | zero=>
     have hjmem:j∈leftPos f.1:=by simp [leftPos,hfj]
     have hpos:0<(leftPos f.1).card:=card_pos.mpr ⟨j,hjmem⟩
     have h0:=f.2;omega
   | succ i'=>
     dsimp only
     cases hfk:f.1 k with
     | inl ek=>
       have h1:slotD L φ r (i'+1) k (slotH L QE QV Hmat r (i'+1) j u) f=0:=by
         change (match hf':f.1 k with| Sum.inl _=>(0:L)| Sum.inr _=>_)=0
         split
         · rfl
         · rename_i _ h';rw [hfk] at h';cases h'
       have h2:slotH L QE QV Hmat r i' j (slotD L φ r i' k u) f=0:=by
         change (match hf':f.1 j with| Sum.inr _=>(0:L)| Sum.inl _=>_)=0
         split
         · rfl
         · rename_i e' h'
           have hsum0:(∑g:TIdx E V r i', match hg:g.1 j with
               | Sum.inl _=>(0:L)
               | Sum.inr v=>
                 (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat e' v* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* (slotD L φ r i' k u) g)=0:=by
             refine sum_eq_zero fun g _=>?_
             split
             · rfl
             · rename_i v hgj
               cases hgk:g.1 k with
               | inl _=>
                 have hsd0:(slotD L φ r i' k u) g=0:=by
                   change (match hg':g.1 k with| Sum.inl _=>(0:L)| Sum.inr _=>_)=0
                   split
                   · rfl
                   · rename_i _ h'';rw [hgk] at h'';cases h''
                 rw [hsd0,mul_zero]
               | inr _=>
                 have hp0:(∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))=0:=by
                   rw [zq L QE QV hkj f.1 g.1,hfk,hgk]
                   simp [qa]
                 calc _=((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* (Hmat e' v*(slotD L φ r i' k u) g):=by ring
                   _=0*_:=by rw [hp0]
                   _=0:=zero_mul _
           rw [hsum0,mul_zero]
       rw [h1,h2,add_zero]
     | inr vk=>
       let S:L:=
         ∑g:TIdx E V r (i'+1), match g.1 j,g.1 k with
           | Sum.inr vj,Sum.inl ek'=>
             (φ*ME) vk ek'*qI L QE QV j k f.1 g.1*Hmat ej vj*u g
           | _,_=>0
       have h1:slotD L φ r (i'+1) k (slotH L QE QV Hmat r (i'+1) j u) f= (((-1:L)^qd (leftPos f.1) k)* ((-1:L)^qd (insert k (leftPos f.1)) j))*S:=by
         have hsd:slotD L φ r (i'+1) k (slotH L QE QV Hmat r (i'+1) j u) f= ((-1:L)^qd (leftPos f.1) k)* ∑ek:E,φ vk ek* (slotH L QE QV Hmat r (i'+1) j u) (qb f k (by simp [hfk]) ek):=by
           change (match hf':f.1 k with| Sum.inl _=>(0:L)| Sum.inr _=>_)=_
           split
           · rename_i _ h';rw [hfk] at h';cases h'
           · rename_i v' h';rw [hfk] at h';injection h' with h';subst h';rfl
         rw [hsd]
         have hsh:∀ek:E, (slotH L QE QV Hmat r (i'+1) j u) (qb f k (by simp [hfk]) ek)= ((-1:L)^qd (insert k (leftPos f.1)) j)* ∑g:TIdx E V r (i'+1), match g.1 j,g.1 k with
                 | Sum.inr vj,Sum.inl ek'=>
                   ME ek ek'*qI L QE QV j k f.1 g.1*Hmat ej vj*u g
                 | _,_=>0:=by
           intro ek
           have hupdj:(qb f k (by simp [hfk]) ek).1 j=Sum.inl ej:=by
             simp [qb,hkj.symm,hfj]
           change (match hf':(qb f k (by simp [hfk]) ek).1 j with
             | Sum.inr _=>(0:L)| Sum.inl _=>_)=_
           split
           · rename_i _ h';rw [hupdj] at h';cases h'
           · rename_i e' h'
             rw [hupdj] at h';injection h' with h';subst h'
             rw [zb]
             refine congrArg _ (sum_congr rfl fun g _=>?_)
             cases hgj:g.1 j with
             | inl _=>rfl
             | inr vj=>
               have hpe:qI L QE QV j k (qb f k (by simp [hfk]) ek).1 g.1= qI L QE QV j k f.1 g.1:=by
                 dsimp [qI]
                 congr 1
                 · exact prod_congr rfl fun t ht=>by
                     simp [qb,ne_of_mem_erase ht]
                 · exact prod_congr rfl fun t ht=>by
                     simp [qb,ne_of_mem_erase ht]
               have hupdk:(qb f k (by simp [hfk]) ek).1 k=Sum.inl ek:=by
                 simp [qb]
               have hprod:=zq L QE QV hkj
                 (qb f k (by simp [hfk]) ek).1 g.1
               rw [hupdk,hpe] at hprod
               cases hgk:g.1 k with
               | inr _=>
                 have hp0:(∏t∈univ.filter (· < j), qa L QE QV ((qb f k (by simp [hfk]) ek).1 t) (g.1 t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((qb f k (by simp [hfk]) ek).1 t) (g.1 t))=0:=by
                   rw [hprod,hgk];simp [qa]
                 calc _=((∏t∈univ.filter (· < j), qa L QE QV ((qb f k (by simp [hfk]) ek).1 t) (g.1 t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((qb f k (by simp [hfk]) ek).1 t) (g.1 t)))* (Hmat ej vj*u g):=by ring
                   _=0*_:=by rw [hp0]
                   _=0:=zero_mul _
               | inl ek'=>
                 have hpw:qa L (if k< j then QE else (1:Matrix E E L))
                     (if k< j then QV else (1:Matrix V V L))
                     (Sum.inl ek) (Sum.inl ek')=ME ek ek':=by
                   dsimp [ME,qa];by_cases hlt:k< j<;>simp [hlt]
                 calc _=((∏t∈univ.filter (· < j), qa L QE QV ((qb f k (by simp [hfk]) ek).1 t) (g.1 t))* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((qb f k (by simp [hfk]) ek).1 t) (g.1 t)))* (Hmat ej vj*u g):=by ring
                   _=(ME ek ek'*qI L QE QV j k f.1 g.1)*(Hmat ej vj*u g):=by
                     rw [hprod,hgk,hpw]
                   _=_:=by ring
         simp_rw [hsh]
         have hpull:((-1:L)^qd (leftPos f.1) k)* (∑ek:E,φ vk ek*(((-1:L)^qd (insert k (leftPos f.1)) j)* ∑g:TIdx E V r (i'+1),match g.1 j,g.1 k with
                 | Sum.inr vj,Sum.inl ek'=>
                   ME ek ek'*qI L QE QV j k f.1 g.1*Hmat ej vj*u g
                 | _,_=>0))= (((-1:L)^qd (leftPos f.1) k)* ((-1:L)^qd (insert k (leftPos f.1)) j))* (∑ek:E,∑g:TIdx E V r (i'+1),match g.1 j,g.1 k with
               | Sum.inr vj,Sum.inl ek'=>
                 (φ vk ek*ME ek ek')*qI L QE QV j k f.1 g.1*Hmat ej vj*u g
               | _,_=>0):=by
           rw [mul_assoc];congr 1
           rw [mul_sum]
           refine sum_congr rfl fun ek _=>?_
           rw [←mul_assoc,mul_comm (φ vk ek),mul_assoc]
           congr 1
           rw [mul_sum]
           refine sum_congr rfl fun g _=>?_
           cases g.1 j with
           | inl _=>exact mul_zero _
           | inr vj=>
             cases g.1 k with
             | inr _=>exact mul_zero _
             | inl ek'=>ring
         rw [hpull]
         congr 1
         rw [sum_comm]
         refine sum_congr rfl fun g _=>?_
         cases g.1 j with
         | inl _=>simp
         | inr vj=>
           cases g.1 k with
           | inr _=>simp
           | inl ek'=>
             change (∑ek:E,(φ vk ek*ME ek ek')*qI L QE QV j k f.1 g.1*Hmat ej vj*u g)= (∑ek:E,φ vk ek*ME ek ek')*qI L QE QV j k f.1 g.1*Hmat ej vj*u g
             simp only [sum_mul]
       have h2:slotH L QE QV Hmat r i' j (slotD L φ r i' k u) f= (((-1:L)^qd (leftPos f.1) j)* ((-1:L)^qd ((leftPos f.1).erase j) k))*S:=by
         have hsh:slotH L QE QV Hmat r i' j (slotD L φ r i' k u) f= ((-1:L)^qd (leftPos f.1) j)* ∑g:TIdx E V r i', match hgj:g.1 j with
                 | Sum.inl _=>0
                 | Sum.inr vj=>
                   (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* (slotD L φ r i' k u) g:=by
           change (match hf':f.1 j with| Sum.inr _=>(0:L)| Sum.inl _=>_)=_
           split
           · rename_i _ h';rw [hfj] at h';cases h'
           · rename_i e' h';rw [hfj] at h';injection h' with h';subst h';rfl
         rw [hsh,mul_assoc]
         congr 1
         let F:TIdx E V r (i'+1)→ V→ L:=fun g' vk'=>
           match g'.1 j,g'.1 k with
           | Sum.inr vj,Sum.inl ek'=>
             (MV vk vk'*φ vk' ek')*qI L QE QV j k f.1 g'.1*Hmat ej vj*u g'
           | _,_=>0
         have hrew:(∑g:TIdx E V r i', match hgj:g.1 j with
             | Sum.inl _=>(0:L)
             | Sum.inr vj=>
               (∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))* (slotD L φ r i' k u) g)= ((-1:L)^qd ((leftPos f.1).erase j) k)* ∑g:TIdx E V r i', match hgk:g.1 k with
               | Sum.inl _=>0
               | Sum.inr vk'=>∑ek':E,F (qb g k (by rw [hgk];simp) ek') vk':=by
           rw [mul_sum]
           refine sum_congr rfl fun g _=>?_
           split
           · rename_i e_j hgj
             split
             · exact (mul_zero _).symm
             · rename_i vk' hgk
               have hs0:(∑ek':E,F (qb g k (by rw [hgk];simp) ek') vk')=0:=by
                 refine sum_eq_zero fun ek' _=>?_
                 have hupdj:(qb g k (by rw [hgk];simp) ek').1 j=Sum.inl e_j:=by
                   simp [qb,hkj.symm,hgj]
                 dsimp [F];rw [hupdj]
               rw [hs0,mul_zero]
           · rename_i vj hgj
             have hsd:(slotD L φ r i' k u) g= match hgk:g.1 k with
                 | Sum.inl _=>0
                 | Sum.inr vk'=>
                   ((-1:L)^qd (leftPos g.1) k)* ∑ek':E,φ vk' ek'*u (qb g k (by rw [hgk];simp) ek'):=rfl
             rw [hsd]
             split
             · rw [mul_zero,mul_zero]
             · rename_i vk' hgk
               have hprod_sign:
                   ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd (leftPos g.1) k)= ((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd ((leftPos f.1).erase j) k):=by
                 by_cases h0:(∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t))=0
                 · rw [h0];ring
                 · rw [zh L QE QV j f.1 g.1 (by simp [hgj]) h0]
               have hsplit:=zq L QE QV hkj f.1 g.1
               rw [hfk,hgk] at hsplit
               have hpw:qa L (if k< j then QE else (1:Matrix E E L))
                   (if k< j then QV else (1:Matrix V V L))
                   (Sum.inr vk) (Sum.inr vk')=MV vk vk':=by
                 dsimp [MV,qa];by_cases hlt:k< j<;>simp [hlt]
               rw [hpw] at hsplit
               calc _=(((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd (leftPos g.1) k))* (Hmat ej vj*∑ek':E,φ vk' ek'*u (qb g k (by rw [hgk];simp) ek')):=by ring
                 _=(((∏t∈univ.filter (· < j),qa L QE QV (f.1 t) (g.1 t))* (∏t∈univ.filter (j< ·),qa L (1:Matrix E E L) (1:Matrix V V L) (f.1 t) (g.1 t)))* ((-1:L)^qd ((leftPos f.1).erase j) k))* (Hmat ej vj*∑ek':E,φ vk' ek'*u (qb g k (by rw [hgk];simp) ek')):=by
                       rw [hprod_sign]
                 _=((-1:L)^qd ((leftPos f.1).erase j) k)* ∑ek':E,(MV vk vk'*φ vk' ek')*qI L QE QV j k f.1 g.1* Hmat ej vj*u (qb g k (by rw [hgk];simp) ek'):=by
                       rw [hsplit]
                       simp only [mul_sum]
                       refine sum_congr rfl fun ek' _=>by ring
                 _=((-1:L)^qd ((leftPos f.1).erase j) k)* ∑ek':E,F (qb g k (by rw [hgk];simp) ek') vk':=by
                       congr 1
                       refine sum_congr rfl fun ek' _=>?_
                       dsimp [F]
                       have hupdj:(qb g k (by rw [hgk];simp) ek').1 j=Sum.inr vj:=by
                        simp [qb,hkj.symm,hgj]
                       have hupdk:(qb g k (by rw [hgk];simp) ek').1 k=Sum.inl ek':=by
                        simp [qb]
                       have hpe:qI L QE QV j k f.1 (qb g k (by rw [hgk];simp) ek').1= qI L QE QV j k f.1 g.1:=by
                        dsimp [qI]
                        congr 1
                        · exact prod_congr rfl fun t ht=>by
                           simp [qb,ne_of_mem_erase ht]
                        · exact prod_congr rfl fun t ht=>by
                           simp [qb,ne_of_mem_erase ht]
                       rw [hupdj,hupdk,hpe]
         rw [hrew,sum_tidx_inr_sum_E L k F]
         congr 1
         refine sum_congr rfl fun g' _=>?_
         cases hg'j:g'.1 j with
         | inl _=>
           cases hg'k:g'.1 k with
           | inr _=>rfl
           | inl _=>simp [F,hg'j]
         | inr vj=>
           cases hg'k:g'.1 k with
           | inr _=>rfl
           | inl ek'=>
             simp only [F,hg'j,hg'k]
             have hmat:(∑vk':V,MV vk vk'*φ vk' ek')=(φ*ME) vk ek':=by
               rw [hMcomm];rfl
             rw [←hmat]
             simp only [sum_mul]
       rw [h1,h2,←add_mul]
       have hjmem:j∈leftPos f.1:=by simp [leftPos,hfj]
       have hknot:k∉leftPos f.1:=by simp [leftPos,hfk]
       rw [neg_one_pow_sign_anti L (leftPos f.1) hjmem hknot hkj,zero_mul]
lemma zz {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (j:Fin r) (u:TMod L E V r i):
   diffT L φ r i (slotH L QE QV Hmat r i j u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>slotH L QE QV Hmat r i' j (diffT L φ r i' u))= qB L QE QV r i j.1 u-qB L QE QV r i (j.1+1) u:=by
 cases i with
 | zero=>
   rw [diffT_eq_sum_slotD L φ,←add_sum_erase _ _ (mem_univ j),add_zero]
   have hrest:(∑k∈univ.erase j,slotD L φ r 0 k (slotH L QE QV Hmat r 0 j u))=0:=
     sum_eq_zero fun k hk=>by
       simpa using slotD_slotH_ne L φ QE QV Hmat hQcomm r 0 (ne_of_mem_erase hk) u
   rw [hrest,add_zero]
   simpa using slotD_slotH_same L φ QE QV Hmat hH_E hH_V r 0 j u
 | succ i'=>
   dsimp only
   rw [diffT_eq_sum_slotD L φ,diffT_eq_sum_slotD L φ,map_sum,←sum_add_distrib, ←add_sum_erase _ _ (mem_univ j)]
   have hrest:(∑k∈univ.erase j, (slotD L φ r (i'+1) k (slotH L QE QV Hmat r (i'+1) j u)+ slotH L QE QV Hmat r i' j (slotD L φ r i' k u)))=0:=
     sum_eq_zero fun k hk=>
       slotD_slotH_ne L φ QE QV Hmat hQcomm r (i'+1) (ne_of_mem_erase hk) u
   rw [hrest,add_zero]
   exact slotD_slotH_same L φ QE QV Hmat hH_E hH_V r (i'+1) j u
theorem homotopyT_eq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (u:TMod L E V r i):
   diffT L φ r i (homotopyT L QE QV Hmat r i u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>homotopyT L QE QV Hmat r i' (diffT L φ r i' u))= u-mapT L QE QV r i u:=by
 have hsum:
     diffT L φ r i (homotopyT L QE QV Hmat r i u)+ (match i,u with
        | 0,_=>0
        | i'+1,u=>homotopyT L QE QV Hmat r i' (diffT L φ r i' u))= ∑j:Fin r,(qB L QE QV r i j.1 u-qB L QE QV r i (j.1+1) u):=by
   rw [zr,map_sum]
   cases i with
   | zero=>
     simp only [add_zero]
     refine sum_congr rfl fun j _=>?_
     simpa using zz L φ QE QV Hmat hQcomm hH_E hH_V r 0 j u
   | succ i'=>
     dsimp only
     rw [zr,←sum_add_distrib]
     refine sum_congr rfl fun j _=>
       zz L φ QE QV Hmat hQcomm hH_E hH_V r (i'+1) j u
 rw [hsum,Fin.sum_univ_eq_sum_range (fun k=>qB L QE QV r i k u-qB L QE QV r i (k+1) u) r]
 have htele:∀n:ℕ, (∑k∈range n,(qB L QE QV r i k u-qB L QE QV r i (k+1) u))= qB L QE QV r i 0 u-qB L QE QV r i n u:=by
   intro n
   induction n with
   | zero=>simp
   | succ n ih=>rw [sum_range_succ,ih];abel
 rw [htele r,partialMapT_zero,partialMapT_full]
noncomputable def homotopySym {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L) (r i:ℕ):
   SymMod L E V r i→ₗ[L] SymMod L E V r (i+1):=
 (reynoldsT L E V r (i+1)).comp ((homotopyT L QE QV Hmat r i).comp (SymMod L E V r i).subtype)
theorem homotopySym_eq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (hQcomm:φ*QE=QV*φ)
   (hH_E:Hmat*φ+QE=1) (hH_V:φ*Hmat+QV=1)
   (r i:ℕ) (u:SymMod L E V r i):
   diffSym L φ r i (homotopySym L QE QV Hmat r i u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>homotopySym L QE QV Hmat r i' (diffSym L φ r i' u))= u-mapSym L QE QV r i u:=by
 have h:=congrArg (reynoldsT L E V r i) (homotopyT_eq L φ QE QV Hmat hQcomm hH_E hH_V r i u.1)
 rw [map_add,map_sub,reynoldsT_incl] at h
 have hmap_rey:reynoldsT L E V r i (mapT L QE QV r i u.1)=mapSym L QE QV r i u:=
   reynoldsT_incl L (mapSym L QE QV r i u)
 rw [hmap_rey] at h
 rw [←reynoldsT_comm_diff L φ r i] at h
 cases i with
 | zero=>simpa [homotopySym] using h
 | succ i'=>simpa [homotopySym,diffSym] using h
end FunctorialityAndHomotopy
section ContractionAndSplitModel
variable (L:Type*) [CommRing L] [Algebra ℂ L]
def qe {E V:Type} {r i:ℕ} (g:TIdx E V r i) (v:V):TIdx E V (r+1) i:=
 ⟨Fin.snoc g.1 (Sum.inr v),by
   have hmap:leftPos (Fin.snoc g.1 (Sum.inr v))=(leftPos g.1).map Fin.castSuccEmb:=by
     ext j
     refine Fin.lastCases ?_ (fun t=>?_) j
     · simp [leftPos,Fin.snoc_last]
     · simp only [leftPos,mem_filter,mem_univ,true_and,Fin.snoc_castSucc, mem_map,Fin.castSuccEmb_apply]
       exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩;exact Fin.castSucc_inj.mp hst▸hs⟩
   rw [hmap,card_map,g.2]⟩
def contractT {E V:Type} [Fintype V] (θ:V→ L) (r i:ℕ):
   TMod L E V (r+1) i→ₗ[L] TMod L E V r i where
 toFun u g:=∑v:V,θ v*u (qe g v)
 map_add' _ _:=by funext g;simp [mul_add,sum_add_distrib]
 map_smul' c u:=by
   funext g;simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
   refine sum_congr rfl fun v _=>by ring
def qu {r:ℕ} (σ:Perm (Fin r)):Perm (Fin (r+1)) where
 toFun:=Fin.lastCases (Fin.last r) (fun t=>(σ t).castSucc)
 invFun:=Fin.lastCases (Fin.last r) (fun t=>(σ.symm t).castSucc)
 left_inv x:=Fin.lastCases (by simp) (fun t=>by simp) x
 right_inv x:=Fin.lastCases (by simp) (fun t=>by simp) x
lemma liftPermLast_inv {r:ℕ} (σ:Perm (Fin r)):
   (qu σ)⁻¹=qu σ⁻¹:=by
 apply Perm.ext;intro x
 apply (qu σ).injective
 rw [Perm.inv_def,apply_symm_apply]
 refine Fin.lastCases (by simp [qu]) (fun t=>by simp [qu]) x
lemma koszulSignSet_liftPermLast {r i:ℕ} (σ:Perm (Fin r)) (S:Finset (Fin r))
   (hS:S.card=i):
   qc (qu σ) (S.map Fin.castSuccEmb) (by rw [card_map,hS])= qc σ S hS:=by
 have hperm:ql (qu σ) (S.map Fin.castSuccEmb) (by rw [card_map,hS])= ql σ S hS:=by
   have hord:∀(T:Finset (Fin r)) (hT:T.card=i) (t:Fin i), (((T.map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,hT]) t).1)= ((T.orderIsoOfFin hT t).1).castSucc:=by
     intro T hT t
     let hT':(T.map Fin.castSuccEmb).card=i:=by rw [card_map,hT]
     let e1:Fin i↪o Fin (r+1):=
       {toFun:=fun k=>(((T.map Fin.castSuccEmb).orderIsoOfFin hT' k).1)
        inj':=fun a b h=>((T.map Fin.castSuccEmb).orderIsoOfFin hT').injective (Subtype.ext h)
        map_rel_iff':=fun {a b}=>((T.map Fin.castSuccEmb).orderIsoOfFin hT').le_iff_le}
     let e2:Fin i↪o Fin (r+1):=
       {toFun:=fun k=>((T.orderIsoOfFin hT k).1).castSucc
        inj':=fun a b h=>(T.orderIsoOfFin hT).injective (Subtype.ext (Fin.castSucc_inj.mp h))
        map_rel_iff':=fun {a b}=>by
           change ((T.orderIsoOfFin hT a).1).castSucc≤((T.orderIsoOfFin hT b).1).castSucc↔a≤ b
           rw [Fin.castSucc_le_castSucc_iff]
           exact (T.orderIsoOfFin hT).le_iff_le}
     have hr:Set.range e1=Set.range e2:=by
       ext x
       constructor
       · rintro ⟨k,rfl⟩
         have hx:=((T.map Fin.castSuccEmb).orderIsoOfFin hT' k).2
         rcases mem_map.mp hx with ⟨y,hy,hyx⟩
         refine ⟨(T.orderIsoOfFin hT).symm ⟨y,hy⟩,?_⟩
         have:((T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨y,hy⟩)).1)=y:=
           congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨y,hy⟩)
         change ((T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨y,hy⟩)).1).castSucc=_
         rw [this];exact hyx
       · rintro ⟨k,rfl⟩
         have hx:((T.orderIsoOfFin hT k).1).castSucc∈T.map Fin.castSuccEmb:=
           mem_map.mpr ⟨_,(T.orderIsoOfFin hT k).2,rfl⟩
         refine ⟨((T.map Fin.castSuccEmb).orderIsoOfFin hT').symm ⟨_,hx⟩,?_⟩
         exact congrArg Subtype.val (((T.map Fin.castSuccEmb).orderIsoOfFin hT').apply_symm_apply ⟨_,hx⟩)
     exact congrFun (congrArg DFunLike.coe (zn e1 e2 hr)) t
   apply Perm.ext;intro t
   dsimp [ql]
   have hmap:(S.map Fin.castSuccEmb).map (qu σ).toEmbedding= (S.map σ.toEmbedding).map Fin.castSuccEmb:=by
     ext x
     simp only [mem_map,coe_toEmbedding,Fin.castSuccEmb_apply]
     constructor
     · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
       exact ⟨σ z,⟨z,hz,rfl⟩,by simp [qu]⟩
     · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
       exact ⟨z.castSucc,⟨z,hz,rfl⟩,by simp [qu]⟩
   apply Fin.castSucc_inj.mp
   have hval_eq:∀(T₁ T₂:Finset (Fin (r+1))) (h₁:T₁.card=i) (h₂:T₂.card=i)
       (hT:T₁=T₂) (a:Fin i), ((T₁.orderIsoOfFin h₁ a).1)=((T₂.orderIsoOfFin h₂ a).1):=by
     intro T₁ T₂ h₁ h₂ hT a;subst hT;rfl
   have hord2:=hord (S.map σ.toEmbedding) (by rw [card_map,hS])
   have h1:(((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,card_map,hS])
       ((((S.map Fin.castSuccEmb).map (qu σ).toEmbedding).orderIsoOfFin (by rw [card_map,card_map,hS])).symm
         ⟨(qu σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,hS]) t).1), mem_map.mpr ⟨_,((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,hS]) t).2,rfl⟩⟩)).1= (qu σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,hS]) t).1):=by
     rw [←hval_eq _ _ _ _ hmap]
     exact congrArg Subtype.val (((S.map Fin.castSuccEmb).map (qu σ).toEmbedding).orderIsoOfFin (by rw [card_map,card_map,hS])|>.apply_symm_apply _)
   have h2:(((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,card_map,hS])
       (((S.map σ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])).symm
         ⟨σ ((S.orderIsoOfFin hS t).1),mem_map.mpr ⟨_,(S.orderIsoOfFin hS t).2,rfl⟩⟩)).1= (σ ((S.orderIsoOfFin hS t).1)).castSucc:=by
     rw [hord2]
     congr 1
     exact congrArg Subtype.val ((S.map σ.toEmbedding).orderIsoOfFin _|>.apply_symm_apply _)
   have h3:(qu σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [card_map,hS]) t).1)= (σ ((S.orderIsoOfFin hS t).1)).castSucc:=by
     rw [hord S hS t];simp [qu]
   have h4:=(h1.trans h3).trans h2.symm
   exact congrArg Fin.castSucc
     ((((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin
       (by rw [card_map,card_map,hS])).injective (Subtype.ext h4))
 rw [qc,qc,hperm]
def qR {E V:Type} [Fintype V] (θ:V→ L) (r i:ℕ):
   SymMod L E V (r+1) i→ₗ[L] SymMod L E V r i where
 toFun u:=⟨contractT L θ r i u.1,fun σ=>by
   funext g
   dsimp [contractT,permT]
   rw [mul_sum]
   refine sum_congr rfl fun v _=>?_
   have hu:=congrFun (u.2 (qu σ)) (qe g v)
   dsimp [permT] at hu
   have hact:permAct (qu σ)⁻¹ (qe g v)=qe (permAct σ⁻¹ g) v:=by
     apply Subtype.ext;funext t
     dsimp only [permAct,qe]
     rw [inv_inv,inv_inv]
     refine Fin.lastCases (by simp [qu]) (fun s=>by simp [qu]) t
   have hlp:leftPos (qe g v).1=(leftPos g.1).map Fin.castSuccEmb:=by
     ext t
     unfold leftPos qe
     refine Fin.lastCases (by simp [Fin.snoc_last]) (fun s=>?_) t
     simp only [mem_filter,mem_univ,true_and,Fin.snoc_castSucc, mem_map,Fin.castSuccEmb_apply]
     exact ⟨fun h=>⟨s,h,rfl⟩,by rintro ⟨s',hs',he⟩;exact Fin.castSucc_inj.mp he▸hs'⟩
   have hsign:qc (qu σ)⁻¹ (leftPos (qe g v).1) (qe g v).2= qc σ⁻¹ (leftPos g.1) g.2:=by
     rw [liftPermLast_inv]
     have hc:=qW (qu σ⁻¹) (S₁:=leftPos (qe g v).1)
       (S₂:=(leftPos g.1).map Fin.castSuccEmb) (qe g v).2 (by rw [card_map,g.2]) hlp
     rw [hc,koszulSignSet_liftPermLast]
   rw [hact,hsign] at hu
   calc qr L (qc σ⁻¹ (leftPos g.1) g.2)*(θ v*u.1 (qe (permAct σ⁻¹ g) v))
       =θ v*(qr L (qc σ⁻¹ (leftPos g.1) g.2)*u.1 (qe (permAct σ⁻¹ g) v)):=by ring
     _=θ v*u.1 (qe g v):=by rw [hu]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
lemma contractSym_comm_diff {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (θ:V→ L) (hθφ:∀e:E,∑v:V,θ v*φ v e=0)
   (r i:ℕ) (u:SymMod L E V (r+1) (i+1)):
   qR L θ r i (diffSym L φ (r+1) i u)=diffSym L φ r i (qR L θ r (i+1) u):=by
 apply Subtype.ext;funext g
 change (∑v:V,θ v* ∑j:Fin (r+1), match hg:(qe g v).1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v'=>
         ((-1:L)^qd (leftPos (qe g v).1) j)* ∑e:E,φ v' e*u.1 (qb (qe g v) j (by rw [hg];simp) e))= ∑j:Fin r, match hg:g.1 j with
     | Sum.inl _=>(0:L)
     | Sum.inr v'=>
       ((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v' e*∑v:V,θ v*u.1 (qe (qb g j (by rw [hg];simp) e) v)
 have hsplit:∀v:V, (∑j:Fin (r+1), match hg:(qe g v).1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v'=>
         ((-1:L)^qd (leftPos (qe g v).1) j)* ∑e:E,φ v' e*u.1 (qb (qe g v) j (by rw [hg];simp) e))= (∑j:Fin r, match hg:g.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v'=>
         ((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v' e*u.1 (qe (qb g j (by rw [hg];simp) e) v))+ ((-1:L)^i)*∑e:E,φ v e*u.1 (qb (qe g v) (Fin.last r) (by simp [qe]) e):=by
   intro v
   rw [Fin.sum_univ_castSucc]
   congr 1
   · refine sum_congr rfl fun j _=>?_
     have hgj:(qe g v).1 j.castSucc=g.1 j:=by simp [qe]
     split
     · rename_i e₀ hsn
       have hg:g.1 j=Sum.inl e₀:=by rw [←hgj,hsn]
       split
       · rfl
       · rename_i _ hg';rw [hg] at hg';cases hg'
     · rename_i v' hsn
       have hg:g.1 j=Sum.inr v':=by rw [←hgj,hsn]
       split
       · rename_i _ hg';rw [hg] at hg';cases hg'
       · rename_i v'' hg';rw [hg] at hg';injection hg' with hg';subst hg'
         have hrk:qd (leftPos (qe g v).1) j.castSucc=qd (leftPos g.1) j:=by
           dsimp [qd]
           refine card_bij (fun t _=>t.castSucc) ?_ (fun _ _ _ _ h=>Fin.castSucc_inj.mp h) ?_|>.symm
           · intro t ht
             rcases mem_filter.mp ht with ⟨htL,htj⟩
             refine mem_filter.mpr ⟨?_,Fin.castSucc_lt_castSucc_iff.mpr htj⟩
             unfold leftPos qe
             simp only [mem_filter,mem_univ,true_and,Fin.snoc_castSucc]
             exact (mem_filter.mp htL).2
           · intro x hx
             rcases mem_filter.mp hx with ⟨hxL,hxj⟩
             refine Fin.lastCases (fun h _=>absurd h (not_lt_of_gt (Fin.castSucc_lt_last j)))
               (fun t ht htL=>⟨t,mem_filter.mpr ⟨?_,Fin.castSucc_lt_castSucc_iff.mp ht⟩,rfl⟩) x hxj hxL
             have htL':=(mem_filter.mp htL).2
             unfold leftPos
             simp only [mem_filter,mem_univ,true_and]
             simpa [qe] using htL'
         rw [hrk]
         congr 1;refine sum_congr rfl fun e _=>?_
         congr 1
         have heq:qb (qe g v) j.castSucc (by rw [hsn];simp) e= qe (qb g j (by rw [hg];simp) e) v:=by
           apply Subtype.ext;funext t
           refine Fin.lastCases (by simp [qb,qe,(Fin.castSucc_lt_last j).ne'])
             (fun s=>by
               by_cases hsj:s=j
               · subst hsj;simp [qb,qe]
               · simp [qb,qe,hsj,fun h=>hsj (Fin.castSucc_inj.mp h)]) t
         rw [heq]
   · have hlast:(qe g v).1 (Fin.last r)=Sum.inr v:=by simp [qe]
     split
     · rename_i _ hl;rw [hlast] at hl;cases hl
     · rename_i v' hl;rw [hlast] at hl;injection hl with hv';subst hv'
       have hrk:qd (leftPos (qe g v).1) (Fin.last r)=i:=by
         dsimp [qd]
         have hfilt:(leftPos (qe g v).1).filter (· < Fin.last r)=leftPos (qe g v).1:=by
           ext t;simp only [mem_filter,and_iff_left_iff_imp]
           intro ht
           refine Fin.lastCases (fun h=>?_) (fun s _=>Fin.castSucc_lt_last s) t ht
           unfold leftPos qe at h
           simp [Fin.snoc_last] at h
         rw [hfilt,(qe g v).2]
       rw [hrk]
 simp_rw [hsplit]
 simp_rw [mul_add,sum_add_distrib]
 have hlast0:
     (∑v:V,θ v*(((-1:L)^i)* ∑e:E,φ v e*u.1 (qb (qe g v) (Fin.last r) (by simp [qe]) e)))=0:=by
   have hindep:∀(v₁ v₂:V) (e:E), qb (qe g v₁) (Fin.last r) (by simp [qe]) e= qb (qe g v₂) (Fin.last r) (by simp [qe]) e:=by
     intro v₁ v₂ e;apply Subtype.ext;funext t
     refine Fin.lastCases (by simp [qb]) (fun s=>by simp [qb,qe,(Fin.castSucc_lt_last s).ne]) t
   by_cases hV:Nonempty V
   · obtain ⟨v₀⟩:=hV
     simp_rw [fun v e=>hindep v v₀ e]
     simp_rw [mul_sum]
     rw [sum_comm]
     refine sum_eq_zero fun e _=>?_
     calc∑v:V,θ v*((-1:L)^i*(φ v e*u.1 (qb (qe g v₀) (Fin.last r) (by simp [qe]) e)))
         =(∑v:V,θ v*φ v e)* ((-1:L)^i*u.1 (qb (qe g v₀) (Fin.last r) (by simp [qe]) e)):=by
           rw [sum_mul];refine sum_congr rfl fun v _=>by ring
       _=0:=by rw [hθφ e,zero_mul]
   · rw [sum_eq_zero];intro v;exact (hV ⟨v⟩).elim
 rw [hlast0,add_zero]
 simp_rw [mul_sum]
 rw [sum_comm]
 refine sum_congr rfl fun j _=>?_
 split
 · simp
 · simp_rw [mul_sum]
   rw [sum_comm]
   refine sum_congr rfl fun e _=>?_
   refine sum_congr rfl fun v _=>by ring
lemma contractSym_natural {E₁ V₁ E₂ V₂:Type}
   [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (FE:Matrix E₂ E₁ L) (FV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*FV v₂ v₁=θ₁ v₁)
   (r i:ℕ) (u:SymMod L E₁ V₁ (r+1) i):
   qR L θ₂ r i (mapSym L FE FV (r+1) i u)= mapSym L FE FV r i (qR L θ₁ r i u):=by
 apply Subtype.ext;funext g
 change (∑v₂:V₂,θ₂ v₂* ∑f:TIdx E₁ V₁ (r+1) i,(∏t:Fin (r+1),qa L FE FV ((qe g v₂).1 t) (f.1 t))*u.1 f)= ∑f:TIdx E₁ V₁ r i,(∏t:Fin r,qa L FE FV (g.1 t) (f.1 t))*(∑v₁:V₁,θ₁ v₁*u.1 (qe f v₁))
 simp_rw [mul_sum]
 rw [sum_comm]
 rw [←sum_subset (filter_subset (fun f:TIdx E₁ V₁ (r+1) i=>¬(f.1 (Fin.last r)).isLeft) univ)
       (fun f _ hf=>by
         have hL:(f.1 (Fin.last r)).isLeft:=by simpa using hf
         refine sum_eq_zero fun v₂ _=>?_
         have hp0:(∏t:Fin (r+1),qa L FE FV ((qe g v₂).1 t) (f.1 t))=0:=
           prod_eq_zero (mem_univ (Fin.last r))
             (qS L FE FV _ _ (by simp [qe,hL]))
         rw [hp0,zero_mul,mul_zero])]
 rw [←Fintype.sum_prod_type']
 refine sum_bij
   (fun f hf=>
     let hR:¬(f.1 (Fin.last r)).isLeft:=(mem_filter.mp hf).2
     (⟨fun t=>f.1 t.castSucc,by
       have hmap:leftPos f.1=(leftPos (fun t=>f.1 t.castSucc)).map Fin.castSuccEmb:=by
         ext x
         refine Fin.lastCases (by simp [leftPos,hR]) (fun t=>?_) x
         simp only [leftPos,mem_filter,mem_univ,true_and,mem_map, Fin.castSuccEmb_apply]
         exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩;exact Fin.castSucc_inj.mp hst▸hs⟩
       have hc:=f.2;rw [hmap,card_map] at hc;exact hc⟩, match hm:f.1 (Fin.last r) with| Sum.inr v₁=>v₁| Sum.inl _=>(hR (by simp [hm])).elim))
   (fun _ _=>mem_univ _)
   (fun f₁ hf₁ f₂ hf₂ heq=>by
     have h1:=congrArg Prod.fst heq;have h2:=congrArg Prod.snd heq
     dsimp only at h2
     have hR₁:¬(f₁.1 (Fin.last r)).isLeft:=(mem_filter.mp hf₁).2
     have hR₂:¬(f₂.1 (Fin.last r)).isLeft:=(mem_filter.mp hf₂).2
     have hlast_eq:f₁.1 (Fin.last r)=f₂.1 (Fin.last r):=by
       split at h2
       · rename_i v₁ hm₁
         split at h2
         · rename_i v₂ hm₂;rw [hm₁,hm₂,h2]
         · rename_i _ hm₂;exact (hR₂ (by simp [hm₂])).elim
       · rename_i _ hm₁;exact (hR₁ (by simp [hm₁])).elim
     apply Subtype.ext;funext x
     refine Fin.lastCases hlast_eq (fun t=>congrFun (congrArg Subtype.val h1) t) x)
   (fun p _=>⟨qe p.1 p.2,mem_filter.mpr ⟨mem_univ _,by simp [qe]⟩, Prod.ext (Subtype.ext (funext fun t=>by simp [qe])) (by
       have hs:(qe p.1 p.2).1 (Fin.last r)=Sum.inr p.2:=by simp [qe]
       change (match hm:(qe p.1 p.2).1 (Fin.last r) with| Sum.inr v₁=>v₁| Sum.inl _=>_)=p.2
       split
       · rename_i v₁ h';rw [hs] at h';injection h' with h';exact h'.symm
       · rename_i _ h';rw [hs] at h';cases h')⟩)
   (fun f hf=>by
     have hR:¬(f.1 (Fin.last r)).isLeft:=(mem_filter.mp hf).2
     have hcard_cast:(leftPos (fun t:Fin r=>f.1 t.castSucc)).card=i:=by
       have hmap:leftPos f.1=(leftPos (fun t=>f.1 t.castSucc)).map Fin.castSuccEmb:=by
         ext x
         refine Fin.lastCases (by simp [leftPos,hR]) (fun t=>?_) x
         simp only [leftPos,mem_filter,mem_univ,true_and,mem_map, Fin.castSuccEmb_apply]
         exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩;exact Fin.castSucc_inj.mp hst▸hs⟩
       have hc:=f.2;rw [hmap,card_map] at hc;exact hc
     dsimp only
     split
     · rename_i v₁ hm
       have hsnoc:qe (⟨fun t=>f.1 t.castSucc,hcard_cast⟩:TIdx E₁ V₁ r i) v₁=f:=by
         apply Subtype.ext;funext x
         refine Fin.lastCases (by simp [qe,hm]) (fun t=>by simp [qe]) x
       rw [hsnoc]
       calc∑v₂:V₂,θ₂ v₂*((∏t:Fin (r+1),qa L FE FV ((qe g v₂).1 t) (f.1 t))*u.1 f)
           =(∏t:Fin r,qa L FE FV (g.1 t) (f.1 t.castSucc))* ((∑v₂:V₂,θ₂ v₂*FV v₂ v₁)*u.1 f):=by
             rw [sum_mul,mul_sum]
             refine sum_congr rfl fun v₂ _=>?_
             rw [Fin.prod_univ_castSucc]
             have hlast:qa L FE FV ((qe g v₂).1 (Fin.last r)) (f.1 (Fin.last r))=FV v₂ v₁:=by
               simp [qe,hm,qa]
             have hcast:(∏t:Fin r,qa L FE FV ((qe g v₂).1 t.castSucc) (f.1 t.castSucc))= ∏t:Fin r,qa L FE FV (g.1 t) (f.1 t.castSucc):=
               prod_congr rfl fun t _=>by simp [qe]
             rw [hlast,hcast];ring
         _=_:=by rw [hθ v₁]
     · rename_i _ hm;exact (hR (by simp [hm])).elim)
end ContractionAndSplitModel
section LocalQisAndHomotopyTransfer
def IsQisTrip {A:Type*} [CommRing A]
   {C₀ C₁ C₂ D₀ D₁ D₂:Type*}
   [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
   [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
   (dC₀:C₀→ₗ[A] C₁) (dC₁:C₁→ₗ[A] C₂)
   (dD₀:D₀→ₗ[A] D₁) (dD₁:D₁→ₗ[A] D₂) (f₁:C₁→ₗ[A] D₁):Prop:=
 (∀y:D₁,dD₁ y=0→∃(x:C₁) (w:D₀),dC₁ x=0∧f₁ x+dD₀ w=y)∧ (∀(x:C₁) (w:D₀),dC₁ x=0→ f₁ x=dD₀ w→∃v:C₀,dC₀ v=x)
structure qp (L:Type*) [CommRing L] [Algebra ℂ L]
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
namespace qp
variable {L:Type*} [CommRing L] [Algebra ℂ L]
 {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
 [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
 {φ:Matrix V E L} (S:qp L E V E' V' φ)
lemma hQcomm:φ*(S.iE*S.pE)=(S.iV*S.pV)*φ:=by
 rw [←Matrix.mul_assoc,S.hi,Matrix.zero_mul,Matrix.mul_assoc,S.hp,Matrix.mul_zero]
lemma diffSym_zero (r i:ℕ):diffSym L (0:Matrix V' E' L) r i=0:=by
 apply LinearMap.ext;intro u;apply Subtype.ext;funext f
 change (∑j:Fin r, match hg:f.1 j with
     | Sum.inl _=>(0:L)
     | Sum.inr v=>
       ((-1:L)^qd (leftPos f.1) j)* ∑e:E',(0:Matrix V' E' L) v e*u.1 (qb f j (by rw [hg];simp) e))=0
 refine sum_eq_zero fun j _=>?_
 split
 · rfl
 · simp only [Matrix.zero_apply,zero_mul,sum_const_zero,mul_zero]
lemma mapP_comm_diff (r i:ℕ) (u:SymMod L E V r (i+1)):
   mapSym L S.pE S.pV r i (diffSym L φ r i u)=0:=by
 have h:=mapSym_comm_diff L φ (0:Matrix V' E' L) S.pE S.pV (by simp [S.hp]) r i u
 rw [diffSym_zero (L:=L) (E':=E') (V':=V') r i] at h
 exact h.symm
lemma mapI_comm_diff (r i:ℕ) (u:SymMod L E' V' r (i+1)):
   diffSym L φ r i (mapSym L S.iE S.iV r (i+1) u)=0:=by
 have h:=mapSym_comm_diff L (0:Matrix V' E' L) φ S.iE S.iV (by simp [S.hi]) r i u
 rw [diffSym_zero (L:=L) (E':=E') (V':=V') r i,LinearMap.zero_apply,map_zero] at h
 exact h
lemma mapP_comp_mapI (r i:ℕ) (u:SymMod L E' V' r i):
   mapSym L S.pE S.pV r i (mapSym L S.iE S.iV r i u)=u:=by
 rw [mapSym_comp,S.hpiE,S.hpiV,mapSym_id]
lemma homotopy_eq (r i:ℕ) (u:SymMod L E V r i):
   diffSym L φ r i (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i' (diffSym L φ r i' u))= u-mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u):=by
 rw [mapSym_comp]
 exact homotopySym_eq L φ (S.iE*S.pE) (S.iV*S.pV) S.H S.hQcomm S.hHE S.hHV r i u
end qp
end LocalQisAndHomotopyTransfer

section SymDualAndEval
variable (L:Type*) [CommRing L] [Algebra ℂ L]
def dotT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u v:TMod L E V r i):L:=
 ∑f:TIdx E V r i,u f*v f
lemma dotT_comm {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u v:TMod L E V r i):
   dotT L u v=dotT L v u:=
 sum_congr rfl fun f _=>mul_comm _ _
lemma dotT_single_right {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (u:TMod L E V r i) (f:TIdx E V r i):
   dotT L u (Pi.single f 1)=u f:=by
 dsimp [dotT]
 rw [sum_eq_single f]
 · simp
 · intro g _ hne;simp [Pi.single_eq_of_ne hne]
 · intro h;exact absurd (mem_univ f) h
lemma eq_of_dotT_eq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} {u₁ u₂:TMod L E V r i} (h:∀v,dotT L u₁ v=dotT L u₂ v):
   u₁=u₂:=by
 funext f
 have hf:=h (Pi.single f 1)
 simpa [dotT_single_right] using hf
lemma zf {E V:Type} {r i:ℕ}
   (σ:Perm (Fin r)) (f:TIdx E V r i):
   qc σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2= qc σ (leftPos f.1) f.2:=by
 have h1:=koszulSignSet_mul σ⁻¹ σ (leftPos f.1) f.2
 rw [inv_mul_cancel,koszulSignSet_one] at h1
 have hcongr:=qW σ⁻¹
   (S₁:=(leftPos f.1).map σ.toEmbedding) (S₂:=leftPos (permAct σ f).1)
   (by rw [card_map,f.2]) (permAct σ f).2 (zu σ f).symm
 rw [hcongr] at h1
 have hsq:qc σ (leftPos f.1) f.2*qc σ (leftPos f.1) f.2=1:=by
   rcases Int.units_eq_one_or (qc σ (leftPos f.1) f.2) with h| h<;>simp [h]
 calc qc σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2
     =qc σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2* (qc σ (leftPos f.1) f.2*qc σ (leftPos f.1) f.2):=by
         rw [hsq,mul_one]
   _=(qc σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2* qc σ (leftPos f.1) f.2)*qc σ (leftPos f.1) f.2:=by
         rw [mul_assoc]
   _=1*qc σ (leftPos f.1) f.2:=by rw [←h1]
   _=qc σ (leftPos f.1) f.2:=one_mul _
lemma dotT_permT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (σ:Perm (Fin r)) (u v:TMod L E V r i):
   dotT L (permT L σ u) v=dotT L u (permT L σ⁻¹ v):=by
 dsimp [dotT,permT]
 let e:TIdx E V r i≃TIdx E V r i:=
   {toFun:=permAct σ⁻¹
    invFun:=permAct σ
    left_inv:=fun f=>by rw [←za,mul_inv_cancel,qZ]
    right_inv:=fun f=>by rw [←za,inv_mul_cancel,qZ]}
 rw [←Equiv.sum_comp e.symm]
 refine sum_congr rfl fun f _=>?_
 change qr L (qc σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2)* u (permAct σ⁻¹ (permAct σ f))*v (permAct σ f)= u f*(qr L (qc σ⁻¹⁻¹ (leftPos f.1) f.2)*v (permAct σ⁻¹⁻¹ f))
 rw [←za,inv_mul_cancel,qZ,inv_inv,zf]
 ring
def diffTDual {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ):
   TMod L E V r i→ₗ[L] TMod L E V r (i+1) where
 toFun w f:=
   ∑j:Fin r, match hf:f.1 j with
     | Sum.inr _=>0
     | Sum.inl e=>
       ((-1:L)^qd (leftPos f.1) j)* ∑v:V,φ v e*w (qq f j (by rw [hf];simp) v)
 map_add' _ _:=by
   funext f;simp only [Pi.add_apply,←sum_add_distrib]
   refine sum_congr rfl fun j _=>?_
   split
   · simp
   · simp [mul_add,sum_add_distrib]
 map_smul' c w:=by
   funext f;simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
   rw [mul_sum]
   refine sum_congr rfl fun j _=>?_
   split
   · exact (mul_zero c).symm
   · rw [←mul_assoc,mul_comm c,mul_assoc]
     refine congrArg _ ?_
     rw [mul_sum]
     refine sum_congr rfl fun v _=>by ring
lemma dotT_diffTDual {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ) (u:TMod L E V r (i+1)) (w:TMod L E V r i):
   dotT L (diffT L φ r i u) w=dotT L u (diffTDual L φ r i w):=by
 change (∑g:TIdx E V r i,(∑j:Fin r,match hg:g.1 j with
     | Sum.inl _=>(0:L)
     | Sum.inr v=>((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*u (qb g j (by rw [hg];simp) e))*w g)= ∑f:TIdx E V r (i+1),u f*(∑j:Fin r,match hf:f.1 j with
     | Sum.inr _=>(0:L)
     | Sum.inl e=>((-1:L)^qd (leftPos f.1) j)* ∑v:V,φ v e*w (qq f j (by rw [hf];simp) v))
 have hLout:∀g:TIdx E V r i, (∑j:Fin r,match hg:g.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v=>((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*u (qb g j (by rw [hg];simp) e))*w g= ∑j:Fin r,(match hg:g.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v=>((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*u (qb g j (by rw [hg];simp) e))*w g:=
   fun g=>sum_mul _ _ _
 have hRout:∀f:TIdx E V r (i+1), u f*(∑j:Fin r,match hf:f.1 j with
       | Sum.inr _=>(0:L)
       | Sum.inl e=>((-1:L)^qd (leftPos f.1) j)* ∑v:V,φ v e*w (qq f j (by rw [hf];simp) v))= ∑j:Fin r,u f*(match hf:f.1 j with
       | Sum.inr _=>(0:L)
       | Sum.inl e=>((-1:L)^qd (leftPos f.1) j)* ∑v:V,φ v e*w (qq f j (by rw [hf];simp) v)):=
   fun f=>mul_sum _ _ _
 simp_rw [hLout,hRout]
 rw [sum_comm]
 conv_rhs=>rw [sum_comm]
 refine sum_congr rfl fun j _=>?_
 have hLHS:
     (∑g:TIdx E V r i, (match hg:g.1 j with
         | Sum.inl _=>(0:L)
         | Sum.inr v=>((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*u (qb g j (by rw [hg];simp) e))*w g)= ∑p∈(univ:Finset (TIdx E V r i×E)).filter (fun p=>¬(p.1.1 j).isLeft), match hp:p.1.1 j with
       | Sum.inl _=>(0:L)
       | Sum.inr v=>((-1:L)^qd (leftPos p.1.1) j)* φ v p.2*u (qb p.1 j (by rw [hp];simp) p.2)*w p.1:=by
   rw [sum_filter,Fintype.sum_prod_type]
   refine sum_congr rfl fun g _=>?_
   split
   · rename_i e hg;simp [hg]
   · rename_i v hg
     rw [mul_comm _ (w g),←mul_assoc,mul_comm (w g),mul_assoc,mul_sum,mul_sum]
     refine sum_congr rfl fun e _=>?_
     rw [if_pos (by simp [hg])]
     split
     · rename_i _ h';rw [hg] at h';cases h'
     · rename_i v' h';rw [hg] at h';injection h' with h';subst h';ring
 have hRHS:
     (∑f:TIdx E V r (i+1), u f*match hf:f.1 j with
         | Sum.inr _=>(0:L)
         | Sum.inl e=>((-1:L)^qd (leftPos f.1) j)* ∑v:V,φ v e*w (qq f j (by rw [hf];simp) v))= ∑q∈(univ:Finset (TIdx E V r (i+1)×V)).filter (fun q=>(q.1.1 j).isLeft), match hq:q.1.1 j with
       | Sum.inr _=>(0:L)
       | Sum.inl e=>((-1:L)^qd (leftPos q.1.1) j)* φ q.2 e*u q.1*w (qq q.1 j (by rw [hq];simp) q.2):=by
   rw [sum_filter,Fintype.sum_prod_type]
   refine sum_congr rfl fun f _=>?_
   split
   · rename_i v hf;simp [hf]
   · rename_i e hf
     rw [←mul_assoc,mul_comm (u f),mul_assoc,mul_sum,mul_sum]
     refine sum_congr rfl fun v _=>?_
     rw [if_pos (by simp [hf])]
     split
     · rename_i _ h';rw [hf] at h';cases h'
     · rename_i e' h';rw [hf] at h';injection h' with h';subst h';ring
 rw [hLHS,hRHS]
 refine sum_bij
   (fun p hp=>
     let hR:¬(p.1.1 j).isLeft:=(mem_filter.mp hp).2
     (qb p.1 j hR p.2, match hp':p.1.1 j with
       | Sum.inr v=>v
       | Sum.inl _=>(hR (by rw [hp'];simp)).elim))
   (fun p hp=>mem_filter.mpr ⟨mem_univ _,by simp [qb]⟩)
   (fun p₁ hp₁ p₂ hp₂ heq=>by
     have hR₁:¬(p₁.1.1 j).isLeft:=(mem_filter.mp hp₁).2
     have hR₂:¬(p₂.1.1 j).isLeft:=(mem_filter.mp hp₂).2
     have h1:qb p₁.1 j hR₁ p₁.2=qb p₂.1 j hR₂ p₂.2:=congrArg Prod.fst heq
     have h2:=congrArg Prod.snd heq
     have he:p₁.2=p₂.2:=by
       have hj:=congrFun (congrArg Subtype.val h1) j
       simp only [qb,Function.update_self,Sum.inl.injEq] at hj;exact hj
     apply Prod.ext _ he;apply Subtype.ext;funext t
     by_cases htj:t=j
     · subst htj
       cases hp₁':p₁.1.1 t with
       | inl _=>exact (hR₁ (by rw [hp₁'];simp)).elim
       | inr v₁=>
         cases hp₂':p₂.1.1 t with
         | inl _=>exact (hR₂ (by rw [hp₂'];simp)).elim
         | inr v₂=>
           have hl:(match hp':p₁.1.1 t with| Sum.inr v=>v| Sum.inl _=>(hR₁ (by rw [hp'];simp)).elim)=v₁:=by
             split
             · rename_i v h';rw [hp₁'] at h';injection h' with h';exact h'.symm
             · rename_i _ h';rw [hp₁'] at h';cases h'
           have hr:(match hp':p₂.1.1 t with| Sum.inr v=>v| Sum.inl _=>(hR₂ (by rw [hp'];simp)).elim)=v₂:=by
             split
             · rename_i v h';rw [hp₂'] at h';injection h' with h';exact h'.symm
             · rename_i _ h';rw [hp₂'] at h';cases h'
           rw [hl.symm.trans (h2.trans hr)]
     · have ht:=congrFun (congrArg Subtype.val h1) t
       simp only [qb,Function.update_of_ne htj] at ht;exact ht)
   (fun q hq=>by
     have hL:(q.1.1 j).isLeft:=(mem_filter.mp hq).2
     cases hqj:q.1.1 j with
     | inr _=>exact (by simp [hqj] at hL)
     | inl e₁=>
       let g₀:TIdx E V r i:=qq q.1 j hL q.2
       have hg₀j:g₀.1 j=Sum.inr q.2:=by simp [g₀,qq]
       refine ⟨(g₀,e₁),mem_filter.mpr ⟨mem_univ _,by simp [hg₀j]⟩,?_⟩
       apply Prod.ext
       · apply Subtype.ext;funext t
         by_cases htj:t=j
         · subst htj;simp [qb,hqj]
         · simp [qb,g₀,qq,htj]
       · split
         · rename_i v h';rw [hg₀j] at h';injection h' with h';exact h'.symm
         · rename_i _ h';rw [hg₀j] at h';cases h')
   (fun p hp=>by
     have hR:¬(p.1.1 j).isLeft:=(mem_filter.mp hp).2
     dsimp only
     split
     · rename_i _ hm;exact (hR (by rw [hm];simp)).elim
     · rename_i v hm
       have hupdj:(qb p.1 j hR p.2).1 j=Sum.inl p.2:=by simp [qb]
       split
       · rename_i _ h';rw [hupdj] at h';cases h'
       · rename_i e' h'
         rw [hupdj] at h';injection h' with h';subst h'
         have hval:(match hp':p.1.1 j with| Sum.inr v'=>v'| Sum.inl _=>(hR (by rw [hp'];simp)).elim)=v:=by
           split
           · rename_i v' h';rw [hm] at h';injection h' with h';exact h'.symm
           · rename_i _ h';rw [hm] at h';cases h'
         have hback:qq (qb p.1 j hR p.2) j (by simp [qb]) v=p.1:=by
           apply Subtype.ext;funext t
           by_cases htj:t=j
           · subst htj;simp [qq,hm]
           · simp [qq,qb,htj]
         have hrk:qd (leftPos (qb p.1 j hR p.2).1) j=qd (leftPos p.1.1) j:=by
           rw [zb]
           dsimp [qd]
           refine congrArg card ?_
           ext t;simp only [mem_filter,mem_insert]
           exact ⟨fun ⟨h1,h2⟩=>⟨h1.resolve_left (fun he=>lt_irrefl j (he▸h2)),h2⟩, fun ⟨hs,hlt⟩=>⟨Or.inr hs,hlt⟩⟩
         rw [hval,hback,hrk])
lemma diffTDual_permT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ) (σ:Perm (Fin r)) (w:TMod L E V r i):
   diffTDual L φ r i (permT L σ w)=permT L σ (diffTDual L φ r i w):=by
 apply eq_of_dotT_eq L;intro u
 rw [dotT_comm,←dotT_diffTDual,dotT_comm,dotT_permT,dotT_comm,←diffT_permT, dotT_diffTDual,dotT_comm,←dotT_permT]
def diffSymDual {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (r i:ℕ):
   SymMod L E V r i→ₗ[L] SymMod L E V r (i+1) where
 toFun w:=⟨diffTDual L φ r i w.1,fun σ=>by rw [←diffTDual_permT,w.2 σ]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
def initRight {E V:Type} {r i:ℕ} (g:TIdx E V (r+1) i)
   (hlast:¬(g.1 (Fin.last r)).isLeft):TIdx E V r i:=
 ⟨fun t=>g.1 t.castSucc,by
   have hmap:leftPos g.1=(leftPos (fun t:Fin r=>g.1 t.castSucc)).map Fin.castSuccEmb:=by
     ext j
     refine Fin.lastCases ?_ (fun t=>?_) j
     · simp [leftPos,hlast]
     · simp only [leftPos,mem_filter,mem_univ,true_and,mem_map, Fin.castSuccEmb_apply]
       exact ⟨fun h=>⟨t,h,rfl⟩,by rintro ⟨s,hs,hst⟩;exact Fin.castSucc_inj.mp hst▸hs⟩
   have hc:=g.2
   rw [hmap,card_map] at hc
   exact hc⟩
end SymDualAndEval

section ChartAndGradedOps
abbrev EIdx (a b:ℕ):=Fin (b*a+b-1)
abbrev VIdx (a b:ℕ):=Fin (b*a+1)
end ChartAndGradedOps

section PairingCore
variable (L:Type*) [CommRing L]
def Bcoeff {E V:Type} [DecidableEq E] [DecidableEq V] (θ:V→ L):
   (E⊕V)→ (E⊕V)→ (E⊕V)→ L
 | Sum.inl e,Sum.inr v,Sum.inl e'=>if e'=e then θ v else 0
 | Sum.inr v,Sum.inl e,Sum.inl e'=>if e'=e then-θ v else 0
 | Sum.inr v₁,Sum.inr v₂,Sum.inr v'=>
     (if v'=v₁ then θ v₂ else 0)-(if v'=v₂ then θ v₁ else 0)
 | _,_,_=>0
lemma Bcoeff_contract_sum {E V:Type} [Fintype V] [DecidableEq E] [DecidableEq V]
   (θ:V→ L) (x y:E⊕V):
   ∑v₀:V,θ v₀*Bcoeff L θ x y (Sum.inr v₀)=0:=by
 cases x with
 | inl e=>
   cases y with
   | inl e'=>simp [Bcoeff]
   | inr v=>simp [Bcoeff]
 | inr v₁=>
   cases y with
   | inl e=>simp [Bcoeff]
   | inr v₂=>
     simp only [Bcoeff,mul_sub,sum_sub_distrib,mul_ite,mul_zero, sum_ite_eq',mem_univ,↓reduceIte]
     ring
def qk {E₁ V₁ E₂ V₂:Type} (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L):
   (E₂⊕V₂)→ (E₁⊕V₁)→ L
 | Sum.inl e₂,Sum.inl e₁=>fE e₂ e₁
 | Sum.inr v₂,Sum.inr v₁=>fV v₂ v₁
 | _,_=>0
lemma Bcoeff_natural {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁)
   (x y:E₁⊕V₁) (z':E₂⊕V₂):
   ∑z:E₁⊕V₁,qk L fE fV z' z*Bcoeff L θ₁ x y z= ∑x':E₂⊕V₂,∑y':E₂⊕V₂, qk L fE fV x' x*qk L fE fV y' y*Bcoeff L θ₂ x' y' z':=by
 cases x with
 | inl e₁=>
   cases y with
   | inl e₂=>
     simp only [Bcoeff,mul_zero,sum_const_zero]
     symm
     refine sum_eq_zero fun x' _=>sum_eq_zero fun y' _=>?_
     cases x'<;>cases y'<;>simp [qk]
   | inr v=>
     cases z' with
     | inl e'=>
       conv_lhs=>
         rw [Fintype.sum_sum_type]
         simp only [qk,Bcoeff,mul_ite,mul_zero,sum_ite_eq',mem_univ, ↓reduceIte,sum_const_zero,add_zero]
       conv_rhs=>rw [Fintype.sum_sum_type]
       have h0:(∑v₁':V₂,∑y':E₂⊕V₂, qk L fE fV (Sum.inr v₁') (Sum.inl e₁)*qk L fE fV y' (Sum.inr v)* Bcoeff L θ₂ (Sum.inr v₁') y' (Sum.inl e'))=0:=
         sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>by simp [qk]
       rw [h0,add_zero]
       have h1:∀e₁':E₂, (∑y':E₂⊕V₂,qk L fE fV (Sum.inl e₁') (Sum.inl e₁)*qk L fE fV y' (Sum.inr v)* Bcoeff L θ₂ (Sum.inl e₁') y' (Sum.inl e'))= if e'=e₁' then fE e₁' e₁*θ₁ v else 0:=by
         intro e₁'
         rw [Fintype.sum_sum_type]
         simp only [qk,Bcoeff,mul_zero,sum_const_zero,zero_add]
         split_ifs with he
         · subst he
           calc∑v₂:V₂,fE e' e₁*fV v₂ v*θ₂ v₂
               =fE e' e₁*∑v₂:V₂,θ₂ v₂*fV v₂ v:=by
                 rw [mul_sum];refine sum_congr rfl fun v₂ _=>by ring
             _=fE e' e₁*θ₁ v:=by rw [hθ v]
         · simp
       rw [sum_congr rfl fun e₁' _=>h1 e₁',sum_eq_single e']
       · simp
       · intro _ _ hne;exact if_neg hne.symm
       · intro h;exact absurd (mem_univ _) h
     | inr v'=>
       rw [Fintype.sum_sum_type]
       simp only [qk,Bcoeff,zero_mul,mul_zero,sum_const_zero,add_zero]
       symm
       refine sum_eq_zero fun x' _=>sum_eq_zero fun y' _=>?_
       cases x'<;>cases y'<;>simp
 | inr v=>
   cases y with
   | inl e₂=>
     cases z' with
     | inl e'=>
       conv_lhs=>
         rw [Fintype.sum_sum_type]
         simp only [qk,Bcoeff,mul_ite,mul_zero,sum_ite_eq',mem_univ, ↓reduceIte,sum_const_zero,add_zero]
       conv_rhs=>rw [Fintype.sum_sum_type]
       have h0:(∑e₁':E₂,∑y':E₂⊕V₂, qk L fE fV (Sum.inl e₁') (Sum.inr v)*qk L fE fV y' (Sum.inl e₂)* Bcoeff L θ₂ (Sum.inl e₁') y' (Sum.inl e'))=0:=
         sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>by simp [qk]
       rw [h0,zero_add]
       have h1:∀v₁':V₂, (∑y':E₂⊕V₂,qk L fE fV (Sum.inr v₁') (Sum.inr v)*qk L fE fV y' (Sum.inl e₂)* Bcoeff L θ₂ (Sum.inr v₁') y' (Sum.inl e'))= -(θ₂ v₁'*fV v₁' v)*fE e' e₂:=by
         intro v₁'
         rw [Fintype.sum_sum_type]
         simp only [qk,Bcoeff,mul_zero,sum_const_zero,add_zero]
         rw [sum_eq_single e']
         · rw [if_pos rfl];ring
         · intro _ _ hne;rw [if_neg hne.symm,mul_zero]
         · intro h;exact absurd (mem_univ _) h
       rw [sum_congr rfl fun v₁' _=>h1 v₁',←sum_mul,sum_neg_distrib,hθ v]
       ring
     | inr v'=>
       rw [Fintype.sum_sum_type]
       simp only [qk,Bcoeff,zero_mul,mul_zero,sum_const_zero,add_zero]
       symm
       refine sum_eq_zero fun x' _=>sum_eq_zero fun y' _=>?_
       cases x'<;>cases y'<;>simp
   | inr v₂=>
     cases z' with
     | inl e'=>
       rw [Fintype.sum_sum_type]
       simp only [qk,Bcoeff,zero_mul,mul_zero,sum_const_zero,add_zero]
       symm
       refine sum_eq_zero fun x' _=>sum_eq_zero fun y' _=>?_
       cases x'<;>cases y'<;>simp
     | inr v'=>
       conv_lhs=>
         rw [Fintype.sum_sum_type]
         simp only [qk,Bcoeff,sum_const_zero,zero_add, mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq', mem_univ,↓reduceIte]
       conv_rhs=>rw [Fintype.sum_sum_type]
       have h0:(∑e₁':E₂,∑y':E₂⊕V₂, qk L fE fV (Sum.inl e₁') (Sum.inr v)*qk L fE fV y' (Sum.inr v₂)* Bcoeff L θ₂ (Sum.inl e₁') y' (Sum.inr v'))=0:=
         sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>by simp [qk]
       rw [h0,zero_add]
       have h1:∀v₁':V₂, (∑y':E₂⊕V₂,qk L fE fV (Sum.inr v₁') (Sum.inr v)*qk L fE fV y' (Sum.inr v₂)* Bcoeff L θ₂ (Sum.inr v₁') y' (Sum.inr v'))= (if v'=v₁' then fV v₁' v*θ₁ v₂ else 0)-fV v₁' v*(fV v' v₂*θ₂ v₁'):=by
         intro v₁'
         rw [Fintype.sum_sum_type]
         simp only [qk,Bcoeff,mul_zero,sum_const_zero,zero_add, mul_sub,sum_sub_distrib]
         congr 1
         · split_ifs with hv
           · subst hv
             calc∑v₂':V₂,fV v' v*fV v₂' v₂*θ₂ v₂'
                 =fV v' v*∑v₂':V₂,θ₂ v₂'*fV v₂' v₂:=by
                   rw [mul_sum];refine sum_congr rfl fun v₂' _=>by ring
               _=fV v' v*θ₁ v₂:=by rw [hθ v₂]
           · simp
         · rw [sum_eq_single v']
           · rw [if_pos rfl];ring
           · intro _ _ hne;rw [if_neg hne.symm,mul_zero]
           · intro h;exact absurd (mem_univ _) h
       rw [sum_congr rfl fun v₁' _=>h1 v₁',sum_sub_distrib]
       congr 1
       · rw [sum_eq_single v']
         · rw [if_pos rfl]
         · intro _ _ hne;exact if_neg hne.symm
         · intro h;exact absurd (mem_univ _) h
       · calc fV v' v₂*θ₁ v
             =fV v' v₂*∑v₁':V₂,θ₂ v₁'*fV v₁' v:=by rw [hθ v]
           _=∑v₁':V₂,fV v₁' v*(fV v' v₂*θ₂ v₁'):=by
               rw [mul_sum];refine sum_congr rfl fun v₁' _=>by ring
def qo {E V:Type} {r:ℕ} (f g:Fin r→ E⊕V):ℕ:=
 (univ.filter fun p:Fin r×Fin r=>p.2< p.1∧(f p.1).isLeft∧(g p.2).isLeft).card
def qi {E V:Type} {r:ℕ} (f g:Fin r→ E⊕V):L:=
 (-1:L)^qo f g
def pairT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r j i:ℕ) (u:TMod L E V r j) (v:TMod L E V r i):
   TMod L E V r (i+j):=
 fun h=>
   ∑f:TIdx E V r j,∑g:TIdx E V r i, qi L f.1 g.1* (∏t:Fin r,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))*u f*v g
lemma zK {E V:Type} [DecidableEq E] [DecidableEq V] (θ:V→ L)
   (x y z:E⊕V) (h:Bcoeff L θ x y z≠0):
   (z.isLeft↔x.isLeft∨y.isLeft)∧¬(x.isLeft∧y.isLeft):=by
 cases x<;>cases y<;>cases z<;>simp [Bcoeff] at h⊢
lemma prod_Bcoeff_ne_zero_leftPos {E V:Type} [DecidableEq E] [DecidableEq V] {r:ℕ}
   (θ:V→ L) (f g h:Fin r→ E⊕V)
   (hne:(∏t:Fin r,Bcoeff L θ (f t) (g t) (h t))≠0):
   leftPos h=leftPos f∪leftPos g∧Disjoint (leftPos f) (leftPos g):=by
 have hall:∀t:Fin r,Bcoeff L θ (f t) (g t) (h t)≠0:=by
   intro t ht;exact hne (prod_eq_zero (mem_univ t) ht)
 constructor
 · ext t;simp only [leftPos,mem_union,mem_filter,mem_univ,true_and]
   exact (zK L θ (f t) (g t) (h t) (hall t)).1
 · rw [disjoint_left]
   intro t htf htg
   simp only [leftPos,mem_filter,mem_univ,true_and] at htf htg
   exact (zK L θ (f t) (g t) (h t) (hall t)).2 ⟨htf,htg⟩
private lemma inv_parity_disjoint_union {r:ℕ} (σ:Perm (Fin r))
   (S T:Finset (Fin r)) (hdisj:Disjoint S T):
   ((-1:ℤ)^(univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈S∪T∧p.2∈S∪T∧σ p.2< σ p.1).card)= ((-1:ℤ)^(univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈S∧p.2∈S∧σ p.2< σ p.1).card)* ((-1:ℤ)^(univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈T∧p.2∈T∧σ p.2< σ p.1).card)* ((-1:ℤ)^(univ.filter fun p:Fin r×Fin r=>
       p.2< p.1∧p.1∈S∧p.2∈T).card)* ((-1:ℤ)^(univ.filter fun p:Fin r×Fin r=>
       σ p.2< σ p.1∧p.1∈S∧p.2∈T).card):=by
 let invAll:=univ.filter fun p:Fin r×Fin r=>
   p.1< p.2∧p.1∈S∪T∧p.2∈S∪T∧σ p.2< σ p.1
 let invSS:=univ.filter fun p:Fin r×Fin r=>
   p.1< p.2∧p.1∈S∧p.2∈S∧σ p.2< σ p.1
 let invTT:=univ.filter fun p:Fin r×Fin r=>
   p.1< p.2∧p.1∈T∧p.2∈T∧σ p.2< σ p.1
 let invST:=univ.filter fun p:Fin r×Fin r=>
   p.1< p.2∧p.1∈S∧p.2∈T∧σ p.2< σ p.1
 let invTS:=univ.filter fun p:Fin r×Fin r=>
   p.1< p.2∧p.1∈T∧p.2∈S∧σ p.2< σ p.1
 have hpart:invAll=invSS∪invTT∪invST∪invTS:=by
   ext ⟨a,b⟩
   simp only [invAll,invSS,invTT,invST,invTS,mem_union,mem_filter, mem_univ,true_and]
   tauto
 have hd_ST_mem:∀x,x∈S→ x∈T→ False:=fun x hxS hxT=>
   disjoint_left.mp hdisj hxS hxT
 have hcardAll:invAll.card=invSS.card+invTT.card+invST.card+invTS.card:=by
   rw [hpart,card_union_of_disjoint,card_union_of_disjoint, card_union_of_disjoint]
   · rw [disjoint_left];intro ⟨a,b⟩ h1 h2
     simp only [invSS,invTT,mem_filter] at h1 h2
     exact hd_ST_mem a h1.2.2.1 h2.2.2.1
   · rw [disjoint_left];intro ⟨a,b⟩ h1 h2
     simp only [invSS,invTT,invST,mem_union,mem_filter] at h1 h2
     rcases h1 with h1| h1
     · exact hd_ST_mem b h1.2.2.2.1 h2.2.2.2.1
     · exact hd_ST_mem a h2.2.2.1 h1.2.2.1
   · rw [disjoint_left];intro ⟨a,b⟩ h1 h2
     simp only [invSS,invTT,invST,invTS,mem_union,mem_filter] at h1 h2
     rcases h1 with (h1| h1)| h1
     · exact hd_ST_mem a h1.2.2.1 h2.2.2.1
     · exact hd_ST_mem b h2.2.2.2.1 h1.2.2.2.1
     · exact hd_ST_mem a h1.2.2.1 h2.2.2.1
 let A:=univ.filter fun p:Fin r×Fin r=>p.2< p.1∧p.1∈S∧p.2∈T
 let B:=univ.filter fun p:Fin r×Fin r=>σ p.2< σ p.1∧p.1∈S∧p.2∈T
 let AB:=univ.filter fun p:Fin r×Fin r=>p.2< p.1∧σ p.2< σ p.1∧p.1∈S∧p.2∈T
 have hcardA:A.card=invTS.card+AB.card:=by
   let A1:=univ.filter fun p:Fin r×Fin r=>p.2< p.1∧σ p.1< σ p.2∧p.1∈S∧p.2∈T
   have hAu:A=A1∪AB:=by
     ext ⟨a,b⟩
     simp only [A,A1,AB,mem_union,mem_filter,mem_univ,true_and]
     constructor
     · rintro ⟨hba,haS,hbT⟩
       have hne:σ a≠σ b:=fun h=>hd_ST_mem a haS (σ.injective h▸hbT)
       rcases lt_or_gt_of_ne hne with h| h
       · exact Or.inl ⟨hba,h,haS,hbT⟩
       · exact Or.inr ⟨hba,h,haS,hbT⟩
     · rintro (⟨hba,_,haS,hbT⟩| ⟨hba,_,haS,hbT⟩)<;>exact ⟨hba,haS,hbT⟩
   have hAdisj:Disjoint A1 AB:=by
     rw [disjoint_left];intro ⟨a,b⟩ h1 h2
     simp only [A1,AB,mem_filter] at h1 h2
     exact lt_asymm h1.2.2.1 h2.2.2.1
   have hA1eq:A1.card=invTS.card:=by
     refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
     · intro ⟨a,b⟩ h;simp only [A1,invTS,mem_filter,mem_univ,true_and] at h⊢
       exact ⟨h.1,h.2.2.2,h.2.2.1,h.2.1⟩
     · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ h;cases h;rfl
     · intro ⟨a,b⟩ h;refine ⟨(b,a),?_,rfl⟩
       simp only [A1,invTS,mem_filter,mem_univ,true_and] at h⊢
       exact ⟨h.1,h.2.2.2,h.2.2.1,h.2.1⟩
   rw [hAu,card_union_of_disjoint hAdisj,hA1eq]
 have hcardB:B.card=invST.card+AB.card:=by
   let B1:=univ.filter fun p:Fin r×Fin r=>p.1< p.2∧σ p.2< σ p.1∧p.1∈S∧p.2∈T
   have hBu:B=B1∪AB:=by
     ext ⟨a,b⟩
     simp only [B,B1,AB,mem_union,mem_filter,mem_univ,true_and]
     constructor
     · rintro ⟨hsba,haS,hbT⟩
       have hne:a≠b:=fun h=>hd_ST_mem a haS (h▸hbT)
       rcases lt_or_gt_of_ne hne with h| h
       · exact Or.inl ⟨h,hsba,haS,hbT⟩
       · exact Or.inr ⟨h,hsba,haS,hbT⟩
     · rintro (⟨_,hsba,haS,hbT⟩| ⟨_,hsba,haS,hbT⟩)<;>exact ⟨hsba,haS,hbT⟩
   have hBdisj:Disjoint B1 AB:=by
     rw [disjoint_left];intro ⟨a,b⟩ h1 h2
     simp only [B1,AB,mem_filter] at h1 h2
     exact lt_asymm h1.2.1 h2.2.1
   have hB1eq:B1=invST:=by
     ext ⟨a,b⟩;simp only [B1,invST,mem_filter,mem_univ,true_and];tauto
   rw [hBu,card_union_of_disjoint hBdisj,hB1eq]
 rw [hcardAll,pow_add,pow_add,pow_add,hcardA,hcardB]
 have hsq:((-1:ℤ)^AB.card)*((-1:ℤ)^AB.card)=1:=by
   rw [←pow_add,←two_mul,pow_mul];norm_num
 calc (-1:ℤ)^invSS.card*(-1)^invTT.card*(-1)^invST.card*(-1)^invTS.card
     =(-1)^invSS.card*(-1)^invTT.card*(-1)^invTS.card*(-1)^invST.card* ((-1)^AB.card*(-1)^AB.card):=by rw [hsq,mul_one];ring
   _=(-1)^invSS.card*(-1)^invTT.card*((-1)^(invTS.card+AB.card))* ((-1)^(invST.card+AB.card)):=by rw [pow_add,pow_add];ring
private lemma zc {r k:ℕ} (σ:Perm (Fin r)) (S:Finset (Fin r))
   (hS:S.card=k) (a:Fin k):
   (((S.map σ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])) (ql σ S hS a):Fin r)= σ ((S.orderIsoOfFin hS a):Fin r):=by
 dsimp only [ql,trans_apply]
 exact congrArg Subtype.val (((S.map σ.toEmbedding).orderIsoOfFin _).apply_symm_apply _)
private lemma qX {r k:ℕ} (τ:Perm (Fin r))
   (S:Finset (Fin r)) (hS:S.card=k):
   ((qc τ S hS:ℤ))= (-1:ℤ)^(univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈S∧p.2∈S∧τ p.2< τ p.1).card:=by
 let eS:=S.orderIsoOfFin hS
 let eT:=(S.map τ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])
 let π:=ql τ S hS
 have hπ:∀a b:Fin k,π a< π b↔τ (eS a:Fin r)< τ (eS b:Fin r):=fun a b=>by
   have h1:(eT (π a):Fin r)=τ (eS a:Fin r):=zc τ S hS a
   have h2:(eT (π b):Fin r)=τ (eS b:Fin r):=zc τ S hS b
   rw [←h1,←h2]
   exact eT.lt_iff_lt.symm
 have hcard:(univ.filter fun p:Fin k×Fin k=>p.1< p.2∧π p.2< π p.1).card= (univ.filter fun p:Fin r×Fin r=>
       p.1< p.2∧p.1∈S∧p.2∈S∧τ p.2< τ p.1).card:=by
   refine card_bij (fun p _=>((eS p.1:Fin r),(eS p.2:Fin r))) ?_ ?_ ?_
   · intro ⟨a,b⟩ h
     simp only [mem_filter,mem_univ,true_and] at h⊢
     exact ⟨eS.lt_iff_lt.mpr h.1,(eS a).2,(eS b).2,(hπ b a).mp h.2⟩
   · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ h
     have h1:a₁=a₂:=eS.injective (Subtype.ext (Prod.mk.inj h).1)
     have h2:b₁=b₂:=eS.injective (Subtype.ext (Prod.mk.inj h).2)
     exact Prod.ext h1 h2
   · intro ⟨x,y⟩ h
     simp only [mem_filter,mem_univ,true_and] at h
     let a:=eS.symm ⟨x,h.2.1⟩
     let b:=eS.symm ⟨y,h.2.2.1⟩
     have ha:(eS a:Fin r)=x:=congrArg Subtype.val (eS.apply_symm_apply ⟨x,h.2.1⟩)
     have hb:(eS b:Fin r)=y:=congrArg Subtype.val (eS.apply_symm_apply ⟨y,h.2.2.1⟩)
     refine ⟨(a,b),?_,Prod.ext ha hb⟩
     simp only [mem_filter,mem_univ,true_and]
     rw [←ha,←hb] at h
     exact ⟨eS.lt_iff_lt.mp h.1,(hπ b a).mpr h.2.2.2⟩
 have hsign_inv:∀(π:Perm (Fin k)), ((Perm.sign π:ℤ))= (-1:ℤ)^(univ.filter fun p:Fin k×Fin k=>p.1< p.2∧π p.2< π p.1).card:=by
   intro π
   have hprod:((Perm.sign π:ℤ))= ∏p∈univ.filter (fun p:Fin k×Fin k=>p.1< p.2), if π p.2< π p.1 then (-1:ℤ) else 1:=by
     induction π using Perm.swap_induction_on with
     | one=>
       simp only [map_one,Units.val_one,Perm.coe_one,id_eq]
       symm
       refine prod_eq_one fun p hp=>?_
       have hlt:=(mem_filter.mp hp).2
       simp [not_lt.mpr (le_of_lt hlt)]
     | swap_mul π' a b hab ih=>
       rw [map_mul,Perm.sign_swap hab,Units.val_mul,Units.val_neg,Units.val_one, neg_one_mul,ih]
       let P:=univ.filter (fun p:Fin k×Fin k=>p.1< p.2)
       let sgn:Perm (Fin k)→ ℤ:=fun ρ=>
         ∏p∈P,if ρ p.2< ρ p.1 then (-1:ℤ) else 1
       suffices hflip:sgn (Equiv.swap a b*π')=-sgn π' by exact hflip.symm
       let V:Perm (Fin k)→ ℤ:=fun ρ=>∏p∈P,((ρ p.2:ℤ)-(ρ p.1:ℤ))
       have hV_eq:∀ρ:Perm (Fin k), V ρ=sgn ρ*∏p∈P,|((ρ p.2:ℤ)-(ρ p.1:ℤ))| :=fun ρ=>by
         dsimp only [V,sgn]
         rw [←prod_mul_distrib]
         refine prod_congr rfl fun p _=>?_
         split_ifs with hlt
         · have hlt':(ρ p.2:ℤ)<(ρ p.1:ℤ):=Int.ofNat_lt.mpr hlt
           rw [abs_of_neg (sub_neg.mpr hlt')];ring
         · have hle':(ρ p.1:ℤ)≤(ρ p.2:ℤ):=Int.ofNat_le.mpr (not_lt.mp hlt)
           rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hle')]
       have hV_ne:(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|)≠0:=by
         rw [prod_ne_zero_iff]
         intro p hp
         have hlt:=(mem_filter.mp hp).2
         have hne:π' p.2≠π' p.1:=fun h=>ne_of_gt hlt (π'.injective h)
         exact abs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne))
       have hVflip:V (Equiv.swap a b*π')=-V π':=by
         wlog hxy:π'⁻¹ a< π'⁻¹ b generalizing a b
         · have hne:π'⁻¹ a≠π'⁻¹ b:=fun h=>hab (π'⁻¹.injective h)
           have hlt:π'⁻¹ b< π'⁻¹ a:=lt_of_le_of_ne (not_lt.mp hxy) hne.symm
           rw [Equiv.swap_comm]
           exact this b a hab.symm hlt
         let x:=π'⁻¹ a
         let y:=π'⁻¹ b
         let τ:Perm (Fin k):=Equiv.swap x y
         have hτ_eq:∀z,(Equiv.swap a b*π') z=π' (τ z):=fun z=>by
           dsimp only [τ,x,y,Perm.mul_apply]
           by_cases hz1:z=π'⁻¹ a
           · subst hz1;simp
           · by_cases hz2:z=π'⁻¹ b
             · subst hz2;simp
             · have h1:π' z≠a:=fun h=>hz1 (by rw [←h];exact (π'.symm_apply_apply z).symm)
               have h2:π' z≠b:=fun h=>hz2 (by rw [←h];exact (π'.symm_apply_apply z).symm)
               rw [swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne hz1 hz2]
         have hxy_mem:(x,y)∈P:=mem_filter.mpr ⟨mem_univ _,hxy⟩
         dsimp only [V]
         rw [←mul_prod_erase _ _ hxy_mem,←mul_prod_erase _ _ hxy_mem]
         have hpair:(((Equiv.swap a b*π') y:ℤ)-((Equiv.swap a b*π') x:ℤ))= -(((π' y:ℤ)-(π' x:ℤ))):=by
           rw [hτ_eq,hτ_eq];simp [τ]
         rw [hpair,neg_mul]
         congr 1
         congr 1
         let Mid:=univ.filter fun i:Fin k=>x< i∧i< y
         let Pmid:=Mid.biUnion fun i=>{(x,i),(i,y)}
         let Prest:=(P.erase (x,y))\Pmid
         have hPmid_sub:Pmid⊆P.erase (x,y):=by
           intro p hp
           rcases mem_biUnion.mp hp with ⟨i,hi,hp'⟩
           have hi':=(mem_filter.mp hi).2
           simp only [mem_insert,mem_singleton] at hp'
           rcases hp' with rfl| rfl
           · exact mem_erase.mpr ⟨by intro h;cases h;exact ne_of_lt hi'.2 rfl, mem_filter.mpr ⟨mem_univ _,hi'.1⟩⟩
           · exact mem_erase.mpr ⟨by intro h;cases h;exact ne_of_lt hi'.1 rfl, mem_filter.mpr ⟨mem_univ _,hi'.2⟩⟩
         rw [←prod_sdiff hPmid_sub,←prod_sdiff hPmid_sub]
         have hRest:(∏p∈P.erase (x,y)\Pmid,(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ)))= ∏p∈P.erase (x,y)\Pmid,((π' p.2:ℤ)-(π' p.1:ℤ)):=by
           refine prod_bij (fun (p:Fin k×Fin k) _=>(τ p.1,τ p.2)) ?_ ?_ ?_ ?_
           · intro ⟨u,v⟩ hp
             have hmem:=(mem_sdiff.mp hp).1
             have hnot:=(mem_sdiff.mp hp).2
             have hne:(u,v)≠(x,y):=(mem_erase.mp hmem).1
             have hlt:u< v:=(mem_filter.mp (mem_erase.mp hmem).2).2
             have hnotmid:∀i,x< i→ i< y→ (u,v)≠(x,i)∧(u,v)≠(i,y):=by
               intro i h1 h2
               refine ⟨fun h=>hnot (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h1,h2⟩,by simp [h]⟩), fun h=>hnot (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h1,h2⟩,by simp [h]⟩)⟩
             have hτlt:τ u< τ v:=by
               by_cases hu:u=x
               · subst hu
                 have hvy:v≠y:=fun h=>hne (Prod.ext rfl h)
                 have hgv:y< v:=by
                   by_contra hle;exact (hnotmid v hlt (lt_of_le_of_ne (not_lt.mp hle) hvy)).1 rfl
                 dsimp only [τ]
                 rw [swap_apply_left,swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hgv)) (ne_of_gt hgv)]
                 exact hgv
               · by_cases hu2:u=y
                 · subst hu2
                   dsimp only [τ]
                   rw [swap_apply_right,swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hlt)) (ne_of_gt hlt)]
                   exact lt_trans hxy hlt
                 · by_cases hv:v=x
                   · subst hv
                     dsimp only [τ]
                     rw [swap_apply_of_ne_of_ne hu hu2,swap_apply_left]
                     exact lt_trans hlt hxy
                   · by_cases hv2:v=y
                     · subst hv2
                       have hux:u< x:=by
                        by_contra hle;exact (hnotmid u (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hu)) hlt).2 rfl
                       dsimp only [τ]
                       rw [swap_apply_of_ne_of_ne hu hu2,swap_apply_right]
                       exact hux
                     · dsimp only [τ]
                       rw [swap_apply_of_ne_of_ne hu hu2,swap_apply_of_ne_of_ne hv hv2]
                       exact hlt
             refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,hτlt⟩⟩,?_⟩
             · intro h
               have h1:u=y:=by have:=congrArg τ (Prod.mk.inj h).1;simpa [τ] using this
               have h2:v=x:=by have:=congrArg τ (Prod.mk.inj h).2;simpa [τ] using this
               omega
             · intro hmid
               rcases mem_biUnion.mp hmid with ⟨i,hi,hp'⟩
               have hi':=(mem_filter.mp hi).2
               have hi_ne:i≠x∧i≠y:=⟨ne_of_gt hi'.1,ne_of_lt hi'.2⟩
               simp only [mem_insert,mem_singleton] at hp'
               rcases hp' with h1| h1
               · have hu:u=y:=by
                   have:=congrArg τ (Prod.mk.inj h1).1;simpa [τ] using this
                 have hv:v=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).2
                   simpa [τ,swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                 omega
               · have hu:u=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).1
                   simpa [τ,swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                 have hv:v=x:=by
                   have:=congrArg τ (Prod.mk.inj h1).2;simpa [τ] using this
                 omega
           · intro p₁ _ p₂ _ h
             exact Prod.ext (τ.injective (Prod.mk.inj h).1) (τ.injective (Prod.mk.inj h).2)
           · intro q hq
             refine ⟨(τ q.1,τ q.2),?_,by simp [τ]⟩
             have hmem:=(mem_sdiff.mp hq).1
             have hnot:=(mem_sdiff.mp hq).2
             have hne:q≠(x,y):=(mem_erase.mp hmem).1
             have hlt:q.1< q.2:=(mem_filter.mp (mem_erase.mp hmem).2).2
             have hnotmid:∀i,x< i→ i< y→ q≠(x,i)∧q≠(i,y):=by
               intro i h1 h2
               refine ⟨fun h=>hnot (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h1,h2⟩,by simp [h]⟩), fun h=>hnot (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h1,h2⟩,by simp [h]⟩)⟩
             rcases q with ⟨u,v⟩
             dsimp only at hlt
             have hτlt:τ u< τ v:=by
               by_cases hu:u=x
               · subst hu
                 have hvy:v≠y:=fun h=>hne (Prod.ext rfl h)
                 have hgv:y< v:=by
                   by_contra hle;exact (hnotmid v hlt (lt_of_le_of_ne (not_lt.mp hle) hvy)).1 rfl
                 dsimp only [τ]
                 rw [swap_apply_left,swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hgv)) (ne_of_gt hgv)]
                 exact hgv
               · by_cases hu2:u=y
                 · subst hu2
                   dsimp only [τ]
                   rw [swap_apply_right,swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hlt)) (ne_of_gt hlt)]
                   exact lt_trans hxy hlt
                 · by_cases hv:v=x
                   · subst hv
                     dsimp only [τ]
                     rw [swap_apply_of_ne_of_ne hu hu2,swap_apply_left]
                     exact lt_trans hlt hxy
                   · by_cases hv2:v=y
                     · subst hv2
                       have hux:u< x:=by
                        by_contra hle;exact (hnotmid u (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hu)) hlt).2 rfl
                       dsimp only [τ]
                       rw [swap_apply_of_ne_of_ne hu hu2,swap_apply_right]
                       exact hux
                     · dsimp only [τ]
                       rw [swap_apply_of_ne_of_ne hu hu2,swap_apply_of_ne_of_ne hv hv2]
                       exact hlt
             refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,hτlt⟩⟩,?_⟩
             · intro h
               have h1:u=y:=by have:=congrArg τ (Prod.mk.inj h).1;simpa [τ] using this
               have h2:v=x:=by have:=congrArg τ (Prod.mk.inj h).2;simpa [τ] using this
               omega
             · intro hmid
               rcases mem_biUnion.mp hmid with ⟨i,hi,hp'⟩
               have hi':=(mem_filter.mp hi).2
               have hi_ne:i≠x∧i≠y:=⟨ne_of_gt hi'.1,ne_of_lt hi'.2⟩
               simp only [mem_insert,mem_singleton] at hp'
               rcases hp' with h1| h1
               · have hu:u=y:=by have:=congrArg τ (Prod.mk.inj h1).1;simpa [τ] using this
                 have hv:v=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).2
                   simpa [τ,swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                 omega
               · have hu:u=i:=by
                   have:=congrArg τ (Prod.mk.inj h1).1
                   simpa [τ,swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                 have hv:v=x:=by have:=congrArg τ (Prod.mk.inj h1).2;simpa [τ] using this
                 omega
           · intro p _;simp only [hτ_eq]
         have hMid:(∏p∈Pmid,(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ)))= ∏p∈Pmid,((π' p.2:ℤ)-(π' p.1:ℤ)):=by
           have hdisjMid:(Mid:Set (Fin k)).PairwiseDisjoint (fun i=>({(x,i),(i,y)}:Finset (Fin k×Fin k))):=by
             intro i₁ hi₁ i₂ hi₂ hne
             have h1:=(mem_filter.mp hi₁).2
             have h2:=(mem_filter.mp hi₂).2
             change Disjoint _ _
             rw [disjoint_left];intro p hp1 hp2
             simp only [mem_insert,mem_singleton] at hp1 hp2
             rcases hp1 with rfl| rfl<;>rcases hp2 with h| h
             · exact hne (Prod.mk.inj h).2
             · exact ne_of_lt h2.1 (Prod.mk.inj h).1
             · exact ne_of_lt h1.1 (Prod.mk.inj h).1.symm
             · exact hne (Prod.mk.inj h).1
           rw [prod_biUnion hdisjMid,prod_biUnion hdisjMid]
           refine prod_congr rfl fun i hi=>?_
           have hi':=(mem_filter.mp hi).2
           have hne_pair:(x,i)≠(i,y):=fun h=>ne_of_lt hi'.1 (Prod.mk.inj h).1
           rw [prod_pair hne_pair,prod_pair hne_pair]
           simp only [hτ_eq,τ,swap_apply_left,swap_apply_right, swap_apply_of_ne_of_ne (ne_of_gt hi'.1) (ne_of_lt hi'.2)]
           ring
         exact congrArg₂ (· * ·) hRest hMid
       have habs:(∏p∈P,|(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ))|)= ∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))| :=by
         let τ:Perm (Fin k):=π'⁻¹*Equiv.swap a b*π'
         have hτ:∀x,(Equiv.swap a b*π') x=π' (τ x):=fun x=>by
           simp [τ,Perm.mul_apply]
         refine prod_bij (fun (p:Fin k×Fin k) _=>if τ p.1< τ p.2 then (τ p.1,τ p.2) else (τ p.2,τ p.1))
           ?_ ?_ ?_ ?_
         · intro p hp
           have hne:τ p.1≠τ p.2:=fun h=>ne_of_lt (mem_filter.mp hp).2 (τ.injective h)
           simp only [P,mem_filter,mem_univ,true_and]
           split_ifs with h
           · exact h
           · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
         · intro p₁ hp₁ p₂ hp₂ heq
           have hne1:τ p₁.1≠τ p₁.2:=fun h=>ne_of_lt (mem_filter.mp hp₁).2 (τ.injective h)
           have hne2:τ p₂.1≠τ p₂.2:=fun h=>ne_of_lt (mem_filter.mp hp₂).2 (τ.injective h)
           split_ifs at heq with h1 h2
           · exact Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
           · exfalso
             have hfst:=τ.injective (congrArg Prod.fst heq)
             have hsnd:=τ.injective (congrArg Prod.snd heq)
             have hp1':=(mem_filter.mp hp₁).2
             have hp2':=(mem_filter.mp hp₂).2
             omega
           · exfalso
             have hfst:=τ.injective (congrArg Prod.fst heq)
             have hsnd:=τ.injective (congrArg Prod.snd heq)
             have hp1':=(mem_filter.mp hp₁).2
             have hp2':=(mem_filter.mp hp₂).2
             omega
           · exact Prod.ext (τ.injective (congrArg Prod.snd heq)) (τ.injective (congrArg Prod.fst heq))
         · intro q hq
           have hltq:=(mem_filter.mp hq).2
           have hne:τ⁻¹ q.1≠τ⁻¹ q.2:=fun h=>ne_of_lt hltq (τ⁻¹.injective h)
           rcases lt_or_gt_of_ne hne with h| h
           · refine ⟨(τ⁻¹ q.1,τ⁻¹ q.2),mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
             simp [hltq]
           · refine ⟨(τ⁻¹ q.2,τ⁻¹ q.1),mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
             simp [not_lt.mpr (le_of_lt hltq)]
         · intro p _
           simp only [hτ]
           split_ifs
           · rfl
           · exact abs_sub_comm _ _
       have hmul:sgn (Equiv.swap a b*π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|)= (-sgn π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|):=by
         calc sgn (Equiv.swap a b*π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|)
             =sgn (Equiv.swap a b*π')* (∏p∈P,|(((Equiv.swap a b*π') p.2:ℤ)-((Equiv.swap a b*π') p.1:ℤ))|):=by
               rw [habs]
           _=V (Equiv.swap a b*π'):=(hV_eq _).symm
           _=-V π':=hVflip
           _=(-sgn π')*(∏p∈P,|((π' p.2:ℤ)-(π' p.1:ℤ))|):=by rw [hV_eq,neg_mul]
       exact mul_right_cancel₀ hV_ne hmul
   rw [hprod]
   let P:=univ.filter (fun p:Fin k×Fin k=>p.1< p.2)
   let Q:=univ.filter (fun p:Fin k×Fin k=>p.1< p.2∧π p.2< π p.1)
   have hQP:Q⊆P:=fun p hp=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
   rw [←prod_sdiff hQP]
   have h1:(∏p∈P\Q,if π p.2< π p.1 then (-1:ℤ) else 1)=1:=
     prod_eq_one fun p hp=>by
       have hlt:=(mem_filter.mp (mem_sdiff.mp hp).1).2
       have hnot:¬(π p.2< π p.1):=fun h=>(mem_sdiff.mp hp).2
         (mem_filter.mpr ⟨mem_univ _,hlt,h⟩)
       rw [if_neg hnot]
   have h2:(∏p∈Q,if π p.2< π p.1 then (-1:ℤ) else 1)=(-1:ℤ)^Q.card:=by
     rw [←prod_const]
     exact prod_congr rfl fun p hp=>if_pos (mem_filter.mp hp).2.2
   rw [h1,one_mul,h2]
 rw [←hcard]
 exact hsign_inv π
private def permActEquiv {E V:Type} {r k:ℕ} (σ:Perm (Fin r)):
   TIdx E V r k≃TIdx E V r k where
 toFun:=permAct σ
 invFun:=permAct σ⁻¹
 left_inv f:=by apply Subtype.ext;funext t;simp [permAct]
 right_inv f:=by apply Subtype.ext;funext t;simp [permAct]
lemma pairT_permT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r j i:ℕ) (σ:Perm (Fin r))
   (u:TMod L E V r j) (v:TMod L E V r i):
   permT L σ (pairT L θ r j i u v)= pairT L θ r j i (permT L σ u) (permT L σ v):=by
 funext h
 dsimp only [permT,pairT,LinearMap.coe_mk,AddHom.coe_mk]
 rw [mul_sum]
 rw [←Equiv.sum_comp (permActEquiv σ⁻¹)]
 refine sum_congr rfl fun f _=>?_
 rw [mul_sum]
 rw [←Equiv.sum_comp (permActEquiv σ⁻¹)]
 refine sum_congr rfl fun g _=>?_
 dsimp only [permActEquiv,coe_fn_mk]
 have hprod_eq:(∏t:Fin r,Bcoeff L θ ((permAct σ⁻¹ f).1 t) ((permAct σ⁻¹ g).1 t) ((permAct σ⁻¹ h).1 t))= ∏t:Fin r,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t):=by
   change (∏t:Fin r,Bcoeff L θ (f.1 (σ t)) (g.1 (σ t)) (h.1 (σ t)))=_
   exact Equiv.prod_comp σ (fun t=>Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))
 rw [hprod_eq]
 by_cases hprod0:(∏t:Fin r,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))=0
 · simp [hprod0]
 · obtain ⟨hunion,hdisj⟩:=prod_Bcoeff_ne_zero_leftPos L θ f.1 g.1 h.1 hprod0
   have hsign_int:=inv_parity_disjoint_union σ⁻¹ (leftPos f.1) (leftPos g.1) hdisj
   have hkosz_h:=qX σ⁻¹ (leftPos h.1) h.2
   have hkosz_f:=qX σ⁻¹ (leftPos f.1) f.2
   have hkosz_g:=qX σ⁻¹ (leftPos g.1) g.2
   conv_rhs at hkosz_h=>rw [hunion]
   have hint_f:(univ.filter fun p:Fin r×Fin r=>
       p.2< p.1∧p.1∈leftPos f.1∧p.2∈leftPos g.1).card=qo f.1 g.1:=by
     congr 1;ext ⟨a,b⟩;simp [leftPos]
   have hint_perm:(univ.filter fun p:Fin r×Fin r=>
       σ⁻¹ p.2< σ⁻¹ p.1∧p.1∈leftPos f.1∧p.2∈leftPos g.1).card= qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1:=by
     refine card_bij (fun p _=>(σ⁻¹ p.1,σ⁻¹ p.2)) ?_ ?_ ?_
     · intro ⟨a,b⟩ hp
       simp only [mem_filter,mem_univ,true_and,leftPos] at hp⊢
       refine ⟨hp.1,?_,?_⟩
       · change (f.1 (σ (σ⁻¹ a))).isLeft=true;simpa using hp.2.1
       · change (g.1 (σ (σ⁻¹ b))).isLeft=true;simpa using hp.2.2
     · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ heq
       exact Prod.ext (σ⁻¹.injective (Prod.mk.inj heq).1) (σ⁻¹.injective (Prod.mk.inj heq).2)
     · intro ⟨a,b⟩ hp
       refine ⟨(σ a,σ b),?_,by simp⟩
       simp only [mem_filter,mem_univ,true_and,leftPos] at hp⊢
       simpa [permAct] using hp
   have huSign:∀s:ℤˣ,qr L s=((s:ℤ):L):=fun s=>by
     rcases Int.units_eq_one_or s with rfl| rfl<;>simp [qr]
   have hcast:=congrArg (Int.cast (R:=L)) hsign_int
   simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at hcast
   rw [←hkosz_h,←hkosz_f,←hkosz_g,hint_f,hint_perm] at hsign_int
   have hcast':=congrArg (Int.cast (R:=L)) hsign_int
   simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at hcast'
   rw [huSign,huSign,huSign]
   dsimp only [qi]
   have hsq:((-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1)* ((-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1)=1:=by
     rw [←pow_add,←two_mul,pow_mul];norm_num
   have hrel:((qc σ⁻¹ (leftPos h.1) h.2:ℤ):L)* (-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1= (-1:L)^qo f.1 g.1* ((qc σ⁻¹ (leftPos f.1) f.2:ℤ):L)* ((qc σ⁻¹ (leftPos g.1) g.2:ℤ):L):=by
     rw [hcast']
     calc ((qc σ⁻¹ (leftPos f.1) f.2:ℤ):L)* ((qc σ⁻¹ (leftPos g.1) g.2:ℤ):L)* (-1:L)^qo f.1 g.1* (-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1* (-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1
         =(-1:L)^qo f.1 g.1* ((qc σ⁻¹ (leftPos f.1) f.2:ℤ):L)* ((qc σ⁻¹ (leftPos g.1) g.2:ℤ):L)* ((-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1* (-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1):=by ring
       _=_:=by rw [hsq,mul_one]
   calc ((qc σ⁻¹ (leftPos h.1) h.2:ℤ):L)* ((-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1* (∏t:Fin r,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* u (permAct σ⁻¹ f)*v (permAct σ⁻¹ g))
       =(((qc σ⁻¹ (leftPos h.1) h.2:ℤ):L)* (-1:L)^qo (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1)* (∏t:Fin r,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* u (permAct σ⁻¹ f)*v (permAct σ⁻¹ g):=by ring
     _=_:=by rw [hrel];ring
def pairSym {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r j i:ℕ):
   SymMod L E V r j→ₗ[L] SymMod L E V r i→ₗ[L] SymMod L E V r (i+j) where
 toFun u:=
   {toFun:=fun v=>
       ⟨pairT L θ r j i u.1 v.1,fun σ=>by
         rw [pairT_permT,u.2 σ,v.2 σ]⟩
    map_add':=fun v₁ v₂=>Subtype.ext (funext fun h=>by
       change (∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))= (∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))+(∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))
       rw [←sum_add_distrib]
       refine sum_congr rfl fun f _=>?_
       rw [←sum_add_distrib]
       refine sum_congr rfl fun g _=>by
         change _*(v₁.1 g+v₂.1 g)=_;ring)
    map_smul':=fun c v=>Subtype.ext (funext fun h=>by
       change (∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))= c*(∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))
       rw [mul_sum]
       refine sum_congr rfl fun f _=>?_
       rw [mul_sum]
       refine sum_congr rfl fun g _=>by
         change _*(c*v.1 g)=_;ring)}
 map_add' u₁ u₂:=LinearMap.ext fun v=>Subtype.ext (funext fun h=>by
   change (∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))= (∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))+(∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))
   rw [←sum_add_distrib]
   refine sum_congr rfl fun f _=>?_
   rw [←sum_add_distrib]
   refine sum_congr rfl fun g _=>by
     change _*(u₁.1 f+u₂.1 f)*v.1 g=_;ring)
 map_smul' c u:=LinearMap.ext fun v=>Subtype.ext (funext fun h=>by
   change (∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))= c*(∑f:TIdx E V r j,∑g:TIdx E V r i,(_:L))
   rw [mul_sum]
   refine sum_congr rfl fun f _=>?_
   rw [mul_sum]
   refine sum_congr rfl fun g _=>by
     change _*(c*u.1 f)*v.1 g=_;ring)
lemma qM {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r j i:ℕ)
   (u:SymMod L E V (r+1) j) (v:SymMod L E V (r+1) i):
   qR L θ r (i+j) (pairSym L θ (r+1) j i u v)=0:=by
 apply Subtype.ext;funext h
 change∑v₀:V,θ v₀* (∑f:TIdx E V (r+1) j,∑g:TIdx E V (r+1) i, qi L f.1 g.1* (∏t:Fin (r+1),Bcoeff L θ (f.1 t) (g.1 t) ((qe h v₀).1 t))* u.1 f*v.1 g)=0
 simp_rw [mul_sum]
 rw [sum_comm]
 refine sum_eq_zero fun f _=>?_
 rw [sum_comm]
 refine sum_eq_zero fun g _=>?_
 have hfact:∀v₀:V, θ v₀*(qi L f.1 g.1* (∏t:Fin (r+1),Bcoeff L θ (f.1 t) (g.1 t) ((qe h v₀).1 t))* u.1 f*v.1 g)= (qi L f.1 g.1* (∏t:Fin r,Bcoeff L θ (f.1 t.castSucc) (g.1 t.castSucc) (h.1 t))* u.1 f*v.1 g)* (θ v₀*Bcoeff L θ (f.1 (Fin.last r)) (g.1 (Fin.last r)) (Sum.inr v₀)):=by
   intro v₀
   rw [Fin.prod_univ_castSucc]
   have hsn:∀t:Fin r,(qe h v₀).1 t.castSucc=h.1 t:=fun t=>by
     simp [qe]
   have hlast:(qe h v₀).1 (Fin.last r)=Sum.inr v₀:=by simp [qe]
   simp_rw [hsn,hlast];ring
 simp_rw [hfact]
 rw [←mul_sum,Bcoeff_contract_sum,mul_zero]
lemma pairSym_natural [Algebra ℂ L] {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁)
   (r j i:ℕ) (u:SymMod L E₁ V₁ r j) (v:SymMod L E₁ V₁ r i):
   mapSym L fE fV r (i+j) (pairSym L θ₁ r j i u v)= pairSym L θ₂ r j i (mapSym L fE fV r j u) (mapSym L fE fV r i v):=by
 apply Subtype.ext;funext h'
 have hmap_val:∀{k:ℕ} (w:TMod L E₁ V₁ r k) (q':TIdx E₂ V₂ r k), mapT L fE fV r k w q'= ∑q:TIdx E₁ V₁ r k,(∏t:Fin r,qk L fE fV (q'.1 t) (q.1 t))*w q:=by
   intro k w q';rfl
 change mapT L fE fV r (i+j) (pairT L θ₁ r j i u.1 v.1) h'= pairT L θ₂ r j i (mapT L fE fV r j u.1) (mapT L fE fV r i v.1) h'
 rw [hmap_val]
 dsimp only [pairT]
 simp_rw [mul_sum]
 rw [sum_comm]
 conv_lhs=>arg 2;ext f;rw [sum_comm]
 have hRHS:(∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i, qi L f'.1 g'.1* (∏t:Fin r,Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))* mapT L fE fV r j u.1 f'*mapT L fE fV r i v.1 g')= ∑f:TIdx E₁ V₁ r j,∑g:TIdx E₁ V₁ r i, (∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i, qi L f'.1 g'.1* (∏t:Fin r,qk L fE fV (f'.1 t) (f.1 t)* qk L fE fV (g'.1 t) (g.1 t)* Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)))*u.1 f*v.1 g:=by
   let F:TIdx E₂ V₂ r j→ TIdx E₂ V₂ r i→ TIdx E₁ V₁ r j→ TIdx E₁ V₁ r i→ L:=
     fun f' g' f g=>
       (qi L f'.1 g'.1*(∏t:Fin r,Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)))* ((∏t:Fin r,qk L fE fV (f'.1 t) (f.1 t))*u.1 f)* ((∏t:Fin r,qk L fE fV (g'.1 t) (g.1 t))*v.1 g)
   have h1:(∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i, qi L f'.1 g'.1* (∏t:Fin r,Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))* mapT L fE fV r j u.1 f'*mapT L fE fV r i v.1 g')= ∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i,∑f:TIdx E₁ V₁ r j,∑g:TIdx E₁ V₁ r i, F f' g' f g:=by
     simp_rw [hmap_val,mul_sum,sum_mul]
     exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_comm
   have hswap:(∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i,∑f:TIdx E₁ V₁ r j,∑g:TIdx E₁ V₁ r i, F f' g' f g)= ∑f:TIdx E₁ V₁ r j,∑g:TIdx E₁ V₁ r i,∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i, F f' g' f g:=by
     calc (∑f',∑g',∑f,∑g,F f' g' f g)
         =∑f',∑f,∑g',∑g,F f' g' f g:=sum_congr rfl fun _ _=>sum_comm
       _=∑f,∑f',∑g',∑g,F f' g' f g:=sum_comm
       _=∑f,∑f',∑g,∑g',F f' g' f g:=
           sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_comm
       _=∑f,∑g,∑f',∑g',F f' g' f g:=sum_congr rfl fun _ _=>sum_comm
   rw [h1,hswap]
   refine sum_congr rfl fun f _=>sum_congr rfl fun g _=>?_
   simp_rw [sum_mul]
   refine sum_congr rfl fun f' _=>sum_congr rfl fun g' _=>?_
   dsimp only [F];simp only [prod_mul_distrib];ring
 rw [hRHS]
 refine sum_congr rfl fun f _=>sum_congr rfl fun g _=>?_
 have hL:(∑h:TIdx E₁ V₁ r (i+j), (∏t:Fin r,qk L fE fV (h'.1 t) (h.1 t))* (qi L f.1 g.1* (∏t:Fin r,Bcoeff L θ₁ (f.1 t) (g.1 t) (h.1 t))*u.1 f*v.1 g))= qi L f.1 g.1* (∑h:Fin r→ E₁⊕V₁, ∏t:Fin r,qk L fE fV (h'.1 t) (h t)*Bcoeff L θ₁ (f.1 t) (g.1 t) (h t))* u.1 f*v.1 g:=by
   have hsub:(∑h:Fin r→ E₁⊕V₁, ∏t:Fin r,qk L fE fV (h'.1 t) (h t)*Bcoeff L θ₁ (f.1 t) (g.1 t) (h t))= ∑h:TIdx E₁ V₁ r (i+j), ∏t:Fin r,qk L fE fV (h'.1 t) (h.1 t)*Bcoeff L θ₁ (f.1 t) (g.1 t) (h.1 t):=by
     symm
     refine sum_bij_ne_zero (fun h _ _=>h.1) (fun _ _ _=>mem_univ _)
       (fun _ _ _ _ _ _ h=>Subtype.ext h) ?_ (fun _ _ _=>rfl)
     intro h _ hne
     have hcard:(leftPos h).card=i+j:=by
       have hleft:∀t:Fin r,(h t).isLeft=(h'.1 t).isLeft:=fun t=>by
         have ht:qk L fE fV (h'.1 t) (h t)≠0:=fun hz=>
           hne (prod_eq_zero (mem_univ t) (by rw [hz,zero_mul]))
         cases h1:h'.1 t<;>cases h2:h t<;>simp [qk,h1,h2] at ht⊢
       have hl:leftPos h=leftPos h'.1:=by ext t;simp [leftPos,hleft]
       rw [hl,h'.2]
     exact ⟨⟨h,hcard⟩,mem_univ _,hne,rfl⟩
   rw [hsub,mul_sum,sum_mul,sum_mul]
   refine sum_congr rfl fun h _=>?_
   rw [prod_mul_distrib];ring
 have hR_collapse:(∑f':TIdx E₂ V₂ r j,∑g':TIdx E₂ V₂ r i, qi L f'.1 g'.1* (∏t:Fin r,qk L fE fV (f'.1 t) (f.1 t)* qk L fE fV (g'.1 t) (g.1 t)* Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)))= qi L f.1 g.1* ∑f':Fin r→ E₂⊕V₂,∑g':Fin r→ E₂⊕V₂, ∏t:Fin r,qk L fE fV (f' t) (f.1 t)* qk L fE fV (g' t) (g.1 t)* Bcoeff L θ₂ (f' t) (g' t) (h'.1 t):=by
   have hinner:∀(f':Fin r→ E₂⊕V₂) (g':Fin r→ E₂⊕V₂), (∏t:Fin r,qk L fE fV (f' t) (f.1 t)* qk L fE fV (g' t) (g.1 t)* Bcoeff L θ₂ (f' t) (g' t) (h'.1 t))≠0→ (leftPos f'=leftPos f.1∧leftPos g'=leftPos g.1):=by
     intro f' g' hne
     constructor<;>(ext t;simp only [leftPos,mem_filter,mem_univ,true_and])
     · have ht:qk L fE fV (f' t) (f.1 t)≠0:=fun hz=>
         hne (prod_eq_zero (mem_univ t) (by rw [hz,zero_mul,zero_mul]))
       cases h1:f' t<;>cases h2:f.1 t<;>simp [qk,h1,h2] at ht⊢
     · have ht:qk L fE fV (g' t) (g.1 t)≠0:=fun hz=>
         hne (prod_eq_zero (mem_univ t) (by rw [hz,mul_zero,zero_mul]))
       cases h1:g' t<;>cases h2:g.1 t<;>simp [qk,h1,h2] at ht⊢
   have hsign_eq:∀(f':TIdx E₂ V₂ r j) (g':TIdx E₂ V₂ r i), qi L f'.1 g'.1* (∏t:Fin r,qk L fE fV (f'.1 t) (f.1 t)* qk L fE fV (g'.1 t) (g.1 t)* Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))= qi L f.1 g.1* (∏t:Fin r,qk L fE fV (f'.1 t) (f.1 t)* qk L fE fV (g'.1 t) (g.1 t)* Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)):=by
     intro f' g'
     by_cases h0:(∏t:Fin r,qk L fE fV (f'.1 t) (f.1 t)* qk L fE fV (g'.1 t) (g.1 t)*Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))=0
     · simp [h0]
     · obtain ⟨hf',hg'⟩:=hinner f'.1 g'.1 h0
       congr 1;dsimp only [qi,qo];congr 2
       ext ⟨a,b⟩
       have ha:(f'.1 a).isLeft=(f.1 a).isLeft:=by
         have:=Finset.ext_iff.mp hf' a;simpa [leftPos] using this
       have hb:(g'.1 b).isLeft=(g.1 b).isLeft:=by
         have:=Finset.ext_iff.mp hg' b;simpa [leftPos] using this
       simp [ha,hb]
   simp_rw [hsign_eq,←mul_sum]
   congr 1
   have hsub:∀f':Fin r→ E₂⊕V₂, (∑g':Fin r→ E₂⊕V₂,∏t:Fin r,qk L fE fV (f' t) (f.1 t)* qk L fE fV (g' t) (g.1 t)*Bcoeff L θ₂ (f' t) (g' t) (h'.1 t))= ∑g':TIdx E₂ V₂ r i,∏t:Fin r,qk L fE fV (f' t) (f.1 t)* qk L fE fV (g'.1 t) (g.1 t)*Bcoeff L θ₂ (f' t) (g'.1 t) (h'.1 t):=by
     intro f';symm
     refine sum_bij_ne_zero (fun g' _ _=>g'.1) (fun _ _ _=>mem_univ _)
       (fun _ _ _ _ _ _ h=>Subtype.ext h) ?_ (fun _ _ _=>rfl)
     intro g' _ hne
     exact ⟨⟨g',(hinner f' g' hne).2▸g.2⟩,mem_univ _,hne,rfl⟩
   simp_rw [hsub]
   refine sum_bij_ne_zero (fun f' _ _=>f'.1) (fun _ _ _=>mem_univ _)
     (fun _ _ _ _ _ _ h=>Subtype.ext h) ?_ (fun _ _ _=>rfl)
   intro f' _ hne
   obtain ⟨g',_,hg'⟩:=exists_ne_zero_of_sum_ne_zero hne
   exact ⟨⟨f',(hinner f' g'.1 hg').1▸f.2⟩,mem_univ _,hne,rfl⟩
 rw [hL,hR_collapse]
 congr 3
 rw [←Fintype.prod_sum (fun t z=>qk L fE fV (h'.1 t) z*Bcoeff L θ₁ (f.1 t) (g.1 t) z)]
 have hRHS_prod:(∑f':Fin r→ E₂⊕V₂,∑g':Fin r→ E₂⊕V₂, ∏t:Fin r,qk L fE fV (f' t) (f.1 t)* qk L fE fV (g' t) (g.1 t)*Bcoeff L θ₂ (f' t) (g' t) (h'.1 t))= ∏t:Fin r,∑x':E₂⊕V₂,∑y':E₂⊕V₂, qk L fE fV x' (f.1 t)*qk L fE fV y' (g.1 t)*Bcoeff L θ₂ x' y' (h'.1 t):=by
   have h1:∀f':Fin r→ E₂⊕V₂, (∑g':Fin r→ E₂⊕V₂,∏t:Fin r,qk L fE fV (f' t) (f.1 t)* qk L fE fV (g' t) (g.1 t)*Bcoeff L θ₂ (f' t) (g' t) (h'.1 t))= ∏t:Fin r,∑y':E₂⊕V₂,qk L fE fV (f' t) (f.1 t)* qk L fE fV y' (g.1 t)*Bcoeff L θ₂ (f' t) y' (h'.1 t):=fun f'=>
     (Fintype.prod_sum (fun t y'=>qk L fE fV (f' t) (f.1 t)* qk L fE fV y' (g.1 t)*Bcoeff L θ₂ (f' t) y' (h'.1 t))).symm
   simp_rw [h1]
   exact (Fintype.prod_sum (fun t x'=>∑y':E₂⊕V₂,qk L fE fV x' (f.1 t)* qk L fE fV y' (g.1 t)*Bcoeff L θ₂ x' y' (h'.1 t))).symm
 rw [hRHS_prod]
 exact prod_congr rfl fun t _=>Bcoeff_natural L fE fV θ₁ θ₂ hθ (f.1 t) (g.1 t) (h'.1 t)
lemma Bcoeff_leibniz_slot {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (θ:V→ L) (hθφ:∀e:E,∑v:V,θ v*φ v e=0)
   (x y:E⊕V) (z:E⊕V):
   (match z with
     | Sum.inl _=>(0:L)
     | Sum.inr vz=>∑e:E,φ vz e*Bcoeff L θ x y (Sum.inl e))= (match x with
     | Sum.inl ex=>∑v:V,φ v ex*Bcoeff L θ (Sum.inr v) y z
     | Sum.inr _=>(0:L))+ (if x.isLeft then (-1:L) else 1)* (match y with
       | Sum.inl ey=>∑v:V,φ v ey*Bcoeff L θ x (Sum.inr v) z
       | Sum.inr _=>(0:L)):=by
 cases x with
 | inl ex=>
   cases y with
   | inl ey=>
     cases z with
     | inl ez=>
       simp only [Sum.isLeft_inl,↓reduceIte,Bcoeff,mul_ite,mul_zero,mul_neg]
       split_ifs with h1 h2
       · calc (0:L)=-(∑v:V,θ v*φ v ex)+(-1)*(∑v:V,θ v*φ v ey):=by
               rw [hθφ ex,hθφ ey];ring
           _=_:=by
               refine congrArg₂ (· + ·) ?_ ?_
               · rw [←sum_neg_distrib];refine sum_congr rfl fun v _=>by ring
               · congr 1;refine sum_congr rfl fun v _=>by ring
       · simp only [sum_const_zero,mul_zero,add_zero]
         calc (0:L)=-(∑v:V,θ v*φ v ex):=by rw [hθφ ex,neg_zero]
           _=∑v:V,-(φ v ex*θ v):=by
               rw [←sum_neg_distrib];refine sum_congr rfl fun v _=>by ring
       · simp only [sum_const_zero,zero_add]
         calc (0:L)=(-1:L)*∑v:V,θ v*φ v ey:=by rw [hθφ ey,mul_zero]
           _=(-1:L)*∑v:V,φ v ey*θ v:=by
               congr 1;refine sum_congr rfl fun v _=>by ring
       · simp
     | inr vz=>
       simp [Bcoeff]
   | inr vy=>
     cases z with
     | inl ez=>simp [Bcoeff]
     | inr vz=>
       simp only [Bcoeff,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte, mul_sub,sum_sub_distrib,add_zero]
       have h1:(∑v:V,if vz=v then φ v ex*θ vy else 0)=φ vz ex*θ vy:=by
         simp
       have h2:(∑v:V,if vz=vy then φ v ex*θ v else 0)=0:=by
         split_ifs
         · calc∑v:V,φ v ex*θ v=∑v:V,θ v*φ v ex:=
                 sum_congr rfl fun v _=>mul_comm _ _
             _=0:=hθφ ex
         · simp
       rw [h1,h2,sub_zero]
 | inr vx=>
   cases y with
   | inl ey=>
     cases z with
     | inl ez=>simp [Bcoeff]
     | inr vz=>
       simp only [Sum.isLeft_inr,Bool.false_eq_true,↓reduceIte,one_mul,zero_add, Bcoeff,mul_ite,mul_zero,sum_ite_eq',mem_univ,mul_sub, sum_sub_distrib,mul_neg]
       have h1:(∑v:V,if vz=vx then φ v ey*θ v else 0)=0:=by
         split_ifs
         · calc∑v:V,φ v ey*θ v=∑v:V,θ v*φ v ey:=
                 sum_congr rfl fun v _=>mul_comm _ _
             _=0:=hθφ ey
         · simp
       have h2:(∑v:V,if vz=v then φ v ey*θ vx else 0)=φ vz ey*θ vx:=by
         simp
       rw [h1,h2];ring
   | inr vy=>
     cases z<;>simp [Bcoeff]
private lemma sum_updateLeft_reindex {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r j':ℕ} (s:Fin r) (F:TIdx E V r (j'+1)→ V→ E→ L):
   (∑f':TIdx E V r j',match hs:f'.1 s with
     | Sum.inl _=>(0:L)
     | Sum.inr vx=>∑ex:E,F (qb f' s (by rw [hs];simp) ex) vx ex)= ∑f:TIdx E V r (j'+1),match _hs:f.1 s with
     | Sum.inl ex=>∑vx:V,F f vx ex
     | Sum.inr _=>(0:L):=by
 let A:Finset (TIdx E V r j'×E):=univ.filter fun p=>(p.1.1 s).isLeft=false
 let B:Finset (TIdx E V r (j'+1)×V):=univ.filter fun q=>(q.1.1 s).isLeft=true
 have hLHS:(∑f':TIdx E V r j',match hs:f'.1 s with
     | Sum.inl _=>(0:L)
     | Sum.inr vx=>∑ex:E,F (qb f' s (by rw [hs];simp) ex) vx ex)= ∑p∈A,match hs:p.1.1 s with
       | Sum.inl _=>(0:L)
       | Sum.inr vx=>F (qb p.1 s (by rw [hs];simp) p.2) vx p.2:=by
   have h1:(∑f':TIdx E V r j',match hs:f'.1 s with
       | Sum.inl _=>(0:L)
       | Sum.inr vx=>∑ex:E,F (qb f' s (by rw [hs];simp) ex) vx ex)= ∑f':TIdx E V r j',∑ex:E,match hs:f'.1 s with
         | Sum.inl _=>(0:L)
         | Sum.inr vx=>F (qb f' s (by rw [hs];simp) ex) vx ex:=
     sum_congr rfl fun f' _=>by
       split
       · rename_i e hs;simp
       · rename_i vx hs;refine sum_congr rfl fun ex _=>by simp
   rw [h1,←sum_product',univ_product_univ]
   symm
   refine sum_subset (filter_subset _ _) fun p _ hnot=>?_
   have hL:(p.1.1 s).isLeft=true:=by
     have:=mt (fun h=>mem_filter.mpr ⟨mem_univ p,h⟩) hnot
     cases hb:(p.1.1 s).isLeft<;>simp_all
   split
   · rfl
   · rename_i vx hs;simp [hs] at hL
 have hRHS:(∑f:TIdx E V r (j'+1),match _hs:f.1 s with
     | Sum.inl ex=>∑vx:V,F f vx ex
     | Sum.inr _=>(0:L))= ∑q∈B,match _hs:q.1.1 s with
       | Sum.inl ex=>F q.1 q.2 ex
       | Sum.inr _=>(0:L):=by
   have h1:(∑f:TIdx E V r (j'+1),match _hs:f.1 s with
       | Sum.inl ex=>∑vx:V,F f vx ex
       | Sum.inr _=>(0:L))= ∑f:TIdx E V r (j'+1),∑vx:V,match _hs:f.1 s with
         | Sum.inl ex=>F f vx ex
         | Sum.inr _=>(0:L):=
     sum_congr rfl fun f _=>by
       split
       · rename_i ex hs;refine sum_congr rfl fun vx _=>by simp
       · rename_i v hs;simp
   rw [h1,←sum_product',univ_product_univ]
   symm
   refine sum_subset (filter_subset _ _) fun q _ hnot=>?_
   have hR:(q.1.1 s).isLeft=false:=by
     have:=mt (fun h=>mem_filter.mpr ⟨mem_univ q,h⟩) hnot
     cases hb:(q.1.1 s).isLeft<;>simp_all
   split
   · rename_i ex hs;simp [hs] at hR
   · rfl
 rw [hLHS,hRHS]
 refine sum_bij
   (fun p hp=>
     let hf':(p.1.1 s).isLeft=false:=(mem_filter.mp hp).2
     (qb p.1 s (by rw [hf'];simp) p.2, match hs:p.1.1 s with
      | Sum.inr vx=>vx
      | Sum.inl _=>(by simp [hs] at hf':False).elim))
   ?_ ?_ ?_ ?_
 · intro p hp
   refine mem_filter.mpr ⟨mem_univ _,?_⟩
   simp [qb]
 · intro p₁ hp₁ p₂ hp₂ heq
   have h1:=(mem_filter.mp hp₁).2
   have h2:=(mem_filter.mp hp₂).2
   have hfst:=Prod.mk.inj heq|>.1
   have hsnd:=Prod.mk.inj heq|>.2
   have he_eq:p₁.2=p₂.2:=by
     have:=congrFun (congrArg Subtype.val hfst) s
     simp only [qb,Function.update_self] at this
     exact Sum.inl.inj this
   have hf_eq:p₁.1=p₂.1:=by
     apply Subtype.ext;funext t
     by_cases ht:t=s
     · subst ht
       have hv1:∃v1,p₁.1.1 t=Sum.inr v1:=by
         cases h:p₁.1.1 t with
         | inl _=>simp [h] at h1
         | inr v1=>exact ⟨v1,rfl⟩
       have hv2:∃v2,p₂.1.1 t=Sum.inr v2:=by
         cases h:p₂.1.1 t with
         | inl _=>simp [h] at h2
         | inr v2=>exact ⟨v2,rfl⟩
       rcases hv1 with ⟨v1,hs1⟩;rcases hv2 with ⟨v2,hs2⟩
       split at hsnd
       · rename_i v1' h1';rw [hs1] at h1';cases h1'
         split at hsnd
         · rename_i v2' h2';rw [hs2] at h2';cases h2';rw [hs1,hs2,hsnd]
         · rename_i _ h2';simp [h2'] at h2
       · rename_i _ h1';simp [h1'] at h1
     · have:=congrFun (congrArg Subtype.val hfst) t
       simpa [qb,Function.update_of_ne ht] using this
   exact Prod.ext hf_eq he_eq
 · intro q hq
   have hqL:(q.1.1 s).isLeft=true:=(mem_filter.mp hq).2
   let ex:E:=match hs:q.1.1 s with
     | Sum.inl e=>e
     | Sum.inr _=>(by simp [hs] at hqL:False).elim
   let f':TIdx E V r j':=qq q.1 s hqL q.2
   refine ⟨(f',ex),mem_filter.mpr ⟨mem_univ _,by simp [f',qq]⟩,?_⟩
   apply Prod.ext
   · apply Subtype.ext;funext t
     by_cases ht:t=s
     · subst ht
       simp only [qb,Function.update_self]
       dsimp only [ex]
       split
       · rename_i e hs;exact hs.symm
       · rename_i _ hs;simp [hs] at hqL
     · simp [f',qb,qq,Function.update_of_ne ht]
   · dsimp only
     split
     · rename_i vx hfx
       have hself:(f'.1 s)=Sum.inr q.2:=by simp [f',qq]
       rw [hself] at hfx;exact (Sum.inr.inj hfx).symm
     · rename_i _ hfx
       have hself:(f'.1 s)=Sum.inr q.2:=by simp [f',qq]
       rw [hself] at hfx;cases hfx
 · intro p hp
   have hf':(p.1.1 s).isLeft=false:=(mem_filter.mp hp).2
   split
   · rename_i _ hs;simp [hs] at hf'
   · rename_i vx hs
     dsimp only
     have hupd:(qb p.1 s (by rw [hf'];simp) p.2).1 s=Sum.inl p.2:=by simp [qb]
     split
     · rename_i ex' hupd'
       rw [hupd] at hupd';cases hupd'
       have hvx:(match hs':p.1.1 s with
           | Sum.inr vx'=>vx'
           | Sum.inl _=>(by simp [hs'] at hf':False).elim)=vx:=by
         split
         · rename_i vx' hs';rw [hs] at hs';exact (Sum.inr.inj hs').symm
         · rename_i _ hs';simp [hs'] at hf'
       rw [hvx]
     · rename_i _ hupd';rw [hupd] at hupd';cases hupd'
private lemma interleaveCount_updateLeft_left {E V:Type} {r j':ℕ}
   (f':TIdx E V r j') (s:Fin r) (hs:¬(f'.1 s).isLeft=true) (ex:E)
   (g:Fin r→ E⊕V):
   qo (qb f' s hs ex).1 g= qo f'.1 g+ (univ.filter fun t:Fin r=>t< s∧(g t).isLeft=true).card:=by
 let S1:=univ.filter fun p:Fin r×Fin r=>
   p.2< p.1∧((qb f' s hs ex).1 p.1).isLeft=true∧(g p.2).isLeft=true
 let S0:=univ.filter fun p:Fin r×Fin r=>
   p.2< p.1∧(f'.1 p.1).isLeft=true∧(g p.2).isLeft=true
 let Snew:=univ.filter fun p:Fin r×Fin r=>
   p.1=s∧p.2< s∧(g p.2).isLeft=true
 have hpart:S1=S0∪Snew:=by
   ext ⟨a,b⟩
   simp only [S1,S0,Snew,mem_union,mem_filter,mem_univ,true_and]
   by_cases ha:a=s
   · subst ha;simp [qb,hs]
   · simp [qb,ha]
 have hdisj:Disjoint S0 Snew:=by
   rw [disjoint_left];intro ⟨a,b⟩ h0 hn
   simp only [S0,Snew,mem_filter] at h0 hn
   rw [hn.2.1] at h0;exact hs h0.2.2.1
 have hcard_new:Snew.card=(univ.filter fun t:Fin r=>t< s∧(g t).isLeft=true).card:=by
   refine card_bij (fun p _=>p.2) ?_ ?_ ?_
   · intro ⟨a,b⟩ h;simp only [Snew,mem_filter,mem_univ,true_and] at h⊢;exact h.2
   · intro ⟨a₁,b₁⟩ h1 ⟨a₂,b₂⟩ h2 heq
     simp only [Snew,mem_filter] at h1 h2
     exact Prod.ext (h1.2.1.trans h2.2.1.symm) heq
   · intro t ht;refine ⟨(s,t),?_,rfl⟩
     simp only [Snew,mem_filter,mem_univ,true_and] at ht⊢;exact ht
 change S1.card=S0.card+_
 rw [hpart,card_union_of_disjoint hdisj,hcard_new]
private lemma interleaveCount_updateLeft_right {E V:Type} {r i':ℕ}
   (f:Fin r→ E⊕V) (g':TIdx E V r i') (s:Fin r) (hs:¬(g'.1 s).isLeft=true) (ey:E):
   qo f (qb g' s hs ey).1= qo f g'.1+ (univ.filter fun t:Fin r=>s< t∧(f t).isLeft=true).card:=by
 let S1:=univ.filter fun p:Fin r×Fin r=>
   p.2< p.1∧(f p.1).isLeft=true∧((qb g' s hs ey).1 p.2).isLeft=true
 let S0:=univ.filter fun p:Fin r×Fin r=>
   p.2< p.1∧(f p.1).isLeft=true∧(g'.1 p.2).isLeft=true
 let Snew:=univ.filter fun p:Fin r×Fin r=>
   p.2=s∧s< p.1∧(f p.1).isLeft=true
 have hpart:S1=S0∪Snew:=by
   ext ⟨a,b⟩
   simp only [S1,S0,Snew,mem_union,mem_filter,mem_univ,true_and]
   by_cases hb:b=s
   · subst hb;simp [qb,hs]
   · simp [qb,hb]
 have hdisj:Disjoint S0 Snew:=by
   rw [disjoint_left];intro ⟨a,b⟩ h0 hn
   simp only [S0,Snew,mem_filter] at h0 hn
   rw [hn.2.1] at h0;exact hs h0.2.2.2
 have hcard_new:Snew.card=(univ.filter fun t:Fin r=>s< t∧(f t).isLeft=true).card:=by
   refine card_bij (fun p _=>p.1) ?_ ?_ ?_
   · intro ⟨a,b⟩ h;simp only [Snew,mem_filter,mem_univ,true_and] at h⊢;exact h.2
   · intro ⟨a₁,b₁⟩ h1 ⟨a₂,b₂⟩ h2 heq
     simp only [Snew,mem_filter] at h1 h2
     exact Prod.ext heq (h1.2.1.trans h2.2.1.symm)
   · intro t ht;refine ⟨(t,s),?_,rfl⟩
     simp only [Snew,mem_filter,mem_univ,true_and] at ht⊢;exact ht
 change S1.card=S0.card+_
 rw [hpart,card_union_of_disjoint hdisj,hcard_new]
private lemma zj {E V:Type} [DecidableEq E] [DecidableEq V] {r:ℕ}
   (θ:V→ L) (f g h:Fin r→ E⊕V) (s:Fin r)
   (hne:(∏t∈univ.erase s,Bcoeff L θ (f t) (g t) (h t))≠0):
   qd (leftPos h) s= (univ.filter fun t:Fin r=>t< s∧(f t).isLeft=true).card+ (univ.filter fun t:Fin r=>t< s∧(g t).isLeft=true).card:=by
 have hall:∀t:Fin r,t≠s→ Bcoeff L θ (f t) (g t) (h t)≠0:=fun t ht hz=>
   hne (prod_eq_zero (mem_erase.mpr ⟨ht,mem_univ t⟩) hz)
 let A:=univ.filter fun t:Fin r=>t< s∧(f t).isLeft=true
 let B:=univ.filter fun t:Fin r=>t< s∧(g t).isLeft=true
 have hunion:(leftPos h).filter (· < s)=A∪B:=by
   ext t
   simp only [leftPos,A,B,mem_union,mem_filter,mem_univ,true_and]
   by_cases hts:t< s
   · have htne:t≠s:=ne_of_lt hts
     have hiff:=(zK L θ (f t) (g t) (h t) (hall t htne)).1
     simp only [hts,true_and,and_true];exact hiff
   · simp [hts]
 have hdisj:Disjoint A B:=by
   rw [disjoint_left];intro t hA hB
   simp only [A,B,mem_filter,mem_univ,true_and] at hA hB
   exact (zK L θ (f t) (g t) (h t) (hall t (ne_of_lt hA.1))).2 ⟨hA.2,hB.2⟩
 change ((leftPos h).filter (· < s)).card=A.card+B.card
 rw [hunion,card_union_of_disjoint hdisj]
theorem diffT_pairT_univ {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:Matrix V E L) (θ:V→ L) (hθφ:∀e:E,∑v:V,θ v*φ v e=0)
   (r j i k:ℕ) (hk:k+1=i+j) (u:TMod L E V r j) (v:TMod L E V r i)
   (h:TIdx E V r k):
   diffT L φ r k (hk▸pairT L θ r j i u v) h= (match _hj:j,u with
     | 0,_=>(0:L)
     | j'+1,u=>
       pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1,by omega⟩)+ ((-1:L)^j)* (match _hi:i,v with
       | 0,_=>(0:L)
       | i'+1,v=>
         pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1,by omega⟩):=by
 have hcast:∀{n m:ℕ} (hnm:n=m) (w:TMod L E V r m) (q:TIdx E V r n), (hnm▸w) q=w ⟨q.1,hnm▸q.2⟩:=by
   intro n m hnm;subst hnm;intro w q;rfl
 have hL_expand:diffT L φ r k (hk▸pairT L θ r j i u v) h= ∑f:TIdx E V r j,∑g:TIdx E V r i,∑s:Fin r, (qi L f.1 g.1* ((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* (match h.1 s with
           | Sum.inl _=>(0:L)
           | Sum.inr vz=>∑e:E,φ vz e*Bcoeff L θ (f.1 s) (g.1 s) (Sum.inl e)))* u f*v g:=by
   change∑s:Fin r,(match hs:h.1 s with
     | Sum.inl _=>(0:L)
     | Sum.inr vz=>((-1:L)^qd (leftPos h.1) s)* ∑e:E,φ vz e*(hk▸pairT L θ r j i u v) (qb h s (by rw [hs];simp) e))=_
   have hstep:∀s:Fin r, (match hs:h.1 s with
         | Sum.inl _=>(0:L)
         | Sum.inr vz=>((-1:L)^qd (leftPos h.1) s)* ∑e:E,φ vz e*(hk▸pairT L θ r j i u v) (qb h s (by rw [hs];simp) e))= ∑f:TIdx E V r j,∑g:TIdx E V r i, (qi L f.1 g.1* ((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* (match h.1 s with
             | Sum.inl _=>(0:L)
             | Sum.inr vz=>∑e:E,φ vz e*Bcoeff L θ (f.1 s) (g.1 s) (Sum.inl e)))* u f*v g:=by
     intro s
     split
     · rename_i e hs;simp [hs]
     · rename_i vz hs
       simp only [hs,hcast hk,pairT,mul_sum]
       rw [sum_comm]
       refine sum_congr rfl fun f _=>?_
       rw [sum_comm]
       refine sum_congr rfl fun g _=>?_
       have hterm:∀e:E, ((-1:L)^qd (leftPos h.1) s)* (φ vz e*(qi L f.1 g.1* (∏t:Fin r,Bcoeff L θ (f.1 t) (g.1 t) ((qb h s (by rw [hs];simp) e).1 t))* u f*v g))= (qi L f.1 g.1*((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* (φ vz e*Bcoeff L θ (f.1 s) (g.1 s) (Sum.inl e)))*u f*v g:=by
         intro e
         rw [←mul_prod_erase univ _ (mem_univ s)]
         have hsame:(qb h s (by rw [hs];simp) e).1 s=Sum.inl e:=by simp [qb]
         have hoth:(∏t∈univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) ((qb h s (by rw [hs];simp) e).1 t))= ∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t):=
           prod_congr rfl fun t ht=>by simp [qb,ne_of_mem_erase ht]
         rw [hsame,hoth];ring
       simp_rw [hterm]
       simp only [←sum_mul,←mul_sum]
   simp_rw [hstep]
   rw [sum_comm]
   refine sum_congr rfl fun f _=>sum_comm
 have hT1_expand:
     (match hj:j,u with
       | 0,_=>(0:L)
       | j'+1,u=>pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1,by omega⟩)= ∑f:TIdx E V r j,∑g:TIdx E V r i,∑s:Fin r, (qi L f.1 g.1* ((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* (match f.1 s with
           | Sum.inl ex=>∑vx:V,φ vx ex*Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s)
           | Sum.inr _=>(0:L)))* u f*v g:=by
   cases j with
   | zero=>
     symm;refine sum_eq_zero fun f _=>sum_eq_zero fun g _=>
       sum_eq_zero fun s _=>?_
     cases hf:f.1 s with
     | inr _=>simp
     | inl _=>
       have hpos:0<(leftPos f.1).card:=card_pos.mpr ⟨s,by simp [leftPos,hf]⟩
       have:=f.2;omega
   | succ j'=>
     dsimp only [pairT]
     rw [sum_comm]
     symm;rw [sum_comm]
     refine sum_congr rfl fun g _=>?_
     have hexp:∀f':TIdx E V r j', qi L f'.1 g.1*(∏t:Fin r,Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t))* diffT L φ r j' u f'*v g= ∑s:Fin r,match hs:f'.1 s with
           | Sum.inl _=>(0:L)
           | Sum.inr vx=>∑ex:E, (qi L (qb f' s (by rw [hs];simp) ex).1 g.1* ((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ ((qb f' s (by rw [hs];simp) ex).1 t) (g.1 t) (h.1 t))* (φ vx ex*Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s)))* u (qb f' s (by rw [hs];simp) ex)*v g:=by
       intro f'
       change _*(∑s:Fin r,match hs:f'.1 s with
         | Sum.inl _=>(0:L)
         | Sum.inr vx=>((-1:L)^qd (leftPos f'.1) s)* ∑ex:E,φ vx ex*u (qb f' s (by rw [hs];simp) ex))*v g=_
       rw [mul_sum,sum_mul]
       refine sum_congr rfl fun s _=>?_
       split
       · rename_i _ hs;simp
       · rename_i vx hs
         simp only [mul_sum,sum_mul]
         refine sum_congr rfl fun ex _=>?_
         rw [←mul_prod_erase univ _ (mem_univ s)]
         have hBc:Bcoeff L θ (f'.1 s) (g.1 s) (h.1 s)=Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s):=by rw [hs]
         rw [hBc]
         have hoth:(∏t∈univ.erase s, Bcoeff L θ ((qb f' s (by rw [hs];simp) ex).1 t) (g.1 t) (h.1 t))= ∏t∈univ.erase s,Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t):=
           prod_congr rfl fun t ht=>by simp [qb,ne_of_mem_erase ht]
         rw [hoth]
         by_cases hprod0:(∏t∈univ.erase s,Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t))=0
         · simp [hprod0]
         · have hlr:=zj L θ f'.1 g.1 h.1 s hprod0
           have hic:=interleaveCount_updateLeft_left f' s (by rw [hs];simp) ex g.1
           have hlf:qd (leftPos f'.1) s= (univ.filter fun t:Fin r=>t< s∧(f'.1 t).isLeft=true).card:=by
             dsimp only [qd];congr 1;ext t;simp [leftPos,and_comm]
           dsimp only [qi]
           rw [hic,hlr,←hlf,pow_add,pow_add]
           have hsq:((-1:L)^(univ.filter fun t:Fin r=>t< s∧(g.1 t).isLeft=true).card)* ((-1:L)^(univ.filter fun t:Fin r=>t< s∧(g.1 t).isLeft=true).card)=1:=by
             rw [←pow_add,←two_mul,pow_mul];norm_num
           calc (-1:L)^qo f'.1 g.1* (Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s)* ∏t∈univ.erase s,Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t))* ((-1:L)^qd (leftPos f'.1) s* (φ vx ex*u (qb f' s (by rw [hs];simp) ex)))*v g
               =(-1:L)^qo f'.1 g.1* (((-1:L)^(univ.filter fun t:Fin r=>t< s∧(g.1 t).isLeft=true).card)* ((-1:L)^(univ.filter fun t:Fin r=>t< s∧(g.1 t).isLeft=true).card))* ((-1:L)^qd (leftPos f'.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t))* (φ vx ex*Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s))* u (qb f' s (by rw [hs];simp) ex)*v g:=by rw [hsq];ring
             _=_:=by ring
     symm
     simp_rw [hexp]
     rw [sum_comm]
     symm;rw [sum_comm]
     refine sum_congr rfl fun s _=>?_
     symm
     have hre':=sum_updateLeft_reindex L s (fun (f:TIdx E V r (j'+1)) (vx:V) (ex:E)=>
       (qi L f.1 g.1*((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* (φ vx ex*Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s)))*u f*v g)
     rw [hre']
     refine sum_congr rfl fun f _=>?_
     cases hf:f.1 s with
     | inr _=>simp
     | inl ex=>
       simp only [mul_sum,sum_mul]
 have hT2_expand:
     ((-1:L)^j)* (match hi:i,v with
         | 0,_=>(0:L)
         | i'+1,v=>pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1,by omega⟩)= ∑f:TIdx E V r j,∑g:TIdx E V r i,∑s:Fin r, (qi L f.1 g.1* ((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* ((if (f.1 s).isLeft then (-1:L) else 1)* (match g.1 s with
             | Sum.inl ey=>∑vy:V,φ vy ey*Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s)
             | Sum.inr _=>(0:L))))* u f*v g:=by
   cases i with
   | zero=>
     rw [mul_zero];symm
     refine sum_eq_zero fun f _=>sum_eq_zero fun g _=>
       sum_eq_zero fun s _=>?_
     cases hg:g.1 s with
     | inr _=>simp
     | inl _=>
       have hpos:0<(leftPos g.1).card:=card_pos.mpr ⟨s,by simp [leftPos,hg]⟩
       have:=g.2;omega
   | succ i'=>
     dsimp only [pairT]
     rw [mul_sum]
     refine sum_congr rfl fun f _=>?_
     rw [mul_sum]
     have hexp:∀g':TIdx E V r i', ((-1:L)^j)* (qi L f.1 g'.1*(∏t:Fin r,Bcoeff L θ (f.1 t) (g'.1 t) (h.1 t))* u f*diffT L φ r i' v g')= ∑s:Fin r,match hs:g'.1 s with
           | Sum.inl _=>(0:L)
           | Sum.inr vy=>∑ey:E, (qi L f.1 (qb g' s (by rw [hs];simp) ey).1* ((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) ((qb g' s (by rw [hs];simp) ey).1 t) (h.1 t))* ((if (f.1 s).isLeft then (-1:L) else 1)*(φ vy ey*Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s))))* u f*v (qb g' s (by rw [hs];simp) ey):=by
       intro g'
       change _*(_*(∑s:Fin r,match hs:g'.1 s with
         | Sum.inl _=>(0:L)
         | Sum.inr vy=>((-1:L)^qd (leftPos g'.1) s)* ∑ey:E,φ vy ey*v (qb g' s (by rw [hs];simp) ey)))=_
       rw [mul_sum,mul_sum]
       refine sum_congr rfl fun s _=>?_
       split
       · rename_i _ hs;simp
       · rename_i vy hs
         simp only [mul_sum]
         refine sum_congr rfl fun ey _=>?_
         rw [←mul_prod_erase univ _ (mem_univ s)]
         have hBc:Bcoeff L θ (f.1 s) (g'.1 s) (h.1 s)=Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s):=by rw [hs]
         rw [hBc]
         have hoth:(∏t∈univ.erase s, Bcoeff L θ (f.1 t) ((qb g' s (by rw [hs];simp) ey).1 t) (h.1 t))= ∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g'.1 t) (h.1 t):=
           prod_congr rfl fun t ht=>by simp [qb,ne_of_mem_erase ht]
         rw [hoth]
         by_cases hprod0:(∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g'.1 t) (h.1 t))=0
         · simp [hprod0]
         · have hlr:=zj L θ f.1 g'.1 h.1 s hprod0
           have hic:=interleaveCount_updateLeft_right f.1 g' s (by rw [hs];simp) ey
           have hlg:qd (leftPos g'.1) s= (univ.filter fun t:Fin r=>t< s∧(g'.1 t).isLeft=true).card:=by
             dsimp only [qd];congr 1;ext t;simp [leftPos,and_comm]
           let FL:=univ.filter fun t:Fin r=>t< s∧(f.1 t).isLeft=true
           let FR:=univ.filter fun t:Fin r=>s< t∧(f.1 t).isLeft=true
           have hFLR_disj:Disjoint FL FR:=by
             rw [disjoint_left];intro t h1 h2
             simp only [FL,FR,mem_filter] at h1 h2;exact lt_asymm h1.2.1 h2.2.1
           have hsign_f:((-1:L)^j)= ((-1:L)^FR.card)*((-1:L)^FL.card)*(if (f.1 s).isLeft then (-1:L) else 1):=by
             have hcard_f:(leftPos f.1).card=j:=f.2
             by_cases hfs:(f.1 s).isLeft=true
             · have hunion:leftPos f.1=insert s (FL∪FR):=by
                 ext t;simp only [leftPos,FL,FR,mem_insert,mem_union, mem_filter,mem_univ,true_and]
                 rcases lt_trichotomy t s with hlt| rfl| hgt
                 · simp [hlt,ne_of_lt hlt,not_lt.mpr (le_of_lt hlt)]
                 · simp [hfs]
                 · simp [hgt,ne_of_gt hgt,not_lt.mpr (le_of_lt hgt)]
               have hnot:s∉FL∪FR:=by
                 simp [FL,FR]
               have hj_eq:j=(FR.card+FL.card)+1:=by
                 rw [←hcard_f,hunion,card_insert_of_notMem hnot, card_union_of_disjoint hFLR_disj];omega
               conv_lhs=>rw [hj_eq]
               rw [hfs,if_pos rfl,pow_succ,pow_add]
             · have hunion:leftPos f.1=FL∪FR:=by
                 ext t;simp only [leftPos,FL,FR,mem_union, mem_filter,mem_univ,true_and]
                 rcases lt_trichotomy t s with hlt| rfl| hgt
                 · simp [hlt,not_lt.mpr (le_of_lt hlt)]
                 · simp [hfs]
                 · simp [hgt,not_lt.mpr (le_of_lt hgt)]
               have hj_eq:j=FR.card+FL.card:=by
                 rw [←hcard_f,hunion,card_union_of_disjoint hFLR_disj];omega
               conv_lhs=>rw [hj_eq]
               rw [if_neg hfs,mul_one,pow_add]
           dsimp only [qi]
           rw [hic,hlr,←hlg,pow_add,pow_add]
           have hsign_f':((-1:L)^j)= ((-1:L)^(univ.filter fun t:Fin r=>s< t∧(f.1 t).isLeft=true).card)* ((-1:L)^(univ.filter fun t:Fin r=>t< s∧(f.1 t).isLeft=true).card)* (if (f.1 s).isLeft then (-1:L) else 1):=hsign_f
           rw [hsign_f'];ring
     simp_rw [hexp]
     rw [sum_comm]
     symm;rw [sum_comm]
     refine sum_congr rfl fun s _=>?_
     symm
     have hre':=sum_updateLeft_reindex L s (fun (g:TIdx E V r (i'+1)) (vy:V) (ey:E)=>
       (qi L f.1 g.1*((-1:L)^qd (leftPos h.1) s)* (∏t∈univ.erase s,Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))* ((if (f.1 s).isLeft then (-1:L) else 1)*(φ vy ey*Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s))))* u f*v g)
     rw [hre']
     refine sum_congr rfl fun g _=>?_
     cases hg:g.1 s with
     | inr _=>simp
     | inl ey=>
       simp only [mul_sum,sum_mul]
 have hT1_m:(match hj:j,u,hk with
       | 0,_,_=>(0:L)
       | j'+1,u,_=>pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1,by omega⟩)= (match hj:j,u with
       | 0,_=>(0:L)
       | j'+1,u=>pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1,by omega⟩):=by
   cases j<;>rfl
 have hT2_m:(match hi:i,v,hk with
       | 0,_,_=>(0:L)
       | i'+1,v,_=>pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1,by omega⟩)= (match hi:i,v with
       | 0,_=>(0:L)
       | i'+1,v=>pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1,by omega⟩):=by
   cases i<;>rfl
 rw [hL_expand,hT1_m,hT2_m,hT1_expand,hT2_expand,←sum_add_distrib]
 refine sum_congr rfl fun f _=>?_
 rw [←sum_add_distrib]
 refine sum_congr rfl fun g _=>?_
 rw [←sum_add_distrib]
 refine sum_congr rfl fun s _=>?_
 have hslot:=Bcoeff_leibniz_slot L φ θ hθφ (f.1 s) (g.1 s) (h.1 s)
 rw [hslot];ring
def topIdx (n:ℕ):TIdx (Fin n) Unit n n:=
 ⟨fun t=>Sum.inl t,by simp [leftPos]⟩
def topFun {n:ℕ} (f:TIdx (Fin n) Unit n n):Fin n→ Fin n:=fun t=>
 match hf:f.1 t with
 | Sum.inl e=>e
 | Sum.inr _=>
   have hlt:(leftPos f.1).card< Fintype.card (Fin n):=
     card_lt_card (Finset.ssubset_iff_subset_ne.mpr
       ⟨subset_univ _,fun h=>by
         have ht:t∈leftPos f.1:=h▸mem_univ t
         simp [leftPos,hf] at ht⟩)
   (by rw [Fintype.card_fin,f.2] at hlt;omega:False).elim
lemma zA {n:ℕ} (f:TIdx (Fin n) Unit n n) (t:Fin n):
   f.1 t=Sum.inl (topFun f t):=by
 dsimp only [topFun]
 split
 · rename_i e hf;exact hf
 · rename_i _ hf
   have hlt:(leftPos f.1).card< Fintype.card (Fin n):=
     card_lt_card (Finset.ssubset_iff_subset_ne.mpr
       ⟨subset_univ _,fun h=>by
         have ht:t∈leftPos f.1:=h▸mem_univ t
         simp [leftPos,hf] at ht⟩)
   rw [Fintype.card_fin,f.2] at hlt;omega
lemma koszulSignSet_top {n:ℕ} (σ:Perm (Fin n)) (h:(leftPos (topIdx n).1).card=n):
   qc σ (leftPos (topIdx n).1) h=Perm.sign σ:=by
 have huniv:leftPos (topIdx n).1=univ:=by ext t;simp [leftPos,topIdx]
 have hmap:(leftPos (topIdx n).1).map σ.toEmbedding=univ:=by
   rw [huniv];ext t;simp only [mem_map,mem_univ,true_and,iff_true]
   exact ⟨σ⁻¹ t,by simp⟩
 have hord_univ:∀(S:Finset (Fin n)) (hS:S.card=n) (hU:S=univ) (t:Fin n), (S.orderIsoOfFin hS t:Fin n)=t:=by
   intro S hS hU t
   subst hU
   have heq:=orderEmbOfFin_unique (s:=(univ:Finset (Fin n))) (h:=hS)
     (f:=RelEmbedding.refl (· ≤ ·)) (fun _=>mem_univ _) (fun _ _ h=>h)
   exact (congrFun heq t).symm
 have hperm:ql σ (leftPos (topIdx n).1) h=σ:=by
   apply Perm.ext;intro t
   have hsp:=zc σ (leftPos (topIdx n).1) h t
   rw [hord_univ _ _ hmap,hord_univ _ _ huniv] at hsp
   exact hsp
 rw [qc,hperm]
noncomputable def topGenSym (n:ℕ):SymMod L (Fin n) Unit n n:=
 ⟨fun f=>if h:Function.Bijective (topFun f) then qr L (Perm.sign (ofBijective (topFun f) h)) else 0, by
    intro σ;funext f
    dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk]
    have htop_left:leftPos f.1=univ:=eq_univ_of_card _ (by rw [Fintype.card_fin,f.2])
    have htop_eq:leftPos f.1=leftPos (topIdx n).1:=by
      rw [htop_left];ext t;simp [leftPos,topIdx]
    have hks:qc σ⁻¹ (leftPos f.1) f.2=Perm.sign σ⁻¹:=by
      have hgen:∀(S:Finset (Fin n)) (hS:S.card=n),S=leftPos (topIdx n).1→ qc σ⁻¹ S hS=Perm.sign σ⁻¹:=by
        intro S hS hEq;subst hEq;exact koszulSignSet_top σ⁻¹ hS
      exact hgen (leftPos f.1) f.2 htop_eq
    rw [hks,Perm.sign_inv]
    have htf:topFun (permAct σ⁻¹ f)=topFun f∘σ:=by
      funext t
      have h1:=zA (permAct σ⁻¹ f) t
      have h2:=zA f (σ t)
      change f.1 (σ t)=Sum.inl (topFun (permAct σ⁻¹ f) t) at h1
      rw [h2] at h1;exact (Sum.inl.inj h1).symm
    by_cases hb:Function.Bijective (topFun f)
    · have hb':Function.Bijective (topFun (permAct σ⁻¹ f)):=by
        rw [htf];exact hb.comp σ.bijective
      rw [dif_pos hb,dif_pos hb']
      have hperm_eq:ofBijective (topFun (permAct σ⁻¹ f)) hb'= (ofBijective (topFun f) hb)*σ:=by
        apply Perm.ext;intro t;simp [htf,Perm.mul_apply]
      rw [hperm_eq,map_mul,mul_comm (Perm.sign _), zF,←mul_assoc,←zF]
      have hsq:Perm.sign σ*Perm.sign σ=1:=Int.units_mul_self _
      rw [hsq,qN,one_mul]
    · have hb':¬Function.Bijective (topFun (permAct σ⁻¹ f)):=by
        intro h;apply hb
        rw [htf] at h
        have:topFun f=(topFun f∘⇑σ)∘⇑σ⁻¹:=by funext t;simp
        rw [this];exact h.comp σ⁻¹.bijective
      rw [dif_neg hb,dif_neg hb',mul_zero]⟩
lemma topGenSym_topIdx (n:ℕ):(topGenSym L n).1 (topIdx n)=1:=by
 have hb:Function.Bijective (topFun (topIdx n)):=by
   have:topFun (topIdx n)=id:=by
     funext t;have:=zA (topIdx n) t;exact (Sum.inl.inj this).symm
   rw [this];exact Function.bijective_id
 change (if h:Function.Bijective (topFun (topIdx n)) then _ else 0)=1
 rw [dif_pos hb]
 have hid:ofBijective (topFun (topIdx n)) hb=1:=by
   apply Perm.ext;intro t
   change topFun (topIdx n) t=t
   have:=zA (topIdx n) t;exact (Sum.inl.inj this).symm
 rw [hid,map_one,qN]
lemma eq_smul_topGenSym [Algebra ℂ L] (n:ℕ) (u:SymMod L (Fin n) Unit n n):
   u=u.1 (topIdx n)•topGenSym L n:=by
 apply Subtype.ext;funext f
 change u.1 f=u.1 (topIdx n)*(topGenSym L n).1 f
 by_cases hb:Function.Bijective (topFun f)
 · let π:Perm (Fin n):=ofBijective (topFun f) hb
   have hf_eq:f=permAct π⁻¹ (topIdx n):=by
     apply Subtype.ext;funext t
     exact zA f t
   have hperm:=congrFun (u.2 π) (topIdx n)
   dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk] at hperm
   rw [koszulSignSet_top,Perm.sign_inv,←hf_eq] at hperm
   have hu:u.1 f=qr L (Perm.sign π)*u.1 (topIdx n):=by
     have hmul:=congrArg (qr L (Perm.sign π)* ·) hperm
     rw [←mul_assoc,←zF,Int.units_mul_self,qN,one_mul] at hmul
     exact hmul
   rw [hu]
   change _=u.1 (topIdx n)*(if h:Function.Bijective (topFun f) then qr L (Perm.sign (ofBijective (topFun f) h)) else 0)
   rw [dif_pos hb,mul_comm]
 ·
   have hnotinj:¬Function.Injective (topFun f):=fun hi=>hb (Finite.injective_iff_bijective.mp hi)
   rw [Function.Injective] at hnotinj
   push Not at hnotinj
   obtain ⟨t₁,t₂,heq,hne⟩:=hnotinj
   let τ:Perm (Fin n):=Equiv.swap t₁ t₂
   have hfix:permAct τ⁻¹ f=f:=by
     apply Subtype.ext;funext t
     change f.1 (τ t)=f.1 t
     rw [zA f (τ t),zA f t]
     by_cases h1:t=t₁
     · subst h1;simp [τ,heq]
     · by_cases h2:t=t₂
       · subst h2;simp [τ,heq]
       · simp [τ,swap_apply_of_ne_of_ne h1 h2]
   have hperm:=congrFun (u.2 τ) f
   dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk] at hperm
   have htop_left:leftPos f.1=univ:=eq_univ_of_card _ (by rw [Fintype.card_fin,f.2])
   have htop_eq:leftPos f.1=leftPos (topIdx n).1:=by
     rw [htop_left];ext t;simp [leftPos,topIdx]
   have hks:qc τ⁻¹ (leftPos f.1) f.2=Perm.sign τ⁻¹:=by
     have hgen:∀(S:Finset (Fin n)) (hS:S.card=n),S=leftPos (topIdx n).1→ qc τ⁻¹ S hS=Perm.sign τ⁻¹:=by
       intro S hS hEq;subst hEq;exact koszulSignSet_top τ⁻¹ hS
     exact hgen (leftPos f.1) f.2 htop_eq
   rw [hks,hfix,Perm.sign_inv,Perm.sign_swap hne,qO,neg_one_mul] at hperm
   have h2u:(2:L)*u.1 f=0:=by
     calc (2:L)*u.1 f=u.1 f+u.1 f:=two_mul _
       _=(-u.1 f)+u.1 f:=congrArg (· +u.1 f) hperm.symm
       _=0:=neg_add_cancel _
   have hu0:u.1 f=0:=by
     have hinv:=congrArg (algebraMap ℂ L (2⁻¹:ℂ)* ·) h2u
     simp only [mul_zero] at hinv
     have h2eq:(2:L)=algebraMap ℂ L (2:ℂ):=by rw [map_ofNat]
     rw [h2eq,←mul_assoc,←map_mul] at hinv
     norm_num at hinv
     exact hinv
   change u.1 f=u.1 (topIdx n)*(if h:Function.Bijective (topFun f) then _ else 0)
   rw [hu0,dif_neg hb,mul_zero]
theorem pairSym_split_bijective [Algebra ℂ L] (n j i:ℕ) (hij:i+j=n):
   Function.Bijective
     ({toFun:=fun u=>
         {toFun:=fun v=>(pairSym L (fun _=>(1:L)) n j i u v).1 ⟨(topIdx n).1,by rw [hij];exact (topIdx n).2⟩
          map_add':=fun v₁ v₂=>by rw [map_add];rfl
          map_smul':=fun c v=>by rw [map_smul];rfl}
       map_add':=fun u₁ u₂=>LinearMap.ext fun v=>by rw [map_add,LinearMap.add_apply];rfl
       map_smul':=fun c u=>LinearMap.ext fun v=>by rw [map_smul,LinearMap.smul_apply];rfl}:
       SymMod L (Fin n) Unit n j→ₗ[L] Module.Dual L (SymMod L (Fin n) Unit n i)):=by
 let indT:∀(k:ℕ) (S:Finset (Fin n)),S.card=k→ TIdx (Fin n) Unit n k:=
   fun k S hS=>⟨fun t=>if t∈S then Sum.inl t else Sum.inr (),by
     have:leftPos (fun t:Fin n=>if t∈S then (Sum.inl t:Fin n⊕Unit) else Sum.inr ())=S:=by
       ext t;simp [leftPos];split_ifs<;>simp_all
     rw [this,hS]⟩
 let powJ:Finset (Finset (Fin n)):=univ.filter fun S:Finset (Fin n)=>S.card=j
 let signS:∀S∈powJ,L:=fun S hS=>
   ((-1:L)^i)*qi L (indT j S (mem_filter.mp hS).2).1
     (indT i Sᶜ (by rw [card_compl,Fintype.card_fin,(mem_filter.mp hS).2];omega)).1
 have hsignS_sq:∀S (hS:S∈powJ),signS S hS*signS S hS=1:=fun S hS=>by
   dsimp only [signS,qi]
   have hpow_sq:∀m:ℕ,((-1:L)^m)*((-1:L)^m)=1:=fun m=>by
     rw [←pow_add,←two_mul,pow_mul];norm_num
   set c:=qo (indT j S (mem_filter.mp hS).2).1
     (indT i Sᶜ (by rw [card_compl,Fintype.card_fin,(mem_filter.mp hS).2];omega)).1
   calc ((-1:L)^i*(-1:L)^c)*((-1:L)^i*(-1:L)^c)
       =((-1:L)^i*(-1:L)^i)*((-1:L)^c*(-1:L)^c):=by ring
     _=1:=by rw [hpow_sq i,hpow_sq c,mul_one]
 have hpair_eval:∀(u:SymMod L (Fin n) Unit n j) (v:SymMod L (Fin n) Unit n i), (pairSym L (fun _=>(1:L)) n j i u v).1 ⟨(topIdx n).1,by rw [hij];exact (topIdx n).2⟩= ∑S∈powJ.attach,signS S.1 S.2* u.1 (indT j S.1 (mem_filter.mp S.2).2)* v.1 (indT i S.1ᶜ (by rw [card_compl,Fintype.card_fin,(mem_filter.mp S.2).2];omega)):=by
   intro u v
   change∑f:TIdx (Fin n) Unit n j,∑g:TIdx (Fin n) Unit n i, qi L f.1 g.1* (∏t:Fin n,Bcoeff L (fun _=>(1:L)) (f.1 t) (g.1 t) (Sum.inl t))* u.1 f*v.1 g=_
   have hprod_char:∀(f:TIdx (Fin n) Unit n j) (g:TIdx (Fin n) Unit n i), (∏t:Fin n,Bcoeff L (fun _=>(1:L)) (f.1 t) (g.1 t) (Sum.inl t))= if f=indT j (leftPos f.1) f.2∧ g=indT i (leftPos f.1)ᶜ (by rw [card_compl,Fintype.card_fin,f.2];omega)
         then (-1:L)^i else 0:=by
     intro f g
     by_cases hfg:f=indT j (leftPos f.1) f.2∧ g=indT i (leftPos f.1)ᶜ (by rw [card_compl,Fintype.card_fin,f.2];omega)
     · rw [if_pos hfg]
       rcases hfg with ⟨hf,hg⟩
       have hterm:∀t:Fin n, Bcoeff L (fun _=>(1:L)) (f.1 t) (g.1 t) (Sum.inl t)= if t∈(leftPos f.1)ᶜ then (-1:L) else 1:=fun t=>by
         have hft:f.1 t=if t∈leftPos f.1 then Sum.inl t else Sum.inr ():=by
           simpa [indT] using congrFun (congrArg Subtype.val hf) t
         have hgt:g.1 t=if t∈(leftPos f.1)ᶜ then Sum.inl t else Sum.inr ():=by
           simpa [indT] using congrFun (congrArg Subtype.val hg) t
         by_cases ht:t∈leftPos f.1
         · rw [hft,hgt,if_pos ht,if_neg (by simp [ht])];simp [Bcoeff,ht]
         · rw [hft,hgt,if_neg ht,if_pos (by simp [ht])];simp [Bcoeff,ht]
       simp_rw [hterm,prod_ite,prod_const_one,mul_one,prod_const]
       have hc:(univ.filter (· ∈(leftPos f.1)ᶜ)).card=i:=by
         rw [filter_mem_eq_inter,univ_inter,card_compl,Fintype.card_fin,f.2];omega
       rw [hc]
     · rw [if_neg hfg]
       by_contra hne
       apply hfg
       have hall:∀t:Fin n,Bcoeff L (fun _=>(1:L)) (f.1 t) (g.1 t) (Sum.inl t)≠0:=
         fun t ht=>hne (prod_eq_zero (mem_univ t) ht)
       constructor
       · apply Subtype.ext;funext t
         have h:=hall t
         cases hft:f.1 t with
         | inl e=>
           cases hgt:g.1 t with
           | inl _=>simp [Bcoeff,hft,hgt] at h
           | inr _=>
             have het:e=t:=by
               by_contra hc;apply h;simp [Bcoeff,hft,hgt,Ne.symm hc]
             simp [indT,leftPos,hft,het]
         | inr u₀=>
           cases u₀;simp [indT,leftPos,hft]
       · apply Subtype.ext;funext t
         have h:=hall t
         cases hft:f.1 t with
         | inl e=>
           cases hgt:g.1 t with
           | inl _=>simp [Bcoeff,hft,hgt] at h
           | inr u₀=>cases u₀;simp [indT,leftPos,hft]
         | inr u₀=>
           cases hgt:g.1 t with
           | inl e=>
             have het:e=t:=by
               by_contra hc;apply h;simp [Bcoeff,hft,hgt,Ne.symm hc]
             simp [indT,leftPos,hft,het]
           | inr _=>simp [Bcoeff,hft,hgt] at h
   simp_rw [hprod_char]
   have hinner:∀f:TIdx (Fin n) Unit n j, (∑g:TIdx (Fin n) Unit n i, qi L f.1 g.1* (if f=indT j (leftPos f.1) f.2∧ g=indT i (leftPos f.1)ᶜ (by rw [card_compl,Fintype.card_fin,f.2];omega)
            then (-1:L)^i else 0)*u.1 f*v.1 g)= if f=indT j (leftPos f.1) f.2 then ((-1:L)^i)* qi L f.1 (indT i (leftPos f.1)ᶜ (by rw [card_compl,Fintype.card_fin,f.2];omega)).1* u.1 f*v.1 (indT i (leftPos f.1)ᶜ (by rw [card_compl,Fintype.card_fin,f.2];omega))
       else 0:=by
     intro f
     by_cases hf:f=indT j (leftPos f.1) f.2
     · rw [if_pos hf]
       rw [sum_eq_single (indT i (leftPos f.1)ᶜ (by rw [card_compl,Fintype.card_fin,f.2];omega))]
       · rw [if_pos ⟨hf,rfl⟩];ring
       · intro g _ hne;rw [if_neg (fun hc=>hne hc.2)];ring
       · intro h;exact absurd (mem_univ _) h
     · rw [if_neg hf]
       refine sum_eq_zero fun g _=>by rw [if_neg (fun hc=>hf hc.1)];ring
   simp_rw [hinner]
   have hind_left:∀(k:ℕ) (S:Finset (Fin n)) (hS:S.card=k), leftPos (indT k S hS).1=S:=fun k S hS=>by
     ext t;simp only [leftPos,mem_filter,mem_univ,true_and]
     dsimp only [indT];by_cases ht:t∈S<;>simp [ht]
   symm
   refine sum_bij_ne_zero (fun S _ _=>indT j S.1 (mem_filter.mp S.2).2)
     (fun _ _ _=>mem_univ _) ?_ ?_ ?_
   · intro S₁ _ _ S₂ _ _ heq
     apply Subtype.ext
     have h1:=hind_left j S₁.1 (mem_filter.mp S₁.2).2
     have h2:=hind_left j S₂.1 (mem_filter.mp S₂.2).2
     rw [←h1,←h2,heq]
   · intro f _ hne
     have hf:f=indT j (leftPos f.1) f.2:=by
       by_contra hc;exact hne (if_neg hc)
     refine ⟨⟨leftPos f.1,mem_filter.mpr ⟨mem_univ _,f.2⟩⟩,mem_attach _ _,?_,hf.symm⟩
     intro hz;apply hne;rw [if_pos hf]
     dsimp only [signS] at hz
     rw [←hf] at hz;exact hz
   · intro S _ _
     have hl:=hind_left j S.1 (mem_filter.mp S.2).2
     have hfeq:indT j S.1 (mem_filter.mp S.2).2= indT j (leftPos (indT j S.1 (mem_filter.mp S.2).2).1)
           (indT j S.1 (mem_filter.mp S.2).2).2:=by
       apply Subtype.ext;funext t;dsimp only [indT];rw [hl]
     rw [if_pos hfeq]
     dsimp only [signS]
     have hcomp:indT i (leftPos (indT j S.1 (mem_filter.mp S.2).2).1)ᶜ
           (by rw [card_compl,Fintype.card_fin,(indT j S.1 (mem_filter.mp S.2).2).2];omega)= indT i S.1ᶜ (by rw [card_compl,Fintype.card_fin,(mem_filter.mp S.2).2];omega):=by
       apply Subtype.ext;funext t;dsimp only [indT];rw [hl]
     rw [hcomp]
 let basisSym:∀(k:ℕ) (S:Finset (Fin n)) (hS:S.card=k),SymMod L (Fin n) Unit n k:=
   fun k S hS=>
     algebraMap ℂ L ((Nat.factorial n:ℂ) / (Nat.factorial (n-k):ℂ))• reynoldsT L (Fin n) Unit n k (Pi.single (M:=fun _=>L) (indT k S hS) (1:L))
 have hbasis_ind:∀(k:ℕ) (S T:Finset (Fin n)) (hS:S.card=k) (hT:T.card=k), (basisSym k S hS).1 (indT k T hT)=if T=S then 1 else 0:=by
   intro k S T hS hT
   dsimp only [basisSym]
   simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,reynoldsT,LinearMap.coe_mk, AddHom.coe_mk,Finset.sum_apply,permT]
   rw [←mul_assoc,←map_mul]
   have hfac_ne:(Nat.factorial n:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
   have hcoef:((Nat.factorial n:ℂ) / (Nat.factorial (n-k):ℂ))*(Nat.factorial n:ℂ)⁻¹= (Nat.factorial (n-k):ℂ)⁻¹:=by field_simp [hfac_ne]
   rw [hcoef]
   have hperm_eq:∀σ:Perm (Fin n), permAct σ⁻¹ (indT k T hT)=indT k S hS↔T=S∧∀t∈S,σ t=t:=by
     intro σ
     constructor
     · intro heq
       have hpt:∀t:Fin n,(indT k T hT).1 (σ t)=(indT k S hS).1 t:=fun t=>
         congrFun (congrArg Subtype.val heq) t
       have hfix:∀t∈S,σ t=t∧t∈T:=fun t ht=>by
         have h:=hpt t
         simp only [indT,if_pos ht] at h
         split_ifs at h with hσt
         exact ⟨Sum.inl.inj h,by rwa [Sum.inl.inj h] at hσt⟩
       have hsub:S⊆T:=fun t ht=>(hfix t ht).2
       have hTS:T=S:=(eq_of_subset_of_card_le hsub (by rw [hS,hT])).symm
       exact ⟨hTS,fun t ht=>(hfix t ht).1⟩
     · rintro ⟨rfl,hfix⟩
       apply Subtype.ext;funext t
       change (indT k T hT).1 (σ t)=(indT k T hT).1 t
       by_cases ht:t∈T
       · rw [hfix t ht]
       · have hσnot:σ t∉T:=fun h=>by
           have:=hfix (σ t) h
           have heq:=σ.injective this
           exact ht (heq▸h)
         simp [indT,ht,hσnot]
   by_cases hTS:T=S
   · subst hTS
     rw [if_pos rfl]
     let Stab:=univ.filter fun σ:Perm (Fin n)=>∀t∈T,σ t=t
     have hsum:(∑σ:Perm (Fin n), qr L (qc σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2)* Pi.single (M:=fun _=>L) (indT k T hT) (1:L) (permAct σ⁻¹ (indT k T hT)))=(Stab.card:L):=by
       rw [←sum_subset (filter_subset (fun σ:Perm (Fin n)=>∀t∈T,σ t=t) univ)]
       · have hterm:∀σ∈Stab, qr L (qc σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2)* Pi.single (M:=fun _=>L) (indT k T hT) (1:L) (permAct σ⁻¹ (indT k T hT))=1:=by
           intro σ hσ
           have hfix:∀t∈T,σ t=t:=(mem_filter.mp hσ).2
           have heq:=(hperm_eq σ).mpr ⟨rfl,hfix⟩
           rw [heq,Pi.single_eq_same,mul_one]
           have hlT:leftPos (indT k T hT).1=T:=by
             ext t;simp only [leftPos,mem_filter,mem_univ,true_and]
             dsimp only [indT];by_cases ht:t∈T<;>simp [ht]
           have hks1:qc σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2=1:=by
             have hinv_fix:∀t∈leftPos (indT k T hT).1,σ⁻¹ t=t:=fun t ht=>by
               rw [hlT] at ht;exact σ.injective (by simp [hfix t ht])
             have hkp:ql σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2=1:=by
               apply Perm.ext;intro a
               have hmap:(leftPos (indT k T hT).1).map σ⁻¹.toEmbedding=leftPos (indT k T hT).1:=by
                 ext x;simp only [mem_map,coe_toEmbedding]
                 constructor
                 · rintro ⟨y,hy,rfl⟩;rwa [hinv_fix y hy]
                 · intro hx;exact ⟨x,hx,hinv_fix x hx⟩
               have hval:(((leftPos (indT k T hT).1).map σ⁻¹.toEmbedding).orderIsoOfFin
                     (by rw [card_map];exact (indT k T hT).2))
                   (ql σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2 a)= ((leftPos (indT k T hT).1).orderIsoOfFin (indT k T hT).2 a:Fin n):=by
                 rw [zc,hinv_fix _ ((leftPos (indT k T hT).1).orderIsoOfFin (indT k T hT).2 a).2]
               have hord:∀(S₁ S₂:Finset (Fin n)) (h1:S₁.card=k) (h2:S₂.card=k)
                   (hEq:S₁=S₂) (x y:Fin k), (S₁.orderIsoOfFin h1 x:Fin n)=(S₂.orderIsoOfFin h2 y:Fin n)→ x=y:=by
                 intro S₁ S₂ h1 h2 hEq x y hxy;subst hEq;exact (S₁.orderIsoOfFin h1).injective (Subtype.ext hxy)
               exact hord _ _ _ _ hmap _ _ hval
             rw [qc,hkp,map_one]
           rw [hks1,qN]
         rw [sum_congr rfl hterm,sum_const,nsmul_eq_mul,mul_one]
       · intro σ _ hnot
         have hne:permAct σ⁻¹ (indT k T hT)≠indT k T hT:=fun heq=>
           hnot (mem_filter.mpr ⟨mem_univ σ,((hperm_eq σ).mp heq).2⟩)
         rw [Pi.single_eq_of_ne hne,mul_zero]
     have hstab_card:Stab.card=Nat.factorial (n-k):=by
       have hcard_c:Fintype.card {t:Fin n // t∉T}=n-k:=by
         have:Fintype.card {t:Fin n // t∉T}=Tᶜ.card:=by
           rw [Fintype.card_subtype];congr 1;ext t;simp
         rw [this,card_compl,Fintype.card_fin,hT]
       rw [←hcard_c,←Fintype.card_perm]
       refine card_bij
         (fun σ hσ=>
           let hfix:∀t∈T,σ t=t:=(mem_filter.mp hσ).2
           {toFun:=fun x=>⟨σ x.1,fun hx=>x.2 (by
               have:=hfix (σ x.1) hx;have:=σ.injective this;rwa [←this])⟩
            invFun:=fun x=>⟨σ⁻¹ x.1,fun hx=>x.2 (by
               have:=hfix (σ⁻¹ x.1) hx;rw [show σ (σ⁻¹ x.1)=x.1 from σ.apply_symm_apply x.1] at this;exact this▸hx)⟩
            left_inv:=fun x=>Subtype.ext (σ.symm_apply_apply x.1)
            right_inv:=fun x=>Subtype.ext (σ.apply_symm_apply x.1)})
         (fun _ _=>mem_univ _) ?_ ?_
       · intro σ₁ h1 σ₂ h2 heq
         apply Perm.ext;intro t
         by_cases ht:t∈T
         · rw [(mem_filter.mp h1).2 t ht,(mem_filter.mp h2).2 t ht]
         · exact congrArg Subtype.val (Equiv.congr_fun heq ⟨t,ht⟩)
       · intro τ _
         let σ:Perm (Fin n):=
           {toFun:=fun t=>if ht:t∈T then t else (τ ⟨t,ht⟩).1
            invFun:=fun t=>if ht:t∈T then t else (τ⁻¹ ⟨t,ht⟩).1
            left_inv:=fun t=>by
               by_cases ht:t∈T
               · simp [ht]
               · simp only [dif_neg ht]
                 have hnot:(τ ⟨t,ht⟩).1∉T:=(τ ⟨t,ht⟩).2
                 rw [dif_neg hnot];exact congrArg Subtype.val (τ.symm_apply_apply ⟨t,ht⟩)
            right_inv:=fun t=>by
               by_cases ht:t∈T
               · simp [ht]
               · simp only [dif_neg ht]
                 have hnot:(τ⁻¹ ⟨t,ht⟩).1∉T:=(τ⁻¹ ⟨t,ht⟩).2
                 rw [dif_neg hnot];exact congrArg Subtype.val (τ.apply_symm_apply ⟨t,ht⟩)}
         refine ⟨σ,mem_filter.mpr ⟨mem_univ σ,fun t ht=>by simp [σ,ht]⟩,?_⟩
         ext ⟨t,ht⟩;simp [σ,ht]
     rw [hsum,hstab_card]
     have hcast:((Nat.factorial (n-k):ℕ):L)=algebraMap ℂ L (Nat.factorial (n-k):ℂ):=by simp
     rw [hcast,←map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),map_one]
   · rw [if_neg hTS]
     have hsum0:(∑σ:Perm (Fin n), qr L (qc σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2)* Pi.single (M:=fun _=>L) (indT k S hS) (1:L) (permAct σ⁻¹ (indT k T hT)))=0:=
       sum_eq_zero fun σ _=>by
         have hne:permAct σ⁻¹ (indT k T hT)≠indT k S hS:=fun heq=>hTS ((hperm_eq σ).mp heq).1
         rw [Pi.single_eq_of_ne hne,mul_zero]
     rw [hsum0,mul_zero]
 have hspan_basis:∀(k:ℕ) (u:SymMod L (Fin n) Unit n k), u=∑S∈(univ.filter fun S:Finset (Fin n)=>S.card=k).attach, u.1 (indT k S.1 (mem_filter.mp S.2).2)•basisSym k S.1 (mem_filter.mp S.2).2:=by
   intro k u
   let w:SymMod L (Fin n) Unit n k:=u- ∑S∈(univ.filter fun S:Finset (Fin n)=>S.card=k).attach, u.1 (indT k S.1 (mem_filter.mp S.2).2)•basisSym k S.1 (mem_filter.mp S.2).2
   suffices hw0:w=0 from sub_eq_zero.mp hw0
   have hw_ind:∀(S:Finset (Fin n)) (hS:S.card=k),w.1 (indT k S hS)=0:=by
     intro S hS
     simp only [w,AddSubgroupClass.coe_sub,Submodule.coe_sum,Submodule.coe_smul, Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
     simp_rw [hbasis_ind]
     rw [sum_eq_single ⟨S,mem_filter.mpr ⟨mem_univ S,hS⟩⟩]
     · simp
     · intro T _ hne
       have hST:S≠T.1:=fun h=>hne (Subtype.ext h.symm)
       rw [if_neg hST,mul_zero]
     · intro h;exact absurd (mem_attach _ _) h
   apply Subtype.ext;funext f
   by_cases hdup:∃t₁ t₂:Fin n,t₁≠t₂∧∃e:Fin n,f.1 t₁=Sum.inl e∧f.1 t₂=Sum.inl e
   · rcases hdup with ⟨t₁,t₂,hne,e,ht1,ht2⟩
     let τ:Perm (Fin n):=Equiv.swap t₁ t₂
     have hfix:permAct τ⁻¹ f=f:=by
       apply Subtype.ext;funext t
       change f.1 (τ t)=f.1 t
       by_cases h1:t=t₁
       · subst h1;simp [τ,ht1,ht2]
       · by_cases h2:t=t₂
         · subst h2;simp [τ,ht1,ht2]
         · simp [τ,swap_apply_of_ne_of_ne h1 h2]
     have hperm:=congrFun (w.2 τ) f
     dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk] at hperm
     rw [hfix] at hperm
     have ht1m:t₁∈leftPos f.1:=by simp [leftPos,ht1]
     have ht2m:t₂∈leftPos f.1:=by simp [leftPos,ht2]
     have hmap:(leftPos f.1).map τ⁻¹.toEmbedding=leftPos f.1:=by
       ext x;simp only [mem_map,coe_toEmbedding]
       constructor
       · rintro ⟨y,hy,rfl⟩
         change τ y∈leftPos f.1
         by_cases h1:y=t₁
         · subst h1;simpa [τ] using ht2m
         · by_cases h2:y=t₂
           · subst h2;simpa [τ] using ht1m
           · rwa [swap_apply_of_ne_of_ne h1 h2]
       · intro hx
         refine ⟨τ x,?_,by simp [τ]⟩
         by_cases h1:x=t₁
         · subst h1;simpa [τ] using ht2m
         · by_cases h2:x=t₂
           · subst h2;simpa [τ] using ht1m
           · rwa [swap_apply_of_ne_of_ne h1 h2]
     let eL:=(leftPos f.1).orderIsoOfFin f.2
     let a₁:=eL.symm ⟨t₁,ht1m⟩
     let a₂:=eL.symm ⟨t₂,ht2m⟩
     have ha₁:(eL a₁:Fin n)=t₁:=congrArg Subtype.val (eL.apply_symm_apply ⟨t₁,ht1m⟩)
     have ha₂:(eL a₂:Fin n)=t₂:=congrArg Subtype.val (eL.apply_symm_apply ⟨t₂,ht2m⟩)
     have ha_ne:a₁≠a₂:=fun h=>hne (by rw [←ha₁,←ha₂,h])
     have hkp:ql τ⁻¹ (leftPos f.1) f.2=Equiv.swap a₁ a₂:=by
       apply Perm.ext;intro a
       have hval:=zc τ⁻¹ (leftPos f.1) f.2 a
       have hrhs:(eL (Equiv.swap a₁ a₂ a):Fin n)=τ⁻¹ (eL a:Fin n):=by
         change _=τ (eL a:Fin n)
         by_cases h1:a=a₁
         · subst h1;rw [swap_apply_left,ha₁,ha₂];simp [τ]
         · by_cases h2:a=a₂
           · subst h2;rw [swap_apply_right,ha₁,ha₂];simp [τ]
           · rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne (fun h=>h1 (eL.injective (Subtype.ext (h.trans ha₁.symm))))
                 (fun h=>h2 (eL.injective (Subtype.ext (h.trans ha₂.symm))))]
       have hord:∀(S₁ S₂:Finset (Fin n)) (h1:S₁.card=k) (h2:S₂.card=k)
           (hEq:S₁=S₂) (x y:Fin k), (S₁.orderIsoOfFin h1 x:Fin n)=(S₂.orderIsoOfFin h2 y:Fin n)→ x=y:=by
         intro S₁ S₂ h1 h2 hEq x y hxy;subst hEq;exact (S₁.orderIsoOfFin h1).injective (Subtype.ext hxy)
       exact hord _ _ _ _ hmap _ _ (hval.trans hrhs.symm)
     rw [qc,hkp,Perm.sign_swap ha_ne,qO,neg_one_mul] at hperm
     have h2w:(2:L)*w.1 f=0:=by
       calc (2:L)*w.1 f=w.1 f+w.1 f:=two_mul _
         _=(-w.1 f)+w.1 f:=congrArg (· +w.1 f) hperm.symm
         _=0:=neg_add_cancel _
     have hinv:=congrArg (algebraMap ℂ L (2⁻¹:ℂ)* ·) h2w
     simp only [mul_zero] at hinv
     have h2eq:(2:L)=algebraMap ℂ L (2:ℂ):=by rw [map_ofNat]
     rw [h2eq,←mul_assoc,←map_mul] at hinv
     norm_num at hinv;exact hinv
   · push Not at hdup
     let valOf:{t:Fin n // t∈leftPos f.1}→ Fin n:=fun t=>
       match hf:f.1 t.1 with
       | Sum.inl e=>e
       | Sum.inr _=>(by have:=t.2;simp [leftPos,hf] at this:False).elim
     have hval_spec:∀t:{t:Fin n // t∈leftPos f.1},f.1 t.1=Sum.inl (valOf t):=fun t=>by
       dsimp only [valOf];split
       · rename_i e hf;exact hf
       · rename_i _ hf;exfalso;have:=t.2;simp [leftPos,hf] at this
     have hval_inj:Function.Injective valOf:=by
       intro t₁ t₂ heq
       by_contra hne
       exact hdup t₁.1 t₂.1 (fun h=>hne (Subtype.ext h)) (valOf t₁)
         (hval_spec t₁) (heq▸hval_spec t₂)
     let S:Finset (Fin n):=univ.image valOf
     have hScard:S.card=k:=by
       rw [card_image_of_injective _ hval_inj,card_univ,Fintype.card_coe,f.2]
     let eL:{t:Fin n // t∈leftPos f.1}≃{e:Fin n // e∈S}:=
       ofBijective (fun t=>⟨valOf t,mem_image_of_mem valOf (mem_univ t)⟩)
         ⟨fun t₁ t₂ h=>hval_inj (congrArg Subtype.val h), fun ⟨e,he⟩=>by
            rcases mem_image.mp he with ⟨t,_,rfl⟩;exact ⟨t,rfl⟩⟩
     have hcardR:Fintype.card {t:Fin n // t∉leftPos f.1}=Fintype.card {e:Fin n // e∉S}:=by
       simp only [Fintype.card_subtype_compl,Fintype.card_coe,f.2,hScard]
     let eR:{t:Fin n // t∉leftPos f.1}≃{e:Fin n // e∉S}:=Fintype.equivOfCardEq hcardR
     let σ:Perm (Fin n):=
       (sumCompl (· ∈leftPos f.1)).symm.trans ((sumCongr eL eR).trans (sumCompl (· ∈S)))
     have hperm_ind:permAct σ f=indT k S hScard:=by
       apply Subtype.ext;funext e
       change f.1 (σ⁻¹ e)=if e∈S then Sum.inl e else Sum.inr ()
       by_cases he:e∈S
       · rw [if_pos he]
         have hσ:σ⁻¹ e=(eL.symm ⟨e,he⟩).1:=by
           change ((sumCompl (· ∈leftPos f.1)).symm.trans _).symm e=_
           simp [sumCompl_symm_apply_of_pos he]
         rw [hσ,hval_spec]
         exact congrArg Sum.inl (congrArg Subtype.val (eL.apply_symm_apply ⟨e,he⟩))
       · rw [if_neg he]
         have hσ:σ⁻¹ e=(eR.symm ⟨e,he⟩).1:=by
           simp [σ,sumCompl_symm_apply_of_neg he]
         rw [hσ]
         have hnot:(eR.symm ⟨e,he⟩).1∉leftPos f.1:=(eR.symm ⟨e,he⟩).2
         cases hf:f.1 (eR.symm ⟨e,he⟩).1 with
         | inl _=>exfalso;exact hnot (mem_filter.mpr ⟨mem_univ _,by rw [hf];rfl⟩)
         | inr u₀=>cases u₀;rfl
     have hperm:=congrFun (w.2 σ⁻¹) f
     dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk] at hperm
     rw [inv_inv,hperm_ind,hw_ind S hScard,mul_zero] at hperm
     exact hperm.symm
 have hcS:∀U:{S // S∈powJ},U.1ᶜ.card=i:=fun U=>by
   rw [card_compl,Fintype.card_fin,(mem_filter.mp U.2).2];omega
 refine Function.bijective_iff_has_inverse.mpr
   ⟨fun α=>∑S∈powJ.attach, (signS S.1 S.2*α (basisSym i S.1ᶜ (hcS S)))• basisSym j S.1 (mem_filter.mp S.2).2, ?_,?_⟩
 · intro u
   conv_rhs=>rw [hspan_basis j u]
   refine sum_congr rfl fun S _=>?_
   congr 1
   dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
   rw [hpair_eval u (basisSym i S.1ᶜ (hcS S))]
   have hterm:∀T:{S // S∈powJ}, signS T.1 T.2*u.1 (indT j T.1 (mem_filter.mp T.2).2)* (basisSym i S.1ᶜ (hcS S)).1 (indT i T.1ᶜ (hcS T))= if T=S then signS S.1 S.2*u.1 (indT j S.1 (mem_filter.mp S.2).2) else 0:=by
     intro T
     rw [hbasis_ind i S.1ᶜ T.1ᶜ (hcS S) (hcS T)]
     by_cases hTS:T=S
     · subst hTS;simp
     · have hc:T.1ᶜ≠S.1ᶜ:=fun h=>hTS (Subtype.ext (compl_inj_iff.mp h))
       rw [if_neg hc,if_neg hTS,mul_zero]
   simp_rw [hterm]
   simp only [sum_ite_eq',mem_attach,↓reduceIte]
   rw [←mul_assoc,hsignS_sq S.1 S.2,one_mul]
 · intro α
   apply LinearMap.ext;intro v
   dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
   rw [hpair_eval _ v]
   conv_rhs=>rw [hspan_basis i v,map_sum]
   have hcoeff:∀T:{S // S∈powJ}, (∑S∈powJ.attach, (signS S.1 S.2*α (basisSym i S.1ᶜ (hcS S)))•basisSym j S.1 (mem_filter.mp S.2).2).1
           (indT j T.1 (mem_filter.mp T.2).2)= signS T.1 T.2*α (basisSym i T.1ᶜ (hcS T)):=by
     intro T
     simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
     simp_rw [hbasis_ind]
     rw [sum_eq_single T]
     · simp
     · intro S _ hne
       have hTS:T.1≠S.1:=fun h=>hne (Subtype.ext h.symm)
       rw [if_neg hTS,mul_zero]
     · intro h;exact absurd (mem_attach _ _) h
   simp_rw [hcoeff]
   refine sum_bij
     (fun S _=>⟨S.1ᶜ,mem_filter.mpr ⟨mem_univ _, by rw [card_compl,Fintype.card_fin,(mem_filter.mp S.2).2];omega⟩⟩)
     (fun _ _=>mem_attach _ _) ?_ ?_ ?_
   · intro S₁ _ S₂ _ heq;exact Subtype.ext (compl_inj_iff.mp (congrArg Subtype.val heq))
   · intro T _
     refine ⟨⟨T.1ᶜ,mem_filter.mpr ⟨mem_univ _, by rw [card_compl,Fintype.card_fin,(mem_filter.mp T.2).2];omega⟩⟩, mem_attach _ _,Subtype.ext (compl_compl T.1)⟩
   · intro S _
     change signS S.1 S.2*(signS S.1 S.2*α (basisSym i S.1ᶜ (hcS S)))*v.1 (indT i S.1ᶜ (hcS S))= α (v.1 (indT i S.1ᶜ (hcS S))•basisSym i S.1ᶜ (hcS S))
     rw [←mul_assoc,hsignS_sq S.1 S.2,one_mul]
     conv_rhs=>rw [map_smul,smul_eq_mul]
     exact mul_comm _ _
end PairingCore
section KernelHomotopy
variable (L:Type*) [CommRing L] [Algebra ℂ L]
theorem contractSym_homotopySym_eq_zero {E V:Type} [Fintype E] [DecidableEq E]
   [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V→ L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v')
   (r i:ℕ) (u:SymMod L E V (r+1) i)
   (hu:qR L θ r i u=0):
   qR L θ r (i+1) (homotopySym L QE QV Hmat (r+1) i u)=0:=by
 have hcontract_at:∀(k:Fin (r+1)) (f0:Fin (r+1)→ E⊕V)
     (hcard:((leftPos f0).erase k).card=i), (∑v:V,θ v*u.1 ⟨Function.update f0 k (Sum.inr v),by
       have:leftPos (Function.update f0 k (Sum.inr v))=(leftPos f0).erase k:=by
         ext t;by_cases ht:t=k
         · subst ht;simp [leftPos]
         · simp [leftPos,ht]
       rw [this,hcard]⟩)=0:=by
   intro k f0 hcard
   have hl_upd:∀v:V,leftPos (Function.update f0 k (Sum.inr v))=(leftPos f0).erase k:=fun v=>by
     ext t;by_cases ht:t=k
     · subst ht;simp [leftPos]
     · simp [leftPos,ht]
   have hcard_upd:∀v:V,(leftPos (Function.update f0 k (Sum.inr v))).card=i:=fun v=>by
     rw [hl_upd v,hcard]
   let τ:Perm (Fin (r+1)):=Equiv.swap k (Fin.last r)
   let g0:TIdx E V r i:=⟨fun t=>f0 (τ t.castSucc),by
     have hcard_g:(leftPos (fun t:Fin r=>f0 (τ t.castSucc))).card=((leftPos f0).erase k).card:=by
       refine card_bij (fun t _=>τ t.castSucc) ?_ ?_ ?_
       · intro t ht
         simp only [leftPos,mem_filter,mem_univ,true_and] at ht
         refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
         intro heq
         have:=τ.injective (heq.trans (by simp [τ]:k=τ (Fin.last r)))
         exact Fin.castSucc_ne_last t this
       · intro t₁ _ t₂ _ heq;exact Fin.castSucc_injective r (τ.injective heq)
       · intro s hs
         have hsne:s≠k:=(mem_erase.mp hs).1
         have hsl:(f0 s).isLeft=true:=(mem_filter.mp (mem_erase.mp hs).2).2
         have hτne:τ s≠Fin.last r:=fun h=>
           hsne (τ.injective (h.trans (by simp [τ]:Fin.last r=τ k)))
         refine ⟨(τ s).castPred hτne,?_,?_⟩
         · simp only [leftPos,mem_filter,mem_univ,true_and,Fin.castSucc_castPred]
           simpa [τ] using hsl
         · simp [Fin.castSucc_castPred,τ]
     rw [hcard_g,hcard]⟩
   have hperm_snoc:∀v:V, permAct τ⁻¹ ⟨Function.update f0 k (Sum.inr v),hcard_upd v⟩=qe g0 v:=by
     intro v;apply Subtype.ext;funext t
     change Function.update f0 k (Sum.inr v) (τ t)=(qe g0 v).1 t
     refine Fin.lastCases ?_ ?_ t
     · simp [τ,qe]
     · intro s
       have hne:τ s.castSucc≠k:=fun h=>
         Fin.castSucc_ne_last s (τ.injective (h.trans (by simp [τ]:k=τ (Fin.last r))))
       simp [Function.update_of_ne hne,qe,g0]
   have hks_indep:∀v:V, u.1 ⟨Function.update f0 k (Sum.inr v),hcard_upd v⟩= qr L (qc τ⁻¹ ((leftPos f0).erase k) hcard)*u.1 (qe g0 v):=by
     intro v
     have hp:=congrFun (u.2 τ) ⟨Function.update f0 k (Sum.inr v),hcard_upd v⟩
     dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk] at hp
     rw [hperm_snoc v] at hp
     have hks_eq:qc τ⁻¹ (leftPos (Function.update f0 k (Sum.inr v))) (hcard_upd v)= qc τ⁻¹ ((leftPos f0).erase k) hcard:=by
       have hgen:∀(S:Finset (Fin (r+1))) (hS:S.card=i), S=(leftPos f0).erase k→ qc τ⁻¹ S hS=qc τ⁻¹ ((leftPos f0).erase k) hcard:=by
         intro S hS hEq;subst hEq;rfl
       exact hgen _ _ (hl_upd v)
     rw [hks_eq] at hp;exact hp.symm
   simp_rw [hks_indep]
   calc∑v:V,θ v*(qr L (qc τ⁻¹ ((leftPos f0).erase k) hcard)*u.1 (qe g0 v))
       =qr L (qc τ⁻¹ ((leftPos f0).erase k) hcard)* ∑v:V,θ v*u.1 (qe g0 v):=by
         rw [mul_sum];refine sum_congr rfl fun v _=>by ring
     _=qr L (qc τ⁻¹ ((leftPos f0).erase k) hcard)*(qR L θ r i u).1 g0:=rfl
     _=0:=by rw [hu];simp
 apply Subtype.ext;funext g
 simp only [qR,contractT,homotopySym,LinearMap.coe_comp,Function.comp_apply, Submodule.coe_subtype,reynoldsT,LinearMap.coe_mk,AddHom.coe_mk, Submodule.coe_zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,permT]
 simp_rw [mul_left_comm (θ _)]
 rw [←mul_sum];refine mul_eq_zero_of_right _ ?_
 simp_rw [mul_sum]
 rw [sum_comm]
 refine sum_eq_zero fun σ _=>?_
 let Sg:Finset (Fin (r+1)):=(leftPos g.1).map ⟨Fin.castSucc,Fin.castSucc_injective r⟩
 have hSg_eq:∀v:V,leftPos (qe g v).1=Sg:=fun v=>by
   ext t;refine Fin.lastCases ?_ ?_ t
   · dsimp only [leftPos,qe,Sg]
     simp only [mem_filter,mem_univ,true_and,mem_map, Function.Embedding.coeFn_mk,Fin.snoc_last,Sum.isLeft_inr,Bool.false_eq_true, false_iff,not_exists,not_and]
     intro s _;exact Fin.castSucc_ne_last s
   · intro s
     dsimp only [leftPos,qe,Sg]
     simp only [mem_filter,mem_univ,true_and,mem_map, Function.Embedding.coeFn_mk,Fin.snoc_castSucc]
     exact ⟨fun hs=>⟨s,hs,rfl⟩,by rintro ⟨s',hs',h⟩;exact Fin.castSucc_injective r h▸hs'⟩
 have hSg_card:Sg.card=i+1:=by rw [card_map,g.2]
 have hks_const:∀v:V, qc σ⁻¹ (leftPos (qe g v).1) (qe g v).2= qc σ⁻¹ Sg hSg_card:=fun v=>by
   have hgen:∀(S:Finset (Fin (r+1))) (hS:S.card=i+1), S=Sg→ qc σ⁻¹ S hS=qc σ⁻¹ Sg hSg_card:=by
     intro S hS hEq;subst hEq;rfl
   exact hgen _ _ (hSg_eq v)
 simp_rw [hks_const]
 have hpull:(∑v:V,θ v*(qr L (qc σ⁻¹ Sg hSg_card)* homotopyT L QE QV Hmat (r+1) i u.1 (permAct σ⁻¹ (qe g v))))= qr L (qc σ⁻¹ Sg hSg_card)* ∑v:V,θ v*homotopyT L QE QV Hmat (r+1) i u.1 (permAct σ⁻¹ (qe g v)):=by
   rw [mul_sum];refine sum_congr rfl fun v _=>by ring
 rw [hpull]
 refine mul_eq_zero_of_right _ ?_
 simp_rw [zr,Finset.sum_apply,mul_sum]
 rw [sum_comm]
 refine sum_eq_zero fun j _=>?_
 let k:Fin (r+1):=σ⁻¹ (Fin.last r)
 by_cases hkj:k=j
 ·
   refine sum_eq_zero fun v _=>?_
   have hval:(permAct σ⁻¹ (qe g v)).1 j=Sum.inr v:=by
     change (qe g v).1 (σ j)=Sum.inr v
     rw [←hkj,show σ k=Fin.last r from σ.apply_symm_apply _];simp [qe]
   have hslot0:slotH L QE QV Hmat (r+1) i j u.1 (permAct σ⁻¹ (qe g v))=0:=by
     change (match hf:(permAct σ⁻¹ (qe g v)).1 j with
       | Sum.inr _=>(0:L)
       | Sum.inl _=>_)=0
     rw [hval]
   rw [hslot0,mul_zero]
 · by_cases hV:Nonempty V
   swap
   · exact sum_eq_zero fun v _=>(hV ⟨v⟩).elim
   have:Nonempty V:=hV
   have hfj_indep:∀v:V,(permAct σ⁻¹ (qe g v)).1 j= (qe g (Classical.arbitrary V)).1 (σ j):=fun v=>by
     have hne:σ j≠Fin.last r:=fun h=>hkj (by dsimp only [k];rw [←h];exact σ.symm_apply_apply j)
     change (qe g v).1 (σ j)=_
     obtain ⟨s,hs⟩:=Fin.exists_castSucc_eq.mpr hne
     rw [←hs];simp [qe]
   cases hfj:(qe g (Classical.arbitrary V)).1 (σ j) with
   | inr _=>
     refine sum_eq_zero fun v _=>?_
     have hval:(permAct σ⁻¹ (qe g v)).1 j=Sum.inr _:=(hfj_indep v).trans hfj
     have hslot0:slotH L QE QV Hmat (r+1) i j u.1 (permAct σ⁻¹ (qe g v))=0:=by
       change (match hf:(permAct σ⁻¹ (qe g v)).1 j with
         | Sum.inr _=>(0:L)
         | Sum.inl _=>_)=0
       rw [hval]
     rw [hslot0,mul_zero]
   | inl ej=>
     let Sg':Finset (Fin (r+1)):=Sg.map σ⁻¹.toEmbedding
     have hl_eq:∀v:V,leftPos (permAct σ⁻¹ (qe g v)).1=Sg':=fun v=>by
       ext t
       simp only [leftPos,Sg',mem_map,mem_filter,mem_univ,true_and, coe_toEmbedding]
       constructor
       · intro ht
         refine ⟨σ t,?_,σ.symm_apply_apply t⟩
         rw [←hSg_eq v];exact mem_filter.mpr ⟨mem_univ _,ht⟩
       · rintro ⟨x,hx,rfl⟩
         rw [←hSg_eq v] at hx
         change ((qe g v).1 (σ (σ⁻¹ x))).isLeft=true
         rw [show σ (σ⁻¹ x)=x from σ.apply_symm_apply x]
         exact (mem_filter.mp hx).2
     have hslot_val:∀v:V, slotH L QE QV Hmat (r+1) i j u.1 (permAct σ⁻¹ (qe g v))= ((-1:L)^qd Sg' j)* ∑q:TIdx E V (r+1) i, match q.1 j with
             | Sum.inl _=>0
             | Sum.inr vj=>
               (∏t∈univ.filter (· < j), qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* u.1 q:=by
       intro v
       have hval:(permAct σ⁻¹ (qe g v)).1 j=Sum.inl ej:=(hfj_indep v).trans hfj
       change (match hf:(permAct σ⁻¹ (qe g v)).1 j with
         | Sum.inr _=>(0:L)
         | Sum.inl e=>((-1:L)^qd (leftPos (permAct σ⁻¹ (qe g v)).1) j)*_)=_
       rw [hval,hl_eq v];dsimp only
       congr 1;refine sum_congr rfl fun q _=>?_
       cases q.1 j<;>rfl
     simp_rw [hslot_val]
     let termVQ:V→ TIdx E V (r+1) i→ L:=fun v q=>
       match q.1 j with
       | Sum.inl _=>0
       | Sum.inr vj=>
         (∏t∈univ.filter (· < j), qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* u.1 q
     have hpull2:(∑v:V,θ v*(((-1:L)^qd Sg' j)*∑q:TIdx E V (r+1) i,termVQ v q))= ((-1:L)^qd Sg' j)*∑q:TIdx E V (r+1) i,∑v:V,θ v*termVQ v q:=by
       calc (∑v:V,θ v*(((-1:L)^qd Sg' j)*∑q:TIdx E V (r+1) i,termVQ v q))
           =∑v:V,((-1:L)^qd Sg' j)*(θ v*∑q:TIdx E V (r+1) i,termVQ v q):=
             sum_congr rfl fun v _=>by ring
         _=((-1:L)^qd Sg' j)*∑v:V,∑q:TIdx E V (r+1) i,θ v*termVQ v q:=by
             rw [←mul_sum];congr 1;exact sum_congr rfl fun v _=>mul_sum _ _ _
         _=_:=by rw [sum_comm]
     rw [hpull2]
     refine mul_eq_zero_of_right _ ?_
     let v₀:V:=Classical.arbitrary V
     let fBase:Fin (r+1)→ E⊕V:=fun t=>(qe g v₀).1 (σ t)
     have hf_off_k:∀(v:V) (t:Fin (r+1)),t≠k→ (permAct σ⁻¹ (qe g v)).1 t=fBase t:=fun v t ht=>by
       have hne:σ t≠Fin.last r:=fun h=>ht (by dsimp only [k];rw [←h];exact (σ.symm_apply_apply t).symm)
       change (qe g v).1 (σ t)=(qe g v₀).1 (σ t)
       obtain ⟨s,hs⟩:=Fin.exists_castSucc_eq.mpr hne
       rw [←hs];simp [qe]
     have hf_at_k:∀v:V,(permAct σ⁻¹ (qe g v)).1 k=Sum.inr v:=fun v=>by
       change (qe g v).1 (σ (σ⁻¹ (Fin.last r)))=Sum.inr v
       rw [show σ (σ⁻¹ (Fin.last r))=Fin.last r from σ.apply_symm_apply _];simp [qe]
     let Woff:TIdx E V (r+1) i→ L:=fun q=>
       match q.1 j with
       | Sum.inl _=>0
       | Sum.inr vj=>
         (∏t∈(univ.filter (· < j)).erase k,qa L QE QV (fBase t) (q.1 t))* Hmat ej vj* (∏t∈(univ.filter (j< ·)).erase k, qa L (1:Matrix E E L) (1:Matrix V V L) (fBase t) (q.1 t))
     have hinner_v:∀q:TIdx E V (r+1) i, (∑v:V,θ v* match q.1 j with
           | Sum.inl _=>0
           | Sum.inr vj=>
             (∏t∈univ.filter (· < j), qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* u.1 q)= Woff q*(match q.1 k with| Sum.inl _=>0| Sum.inr vk=>θ vk)*u.1 q:=by
       intro q
       cases hqj:q.1 j with
       | inl _=>simp [Woff,hqj]
       | inr vj=>
         rcases lt_or_gt_of_ne hkj with hlt| hgt
         ·
           have hk_mem:k∈univ.filter (· < j):=mem_filter.mpr ⟨mem_univ _,hlt⟩
           have hk_not:k∉univ.filter (j< ·):=by
             simp [not_lt.mpr (le_of_lt hlt)]
           have hterm:∀v:V, θ v*((∏t∈univ.filter (· < j), qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* u.1 q)= (Woff q*u.1 q)*(θ v*qa L QE QV (Sum.inr v) (q.1 k)):=by
             intro v
             rw [←mul_prod_erase _ _ hk_mem,hf_at_k v]
             have hp1:(∏t∈(univ.filter (· < j)).erase k, qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))= ∏t∈(univ.filter (· < j)).erase k,qa L QE QV (fBase t) (q.1 t):=
               prod_congr rfl fun t ht=>by rw [hf_off_k v t (ne_of_mem_erase ht)]
             have hp2:(∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))= ∏t∈(univ.filter (j< ·)).erase k, qa L (1:Matrix E E L) (1:Matrix V V L) (fBase t) (q.1 t):=by
               rw [erase_eq_of_notMem hk_not]
               refine prod_congr rfl fun t ht=>?_
               have hne:t≠k:=fun h=>hk_not (h▸ht)
               rw [hf_off_k v t hne]
             rw [hp1,hp2];dsimp only [Woff];rw [hqj];ring
           simp_rw [hterm,←mul_sum]
           cases hqk:q.1 k with
           | inl _=>simp [qa]
           | inr vk=>
             have hs:(∑v:V,θ v*qa L QE QV (Sum.inr v) (Sum.inr vk))=θ vk:=hθQV vk
             rw [hs];ring
         ·
           have hk_mem:k∈univ.filter (j< ·):=mem_filter.mpr ⟨mem_univ _,hgt⟩
           have hk_not:k∉univ.filter (· < j):=by
             simp [not_lt.mpr (le_of_lt hgt)]
           have hterm:∀v:V, θ v*((∏t∈univ.filter (· < j), qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* Hmat ej vj* (∏t∈univ.filter (j< ·), qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))* u.1 q)= (Woff q*u.1 q)*(θ v*qa L (1:Matrix E E L) (1:Matrix V V L) (Sum.inr v) (q.1 k)):=by
             intro v
             rw [←mul_prod_erase _ _ hk_mem,hf_at_k v]
             have hp1:(∏t∈univ.filter (· < j), qa L QE QV ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))= ∏t∈(univ.filter (· < j)).erase k,qa L QE QV (fBase t) (q.1 t):=by
               rw [erase_eq_of_notMem hk_not]
               refine prod_congr rfl fun t ht=>?_
               have hne:t≠k:=fun h=>hk_not (h▸ht)
               rw [hf_off_k v t hne]
             have hp2:(∏t∈(univ.filter (j< ·)).erase k, qa L (1:Matrix E E L) (1:Matrix V V L) ((permAct σ⁻¹ (qe g v)).1 t) (q.1 t))= ∏t∈(univ.filter (j< ·)).erase k, qa L (1:Matrix E E L) (1:Matrix V V L) (fBase t) (q.1 t):=
               prod_congr rfl fun t ht=>by rw [hf_off_k v t (ne_of_mem_erase ht)]
             rw [hp1,hp2];dsimp only [Woff];rw [hqj];ring
           simp_rw [hterm,←mul_sum]
           cases hqk:q.1 k with
           | inl _=>simp [qa]
           | inr vk=>
             have hs:(∑v:V,θ v*qa L (1:Matrix E E L) (1:Matrix V V L) (Sum.inr v) (Sum.inr vk))=θ vk:=by
               change∑v:V,θ v*(1:Matrix V V L) v vk=θ vk
               simp [one_apply]
             rw [hs];ring
     dsimp only [termVQ]
     simp_rw [hinner_v]
     let proj:TIdx E V (r+1) i→ (Fin (r+1)→ E⊕V):=fun q=>Function.update q.1 k (Sum.inr v₀)
     rw [←sum_fiberwise_of_maps_to (t:=univ.image proj)
       (fun q _=>mem_image_of_mem proj (mem_univ q))]
     refine sum_eq_zero fun f0 hf0=>?_
     rcases mem_image.mp hf0 with ⟨q₀,_,rfl⟩
     by_cases hex:∃q:TIdx E V (r+1) i,proj q=proj q₀∧(q.1 k).isLeft=false
     · rcases hex with ⟨q₁,hq1_proj,hq1_right⟩
       have hcard0:((leftPos (proj q₀)).erase k).card=i:=by
         have hl:leftPos q₁.1=(leftPos (proj q₀)).erase k:=by
           ext t;by_cases ht:t=k
           · subst ht;simp [leftPos,hq1_right]
           · have hpt:q₁.1 t=proj q₀ t:=by
               rw [←hq1_proj];simp [proj,Function.update_of_ne ht]
             simp [leftPos,ht,hpt]
         rw [←hl,q₁.2]
       have hW_const:∀q:TIdx E V (r+1) i,proj q=proj q₀→ Woff q=Woff q₁:=fun q hqp=>by
         have hpt:∀t≠k,q.1 t=q₁.1 t:=fun t ht=>by
           have h1:proj q t=q.1 t:=by simp [proj,Function.update_of_ne ht]
           have h2:proj q₁ t=q₁.1 t:=by simp [proj,Function.update_of_ne ht]
           rw [←h1,←h2,hqp,hq1_proj]
         dsimp only [Woff]
         rw [hpt j (Ne.symm hkj)]
         cases q₁.1 j with
         | inl _=>rfl
         | inr vj=>
           dsimp only
           congr 1
           · congr 1
             exact prod_congr rfl fun t ht=>by rw [hpt t (ne_of_mem_erase ht)]
           · exact prod_congr rfl fun t ht=>by rw [hpt t (ne_of_mem_erase ht)]
       let mkQ:V→ TIdx E V (r+1) i:=fun vk=>
         ⟨Function.update (proj q₀) k (Sum.inr vk),by
           have:leftPos (Function.update (proj q₀) k (Sum.inr vk))=(leftPos (proj q₀)).erase k:=by
             ext t;by_cases ht:t=k
             · subst ht;simp [leftPos]
             · simp [leftPos,ht]
           rw [this,hcard0]⟩
       have hfib_sum:(∑q∈univ.filter (fun q:TIdx E V (r+1) i=>proj q=proj q₀), Woff q*(match q.1 k with| Sum.inl _=>0| Sum.inr vk=>θ vk)*u.1 q)= Woff q₁*∑vk:V,θ vk*u.1 (mkQ vk):=by
         rw [mul_sum]
         have hsub:(∑q∈univ.filter (fun q:TIdx E V (r+1) i=>proj q=proj q₀), Woff q*(match q.1 k with| Sum.inl _=>0| Sum.inr vk=>θ vk)*u.1 q)= ∑q∈univ.filter (fun q:TIdx E V (r+1) i=>proj q=proj q₀∧(q.1 k).isLeft=false), Woff q*(match q.1 k with| Sum.inl _=>0| Sum.inr vk=>θ vk)*u.1 q:=by
           symm
           refine sum_subset (fun q hq=>by
             have h:=(mem_filter.mp hq).2
             exact mem_filter.mpr ⟨mem_univ _,h.1⟩) fun q hq hnot=>?_
           have hqp:=(mem_filter.mp hq).2
           cases hqk:q.1 k with
           | inl _=>simp
           | inr vk=>
             exfalso;exact hnot (mem_filter.mpr ⟨mem_univ _,hqp,by simp [hqk]⟩)
         rw [hsub]
         symm
         refine sum_bij (fun vk _=>mkQ vk) ?_ ?_ ?_ ?_
         · intro vk _
           refine mem_filter.mpr ⟨mem_univ _,?_,by simp [mkQ]⟩
           funext t;by_cases ht:t=k
           · subst ht;simp [proj,mkQ]
           · simp [proj,mkQ,Function.update_of_ne ht]
         · intro v1 _ v2 _ heq
           have:=congrFun (congrArg Subtype.val heq) k
           simp only [mkQ,Function.update_self] at this
           exact Sum.inr.inj this
         · intro q hq
           have hq2:=(mem_filter.mp hq).2
           cases hqk:q.1 k with
           | inl _=>exfalso;have:=hq2.2;simp [hqk] at this
           | inr vk=>
             refine ⟨vk,mem_univ _,?_⟩
             apply Subtype.ext;funext t
             by_cases ht:t=k
             · subst ht;simp [mkQ,hqk]
             · simp only [mkQ,Function.update_of_ne ht]
               rw [←hq2.1];simp [proj,Function.update_of_ne ht]
         · intro vk _
           have hqp:proj (mkQ vk)=proj q₀:=by
             funext t;by_cases ht:t=k
             · subst ht;simp [proj,mkQ]
             · simp [proj,mkQ,Function.update_of_ne ht]
           rw [hW_const (mkQ vk) hqp]
           simp only [mkQ,Function.update_self];ring
       rw [hfib_sum,hcontract_at k (proj q₀) hcard0,mul_zero]
     · push Not at hex
       refine sum_eq_zero fun q hq=>?_
       have hqp:=(mem_filter.mp hq).2
       have hL:(q.1 k).isLeft=true:=by
         have:=hex q hqp;cases hb:(q.1 k).isLeft<;>simp_all
       cases hqk:q.1 k with
       | inl _=>simp
       | inr _=>simp [hqk] at hL
end KernelHomotopy

section HomologicalHelpers
lemma zx {L:Type*} [CommRing L]
   {C₀ C₁ C₂ D₀ D₁ D₂ C'₁ D'₁:Type*}
   [AddCommGroup C₀] [Module L C₀] [AddCommGroup C₁] [Module L C₁] [AddCommGroup C₂] [Module L C₂]
   [AddCommGroup D₀] [Module L D₀] [AddCommGroup D₁] [Module L D₁] [AddCommGroup D₂] [Module L D₂]
   [AddCommGroup C'₁] [Module L C'₁] [AddCommGroup D'₁] [Module L D'₁]
   {dC₀:C₀→ₗ[L] C₁} {dC₁:C₁→ₗ[L] C₂}
   {dD₀:D₀→ₗ[L] D₁} {dD₁:D₁→ₗ[L] D₂}
   {f₁:C₁→ₗ[L] D₁} {f'₁:C'₁→ₗ[L] D'₁}
   (pC₁:C₁→ₗ[L] C'₁) (iC₁:C'₁→ₗ[L] C₁) (hC₁:C₁→ₗ[L] C₀) (hC₂:C₂→ₗ[L] C₁)
   (pD₁:D₁→ₗ[L] D'₁) (iD₁:D'₁→ₗ[L] D₁) (hD₁:D₁→ₗ[L] D₀) (hD₂:D₂→ₗ[L] D₁)
   (hdC_iC:∀x',dC₁ (iC₁ x')=0)
   (hpC_iC:∀x',pC₁ (iC₁ x')=x')
   (hhC:∀x,dC₀ (hC₁ x)+hC₂ (dC₁ x)=x-iC₁ (pC₁ x))
   (hpD_dD:∀w,pD₁ (dD₀ w)=0)
   (hhD:∀y,dD₀ (hD₁ y)+hD₂ (dD₁ y)=y-iD₁ (pD₁ y))
   (hf_ker:∀x,dC₁ x=0→ dD₁ (f₁ x)=0)
   (hp_comm:∀x,pD₁ (f₁ x)=f'₁ (pC₁ x))
   (hbij:Function.Bijective f'₁):
   IsQisTrip dC₀ dC₁ dD₀ dD₁ f₁:=by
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
   have hpx0:f'₁ (pC₁ x)=0:=by rw [←hp_comm,hfw,hpD_dD]
   have hp0:pC₁ x=0:=hbij.1 (hpx0.trans (map_zero f'₁).symm)
   have hh:=hhC x
   rw [hdx,hp0,map_zero,map_zero,add_zero,sub_zero] at hh
   exact ⟨hC₁ x,hh⟩
def qw (L:Type*) [CommRing L] (q:ℤ):L:=
 if q%2=0 then 1 else-1
lemma intSignL_sq (L:Type*) [CommRing L] (q:ℤ):
   qw L q*qw L q=1:=by
 dsimp only [qw];split_ifs<;>ring
lemma intSignL_add_one (L:Type*) [CommRing L] (q:ℤ):
   qw L (q+1)=-qw L q:=by
 dsimp only [qw]
 by_cases h1:q%2=0
 · rw [if_neg (by omega),if_pos h1]
 · rw [if_pos (by omega),if_neg h1];ring
lemma intSignL_sub_one (L:Type*) [CommRing L] (q:ℤ):
   qw L (q-1)=-qw L q:=by
 have h:=intSignL_add_one L (q-1)
 rw [sub_add_cancel] at h
 calc qw L (q-1)=-(-qw L (q-1)):=(neg_neg _).symm
   _=-qw L q:=by rw [←h]
lemma intSignL_neg_nat (L:Type*) [CommRing L] (j:ℕ):
   qw L (-(j:ℤ))=(-1:L)^j:=by
 induction j with
 | zero=>simp [qw]
 | succ j ih=>
   have h:-((j+1:ℕ):ℤ)=-(j:ℤ)-1:=by omega
   rw [h,intSignL_sub_one,ih,pow_succ];ring
end HomologicalHelpers
section KernelComplex
variable (L:Type) [CommRing L] [Algebra ℂ L]
def qj {E V:Type} {r i₁ i₂:ℕ} (h:i₁=i₂):
   SymMod L E V r i₁≃ₗ[L] SymMod L E V r i₂:=
 h▸LinearEquiv.refl L _
omit [Algebra ℂ L] in
lemma castSymMod_val {E V:Type} {r i₁ i₂:ℕ} (h:i₁=i₂)
   (u:SymMod L E V r i₁) (f:TIdx E V r i₂):
   (qj L h u).1 f=u.1 ⟨f.1,h▸f.2⟩:=by
 subst h;rfl
abbrev KMod (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r' k:ℕ):Submodule L (SymMod L E V (r'+1) k):=
 LinearMap.ker (qR L θ r' k)
def zI {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {r' k₁ k₂:ℕ} (h:k₁=k₂):
   KMod L E V θ r' k₁≃ₗ[L] KMod L E V θ r' k₂:=
 h▸LinearEquiv.refl L _
def diffK {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (r' k:ℕ):
   KMod L E V θ r' (k+1)→ₗ[L] KMod L E V θ r' k where
 toFun u:=
   ⟨diffSym L φ (r'+1) k u.1,by
     rw [LinearMap.mem_ker,contractSym_comm_diff L φ θ hθφ r' k u.1, LinearMap.mem_ker.mp u.2,map_zero]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
def mapK {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r' k:ℕ):
   KMod L E₁ V₁ θ₁ r' k→ₗ[L] KMod L E₂ V₂ θ₂ r' k where
 toFun u:=
   ⟨mapSym L fE fV (r'+1) k u.1,by
     rw [LinearMap.mem_ker,contractSym_natural L fE fV θ₁ θ₂ hθ r' k u.1, LinearMap.mem_ker.mp u.2,map_zero]⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
noncomputable def homotopyK {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V→ L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v') (r' k:ℕ):
   KMod L E V θ r' k→ₗ[L] KMod L E V θ r' (k+1) where
 toFun u:=
   ⟨homotopySym L QE QV Hmat (r'+1) k u.1, contractSym_homotopySym_eq_zero L QE QV Hmat θ hθQV r' k u.1 (LinearMap.mem_ker.mp u.2)⟩
 map_add' _ _:=Subtype.ext (map_add _ _ _)
 map_smul' _ _:=Subtype.ext (map_smul _ _ _)
omit [Algebra ℂ L] in
lemma KMod_split_subsingleton (r' k:ℕ) (hk:k≤ r'):
   Subsingleton (KMod L (Fin (r'+1)) Unit (fun _=>1) r' k):=by
 refine ⟨fun u v=>Subtype.ext (Subtype.ext (funext fun f=>?_))⟩
 have hzero:∀w:KMod L (Fin (r'+1)) Unit (fun _=>1) r' k,w.1.1 f=0:=by
   intro w
   have hex:∃t₀:Fin (r'+1),¬(f.1 t₀).isLeft=true:=by
     by_contra hall;push Not at hall
     have huniv:leftPos f.1=univ:=by ext t;simp [leftPos,hall t]
     have hc:(leftPos f.1).card=r'+1:=by rw [huniv,card_univ,Fintype.card_fin]
     rw [f.2] at hc;omega
   obtain ⟨t₀,ht₀⟩:=hex
   let σ:Perm (Fin (r'+1)):=Equiv.swap t₀ (Fin.last r')
   have hlast:¬((permAct σ⁻¹ f).1 (Fin.last r')).isLeft=true:=by
     change¬(f.1 (σ (Fin.last r'))).isLeft=true
     rw [show σ (Fin.last r')=t₀ from swap_apply_right t₀ (Fin.last r')]
     exact ht₀
   have hlast_eq:(permAct σ⁻¹ f).1 (Fin.last r')=Sum.inr ():=by
     cases h:(permAct σ⁻¹ f).1 (Fin.last r') with
     | inl _=>exfalso;exact hlast (by simp [h])
     | inr u=>cases u;rfl
   let g:TIdx (Fin (r'+1)) Unit r' k:=initRight (permAct σ⁻¹ f) (by simpa using hlast)
   have hsnoc:qe g ()=permAct σ⁻¹ f:=by
     apply Subtype.ext;funext t
     refine Fin.lastCases ?_ ?_ t
     · simp [qe,hlast_eq]
     · intro s;simp [qe,g,initRight]
   have hcw:=congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp w.2)) g
   change∑_v:Unit,(1:L)*w.1.1 (qe g ())=0 at hcw
   simp only [Fintype.sum_unique,one_mul,hsnoc] at hcw
   have hsym:=congrFun (w.1.2 σ) f
   dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk] at hsym
   rw [hcw,mul_zero] at hsym
   exact hsym.symm
 rw [hzero u,hzero v]
noncomputable def KMod_split_topEquiv (r':ℕ):
   KMod L (Fin (r'+1)) Unit (fun _=>1) r' (r'+1)≃ₗ[L] L where
 toFun u:=u.1.1 (topIdx (r'+1))
 invFun c:=
   ⟨c•topGenSym L (r'+1),by
     rw [LinearMap.mem_ker]
     apply Subtype.ext;funext g
     have hle:(leftPos g.1).card≤ Fintype.card (Fin r'):=card_le_univ _
     rw [Fintype.card_fin,g.2] at hle;omega⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv u:=Subtype.ext (eq_smul_topGenSym L (r'+1) u.1).symm
 right_inv c:=by
   change (c•topGenSym L (r'+1)).1 (topIdx (r'+1))=c
   simp [topGenSym_topIdx]
def KObj (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r':ℕ) (p:ℤ):Type:=
 PLift (-((r'+1:ℕ):ℤ)≤ p∧p≤ 0)→ KMod L E V θ r' (-p).toNat
instance instAddCommGroupKObj (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r':ℕ) (p:ℤ):AddCommGroup (KObj L E V θ r' p):=
 Pi.addCommGroup
instance instModuleKObj (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r':ℕ) (p:ℤ):Module L (KObj L E V θ r' p):=
 Pi.module _ _ _
def qm {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {r':ℕ} {p₁ p₂:ℤ} (h:p₁=p₂):
   KObj L E V θ r' p₁≃ₗ[L] KObj L E V θ r' p₂:=
 h▸LinearEquiv.refl L _
omit [Algebra ℂ L] in
lemma castKObj_rfl {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {r':ℕ} {p:ℤ} (h:p=p) (x:KObj L E V θ r' p):
   qm L h x=x:=rfl
omit [Algebra ℂ L] in
lemma qJ {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {r':ℕ} {p₁ p₂ p₃:ℤ} (h₁:p₁=p₂) (h₂:p₂=p₃)
   (x:KObj L E V θ r' p₁):
   qm L h₂ (qm L h₁ x)=qm L (h₁.trans h₂) x:=by
 subst h₁;subst h₂;rfl
def qg {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r' k:ℕ) {p:ℤ} (hp:-((r'+1:ℕ):ℤ)≤ p∧p≤ 0)
   (hk:(-p).toNat=k):
   KObj L E V θ r' p≃ₗ[L] KMod L E V θ r' k where
 toFun x:=zI L hk (x (PLift.up hp))
 invFun u _:=zI L hk.symm u
 map_add' _ _:=map_add _ _ _
 map_smul' c x:=by
   change zI L hk (c•x (PLift.up hp))=c•zI L hk (x (PLift.up hp))
   exact map_smul _ _ _
 left_inv x:=funext fun _=>by subst hk;rfl
 right_inv u:=by subst hk;rfl
omit [Algebra ℂ L] in
lemma qG {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r' k₁ k₂:ℕ) {p:ℤ} (hp:-((r'+1:ℕ):ℤ)≤ p∧p≤ 0)
   (hk₁:(-p).toNat=k₁) (hk₂:(-p).toNat=k₂) (u:KMod L E V θ r' k₁):
   qg L θ r' k₂ hp hk₂ ((qg L θ r' k₁ hp hk₁).symm u)= zI L (hk₁.symm.trans hk₂) u:=by
 subst hk₁;subst hk₂
 exact (qg L θ r' (-p).toNat hp rfl).apply_symm_apply u
omit [Algebra ℂ L] in
lemma qF {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r' k:ℕ) {p₁ p₂:ℤ} (hp:p₁=p₂)
   (h1:-((r'+1:ℕ):ℤ)≤ p₁∧p₁≤ 0) (h2:-((r'+1:ℕ):ℤ)≤ p₂∧p₂≤ 0)
   (hk1:(-p₁).toNat=k) (hk2:(-p₂).toNat=k) (x:KObj L E V θ r' p₁):
   qg L θ r' k h2 hk2 (qm L hp x)=qg L θ r' k h1 hk1 x:=by
 subst hp;rfl
omit [Algebra ℂ L] in
lemma qv {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r':ℕ) {p:ℤ} (hp:¬(-((r'+1:ℕ):ℤ)≤ p∧p≤ 0)):
   Subsingleton (KObj L E V θ r' p):=
 ⟨fun _ _=>funext fun h=>absurd h.down hp⟩
omit [Algebra ℂ L] in
lemma KObj_split_subsingleton (r':ℕ) {p:ℤ} (hp:p≠-((r'+1:ℕ):ℤ)):
   Subsingleton (KObj L (Fin (r'+1)) Unit (fun _=>1) r' p):=by
 by_cases hrg:-((r'+1:ℕ):ℤ)≤ p∧p≤ 0
 · let e:=qg L (E:=Fin (r'+1)) (V:=Unit) (fun _=>1) r' (-p).toNat hrg rfl
   have:=KMod_split_subsingleton L r' (-p).toNat (by omega)
   exact e.injective.subsingleton
 · exact qv L (fun _=>1) r' hrg
def KDiff {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ) (p:ℤ):
   KObj L E V θ r' p→ₗ[L] KObj L E V θ r' (p+1):=
 if h:-((r'+1:ℕ):ℤ)≤ p∧p< 0 then (qg L θ r' (-(p+1)).toNat (by omega) rfl).symm.toLinearMap.comp
     ((diffK L φ θ hθφ r' (-(p+1)).toNat).comp
       (qg L θ r' ((-(p+1)).toNat+1) (by omega) (by omega)).toLinearMap)
 else 0
lemma qV {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (r' k:ℕ) {p:ℤ}
   (hp:-((r'+1:ℕ):ℤ)≤ p∧p< 0) (hk:(-(p+1)).toNat=k) (x:KObj L E V θ r' p):
   qg L θ r' k (by omega) hk (KDiff L φ θ hθφ r' p x)= diffK L φ θ hθφ r' k (qg L θ r' (k+1) (by omega) (by omega) x):=by
 subst hk
 unfold KDiff;rw [dif_pos hp]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
lemma KDiff_castKObj {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ) {p₁ p₂:ℤ}
   (h:p₁=p₂) (x:KObj L E V θ r' p₁):
   KDiff L φ θ hθφ r' p₂ (qm L h x)=qm L (congrArg (· +1) h) (KDiff L φ θ hθφ r' p₁ x):=by
 subst h;rfl
def KMap {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r':ℕ) (p:ℤ):
   KObj L E₁ V₁ θ₁ r' p→ₗ[L] KObj L E₂ V₂ θ₂ r' p:=
 if h:-((r'+1:ℕ):ℤ)≤ p∧p≤ 0 then (qg L θ₂ r' (-p).toNat h rfl).symm.toLinearMap.comp
     ((mapK L fE fV θ₁ θ₂ hθ r' (-p).toNat).comp
       (qg L θ₁ r' (-p).toNat h rfl).toLinearMap)
 else 0
lemma zE {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r' k:ℕ) {p:ℤ}
   (hp:-((r'+1:ℕ):ℤ)≤ p∧p≤ 0) (hk:(-p).toNat=k) (x:KObj L E₁ V₁ θ₁ r' p):
   qg L θ₂ r' k hp hk (KMap L fE fV θ₁ θ₂ hθ r' p x)= mapK L fE fV θ₁ θ₂ hθ r' k (qg L θ₁ r' k hp hk x):=by
 subst hk
 unfold KMap;rw [dif_pos hp]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
lemma KMap_castKObj {E₁ V₁ E₂ V₂:Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
   [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
   (fE:Matrix E₂ E₁ L) (fV:Matrix V₂ V₁ L) (θ₁:V₁→ L) (θ₂:V₂→ L)
   (hθ:∀v₁:V₁,∑v₂:V₂,θ₂ v₂*fV v₂ v₁=θ₁ v₁) (r':ℕ) {p₁ p₂:ℤ}
   (h:p₁=p₂) (x:KObj L E₁ V₁ θ₁ r' p₁):
   KMap L fE fV θ₁ θ₂ hθ r' p₂ (qm L h x)=qm L h (KMap L fE fV θ₁ θ₂ hθ r' p₁ x):=by
 subst h;rfl
noncomputable def KHomotopy {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V→ L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v') (r':ℕ) (p:ℤ):
   KObj L E V θ r' p→ₗ[L] KObj L E V θ r' (p-1):=
 if h:-((r'+1:ℕ):ℤ)< p∧p≤ 0 then (qg L θ r' ((-p).toNat+1) (by omega) (by omega)).symm.toLinearMap.comp
     ((homotopyK L QE QV Hmat θ hθQV r' (-p).toNat).comp
       (qg L θ r' (-p).toNat (by omega) rfl).toLinearMap)
 else 0
lemma KHomotopy_castKObj {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (QE:Matrix E E L) (QV:Matrix V V L) (Hmat:Matrix E V L)
   (θ:V→ L) (hθQV:∀v':V,∑v:V,θ v*QV v v'=θ v') (r':ℕ) {p₁ p₂:ℤ}
   (h:p₁=p₂) (x:KObj L E V θ r' p₁):
   KHomotopy L QE QV Hmat θ hθQV r' p₂ (qm L h x)= qm L (congrArg (· -1) h) (KHomotopy L QE QV Hmat θ hθQV r' p₁ x):=by
 subst h;rfl
lemma split_mapI_comm_diff {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   {φ:V→ E→ L} (S:qp L E V E' V' (of φ)) (r i:ℕ) (u:SymMod L E' V' r (i+1)):
   diffSym L φ r i (mapSym L S.iE S.iV r (i+1) u)=0:=S.mapI_comm_diff r i u
lemma split_homotopy_eq {E V E' V':Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
   {φ:V→ E→ L} (S:qp L E V E' V' (of φ)) (r i:ℕ) (u:SymMod L E V r i):
   diffSym L φ r i (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i u)+ (match i,u with
      | 0,_=>0
      | i'+1,u=>homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H r i' (diffSym L φ r i' u))= u-mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u):=S.homotopy_eq r i u
lemma zd {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0)
   (hθL:∀v,S.pV () v=θ v):
   let hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v:=fun v=>by simp [hθL]
   let hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L):=fun _=>by
     have:=congrFun (congrFun S.hpiV ()) ();simpa [Matrix.mul_apply,hθL] using this
   let hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v':=fun v'=>by
     calc∑v:V,θ v*(S.iV*S.pV) v v'
         =∑v:V,(θ v*S.iV v ())*θ v':=
           sum_congr rfl fun v _=>by simp [Matrix.mul_apply,hθL];ring
       _=(∑v:V,θ v*S.iV v ())*θ v':=(sum_mul _ _ _).symm
       _=θ v':=by rw [hθI (),one_mul]
   (∀p x,KMap L S.pE S.pV θ (fun _=>1) hθP r' (p+1) (KDiff L φ θ hθφ r' p x)=0)∧ (∀p x',KDiff L φ θ hθφ r' p (KMap L S.iE S.iV (fun _=>1) θ hθI r' p x')=0)∧ (∀p x, qm L (sub_add_cancel p 1) (KDiff L φ θ hθφ r' (p-1)
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' p x))+ qm L (add_sub_cancel_right p 1) (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1)
       (KDiff L φ θ hθφ r' p x))= x-KMap L S.iE S.iV (fun _=>1) θ hθI r' p (KMap L S.pE S.pV θ (fun _=>1) hθP r' p x)):=by
 intro hθP hθI hθQV
 refine ⟨?_,?_,?_⟩
 · intro p x
   by_cases h:-((r'+1:ℕ):ℤ)≤ p∧p< 0
   · apply (qg L (fun _=>1) r' (-(p+1)).toNat (by omega) rfl).injective
     rw [map_zero,zE L S.pE S.pV θ (fun _=>1) hθP r' _ (by omega) rfl, qV L φ θ hθφ r' _ h rfl]
     exact Subtype.ext (S.mapP_comm_diff (r'+1) (-(p+1)).toNat _)
   · unfold KDiff;rw [dif_neg h,LinearMap.zero_apply,map_zero]
 · intro p x'
   by_cases h:-((r'+1:ℕ):ℤ)≤ p∧p< 0
   · apply (qg L θ r' (-(p+1)).toNat (by omega) rfl).injective
     rw [map_zero,qV L φ θ hθφ r' _ h rfl, zE L S.iE S.iV (fun _=>1) θ hθI r' _ (by omega) (by omega)]
     exact Subtype.ext (S.mapI_comm_diff (r'+1) (-(p+1)).toNat _)
   · unfold KDiff;rw [dif_neg h];rfl
 · intro p x
   by_cases hrg:-((r'+1:ℕ):ℤ)≤ p∧p≤ 0
   · have hmain:∀(k:ℕ) (hk:(-p).toNat=k), qg L θ r' k hrg hk
           (qm L (sub_add_cancel p 1) (KDiff L φ θ hθφ r' (p-1)
             (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' p x))+ qm L (add_sub_cancel_right p 1) (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1)
             (KDiff L φ θ hθφ r' p x)))= qg L θ r' k hrg hk
           (x-KMap L S.iE S.iV (fun _=>1) θ hθI r' p (KMap L S.pE S.pV θ (fun _=>1) hθP r' p x)):=by
       intro k hk
       rw [map_add,map_sub, qF L θ r' k (sub_add_cancel p 1) (by omega) hrg (by omega) hk, qF L θ r' k (add_sub_cancel_right p 1) (by omega) hrg (by omega) hk, zE L S.iE S.iV (fun _=>1) θ hθI r' k hrg hk, zE L S.pE S.pV θ (fun _=>1) hθP r' k hrg hk]
       let u:KMod L E V θ r' k:=qg L θ r' k hrg hk x
       have hT1:qg L θ r' k (by omega) (by omega)
           (KDiff L φ θ hθφ r' (p-1) (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' p x))= diffK L φ θ hθφ r' k (homotopyK L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' k u):=by
         by_cases hgt:-((r'+1:ℕ):ℤ)< p
         · rw [qV L φ θ hθφ r' k (by omega) (by omega)]
           congr 1
           unfold KHomotopy;rw [dif_pos ⟨hgt,hrg.2⟩]
           simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
           rw [qG L θ r' ((-p).toNat+1) (k+1) (by omega) (by omega) (by omega)]
           subst hk;rfl
         · have hp_top:p=-((r'+1:ℕ):ℤ):=by omega
           have hsub:Subsingleton (KObj L E V θ r' (p-1)):=qv L θ r' (by omega)
           rw [hsub.elim (KHomotopy _ _ _ _ _ _ _ _ x) 0,map_zero,map_zero]
           symm
           apply Subtype.ext
           have h0:homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k u.1=0:=by
             apply Subtype.ext;funext f
             have hle:(leftPos f.1).card≤ Fintype.card (Fin (r'+1)):=card_le_univ _
             rw [Fintype.card_fin,f.2] at hle;omega
           change diffSym L φ (r'+1) k (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k u.1)=0
           rw [h0,map_zero]
       rw [hT1]
       cases k with
       | zero=>
         have hp0:p=0:=by omega
         have hT2:qg L θ r' 0 (by omega) (by omega)
             (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1) (KDiff L φ θ hθφ r' p x))=0:=by
           unfold KDiff;rw [dif_neg (by omega),LinearMap.zero_apply,map_zero,map_zero]
         rw [hT2]
         apply Subtype.ext
         exact S.homotopy_eq (r'+1) 0 u.1
       | succ k'=>
         have hp_lt:p< 0:=by omega
         have h1:-((r'+1:ℕ):ℤ)< p+1∧p+1≤ 0:=by omega
         have hT2:qg L θ r' (k'+1) (by omega) (by omega)
             (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (p+1) (KDiff L φ θ hθφ r' p x))= homotopyK L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' k' (diffK L φ θ hθφ r' k' u):=by
           unfold KHomotopy;rw [dif_pos h1]
           simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
           rw [qG L θ r' ((-(p+1)).toNat+1) (k'+1) (by omega) (by omega) (by omega)]
           have hk':(-(p+1)).toNat=k':=by omega
           subst hk'
           dsimp only [zI,LinearEquiv.refl_apply]
           congr 1
           exact qV L φ θ hθφ r' (-(p+1)).toNat ⟨hrg.1,hp_lt⟩ rfl x
         rw [hT2]
         apply Subtype.ext
         exact S.homotopy_eq (r'+1) (k'+1) u.1
     exact (qg L θ r' (-p).toNat hrg rfl).injective (hmain (-p).toNat rfl)
   · exact (qv L θ r' hrg).elim _ _
end KernelComplex
section SymValAndHomMod
variable (L:Type) [CommRing L] [Algebra ℂ L]
def SymValMod (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (M:Type*) [AddCommGroup M] [Module L M]:Submodule L (TIdx E V r i→ M) where
 carrier:={α| ∀(σ:Perm (Fin r)) (f:TIdx E V r i), qr L (qc σ⁻¹ (leftPos f.1) f.2)•α (permAct σ⁻¹ f)=α f}
 zero_mem' _ _:=smul_zero _
 add_mem' {α β} hα hβ σ f:=by
   simp only [Pi.add_apply,smul_add,hα σ f,hβ σ f]
 smul_mem' c {α} hα σ f:=by
   simp only [Pi.smul_apply,smul_comm _ c,hα σ f]
lemma permT_single {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (σ:Perm (Fin r)) (g:TIdx E V r i):
   permT L σ (Pi.single g (1:L))= qr L (qc σ (leftPos g.1) g.2)•Pi.single (permAct σ g) (1:L):=by
 funext h
 dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
 by_cases hh:h=permAct σ g
 · subst hh
   rw [←za,inv_mul_cancel,qZ,Pi.single_eq_same,Pi.single_eq_same, mul_one,mul_one,zf]
 · have hne:permAct σ⁻¹ h≠g:=fun heq=>hh (by rw [←heq,←za,mul_inv_cancel,qZ])
   rw [Pi.single_eq_of_ne hne,Pi.single_eq_of_ne hh,mul_zero,mul_zero]
lemma reynoldsT_permT {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {r i:ℕ} (σ:Perm (Fin r)) (u:TMod L E V r i):
   reynoldsT L E V r i (permT L σ u)=reynoldsT L E V r i u:=by
 apply Subtype.ext;funext f
 change (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑τ:Perm (Fin r),permT L τ (permT L σ u)) f= (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑τ:Perm (Fin r),permT L τ u) f
 simp only [Pi.smul_apply,Finset.sum_apply]
 congr 1
 simp_rw [←permT_mul]
 exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ=>permT L τ u f)
noncomputable def symValEquiv (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (r i:ℕ) (M:Type*) [AddCommGroup M] [Module L M]:
   SymValMod L E V r i M≃ₗ[L] (SymMod L E V r i→ₗ[L] M) where
 toFun α:=
   {toFun:=fun u=>∑f:TIdx E V r i,u.1 f•α.1 f
    map_add':=fun u₁ u₂=>by simp [add_smul,sum_add_distrib]
    map_smul':=fun c u=>by
       simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul, smul_sum,mul_smul]}
 invFun Φ:=
   ⟨fun f=>Φ (reynoldsT L E V r i (Pi.single f (1:L))),fun σ f=>by
     have h1:=reynoldsT_permT L σ (Pi.single (permAct σ⁻¹ f) (1:L))
     rw [permT_single,map_smul,←za,mul_inv_cancel,qZ] at h1
     have hks:qc σ (leftPos (permAct σ⁻¹ f).1) (permAct σ⁻¹ f).2= qc σ⁻¹ (leftPos f.1) f.2:=by
       have:=zf σ⁻¹ f
       simpa using this
     rw [hks] at h1
     have h2:=congrArg Φ h1
     rw [map_smul] at h2
     have hsq:qr L (qc σ⁻¹ (leftPos f.1) f.2)* qr L (qc σ⁻¹ (leftPos f.1) f.2)=1:=by
       rw [←zF,Int.units_mul_self,qN]
     calc qr L (qc σ⁻¹ (leftPos f.1) f.2)•Φ (reynoldsT L E V r i (Pi.single (permAct σ⁻¹ f) 1))
         =qr L (qc σ⁻¹ (leftPos f.1) f.2)• (qr L (qc σ⁻¹ (leftPos f.1) f.2)•Φ (reynoldsT L E V r i (Pi.single f 1))):=by
             rw [h2]
       _=(qr L (qc σ⁻¹ (leftPos f.1) f.2)* qr L (qc σ⁻¹ (leftPos f.1) f.2))•Φ (reynoldsT L E V r i (Pi.single f 1)):=by
             rw [smul_smul]
       _=Φ (reynoldsT L E V r i (Pi.single f 1)):=by rw [hsq,one_smul]⟩
 map_add' α₁ α₂:=LinearMap.ext fun u=>by simp [smul_add,sum_add_distrib]
 map_smul' c α:=LinearMap.ext fun u=>by
   simp only [RingHom.id_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk, Submodule.coe_smul_of_tower,Pi.smul_apply,smul_sum,smul_comm _ c]
 left_inv α:=by
   apply Subtype.ext;funext f
   change∑g:TIdx E V r i,(reynoldsT L E V r i (Pi.single f (1:L))).1 g•α.1 g=α.1 f
   have hrey:∀g,(reynoldsT L E V r i (Pi.single f (1:L))).1 g= algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)*∑σ:Perm (Fin r),permT L σ (Pi.single f 1) g:=fun g=>by
     change (algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Perm (Fin r),permT L σ (Pi.single f 1)) g=_
     simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
   simp_rw [hrey,mul_smul,←smul_sum,sum_smul]
   rw [sum_comm]
   have hinner:∀σ:Perm (Fin r), (∑g:TIdx E V r i,permT L σ (Pi.single f (1:L)) g•α.1 g)=α.1 f:=fun σ=>by
     simp_rw [permT_single,Pi.smul_apply,smul_eq_mul]
     rw [sum_eq_single (permAct σ f)]
     · rw [Pi.single_eq_same,mul_one]
       have:=α.2 σ⁻¹ f
       simpa using this
     · intro g _ hne;rw [Pi.single_eq_of_ne hne,mul_zero,zero_smul]
     · intro h;exact absurd (mem_univ _) h
   simp_rw [hinner]
   rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin, ←Nat.cast_smul_eq_nsmul L,smul_smul]
   have h1:algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)*(Nat.factorial r:L)=1:=by
     have hnat:(Nat.factorial r:L)=algebraMap ℂ L (Nat.factorial r:ℂ):=by simp
     rw [hnat,←map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)),map_one]
   rw [h1,one_smul]
 right_inv Φ:=by
   apply LinearMap.ext;intro u
   change∑f:TIdx E V r i,u.1 f•Φ (reynoldsT L E V r i (Pi.single f (1:L)))=Φ u
   have hlin:(∑f:TIdx E V r i,u.1 f•Φ (reynoldsT L E V r i (Pi.single f (1:L))))= Φ (reynoldsT L E V r i (∑f:TIdx E V r i,u.1 f•Pi.single f (1:L))):=by
     rw [map_sum,map_sum]
     refine sum_congr rfl fun f _=>by rw [map_smul,map_smul]
   rw [hlin]
   have hu:(∑f:TIdx E V r i,u.1 f•Pi.single f (1:L))=u.1:=by
     funext g
     rw [Finset.sum_apply,sum_eq_single g]
     · simp
     · intro f _ hne;simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h;exact absurd (mem_univ g) h
   rw [hu,reynoldsT_incl]
lemma symValEquiv_symm_comp_diffSym {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {M:Type*} [AddCommGroup M] [Module L M]
   (φ:V→ E→ L) (r i:ℕ) (Φ:SymMod L E V r i→ₗ[L] M) (f:TIdx E V r (i+1)):
   ((symValEquiv L E V r (i+1) M).symm (Φ.comp (diffSym L φ r i))).1 f= ∑j:Fin r,match hf:f.1 j with
       | Sum.inr _=>(0:M)
       | Sum.inl e=>((-1:L)^qd (leftPos f.1) j)• ∑v:V,φ v e•((symValEquiv L E V r i M).symm Φ).1 (qq f j (by rw [hf];simp) v):=by
 let α:=(symValEquiv L E V r i M).symm Φ
 have hΦ:Φ=symValEquiv L E V r i M α:=((symValEquiv L E V r i M).apply_symm_apply Φ).symm
 change Φ (diffSym L φ r i (reynoldsT L E V r (i+1) (Pi.single f 1)))=_
 rw [hΦ]
 change∑g:TIdx E V r i,(diffT L φ r i (reynoldsT L E V r (i+1) (Pi.single f 1)).1 g)•α.1 g=_
 have hcomm:diffT L φ r i (reynoldsT L E V r (i+1) (Pi.single f 1)).1= (reynoldsT L E V r i (diffT L φ r i (Pi.single f 1))).1:=by
   have hrey:∀(k:ℕ) (w:TMod L E V r k), (reynoldsT L E V r k w).1= algebraMap ℂ L ((Nat.factorial r:ℂ)⁻¹)•∑σ:Perm (Fin r),permT L σ w:=fun _ _=>rfl
   rw [hrey,hrey,map_smul,map_sum]
   congr 1
   exact sum_congr rfl fun σ _=>diffT_permT L φ r i σ (Pi.single f 1)
 rw [hcomm]
 have hrey_drop:∀w:TMod L E V r i, (∑g:TIdx E V r i,(reynoldsT L E V r i w).1 g•α.1 g)=∑g:TIdx E V r i,w g•α.1 g:=by
   intro w
   have hw:w=∑h:TIdx E V r i,w h•Pi.single h (1:L):=by
     funext g;rw [Finset.sum_apply,sum_eq_single g]
     · simp
     · intro h _ hne;simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · intro h;exact absurd (mem_univ g) h
   conv_lhs=>rw [hw,map_sum]
   simp_rw [Submodule.coe_sum,Finset.sum_apply,sum_smul]
   rw [sum_comm]
   refine sum_congr rfl fun h _=>?_
   simp_rw [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_smul,←smul_sum]
   congr 1
   exact congrFun (congrArg Subtype.val ((symValEquiv L E V r i M).left_inv α)) h
 rw [hrey_drop]
 have hsingle:∀g:TIdx E V r i, diffT L φ r i (Pi.single (M:=fun _=>L) f (1:L)) g= ∑j:Fin r,match hg:g.1 j with
         | Sum.inl _=>(0:L)
         | Sum.inr v=>((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*(Pi.single (M:=fun _=>L) f (1:L) (qb g j (by rw [hg];simp) e)):=
   fun _=>rfl
 simp_rw [hsingle,sum_smul]
 rw [sum_comm]
 refine sum_congr rfl fun j _=>?_
 split
 · rename_i _ hfj
   refine sum_eq_zero fun g _=>?_
   split
   · exact zero_smul L _
   · rename_i v hg
     have h0:∑e:E,φ v e*Pi.single (M:=fun _=>L) f (1:L) (qb g j (by rw [hg];simp) e)=0:=by
       refine sum_eq_zero fun e _=>?_
       have hne:qb g j (by rw [hg];simp) e≠f:=fun heq=>by
         have:=congrFun (congrArg Subtype.val heq) j
         simp only [qb,Function.update_self,hfj] at this;cases this
       rw [Pi.single_eq_of_ne hne,mul_zero]
     rw [h0,mul_zero,zero_smul]
 · rename_i e₀ hfj
   rw [smul_sum]
   have hterm:∀g:TIdx E V r i, (match hg:g.1 j with
         | Sum.inl _=>(0:L)
         | Sum.inr v=>((-1:L)^qd (leftPos g.1) j)* ∑e:E,φ v e*Pi.single (M:=fun _=>L) f (1:L) (qb g j (by rw [hg];simp) e))•α.1 g= match hg:g.1 j with
         | Sum.inl _=>(0:M)
         | Sum.inr v=>
           if g=qq f j (by rw [hfj];simp) v then ((-1:L)^qd (leftPos f.1) j)•(φ v e₀•α.1 (qq f j (by rw [hfj];simp) v))
           else 0:=fun g=>by
     split
     · exact zero_smul L _
     · rename_i v hg
       by_cases hgf:g=qq f j (by rw [hfj];simp) v
       · rw [if_pos hgf]
         have hupd:qb g j (by rw [hg];simp) e₀=f:=by
           apply Subtype.ext;funext t
           by_cases htj:t=j
           · subst htj;simp [qb,hfj]
           · have hgt:g.1 t=(qq f j (by rw [hfj];simp) v).1 t:=congrFun (congrArg Subtype.val hgf) t
             simp only [qb,Function.update_of_ne htj,hgt,qq]
         have hrk:qd (leftPos g.1) j=qd (leftPos f.1) j:=by
           rw [←hupd,zb]
           dsimp only [qd]
           refine congrArg card ?_
           ext t;simp only [mem_filter,mem_insert]
           exact ⟨fun ⟨h1,h2⟩=>⟨Or.inr h1,h2⟩, fun ⟨h1,h2⟩=>⟨h1.resolve_left (fun he=>lt_irrefl j (he▸h2)),h2⟩⟩
         rw [sum_eq_single e₀]
         · rw [hupd,Pi.single_eq_same,mul_one,hrk,hgf,mul_smul]
         · intro e _ hne
           have hne':qb g j (by rw [hg];simp) e≠f:=fun heq=>by
             have:=congrFun (congrArg Subtype.val heq) j
             simp only [qb,Function.update_self,hfj] at this
             exact hne (Sum.inl.inj this)
           rw [Pi.single_eq_of_ne hne',mul_zero]
         · intro h;exact absurd (mem_univ e₀) h
       · rw [if_neg hgf]
         have h0:∑e:E,φ v e*Pi.single (M:=fun _=>L) f (1:L) (qb g j (by rw [hg];simp) e)=0:=by
           refine sum_eq_zero fun e _=>?_
           have hne:qb g j (by rw [hg];simp) e≠f:=fun heq=>hgf (by
             apply Subtype.ext;funext t
             by_cases htj:t=j
             · subst htj;simp [qq,hg]
             · have:=congrFun (congrArg Subtype.val heq) t
               simp only [qb,Function.update_of_ne htj] at this
               simp [qq,htj,this])
           rw [Pi.single_eq_of_ne hne,mul_zero]
         rw [h0,mul_zero,zero_smul]
   simp_rw [hterm]
   let upd:V→ TIdx E V r i:=fun v=>qq f j (by rw [hfj];simp) v
   have hupd_inj:Function.Injective upd:=fun v₁ v₂ heq=>by
     have:=congrFun (congrArg Subtype.val heq) j
     simp only [upd,qq,Function.update_self] at this
     exact Sum.inr.inj this
   have hsub:(∑g:TIdx E V r i,match hg:g.1 j with
       | Sum.inl _=>(0:M)
       | Sum.inr v=>
         if g=upd v then ((-1:L)^qd (leftPos f.1) j)•(φ v e₀•α.1 (upd v))
         else 0)= ∑g∈univ.image upd,match hg:g.1 j with
         | Sum.inl _=>(0:M)
         | Sum.inr v=>
           if g=upd v then ((-1:L)^qd (leftPos f.1) j)•(φ v e₀•α.1 (upd v))
           else 0:=by
     symm
     refine sum_subset (subset_univ _) fun g _ hnot=>?_
     split
     · rfl
     · rename_i v hg
       rw [if_neg (fun heq=>hnot (mem_image.mpr ⟨v,mem_univ _,heq.symm⟩))]
   rw [hsub]
   symm
   refine sum_bij (fun v _=>upd v) (fun v _=>mem_image_of_mem upd (mem_univ v))
     (fun _ _ _ _ h=>hupd_inj h)
     (fun g hg=>by rcases mem_image.mp hg with ⟨v,_,rfl⟩;exact ⟨v,mem_univ _,rfl⟩)
     fun v _=>?_
   have hgj:(upd v).1 j=Sum.inr v:=by simp [upd,qq]
   split
   · rename_i _ h;rw [hgj] at h;cases h
   · rename_i v' h;rw [hgj] at h;injection h with hv;subst hv
     rw [if_pos rfl,LinearEquiv.symm_apply_apply]
abbrev HomMod (E V:Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r':ℕ) (q:ℤ):Type:=
 ∀i:Fin (r'+2),SymMod L E V (r'+1) i.1→ₗ[L] KObj L E V θ r' (q-(i.1:ℤ))
def qn {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ) (q:ℤ):
   HomMod L E V θ r' q→ₗ[L] HomMod L E V θ r' (q+1) where
 toFun α i:=
   (qm L (by omega:(q-(i.1:ℤ))+1=(q+1)-(i.1:ℤ))).toLinearMap.comp
     ((KDiff L φ θ hθφ r' (q-(i.1:ℤ))).comp (α i))- (qw L q)• (if hi:0< i.1 then (qm L (by omega:q-((i.1-1:ℕ):ℤ)=(q+1)-(i.1:ℤ))).toLinearMap.comp
         ((α ⟨i.1-1,by omega⟩).comp
           ((diffSym L φ (r'+1) (i.1-1)).comp (qj L (by omega:i.1=(i.1-1)+1)).toLinearMap))
     else 0)
 map_add' α β:=by
   funext i;apply LinearMap.ext;intro u
   simp only [Pi.add_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply, LinearMap.smul_apply,map_add]
   split_ifs<;>simp [smul_add];abel
 map_smul' c α:=by
   funext i;apply LinearMap.ext;intro u
   simp only [RingHom.id_apply,Pi.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply, LinearMap.smul_apply,map_smul,smul_sub]
   congr 1
   split_ifs
   · simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,smul_comm _ c]
   · simp
def HomModP {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit φ)
   (θ:V→ L) (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v) (q:ℤ):
   HomMod L E V θ r' q→ₗ[L] HomMod L (Fin (r'+1)) Unit (fun _=>1) r' q where
 toFun α i:=
   (KMap L S.pE S.pV θ (fun _=>1) hθP r' (q-(i.1:ℤ))).comp
     ((α i).comp (mapSym L S.iE S.iV (r'+1) i.1))
 map_add' _ _:=by funext i;apply LinearMap.ext;intro u;simp
 map_smul' _ _:=by funext i;apply LinearMap.ext;intro u;simp
def HomModI {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit φ)
   (θ:V→ L) (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L)) (q:ℤ):
   HomMod L (Fin (r'+1)) Unit (fun _=>1) r' q→ₗ[L] HomMod L E V θ r' q where
 toFun β i:=
   (KMap L S.iE S.iV (fun _=>1) θ hθI r' (q-(i.1:ℤ))).comp
     ((β i).comp (mapSym L S.pE S.pV (r'+1) i.1))
 map_add' _ _:=by funext i;apply LinearMap.ext;intro u;simp
 map_smul' _ _:=by funext i;apply LinearMap.ext;intro u;simp
noncomputable def HomModH {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit φ)
   (θ:V→ L) (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v') (q:ℤ):
   HomMod L E V θ r' q→ₗ[L] HomMod L E V θ r' (q-1) where
 toFun α i:=
   (qm L (by omega:(q-(i.1:ℤ))-1=(q-1)-(i.1:ℤ))).toLinearMap.comp
     ((KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-(i.1:ℤ))).comp (α i))+ (qw L q)• (if hi:i.1+1< r'+2 then (qm L (by omega:q-((i.1+1:ℕ):ℤ)=(q-1)-(i.1:ℤ))).toLinearMap.comp
         ((KMap L S.iE S.iV (fun _=>1) θ hθI r' (q-((i.1+1:ℕ):ℤ))).comp
           ((KMap L S.pE S.pV θ (fun _=>1) hθP r' (q-((i.1+1:ℕ):ℤ))).comp
             ((α ⟨i.1+1,hi⟩).comp
               (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1))))
     else 0)
 map_add' α β:=by
   funext i;apply LinearMap.ext;intro u
   simp only [Pi.add_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,map_add]
   split_ifs<;>simp [smul_add];abel
 map_smul' c α:=by
   funext i;apply LinearMap.ext;intro u
   simp only [RingHom.id_apply,Pi.smul_apply,LinearMap.add_apply,LinearMap.comp_apply, LinearMap.smul_apply,map_smul,smul_add]
   congr 1
   split_ifs
   · simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,smul_comm _ c]
   · simp
lemma HomModP_comp_HomModDiff {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v) (q:ℤ) (α:HomMod L E V θ r' q):
   HomModP L S θ hθP (q+1) (qn L φ θ hθφ r' q α)=0:=by
 have hK:=(zd L S θ hθφ hθL).1
 funext i;apply LinearMap.ext;intro u'
 change KMap L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-(i.1:ℤ))
   (qn L φ θ hθφ r' q α i (mapSym L S.iE S.iV (r'+1) i.1 u'))=0
 change KMap L S.pE S.pV θ (fun _=>1) hθP r' _
   (qm L _ (KDiff L φ θ hθφ r' _ _)-qw L q•_)=0
 rw [map_sub,map_smul,KMap_castKObj,hK,map_zero,zero_sub]
 have h2:(if hi:0< i.1 then ((qm L (by omega:q-((i.1-1:ℕ):ℤ)=(q+1)-(i.1:ℤ))).toLinearMap.comp
       ((α ⟨i.1-1,by omega⟩).comp
         ((diffSym L φ (r'+1) (i.1-1)).comp (qj L (by omega:i.1=(i.1-1)+1)).toLinearMap)))
     else 0) (mapSym L S.iE S.iV (r'+1) i.1 u')=0:=by
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     have hcomm:diffSym L φ (r'+1) (i.1-1)
         (qj L (by omega:i.1=(i.1-1)+1) (mapSym L S.iE S.iV (r'+1) i.1 u'))=0:=by
       have hgen:∀(k:ℕ) (hk:k=(i.1-1)+1) (w:SymMod L (Fin (r'+1)) Unit (r'+1) k), diffSym L φ (r'+1) (i.1-1) (qj L hk (mapSym L S.iE S.iV (r'+1) k w))=0:=by
         intro k hk w;subst hk;exact S.mapI_comm_diff (r'+1) (i.1-1) w
       exact hgen i.1 (by omega) u'
     rw [hcomm,map_zero,map_zero]
   · rfl
 rw [h2,map_zero,smul_zero,neg_zero]
def qx {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {r':ℕ} {q₁ q₂:ℤ} (h:q₁=q₂):
   HomMod L E V θ r' q₁≃ₗ[L] HomMod L E V θ r' q₂ where
 toFun α i:=(qm L (by omega:q₁-(i.1:ℤ)=q₂-(i.1:ℤ))).toLinearMap.comp (α i)
 invFun α i:=(qm L (by omega:q₂-(i.1:ℤ)=q₁-(i.1:ℤ))).toLinearMap.comp (α i)
 map_add' _ _:=by funext i;apply LinearMap.ext;intro u;simp
 map_smul' _ _:=by funext i;apply LinearMap.ext;intro u;simp
 left_inv α:=by funext i;apply LinearMap.ext;intro u;simp [qJ,castKObj_rfl]
 right_inv α:=by funext i;apply LinearMap.ext;intro u;simp [qJ,castKObj_rfl]
lemma castHomMod_HomModDiff {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (r':ℕ)
   {q₁ q₂:ℤ} (h:q₁=q₂) (α:HomMod L E V θ r' q₁):
   qn L φ θ hθφ r' q₂ (qx L h α)= qx L (congrArg (· +1) h) (qn L φ θ hθφ r' q₁ α):=by
 subst h;funext i;apply LinearMap.ext;intro u;rfl
private lemma HomModH_eq_term1 {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (q:ℤ) (α:HomMod L E V θ r' q) (i:Fin (r'+2)) (u:SymMod L E V (r'+1) i.1):
   qm L (by omega:(q-1+1)-(i.1:ℤ)=q-(i.1:ℤ))
     (qn L φ θ hθφ r' (q-1) (HomModH L S θ hθP hθI hθQV q α) i u)= qm L (by omega:((q-(i.1:ℤ))-1)+1=q-(i.1:ℤ))
       (KDiff L φ θ hθφ r' ((q-(i.1:ℤ))-1)
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-(i.1:ℤ)) (α i u)))+ qw L q•(if hi:0< i.1 then qm L (by omega:(q-((i.1-1:ℕ):ℤ))-1=q-(i.1:ℤ))
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-((i.1-1:ℕ):ℤ))
           (α ⟨i.1-1,by omega⟩ (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u))))
     else 0)+ (if hi:0< i.1 then ((KMap L S.iE S.iV (fun _=>1) θ hθI r' (q-(i.1:ℤ))).comp
         (KMap L S.pE S.pV θ (fun _=>1) hθP r' (q-(i.1:ℤ))))
         (α i (qj L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u)))))
     else 0):=by
 have hK_di:=(zd L S θ hθφ hθL).2.1
 let QK:∀p,KObj L E V θ r' p→ₗ[L] KObj L E V θ r' p:=fun p=>
   (KMap L S.iE S.iV (fun _=>1) θ hθI r' p).comp (KMap L S.pE S.pV θ (fun _=>1) hθP r' p)
 change qm L _ (qm L _ (KDiff L φ θ hθφ r' _ (qm L _ (KHomotopy _ _ _ _ _ _ _ _ (α i u))+qw L q•_))- qw L (q-1)•_)=_
 rw [map_sub,qJ,map_add,map_add,map_smul,map_smul,map_smul,KDiff_castKObj,qJ]
 have hkill:(KDiff L φ θ hθφ r' ((q-1)-(i.1:ℤ))
     ((show SymMod L E V (r'+1) i.1→ₗ[L] KObj L E V θ r' ((q-1)-(i.1:ℤ)) from
       if hi:i.1+1< r'+2 then (qm L (by omega:q-((i.1+1:ℕ):ℤ)=(q-1)-(i.1:ℤ))).toLinearMap.comp
           ((KMap L S.iE S.iV (fun _=>1) θ hθI r' (q-((i.1+1:ℕ):ℤ))).comp
             ((KMap L S.pE S.pV θ (fun _=>1) hθP r' (q-((i.1+1:ℕ):ℤ))).comp
               ((α ⟨i.1+1,hi⟩).comp
                 (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1))))
       else 0) u))=0:=by
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [KDiff_castKObj,hK_di,map_zero]
   · exact map_zero _
 rw [hkill,map_zero,smul_zero,add_zero,intSignL_sub_one,neg_smul,sub_neg_eq_add]
 by_cases hi:0< i.1
 · rw [dif_pos hi,dif_pos hi,dif_pos hi]
   have hsucc:(i.1-1)+1< r'+2:=by omega
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.coe_mk,AddHom.coe_mk, LinearMap.add_apply,LinearMap.smul_apply,HomModH,map_add,map_smul,qJ, smul_add,smul_smul]
   rw [dif_pos hsucc,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply, LinearMap.comp_apply,LinearEquiv.coe_toLinearMap, qJ,intSignL_sq,one_smul]
   rw [add_assoc]
   congr 2
   have hfin:(⟨(i.1-1)+1,hsucc⟩:Fin (r'+2))=i:=Fin.ext (by dsimp;omega)
   have hgen:∀(j:Fin (r'+2)) (hj:j=i) (w:SymMod L E V (r'+1) j.1), qm L (by rw [hj]:q-(j.1:ℤ)=q-(i.1:ℤ)) (QK (q-(j.1:ℤ)) (α j w))= QK (q-(i.1:ℤ)) (α i (qj L (congrArg Fin.val hj) w)):=by
     intro j hj w;subst hj;rfl
   exact hgen ⟨(i.1-1)+1,hsucc⟩ hfin _
 · rw [dif_neg hi,dif_neg hi,dif_neg hi];simp
private lemma HomModH_eq_term2 {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (q:ℤ) (α:HomMod L E V θ r' q) (i:Fin (r'+2)) (u:SymMod L E V (r'+1) i.1):
   qm L (by omega:((q+1)-1)-(i.1:ℤ)=q-(i.1:ℤ))
     (HomModH L S θ hθP hθI hθQV (q+1) (qn L φ θ hθφ r' q α) i u)= qm L (by omega:((q-(i.1:ℤ))+1)-1=q-(i.1:ℤ))
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q-(i.1:ℤ))+1)
         (KDiff L φ θ hθφ r' (q-(i.1:ℤ)) (α i u)))- qw L q•(if hi:0< i.1 then qm L (by omega:(q-((i.1-1:ℕ):ℤ))-1=q-(i.1:ℤ))
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-((i.1-1:ℕ):ℤ))
           (α ⟨i.1-1,by omega⟩ (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u))))
     else 0)+ ((KMap L S.iE S.iV (fun _=>1) θ hθI r' (q-(i.1:ℤ))).comp
       (KMap L S.pE S.pV θ (fun _=>1) hθP r' (q-(i.1:ℤ))))
       (α i (diffSym L φ (r'+1) i.1
         (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u))):=by
 have hK_pd:=(zd L S θ hθφ hθL).1
 let QK:∀p,KObj L E V θ r' p→ₗ[L] KObj L E V θ r' p:=fun p=>
   (KMap L S.iE S.iV (fun _=>1) θ hθI r' p).comp (KMap L S.pE S.pV θ (fun _=>1) hθP r' p)
 change qm L _ (qm L _ (KHomotopy _ _ _ _ _ _ _ _ (qn _ _ _ _ _ _ α i u))+ qw L (q+1)•_)=_
 rw [map_add,qJ,map_smul]
 have hA:qm L (by omega:(((q+1)-(i.1:ℤ))-1)=q-(i.1:ℤ))
     (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q+1)-(i.1:ℤ))
       (qn L φ θ hθφ r' q α i u))= qm L (by omega:((q-(i.1:ℤ))+1)-1=q-(i.1:ℤ))
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q-(i.1:ℤ))+1)
         (KDiff L φ θ hθφ r' (q-(i.1:ℤ)) (α i u)))- qw L q•(if hi:0< i.1 then qm L (by omega:(q-((i.1-1:ℕ):ℤ))-1=q-(i.1:ℤ))
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-((i.1-1:ℕ):ℤ))
           (α ⟨i.1-1,by omega⟩ (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u))))
     else 0):=by
   change qm L _ (KHomotopy _ _ _ _ _ _ _ _ (qm L _ (KDiff _ _ _ _ _ _ (α i u))-qw L q•_))=_
   rw [map_sub,map_sub,KHomotopy_castKObj,qJ,map_smul,map_smul]
   congr 1;congr 1
   split_ifs with hi
   · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [KHomotopy_castKObj,qJ]
   · simp
 have hB:qw L (q+1)•qm L (by omega:((q+1)-1)-(i.1:ℤ)=q-(i.1:ℤ))
     ((show SymMod L E V (r'+1) i.1→ₗ[L] KObj L E V θ r' ((q+1)-1-(i.1:ℤ)) from
       if hi:i.1+1< r'+2 then (qm L (by omega:(q+1)-((i.1+1:ℕ):ℤ)=((q+1)-1)-(i.1:ℤ))).toLinearMap.comp
           ((KMap L S.iE S.iV (fun _=>1) θ hθI r' ((q+1)-((i.1+1:ℕ):ℤ))).comp
             ((KMap L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-((i.1+1:ℕ):ℤ))).comp
               ((qn L φ θ hθφ r' q α ⟨i.1+1,hi⟩).comp
                 (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1))))
       else 0) u)= QK (q-(i.1:ℤ)) (α i (diffSym L φ (r'+1) i.1
       (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u))):=by
   by_cases hi:i.1+1< r'+2
   · rw [dif_pos hi]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,qJ]
     have hpos:0< i.1+1:=Nat.succ_pos _
     let hu:=homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u
     have hHD:qn L φ θ hθφ r' q α ⟨i.1+1,hi⟩ hu= qm L (by omega:(q-((i.1+1:ℕ):ℤ))+1=(q+1)-((i.1+1:ℕ):ℤ))
           (KDiff L φ θ hθφ r' (q-((i.1+1:ℕ):ℤ)) (α ⟨i.1+1,hi⟩ hu))- qw L q• qm L (by omega:q-(i.1:ℤ)=(q+1)-((i.1+1:ℕ):ℤ))
             (α i (diffSym L φ (r'+1) i.1 hu)):=by
       dsimp only [qn,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply, LinearMap.comp_apply,LinearMap.smul_apply,LinearEquiv.coe_toLinearMap]
       rw [dif_pos hpos];rfl
     have hQK0:KMap L S.iE S.iV (fun _=>1) θ hθI r' ((q+1)-((i.1+1:ℕ):ℤ))
         (KMap L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-((i.1+1:ℕ):ℤ))
           (qm L (by omega:(q-((i.1+1:ℕ):ℤ))+1=(q+1)-((i.1+1:ℕ):ℤ))
             (KDiff L φ θ hθφ r' (q-((i.1+1:ℕ):ℤ)) (α ⟨i.1+1,hi⟩ hu))))=0:=by
       rw [KMap_castKObj,hK_pd,map_zero,map_zero]
     change qw L (q+1)•qm L (by omega:(q+1)-((i.1+1:ℕ):ℤ)=q-(i.1:ℤ))
         (KMap L S.iE S.iV (fun _=>1) θ hθI r' ((q+1)-((i.1+1:ℕ):ℤ))
           (KMap L S.pE S.pV θ (fun _=>1) hθP r' ((q+1)-((i.1+1:ℕ):ℤ))
             (qn L φ θ hθφ r' q α ⟨i.1+1,hi⟩ hu)))=_
     rw [hHD,map_sub,map_sub,hQK0,zero_sub,map_smul,map_smul,map_neg,map_smul, smul_neg,smul_smul,intSignL_add_one,neg_mul,intSignL_sq,neg_smul,one_smul,neg_neg]
     dsimp only [QK];rw [LinearMap.comp_apply,KMap_castKObj,KMap_castKObj,qJ,castKObj_rfl]
   · rw [dif_neg hi,LinearMap.zero_apply,map_zero,smul_zero]
     have htop0:homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u=0:=by
       apply Subtype.ext;funext f
       have hle:(leftPos f.1).card≤ Fintype.card (Fin (r'+1)):=card_le_univ _
       rw [Fintype.card_fin,f.2] at hle;omega
     rw [htop0,map_zero,map_zero,map_zero]
 rw [hA,hB]
lemma HomModH_eq {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (q:ℤ) (α:HomMod L E V θ r' q):
   qx L (sub_add_cancel q 1)
     (qn L φ θ hθφ r' (q-1) (HomModH L S θ hθP hθI hθQV q α))+ qx L (add_sub_cancel_right q 1)
     (HomModH L S θ hθP hθI hθQV (q+1) (qn L φ θ hθφ r' q α))= α-HomModI L S θ hθI q (HomModP L S θ hθP q α):=by
 have hK_hh:=(zd L S θ hθφ hθL).2.2
 let QK:∀p,KObj L E V θ r' p→ₗ[L] KObj L E V θ r' p:=fun p=>
   (KMap L S.iE S.iV (fun _=>1) θ hθI r' p).comp (KMap L S.pE S.pV θ (fun _=>1) hθP r' p)
 funext i;apply LinearMap.ext;intro u
 have hL1:=HomModH_eq_term1 L S θ hθφ hθL hθP hθI hθQV q α i u
 have hL2:=HomModH_eq_term2 L S θ hθφ hθL hθP hθI hθQV q α i u
 change qm L (by omega:(q-1+1)-(i.1:ℤ)=q-(i.1:ℤ))
     (qn L φ θ hθφ r' (q-1) (HomModH L S θ hθP hθI hθQV q α) i u)+ qm L (by omega:((q+1)-1)-(i.1:ℤ)=q-(i.1:ℤ))
       (HomModH L S θ hθP hθI hθQV (q+1) (qn L φ θ hθφ r' q α) i u)= α i u-QK (q-(i.1:ℤ)) (α i (mapSym L S.iE S.iV (r'+1) i.1 (mapSym L S.pE S.pV (r'+1) i.1 u)))
 rw [hL1,hL2]
 have hS_term:(if hi:0< i.1 then QK (q-(i.1:ℤ)) (α i (qj L (by omega:(i.1-1)+1=i.1)
         (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
           (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u)))))
     else 0)+ QK (q-(i.1:ℤ)) (α i (diffSym L φ (r'+1) i.1
       (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u)))= QK (q-(i.1:ℤ)) (α i u)- QK (q-(i.1:ℤ)) (α i (mapSym L S.iE S.iV (r'+1) i.1 (mapSym L S.pE S.pV (r'+1) i.1 u))):=by
   have hsum_eq:(if hi:0< i.1 then qj L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u)))
       else 0)+ diffSym L φ (r'+1) i.1 (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) i.1 u)= u-mapSym L S.iE S.iV (r'+1) i.1 (mapSym L S.pE S.pV (r'+1) i.1 u):=by
     have hgen:∀(k:ℕ) (w:SymMod L E V (r'+1) k), (if hi:0< k then qj L (by omega:(k-1)+1=k)
             (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (k-1)
               (diffSym L φ (r'+1) (k-1) (qj L (by omega) w)))
         else 0)+ diffSym L φ (r'+1) k (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) k w)= w-mapSym L S.iE S.iV (r'+1) k (mapSym L S.pE S.pV (r'+1) k w):=by
       intro k w
       have hSh:=split_homotopy_eq L S (r'+1) k w
       cases k with
       | zero=>
         rw [dif_neg (Nat.lt_irrefl 0),zero_add]
         exact (add_zero _).symm.trans hSh
       | succ k'=>exact (add_comm _ _).trans hSh
     exact hgen i.1 u
   have hif_pull:(if hi:0< i.1 then QK (q-(i.1:ℤ)) (α i (qj L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u)))))
       else 0)= QK (q-(i.1:ℤ)) (α i (if hi:0< i.1 then qj L (by omega:(i.1-1)+1=i.1)
           (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (i.1-1)
             (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) u)))
       else 0)):=by
     split_ifs<;>simp
   rw [hif_pull,←map_add,←map_add,hsum_eq,map_sub,map_sub]
 have hK_term:qm L (sub_add_cancel (q-(i.1:ℤ)) 1)
       (KDiff L φ θ hθφ r' ((q-(i.1:ℤ))-1)
         (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' (q-(i.1:ℤ)) (α i u)))+ qm L (add_sub_cancel_right (q-(i.1:ℤ)) 1)
       (KHomotopy L (S.iE*S.pE) (S.iV*S.pV) S.H θ hθQV r' ((q-(i.1:ℤ))+1)
         (KDiff L φ θ hθφ r' (q-(i.1:ℤ)) (α i u)))= α i u-QK (q-(i.1:ℤ)) (α i u):=
   hK_hh (q-(i.1:ℤ)) (α i u)
 have hab:∀a b c d e:KObj L E V θ r' (q-(i.1:ℤ)), (a+b+c)+(d-b+e)=(a+d)+(c+e):=fun _ _ _ _ _=>by abel
 rw [hab,hK_term,hS_term];abel
end SymValAndHomMod
section PhiMapsAndSplitBijectivity
variable (L:Type) [CommRing L] [Algebra ℂ L]
def qs {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (r' j:ℕ) (_hj:j≤ r'+1):
   SymMod L E V (r'+1) j→ₗ[L] HomMod L E V θ r' (-(j:ℤ)) where
 toFun u i:=
   if h:i.1+j≤ r'+1 then (qg L θ r' (i.1+j) (by omega) (by omega)).symm.toLinearMap.comp
       (show SymMod L E V (r'+1) i.1→ₗ[L] KMod L E V θ r' (i.1+j) from
         {toFun:=fun v=>
             ⟨pairSym L θ (r'+1) j i.1 u v,qM L θ r' j i.1 u v⟩
          map_add':=fun _ _=>Subtype.ext (map_add _ _ _)
          map_smul':=fun _ _=>Subtype.ext (map_smul _ _ _)})
   else 0
 map_add' u₁ u₂:=by
   funext i;apply LinearMap.ext;intro v
   dsimp only [Pi.add_apply,LinearMap.add_apply]
   split_ifs with h
   · simp only [LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_toLinearMap, ←map_add]
     congr 1;apply Subtype.ext;exact map_add (pairSym L θ (r'+1) j i.1) u₁ u₂|>fun he=>LinearMap.congr_fun he v
   · simp
 map_smul' c u:=by
   funext i;apply LinearMap.ext;intro v
   dsimp only [RingHom.id_apply,Pi.smul_apply,LinearMap.smul_apply]
   split_ifs with h
   · simp only [LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.coe_toLinearMap, ←map_smul]
     congr 1;apply Subtype.ext;exact map_smul (pairSym L θ (r'+1) j i.1) c u|>fun he=>LinearMap.congr_fun he v
   · simp
lemma HomModDiff_phiS_Mod {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0)
   (r' j':ℕ) (hj:j'+1≤ r'+1) (u:SymMod L E V (r'+1) (j'+1)):
   qn L φ θ hθφ r' (-((j'+1:ℕ):ℤ)) (qs L θ r' (j'+1) hj u)= (fun i=>(qm L (by omega:-(j':ℤ)-(i.1:ℤ)=(-((j'+1:ℕ):ℤ)+1)-(i.1:ℤ))).toLinearMap.comp
       (qs L θ r' j' (by omega) (diffSym L φ (r'+1) j' u) i)):=by
 funext i;apply LinearMap.ext;intro v
 by_cases hrg:i.1+j'≤ r'+1
 · apply (qg L θ r' (i.1+j') (by omega) (by omega)).injective
   have hR:qg L θ r' (i.1+j') (by omega) (by omega)
       (qm L (by omega:-(j':ℤ)-(i.1:ℤ)=(-((j'+1:ℕ):ℤ)+1)-(i.1:ℤ))
         (qs L θ r' j' (by omega) (diffSym L φ (r'+1) j' u) i v))= ⟨pairSym L θ (r'+1) j' i.1 (diffSym L φ (r'+1) j' u) v, qM L θ r' j' i.1 _ v⟩:=by
     rw [qF L θ r' (i.1+j') (by omega) (by omega) (by omega) (by omega) (by omega)]
     simp only [qs,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hrg,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
   rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hR]
   have hmain:∀(k:ℕ) (hk:k≤ r'+1) (hkj:k+j'≤ r'+1) (w:SymMod L E V (r'+1) k)
       (h:TIdx E V (r'+1) (k+j')), (qg L θ r' (k+j') (p:=(-((j'+1:ℕ):ℤ)+1)-(k:ℤ)) (by omega) (by omega)
         (qn L φ θ hθφ r' (-((j'+1:ℕ):ℤ)) (qs L θ r' (j'+1) hj u) ⟨k,by omega⟩ w)).1.1 h= pairT L θ (r'+1) j' k (diffT L φ (r'+1) j' u.1) w.1 h:=by
     intro k hk hkj w h
     have hT1:(qg L θ r' (k+j') (p:=(-((j'+1:ℕ):ℤ)-(k:ℤ))+1) (by omega) (by omega)
         (KDiff L φ θ hθφ r' (-((j'+1:ℕ):ℤ)-(k:ℤ)) (qs L θ r' (j'+1) hj u ⟨k,by omega⟩ w))).1.1 h= diffT L φ (r'+1) (k+j') ((by omega:(k+j')+1=k+(j'+1))▸
           pairT L θ (r'+1) (j'+1) k u.1 w.1) h:=by
       by_cases htop:k+(j'+1)≤ r'+1
       · rw [qV L φ θ hθφ r' (k+j') (by omega) (by omega)]
         have h1:qg L θ r' (k+j'+1) (p:=-((j'+1:ℕ):ℤ)-(k:ℤ)) (by omega) (by omega)
             (qs L θ r' (j'+1) hj u ⟨k,by omega⟩ w)= zI L (by omega:k+(j'+1)=k+j'+1)
               ⟨pairSym L θ (r'+1) (j'+1) k u w,qM L θ r' (j'+1) k u w⟩:=by
           simp only [qs,LinearMap.coe_mk,AddHom.coe_mk,dif_pos htop,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
           exact qG L θ r' (k+(j'+1)) (k+j'+1) (by omega) (by omega) (by omega) _
         rw [h1];rfl
       · have hsub:Subsingleton (KObj L E V θ r' (-((j'+1:ℕ):ℤ)-(k:ℤ))):=
           qv L θ r' (by omega)
         rw [hsub.elim (qs L θ r' (j'+1) hj u ⟨k,by omega⟩ w) 0,map_zero,map_zero]
         symm
         have h0:((by omega:(k+j')+1=k+(j'+1))▸pairT L θ (r'+1) (j'+1) k u.1 w.1)=0:=by
           funext f
           have hle:(leftPos f.1).card≤ Fintype.card (Fin (r'+1)):=card_le_univ _
           rw [Fintype.card_fin,f.2] at hle;omega
         rw [h0,map_zero];rfl
     have hleib:=diffT_pairT_univ L φ θ hθφ (r'+1) (j'+1) k (k+j') (by omega) u.1 w.1 h
     have hHD:(qg L θ r' (k+j') (p:=(-((j'+1:ℕ):ℤ)+1)-(k:ℤ)) (by omega) (by omega)
           (qn L φ θ hθφ r' (-((j'+1:ℕ):ℤ)) (qs L θ r' (j'+1) hj u) ⟨k,by omega⟩ w)).1.1 h= (qg L θ r' (k+j') (p:=(-((j'+1:ℕ):ℤ)-(k:ℤ))+1) (by omega) (by omega)
           (KDiff L φ θ hθφ r' (-((j'+1:ℕ):ℤ)-(k:ℤ)) (qs L θ r' (j'+1) hj u ⟨k,by omega⟩ w))).1.1 h- (-1:L)^(j'+1)*(qg L θ r' (k+j') (p:=(-((j'+1:ℕ):ℤ)+1)-(k:ℤ)) (by omega) (by omega)
           ((show SymMod L E V (r'+1) k→ₗ[L] KObj L E V θ r' ((-((j'+1:ℕ):ℤ)+1)-(k:ℤ)) from
             if hi:0< k then (qm L (by omega:-((j'+1:ℕ):ℤ)-((k-1:ℕ):ℤ)=(-((j'+1:ℕ):ℤ)+1)-(k:ℤ))).toLinearMap.comp
                 ((qs L θ r' (j'+1) hj u ⟨k-1,by omega⟩).comp
                   ((diffSym L φ (r'+1) (k-1)).comp (qj L (by omega:k=(k-1)+1)).toLinearMap))
             else 0) w)).1.1 h:=by
       change (qg L θ r' (k+j') (p:=(-((j'+1:ℕ):ℤ)+1)-(k:ℤ)) (by omega) (by omega)
         (qm L (by omega:(-((j'+1:ℕ):ℤ)-(k:ℤ))+1=(-((j'+1:ℕ):ℤ)+1)-(k:ℤ))
           (KDiff L φ θ hθφ r' (-((j'+1:ℕ):ℤ)-(k:ℤ)) (qs L θ r' (j'+1) hj u ⟨k,by omega⟩ w))- qw L (-((j'+1:ℕ):ℤ))•_)).1.1 h=_
       rw [map_sub,map_smul, qF L θ r' (k+j') (by omega) (by omega) (by omega) (by omega) (by omega), intSignL_neg_nat]
       rfl
     rw [hHD,hT1,hleib]
     cases k with
     | zero=>
       simp only [Nat.lt_irrefl,↓reduceDIte,LinearMap.zero_apply,map_zero,Submodule.coe_zero, Pi.zero_apply,mul_zero,sub_zero,add_zero]
     | succ i'=>
       have hpos:0< i'+1:=Nat.succ_pos _
       rw [dif_pos hpos]
       simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
       rw [qF L θ r' (i'+1+j') (by omega) (by omega) (by omega) (by omega) (by omega)]
       have hle':i'+(j'+1)≤ r'+1:=by omega
       have hphi:(qg L θ r' (i'+1+j') (p:=-((j'+1:ℕ):ℤ)-(i':ℤ)) (by omega) (by omega)
           (qs L θ r' (j'+1) hj u ⟨i',by omega⟩ (diffSym L φ (r'+1) i' w))).1.1 h= pairT L θ (r'+1) (j'+1) i' u.1 (diffT L φ (r'+1) i' w.1) ⟨h.1,by omega⟩:=by
         simp only [qs,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hle',LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
         rw [qG L θ r' (i'+(j'+1)) (i'+1+j') (by omega) (by omega) (by omega)]
         have hcv:∀(m₁ m₂:ℕ) (hm:m₁=m₂) (z:KMod L E V θ r' m₁) (q:TIdx E V (r'+1) m₂), (zI L hm z).1.1 q=z.1.1 ⟨q.1,hm▸q.2⟩:=by
           intro m₁ m₂ hm;subst hm;intro z q;rfl
         rw [hcv];rfl
       have heq_t:qg L θ r' (i'+1+j') (p:=-((j'+1:ℕ):ℤ)-((i'+1-1:ℕ):ℤ)) (by omega) (by omega)
           (qs L θ r' (j'+1) hj u ⟨i'+1-1,by omega⟩
             (diffSym L φ (r'+1) (i'+1-1) (qj L (by omega:i'+1=(i'+1-1)+1) w)))= qg L θ r' (i'+1+j') (p:=-((j'+1:ℕ):ℤ)-(i':ℤ)) (by omega) (by omega)
             (qs L θ r' (j'+1) hj u ⟨i',by omega⟩ (diffSym L φ (r'+1) i' w)):=rfl
       rw [heq_t,hphi];ring
   apply Subtype.ext;apply Subtype.ext;funext h
   exact hmain i.1 (by omega) hrg v h
 · exact (qv L θ r' (by omega)).elim _ _
lemma HomModDiff_phiS_Mod_zero {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0)
   (r':ℕ) (u:SymMod L E V (r'+1) 0):
   qn L φ θ hθφ r' 0 (qs L θ r' 0 (Nat.zero_le _) u)=0:=by
 funext i;apply LinearMap.ext;intro v
 by_cases hi0:i.1=0
 · exact (qv L θ r' (by omega)).elim _ _
 · obtain ⟨i',hi'⟩:∃i',i.1=i'+1:=⟨i.1-1,by omega⟩
   have hrg:-((r'+1:ℕ):ℤ)≤(0+1:ℤ)-(i.1:ℤ)∧(0+1:ℤ)-(i.1:ℤ)≤ 0:=by omega
   apply (qg L θ r' i' hrg (by omega)).injective
   rw [Pi.zero_apply,LinearMap.zero_apply,map_zero]
   change qg L θ r' i' hrg (by omega)
     (qm L _ (KDiff L φ θ hθφ r' _ (qs L θ r' 0 (Nat.zero_le _) u i v))- qw L 0•_)=0
   rw [map_sub,map_smul, qF L θ r' i' (by omega) (by omega) hrg (by omega) (by omega), qV L φ θ hθφ r' i' (by omega) (by omega), show qw L 0=1 by rfl,one_smul]
   have hmem:qj L (by omega:i.1+0=i'+1) (pairSym L θ (r'+1) 0 i.1 u v)∈KMod L E V θ r' (i'+1):=by
     rw [LinearMap.mem_ker]
     have hgen:∀(m₁ m₂:ℕ) (hm:m₁=m₂) (z:SymMod L E V (r'+1) m₁), qR L θ r' m₁ z=0→ qR L θ r' m₂ (qj L hm z)=0:=by
       intro m₁ m₂ hm;subst hm;intro z hz;exact hz
     exact hgen (i.1+0) (i'+1) (by omega) _ (qM L θ r' 0 i.1 u v)
   have h1:qg L θ r' (i'+1) (by omega) (by omega) (qs L θ r' 0 (Nat.zero_le _) u i v)= ⟨qj L (by omega:i.1+0=i'+1) (pairSym L θ (r'+1) 0 i.1 u v),hmem⟩:=by
     simp only [qs,LinearMap.coe_mk,AddHom.coe_mk,dif_pos (by omega:i.1+0≤ r'+1), LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [qG L θ r' (i.1+0) (i'+1) (by omega) (by omega) (by omega)]
     apply Subtype.ext;apply Subtype.ext;funext h
     have hcv:∀(m₁ m₂:ℕ) (hm:m₁=m₂) (z:KMod L E V θ r' m₁) (q:TIdx E V (r'+1) m₂), (zI L hm z).1.1 q=z.1.1 ⟨q.1,hm▸q.2⟩:=by
       intro m₁ m₂ hm;subst hm;intro z q;rfl
     rw [hcv,castSymMod_val]
   have h2:qg L θ r' i' hrg (by omega)
       ((if hi:0< i.1 then (qm L (by omega:(0:ℤ)-((i.1-1:ℕ):ℤ)=(0+1:ℤ)-(i.1:ℤ))).toLinearMap.comp
           ((qs L θ r' 0 (Nat.zero_le _) u ⟨i.1-1,by omega⟩).comp
             ((diffSym L φ (r'+1) (i.1-1)).comp (qj L (by omega:i.1=(i.1-1)+1)).toLinearMap))
       else 0) v)= ⟨pairSym L θ (r'+1) 0 i' u (diffSym L φ (r'+1) i' (qj L hi' v)), qM L θ r' 0 i' u _⟩:=by
     rw [dif_pos (by omega:0< i.1)]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [qF L θ r' i' (by omega) (by omega) hrg (by omega) (by omega)]
     have hi'_eq:i.1-1=i':=by omega
     have hsub_fin:(⟨i.1-1,by omega⟩:Fin (r'+2))=⟨i',by omega⟩:=Fin.ext hi'_eq
     have hstep:∀(k:ℕ) (hk:k=i') (w:SymMod L E V (r'+1) k), qg L θ r' i' (by dsimp;omega) (by dsimp;omega) (qs L θ r' 0 (Nat.zero_le _) u ⟨k,by omega⟩ w)= ⟨pairSym L θ (r'+1) 0 i' u (qj L hk w),qM L θ r' 0 i' u _⟩:=by
       intro k hk w;subst hk
       simp only [qs,LinearMap.coe_mk,AddHom.coe_mk,dif_pos (by omega:k+0≤ r'+1), LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
       rw [qG L θ r' (k+0) k (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)]
       rfl
     have:=hstep (i.1-1) hi'_eq (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) v))
     have hdiff_eq:qj L hi'_eq (diffSym L φ (r'+1) (i.1-1) (qj L (by omega) v))= diffSym L φ (r'+1) i' (qj L hi' v):=by
       have hgen:∀(k:ℕ) (hk:k=i'), qj L hk (diffSym L φ (r'+1) k (qj L (by omega:i.1=k+1) v))= diffSym L φ (r'+1) i' (qj L hi' v):=by
         intro k hk;subst hk;rfl
       exact hgen (i.1-1) hi'_eq
     simpa [hdiff_eq] using this
   rw [h1,h2]
   apply Subtype.ext;apply Subtype.ext;funext h
   have hleib:diffT L φ (r'+1) i' ((by omega:i'+1=(i'+1)+0)▸
       pairT L θ (r'+1) 0 (i'+1) u.1 (qj L hi' v).1) h= pairT L θ (r'+1) 0 i' u.1 (diffT L φ (r'+1) i' (qj L hi' v).1) h:=by
     have hl:=diffT_pairT_univ L φ θ hθφ (r'+1) 0 (i'+1) i' (by omega) u.1 (qj L hi' v).1 h
     simpa using hl
   have hLHS_eq:(diffK L φ θ hθφ r' i'
       ⟨qj L (by omega:i.1+0=i'+1) (pairSym L θ (r'+1) 0 i.1 u v),hmem⟩).1.1 h= diffT L φ (r'+1) i' ((by omega:i'+1=(i'+1)+0)▸
         pairT L θ (r'+1) 0 (i'+1) u.1 (qj L hi' v).1) h:=by
     have hgen:∀(k:ℕ) (hk:k=i'+1) (w:SymMod L E V (r'+1) k), (diffSym L φ (r'+1) i' (qj L (by omega:k+0=i'+1) (pairSym L θ (r'+1) 0 k u w))).1 h= diffT L φ (r'+1) i' ((by omega:i'+1=(i'+1)+0)▸
           pairT L θ (r'+1) 0 (i'+1) u.1 (qj L hk w).1) h:=by
       intro k hk w;subst hk;rfl
     exact hgen i.1 hi' v
   change (diffK L φ θ hθφ r' i' _).1.1 h-pairT L θ (r'+1) 0 i' u.1 (diffT L φ (r'+1) i' (qj L hi' v).1) h=0
   rw [hLHS_eq,hleib,sub_self]
noncomputable def splitHomEquiv (r' j:ℕ) (hj:j≤ r'+1):
   HomMod L (Fin (r'+1)) Unit (fun _=>1) r' (-(j:ℤ))≃ₗ[L]
     Module.Dual L (SymMod L (Fin (r'+1)) Unit (r'+1) (r'+1-j)) where
 toFun β:=
   (KMod_split_topEquiv L r').toLinearMap.comp
     ((qg L (fun _=>1) r' (r'+1) (by dsimp;omega) (by dsimp;omega)).toLinearMap.comp
       (β ⟨r'+1-j,by omega⟩))
 invFun α i:=
   if hi:i.1=r'+1-j then (qg L (fun _=>1) r' (r'+1) (by omega) (by omega)).symm.toLinearMap.comp
       ((KMod_split_topEquiv L r').symm.toLinearMap.comp
         (α.comp (qj L hi).toLinearMap))
   else 0
 map_add' _ _:=LinearMap.ext fun _=>by simp
 map_smul' _ _:=LinearMap.ext fun _=>by simp
 left_inv β:=by
   funext i;apply LinearMap.ext;intro v
   dsimp only
   by_cases hi:i.1=r'+1-j
   · rw [dif_pos hi]
     have hfin:(⟨r'+1-j,by omega⟩:Fin (r'+2))=i:=Fin.ext hi.symm
     have hgen:∀(m:Fin (r'+2)) (hm:m=i) (hm':m.1=r'+1-j), (qg L (fun _=>1) r' (r'+1) (by omega) (by omega)).symm
           ((KMod_split_topEquiv L r').symm
             ((KMod_split_topEquiv L r')
               ((qg L (fun _=>1) r' (r'+1) (by omega) (by omega))
                 (β m (qj L (congrArg Fin.val hm.symm) v)))))=β i v:=by
       intro m hm hm';subst hm;simp [qj]
     exact hgen ⟨r'+1-j,by omega⟩ hfin rfl
   · rw [dif_neg hi,LinearMap.zero_apply]
     exact (KObj_split_subsingleton L r' (by omega)).elim _ _
 right_inv α:=by
   apply LinearMap.ext;intro v
   change (KMod_split_topEquiv L r')
     ((qg L (fun _=>1) r' (r'+1) (by dsimp;omega) (by dsimp;omega))
       ((if hi:(r'+1-j:ℕ)=r'+1-j then (qg L (fun _=>1) r' (r'+1) (by dsimp;omega) (by dsimp;omega)).symm.toLinearMap.comp
           ((KMod_split_topEquiv L r').symm.toLinearMap.comp
             (α.comp (qj L hi).toLinearMap))
       else 0) v))=α v
   rw [dif_pos rfl]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
   rfl
lemma phiS_split_bijective (r' j:ℕ) (hj:j≤ r'+1):
   Function.Bijective (qs L (E:=Fin (r'+1)) (V:=Unit) (fun _=>1) r' j hj):=by
 have hcomp:(splitHomEquiv L r' j hj).toLinearMap.comp (qs L (fun _=>1) r' j hj)=
     {toFun:=fun u=>
         {toFun:=fun v=>(pairSym L (fun _=>1) (r'+1) j (r'+1-j) u v).1
             ⟨(topIdx (r'+1)).1,by rw [(topIdx (r'+1)).2];omega⟩
          map_add':=fun _ _=>by simp
          map_smul':=fun _ _=>by simp}
      map_add':=fun _ _=>LinearMap.ext fun _=>by simp
      map_smul':=fun _ _=>LinearMap.ext fun _=>by simp}:=by
   apply LinearMap.ext;intro u;apply LinearMap.ext;intro v
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,splitHomEquiv,qs, LinearMap.coe_mk,AddHom.coe_mk,KMod_split_topEquiv]
   change ((qg L (fun _=>1) r' (r'+1) (by omega) (by omega))
     ((if h:(r'+1-j)+j≤ r'+1 then (qg L (fun _=>1) r' ((r'+1-j)+j) (by omega) (by omega)).symm.toLinearMap.comp
         (show SymMod L (Fin (r'+1)) Unit (r'+1) (r'+1-j)→ₗ[L]
             KMod L (Fin (r'+1)) Unit (fun _=>1) r' ((r'+1-j)+j) from
           {toFun:=fun v=>⟨pairSym L (fun _=>1) (r'+1) j (r'+1-j) u v, qM L (fun _=>1) r' j (r'+1-j) u v⟩
            map_add':=fun _ _=>Subtype.ext (map_add _ _ _)
            map_smul':=fun _ _=>Subtype.ext (map_smul _ _ _)})
     else 0) v)).1.1 (topIdx (r'+1))=_
   rw [dif_pos (by omega:(r'+1-j)+j≤ r'+1)]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.coe_mk,AddHom.coe_mk]
   rw [qG L (fun _=>1) r' ((r'+1-j)+j) (r'+1) (by omega) (by omega) (by omega)]
   have hcv:∀(m₁ m₂:ℕ) (hm:m₁=m₂) (z:KMod L (Fin (r'+1)) Unit (fun _=>1) r' m₁)
       (q:TIdx (Fin (r'+1)) Unit (r'+1) m₂), (zI L hm z).1.1 q=z.1.1 ⟨q.1,hm▸q.2⟩:=by
     intro m₁ m₂ hm;subst hm;intro z q;rfl
   exact hcv ((r'+1-j)+j) (r'+1) (by omega) _ (topIdx (r'+1))
 have hbij:=pairSym_split_bijective L (r'+1) j (r'+1-j) (by omega)
 rw [←hcomp] at hbij
 exact ((Function.Bijective.of_comp_iff' (splitHomEquiv L r' j hj).bijective _).mp hbij)
lemma HomModP_comp_phiS_Mod {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:Matrix V E L} {r' j:ℕ} (hj:j≤ r'+1)
   (S:qp L E V (Fin (r'+1)) Unit φ)
   (θ:V→ L) (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (u:SymMod L E V (r'+1) j):
   HomModP L S θ hθP (-(j:ℤ)) (qs L θ r' j hj u)= qs L (fun _=>1) r' j hj (mapSym L S.pE S.pV (r'+1) j u):=by
 funext i;apply LinearMap.ext;intro v'
 by_cases hrg:i.1+j≤ r'+1
 · apply (qg L (fun _=>1) r' (i.1+j) (by omega) (by omega)).injective
   simp only [HomModP,qs,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,dif_pos hrg]
   rw [zE L S.pE S.pV θ (fun _=>1) hθP r' (i.1+j) (by omega) (by omega), LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
   apply Subtype.ext
   change mapSym L S.pE S.pV (r'+1) (i.1+j) (pairSym L θ (r'+1) j i.1 u (mapSym L S.iE S.iV (r'+1) i.1 v'))= pairSym L (fun _=>1) (r'+1) j i.1 (mapSym L S.pE S.pV (r'+1) j u) v'
   rw [pairSym_natural L S.pE S.pV θ (fun _=>1) hθP (r'+1) j i.1 u,S.mapP_comp_mapI]
 · exact (qv L (fun _=>1) r' (by omega)).elim _ _
end PhiMapsAndSplitBijectivity
section AffineQisTheorems
lemma HomModH_eq_cast (L:Type) [CommRing L] [Algebra ℂ L]
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v)
   (hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L))
   (hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v')
   (p:ℤ) (y:HomMod L E V θ r' (p+1)):
   qn L φ θ hθφ r' p (qx L (by omega:(p+1)-1=p) (HomModH L S θ hθP hθI hθQV (p+1) y))+ qx L (by omega:(p+1+1)-1=p+1)
     (HomModH L S θ hθP hθI hθQV (p+1+1) (qn L φ θ hθφ r' (p+1) y))= y-HomModI L S θ hθI (p+1) (HomModP L S θ hθP (p+1) y):=by
 rw [castHomMod_HomModDiff]
 exact HomModH_eq L S θ hθφ hθL hθP hθI hθQV (p+1) y
lemma zJ (L:Type) [CommRing L] [Algebra ℂ L]
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (p:ℤ) (hp:p+1< -((r'+1:ℕ):ℤ)):
   IsQisTrip
     (0:PUnit→ₗ[L] PUnit) (0:PUnit→ₗ[L] PUnit)
     (qn L φ θ hθφ r' p) (qn L φ θ hθφ r' (p+1))
     (0:PUnit→ₗ[L] HomMod L E V θ r' (p+1)):=by
 have hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v:=fun v=>by simp [hθL]
 have hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L):=fun _=>by
   have:=congrFun (congrFun S.hpiV ()) ();simpa [Matrix.mul_apply,hθL] using this
 have hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v':=fun v'=>by
   calc∑v,θ v*(S.iV*S.pV) v v'
       =∑v,(θ v*S.iV v ())*θ v':=
         sum_congr rfl fun v _=>by simp [Matrix.mul_apply,hθL];ring
     _=(∑v,θ v*S.iV v ())*θ v':=(sum_mul _ _ _).symm
     _=θ v':=by rw [hθI (),one_mul]
 have hsubD':Subsingleton (HomMod L (Fin (r'+1)) Unit (fun _=>1) r' (p+1)):=
   ⟨fun α β=>funext fun i=>LinearMap.ext fun u=>
     (KObj_split_subsingleton L r' (by omega)).elim _ _⟩
 exact zx
   (f'₁:=(0:PUnit→ₗ[L] HomMod L (Fin (r'+1)) Unit (fun _=>1) r' (p+1)))
   LinearMap.id LinearMap.id 0 0
   (HomModP L S θ hθP (p+1))
   (HomModI L S θ hθI (p+1))
   ((qx L (by omega:(p+1)-1=p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1)))
   ((qx L (by omega:(p+1+1)-1=p+1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1+1)))
   (fun _=>rfl) (fun _=>rfl) (fun _=>Subsingleton.elim _ _)
   (fun w=>HomModP_comp_HomModDiff L S θ hθφ hθL hθP p w)
   (fun y=>HomModH_eq_cast L S θ hθφ hθL hθP hθI hθQV p y)
   (fun _ _=>map_zero _) (fun _=>map_zero _)
   ⟨fun _ _ _=>Subsingleton.elim _ _,fun y=>⟨0,hsubD'.elim _ _⟩⟩
lemma phiS_split_qis (L:Type) [CommRing L] [Algebra ℂ L]
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {φ:V→ E→ L} {r':ℕ} (S:qp L E V (Fin (r'+1)) Unit (of φ))
   (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0) (hθL:∀v,S.pV () v=θ v)
   (p:ℤ) (j':ℕ) (hp:p+1=-((j'+1:ℕ):ℤ)) (hj:j'+1≤ r'+1):
   IsQisTrip
     (diffSym L φ (r'+1) (j'+1))
     (diffSym L φ (r'+1) j')
     (qn L φ θ hθφ r' p)
     (qn L φ θ hθφ r' (p+1))
     ((qx L hp.symm).toLinearMap.comp (qs L θ r' (j'+1) hj)):=by
 have hθP:∀v,∑_:Unit,(1:L)*S.pV () v=θ v:=fun v=>by simp [hθL]
 have hθI:∀_:Unit,∑v:V,θ v*S.iV v ()=(1:L):=fun _=>by
   have:=congrFun (congrFun S.hpiV ()) ();simpa [Matrix.mul_apply,hθL] using this
 have hθQV:∀v':V,∑v:V,θ v*(S.iV*S.pV) v v'=θ v':=fun v'=>by
   calc∑v,θ v*(S.iV*S.pV) v v'
       =∑v,(θ v*S.iV v ())*θ v':=
         sum_congr rfl fun v _=>by simp [Matrix.mul_apply,hθL];ring
     _=(∑v,θ v*S.iV v ())*θ v':=(sum_mul _ _ _).symm
     _=θ v':=by rw [hθI (),one_mul]
 refine zx
   (f'₁:=(qx L hp.symm).toLinearMap.comp (qs L (fun _=>1) r' (j'+1) hj))
   (mapSym L S.pE S.pV (r'+1) (j'+1))
   (mapSym L S.iE S.iV (r'+1) (j'+1))
   (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) (j'+1))
   (homotopySym L (S.iE*S.pE) (S.iV*S.pV) S.H (r'+1) j')
   (HomModP L S θ hθP (p+1))
   (HomModI L S θ hθI (p+1))
   ((qx L (by omega:(p+1)-1=p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1)))
   ((qx L (by omega:(p+1+1)-1=p+1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p+1+1)))
   (fun x'=>split_mapI_comm_diff L S (r'+1) j' x')
   (fun x'=>S.mapP_comp_mapI (r'+1) (j'+1) x')
   (fun x=>split_homotopy_eq L S (r'+1) (j'+1) x)
   (fun w=>HomModP_comp_HomModDiff L S θ hθφ hθL hθP p w)
   (fun y=>HomModH_eq_cast L S θ hθφ hθL hθP hθI hθQV p y)
   (fun x hx=>by
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [castHomMod_HomModDiff,HomModDiff_phiS_Mod L φ θ hθφ r' j' hj x,hx,map_zero]
     funext i;apply LinearMap.ext;intro v;simp [qx])
   (fun x=>by
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     have hpc:∀(q₁ q₂:ℤ) (hq:q₁=q₂) (α:HomMod L E V θ r' q₁), HomModP L S θ hθP q₂ (qx L hq α)=qx L hq (HomModP L S θ hθP q₁ α):=by
       intro q₁ q₂ hq;subst hq;intro α;funext i;apply LinearMap.ext;intro v';rfl
     rw [hpc,HomModP_comp_phiS_Mod L hj S θ hθP x])
   ((qx L hp.symm).bijective.comp (phiS_split_bijective L r' (j'+1) hj))
end AffineQisTheorems

section H4Bridge
open Finset Matrix
section SymVecBridge

lemma koszulSignSet_adj_swap {b i:ℕ} (s:Fin b) (S:Finset (Fin (b+1))) (hS:S.card=i):
   qc (Equiv.swap s.castSucc s.succ) S hS= if s.castSucc∈S∧s.succ∈S then-1 else 1:=by
 let σ:Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
 have hne:s.castSucc≠s.succ:=ne_of_lt Fin.castSucc_lt_succ
 by_cases hboth:s.castSucc∈S∧s.succ∈S
 · rw [if_pos hboth]
   have hmap:S.map σ.toEmbedding=S:=by
     ext x;simp only [mem_map,coe_toEmbedding]
     constructor
     · rintro ⟨y,hy,rfl⟩
       by_cases hy1:y=s.castSucc
       · subst hy1;simp [σ,hboth.2]
       · by_cases hy2:y=s.succ
         · subst hy2;simp [σ,hboth.1]
         · rwa [swap_apply_of_ne_of_ne hy1 hy2]
     · intro hx
       refine ⟨σ x,?_,by simp [σ]⟩
       by_cases hx1:x=s.castSucc
       · subst hx1;simp [σ,hboth.2]
       · by_cases hx2:x=s.succ
         · subst hx2;simp [σ,hboth.1]
         · rwa [swap_apply_of_ne_of_ne hx1 hx2]
   let eS:=S.orderIsoOfFin hS
   let p₁:Fin i:=eS.symm ⟨s.castSucc,hboth.1⟩
   let p₂:Fin i:=eS.symm ⟨s.succ,hboth.2⟩
   have hpne:p₁≠p₂:=fun h=>hne (congrArg Subtype.val (eS.symm.injective h))
   have hperm:ql σ S hS=Equiv.swap p₁ p₂:=by
     apply Perm.ext;intro t
     have hval:∀(T₁ T₂:Finset (Fin (b+1))) (h₁:T₁.card=i) (h₂:T₂.card=i) (hT:T₁=T₂) (q:Fin i), ((T₁.orderIsoOfFin h₁ q):Fin (b+1))=((T₂.orderIsoOfFin h₂ q):Fin (b+1)):=by
       intro _ _ _ _ hT _;subst hT;rfl
     apply eS.injective
     apply Subtype.ext
     have hL:((eS (ql σ S hS t)):Fin (b+1))=σ (eS t).1:=by
       have h1:=hval (S.map σ.toEmbedding) S (by rw [card_map,hS]) hS hmap (ql σ S hS t)
       rw [←h1]
       exact congrArg Subtype.val (((S.map σ.toEmbedding).orderIsoOfFin (by rw [card_map,hS])).apply_symm_apply _)
     rw [hL]
     by_cases ht1:t=p₁
     · subst ht1
       rw [swap_apply_left]
       dsimp [p₁,p₂]
       rw [OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
       exact swap_apply_left _ _
     · by_cases ht2:t=p₂
       · subst ht2
         rw [swap_apply_right]
         dsimp [p₁,p₂]
         rw [OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
         exact swap_apply_right _ _
       · rw [swap_apply_of_ne_of_ne ht1 ht2]
         have h1:(eS t).1≠s.castSucc:=fun h=>ht1 (eS.injective (Subtype.ext (by dsimp [p₁];rw [OrderIso.apply_symm_apply];exact h)))
         have h2:(eS t).1≠s.succ:=fun h=>ht2 (eS.injective (Subtype.ext (by dsimp [p₂];rw [OrderIso.apply_symm_apply];exact h)))
         exact swap_apply_of_ne_of_ne h1 h2
   rw [qc,hperm,Perm.sign_swap hpne]
 · rw [if_neg hboth]
   have hmono:StrictMono (ql σ S hS):=by
     intro t₁ t₂ hlt
     have h1lt:(S.orderIsoOfFin hS t₁).1<(S.orderIsoOfFin hS t₂).1:=(S.orderIsoOfFin hS).strictMono hlt
     have hσlt:σ (S.orderIsoOfFin hS t₁).1< σ (S.orderIsoOfFin hS t₂).1:=by
       let x:=(S.orderIsoOfFin hS t₁).1
       let y:=(S.orderIsoOfFin hS t₂).1
       have hxS:x∈S:=(S.orderIsoOfFin hS t₁).2
       have hyS:y∈S:=(S.orderIsoOfFin hS t₂).2
       have hxy:x.1< y.1:=Fin.lt_def.mp h1lt
       have hnot:¬(x=s.castSucc∧y=s.succ):=fun ⟨hx,hy⟩=>hboth ⟨hx▸hxS,hy▸hyS⟩
       refine Fin.lt_def.mpr ?_
       change (σ x).1<(σ y).1
       by_cases hx1:x=s.castSucc
       · have hy2:y≠s.succ:=fun hy=>hnot ⟨hx1,hy⟩
         have hy1:y≠s.castSucc:=fun hy=>by have:=congrArg Fin.val hx1;have:=congrArg Fin.val hy;omega
         rw [hx1,swap_apply_left,swap_apply_of_ne_of_ne hy1 hy2]
         have:y.1≠s.1+1:=fun h=>hy2 (Fin.ext h)
         have:x.1=s.1:=congrArg Fin.val hx1
         simp only [Fin.val_succ];omega
       · by_cases hx2:x=s.succ
         · have hy1:y≠s.castSucc:=fun hy=>by have:x.1=s.1+1:=congrArg Fin.val hx2;have:y.1=s.1:=congrArg Fin.val hy;omega
           have hy2:y≠s.succ:=fun hy=>by have:=congrArg Fin.val hx2;have:=congrArg Fin.val hy;omega
           rw [hx2,swap_apply_right,swap_apply_of_ne_of_ne hy1 hy2]
           have:x.1=s.1+1:=congrArg Fin.val hx2
           simp only [Fin.val_castSucc];omega
         · rw [swap_apply_of_ne_of_ne hx1 hx2]
           by_cases hy1:y=s.castSucc
           · rw [hy1,swap_apply_left]
             have:y.1=s.1:=congrArg Fin.val hy1
             simp only [Fin.val_succ];omega
           · by_cases hy2:y=s.succ
             · rw [hy2,swap_apply_right]
               have:x.1≠s.1:=fun h=>hx1 (Fin.ext h)
               have:y.1=s.1+1:=congrArg Fin.val hy2
               simp only [Fin.val_castSucc];omega
             · rw [swap_apply_of_ne_of_ne hy1 hy2];exact hxy
     exact ((S.map σ.toEmbedding).orderIsoOfFin _).symm.strictMono hσlt
   have hid:ql σ S hS=1:=by
     let π:Perm (Fin i):=ql σ S hS
     have hge:∀k:ℕ,∀t:Fin i,t.1=k→ t≤ π t:=by
       intro k;induction k using Nat.strong_induction_on with
       | h k ih=>
         intro t htk
         cases k with
         | zero=>exact Fin.le_def.mpr (by omega)
         | succ k'=>
           let t':Fin i:=⟨k',by omega⟩
           have hlt:t'< t:=Fin.lt_def.mpr (by dsimp [t'];omega)
           have h1:t'≤ π t':=ih k' (Nat.lt_succ_self k') t' rfl
           have h2:π t'< π t:=hmono hlt
           have h1':k'≤(π t').1:=Fin.le_def.mp h1
           have h2':(π t').1<(π t).1:=Fin.lt_def.mp h2
           exact Fin.le_def.mpr (by omega)
     have hle:∀t:Fin i,π t≤ t:=by
       intro t
       have hlt_inv:StrictMono π.symm:=fun a b hab=>by
         by_contra h
         have hba:π.symm b≤ π.symm a:=not_lt.mp h
         rcases eq_or_lt_of_le hba with heq| hlt'
         · exact ne_of_lt hab (π.symm.injective heq).symm
         · have hlt'':π (π.symm b)< π (π.symm a):=hmono hlt'
           simp only [apply_symm_apply] at hlt''
           exact not_lt.mpr (le_of_lt hab) hlt''
       have hge_inv:∀k:ℕ,∀q:Fin i,q.1=k→ q≤ π.symm q:=by
         intro k;induction k using Nat.strong_induction_on with
         | h k ih=>
           intro q hqk
           cases k with
           | zero=>exact Fin.le_def.mpr (by omega)
           | succ k'=>
             let q':Fin i:=⟨k',by omega⟩
             have hlt:q'< q:=Fin.lt_def.mpr (by dsimp [q'];omega)
             have h1:q'≤ π.symm q':=ih k' (Nat.lt_succ_self k') q' rfl
             have h2:π.symm q'< π.symm q:=hlt_inv hlt
             have h1':k'≤(π.symm q').1:=Fin.le_def.mp h1
             have h2':(π.symm q').1<(π.symm q).1:=Fin.lt_def.mp h2
             exact Fin.le_def.mpr (by omega)
       have h1:π t≤ π.symm (π t):=hge_inv (π t).1 (π t) rfl
       simpa using h1
     apply Perm.ext;intro t
     exact le_antisymm (hle t) (hge t.1 t rfl)
   rw [qc,hid,map_one]

lemma permT_all_of_adj_swaps {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} (u:TMod L E V (b+1) i)
   (hadj:∀s:Fin b,permT L (Equiv.swap s.castSucc s.succ) u=u):
   ∀σ:Perm (Fin (b+1)),permT L σ u=u:=by
 have hmul:∀τ σ,permT L τ u=u→ permT L σ u=u→ permT L (τ*σ) u=u:=fun τ σ hτ hσ=>by
   rw [permT_mul,hσ,hτ]
 have hswap_lt:∀(d:ℕ) (x y:Fin (b+1)),x.1< y.1→ y.1-x.1=d→ permT L (Equiv.swap x y) u=u:=by
   intro d;induction d using Nat.strong_induction_on with
   | h d ih=>
     intro x y hxy hd
     by_cases hd1:y.1=x.1+1
     · let s:Fin b:=⟨x.1,by omega⟩
       have hx:x=s.castSucc:=Fin.ext rfl
       have hy:y=s.succ:=Fin.ext (by dsimp [s];omega)
       rw [hx,hy];exact hadj s
     · let z:Fin (b+1):=⟨x.1+1,by omega⟩
       have hxz:permT L (Equiv.swap x z) u=u:=by
         let s:Fin b:=⟨x.1,by omega⟩
         have hx:x=s.castSucc:=Fin.ext rfl
         have hz:z=s.succ:=Fin.ext rfl
         rw [hx,hz];exact hadj s
       have hzy:permT L (Equiv.swap z y) u=u:=
         ih (y.1-z.1) (by dsimp [z];omega) z y (by dsimp [z];omega) rfl
       have hconj:Equiv.swap x y=Equiv.swap x z*Equiv.swap z y*Equiv.swap x z:=by
         apply Perm.ext;intro t
         have h1:x≠z:=fun h=>by have:=congrArg Fin.val h;dsimp [z] at this;omega
         have h2:z≠y:=fun h=>by have:=congrArg Fin.val h;dsimp [z] at this;omega
         have h3:x≠y:=fun h=>by have:=congrArg Fin.val h;omega
         simp only [Perm.mul_apply]
         by_cases ht1:t=x
         · subst ht1;simp [swap_apply_of_ne_of_ne,h3.symm,h2.symm]
         · by_cases ht2:t=y
           · subst ht2;simp [swap_apply_of_ne_of_ne,h3.symm,h2.symm]
           · by_cases ht3:t=z
             · subst ht3;simp [swap_apply_of_ne_of_ne,h1.symm,h2,h1,h3]
             · simp [swap_apply_of_ne_of_ne,ht1,ht2,ht3]
       rw [hconj];exact hmul _ _ (hmul _ _ hxz hzy) hxz
 intro σ
 induction σ using Perm.swap_induction_on with
 | one=>exact permT_one L u
 | swap_mul f x y hne ih=>
   refine hmul (Equiv.swap x y) f ?_ ih
   rcases lt_or_gt_of_ne (fun h=>hne (Fin.ext h)) with hlt| hgt
   · exact hswap_lt (y.1-x.1) x y hlt rfl
   · rw [Equiv.swap_comm];exact hswap_lt (x.1-y.1) y x hgt rfl

def qf {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ}:
   SymMod L E V (b+1) i→ₗ[L] ((Fin (b+1)→ E⊕V)→ L) where
 toFun u f:=if h:(leftPos f).card=i then u.1 ⟨f,h⟩ else 0
 map_add' u v:=funext fun f=>by by_cases h:(leftPos f).card=i<;>simp [h]
 map_smul' c u:=funext fun f=>by by_cases h:(leftPos f).card=i<;>simp [h]

lemma zp {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ}:
   Function.Injective (qf (L:=L) (E:=E) (V:=V) (b:=b) (i:=i)):=by
 intro u v h
 apply Subtype.ext;funext f
 have hf:=congrFun h f.1
 dsimp [qf] at hf
 rwa [dif_pos f.2,dif_pos f.2] at hf

lemma zg {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} (u:SymMod L E V (b+1) i):
   (∀f,(leftPos f).card≠i→ qf u f=0)∧ (∀f (s:Fin b),qf u (f∘Equiv.swap s.castSucc s.succ)= if (f s.castSucc).isLeft∧(f s.succ).isLeft then-qf u f else qf u f):=by
 constructor
 · intro f hf;dsimp [qf];rw [dif_neg hf]
 · intro f s
   let σ:Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
   have hcard:(leftPos (f∘σ)).card=(leftPos f).card:=by
     refine card_bij (fun t _=>σ t) ?_ ?_ ?_
     · intro t ht;simp only [leftPos,mem_filter,mem_univ,true_and,Function.comp_apply] at ht⊢;exact ht
     · intro _ _ _ _ h;exact σ.injective h
     · intro t ht;simp only [leftPos,mem_filter,mem_univ,true_and] at ht
       exact ⟨σ t,by simp only [leftPos,mem_filter,mem_univ,true_and,Function.comp_apply,swap_apply_self,σ];exact ht,by simp [σ]⟩
   dsimp [qf]
   by_cases hfi:(leftPos f).card=i
   · have hfi':(leftPos (f∘σ)).card=i:=hcard.trans hfi
     rw [dif_pos hfi',dif_pos hfi]
     have hpu:=congrFun (u.2 σ) ⟨f,hfi⟩
     dsimp [permT] at hpu
     have hinv:σ⁻¹=σ:=swap_inv _ _
     rw [hinv,koszulSignSet_adj_swap s (leftPos f) hfi] at hpu
     have hmem:(s.castSucc∈leftPos f∧s.succ∈leftPos f)↔((f s.castSucc).isLeft∧(f s.succ).isLeft):=by
       simp [leftPos]
     have hpa:permAct σ ⟨f,hfi⟩=⟨f∘σ,hfi'⟩:=by
       apply Subtype.ext;funext t;simp [permAct,σ]
     rw [hpa] at hpu
     by_cases hboth:(f s.castSucc).isLeft∧(f s.succ).isLeft
     · rw [if_pos hboth];rw [if_pos (hmem.mpr hboth),qO,neg_one_mul] at hpu
       exact neg_eq_iff_eq_neg.mp hpu
     · rw [if_neg hboth];rw [if_neg (mt hmem.mp hboth),qN,one_mul] at hpu
       exact hpu
   · have hfi':(leftPos (f∘σ)).card≠i:=fun h=>hfi (hcard.symm.trans h)
     rw [dif_neg hfi',dif_neg hfi];split_ifs<;>simp

lemma vec_mem_SL_iff {L E V:Type} [CommRing L] [Algebra ℂ L] {b i:ℕ} (v:(Fin (b+1)→ E⊕V)→ L):
   ((∀f,(leftPos f).card≠i→ v f=0)∧ (∀f (s:Fin b),v (f∘Equiv.swap s.castSucc s.succ)= if (f s.castSucc).isLeft∧(f s.succ).isLeft then-v f else v f))↔
   ∃u:SymMod L E V (b+1) i,qf u=v:=by
 constructor
 · rintro ⟨hsupp,hsym⟩
   have hperm:∀σ:Perm (Fin (b+1)),permT L σ (fun f:TIdx E V (b+1) i=>v f.1)=(fun f=>v f.1):=by
     refine permT_all_of_adj_swaps _ fun s=>?_
     funext f
     let σ:Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
     change qr L (qc σ⁻¹ (leftPos f.1) f.2)*v (permAct σ⁻¹ f).1=v f.1
     have hinv:σ⁻¹=σ:=swap_inv _ _
     rw [hinv,koszulSignSet_adj_swap s (leftPos f.1) f.2]
     have hpa:(permAct σ f).1=f.1∘σ:=funext fun t=>by simp [permAct,σ]
     rw [hpa,hsym f.1 s]
     have hmem:(s.castSucc∈leftPos f.1∧s.succ∈leftPos f.1)↔((f.1 s.castSucc).isLeft∧(f.1 s.succ).isLeft):=by
       simp [leftPos]
     by_cases hboth:(f.1 s.castSucc).isLeft∧(f.1 s.succ).isLeft
     · rw [if_pos (hmem.mpr hboth),if_pos hboth,qO];ring
     · rw [if_neg (mt hmem.mp hboth),if_neg hboth,qN,one_mul]
   refine ⟨⟨fun f=>v f.1,hperm⟩,funext fun f=>?_⟩
   dsimp [qf]
   split_ifs with h
   · rfl
   · exact (hsupp f h).symm
 · rintro ⟨u,rfl⟩
   exact zg u

def Mmat {L E V:Type} [CommRing L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {b:ℕ} (φ:V→ E→ L):Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L:=
 fun f f'=>∑t:Fin (b+1),match f t,f' t with
   | .inr v,.inl e=>if f'=Function.update f t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
   | _,_=>0

lemma qU {L E V:Type} [CommRing L] [Algebra ℂ L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {b i:ℕ} (φ:V→ E→ L) (u:SymMod L E V (b+1) (i+1)):
   mulVecLin (Mmat φ) (qf u)=qf (diffSym L φ (b+1) i u):=by
 funext f
 change∑f':Fin (b+1)→ E⊕V,Mmat φ f f'*qf u f'=qf (diffSym L φ (b+1) i u) f
 have hM:∀f':Fin (b+1)→ E⊕V,Mmat φ f f'*qf u f'= ∑t:Fin (b+1),(match f t,f' t with
       | .inr v,.inl e=>if f'=Function.update f t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
       | _,_=>0)*qf u f':=fun f'=>sum_mul _ _ _
 simp_rw [hM];rw [sum_comm]
 have hinner:∀t:Fin (b+1),(∑f':Fin (b+1)→ E⊕V,(match f t,f' t with
     | .inr v,.inl e=>if f'=Function.update f t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
     | _,_=>0)*qf u f')= match f t with
     | .inl _=>0
     | .inr v=>(-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card* ∑e:E,φ v e*qf u (Function.update f t (.inl e)):=by
   intro t;cases hft:f t with
   | inl _=>simp
   | inr v=>
     dsimp only;rw [mul_sum]
     have hterm:∀f':Fin (b+1)→ E⊕V,(match (Sum.inr v:E⊕V),f' t with
         | .inr v,.inl e=>if f'=Function.update f t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*φ v e else 0
         | _,_=>0)*qf u f'= ∑e:E,if f'=Function.update f t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*(φ v e*qf u (Function.update f t (.inl e))) else 0:=by
       intro f';cases hf't:f' t with
       | inr _=>
         dsimp only;rw [zero_mul];symm;refine sum_eq_zero fun e _=>?_
         rw [if_neg];intro h;have h0:=congrFun h t;rw [hf't,Function.update_self] at h0;cases h0
       | inl e0=>
         dsimp only;rw [sum_eq_single e0]
         · by_cases hupd:f'=Function.update f t (.inl e0)
           · rw [if_pos hupd,if_pos hupd];subst hupd;ring
           · rw [if_neg hupd,if_neg hupd,zero_mul]
         · intro e _ hne;rw [if_neg];intro h;have h0:=congrFun h t;rw [hf't,Function.update_self] at h0;exact hne (Sum.inl.inj h0).symm
         · intro hnot;exact absurd (mem_univ _) hnot
     refine (sum_congr rfl fun f' _=>hterm f').trans ?_
     rw [sum_comm]
     refine sum_congr rfl fun e _=>?_
     rw [sum_eq_single (Function.update f t (.inl e))]
     · rw [if_pos rfl]
     · intro f' _ hne;exact if_neg hne
     · intro hnot;exact absurd (mem_univ _) hnot
 rw [sum_congr rfl fun t _=>hinner t]
 dsimp [qf]
 by_cases hfi:(leftPos f).card=i
 · rw [dif_pos hfi]
   dsimp [diffSym,diffT]
   refine sum_congr rfl fun t _=>?_
   cases hft:f t with
   | inl e=>
     dsimp only;split
     · rfl
     · rename_i v h';rw [hft] at h';cases h'
   | inr v=>
     dsimp only;split
     · rename_i e h';rw [hft] at h';cases h'
     · rename_i v' h';rw [hft] at h';cases Sum.inr.inj h'
       have hcard_upd:∀e:E,(leftPos (Function.update f t (.inl e))).card=i+1:=fun e=>by
         have hnot:t∉leftPos f:=by simp [leftPos,hft]
         have heq:leftPos (Function.update f t (.inl e))=insert t (leftPos f):=by
           ext s;simp only [leftPos,mem_filter,mem_univ,true_and,mem_insert]
           by_cases hs:s=t
           · subst hs;simp
           · simp [hs]
         rw [heq,card_insert_of_notMem hnot,hfi]
       have hrank:(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card=qd (leftPos f) t:=by
         dsimp [qd,leftPos];congr 1;ext s;simp [and_comm]
       rw [hrank];congr 1
       refine sum_congr rfl fun e _=>?_
       rw [dif_pos (hcard_upd e)];rfl
 · rw [dif_neg hfi]
   refine sum_eq_zero fun t _=>?_
   cases hft:f t with
   | inl _=>rfl
   | inr v=>
     dsimp only
     rw [sum_eq_zero,mul_zero];intro e _
     have hcard_upd:(leftPos (Function.update f t (.inl e))).card≠i+1:=by
       have hnot:t∉leftPos f:=by simp [leftPos,hft]
       have heq:leftPos (Function.update f t (.inl e))=insert t (leftPos f):=by
         ext s;simp only [leftPos,mem_filter,mem_univ,true_and,mem_insert]
         by_cases hs:s=t
         · subst hs;simp
         · simp [hs]
       rw [heq,card_insert_of_notMem hnot];omega
     rw [dif_neg hcard_upd,mul_zero]

lemma Mmat_transpose_mulVec_symToVec {L E V:Type} [CommRing L] [Algebra ℂ L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {b i:ℕ} (φ:V→ E→ L) (u:SymMod L E V (b+1) i):
   mulVecLin (Mmat φ).transpose (qf u)=qf (diffSymDual L φ (b+1) i u):=by
 funext f
 change∑f':Fin (b+1)→ E⊕V,Mmat φ f' f*qf u f'=qf (diffSymDual L φ (b+1) i u) f
 have hM:∀f':Fin (b+1)→ E⊕V,Mmat φ f' f*qf u f'= ∑t:Fin (b+1),(match f' t,f t with
       | .inr v,.inl e=>if f=Function.update f' t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card*φ v e else 0
       | _,_=>0)*qf u f':=fun f'=>sum_mul _ _ _
 simp_rw [hM];rw [sum_comm]
 have hinner:∀t:Fin (b+1),(∑f':Fin (b+1)→ E⊕V,(match f' t,f t with
     | .inr v,.inl e=>if f=Function.update f' t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card*φ v e else 0
     | _,_=>0)*qf u f')= match f t with
     | .inr _=>0
     | .inl e=>(-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card* ∑v:V,φ v e*qf u (Function.update f t (.inr v)):=by
   intro t;cases hft:f t with
   | inr _=>refine sum_eq_zero fun f' _=>by cases f' t<;>simp
   | inl e=>
     dsimp only;rw [mul_sum]
     have hterm:∀f':Fin (b+1)→ E⊕V,(match f' t,(Sum.inl e:E⊕V) with
         | .inr v,.inl e=>if f=Function.update f' t (.inl e) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card*φ v e else 0
         | _,_=>0)*qf u f'= ∑v:V,if f'=Function.update f t (.inr v) then (-1:L)^(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card*(φ v e*qf u (Function.update f t (.inr v))) else 0:=by
       intro f';cases hf't:f' t with
       | inl _=>
         dsimp only;rw [zero_mul];symm;refine sum_eq_zero fun v _=>?_
         rw [if_neg];intro h;have h0:=congrFun h t;rw [hf't,Function.update_self] at h0;cases h0
       | inr v0=>
         dsimp only;rw [sum_eq_single v0]
         · have hiff:f=Function.update f' t (.inl e)↔f'=Function.update f t (.inr v0):=by
             constructor
             · intro hf;ext s;by_cases hs:s=t
               · subst hs;rw [Function.update_self,hf't]
               · rw [Function.update_of_ne hs,hf,Function.update_of_ne hs]
             · intro hf';ext s;by_cases hs:s=t
               · subst hs;rw [Function.update_self,hft]
               · rw [Function.update_of_ne hs,hf',Function.update_of_ne hs]
           by_cases hupd:f'=Function.update f t (.inr v0)
           · rw [if_pos (hiff.mpr hupd),if_pos hupd]
             have hcard:(univ.filter fun s:Fin (b+1)=>s< t∧(f' s).isLeft).card=(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card:=by
               congr 1;ext s;simp only [mem_filter,mem_univ,true_and]
               constructor<;>rintro ⟨hlt,hl⟩<;>exact ⟨hlt,by rw [hupd,Function.update_of_ne (ne_of_lt hlt)] at*;exact hl⟩
             rw [hcard];subst hupd;ring
           · rw [if_neg (fun h=>hupd (hiff.mp h)),if_neg hupd,zero_mul]
         · intro v _ hne;rw [if_neg];intro h;have h0:=congrFun h t;rw [hf't,Function.update_self] at h0;exact hne (Sum.inr.inj h0).symm
         · intro hnot;exact absurd (mem_univ _) hnot
     refine (sum_congr rfl fun f' _=>hterm f').trans ?_
     rw [sum_comm]
     refine sum_congr rfl fun v _=>?_
     rw [sum_eq_single (Function.update f t (.inr v))]
     · rw [if_pos rfl]
     · intro f' _ hne;exact if_neg hne
     · intro hnot;exact absurd (mem_univ _) hnot
 rw [sum_congr rfl fun t _=>hinner t]
 dsimp [qf]
 by_cases hfi:(leftPos f).card=i+1
 · rw [dif_pos hfi]
   dsimp [diffSymDual,diffTDual]
   refine sum_congr rfl fun t _=>?_
   cases hft:f t with
   | inr v=>
     dsimp only;split
     · rfl
     · rename_i e h';rw [hft] at h';cases h'
   | inl e=>
     dsimp only;split
     · rename_i v h';rw [hft] at h';cases h'
     · rename_i e' h';rw [hft] at h';cases Sum.inl.inj h'
       have hcard_upd:∀v:V,(leftPos (Function.update f t (.inr v))).card=i:=fun v=>by
         have hmem:t∈leftPos f:=by simp [leftPos,hft]
         have heq:leftPos (Function.update f t (.inr v))=(leftPos f).erase t:=by
           ext s;simp only [leftPos,mem_filter,mem_univ,true_and,mem_erase]
           by_cases hs:s=t
           · subst hs;simp
           · simp [hs]
         rw [heq,card_erase_of_mem hmem,hfi];omega
       have hrank:(univ.filter fun s:Fin (b+1)=>s< t∧(f s).isLeft).card=qd (leftPos f) t:=by
         dsimp [qd,leftPos];congr 1;ext s;simp [and_comm]
       rw [hrank];congr 1
       refine sum_congr rfl fun v _=>?_
       rw [dif_pos (hcard_upd v)];rfl
 · rw [dif_neg hfi]
   refine sum_eq_zero fun t _=>?_
   cases hft:f t with
   | inr _=>rfl
   | inl e=>
     dsimp only
     rw [sum_eq_zero,mul_zero];intro v _
     have hcard_upd:(leftPos (Function.update f t (.inr v))).card≠i:=by
       have hmem:t∈leftPos f:=by simp [leftPos,hft]
       have heq:leftPos (Function.update f t (.inr v))=(leftPos f).erase t:=by
         ext s;simp only [leftPos,mem_filter,mem_univ,true_and,mem_erase]
         by_cases hs:s=t
         · subst hs;simp
         · simp [hs]
       rw [heq,card_erase_of_mem hmem]
       have hpos:0<(leftPos f).card:=card_pos.mpr ⟨t,hmem⟩
       omega
     rw [dif_neg hcard_upd,mul_zero]

end SymVecBridge


section HomMatBridge

lemma intSignL_eq_neg_one_pow_natAbs (L:Type*) [CommRing L] (q:ℤ):
   qw L q=(-1:L)^q.natAbs:=by
 dsimp [qw]
 by_cases h:q%2=0
 · rw [if_pos h]
   exact (even_iff_two_dvd.mpr (by omega:2∣q.natAbs)).neg_one_pow.symm
 · rw [if_neg h]
   exact (Nat.odd_iff.mpr (by omega:q.natAbs%2=1)).neg_one_pow.symm

lemma strictMono_perm_eq_one {n:ℕ} (π:Perm (Fin n)) (hmono:StrictMono π):π=1:=by
 have hge:∀k:ℕ,∀t:Fin n,t.1=k→ t≤ π t:=by
   intro k;induction k using Nat.strong_induction_on with
   | h k ih=>
     intro t htk
     cases k with
     | zero=>exact Fin.le_def.mpr (by omega)
     | succ k'=>
       let t':Fin n:=⟨k',by omega⟩
       have hlt:t'< t:=Fin.lt_def.mpr (by dsimp [t'];omega)
       have h1:k'≤(π t').1:=Fin.le_def.mp (ih k' (Nat.lt_succ_self k') t' rfl)
       have h2:(π t').1<(π t).1:=Fin.lt_def.mp (hmono hlt)
       exact Fin.le_def.mpr (by omega)
 have hlt_inv:StrictMono π.symm:=fun a b hab=>by
   by_contra h
   rcases eq_or_lt_of_le (not_lt.mp h) with heq| hlt'
   · exact ne_of_lt hab (π.symm.injective heq).symm
   · have hlt'':π (π.symm b)< π (π.symm a):=hmono hlt'
     simp only [apply_symm_apply] at hlt''
     exact not_lt.mpr (le_of_lt hab) hlt''
 have hge_inv:∀k:ℕ,∀q:Fin n,q.1=k→ q≤ π.symm q:=by
   intro k;induction k using Nat.strong_induction_on with
   | h k ih=>
     intro q hqk
     cases k with
     | zero=>exact Fin.le_def.mpr (by omega)
     | succ k'=>
       let q':Fin n:=⟨k',by omega⟩
       have hlt:q'< q:=Fin.lt_def.mpr (by dsimp [q'];omega)
       have h1:k'≤(π.symm q').1:=Fin.le_def.mp (ih k' (Nat.lt_succ_self k') q' rfl)
       have h2:(π.symm q').1<(π.symm q).1:=Fin.lt_def.mp (hlt_inv hlt)
       exact Fin.le_def.mpr (by omega)
 apply Perm.ext;intro t
 have hle:π t≤ t:=by simpa using hge_inv (π t).1 (π t) rfl
 exact le_antisymm hle (hge t.1 t rfl)

lemma zk {E V:Type} {b:ℕ} (v:V) (g:Fin b→ E⊕V):
   (leftPos (Fin.cons (.inr v) g)).card=(leftPos g).card:=by
 refine card_bij (fun t _=>t.pred (by
   intro h0;subst h0;simp [leftPos] at*)) ?_ ?_ ?_
 · intro t ht
   simp only [leftPos,mem_filter,mem_univ,true_and] at ht⊢
   cases t using Fin.cases with
   | zero=>simp at ht
   | succ s=>simpa using ht
 · intro t₁ h1 t₂ h2 heq
   cases t₁ using Fin.cases with
   | zero=>simp [leftPos] at h1
   | succ s₁=>
     cases t₂ using Fin.cases with
     | zero=>simp [leftPos] at h2
     | succ s₂=>simp only [Fin.pred_succ] at heq;rw [heq]
 · intro s hs
   simp only [leftPos,mem_filter,mem_univ,true_and] at hs
   exact ⟨s.succ,by simp [leftPos,hs],Fin.pred_succ s⟩

lemma zt {L E V:Type} [CommRing L] [Algebra ℂ L]
   {b j:ℕ} (w:SymMod L E V (b+1) j) (g:TIdx E V b j) (v:V):
   w.1 ⟨Fin.cons (.inr v) g.1,(zk v g.1).trans g.2⟩=w.1 (qe g v):=by
 let σ:Perm (Fin (b+1)):=
   {toFun:=Fin.lastCases 0 Fin.succ
    invFun:=Fin.cases (Fin.last b) Fin.castSucc
    left_inv:=Fin.lastCases (by simp) (fun i=>by simp)
    right_inv:=Fin.cases (by simp) (fun i=>by simp)}
 let f:TIdx E V (b+1) j:=⟨Fin.cons (.inr v) g.1,(zk v g.1).trans g.2⟩
 have hact:permAct σ⁻¹ f=qe g v:=by
   apply Subtype.ext;funext t
   change f.1 (σ t)=(qe g v).1 t
   refine Fin.lastCases ?_ (fun s=>?_) t
   · simp [σ,f,qe]
   · simp [σ,f,qe]
 have hmono:StrictMono (ql σ⁻¹ (leftPos f.1) f.2):=by
   intro t₁ t₂ hlt
   have h1lt:(leftPos f.1).orderIsoOfFin f.2 t₁<(leftPos f.1).orderIsoOfFin f.2 t₂:=
     (leftPos f.1).orderIsoOfFin f.2|>.strictMono hlt
   have hxne:∀t:Fin j,((leftPos f.1).orderIsoOfFin f.2 t).1≠0:=fun t h0=>by
     have hm:=((leftPos f.1).orderIsoOfFin f.2 t).2
     rw [h0] at hm;simp [leftPos,f] at hm
   have hσlt:σ⁻¹ ((leftPos f.1).orderIsoOfFin f.2 t₁).1< σ⁻¹ ((leftPos f.1).orderIsoOfFin f.2 t₂).1:=by
     generalize hx1:((leftPos f.1).orderIsoOfFin f.2 t₁).1=x₁
     generalize hx2:((leftPos f.1).orderIsoOfFin f.2 t₂).1=x₂
     have h12:x₁< x₂:=by rw [←hx1,←hx2];exact h1lt
     have hne1:x₁≠0:=hx1▸hxne t₁
     have hne2:x₂≠0:=hx2▸hxne t₂
     cases x₁ using Fin.cases with
     | zero=>exact absurd rfl hne1
     | succ s₁=>
       cases x₂ using Fin.cases with
       | zero=>exact absurd rfl hne2
       | succ s₂=>
         have hs:s₁< s₂:=Fin.succ_lt_succ_iff.mp h12
         change s₁.castSucc< s₂.castSucc
         exact Fin.castSucc_lt_castSucc_iff.mpr hs
   exact (((leftPos f.1).map σ⁻¹.toEmbedding).orderIsoOfFin _).symm.strictMono hσlt
 have hks:qc σ⁻¹ (leftPos f.1) f.2=1:=by
   rw [qc,strictMono_perm_eq_one _ hmono,map_one]
 have hsym:=congrFun (w.2 σ) f
 dsimp [permT] at hsym
 rw [hks,qN,one_mul,hact] at hsym
 exact hsym.symm

def IsHomL {L E V:Type} [CommRing L] [Fintype V] {b:ℕ}
   (θ:V→ L) (q:ℤ) (α:Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L):Prop:=
 (∀f' f,((leftPos f').card:ℤ)≠((leftPos f).card:ℤ)-q→ α f' f=0)∧ (∀f f' (s:Fin b),α (f'∘Equiv.swap s.castSucc s.succ) f= if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-α f' f else α f' f)∧ (∀f' f (s:Fin b),α f' (f∘Equiv.swap s.castSucc s.succ)= if (f s.castSucc).isLeft∧(f s.succ).isLeft then-α f' f else α f' f)∧ (∀f (g:Fin b→ E⊕V),∑v:V,θ v*α (Fin.cons (.inr v) g) f=0)

noncomputable def homModToMat {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ}:
   HomMod L E V θ b q→ₗ[L] Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L where
 toFun ψ:=of fun f' f=>
   if h:((leftPos f').card:ℤ)=((leftPos f).card:ℤ)-q then let i:ℕ:=(leftPos f).card
     have hi:i< b+2:=by
       have:i≤ Fintype.card (Fin (b+1)):=card_le_univ _
       rw [Fintype.card_fin] at this;omega
     let j:ℕ:=(leftPos f').card
     have hj:j≤ b+1:=by
       have:j≤ Fintype.card (Fin (b+1)):=card_le_univ _
       rwa [Fintype.card_fin] at this
     let u:SymMod L E V (b+1) i:=reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))
     (qg L θ b j (p:=q-(i:ℤ)) (by omega) (by omega) (ψ ⟨i,hi⟩ u)).1.1 ⟨f',rfl⟩
   else 0
 map_add' ψ₁ ψ₂:=by
   ext f' f
   simp only [Matrix.add_apply,of_apply]
   split_ifs with h
   · simp only [Pi.add_apply,LinearMap.add_apply,map_add];rfl
   · simp
 map_smul' c ψ:=by
   ext f' f
   simp only [Matrix.smul_apply,of_apply,RingHom.id_apply,smul_eq_mul]
   split_ifs with h
   · simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul];rfl
   · simp

lemma qC {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b i j:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q)
   (f:TIdx E V (b+1) i) (f':TIdx E V (b+1) j)
   (hi:i< b+2) (h:(j:ℤ)=(i:ℤ)-q) (hrg:-((b+1:ℕ):ℤ)≤ q-(i:ℤ)∧q-(i:ℤ)≤ 0):
   homModToMat ψ f'.1 f.1= (qg L θ b j hrg (by omega) (ψ ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single f (1:L))))).1.1 f':=by
 have hgen:∀(i₁ i₂ j₁ j₂:ℕ) (hi₁:i₁=i₂) (hj₁:j₁=j₂)
     (f₁:TIdx E V (b+1) i₁) (f₂:TIdx E V (b+1) i₂) (hf:f₁.1=f₂.1)
     (g₁:TIdx E V (b+1) j₁) (g₂:TIdx E V (b+1) j₂) (hg:g₁.1=g₂.1)
     (hi1:i₁< b+2) (hi2:i₂< b+2)
     (hrg1:-((b+1:ℕ):ℤ)≤ q-(i₁:ℤ)∧q-(i₁:ℤ)≤ 0)
     (hrg2:-((b+1:ℕ):ℤ)≤ q-(i₂:ℤ)∧q-(i₂:ℤ)≤ 0)
     (hk1:(-(q-(i₁:ℤ))).toNat=j₁) (hk2:(-(q-(i₂:ℤ))).toNat=j₂), (qg L θ b j₁ hrg1 hk1 (ψ ⟨i₁,hi1⟩ (reynoldsT L E V (b+1) i₁ (Pi.single f₁ (1:L))))).1.1 g₁= (qg L θ b j₂ hrg2 hk2 (ψ ⟨i₂,hi2⟩ (reynoldsT L E V (b+1) i₂ (Pi.single f₂ (1:L))))).1.1 g₂:=by
   intro i₁ i₂ j₁ j₂ hi₁ hj₁;subst hi₁;subst hj₁
   intro f₁ f₂ hf g₁ g₂ hg _ _ _ _ _ _
   have hf':f₁=f₂:=Subtype.ext hf
   have hg':g₁=g₂:=Subtype.ext hg
   subst hf';subst hg';rfl
 simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
 rw [dif_pos (by rw [f'.2,f.2];exact h)]
 exact hgen _ i _ j f.2 f'.2 ⟨f.1,rfl⟩ f rfl ⟨f'.1,rfl⟩ f' rfl _ hi _ hrg _ (by omega)

lemma homModToMat_mulVec_symToVec {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q)
   (i:Fin (b+2)) (u:SymMod L E V (b+1) i.1)
   (hrg:-((b+1:ℕ):ℤ)≤ q-(i.1:ℤ)∧q-(i.1:ℤ)≤ 0):
   mulVecLin (homModToMat ψ) (qf u)= qf (qg L θ b (-(q-(i.1:ℤ))).toNat hrg rfl (ψ i u)).1:=by
 let j:ℕ:=(-(q-(i.1:ℤ))).toNat
 have hj_eq:(j:ℤ)=(i.1:ℤ)-q:=by omega
 funext f'
 change∑f:Fin (b+1)→ E⊕V,homModToMat ψ f' f*qf u f=qf _ f'
 by_cases hf':(leftPos f').card=j
 · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_pos hf']
   let f't:TIdx E V (b+1) j:=⟨f',hf'⟩
   have hsub:(∑f:Fin (b+1)→ E⊕V,homModToMat ψ f' f* (if h:(leftPos f).card=i.1 then u.1 ⟨f,h⟩ else 0))= ∑f:TIdx E V (b+1) i.1,homModToMat ψ f' f.1*u.1 f:=by
     have h1:(∑f:Fin (b+1)→ E⊕V,homModToMat ψ f' f* (if h:(leftPos f).card=i.1 then u.1 ⟨f,h⟩ else 0))= ∑f∈univ.filter (fun f:Fin (b+1)→ E⊕V=>(leftPos f).card=i.1), homModToMat ψ f' f*(if h:(leftPos f).card=i.1 then u.1 ⟨f,h⟩ else 0):=by
       symm;refine sum_subset (filter_subset _ _) fun f _ hnot=>?_
       have hne:(leftPos f).card≠i.1:=fun h=>hnot (mem_filter.mpr ⟨mem_univ _,h⟩)
       rw [dif_neg hne,mul_zero]
     rw [h1]
     refine sum_bij (fun f hf=>⟨f,(mem_filter.mp hf).2⟩) (fun _ _=>mem_univ _)
       (fun _ _ _ _ h=>congrArg Subtype.val h)
       (fun f _=>⟨f.1,mem_filter.mpr ⟨mem_univ _,f.2⟩,rfl⟩)
       (fun f hf=>by rw [dif_pos (mem_filter.mp hf).2])
   rw [hsub]
   have hval:∀f:TIdx E V (b+1) i.1, homModToMat ψ f' f.1*u.1 f= u.1 f*(qg L θ b j hrg rfl (ψ i (reynoldsT L E V (b+1) i.1 (Pi.single f (1:L))))).1.1 f't:=fun f=>by
     rw [mul_comm,qC ψ f f't i.2 hj_eq hrg]
   simp_rw [hval]
   let Φ:SymMod L E V (b+1) i.1→ₗ[L] L:=
     {toFun:=fun v=>(qg L θ b j hrg rfl (ψ i v)).1.1 f't
      map_add':=fun v₁ v₂=>by simp only [map_add];rfl
      map_smul':=fun c v=>by simp only [map_smul,RingHom.id_apply];rfl}
   exact LinearMap.congr_fun ((symValEquiv L E V (b+1) i.1 L).right_inv Φ) u
 · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_neg hf']
   refine sum_eq_zero fun f _=>?_
   by_cases hf:(leftPos f).card=i.1
   · have hne:((leftPos f').card:ℤ)≠((leftPos f).card:ℤ)-q:=by omega
     simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
     rw [dif_neg hne,zero_mul]
   · rw [dif_neg hf,mul_zero]

lemma homModToMat_mulVec_symToVec_zero {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q)
   (i:Fin (b+2)) (u:SymMod L E V (b+1) i.1)
   (hrg:¬(-((b+1:ℕ):ℤ)≤ q-(i.1:ℤ)∧q-(i.1:ℤ)≤ 0)):
   mulVecLin (homModToMat ψ) (qf u)=0:=by
 funext f'
 change∑f:Fin (b+1)→ E⊕V,homModToMat ψ f' f*qf u f=0
 refine sum_eq_zero fun f _=>?_
 dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk]
 by_cases hf:(leftPos f).card=i.1
 · have hle:(leftPos f').card≤ b+1:=by
     have:=card_le_univ (leftPos f');rwa [Fintype.card_fin] at this
   have hne:((leftPos f').card:ℤ)≠((leftPos f).card:ℤ)-q:=by omega
   simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
   rw [dif_neg hne,zero_mul]
 · rw [dif_neg hf,mul_zero]

lemma qY {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q):
   IsHomL θ q (homModToMat ψ):=by
 refine ⟨?_,?_,?_,?_⟩
 · intro f' f hne
   simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
   rw [dif_neg hne]
 · intro f
   let i:ℕ:=(leftPos f).card
   have hi:i< b+2:=by
     have:i≤ Fintype.card (Fin (b+1)):=card_le_univ _
     rw [Fintype.card_fin] at this;omega
   by_cases hrg:-((b+1:ℕ):ℤ)≤ q-(i:ℤ)∧q-(i:ℤ)≤ 0
   · let j:ℕ:=(-(q-(i:ℤ))).toNat
     let w:SymMod L E V (b+1) j:=
       (qg L θ b j hrg rfl (ψ ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))))).1
     have hcol:(fun f'=>homModToMat ψ f' f)=qf w:=funext fun f'=>by
       by_cases hf':(leftPos f').card=j
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_pos hf']
         exact qC ψ ⟨f,rfl⟩ ⟨f',hf'⟩ hi (by omega) hrg
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_neg hf']
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
         rw [dif_neg (by omega)]
     intro f' s
     have:=(zg w).2 f' s
     rwa [←hcol] at this
   · have hcol0:∀f',homModToMat ψ f' f=0:=fun f'=>by
       have hle:(leftPos f').card≤ b+1:=by
         have:=card_le_univ (leftPos f');rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
       rw [dif_neg (by omega)]
     intro f' s;simp [hcol0]
 · intro f'
   let j:ℕ:=(leftPos f').card
   have hj:j≤ b+1:=by
     have:=card_le_univ (leftPos f');rwa [Fintype.card_fin] at this
   by_cases hrg:0≤(j:ℤ)+q∧(j:ℤ)+q≤ b+1
   · let i:ℕ:=((j:ℤ)+q).toNat
     have hi:i< b+2:=by omega
     have hrg':-((b+1:ℕ):ℤ)≤ q-(i:ℤ)∧q-(i:ℤ)≤ 0:=by omega
     let Φ:SymMod L E V (b+1) i→ₗ[L] L:=
       {toFun:=fun v=>(qg L θ b j hrg' (by omega) (ψ ⟨i,hi⟩ v)).1.1 ⟨f',rfl⟩
        map_add':=fun v₁ v₂=>by simp only [map_add];rfl
        map_smul':=fun c v=>by simp only [map_smul,RingHom.id_apply];rfl}
     let αv:=(symValEquiv L E V (b+1) i L).symm Φ
     let w:SymMod L E V (b+1) i:=⟨αv.1,fun σ=>funext fun g=>αv.2 σ g⟩
     have hrow:(fun f=>homModToMat ψ f' f)=qf w:=funext fun f=>by
       by_cases hf:(leftPos f).card=i
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_pos hf]
         exact qC ψ ⟨f,hf⟩ ⟨f',rfl⟩ hi (by omega) hrg'
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_neg hf]
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
         rw [dif_neg (by omega)]
     intro f s
     have:=(zg w).2 f s
     rwa [←hrow] at this
   · have hrow0:∀f,homModToMat ψ f' f=0:=fun f=>by
       have hle:(leftPos f).card≤ b+1:=by
         have:=card_le_univ (leftPos f);rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
       rw [dif_neg (by omega)]
     intro f s;simp [hrow0]
 · intro f g
   let i:ℕ:=(leftPos f).card
   have hi:i< b+2:=by
     have:=card_le_univ (leftPos f);rw [Fintype.card_fin] at this;omega
   let j:ℕ:=(leftPos g).card
   by_cases hj_eq:(j:ℤ)=(i:ℤ)-q
   · have hj:j≤ b+1:=by
       have:=card_le_univ (leftPos g);rw [Fintype.card_fin] at this;omega
     have hrg:-((b+1:ℕ):ℤ)≤ q-(i:ℤ)∧q-(i:ℤ)≤ 0:=by omega
     let wK:KMod L E V θ b j:=
       qg L θ b j hrg (by omega) (ψ ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))))
     have hterm:∀v:V,homModToMat ψ (Fin.cons (.inr v) g) f=wK.1.1 (qe ⟨g,rfl⟩ v):=fun v=>by
       have h1:=qC ψ ⟨f,rfl⟩ ⟨Fin.cons (.inr v) g,zk v g⟩ hi hj_eq hrg
       exact h1.trans (zt wK.1 ⟨g,rfl⟩ v)
     simp_rw [hterm]
     exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp wK.2)) ⟨g,rfl⟩
   · refine sum_eq_zero fun v _=>?_
     simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
     rw [dif_neg (by rw [zk];exact hj_eq),mul_zero]

noncomputable def matToHomMod {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ}
   (α:Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L) (hα:IsHomL θ q α):
   HomMod L E V θ b q:=fun i=>
 if hrg:-((b+1:ℕ):ℤ)≤ q-(i.1:ℤ)∧q-(i.1:ℤ)≤ 0 then let j:ℕ:=(-(q-(i.1:ℤ))).toNat
   have hj_eq:(j:ℤ)=(i.1:ℤ)-q:=by omega
   have hmem:∀u:SymMod L E V (b+1) i.1, (∀f',(leftPos f').card≠j→ mulVecLin α (qf u) f'=0)∧ (∀f' (s:Fin b),mulVecLin α (qf u) (f'∘Equiv.swap s.castSucc s.succ)= if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-mulVecLin α (qf u) f'
         else mulVecLin α (qf u) f'):=fun u=>by
     constructor
     · intro f' hf'
       change∑f,α f' f*qf u f=0
       refine sum_eq_zero fun f _=>?_
       by_cases hf:(leftPos f).card=i.1
       · rw [hα.1 f' f (by omega),zero_mul]
       · rw [(zg u).1 f hf,mul_zero]
     · intro f' s
       change∑f,α (f'∘Equiv.swap s.castSucc s.succ) f*qf u f= if (f' s.castSucc).isLeft∧(f' s.succ).isLeft then-(∑f,α f' f*qf u f)
         else∑f,α f' f*qf u f
       by_cases hb:(f' s.castSucc).isLeft∧(f' s.succ).isLeft
       · rw [if_pos hb,←sum_neg_distrib]
         refine sum_congr rfl fun f _=>?_
         rw [hα.2.1 f f' s,if_pos hb,neg_mul]
       · rw [if_neg hb]
         refine sum_congr rfl fun f _=>?_
         rw [hα.2.1 f f' s,if_neg hb]
   have hsym_u:∀u:SymMod L E V (b+1) i.1, ∃w:SymMod L E V (b+1) j,qf w=mulVecLin α (qf u):=
     fun u=>(vec_mem_SL_iff _).mp (hmem u)
   let toSym:SymMod L E V (b+1) i.1→ₗ[L] SymMod L E V (b+1) j:=
     {toFun:=fun u=>Classical.choose (hsym_u u)
      map_add':=fun u₁ u₂=>zp (by
         have h12:=Classical.choose_spec (hsym_u (u₁+u₂))
         have h1:=Classical.choose_spec (hsym_u u₁)
         have h2:=Classical.choose_spec (hsym_u u₂)
         rw [h12,map_add,map_add,map_add,h1,h2])
      map_smul':=fun c u=>zp (by
         have hcu:=Classical.choose_spec (hsym_u (c•u))
         have hu:=Classical.choose_spec (hsym_u u)
         rw [RingHom.id_apply,hcu,map_smul,map_smul,map_smul,hu])}
   (qg L θ b j hrg rfl).symm.toLinearMap.comp
     (show SymMod L E V (b+1) i.1→ₗ[L] KMod L E V θ b j from
       {toFun:=fun u=>⟨toSym u,by
           rw [LinearMap.mem_ker];apply Subtype.ext;funext g
           change∑v:V,θ v*(toSym u).1 (qe g v)=0
           have hterm:∀v:V,(toSym u).1 (qe g v)= mulVecLin α (qf u) (Fin.cons (.inr v) g.1):=fun v=>by
             rw [←zt (toSym u) g v]
             have hspec:=congrFun (Classical.choose_spec (hsym_u u)) (Fin.cons (.inr v) g.1)
             dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk] at hspec
             rw [dif_pos ((zk v g.1).trans g.2)] at hspec
             exact hspec
           simp_rw [hterm]
           change∑v:V,θ v*(∑f,α (Fin.cons (.inr v) g.1) f*qf u f)=0
           simp_rw [mul_sum]
           rw [sum_comm]
           refine sum_eq_zero fun f _=>?_
           have hpull:(∑v:V,θ v*(α (Fin.cons (.inr v) g.1) f*qf u f))= (∑v:V,θ v*α (Fin.cons (.inr v) g.1) f)*qf u f:=by
             rw [sum_mul];refine sum_congr rfl fun v _=>by ring
           rw [hpull,hα.2.2.2 f g.1,zero_mul]⟩
        map_add':=fun u₁ u₂=>Subtype.ext (map_add toSym u₁ u₂)
        map_smul':=fun c u=>Subtype.ext (by simp [map_smul])})
 else 0

lemma symToVec_matToHomMod {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ}
   (α:Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L) (hα:IsHomL θ q α)
   (i:Fin (b+2)) (u:SymMod L E V (b+1) i.1)
   (hrg:-((b+1:ℕ):ℤ)≤ q-(i.1:ℤ)∧q-(i.1:ℤ)≤ 0):
   qf (qg L θ b (-(q-(i.1:ℤ))).toNat hrg rfl (matToHomMod α hα i u)).1= mulVecLin α (qf u):=by
 dsimp only [matToHomMod]
 rw [dif_pos hrg]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply, LinearMap.coe_mk,AddHom.coe_mk]
 exact Classical.choose_spec (p:=fun w=>qf w=mulVecLin α (qf u)) _

lemma qH {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ} (ψ:HomMod L E V θ b q):
   matToHomMod (homModToMat ψ) (qY ψ)=ψ:=by
 funext i;apply LinearMap.ext;intro u
 by_cases hrg:-((b+1:ℕ):ℤ)≤ q-(i.1:ℤ)∧q-(i.1:ℤ)≤ 0
 · apply (qg L θ b (-(q-(i.1:ℤ))).toNat hrg rfl).injective
   apply Subtype.ext;apply zp
   rw [symToVec_matToHomMod,homModToMat_mulVec_symToVec ψ i u hrg]
 · exact (qv L θ b hrg).elim _ _

lemma zl {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q:ℤ}
   (α:Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L) (hα:IsHomL θ q α):
   homModToMat (matToHomMod α hα)=α:=by
 ext f' f
 by_cases h:((leftPos f').card:ℤ)=((leftPos f).card:ℤ)-q
 · let i:ℕ:=(leftPos f).card
   have hi:i< b+2:=by
     have:=card_le_univ (leftPos f);rw [Fintype.card_fin] at this;omega
   let j:ℕ:=(leftPos f').card
   have hj:j≤ b+1:=by
     have:=card_le_univ (leftPos f');rwa [Fintype.card_fin] at this
   have hrg:-((b+1:ℕ):ℤ)≤ q-(i:ℤ)∧q-(i:ℤ)≤ 0:=by omega
   have h1:=qC (matToHomMod α hα) ⟨f,rfl⟩ ⟨f',rfl⟩ hi h hrg
   rw [h1]
   have hmul:(qg L θ b j hrg (by omega)
       (matToHomMod α hα ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))))).1.1 ⟨f',rfl⟩= mulVecLin α (qf (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L)))) f':=by
     have hgen:∀(k₁ k₂:ℕ) (hk:k₁=k₂)
         (h1:(-(q-(i:ℤ))).toNat=k₁) (h2:(-(q-(i:ℤ))).toNat=k₂)
         (g₁:TIdx E V (b+1) k₁) (g₂:TIdx E V (b+1) k₂) (hg:g₁.1=g₂.1)
         (x:KObj L E V θ b (q-(i:ℤ))), (qg L θ b k₁ hrg h1 x).1.1 g₁=(qg L θ b k₂ hrg h2 x).1.1 g₂:=by
       intro k₁ k₂ hk;subst hk;intro _ _ g₁ g₂ hg x
       have:g₁=g₂:=Subtype.ext hg;subst this;rfl
     rw [hgen j (-(q-(i:ℤ))).toNat (by omega) (by omega) rfl ⟨f',rfl⟩ ⟨f',by omega⟩ rfl]
     have hspec:=congrFun (symToVec_matToHomMod α hα ⟨i,hi⟩ (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) hrg) f'
     dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk] at hspec
     rw [dif_pos (by omega)] at hspec
     exact hspec
   rw [hmul]
   --Now`∑g,α f' g*qf (reynoldsT (Pi.single ⟨f,rfl⟩ 1)) g=α f' f`by`symValEquiv.left_inv`!
   let rVec:(Fin (b+1)→ E⊕V)→ L:=fun g=>if (leftPos g).card=i then α f' g else 0
   have hr_mem:(∀g,(leftPos g).card≠i→ rVec g=0)∧ (∀g (s:Fin b),rVec (g∘Equiv.swap s.castSucc s.succ)= if (g s.castSucc).isLeft∧(g s.succ).isLeft then-rVec g else rVec g):=by
     refine ⟨fun g hg=>if_neg hg,fun g s=>?_⟩
     let σ:Perm (Fin (b+1)):=Equiv.swap s.castSucc s.succ
     have hcard:(leftPos (g∘σ)).card=(leftPos g).card:=by
       refine card_bij (fun t _=>σ t)
         (fun t ht=>by simp only [leftPos,mem_filter,mem_univ,true_and,Function.comp_apply] at ht⊢;exact ht)
         (fun _ _ _ _ h=>σ.injective h)
         (fun t ht=>⟨σ t,by simp only [leftPos,mem_filter,mem_univ,true_and,Function.comp_apply,swap_apply_self,σ] at ht⊢;exact ht,by simp [σ]⟩)
     dsimp only [rVec]
     by_cases hg:(leftPos g).card=i
     · rw [if_pos (hcard.trans hg),if_pos hg];exact hα.2.2.1 f' g s
     · rw [if_neg (fun h'=>hg (hcard.symm.trans h')),if_neg hg];split_ifs<;>simp
   obtain ⟨w,hw⟩:=(vec_mem_SL_iff rVec).mp hr_mem
   have hwf:w.1 ⟨f,rfl⟩=α f' f:=by
     have:=congrFun hw f
     dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk,rVec] at this
     rwa [dif_pos rfl,if_pos rfl] at this
   have hsum:mulVecLin α (qf (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L)))) f'= ∑g:TIdx E V (b+1) i,(reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))).1 g•w.1 g:=by
     change∑g:Fin (b+1)→ E⊕V,α f' g*qf (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) g=_
     have h1:(∑g:Fin (b+1)→ E⊕V,α f' g*qf (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) g)= ∑g∈univ.filter (fun g:Fin (b+1)→ E⊕V=>(leftPos g).card=i), α f' g*qf (reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))) g:=by
       symm;refine sum_subset (filter_subset _ _) fun g _ hnot=>?_
       have hne:(leftPos g).card≠i:=fun h'=>hnot (mem_filter.mpr ⟨mem_univ _,h'⟩)
       dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk]
       rw [dif_neg hne,mul_zero]
     rw [h1]
     refine sum_bij (fun g hg=>⟨g,(mem_filter.mp hg).2⟩) (fun _ _=>mem_univ _)
       (fun _ _ _ _ h'=>congrArg Subtype.val h')
       (fun g _=>⟨g.1,mem_filter.mpr ⟨mem_univ _,g.2⟩,rfl⟩)
       (fun g hg=>?_)
     have hg':(leftPos g).card=i:=(mem_filter.mp hg).2
     have hwg:w.1 ⟨g,hg'⟩=α f' g:=by
       have:=congrFun hw g
       dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk,rVec] at this
       rwa [dif_pos hg',if_pos hg'] at this
     dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk]
     rw [dif_pos hg',hwg,smul_eq_mul,mul_comm]
   rw [hsum,←hwf]
   let wVal:SymValMod L E V (b+1) i L:=⟨w.1,fun σ g=>by simpa [permT,smul_eq_mul] using congrFun (w.2 σ) g⟩
   exact congrFun (congrArg Subtype.val ((symValEquiv L E V (b+1) i L).left_inv wVal)) ⟨f,rfl⟩
 · simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
   rw [dif_neg h,hα.1 f' f h]

lemma zm {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (φ:V→ E→ L) (θ:V→ L) (hθφ:∀e,∑v,θ v*φ v e=0)
   {b:ℕ} (q:ℤ) (ψ:HomMod L E V θ b q):
   Mmat (b:=b) φ*homModToMat ψ-(-1:L)^q.natAbs•(homModToMat ψ*Mmat (b:=b) φ)= homModToMat (qn L φ θ hθφ b q ψ):=by
 ext f' f
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,←intSignL_eq_neg_one_pow_natAbs]
 let i:ℕ:=(leftPos f).card
 let j:ℕ:=(leftPos f').card
 have hi:i< b+2:=by
   have:=card_le_univ (leftPos f);rw [Fintype.card_fin] at this;omega
 have hj:j≤ b+1:=by
   have:=card_le_univ (leftPos f');rwa [Fintype.card_fin] at this
 let u_f:SymMod L E V (b+1) i:=reynoldsT L E V (b+1) i (Pi.single ⟨f,rfl⟩ (1:L))
 --Compute`(Mmat (b:=b) φ*homModToMat ψ) f' f`:
 have hT1:(Mmat (b:=b) φ*homModToMat ψ) f' f= if h:(j:ℤ)=(i:ℤ)-(q+1) then (qg L θ b j (p:=(q-(i:ℤ))+1) (by omega) (by omega)
         (KDiff L φ θ hθφ b (q-(i:ℤ)) (ψ ⟨i,hi⟩ u_f))).1.1 ⟨f',rfl⟩
     else 0:=by
   change mulVecLin (Mmat (b:=b) φ) (fun h=>homModToMat ψ h f) f'=_
   by_cases hrg:-((b+1:ℕ):ℤ)≤ q-(i:ℤ)∧q-(i:ℤ)≤ 0
   · let j₀:ℕ:=(-(q-(i:ℤ))).toNat
     have hcol:(fun h=>homModToMat ψ h f)=qf (qg L θ b j₀ hrg rfl (ψ ⟨i,hi⟩ u_f)).1:=by
       funext h
       by_cases hh:(leftPos h).card=j₀
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_pos hh]
         exact qC ψ ⟨f,rfl⟩ ⟨h,hh⟩ hi (by omega) hrg
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_neg hh]
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply];rw [dif_neg (by omega)]
     rw [hcol]
     by_cases hj0:j₀=0
     · have h0:mulVecLin (Mmat (b:=b) φ) (qf (qg L θ b j₀ hrg rfl (ψ ⟨i,hi⟩ u_f)).1) f'=0:=by
         change∑h,Mmat (b:=b) φ f' h*qf _ h=0
         refine sum_eq_zero fun h _=>?_
         by_cases hh:(leftPos h).card=0
         · have hM0:Mmat (b:=b) φ f' h=0:=by
             dsimp only [Mmat];refine sum_eq_zero fun t _=>?_
             cases f' t<;>cases hht:h t<;>try rfl
             rename_i e
             have hpos:0<(leftPos h).card:=card_pos.mpr ⟨t,by simp [leftPos,hht]⟩
             omega
           rw [hM0,zero_mul]
         · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_neg (by omega),mul_zero]
       rw [h0];split_ifs with h
       · omega
       · rfl
     · let j₁:ℕ:=j₀-1
       have hj1_eq:j₀=j₁+1:=by omega
       have hcast:qf (qg L θ b j₀ hrg rfl (ψ ⟨i,hi⟩ u_f)).1= qf (qg L θ b (j₁+1) hrg hj1_eq (ψ ⟨i,hi⟩ u_f)).1:=by
         have hgen:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (h1:(-(q-(i:ℤ))).toNat=k₁) (h2:(-(q-(i:ℤ))).toNat=k₂), qf (qg L θ b k₁ hrg h1 (ψ ⟨i,hi⟩ u_f)).1= qf (qg L θ b k₂ hrg h2 (ψ ⟨i,hi⟩ u_f)).1:=by
           intro k₁ k₂ hk;subst hk;intro _ _;rfl
         exact hgen j₀ (j₁+1) hj1_eq rfl hj1_eq
       rw [hcast,qU]
       dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk]
       by_cases h:(j:ℤ)=(i:ℤ)-(q+1)
       · have hj1:j=j₁:=by omega
         rw [dif_pos h,dif_pos hj1]
         have hkd:=qV L φ θ hθφ b j₁ (p:=q-(i:ℤ)) (by omega) (by omega) (ψ ⟨i,hi⟩ u_f)
         have hgen:∀(k₁ k₂:ℕ) (hk:k₁=k₂)
             (h1:(-((q-(i:ℤ))+1)).toNat=k₁) (h2:(-((q-(i:ℤ))+1)).toNat=k₂)
             (g₁:TIdx E V (b+1) k₁) (g₂:TIdx E V (b+1) k₂) (hg:g₁.1=g₂.1)
             (x:KObj L E V θ b ((q-(i:ℤ))+1)), (qg L θ b k₁ (by omega) h1 x).1.1 g₁=(qg L θ b k₂ (by omega) h2 x).1.1 g₂:=by
           intro k₁ k₂ hk;subst hk;intro _ _ g₁ g₂ hg x
           have:g₁=g₂:=Subtype.ext hg;subst this;rfl
         rw [hgen j j₁ hj1 (by omega) (by omega) ⟨f',rfl⟩ ⟨f',hj1⟩ rfl,hkd];rfl
       · rw [dif_neg h,dif_neg (by omega)]
   · have hcol0:(fun h=>homModToMat ψ h f)=0:=funext fun h=>by
       have hle:(leftPos h).card≤ b+1:=by
         have:=card_le_univ (leftPos h);rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply];rw [dif_neg (by omega)];rfl
     rw [hcol0,map_zero,Pi.zero_apply]
     split_ifs with h
     · symm
       have hsub:Subsingleton (KObj L E V θ b (q-(i:ℤ))):=qv L θ b hrg
       rw [hsub.elim (ψ ⟨i,hi⟩ u_f) 0,map_zero,map_zero];rfl
     · rfl
 --Compute`(homModToMat ψ*Mmat (b:=b) φ) f' f`:
 have hT2:(homModToMat ψ*Mmat (b:=b) φ) f' f= if h:(j:ℤ)=(i:ℤ)-(q+1) then if hi0:0< i then (qg L θ b j (p:=q-((i-1:ℕ):ℤ)) (by omega) (by omega)
           (ψ ⟨i-1,by omega⟩ (diffSym L φ (b+1) (i-1) (qj L (by omega:i=(i-1)+1) u_f)))).1.1 ⟨f',rfl⟩
       else 0
     else 0:=by
   have hmul_tr:(homModToMat ψ*Mmat (b:=b) φ) f' f= mulVecLin (Mmat (b:=b) φ).transpose (fun h=>homModToMat ψ f' h) f:=by
     change∑h,homModToMat ψ f' h*Mmat (b:=b) φ h f=∑h,Mmat (b:=b) φ h f*homModToMat ψ f' h
     exact sum_congr rfl fun h _=>mul_comm _ _
   rw [hmul_tr]
   by_cases hrg:0≤(j:ℤ)+q∧(j:ℤ)+q≤ b+1
   · let i₀:ℕ:=((j:ℤ)+q).toNat
     have hi0:i₀< b+2:=by omega
     have hrg':-((b+1:ℕ):ℤ)≤ q-(i₀:ℤ)∧q-(i₀:ℤ)≤ 0:=by omega
     let Φ:SymMod L E V (b+1) i₀→ₗ[L] L:=
       {toFun:=fun v=>(qg L θ b j hrg' (by omega) (ψ ⟨i₀,hi0⟩ v)).1.1 ⟨f',rfl⟩
        map_add':=fun v₁ v₂=>by simp only [map_add];rfl
        map_smul':=fun c v=>by simp only [map_smul,RingHom.id_apply];rfl}
     let αv:=(symValEquiv L E V (b+1) i₀ L).symm Φ
     let rSym:SymMod L E V (b+1) i₀:=⟨αv.1,fun σ=>funext fun g=>αv.2 σ g⟩
     have hrow:(fun h=>homModToMat ψ f' h)=qf rSym:=funext fun h=>by
       by_cases hh:(leftPos h).card=i₀
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_pos hh]
         exact qC ψ ⟨h,hh⟩ ⟨f',rfl⟩ hi0 (by omega) hrg'
       · dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk];rw [dif_neg hh]
         simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply];rw [dif_neg (by omega)]
     rw [hrow,Mmat_transpose_mulVec_symToVec]
     dsimp only [qf,LinearMap.coe_mk,AddHom.coe_mk]
     by_cases h:(j:ℤ)=(i:ℤ)-(q+1)
     · have hi_succ:i=i₀+1:=by omega
       have hi_pos:0< i:=by omega
       rw [dif_pos hi_succ,dif_pos h,dif_pos hi_pos]
       have hcomp:=symValEquiv_symm_comp_diffSym L φ (b+1) i₀ Φ ⟨f,hi_succ⟩
       have hdiff_eq:(diffSymDual L φ (b+1) i₀ rSym).1 ⟨f,hi_succ⟩= ((symValEquiv L E V (b+1) (i₀+1) L).symm (Φ.comp (diffSym L φ (b+1) i₀))).1 ⟨f,hi_succ⟩:=by
         rw [hcomp];rfl
       rw [hdiff_eq]
       change (qg L θ b j hrg' (by omega)
         (ψ ⟨i₀,hi0⟩ (diffSym L φ (b+1) i₀ (reynoldsT L E V (b+1) (i₀+1) (Pi.single ⟨f,hi_succ⟩ (1:L)))))).1.1 ⟨f',rfl⟩=_
       have hgen:∀(k₁ k₂ k₃:ℕ) (hk1:k₁=k₃) (hk2:k₂=k₃+1)
           (f₁:TIdx E V (b+1) (k₁+1)) (f₂:TIdx E V (b+1) k₂) (hf:f₁.1=f₂.1)
           (h1:k₁< b+2) (h3:k₃< b+2)
           (hrg1:-((b+1:ℕ):ℤ)≤ q-(k₁:ℤ)∧q-(k₁:ℤ)≤ 0)
           (hrg3:-((b+1:ℕ):ℤ)≤ q-(k₃:ℤ)∧q-(k₃:ℤ)≤ 0)
           (heq1:(-(q-(k₁:ℤ))).toNat=j) (heq3:(-(q-(k₃:ℤ))).toNat=j), (qg L θ b j hrg1 heq1
             (ψ ⟨k₁,h1⟩ (diffSym L φ (b+1) k₁ (reynoldsT L E V (b+1) (k₁+1) (Pi.single f₁ (1:L)))))).1.1 ⟨f',rfl⟩= (qg L θ b j hrg3 heq3
             (ψ ⟨k₃,h3⟩ (diffSym L φ (b+1) k₃ (qj L hk2 (reynoldsT L E V (b+1) k₂ (Pi.single f₂ (1:L))))))).1.1 ⟨f',rfl⟩:=by
         intro k₁ k₂ k₃ hk1 hk2
         subst hk1;subst hk2
         intro f₁ f₂ hf _ _ _ _ _ _
         have hfeq:f₁=f₂:=Subtype.ext hf;subst hfeq
         rfl
       exact hgen i₀ i (i-1) (by omega) (by omega) ⟨f,hi_succ⟩ ⟨f,rfl⟩ rfl hi0 (by omega) hrg' (by omega) (by omega) (by omega)
     · rw [dif_neg (by omega),dif_neg h]
   · have hrow0:(fun h=>homModToMat ψ f' h)=0:=funext fun h=>by
       have hle:(leftPos h).card≤ b+1:=by
         have:=card_le_univ (leftPos h);rwa [Fintype.card_fin] at this
       simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply];rw [dif_neg (by omega)];rfl
     rw [hrow0,map_zero,Pi.zero_apply]
     split_ifs with h hi0
     · omega
     · rfl
     · rfl
 --Combine`hT1`and`hT2`and compare with`homModToMat (qn ...) f' f`:
 rw [hT1,hT2]
 by_cases h:(j:ℤ)=(i:ℤ)-(q+1)
 · rw [dif_pos h,dif_pos h]
   have hrg:-((b+1:ℕ):ℤ)≤(q+1)-(i:ℤ)∧(q+1)-(i:ℤ)≤ 0:=by omega
   rw [qC (qn L φ θ hθφ b q ψ) ⟨f,rfl⟩ ⟨f',rfl⟩ hi h hrg]
   change _-_=(qg L θ b j hrg (by omega)
     (qm L (by omega:(q-(i:ℤ))+1=(q+1)-(i:ℤ)) (KDiff L φ θ hθφ b (q-(i:ℤ)) (ψ ⟨i,hi⟩ u_f))- qw L q•(if hi0:0< i then (qm L (by omega:q-((i-1:ℕ):ℤ)=(q+1)-(i:ℤ))).toLinearMap.comp
          ((ψ ⟨i-1,by omega⟩).comp
            ((diffSym L φ (b+1) (i-1)).comp (qj L (by omega:i=(i-1)+1)).toLinearMap))
      else 0) u_f)).1.1 ⟨f',rfl⟩
   rw [map_sub,map_smul,qF L θ b j (by omega) (by omega) hrg (by omega) (by omega)]
   change _-qw L q*_=_-qw L q*_
   congr 2
   by_cases hi0:0< i
   · rw [dif_pos hi0,dif_pos hi0]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
     rw [qF L θ b j (by omega) (by omega) hrg (by omega) (by omega)]
   · rw [dif_neg hi0,dif_neg hi0,LinearMap.zero_apply,map_zero];rfl
 · rw [dif_neg h,dif_neg h,mul_zero,sub_zero]
   simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply];rw [dif_neg h]

end HomMatBridge


section PhiSSplitLeaf

def qQ {L E V:Type} [CommRing L] {b i:ℕ}:
   ((Fin (b+1)→ E⊕V)→ L)→ₗ[L] TMod L E V (b+1) i where
 toFun u f:=u f.1
 map_add' _ _:=rfl
 map_smul' _ _:=rfl

lemma reynoldsT_restrict_symToVec {L E V:Type} [CommRing L] [Algebra ℂ L]
   {b i:ℕ} (u:SymMod L E V (b+1) i):
   reynoldsT L E V (b+1) i (qQ (qf u))=u:=by
 have h:qQ (qf u)=u.1:=by
   funext f;dsimp [qQ,qf];rw [dif_pos f.2]
 rw [h,reynoldsT_incl]

lemma permT_mapRing_hom {L₁ L₂:Type*} [CommRing L₁] [CommRing L₂] (σ:L₁→+*L₂)
   {E V:Type} {r i:ℕ} (τ:Perm (Fin r)) (u:TMod L₁ E V r i) (f:TIdx E V r i):
   permT L₂ τ (fun g=>σ (u g)) f=σ (permT L₁ τ u f):=by
 dsimp [permT];rw [map_mul];congr 1
 rcases Int.units_eq_one_or (qc τ⁻¹ (leftPos f.1) f.2) with h| h
 · rw [h,qN,qN,map_one]
 · rw [h,qO,qO,map_neg,map_one]

lemma reynoldsT_mapAlg {L₁ L₂:Type*} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
   (σ:L₁→ₐ[ℂ] L₂) {E V:Type} {r i:ℕ} (u:TMod L₁ E V r i) (f:TIdx E V r i):
   (reynoldsT L₂ E V r i (fun g=>σ (u g))).1 f=σ ((reynoldsT L₁ E V r i u).1 f):=by
 change (algebraMap ℂ L₂ ((Nat.factorial r:ℂ)⁻¹)•∑τ:Perm (Fin r),permT L₂ τ (fun g=>σ (u g))) f= σ ((algebraMap ℂ L₁ ((Nat.factorial r:ℂ)⁻¹)•∑τ:Perm (Fin r),permT L₁ τ u) f)
 simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,map_mul,map_sum,AlgHom.commutes]
 congr 1;refine sum_congr rfl fun τ _=>permT_mapRing_hom σ.toRingHom τ u f

lemma Bcoeff_mapRing {L₁ L₂:Type*} [CommRing L₁] [CommRing L₂] (σ:L₁→+*L₂)
   {E V:Type} [DecidableEq E] [DecidableEq V] (θ:V→ L₁) (x y z:E⊕V):
   σ (Bcoeff L₁ θ x y z)=Bcoeff L₂ (fun v=>σ (θ v)) x y z:=by
 cases x<;>cases y<;>cases z<;>simp only [Bcoeff]
 all_goals first| exact map_zero σ| (split_ifs<;>simp)

lemma pairT_mapRing {L₁ L₂:Type*} [CommRing L₁] [CommRing L₂] (σ:L₁→+*L₂)
   {E V:Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L₁) (r j i:ℕ) (u:TMod L₁ E V r j) (v:TMod L₁ E V r i)
   (h:TIdx E V r (i+j)):
   σ (pairT L₁ θ r j i u v h)=pairT L₂ (fun w=>σ (θ w)) r j i (fun f=>σ (u f)) (fun g=>σ (v g)) h:=by
 dsimp only [pairT]
 rw [map_sum];refine sum_congr rfl fun f _=>?_
 rw [map_sum];refine sum_congr rfl fun g _=>?_
 simp only [map_mul,map_prod,qi,map_pow,map_neg,map_one,Bcoeff_mapRing]

lemma kObjEquiv_castHomMod_val {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b j:ℕ} {q₁ q₂:ℤ} (hq:q₁=q₂) (i:Fin (b+2))
   (hrg₁:-((b+1:ℕ):ℤ)≤ q₁-(i.1:ℤ)∧q₁-(i.1:ℤ)≤ 0)
   (hrg₂:-((b+1:ℕ):ℤ)≤ q₂-(i.1:ℤ)∧q₂-(i.1:ℤ)≤ 0)
   (hk₁:(-(q₁-(i.1:ℤ))).toNat=j) (hk₂:(-(q₂-(i.1:ℤ))).toNat=j)
   (ψ:HomMod L E V θ b q₁) (u:SymMod L E V (b+1) i.1):
   qg L θ b j hrg₂ hk₂ (qx L hq ψ i u)=qg L θ b j hrg₁ hk₁ (ψ i u):=by
 subst hq;rfl

lemma zs {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   {θ:V→ L} {b:ℕ} {q₁ q₂:ℤ} (hq:q₁=q₂) (ψ:HomMod L E V θ b q₁):
   homModToMat (qx L hq ψ)=homModToMat ψ:=by
 subst hq;rfl

noncomputable def phiS_mat {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (b:ℕ) (q:ℤ):
   ((Fin (b+1)→ E⊕V)→ L)→ₗ[L] Matrix (Fin (b+1)→ E⊕V) (Fin (b+1)→ E⊕V) L:=
 if h:-((b+1:ℕ):ℤ)≤ q∧q≤ 0 then homModToMat.comp
     ((qx L (by omega:-((-q).toNat:ℤ)=q)).toLinearMap.comp
       ((qs L θ b (-q).toNat (by omega)).comp
         ((reynoldsT L E V (b+1) (-q).toNat).comp qQ)))
 else 0

lemma zw {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (b j:ℕ) (hj:j≤ b+1) (q:ℤ) (hq:-(j:ℤ)=q)
   (u:SymMod L E V (b+1) j):
   phiS_mat θ b q (qf u)=homModToMat (qx L hq (qs L θ b j hj u)):=by
 have hrg:-((b+1:ℕ):ℤ)≤ q∧q≤ 0:=by omega
 dsimp only [phiS_mat];rw [dif_pos hrg]
 simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
 rw [zs,zs]
 have hgen:∀(j₁ j₂:ℕ) (hj12:j₁=j₂) (h1:j₁≤ b+1) (h2:j₂≤ b+1)
     (w:SymMod L E V (b+1) j₂), homModToMat (qs L θ b j₁ h1 (reynoldsT L E V (b+1) j₁ (qQ (qf w))))= homModToMat (qs L θ b j₂ h2 w):=by
   intro j₁ j₂ hj12;subst hj12;intro _ _ w
   rw [reynoldsT_restrict_symToVec]
 exact hgen (-q).toNat j (by omega) (by omega) hj u

lemma zC {L E V:Type} [CommRing L] [Algebra ℂ L]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (θ:V→ L) (b:ℕ) (q:ℤ) (u:(Fin (b+1)→ E⊕V)→ L) (f' g:Fin (b+1)→ E⊕V):
   phiS_mat θ b q u f' g= if h:-((b+1:ℕ):ℤ)≤ q∧q≤ 0∧((leftPos f').card:ℤ)=((leftPos g).card:ℤ)-q then let j:ℕ:=(-q).toNat
       let i:ℕ:=(leftPos g).card
       pairT L θ (b+1) j i
         (reynoldsT L E V (b+1) j (qQ u)).1
         (reynoldsT L E V (b+1) i (Pi.single ⟨g,rfl⟩ (1:L))).1
         ⟨f',by omega⟩
     else 0:=by
 by_cases hrg:-((b+1:ℕ):ℤ)≤ q∧q≤ 0
 · dsimp only [phiS_mat];rw [dif_pos hrg]
   simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
   rw [zs]
   by_cases hdeg:((leftPos f').card:ℤ)=((leftPos g).card:ℤ)-q
   · rw [dif_pos ⟨hrg.1,hrg.2,hdeg⟩]
     let j:ℕ:=(-q).toNat
     let i:ℕ:=(leftPos g).card
     have hi:i< b+2:=by
       have:=card_le_univ (leftPos g);rw [Fintype.card_fin] at this;omega
     have hcard':(leftPos f').card=i+j:=by omega
     have hij:i+j≤ b+1:=by
       have:=card_le_univ (leftPos f');rw [Fintype.card_fin] at this;omega
     have hrgK:-((b+1:ℕ):ℤ)≤-(j:ℤ)-(i:ℤ)∧-(j:ℤ)-(i:ℤ)≤ 0:=by omega
     rw [qC _ ⟨g,rfl⟩ ⟨f',hcard'⟩ hi (by omega) hrgK]
     simp only [qs,LinearMap.coe_mk,AddHom.coe_mk]
     rw [dif_pos (by omega:(leftPos g).card+(-q).toNat≤ b+1)]
     simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.coe_mk,AddHom.coe_mk]
     rw [qG L θ b (i+j) (i+j) hrgK (by omega) (by omega)]
     rfl
   · rw [dif_neg (fun h=>hdeg h.2.2)]
     simp only [homModToMat,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
     rw [dif_neg (by omega)]
 · dsimp only [phiS_mat];rw [dif_neg hrg,dif_neg (fun h=>hrg ⟨h.1,h.2.1⟩)];rfl

lemma phiS_mat_single_map {L₁ L₂ E V:Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (σ:L₁→ₐ[ℂ] L₂) (θ:V→ L₁) (b:ℕ) (q:ℤ) (f:Fin (b+1)→ E⊕V):
   (phiS_mat θ b q (Pi.single f (1:L₁))).map σ= phiS_mat (fun v=>σ (θ v)) b q (Pi.single f (1:L₂)):=by
 refine Matrix.ext fun f' g=>?_
 rw [Matrix.map_apply,zC,zC]
 split_ifs with h
 · dsimp only
   change σ.toRingHom (pairT L₁ θ (b+1) _ _ _ _ _)=_
   rw [pairT_mapRing σ.toRingHom]
   congr 1
   · funext h₁;change σ _=_;rw [←reynoldsT_mapAlg σ]
     refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b+1) (-q).toNat) ?_)) h₁
     funext x;dsimp [qQ]
     by_cases hx:x.1=f
     · subst hx;simp
     · simp [Pi.single_eq_of_ne hx]
   · funext h₁;change σ _=_;rw [←reynoldsT_mapAlg σ]
     refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b+1) (leftPos g).card) ?_)) h₁
     funext x
     by_cases hx:x=⟨g,rfl⟩
     · subst hx;simp
     · simp [Pi.single_eq_of_ne hx]
 · exact map_zero σ

lemma phiS_mat_sum_single {L₁ L₂ E V:Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
   (σ:L₁→ₐ[ℂ] L₂) (θ:V→ L₁) (b:ℕ) (q:ℤ) (u:(Fin (b+1)→ E⊕V)→ L₂):
   (∑f,u f•(phiS_mat θ b q (Pi.single f (1:L₁))).map σ)=phiS_mat (fun v=>σ (θ v)) b q u:=by
 have hu:u=∑f,u f•Pi.single f (1:L₂):=by
   funext g;rw [Finset.sum_apply,sum_eq_single g]
   · simp
   · intro f _ hne;simp [Pi.single_eq_of_ne (Ne.symm hne)]
   · intro h;exact absurd (mem_univ g) h
 conv_rhs=>rw [hu,map_sum]
 refine sum_congr rfl fun f _=>?_
 rw [map_smul,phiS_mat_single_map]

lemma zv {m:ℕ} {E V:Type} {r i:ℕ}
   (u:TMod (MvPolynomial (Fin (m+1)) ℂ) E V r i)
   (hu:∀f,(u f).IsHomogeneous 0) (g:TIdx E V r i):
   ((reynoldsT (MvPolynomial (Fin (m+1)) ℂ) E V r i u).1 g).IsHomogeneous 0:=by
 have hval:(reynoldsT (MvPolynomial (Fin (m+1)) ℂ) E V r i u).1 g= C ((Nat.factorial r:ℂ)⁻¹)* ∑τ:Perm (Fin r),permT (MvPolynomial (Fin (m+1)) ℂ) τ u g:=by
   simp only [reynoldsT,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,Finset.sum_apply, smul_eq_mul,algebraMap_eq]
 rw [hval,show (0:ℕ)=0+0 from rfl]
 refine (isHomogeneous_C _ _).mul (IsHomogeneous.sum _ _ _ fun τ _=>?_)
 dsimp only [permT,LinearMap.coe_mk,AddHom.coe_mk]
 rcases Int.units_eq_one_or (qc τ⁻¹ (leftPos g.1) g.2) with h| h
 · rw [h,qN,one_mul];exact hu _
 · rw [h,qO,neg_one_mul];exact (hu _).neg

lemma isHomogeneous_Bcoeff_cStd (a m:ℕ) (x y z:EIdx a m⊕VIdx a m):
   (Bcoeff (MvPolynomial (Fin (m+1)) ℂ) (cStd a m) x y z).IsHomogeneous a:=by
 have hc:∀v:VIdx a m,(cStd a m v).IsHomogeneous a:=
   fun v=>zy.mpr (cStd_mem_Homog a m v)
 cases x<;>cases y<;>cases z<;>simp only [Bcoeff]
 all_goals try exact isHomogeneous_zero _ _ _
 all_goals try (split_ifs<;>first| exact hc _| exact (hc _).neg| exact isHomogeneous_zero _ _ _)
 rename_i v₁ v₂ v₃
 have hA:(if v₃=v₂ then cStd a m v₁ else 0).IsHomogeneous a:=by
   split_ifs;exact hc _;exact isHomogeneous_zero _ _ _
 have hB:(if v₃=v₁ then cStd a m v₂ else 0).IsHomogeneous a:=by
   split_ifs;exact hc _;exact isHomogeneous_zero _ _ _
 exact hB.sub hA

lemma phiS_mat_cStd_isHomogeneous (a b:ℕ) (p:ℤ)
   (f f' g:Fin (b+1)→ EIdx a (b+2)⊕VIdx a (b+2)):
   (phiS_mat (cStd a (b+2)) b p (Pi.single f 1) f' g).IsHomogeneous ((b+1)*a):=by
 let R:=MvPolynomial (Fin ((b+2)+1)) ℂ
 rw [zC]
 split_ifs with h
 · dsimp only [pairT]
   refine IsHomogeneous.sum _ _ _ fun f₁ _=>
     IsHomogeneous.sum _ _ _ fun g₁ _=>?_
   have h1:(qi R f₁.1 g₁.1).IsHomogeneous 0:=by
     dsimp only [qi]
     rcases Nat.even_or_odd (qo f₁.1 g₁.1) with hev| hodd
     · rw [hev.neg_one_pow];exact isHomogeneous_one _ _
     · rw [hodd.neg_one_pow];exact (isHomogeneous_one _ _).neg
   have hprod:(∏t:Fin (b+1),Bcoeff R (cStd a (b+2)) (f₁.1 t) (g₁.1 t) (f' t)).IsHomogeneous ((b+1)*a):=by
     have:=IsHomogeneous.prod (univ:Finset (Fin (b+1)))
       (fun t=>Bcoeff R (cStd a (b+2)) (f₁.1 t) (g₁.1 t) (f' t)) (fun _=>a)
       (fun t _=>isHomogeneous_Bcoeff_cStd a (b+2) _ _ _)
     simpa [sum_const,card_univ,Fintype.card_fin] using this
   have hu:((reynoldsT R (EIdx a (b+2)) (VIdx a (b+2)) (b+1) (-p).toNat
       (qQ (Pi.single f (1:R)))).1 f₁).IsHomogeneous 0:=
     zv _ (fun x=>by
       dsimp [qQ];by_cases hx:x.1=f
       · subst hx;simp [isHomogeneous_one]
       · simp [Pi.single_eq_of_ne hx,isHomogeneous_zero]) f₁
   have hv:((reynoldsT R (EIdx a (b+2)) (VIdx a (b+2)) (b+1) (leftPos g).card
       (Pi.single ⟨g,rfl⟩ (1:R))).1 g₁).IsHomogeneous 0:=
     zv _ (fun x=>by
       by_cases hx:x=⟨g,rfl⟩
       · subst hx;simp [isHomogeneous_one]
       · simp [Pi.single_eq_of_ne hx,isHomogeneous_zero]) g₁
   have hm1:=h1.mul hprod
   have hm2:=hm1.mul hu
   have hm3:=hm2.mul hv
   simpa using hm3
 · exact isHomogeneous_zero _ _ _

lemma Wmat_eq_M_entry_H4 (a b:ℕ) (e:EIdx a (b+2)) (v:VIdx a (b+2)):
   let m:=b+2;let K:=m*a;let R:=MvPolynomial (Fin (m+1)) ℂ
   Wmat a m e v= let q:=e.1+1-v.1
     if h:v.1≤ e.1+1∧q≤ m then (((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R))
     else 0:=by
 intro m K R
 dsimp [Wmat]
 split_ifs with h
 · rw [←C_mul']
   congr 1
   rw [Nat.cast_sub h.1]
   simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast, map_sub,map_mul,map_add,map_one,map_natCast,m,K]
   push_cast;ring
 · rfl

lemma Mmat_mapRing_H4 {L₁ L₂ E V:Type} [CommRing L₁] [CommRing L₂]
   [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {b:ℕ}
   (σ:L₁→+*L₂) (φ:V→ E→ L₁):
   (Mmat (b:=b) φ).map σ=Mmat (b:=b) (fun v e=>σ (φ v e)):=by
 refine Matrix.ext fun f f'=>?_
 rw [Matrix.map_apply]
 dsimp only [Mmat];rw [map_sum]
 refine sum_congr rfl fun t _=>?_
 cases f t<;>cases f' t<;>try exact map_zero σ
 dsimp only
 split_ifs
 · simp [map_mul,map_pow,map_neg,map_one]
 · exact map_zero σ

end PhiSSplitLeaf


end H4Bridge

end MO181518

open Finset Matrix in
theorem mo_181518_R1_H2_R1_H4_R1_H1_case2Proof:OMA.R_mo_181518_R1_H2_R1_H4_R1_H1_R1.H2:=by
 intro a b ha
 dsimp only
 let m:=b+2
 let K:=m*a
 let R:=MvPolynomial (Fin (m+1)) ℂ
 let E:=Fin (K+b+1)
 let V:=Fin (K+1)
 let I:=Fin (b+1)→ E⊕V
 let φR:V→ E→ R:=fun v e=>MO181518.Wmat a m e v
 let cR:V→ R:=MO181518.cStd a m
 have hθφR:∀e:E,∑v:V,cR v*φR v e=0:=fun e=>by
   have h:=MO181518.Wmat_mul_cStd a m e
   calc∑v:V,cR v*φR v e=∑v:V,φR v e*cR v:=sum_congr rfl fun v _=>mul_comm _ _
     _=0:=h
 have hW_eq:(fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
     if h:v.1≤ e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0)= of φR:=by
   refine Matrix.ext fun v e=>(MO181518.Wmat_eq_M_entry_H4 a b e v).symm
 have hM_eq:(fun f f':I=>∑t:Fin (b+1),match f t,f' t with
     | .inr v,.inl e=>if f'=Function.update f t (.inl e) then (-1:R)^#{s:Fin (b+1)| s< t∧(f s).isLeft}* (let q:=e.1+1-v.1
            if h:v.1≤ e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0) else 0
     | _,_=>0)=MO181518.Mmat (b:=b) φR:=by
   refine Matrix.ext fun f f'=>sum_congr rfl fun t _=>?_
   cases f t with
   | inl _=>cases f' t<;>rfl
   | inr v=>
     cases f' t with
     | inr _=>rfl
     | inl e=>
       dsimp only
       by_cases hupd:f'=Function.update f t (.inl e)
       · rw [if_pos hupd,if_pos hupd,←MO181518.Wmat_eq_M_entry_H4 a b e v]
       · rw [if_neg hupd,if_neg hupd]
 refine ⟨MO181518.phiS_mat cR b,MO181518.phiS_mat_cStd_isHomogeneous a b,?_,?_⟩
 · --Chain-map property over`R`:
   intro p u hu
   by_cases hrg:-(b+1:ℤ)≤ p∧p≤ 0
   · rw [if_pos hrg] at hu
     obtain ⟨u₀,rfl⟩:=(MO181518.vec_mem_SL_iff u).mp hu
     let j:ℕ:=(-p).toNat
     have hj:j≤ b+1:=by omega
     have hΦu:=MO181518.zw cR b j hj p (by omega) u₀
     refine ⟨?_,?_⟩
     · rw [hΦu]
       exact MO181518.qY _
     · change _*MO181518.phiS_mat cR b p (MO181518.qf u₀)-_=_
       have hch_congr:∀(M₁:Matrix I I R),M₁=MO181518.Mmat (b:=b) φR→ (M₁*MO181518.phiS_mat cR b p (MO181518.qf u₀)- (-1:R)^p.natAbs•(MO181518.phiS_mat cR b p (MO181518.qf u₀)*M₁)= MO181518.phiS_mat cR b (p+1) (M₁*ᵥ MO181518.qf u₀)):=by
         intro M₁ hM₁;subst hM₁
         rw [hΦu,MO181518.zm φR cR hθφR p]
         by_cases hj0:j=0
         · have hp0:p=0:=by omega
           subst hp0
           have h0:=MO181518.HomModDiff_phiS_Mod_zero R φR cR hθφR b u₀
           have heq0:MO181518.qx R (by omega:-(((-(0:ℤ)).toNat:ℕ):ℤ)=0)
               (MO181518.qs R cR b (-(0:ℤ)).toNat hj u₀)= MO181518.qs R cR b 0 (Nat.zero_le _) u₀:=rfl
           rw [heq0,h0,map_zero]
           dsimp only [MO181518.phiS_mat];rw [dif_neg (by omega)];rfl
         · obtain ⟨j',hj'⟩:=Nat.exists_eq_succ_of_ne_zero hj0
           have hgen:∀(k:ℕ) (hk:k=j'+1) (hk_le:k≤ b+1) (w:MO181518.SymMod R E V (b+1) k)
               (hq:-(k:ℤ)=p), MO181518.homModToMat (MO181518.qn R φR cR hθφR b p
                 (MO181518.qx R hq (MO181518.qs R cR b k hk_le w)))= MO181518.phiS_mat cR b (p+1) (MO181518.Mmat (b:=b) φR*ᵥ MO181518.qf w):=by
             intro k hk hk_le w hq;subst hk;subst hq
             have hcm:=MO181518.HomModDiff_phiS_Mod R φR cR hθφR b j' hk_le w
             change MO181518.homModToMat (MO181518.qn R φR cR hθφR b (-((j'+1:ℕ):ℤ))
               (MO181518.qs R cR b (j'+1) hk_le w))=_
             rw [hcm]
             have hmul:MO181518.Mmat (b:=b) φR*ᵥ MO181518.qf w= MO181518.qf (MO181518.diffSym R φR (b+1) j' w):=
               MO181518.qU φR w
             rw [hmul,MO181518.zw cR b j' (by omega) (-((j'+1:ℕ):ℤ)+1) (by omega)]
             congr 1
           exact hgen j hj' hj u₀ (by omega)
       exact hch_congr _ hM_eq
   · rw [if_neg hrg,Set.mem_singleton_iff] at hu;subst hu
     refine ⟨?_,?_⟩
     · rw [map_zero]
       exact ⟨fun _ _ _=>rfl,fun _ _ _=>by split_ifs<;>simp,fun _ _ _=>by split_ifs<;>simp,fun _ _=>by simp⟩
     · have h0:∀(M₁:Matrix I I R),M₁*(MO181518.phiS_mat cR b p 0)- (-1:R)^p.natAbs•((MO181518.phiS_mat cR b p 0)*M₁)= MO181518.phiS_mat cR b (p+1) (M₁*ᵥ 0):=fun M₁=>by
         simp only [map_zero,Matrix.mul_zero,Matrix.zero_mul,smul_zero,sub_zero,mulVec_zero]
       exact h0 _
 · --Split-local quasi-isomorphism over ANY`ℂ`-algebra`L`:
   intro L _ _ σ pE iE iV H hp1 hp2 hp3 hp4 hp5 hp6
   let φL:V→ E→ L:=fun v e=>σ (φR v e)
   let cL:V→ L:=fun v=>σ (cR v)
   have hθφL:∀e:E,∑v:V,cL v*φL v e=0:=fun e=>by
     have:=congrArg σ (hθφR e);simpa [φL,cL,map_sum,map_mul] using this
   have hWL_eq:Matrix.map (fun (v:Fin (K+1)) (e:Fin (K+b+1))=>let q:=e.1+1-v.1
       if h:v.1≤ e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0) σ= of φL:=by
     rw [hW_eq];refine Matrix.ext fun v e=>by rw [Matrix.map_apply];rfl
   have hML_eq:Matrix.map (fun f f':I=>∑t:Fin (b+1),match f t,f' t with
       | .inr v,.inl e=>if f'=Function.update f t (.inl e) then (-1:R)^#{s:Fin (b+1)| s< t∧(f s).isLeft}* (let q:=e.1+1-v.1
              if h:v.1≤ e.1+1∧q≤ m then ((m*v.1:R)-K*q)*(X ⟨q,by omega⟩:R) else 0) else 0
       | _,_=>0) σ=MO181518.Mmat (b:=b) φL:=by
     rw [hM_eq];exact MO181518.Mmat_mapRing_H4 σ.toRingHom φR
   let S:MO181518.qp L E V (Fin (b+1)) Unit (of φL):=
     {pE:=pE,iE:=iE,pV:=fun _=>cL,iV:=iV,H:=H
      hp:=by rwa [hWL_eq] at hp1
      hi:=by rwa [hWL_eq] at hp2
      hpiE:=hp3,hpiV:=hp4
      hHE:=by rwa [hWL_eq] at hp5
      hHV:=by rwa [hWL_eq] at hp6}
   have hQis_congr:∀(N:Matrix I I L),N=MO181518.Mmat (b:=b) φL→ (∀p≤-2, (∀u∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-(p+1)).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘Equiv.swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), ∀β∈{α:Matrix I I L| MO181518.IsHomL cL p α}, N*ᵥ u=0→ MO181518.phiS_mat cL b (p+1) u=N*β-(-1:L)^p.natAbs•(β*N)→ ∃w∈(if-(b+1:ℤ)≤ p∧p≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-p).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘Equiv.swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), u=N*ᵥ w)∧ (∀γ∈{α:Matrix I I L| MO181518.IsHomL cL (p+1) α}, N*γ-(-1:L)^(p+1).natAbs•(γ*N)=0→ ∃u∈(if-(b+1:ℤ)≤ p+1∧p+1≤ 0 then {u:I→ L| (∀f,#{t| (f t).isLeft}≠(-(p+1)).toNat→ u f=0)∧ ∀f (s:Fin b),u (f∘Equiv.swap s.castSucc s.succ)=if (f s.castSucc).isLeft∧(f s.succ).isLeft then-u f else u f} else {0}), ∃β∈{α:Matrix I I L| MO181518.IsHomL cL p α}, N*ᵥ u=0∧γ=MO181518.phiS_mat cL b (p+1) u+(N*β-(-1:L)^p.natAbs•(β*N)))):=by
     intro N hN;subst hN
     intro p hp
     by_cases hrg1:-(b+1:ℤ)≤ p+1
     · let j':ℕ:=(-(p+1)).toNat-1
       have hp_eq:p+1=-((j'+1:ℕ):ℤ):=by omega
       have hj:j'+1≤ b+1:=by omega
       have hqis:=MO181518.phiS_split_qis L S cL hθφL (fun _=>rfl) p j' hp_eq hj
       constructor
       · intro u hu β hβ hMu hΦu
         rw [if_pos (by omega:-(b+1:ℤ)≤ p+1∧p+1≤ 0)] at hu
         obtain ⟨u₀,rfl⟩:=(MO181518.vec_mem_SL_iff u).mp hu
         let u₁:MO181518.SymMod L E V (b+1) (j'+1):=MO181518.qj L (by omega) u₀
         have hu_eq:MO181518.qf u₀=MO181518.qf u₁:=by
           have hgen:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁), MO181518.qf z=MO181518.qf (MO181518.qj L hk z):=by
             intro k₁ k₂ hk;subst hk;intro z;rfl
           exact hgen _ _ (by omega) u₀
         rw [hu_eq] at hMu hΦu⊢
         have hdu:MO181518.diffSym L φL (b+1) j' u₁=0:=
           MO181518.zp (by rw [←MO181518.qU φL u₁,map_zero];exact hMu)
         let β₀:=MO181518.matToHomMod β hβ
         have hβ_eq:MO181518.homModToMat β₀=β:=MO181518.zl β hβ
         have hΦ_eq:MO181518.qx L hp_eq.symm (MO181518.qs L cL b (j'+1) hj u₁)= MO181518.qn L φL cL hθφL b p β₀:=by
           rw [←MO181518.qH (MO181518.qx L hp_eq.symm (MO181518.qs L cL b (j'+1) hj u₁)), ←MO181518.qH (MO181518.qn L φL cL hθφL b p β₀)]
           have hmat:MO181518.homModToMat (MO181518.qx L hp_eq.symm (MO181518.qs L cL b (j'+1) hj u₁))= MO181518.homModToMat (MO181518.qn L φL cL hθφL b p β₀):=by
             rw [←MO181518.zw cL b (j'+1) hj (p+1) hp_eq.symm u₁, ←MO181518.zm φL cL hθφL p β₀,hβ_eq]
             exact hΦu
           congr 1
         obtain ⟨w₁,hw₁⟩:=hqis.2 u₁ β₀ hdu hΦ_eq
         by_cases hrg0:-(b+1:ℤ)≤ p∧p≤ 0
         · rw [if_pos hrg0]
           have hcard0:j'+2=(-p).toNat:=by omega
           let w₀:MO181518.SymMod L E V (b+1) (-p).toNat:=MO181518.qj L hcard0 w₁
           refine ⟨MO181518.qf w₀,MO181518.zg w₀,?_⟩
           have hw_eq:MO181518.qf w₀=MO181518.qf w₁:=by
             have hgen:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁), MO181518.qf (MO181518.qj L hk z)=MO181518.qf z:=by
               intro k₁ k₂ hk;subst hk;intro z;rfl
             exact hgen _ _ hcard0 w₁
           rw [hw_eq,←hw₁]
           exact (MO181518.qU φL w₁).symm
         · rw [if_neg hrg0]
           have hw1_0:w₁=0:=by
             apply Subtype.ext;funext f
             have hle:(MO181518.leftPos f.1).card≤ Fintype.card (Fin (b+1)):=card_le_univ _
             rw [Fintype.card_fin,f.2] at hle;omega
           rw [hw1_0,map_zero] at hw₁
           refine ⟨0,rfl,?_⟩
           rw [←hw₁,map_zero,mulVec_zero]
       · intro γ hγ hdγ
         let γ₀:=MO181518.matToHomMod γ hγ
         have hγ_eq:MO181518.homModToMat γ₀=γ:=MO181518.zl γ hγ
         have hdγ₀:MO181518.qn L φL cL hθφL b (p+1) γ₀=0:=by
           have h1:MO181518.homModToMat (MO181518.qn L φL cL hθφL b (p+1) γ₀)= MO181518.homModToMat (0:MO181518.HomMod L E V cL b (p+1+1)):=by
             rw [←MO181518.zm φL cL hθφL (p+1) γ₀,hγ_eq,map_zero];exact hdγ
           rw [←MO181518.qH (MO181518.qn L φL cL hθφL b (p+1) γ₀), ←MO181518.qH (0:MO181518.HomMod L E V cL b (p+1+1))]
           congr 1
         obtain ⟨u₁,β₀,hdu₁,hγ_dec⟩:=hqis.1 γ₀ hdγ₀
         have hcard1:j'+1=(-(p+1)).toNat:=by omega
         let u₀:MO181518.SymMod L E V (b+1) (-(p+1)).toNat:=MO181518.qj L hcard1 u₁
         have hu_eq:MO181518.qf u₀=MO181518.qf u₁:=by
           have hgen:∀(k₁ k₂:ℕ) (hk:k₁=k₂) (z:MO181518.SymMod L E V (b+1) k₁), MO181518.qf (MO181518.qj L hk z)=MO181518.qf z:=by
             intro k₁ k₂ hk;subst hk;intro z;rfl
           exact hgen _ _ hcard1 u₁
         refine ⟨MO181518.qf u₀,?_,MO181518.homModToMat β₀,MO181518.qY β₀,?_,?_⟩
         · rw [if_pos (by omega:-(b+1:ℤ)≤ p+1∧p+1≤ 0)]
           exact MO181518.zg u₀
         · rw [hu_eq]
           change (MO181518.Mmat (b:=b) φL).mulVecLin (MO181518.qf u₁)=0
           rw [MO181518.qU,hdu₁,map_zero]
         · simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at hγ_dec
           rw [hu_eq,MO181518.zw cL b (j'+1) hj (p+1) hp_eq.symm u₁, MO181518.zm φL cL hθφL p β₀,←map_add,hγ_dec,hγ_eq]
     · --Below`-(b+1)`:`SL L (p+1)={0}`and`zJ`!
       have hex:=MO181518.zJ L S cL hθφL (fun _=>rfl) p (by omega)
       constructor
       · intro u hu β hβ hMu hΦu
         rw [if_neg (by omega:¬(-(b+1:ℤ)≤ p+1∧p+1≤ 0)),Set.mem_singleton_iff] at hu
         rw [if_neg (by omega:¬(-(b+1:ℤ)≤ p∧p≤ 0))]
         exact ⟨0,rfl,by rw [hu,mulVec_zero]⟩
       · intro γ hγ hdγ
         let γ₀:=MO181518.matToHomMod γ hγ
         have hγ_eq:MO181518.homModToMat γ₀=γ:=MO181518.zl γ hγ
         have hdγ₀:MO181518.qn L φL cL hθφL b (p+1) γ₀=0:=by
           have h1:MO181518.homModToMat (MO181518.qn L φL cL hθφL b (p+1) γ₀)= MO181518.homModToMat (0:MO181518.HomMod L E V cL b (p+1+1)):=by
             rw [←MO181518.zm φL cL hθφL (p+1) γ₀,hγ_eq,map_zero];exact hdγ
           rw [←MO181518.qH (MO181518.qn L φL cL hθφL b (p+1) γ₀), ←MO181518.qH (0:MO181518.HomMod L E V cL b (p+1+1))]
           congr 1
         obtain ⟨_,β₀,_,hγ_dec⟩:=hex.1 γ₀ hdγ₀
         rw [LinearMap.zero_apply,zero_add] at hγ_dec
         refine ⟨0,by rw [if_neg (by omega)];rfl,MO181518.homModToMat β₀,MO181518.qY β₀, by simp,?_⟩
         rw [map_zero,zero_add,MO181518.zm φL cL hθφL p β₀,hγ_dec,hγ_eq]
   intro p hp
   have hq:=hQis_congr _ hML_eq p hp
   refine ⟨fun u hu β hβ hMu hΦu=>hq.1 u hu β hβ hMu ?_,fun γ hγ hdγ=>?_⟩
   · rw [←MO181518.phiS_mat_sum_single σ cR b (p+1) u];exact hΦu
   · obtain ⟨u,hu,β,hβ,hMu,hγ_eq⟩:=hq.2 γ hγ hdγ
     refine ⟨u,hu,β,hβ,hMu,?_⟩
     rw [MO181518.phiS_mat_sum_single σ cR b (p+1) u];exact hγ_eq

end OMACombCase2

theorem OMA.solution:OMA.R_mo_181518_R1_H2_R1_H4_R1.H1:=
 OMA.R_mo_181518_R1_H2_R1_H4_R1_H1_R1.main OMACombCase1.mo_181518_R1_H2_R1_H4_R1_H1_case1Proof OMACombCase2.mo_181518_R1_H2_R1_H4_R1_H1_case2Proof
