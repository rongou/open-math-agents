import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c3f862e06893697e5a668c68b1cf26a54140643/reductions/Erdos813.erdos_813.variants.erdos_hajnal.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @mfmiami (parent reduction).
namespace OMA.P_E813C
open Classical
private theorem matrix {n : ℕ} (g : SimpleGraph (Fin 7)) (f : Fin n ↪ Fin 7)
 (hh : ∀ i j, i ≠ j → g.Adj (f i) (f j)) : g.IsNClique n (Finset.univ.map f) := by
 refine ⟨?_, by simp⟩
 intro x hx y hy hxy
 obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
 obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
 exact hh i j (fun h => hxy (congrArg f h))
private theorem no3 (g : SimpleGraph (Fin 7)) (hh : gᶜ.CliqueFree 3) (f : Fin 3 ↪ Fin 7) :
 ¬g.Adj (f 0) (f 1) → ¬g.Adj (f 0) (f 2) → ¬g.Adj (f 1) (f 2) → False := by
 intro a b c
 apply hh (Finset.univ.map f)
 apply matrix
 intro i j hij
 apply (SimpleGraph.compl_adj g _ _).mpr
 refine ⟨fun he => hij (f.injective he), ?_⟩
 fin_cases i <;> fin_cases j
 all_goals first | exact (hij rfl).elim | assumption | (intro h; have hs := g.adj_symm h; contradiction)
private theorem no4 (g : SimpleGraph (Fin 7)) (hh : g.CliqueFree 4) (f : Fin 4 ↪ Fin 7) :
 g.Adj (f 0) (f 1) → g.Adj (f 0) (f 2) → g.Adj (f 0) (f 3) → g.Adj (f 1) (f 2) → g.Adj (f 1) (f 3) → g.Adj (f 2) (f 3) → False := by
 intro a b c d e h
 apply hh (Finset.univ.map f)
 apply matrix
 intro i j hij
 fin_cases i <;> fin_cases j
 all_goals first | exact (hij rfl).elim | assumption | exact g.adj_symm (by assumption)
private def TRI (g : SimpleGraph (Fin 7)) (f : Fin 3 ↪ Fin 7) : Prop := g.Adj (f 0) (f 1) ∧ g.Adj (f 0) (f 2) ∧ g.Adj (f 1) (f 2)
private def DIA (g : SimpleGraph (Fin 7)) (f : Fin 4 ↪ Fin 7) : Prop := g.Adj (f 0) (f 1) ∧ g.Adj (f 0) (f 2) ∧ g.Adj (f 1) (f 2) ∧ g.Adj (f 1) (f 3) ∧ g.Adj (f 2) (f 3)
private def SPI (g : SimpleGraph (Fin 7)) (f : Equiv.Perm (Fin 7)) : Prop := g.Adj (f 0) (f 1) ∧ g.Adj (f 0) (f 2) ∧ g.Adj (f 1) (f 2) ∧ g.Adj (f 1) (f 3) ∧ g.Adj (f 2) (f 3) ∧ g.Adj (f 0) (f 4) ∧ g.Adj (f 0) (f 5) ∧ g.Adj (f 4) (f 5) ∧ g.Adj (f 4) (f 6) ∧ g.Adj (f 5) (f 6) ∧ g.Adj (f 3) (f 6)
private theorem nn {p : Prop} (h : ¬¬p) : p := not_not.mp h
private theorem tri (Γ : SimpleGraph (Fin 7)) (h3 : Γᶜ.CliqueFree 3) : ∃ f : Fin 3 ↪ Fin 7, TRI Γ f := by
 classical
 by_contra hn
 let A : Prop := Γ.Adj 0 1
 let B : Prop := Γ.Adj 0 2
 let C : Prop := Γ.Adj 0 3
 let D : Prop := Γ.Adj 0 4
 let E : Prop := Γ.Adj 0 5
 let F : Prop := Γ.Adj 0 6
 let G : Prop := Γ.Adj 1 2
 let H : Prop := Γ.Adj 1 3
 let I : Prop := Γ.Adj 1 4
 let J : Prop := Γ.Adj 1 5
 let K : Prop := Γ.Adj 1 6
 let L : Prop := Γ.Adj 2 3
 let M : Prop := Γ.Adj 2 4
 let N : Prop := Γ.Adj 2 5
 let O : Prop := Γ.Adj 2 6
 let P : Prop := Γ.Adj 3 4
 let Q : Prop := Γ.Adj 3 5
 let R : Prop := Γ.Adj 3 6
 let S : Prop := Γ.Adj 4 5
 let T : Prop := Γ.Adj 4 6
 let U : Prop := Γ.Adj 5 6
 let AA:=no3 Γ h3 ⟨![0,1,2],by decide⟩
 let AB:=no3 Γ h3 ⟨![0,1,3],by decide⟩
 let AC:=no3 Γ h3 ⟨![0,1,4],by decide⟩
 let AD:=no3 Γ h3 ⟨![0,1,5],by decide⟩
 let AE:=no3 Γ h3 ⟨![0,2,3],by decide⟩
 let AF:=no3 Γ h3 ⟨![0,2,4],by decide⟩
 let AG:=no3 Γ h3 ⟨![0,2,5],by decide⟩
 let AH:=no3 Γ h3 ⟨![0,3,4],by decide⟩
 let AI:=no3 Γ h3 ⟨![0,3,5],by decide⟩
 let AJ:=no3 Γ h3 ⟨![0,4,5],by decide⟩
 let AK:=no3 Γ h3 ⟨![1,2,3],by decide⟩
 let AL:=no3 Γ h3 ⟨![1,2,4],by decide⟩
 let AM:=no3 Γ h3 ⟨![1,2,5],by decide⟩
 let AN:=no3 Γ h3 ⟨![1,3,4],by decide⟩
 let AO:=no3 Γ h3 ⟨![1,3,5],by decide⟩
 let AP:=no3 Γ h3 ⟨![1,4,5],by decide⟩
 let AQ:=no3 Γ h3 ⟨![2,3,4],by decide⟩
 let AR:=no3 Γ h3 ⟨![2,3,5],by decide⟩
 let AS:=no3 Γ h3 ⟨![2,4,5],by decide⟩
 let AT:=no3 Γ h3 ⟨![3,4,5],by decide⟩
 have AU (a:A) (b:B) (g:G) : False := hn ⟨⟨![0,1,2],by decide⟩,⟨a,b,g⟩⟩
 have AV (a:A) (c:C) (h:H) : False := hn ⟨⟨![0,1,3],by decide⟩,⟨a,c,h⟩⟩
 have AW (a:A) (d:D) (i:I) : False := hn ⟨⟨![0,1,4],by decide⟩,⟨a,d,i⟩⟩
 have AX (a:A) (e:E) (j:J) : False := hn ⟨⟨![0,1,5],by decide⟩,⟨a,e,j⟩⟩
 have AY (b:B) (c:C) (l:L) : False := hn ⟨⟨![0,2,3],by decide⟩,⟨b,c,l⟩⟩
 have AZ (b:B) (d:D) (m:M) : False := hn ⟨⟨![0,2,4],by decide⟩,⟨b,d,m⟩⟩
 have BA (b:B) (e:E) (n:N) : False := hn ⟨⟨![0,2,5],by decide⟩,⟨b,e,n⟩⟩
 have BB (c:C) (d:D) (p:P) : False := hn ⟨⟨![0,3,4],by decide⟩,⟨c,d,p⟩⟩
 have BC (c:C) (e:E) (q:Q) : False := hn ⟨⟨![0,3,5],by decide⟩,⟨c,e,q⟩⟩
 have BD (d:D) (e:E) (s:S) : False := hn ⟨⟨![0,4,5],by decide⟩,⟨d,e,s⟩⟩
 have BE (g:G) (h:H) (l:L) : False := hn ⟨⟨![1,2,3],by decide⟩,⟨g,h,l⟩⟩
 have BF (g:G) (i:I) (m:M) : False := hn ⟨⟨![1,2,4],by decide⟩,⟨g,i,m⟩⟩
 have BG (g:G) (j:J) (n:N) : False := hn ⟨⟨![1,2,5],by decide⟩,⟨g,j,n⟩⟩
 have BH (h:H) (i:I) (p:P) : False := hn ⟨⟨![1,3,4],by decide⟩,⟨h,i,p⟩⟩
 have BI (h:H) (j:J) (q:Q) : False := hn ⟨⟨![1,3,5],by decide⟩,⟨h,j,q⟩⟩
 have BJ (i:I) (j:J) (s:S) : False := hn ⟨⟨![1,4,5],by decide⟩,⟨i,j,s⟩⟩
 have BK (l:L) (m:M) (p:P) : False := hn ⟨⟨![2,3,4],by decide⟩,⟨l,m,p⟩⟩
 have BL (l:L) (n:N) (q:Q) : False := hn ⟨⟨![2,3,5],by decide⟩,⟨l,n,q⟩⟩
 have BM (m:M) (n:N) (s:S) : False := hn ⟨⟨![2,4,5],by decide⟩,⟨m,n,s⟩⟩
 have BN (p:P) (q:Q) (s:S) : False := hn ⟨⟨![3,4,5],by decide⟩,⟨p,q,s⟩⟩
 exact (byCases (fun (a:A)=>(byCases (fun (l:L)=>(byCases (fun (s:S)=>(byCases (fun (b:B)=>(by let g:=fun z=>AU a b z;let c:=fun z=>AY b z l;exact byCases (fun (i:I)=>(by let d:=fun z=>AW a z i;let j:=fun z=>BJ i z s;let p:=nn (fun z=>AH c d z);let n:=nn (fun z=>AM g j z);let e:=fun z=>BA b z n;let h:=fun z=>BH z i p;let m:=fun z=>BK l z p;let q:=fun z=>BL l n z;exact AI c e q)) (fun i=>(by let m:=nn (fun z=>AL g i z);let d:=fun z=>AZ b z m;let p:=fun z=>BK l m z;let n:=fun z=>BM m z s;exact AH c d p)))) (fun b=>(byCases (fun (h:H)=>(by let c:=fun z=>AV a z h;let g:=fun z=>BE z h l;exact byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let e:=fun z=>BD d z s;let n:=nn (fun z=>AG b e z);let q:=nn (fun z=>AI c e z);let m:=nn (fun z=>AL g i z);let j:=fun z=>BI h z q;let p:=fun z=>BK l m z;exact BL l n q)) (fun d=>(by let m:=nn (fun z=>AF b d z);let p:=nn (fun z=>AH c d z);let i:=fun z=>BH h z p;exact BK l m p)))) (fun h=>(byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let e:=fun z=>BD d z s;let n:=nn (fun z=>AG b e z);let p:=nn (fun z=>AN h i z);let c:=fun z=>BB z d p;let m:=fun z=>BK l z p;let q:=fun z=>BL l n z;exact AI c e q)) (fun d=>(by let m:=nn (fun z=>AF b d z);let p:=fun z=>BK l m z;let n:=fun z=>BM m z s;let e:=nn (fun z=>AG b z n);let c:=nn (fun z=>AH z d p);let i:=nn (fun z=>AN h z p);let j:=fun z=>AX a e z;let q:=fun z=>BC c e z;let g:=fun z=>BF z i m;exact AM g j n)))))))) (fun s=>(byCases (fun (b:B)=>(by let g:=fun z=>AU a b z;let c:=fun z=>AY b z l;exact byCases (fun (i:I)=>(by let d:=fun z=>AW a z i;let p:=nn (fun z=>AH c d z);let e:=nn (fun z=>AJ d z s);let j:=fun z=>AX a e z;let n:=fun z=>BA b e z;let h:=fun z=>BH z i p;let m:=fun z=>BK l z p;exact AM g j n)) (fun i=>(by let m:=nn (fun z=>AL g i z);let j:=nn (fun z=>AP i z s);let e:=fun z=>AX a z j;let d:=fun z=>AZ b z m;let p:=fun z=>BK l m z;exact AH c d p)))) (fun b=>(byCases (fun (h:H)=>(by let c:=fun z=>AV a z h;let g:=fun z=>BE z h l;exact byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let m:=nn (fun z=>AL g i z);let j:=nn (fun z=>AP i z s);let e:=fun z=>AX a z j;let q:=fun z=>BI h j z;let p:=fun z=>BK l m z;let n:=nn (fun z=>AG b e z);exact AI c e q)) (fun d=>(by let m:=nn (fun z=>AF b d z);let p:=nn (fun z=>AH c d z);let e:=nn (fun z=>AJ d z s);let j:=fun z=>AX a e z;let i:=fun z=>BH h z p;exact BK l m p)))) (fun h=>(byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let p:=nn (fun z=>AN h i z);let j:=nn (fun z=>AP i z s);let e:=fun z=>AX a z j;let c:=fun z=>BB z d p;let m:=fun z=>BK l z p;let n:=nn (fun z=>AG b e z);let q:=nn (fun z=>AI c e z);let g:=nn (fun z=>AL z i m);exact BG g j n)) (fun d=>(by let m:=nn (fun z=>AF b d z);let e:=nn (fun z=>AJ d z s);let j:=fun z=>AX a e z;let p:=fun z=>BK l m z;let c:=nn (fun z=>AH z d p);let i:=nn (fun z=>AN h z p);let q:=nn (fun z=>AO h j z);exact BC c e q)))))))))) (fun l=>(byCases (fun (s:S)=>(byCases (fun (b:B)=>(by let g:=fun z=>AU a b z;let h:=nn (fun z=>AK g z l);let c:=fun z=>AV a z h;exact byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let m:=fun z=>AZ b d z;let e:=fun z=>BD d z s;let q:=nn (fun z=>AI c e z);exact AL g i m)) (fun d=>(by let p:=nn (fun z=>AH c d z);let i:=fun z=>BH h z p;let q:=fun z=>BN p z s;let e:=nn (fun z=>AI c z q);let m:=nn (fun z=>AL g i z);let n:=nn (fun z=>AR l z q);let j:=fun z=>AX a e z;exact BA b e n)))) (fun b=>(by let c:=nn (fun z=>AE b z l);let h:=fun z=>AV a c z;let g:=nn (fun z=>AK z h l);exact byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let p:=fun z=>BB c d z;let e:=fun z=>BD d z s;let n:=nn (fun z=>AG b e z);exact AN h i p)) (fun d=>(by let m:=nn (fun z=>AF b d z);let i:=fun z=>BF g z m;let n:=fun z=>BM m z s;let e:=nn (fun z=>AG b z n);let p:=nn (fun z=>AN h i z);let q:=nn (fun z=>AR l n z);let j:=fun z=>AX a e z;exact BC c e q)))))) (fun s=>(byCases (fun (b:B)=>(by let g:=fun z=>AU a b z;let h:=nn (fun z=>AK g z l);let c:=fun z=>AV a z h;exact byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let m:=fun z=>AZ b d z;exact AL g i m)) (fun d=>(by let p:=nn (fun z=>AH c d z);let e:=nn (fun z=>AJ d z s);let j:=fun z=>AX a e z;let n:=fun z=>BA b e z;let i:=fun z=>BH h z p;let m:=nn (fun z=>AL g i z);exact AM g j n)))) (fun b=>(by let c:=nn (fun z=>AE b z l);let h:=fun z=>AV a c z;let g:=nn (fun z=>AK z h l);exact byCases (fun (d:D)=>(by let i:=fun z=>AW a d z;let p:=fun z=>BB c d z;exact AN h i p)) (fun d=>(by let m:=nn (fun z=>AF b d z);let e:=nn (fun z=>AJ d z s);let j:=fun z=>AX a e z;let q:=fun z=>BC c e z;let i:=fun z=>BF g z m;let p:=nn (fun z=>AN h i z);exact AO h j q)))))))))) (fun a=>(byCases (fun (l:L)=>(byCases (fun (s:S)=>(byCases (fun (b:B)=>(by let c:=fun z=>AY b z l;let h:=nn (fun z=>AB a c z);let g:=fun z=>BE z h l;exact byCases (fun (d:D)=>(by let m:=fun z=>AZ b d z;let e:=fun z=>BD d z s;let j:=nn (fun z=>AD a e z);let q:=nn (fun z=>AI c e z);let i:=nn (fun z=>AL g z m);let p:=fun z=>BH h i z;exact BI h j q)) (fun d=>(by let i:=nn (fun z=>AC a d z);let p:=nn (fun z=>AH c d z);exact BH h i p)))) (fun b=>(by let g:=nn (fun z=>AA a b z);let h:=fun z=>BE g z l;let c:=nn (fun z=>AB a z h);exact byCases (fun (d:D)=>(by let p:=fun z=>BB c d z;let e:=fun z=>BD d z s;let j:=nn (fun z=>AD a e z);let n:=nn (fun z=>AG b e z);let i:=nn (fun z=>AN h z p);let m:=fun z=>BF g i z;exact BG g j n)) (fun d=>(by let i:=nn (fun z=>AC a d z);let m:=nn (fun z=>AF b d z);exact BF g i m)))))) (fun s=>(byCases (fun (b:B)=>(by let c:=fun z=>AY b z l;let h:=nn (fun z=>AB a c z);let g:=fun z=>BE z h l;exact byCases (fun (d:D)=>(by let m:=fun z=>AZ b d z;let i:=nn (fun z=>AL g z m);let n:=nn (fun z=>AS m z s);let e:=fun z=>BA b z n;let p:=fun z=>BH h i z;let q:=fun z=>BL l n z;let j:=nn (fun z=>AD a e z);exact AI c e q)) (fun d=>(by let i:=nn (fun z=>AC a d z);let p:=nn (fun z=>AH c d z);let e:=nn (fun z=>AJ d z s);let n:=fun z=>BA b e z;exact BH h i p)))) (fun b=>(by let g:=nn (fun z=>AA a b z);let h:=fun z=>BE g z l;let c:=nn (fun z=>AB a z h);exact byCases (fun (d:D)=>(by let p:=fun z=>BB c d z;let i:=nn (fun z=>AN h z p);let q:=nn (fun z=>AT p z s);let e:=fun z=>BC c z q;let m:=fun z=>BF g i z;let n:=fun z=>BL l z q;let j:=nn (fun z=>AD a e z);exact AG b e n)) (fun d=>(by let i:=nn (fun z=>AC a d z);let m:=nn (fun z=>AF b d z);let e:=nn (fun z=>AJ d z s);let q:=fun z=>BC c e z;exact BF g i m)))))))) (fun l=>(byCases (fun (s:S)=>(byCases (fun (b:B)=>(byCases (fun (h:H)=>(byCases (fun (d:D)=>(by let m:=fun z=>AZ b d z;let e:=fun z=>BD d z s;let j:=nn (fun z=>AD a e z);let p:=nn (fun z=>AQ l m z);let c:=fun z=>BB z d p;let i:=fun z=>BH h z p;let q:=fun z=>BI h j z;exact AI c e q)) (fun d=>(by let i:=nn (fun z=>AC a d z);let p:=fun z=>BH h i z;let j:=fun z=>BJ i z s;let e:=nn (fun z=>AD a z j);let c:=nn (fun z=>AH z d p);let m:=nn (fun z=>AQ l z p);let n:=fun z=>BA b e z;let q:=fun z=>BC c e z;let g:=fun z=>BF z i m;exact AM g j n)))) (fun h=>(by let c:=nn (fun z=>AB a z h);let g:=nn (fun z=>AK z h l);exact byCases (fun (d:D)=>(by let m:=fun z=>AZ b d z;let p:=fun z=>BB c d z;let e:=fun z=>BD d z s;let j:=nn (fun z=>AD a e z);let i:=nn (fun z=>AN h z p);exact AQ l m p)) (fun d=>(by let i:=nn (fun z=>AC a d z);let m:=fun z=>BF g i z;let j:=fun z=>BJ i z s;let e:=nn (fun z=>AD a z j);let q:=nn (fun z=>AO h j z);let p:=nn (fun z=>AQ l m z);let n:=fun z=>BA b e z;exact BC c e q)))))) (fun b=>(by let g:=nn (fun z=>AA a b z);let c:=nn (fun z=>AE b z l);exact byCases (fun (i:I)=>(by let m:=fun z=>BF g i z;let j:=fun z=>BJ i z s;let e:=nn (fun z=>AD a z j);let d:=nn (fun z=>AF b z m);let p:=nn (fun z=>AQ l m z);exact BB c d p)) (fun i=>(by let d:=nn (fun z=>AC a z i);let p:=fun z=>BB c d z;let e:=fun z=>BD d z s;let j:=nn (fun z=>AD a e z);let n:=nn (fun z=>AG b e z);let h:=nn (fun z=>AN z i p);let m:=nn (fun z=>AQ l z p);exact BG g j n)))))) (fun s=>(byCases (fun (b:B)=>(byCases (fun (h:H)=>(byCases (fun (d:D)=>(by let m:=fun z=>AZ b d z;let p:=nn (fun z=>AQ l m z);let n:=nn (fun z=>AS m z s);let e:=fun z=>BA b z n;let c:=fun z=>BB z d p;let i:=fun z=>BH h z p;let j:=nn (fun z=>AD a e z);let q:=nn (fun z=>AI c e z);let g:=nn (fun z=>AL z i m);exact BG g j n)) (fun d=>(by let i:=nn (fun z=>AC a d z);let e:=nn (fun z=>AJ d z s);let n:=fun z=>BA b e z;let p:=fun z=>BH h i z;let c:=nn (fun z=>AH z d p);let m:=nn (fun z=>AQ l z p);let q:=nn (fun z=>AR l n z);exact BC c e q)))) (fun h=>(by let c:=nn (fun z=>AB a z h);let g:=nn (fun z=>AK z h l);exact byCases (fun (d:D)=>(by let m:=fun z=>AZ b d z;let p:=fun z=>BB c d z;let i:=nn (fun z=>AN h z p);exact AQ l m p)) (fun d=>(by let i:=nn (fun z=>AC a d z);let e:=nn (fun z=>AJ d z s);let n:=fun z=>BA b e z;let q:=fun z=>BC c e z;let m:=fun z=>BF g i z;let j:=nn (fun z=>AO h z q);let p:=nn (fun z=>AQ l m z);exact AR l n q)))))) (fun b=>(by let g:=nn (fun z=>AA a b z);let c:=nn (fun z=>AE b z l);exact byCases (fun (i:I)=>(by let m:=fun z=>BF g i z;let d:=nn (fun z=>AF b z m);let p:=nn (fun z=>AQ l m z);let n:=nn (fun z=>AS m z s);exact BB c d p)) (fun i=>(by let d:=nn (fun z=>AC a z i);let j:=nn (fun z=>AP i z s);let p:=fun z=>BB c d z;let n:=fun z=>BG g j z;let e:=nn (fun z=>AG b z n);let h:=nn (fun z=>AN z i p);let m:=nn (fun z=>AQ l z p);let q:=nn (fun z=>AR l n z);exact BC c e q)))))))))))
private theorem dia (Γ : SimpleGraph (Fin 7)) (h4 : Γ.CliqueFree 4) (h3 : Γᶜ.CliqueFree 3) (h0 : Γ.Adj 0 1) (h1 : Γ.Adj 0 2) (h6 : Γ.Adj 1 2) : ∃ f : Fin 4 ↪ Fin 7, DIA Γ f := by
 classical
 by_contra hn
 let A : Prop := Γ.Adj 0 1
 let B : Prop := Γ.Adj 0 2
 let C : Prop := Γ.Adj 0 3
 let D : Prop := Γ.Adj 0 4
 let E : Prop := Γ.Adj 0 5
 let F : Prop := Γ.Adj 0 6
 let G : Prop := Γ.Adj 1 2
 let H : Prop := Γ.Adj 1 3
 let I : Prop := Γ.Adj 1 4
 let J : Prop := Γ.Adj 1 5
 let K : Prop := Γ.Adj 1 6
 let L : Prop := Γ.Adj 2 3
 let M : Prop := Γ.Adj 2 4
 let N : Prop := Γ.Adj 2 5
 let O : Prop := Γ.Adj 2 6
 let P : Prop := Γ.Adj 3 4
 let Q : Prop := Γ.Adj 3 5
 let R : Prop := Γ.Adj 3 6
 let S : Prop := Γ.Adj 4 5
 let T : Prop := Γ.Adj 4 6
 let U : Prop := Γ.Adj 5 6
 let AA:=no3 Γ h3 ⟨![0,3,4],by decide⟩
 let AB:=no3 Γ h3 ⟨![0,3,5],by decide⟩
 let AC:=no3 Γ h3 ⟨![0,3,6],by decide⟩
 let AD:=no3 Γ h3 ⟨![0,4,5],by decide⟩
 let AE:=no3 Γ h3 ⟨![0,4,6],by decide⟩
 let AF:=no3 Γ h3 ⟨![0,5,6],by decide⟩
 let AG:=no3 Γ h3 ⟨![1,3,4],by decide⟩
 let AH:=no3 Γ h3 ⟨![1,3,5],by decide⟩
 let AI:=no3 Γ h3 ⟨![1,3,6],by decide⟩
 let AJ:=no3 Γ h3 ⟨![1,4,5],by decide⟩
 let AK:=no3 Γ h3 ⟨![1,4,6],by decide⟩
 let AL:=no3 Γ h3 ⟨![1,5,6],by decide⟩
 let AM:=no3 Γ h3 ⟨![2,3,4],by decide⟩
 let AN:=no3 Γ h3 ⟨![2,3,5],by decide⟩
 let AO:=no3 Γ h3 ⟨![2,3,6],by decide⟩
 let AP:=no3 Γ h3 ⟨![2,4,5],by decide⟩
 let AQ:=no3 Γ h3 ⟨![2,4,6],by decide⟩
 let AR:=no3 Γ h3 ⟨![2,5,6],by decide⟩
 let AS:=no4 Γ h4 ⟨![0,1,2,4],by decide⟩
 let AT:=no4 Γ h4 ⟨![0,1,2,5],by decide⟩
 let AU:=no4 Γ h4 ⟨![0,1,2,6],by decide⟩
 let AV:=no4 Γ h4 ⟨![0,2,3,4],by decide⟩
 let AW:=no4 Γ h4 ⟨![0,2,5,6],by decide⟩
 let AX:=no4 Γ h4 ⟨![1,2,3,4],by decide⟩
 let AY:=no4 Γ h4 ⟨![1,2,5,6],by decide⟩
 have AZ (a:A) (b:B) (c:C) (g:G) (h:H) : False := hn ⟨⟨![2,0,1,3],by decide⟩,⟨(Γ.adj_symm b),(Γ.adj_symm g),a,c,h⟩⟩
 have BA (a:A) (b:B) (d:D) (g:G) (i:I) : False := hn ⟨⟨![2,0,1,4],by decide⟩,⟨(Γ.adj_symm b),(Γ.adj_symm g),a,d,i⟩⟩
 have BB (a:A) (b:B) (e:E) (g:G) (j:J) : False := hn ⟨⟨![2,0,1,5],by decide⟩,⟨(Γ.adj_symm b),(Γ.adj_symm g),a,e,j⟩⟩
 have BC (a:A) (b:B) (f:F) (g:G) (k:K) : False := hn ⟨⟨![2,0,1,6],by decide⟩,⟨(Γ.adj_symm b),(Γ.adj_symm g),a,f,k⟩⟩
 have BD (a:A) (b:B) (c:C) (g:G) (l:L) : False := hn ⟨⟨![1,0,2,3],by decide⟩,⟨(Γ.adj_symm a),g,b,c,l⟩⟩
 have BE (a:A) (b:B) (g:G) (h:H) (l:L) : False := hn ⟨⟨![0,1,2,3],by decide⟩,⟨a,b,g,h,l⟩⟩
 have BF (a:A) (b:B) (d:D) (g:G) (m:M) : False := hn ⟨⟨![1,0,2,4],by decide⟩,⟨(Γ.adj_symm a),g,b,d,m⟩⟩
 have BG (a:A) (b:B) (g:G) (i:I) (m:M) : False := hn ⟨⟨![0,1,2,4],by decide⟩,⟨a,b,g,i,m⟩⟩
 have BH (a:A) (b:B) (e:E) (g:G) (n:N) : False := hn ⟨⟨![1,0,2,5],by decide⟩,⟨(Γ.adj_symm a),g,b,e,n⟩⟩
 have BI (a:A) (b:B) (g:G) (j:J) (n:N) : False := hn ⟨⟨![0,1,2,5],by decide⟩,⟨a,b,g,j,n⟩⟩
 have BJ (a:A) (b:B) (f:F) (g:G) (o:O) : False := hn ⟨⟨![1,0,2,6],by decide⟩,⟨(Γ.adj_symm a),g,b,f,o⟩⟩
 have BK (a:A) (b:B) (g:G) (k:K) (o:O) : False := hn ⟨⟨![0,1,2,6],by decide⟩,⟨a,b,g,k,o⟩⟩
 have BL (c:C) (d:D) (e:E) (p:P) (q:Q) : False := hn ⟨⟨![4,0,3,5],by decide⟩,⟨(Γ.adj_symm d),(Γ.adj_symm p),c,e,q⟩⟩
 have BM (h:H) (i:I) (j:J) (p:P) (q:Q) : False := hn ⟨⟨![4,1,3,5],by decide⟩,⟨(Γ.adj_symm i),(Γ.adj_symm p),h,j,q⟩⟩
 have BN (c:C) (d:D) (f:F) (p:P) (r:R) : False := hn ⟨⟨![4,0,3,6],by decide⟩,⟨(Γ.adj_symm d),(Γ.adj_symm p),c,f,r⟩⟩
 have BO (h:H) (i:I) (k:K) (p:P) (r:R) : False := hn ⟨⟨![4,1,3,6],by decide⟩,⟨(Γ.adj_symm i),(Γ.adj_symm p),h,k,r⟩⟩
 have BP (c:C) (d:D) (e:E) (p:P) (s:S) : False := hn ⟨⟨![3,0,4,5],by decide⟩,⟨(Γ.adj_symm c),p,d,e,s⟩⟩
 have BQ (h:H) (i:I) (j:J) (p:P) (s:S) : False := hn ⟨⟨![3,1,4,5],by decide⟩,⟨(Γ.adj_symm h),p,i,j,s⟩⟩
 have BR (c:C) (e:E) (p:P) (q:Q) (s:S) : False := hn ⟨⟨![0,3,5,4],by decide⟩,⟨c,e,q,p,(Γ.adj_symm s)⟩⟩
 have BS (d:D) (e:E) (p:P) (q:Q) (s:S) : False := hn ⟨⟨![0,4,5,3],by decide⟩,⟨d,e,s,(Γ.adj_symm p),(Γ.adj_symm q)⟩⟩
 have BT (h:H) (i:I) (p:P) (q:Q) (s:S) : False := hn ⟨⟨![1,3,4,5],by decide⟩,⟨h,i,p,q,s⟩⟩
 have BU (h:H) (j:J) (p:P) (q:Q) (s:S) : False := hn ⟨⟨![1,3,5,4],by decide⟩,⟨h,j,q,p,(Γ.adj_symm s)⟩⟩
 have BV (c:C) (d:D) (f:F) (p:P) (t:T) : False := hn ⟨⟨![3,0,4,6],by decide⟩,⟨(Γ.adj_symm c),p,d,f,t⟩⟩
 have BW (h:H) (i:I) (k:K) (p:P) (t:T) : False := hn ⟨⟨![3,1,4,6],by decide⟩,⟨(Γ.adj_symm h),p,i,k,t⟩⟩
 have BX (d:D) (f:F) (p:P) (r:R) (t:T) : False := hn ⟨⟨![0,4,6,3],by decide⟩,⟨d,f,t,(Γ.adj_symm p),(Γ.adj_symm r)⟩⟩
 have BY (h:H) (k:K) (p:P) (r:R) (t:T) : False := hn ⟨⟨![1,3,6,4],by decide⟩,⟨h,k,r,p,(Γ.adj_symm t)⟩⟩
 have BZ (i:I) (k:K) (p:P) (r:R) (t:T) : False := hn ⟨⟨![1,4,6,3],by decide⟩,⟨i,k,t,(Γ.adj_symm p),(Γ.adj_symm r)⟩⟩
 have CA (c:C) (e:E) (f:F) (q:Q) (u:U) : False := hn ⟨⟨![3,0,5,6],by decide⟩,⟨(Γ.adj_symm c),q,e,f,u⟩⟩
 have CB (h:H) (j:J) (k:K) (q:Q) (u:U) : False := hn ⟨⟨![3,1,5,6],by decide⟩,⟨(Γ.adj_symm h),q,j,k,u⟩⟩
 have CC (c:C) (e:E) (f:F) (r:R) (u:U) : False := hn ⟨⟨![3,0,6,5],by decide⟩,⟨(Γ.adj_symm c),r,f,e,(Γ.adj_symm u)⟩⟩
 have CD (h:H) (j:J) (k:K) (r:R) (u:U) : False := hn ⟨⟨![3,1,6,5],by decide⟩,⟨(Γ.adj_symm h),r,k,j,(Γ.adj_symm u)⟩⟩
 have CE (c:C) (e:E) (q:Q) (r:R) (u:U) : False := hn ⟨⟨![0,3,5,6],by decide⟩,⟨c,e,q,r,u⟩⟩
 have CF (c:C) (f:F) (q:Q) (r:R) (u:U) : False := hn ⟨⟨![0,3,6,5],by decide⟩,⟨c,f,r,q,(Γ.adj_symm u)⟩⟩
 have CG (h:H) (j:J) (q:Q) (r:R) (u:U) : False := hn ⟨⟨![1,3,5,6],by decide⟩,⟨h,j,q,r,u⟩⟩
 have CH (j:J) (k:K) (q:Q) (r:R) (u:U) : False := hn ⟨⟨![1,5,6,3],by decide⟩,⟨j,k,u,(Γ.adj_symm q),(Γ.adj_symm r)⟩⟩
 have CI (d:D) (e:E) (f:F) (s:S) (u:U) : False := hn ⟨⟨![4,0,5,6],by decide⟩,⟨(Γ.adj_symm d),s,e,f,u⟩⟩
 have CJ (i:I) (j:J) (k:K) (s:S) (u:U) : False := hn ⟨⟨![4,1,5,6],by decide⟩,⟨(Γ.adj_symm i),s,j,k,u⟩⟩
 have CK (p:P) (q:Q) (r:R) (s:S) (u:U) : False := hn ⟨⟨![4,3,5,6],by decide⟩,⟨(Γ.adj_symm p),s,q,r,u⟩⟩
 have CL (d:D) (e:E) (f:F) (t:T) (u:U) : False := hn ⟨⟨![4,0,6,5],by decide⟩,⟨(Γ.adj_symm d),t,f,e,(Γ.adj_symm u)⟩⟩
 have CM (i:I) (j:J) (k:K) (t:T) (u:U) : False := hn ⟨⟨![4,1,6,5],by decide⟩,⟨(Γ.adj_symm i),t,k,j,(Γ.adj_symm u)⟩⟩
 have CN (p:P) (q:Q) (r:R) (t:T) (u:U) : False := hn ⟨⟨![4,3,6,5],by decide⟩,⟨(Γ.adj_symm p),t,r,q,(Γ.adj_symm u)⟩⟩
 have CO (d:D) (f:F) (s:S) (t:T) (u:U) : False := hn ⟨⟨![0,4,6,5],by decide⟩,⟨d,f,t,s,(Γ.adj_symm u)⟩⟩
 have CP (i:I) (k:K) (s:S) (t:T) (u:U) : False := hn ⟨⟨![1,4,6,5],by decide⟩,⟨i,k,t,s,(Γ.adj_symm u)⟩⟩
 have CQ (j:J) (k:K) (s:S) (t:T) (u:U) : False := hn ⟨⟨![1,5,6,4],by decide⟩,⟨j,k,u,(Γ.adj_symm s),(Γ.adj_symm t)⟩⟩
 have CR (p:P) (q:Q) (s:S) (t:T) (u:U) : False := hn ⟨⟨![3,4,5,6],by decide⟩,⟨p,q,s,t,u⟩⟩
 have a:A:=h0
 have b:B:=h1
 have g:G:=h6
 exact (byCases (fun (p:P)=>(byCases (fun (u:U)=>(byCases (fun (q:Q)=>(byCases (fun (r:R)=>(by let s:=fun z=>CK p q r z u;let t:=fun z=>CN p q r z u;exact byCases (fun (c:C)=>(by let h:=fun z=>AZ a b c g z;let l:=fun z=>BD a b c g z;let e:=fun z=>CE c z q r u;let f:=fun z=>CF c z q r u;let d:=nn (fun z=>AD z e s);let i:=fun z=>BA a b d g z;let m:=fun z=>BF a b d g z;let j:=nn (fun z=>AJ i z s);let k:=nn (fun z=>AK i z t);let n:=nn (fun z=>AP m z s);let o:=nn (fun z=>AQ m z t);exact AY g j k n o u)) (fun c=>(byCases (fun (j:J)=>(by let e:=fun z=>BB a b z g j;let n:=fun z=>BI a b g j z;let h:=fun z=>CG z j q r u;let k:=fun z=>CH j z q r u;let d:=nn (fun z=>AD z e s);let i:=nn (fun z=>AK z k t);let m:=nn (fun z=>AP z n s);exact AS a b d g i m)) (fun j=>(by let i:=nn (fun z=>AJ z j s);let d:=fun z=>BA a b z g i;let m:=fun z=>BG a b g i z;let e:=nn (fun z=>AD d z s);let f:=nn (fun z=>AE d z t);let n:=nn (fun z=>AP m z s);let o:=nn (fun z=>AQ m z t);let k:=fun z=>AU a b f g z o;exact AW b e f n o u)))))) (fun r=>(byCases (fun (s:S)=>(by let t:=fun z=>CR p q s z u;exact byCases (fun (e:E)=>(by let j:=fun z=>BB a b e g z;let n:=fun z=>BH a b e g z;let c:=fun z=>BR z e p q s;let d:=fun z=>BS z e p q s;let f:=nn (fun z=>AC c z r);let k:=fun z=>BC a b f g z;let o:=fun z=>BJ a b f g z;let h:=nn (fun z=>AI z k r);let i:=nn (fun z=>AK z k t);let l:=nn (fun z=>AO z o r);let m:=nn (fun z=>AQ z o t);exact AX g h i l m p)) (fun e=>(byCases (fun (h:H)=>(by let c:=fun z=>AZ a b z g h;let l:=fun z=>BE a b g h z;let i:=fun z=>BT h z p q s;let j:=fun z=>BU h z p q s;let f:=nn (fun z=>AC c z r);let k:=nn (fun z=>AK i z t);let o:=nn (fun z=>AO l z r);exact AU a b f g k o)) (fun h=>(by let k:=nn (fun z=>AI h z r);let f:=fun z=>BC a b z g k;let o:=fun z=>BK a b g k z;let c:=nn (fun z=>AC z f r);let d:=nn (fun z=>AE z f t);let l:=nn (fun z=>AO z o r);let m:=nn (fun z=>AQ z o t);let i:=fun z=>AS a b d g z m;exact AV b c d l m p)))))) (fun s=>(byCases (fun (d:D)=>(by let i:=fun z=>BA a b d g z;let m:=fun z=>BF a b d g z;let j:=nn (fun z=>AJ i z s);let n:=nn (fun z=>AP m z s);let e:=fun z=>AT a b z g j n;exact BI a b g j n)) (fun d=>(by let e:=nn (fun z=>AD d z s);let j:=fun z=>BB a b e g z;let n:=fun z=>BH a b e g z;let i:=nn (fun z=>AJ z j s);let m:=nn (fun z=>AP z n s);exact BG a b g i m)))))))) (fun q=>(byCases (fun (t:T)=>(byCases (fun (d:D)=>(by let i:=fun z=>BA a b d g z;let m:=fun z=>BF a b d g z;exact byCases (fun (f:F)=>(by let k:=fun z=>BC a b f g z;let o:=fun z=>BJ a b f g z;let c:=fun z=>BV z d f p t;let r:=fun z=>BX d f p z t;let e:=fun z=>CL d z f t u;let s:=fun z=>CO d f z t u;exact AB c e q)) (fun f=>(byCases (fun (h:H)=>(by let c:=fun z=>AZ a b z g h;let l:=fun z=>BE a b g h z;let e:=nn (fun z=>AB c z q);let r:=nn (fun z=>AC c f z);let n:=nn (fun z=>AN l z q);let j:=fun z=>AT a b e g z n;exact BH a b e g n)) (fun h=>(by let j:=nn (fun z=>AH h z q);let e:=fun z=>BB a b z g j;let n:=fun z=>BI a b g j z;let c:=nn (fun z=>AB z e q);let l:=nn (fun z=>AN z n q);let s:=nn (fun z=>AP m n z);exact BD a b c g l)))))) (fun d=>(byCases (fun (k:K)=>(by let f:=fun z=>BC a b z g k;let o:=fun z=>BK a b g k z;exact byCases (fun (i:I)=>(by let m:=fun z=>BG a b g i z;let h:=fun z=>BW z i k p t;let r:=fun z=>BZ i k p z t;let j:=fun z=>CM i z k t u;let s:=fun z=>CP i k z t u;let c:=nn (fun z=>AC z f r);let e:=nn (fun z=>AD d z s);exact AH h j q)) (fun i=>(byCases (fun (j:J)=>(by let e:=fun z=>BB a b z g j;let n:=fun z=>BI a b g j z;let s:=fun z=>CQ j k z t u;let c:=nn (fun z=>AB z e q);exact AD d e s)) (fun j=>(by let h:=nn (fun z=>AH z j q);let s:=nn (fun z=>AJ i j z);let c:=fun z=>AZ a b z g h;let l:=fun z=>BE a b g h z;let r:=fun z=>BY h k p z t;let e:=nn (fun z=>AB c z q);exact AC c f r)))))) (fun k=>(byCases (fun (l:L)=>(by let c:=fun z=>BD a b z g l;let h:=fun z=>BE a b g z l;let e:=nn (fun z=>AB c z q);let j:=nn (fun z=>AH h z q);let r:=nn (fun z=>AI h k z);let n:=fun z=>AT a b e g j z;exact BB a b e g j)) (fun l=>(by let n:=nn (fun z=>AN l z q);let e:=fun z=>BH a b z g n;let j:=fun z=>BI a b g z n;let c:=nn (fun z=>AB z e q);let s:=nn (fun z=>AD d e z);let h:=nn (fun z=>AH z j q);exact AZ a b c g h)))))))) (fun t=>(byCases (fun (c:C)=>(by let h:=fun z=>AZ a b c g z;let l:=fun z=>BD a b c g z;let j:=nn (fun z=>AH h z q);let n:=nn (fun z=>AN l z q);let e:=fun z=>AT a b z g j n;exact BI a b g j n)) (fun c=>(by let e:=nn (fun z=>AB c z q);let j:=fun z=>BB a b e g z;let n:=fun z=>BH a b e g z;let h:=nn (fun z=>AH z j q);let l:=nn (fun z=>AN z n q);exact BE a b g h l)))))))) (fun u=>(byCases (fun (c:C)=>(by let h:=fun z=>AZ a b c g z;let l:=fun z=>BD a b c g z;exact byCases (fun (d:D)=>(by let i:=fun z=>BA a b d g z;let m:=fun z=>BF a b d g z;exact byCases (fun (e:E)=>(by let j:=fun z=>BB a b e g z;let n:=fun z=>BH a b e g z;let q:=fun z=>BL c d e p z;let s:=fun z=>BP c d e p z;exact AH h j q)) (fun e=>(by let f:=nn (fun z=>AF e z u);let k:=fun z=>BC a b f g z;let o:=fun z=>BJ a b f g z;let r:=fun z=>BN c d f p z;let t:=fun z=>BV c d f p z;exact AI h k r)))) (fun d=>(byCases (fun (j:J)=>(by let e:=fun z=>BB a b z g j;let n:=fun z=>BI a b g j z;let s:=nn (fun z=>AD d e z);let f:=nn (fun z=>AF e z u);let q:=nn (fun z=>AN l n z);let o:=nn (fun z=>AR n z u);let k:=fun z=>AU a b f g z o;exact BJ a b f g o)) (fun j=>(by let q:=nn (fun z=>AH h j z);let k:=nn (fun z=>AL j z u);let f:=fun z=>BC a b z g k;let o:=fun z=>BK a b g k z;let t:=nn (fun z=>AE d f z);let e:=nn (fun z=>AF z f u);let r:=nn (fun z=>AO l o z);let n:=nn (fun z=>AR z o u);exact BH a b e g n)))))) (fun c=>(byCases (fun (i:I)=>(by let d:=fun z=>BA a b z g i;let m:=fun z=>BG a b g i z;exact byCases (fun (h:H)=>(by let l:=fun z=>BE a b g h z;exact byCases (fun (j:J)=>(by let e:=fun z=>BB a b z g j;let n:=fun z=>BI a b g j z;let q:=fun z=>BM h i j p z;let s:=fun z=>BQ h i j p z;exact AB c e q)) (fun j=>(by let k:=nn (fun z=>AL j z u);let f:=fun z=>BC a b z g k;let o:=fun z=>BK a b g k z;let r:=fun z=>BO h i k p z;let t:=fun z=>BW h i k p z;exact AC c f r)))) (fun h=>(byCases (fun (n:N)=>(by let e:=fun z=>BH a b z g n;let j:=fun z=>BI a b g z n;let q:=nn (fun z=>AB c e z);let s:=nn (fun z=>AD d e z);let f:=nn (fun z=>AF e z u);let k:=nn (fun z=>AL j z u);let o:=fun z=>AU a b f g k z;exact BC a b f g k)) (fun n=>(by let s:=nn (fun z=>AP m n z);let o:=nn (fun z=>AR n z u);let f:=fun z=>BJ a b z g o;let k:=fun z=>BK a b g z o;let r:=nn (fun z=>AC c f z);let t:=nn (fun z=>AE d f z);let e:=nn (fun z=>AF z f u);let j:=nn (fun z=>AL z k u);exact BB a b e g j)))))) (fun i=>(byCases (fun (n:N)=>(by let e:=fun z=>BH a b z g n;let j:=fun z=>BI a b g z n;let q:=nn (fun z=>AB c e z);let f:=nn (fun z=>AF e z u);let s:=nn (fun z=>AJ i j z);let k:=nn (fun z=>AL j z u);let o:=fun z=>AU a b f g k z;exact BC a b f g k)) (fun n=>(by let o:=nn (fun z=>AR n z u);let f:=fun z=>BJ a b z g o;let k:=fun z=>BK a b g z o;let r:=nn (fun z=>AC c f z);let e:=nn (fun z=>AF z f u);let t:=nn (fun z=>AK i k z);let j:=nn (fun z=>AL z k u);exact BB a b e g j)))))))))) (fun p=>(byCases (fun (u:U)=>(byCases (fun (e:E)=>(by let j:=fun z=>BB a b e g z;let n:=fun z=>BH a b e g z;exact byCases (fun (f:F)=>(by let k:=fun z=>BC a b f g z;let o:=fun z=>BJ a b f g z;exact byCases (fun (c:C)=>(by let h:=fun z=>AZ a b c g z;let l:=fun z=>BD a b c g z;let q:=fun z=>CA c e f z u;let r:=fun z=>CC c e f z u;let i:=nn (fun z=>AG h z p);exact AH h j q)) (fun c=>(by let d:=nn (fun z=>AA c z p);let i:=fun z=>BA a b d g z;let m:=fun z=>BF a b d g z;let s:=fun z=>CI d e f z u;let t:=fun z=>CL d e f z u;let h:=nn (fun z=>AG z i p);exact AJ i j s)))) (fun f=>(byCases (fun (h:H)=>(by let c:=fun z=>AZ a b z g h;let l:=fun z=>BE a b g h z;let d:=nn (fun z=>AA c z p);let r:=nn (fun z=>AC c f z);let m:=nn (fun z=>AM l z p);let q:=nn (fun z=>AN l n z);let i:=fun z=>AS a b d g z m;exact BF a b d g m)) (fun h=>(by let i:=nn (fun z=>AG h z p);let q:=nn (fun z=>AH h j z);let d:=fun z=>BA a b z g i;let m:=fun z=>BG a b g i z;let c:=nn (fun z=>AA z d p);let t:=nn (fun z=>AE d f z);let l:=nn (fun z=>AM z m p);let s:=nn (fun z=>AP m n z);exact BD a b c g l)))))) (fun e=>(byCases (fun (k:K)=>(by let f:=fun z=>BC a b z g k;let o:=fun z=>BK a b g k z;exact byCases (fun (j:J)=>(by let n:=fun z=>BI a b g j z;exact byCases (fun (h:H)=>(by let c:=fun z=>AZ a b z g h;let l:=fun z=>BE a b g h z;let q:=fun z=>CB h j k z u;let r:=fun z=>CD h j k z u;let d:=nn (fun z=>AA c z p);exact AB c e q)) (fun h=>(by let i:=nn (fun z=>AG h z p);let d:=fun z=>BA a b z g i;let m:=fun z=>BG a b g i z;let s:=fun z=>CJ i j k z u;let t:=fun z=>CM i j k z u;let c:=nn (fun z=>AA z d p);exact AD d e s)))) (fun j=>(byCases (fun (l:L)=>(by let c:=fun z=>BD a b z g l;let h:=fun z=>BE a b g z l;let d:=nn (fun z=>AA c z p);let q:=nn (fun z=>AB c e z);let r:=nn (fun z=>AC c f z);let i:=nn (fun z=>AG h z p);let m:=fun z=>AS a b d g i z;exact BA a b d g i)) (fun l=>(by let m:=nn (fun z=>AM l z p);let r:=nn (fun z=>AO l o z);let d:=fun z=>BF a b z g m;let i:=fun z=>BG a b g z m;let c:=nn (fun z=>AA z d p);let s:=nn (fun z=>AD d e z);let t:=nn (fun z=>AE d f z);let h:=nn (fun z=>AG z i p);exact AZ a b c g h)))))) (fun k=>(byCases (fun (l:L)=>(by let c:=fun z=>BD a b z g l;let h:=fun z=>BE a b g z l;let d:=nn (fun z=>AA c z p);let q:=nn (fun z=>AB c e z);let i:=nn (fun z=>AG h z p);let r:=nn (fun z=>AI h k z);let m:=fun z=>AS a b d g i z;exact BA a b d g i)) (fun l=>(by let m:=nn (fun z=>AM l z p);let d:=fun z=>BF a b z g m;let i:=fun z=>BG a b g z m;let c:=nn (fun z=>AA z d p);let s:=nn (fun z=>AD d e z);let h:=nn (fun z=>AG z i p);let t:=nn (fun z=>AK i k z);exact AZ a b c g h)))))))) (fun u=>(byCases (fun (c:C)=>(by let h:=fun z=>AZ a b c g z;let l:=fun z=>BD a b c g z;let i:=nn (fun z=>AG h z p);let m:=nn (fun z=>AM l z p);let d:=fun z=>AS a b z g i m;exact BG a b g i m)) (fun c=>(by let d:=nn (fun z=>AA c z p);let i:=fun z=>BA a b d g z;let m:=fun z=>BF a b d g z;let h:=nn (fun z=>AG z i p);let l:=nn (fun z=>AM z m p);exact BE a b g h l)))))))
private noncomputable def perm7 (f : Fin 7 → Fin 7) (hf : Function.Injective f) : Equiv.Perm (Fin 7) :=
 Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
private theorem spi (Γ : SimpleGraph (Fin 7)) (h4 : Γ.CliqueFree 4) (h3 : Γᶜ.CliqueFree 3) (h0 : Γ.Adj 0 1) (h1 : Γ.Adj 0 2) (h6 : Γ.Adj 1 2) (h7 : Γ.Adj 1 3) (h11 : Γ.Adj 2 3) : ∃ f : Equiv.Perm (Fin 7), SPI Γ f := by
 classical
 by_contra hn
 let A : Prop := Γ.Adj 0 1
 let B : Prop := Γ.Adj 0 2
 let C : Prop := Γ.Adj 0 3
 let D : Prop := Γ.Adj 0 4
 let E : Prop := Γ.Adj 0 5
 let F : Prop := Γ.Adj 0 6
 let G : Prop := Γ.Adj 1 2
 let H : Prop := Γ.Adj 1 3
 let I : Prop := Γ.Adj 1 4
 let J : Prop := Γ.Adj 1 5
 let K : Prop := Γ.Adj 1 6
 let L : Prop := Γ.Adj 2 3
 let M : Prop := Γ.Adj 2 4
 let N : Prop := Γ.Adj 2 5
 let O : Prop := Γ.Adj 2 6
 let P : Prop := Γ.Adj 3 4
 let Q : Prop := Γ.Adj 3 5
 let R : Prop := Γ.Adj 3 6
 let S : Prop := Γ.Adj 4 5
 let T : Prop := Γ.Adj 4 6
 let U : Prop := Γ.Adj 5 6
 let AA:=no3 Γ h3 ⟨![0,3,4],by decide⟩
 let AB:=no3 Γ h3 ⟨![0,3,5],by decide⟩
 let AC:=no3 Γ h3 ⟨![0,3,6],by decide⟩
 let AD:=no3 Γ h3 ⟨![0,4,5],by decide⟩
 let AE:=no3 Γ h3 ⟨![0,4,6],by decide⟩
 let AF:=no3 Γ h3 ⟨![0,5,6],by decide⟩
 let AG:=no3 Γ h3 ⟨![1,4,5],by decide⟩
 let AH:=no3 Γ h3 ⟨![1,4,6],by decide⟩
 let AI:=no3 Γ h3 ⟨![1,5,6],by decide⟩
 let AJ:=no3 Γ h3 ⟨![2,4,5],by decide⟩
 let AK:=no3 Γ h3 ⟨![2,4,6],by decide⟩
 let AL:=no3 Γ h3 ⟨![2,5,6],by decide⟩
 let AM:=no3 Γ h3 ⟨![3,4,5],by decide⟩
 let AN:=no3 Γ h3 ⟨![3,4,6],by decide⟩
 let AO:=no3 Γ h3 ⟨![3,5,6],by decide⟩
 let AP:=no3 Γ h3 ⟨![4,5,6],by decide⟩
 let AQ:=no4 Γ h4 ⟨![0,1,2,4],by decide⟩
 let AR:=no4 Γ h4 ⟨![0,1,2,5],by decide⟩
 let AS:=no4 Γ h4 ⟨![0,1,2,6],by decide⟩
 let AT:=no4 Γ h4 ⟨![0,1,4,5],by decide⟩
 let AU:=no4 Γ h4 ⟨![0,1,4,6],by decide⟩
 let AV:=no4 Γ h4 ⟨![0,1,5,6],by decide⟩
 let AW:=no4 Γ h4 ⟨![0,2,4,5],by decide⟩
 let AX:=no4 Γ h4 ⟨![0,2,4,6],by decide⟩
 let AY:=no4 Γ h4 ⟨![0,2,5,6],by decide⟩
 let AZ:=no4 Γ h4 ⟨![0,4,5,6],by decide⟩
 let BA:=no4 Γ h4 ⟨![1,2,3,4],by decide⟩
 let BB:=no4 Γ h4 ⟨![1,2,3,5],by decide⟩
 let BC:=no4 Γ h4 ⟨![1,2,3,6],by decide⟩
 let BD:=no4 Γ h4 ⟨![1,3,4,5],by decide⟩
 let BE:=no4 Γ h4 ⟨![1,3,4,6],by decide⟩
 let BF:=no4 Γ h4 ⟨![1,3,5,6],by decide⟩
 let BG:=no4 Γ h4 ⟨![2,3,4,5],by decide⟩
 let BH:=no4 Γ h4 ⟨![2,3,4,6],by decide⟩
 let BI:=no4 Γ h4 ⟨![2,3,5,6],by decide⟩
 let BJ:=no4 Γ h4 ⟨![3,4,5,6],by decide⟩
 have BK (a:A) (b:B) (e:E) (f:F) (h:H) (k:K) (m:M) (n:N) (p:P) (r:R) (s:S) : False := hn ⟨perm7 ![0,1,6,3,2,5,4] (by decide),⟨a,f,k,h,(Γ.adj_symm r),b,e,n,m,(Γ.adj_symm s),p⟩⟩
 have BL (a:A) (b:B) (e:E) (f:F) (i:I) (j:J) (l:L) (o:O) (p:P) (r:R) (s:S) : False := hn ⟨perm7 ![0,1,5,4,2,6,3] (by decide),⟨a,e,j,i,(Γ.adj_symm s),b,f,o,l,(Γ.adj_symm r),(Γ.adj_symm p)⟩⟩
 have BM (a:A) (b:B) (d:D) (f:F) (h:H) (k:K) (m:M) (n:N) (q:Q) (r:R) (s:S) : False := hn ⟨perm7 ![0,1,6,3,2,4,5] (by decide),⟨a,f,k,h,(Γ.adj_symm r),b,d,m,n,s,q⟩⟩
 have BN (a:A) (b:B) (d:D) (f:F) (i:I) (j:J) (l:L) (o:O) (q:Q) (r:R) (s:S) : False := hn ⟨perm7 ![0,1,4,5,2,6,3] (by decide),⟨a,d,i,j,s,b,f,o,l,(Γ.adj_symm r),(Γ.adj_symm q)⟩⟩
 have BO (a:A) (b:B) (e:E) (f:F) (i:I) (k:K) (l:L) (n:N) (p:P) (q:Q) (t:T) : False := hn ⟨perm7 ![0,1,6,4,2,5,3] (by decide),⟨a,f,k,i,(Γ.adj_symm t),b,e,n,l,(Γ.adj_symm q),(Γ.adj_symm p)⟩⟩
 have BP (a:A) (b:B) (e:E) (f:F) (h:H) (j:J) (m:M) (o:O) (p:P) (q:Q) (t:T) : False := hn ⟨perm7 ![0,1,5,3,2,6,4] (by decide),⟨a,e,j,h,(Γ.adj_symm q),b,f,o,m,(Γ.adj_symm t),p⟩⟩
 have BQ (a:A) (b:B) (d:D) (e:E) (i:I) (k:K) (l:L) (n:N) (q:Q) (r:R) (t:T) : False := hn ⟨perm7 ![0,1,4,6,2,5,3] (by decide),⟨a,d,i,k,t,b,e,n,l,(Γ.adj_symm q),(Γ.adj_symm r)⟩⟩
 have BR (a:A) (b:B) (d:D) (e:E) (h:H) (j:J) (m:M) (o:O) (q:Q) (r:R) (t:T) : False := hn ⟨perm7 ![0,1,5,3,2,4,6] (by decide),⟨a,e,j,h,(Γ.adj_symm q),b,d,m,o,t,r⟩⟩
 have BS (a:A) (d:D) (f:F) (g:G) (h:H) (k:K) (l:L) (n:N) (q:Q) (s:S) (t:T) : False := hn ⟨perm7 ![1,0,6,4,2,3,5] (by decide),⟨(Γ.adj_symm a),k,f,d,(Γ.adj_symm t),g,h,l,n,q,s⟩⟩
 have BT (b:B) (d:D) (f:F) (g:G) (h:H) (j:J) (l:L) (o:O) (q:Q) (s:S) (t:T) : False := hn ⟨perm7 ![2,0,6,4,1,3,5] (by decide),⟨(Γ.adj_symm b),o,f,d,(Γ.adj_symm t),(Γ.adj_symm g),l,h,j,q,s⟩⟩
 have BU (a:A) (b:B) (f:F) (g:G) (k:K) (l:L) (n:N) (p:P) (q:Q) (s:S) (t:T) : False := hn ⟨perm7 ![2,0,1,6,3,5,4] (by decide),⟨(Γ.adj_symm b),(Γ.adj_symm g),a,f,k,l,n,q,p,(Γ.adj_symm s),(Γ.adj_symm t)⟩⟩
 have BV (a:A) (b:B) (f:F) (g:G) (h:H) (j:J) (o:O) (p:P) (q:Q) (s:S) (t:T) : False := hn ⟨perm7 ![1,0,2,6,3,5,4] (by decide),⟨(Γ.adj_symm a),g,b,f,o,h,j,q,p,(Γ.adj_symm s),(Γ.adj_symm t)⟩⟩
 have BW (b:B) (d:D) (e:E) (g:G) (h:H) (k:K) (l:L) (n:N) (r:R) (s:S) (t:T) : False := hn ⟨perm7 ![2,0,5,4,1,3,6] (by decide),⟨(Γ.adj_symm b),n,e,d,(Γ.adj_symm s),(Γ.adj_symm g),l,h,k,r,t⟩⟩
 have BX (a:A) (d:D) (e:E) (g:G) (h:H) (j:J) (l:L) (o:O) (r:R) (s:S) (t:T) : False := hn ⟨perm7 ![1,0,5,4,2,3,6] (by decide),⟨(Γ.adj_symm a),j,e,d,(Γ.adj_symm s),g,h,l,o,r,t⟩⟩
 have BY (a:A) (b:B) (e:E) (g:G) (h:H) (k:K) (n:N) (p:P) (r:R) (s:S) (t:T) : False := hn ⟨perm7 ![1,0,2,5,3,6,4] (by decide),⟨(Γ.adj_symm a),g,b,e,n,h,k,r,p,(Γ.adj_symm t),(Γ.adj_symm s)⟩⟩
 have BZ (a:A) (b:B) (e:E) (g:G) (j:J) (l:L) (o:O) (p:P) (r:R) (s:S) (t:T) : False := hn ⟨perm7 ![2,0,1,5,3,6,4] (by decide),⟨(Γ.adj_symm b),(Γ.adj_symm g),a,e,j,l,o,r,p,(Γ.adj_symm t),(Γ.adj_symm s)⟩⟩
 have CA (a:A) (b:B) (d:D) (f:F) (j:J) (k:K) (l:L) (m:M) (p:P) (q:Q) (u:U) : False := hn ⟨perm7 ![0,1,6,5,2,4,3] (by decide),⟨a,f,k,j,(Γ.adj_symm u),b,d,m,l,(Γ.adj_symm p),(Γ.adj_symm q)⟩⟩
 have CB (a:A) (b:B) (d:D) (f:F) (h:H) (i:I) (n:N) (o:O) (p:P) (q:Q) (u:U) : False := hn ⟨perm7 ![0,1,4,3,2,6,5] (by decide),⟨a,d,i,h,(Γ.adj_symm p),b,f,o,n,(Γ.adj_symm u),q⟩⟩
 have CC (a:A) (b:B) (d:D) (e:E) (j:J) (k:K) (l:L) (m:M) (p:P) (r:R) (u:U) : False := hn ⟨perm7 ![0,1,5,6,2,4,3] (by decide),⟨a,e,j,k,u,b,d,m,l,(Γ.adj_symm p),(Γ.adj_symm r)⟩⟩
 have CD (a:A) (b:B) (d:D) (e:E) (h:H) (i:I) (n:N) (o:O) (p:P) (r:R) (u:U) : False := hn ⟨perm7 ![0,1,4,3,2,5,6] (by decide),⟨a,d,i,h,(Γ.adj_symm p),b,e,n,o,u,r⟩⟩
 have CE (a:A) (e:E) (f:F) (g:G) (h:H) (k:K) (l:L) (m:M) (p:P) (s:S) (u:U) : False := hn ⟨perm7 ![1,0,6,5,2,3,4] (by decide),⟨(Γ.adj_symm a),k,f,e,(Γ.adj_symm u),g,h,l,m,p,(Γ.adj_symm s)⟩⟩
 have CF (b:B) (e:E) (f:F) (g:G) (h:H) (i:I) (l:L) (o:O) (p:P) (s:S) (u:U) : False := hn ⟨perm7 ![2,0,6,5,1,3,4] (by decide),⟨(Γ.adj_symm b),o,f,e,(Γ.adj_symm u),(Γ.adj_symm g),l,h,i,p,(Γ.adj_symm s)⟩⟩
 have CG (a:A) (b:B) (f:F) (g:G) (k:K) (l:L) (m:M) (p:P) (q:Q) (s:S) (u:U) : False := hn ⟨perm7 ![2,0,1,6,3,4,5] (by decide),⟨(Γ.adj_symm b),(Γ.adj_symm g),a,f,k,l,m,p,q,s,(Γ.adj_symm u)⟩⟩
 have CH (a:A) (b:B) (f:F) (g:G) (h:H) (i:I) (o:O) (p:P) (q:Q) (s:S) (u:U) : False := hn ⟨perm7 ![1,0,2,6,3,4,5] (by decide),⟨(Γ.adj_symm a),g,b,f,o,h,i,p,q,s,(Γ.adj_symm u)⟩⟩
 have CI (b:B) (d:D) (e:E) (g:G) (h:H) (k:K) (l:L) (m:M) (r:R) (s:S) (u:U) : False := hn ⟨perm7 ![2,0,4,5,1,3,6] (by decide),⟨(Γ.adj_symm b),m,d,e,s,(Γ.adj_symm g),l,h,k,r,u⟩⟩
 have CJ (a:A) (d:D) (e:E) (g:G) (h:H) (i:I) (l:L) (o:O) (r:R) (s:S) (u:U) : False := hn ⟨perm7 ![1,0,4,5,2,3,6] (by decide),⟨(Γ.adj_symm a),i,d,e,s,g,h,l,o,r,u⟩⟩
 have CK (a:A) (b:B) (d:D) (g:G) (h:H) (k:K) (m:M) (q:Q) (r:R) (s:S) (u:U) : False := hn ⟨perm7 ![1,0,2,4,3,6,5] (by decide),⟨(Γ.adj_symm a),g,b,d,m,h,k,r,q,(Γ.adj_symm u),s⟩⟩
 have CL (a:A) (b:B) (d:D) (g:G) (i:I) (l:L) (o:O) (q:Q) (r:R) (s:S) (u:U) : False := hn ⟨perm7 ![2,0,1,4,3,6,5] (by decide),⟨(Γ.adj_symm b),(Γ.adj_symm g),a,d,i,l,o,r,q,(Γ.adj_symm u),s⟩⟩
 have CM (a:A) (e:E) (f:F) (g:G) (h:H) (j:J) (l:L) (m:M) (p:P) (t:T) (u:U) : False := hn ⟨perm7 ![1,0,5,6,2,3,4] (by decide),⟨(Γ.adj_symm a),j,e,f,u,g,h,l,m,p,(Γ.adj_symm t)⟩⟩
 have CN (b:B) (e:E) (f:F) (g:G) (h:H) (i:I) (l:L) (n:N) (p:P) (t:T) (u:U) : False := hn ⟨perm7 ![2,0,5,6,1,3,4] (by decide),⟨(Γ.adj_symm b),n,e,f,u,(Γ.adj_symm g),l,h,i,p,(Γ.adj_symm t)⟩⟩
 have CO (b:B) (d:D) (f:F) (g:G) (h:H) (j:J) (l:L) (m:M) (q:Q) (t:T) (u:U) : False := hn ⟨perm7 ![2,0,4,6,1,3,5] (by decide),⟨(Γ.adj_symm b),m,d,f,t,(Γ.adj_symm g),l,h,j,q,(Γ.adj_symm u)⟩⟩
 have CP (a:A) (d:D) (f:F) (g:G) (h:H) (i:I) (l:L) (n:N) (q:Q) (t:T) (u:U) : False := hn ⟨perm7 ![1,0,4,6,2,3,5] (by decide),⟨(Γ.adj_symm a),i,d,f,t,g,h,l,n,q,(Γ.adj_symm u)⟩⟩
 have CQ (a:A) (b:B) (e:E) (g:G) (j:J) (l:L) (m:M) (p:P) (r:R) (t:T) (u:U) : False := hn ⟨perm7 ![2,0,1,5,3,4,6] (by decide),⟨(Γ.adj_symm b),(Γ.adj_symm g),a,e,j,l,m,p,r,t,u⟩⟩
 have CR (a:A) (b:B) (e:E) (g:G) (h:H) (i:I) (n:N) (p:P) (r:R) (t:T) (u:U) : False := hn ⟨perm7 ![1,0,2,5,3,4,6] (by decide),⟨(Γ.adj_symm a),g,b,e,n,h,i,p,r,t,u⟩⟩
 have CS (a:A) (b:B) (d:D) (g:G) (h:H) (j:J) (m:M) (q:Q) (r:R) (t:T) (u:U) : False := hn ⟨perm7 ![1,0,2,4,3,5,6] (by decide),⟨(Γ.adj_symm a),g,b,d,m,h,j,q,r,u,t⟩⟩
 have CT (a:A) (b:B) (d:D) (g:G) (i:I) (l:L) (n:N) (q:Q) (r:R) (t:T) (u:U) : False := hn ⟨perm7 ![2,0,1,4,3,5,6] (by decide),⟨(Γ.adj_symm b),(Γ.adj_symm g),a,d,i,l,n,q,r,u,t⟩⟩
 have CU (a:A) (b:B) (e:E) (f:F) (g:G) (h:H) (l:L) (p:P) (s:S) (t:T) (u:U) : False := hn ⟨perm7 ![0,1,2,3,5,6,4] (by decide),⟨a,b,g,h,l,e,f,u,(Γ.adj_symm s),(Γ.adj_symm t),p⟩⟩
 have CV (a:A) (b:B) (d:D) (f:F) (g:G) (h:H) (l:L) (q:Q) (s:S) (t:T) (u:U) : False := hn ⟨perm7 ![0,1,2,3,4,6,5] (by decide),⟨a,b,g,h,l,d,f,t,s,(Γ.adj_symm u),q⟩⟩
 have CW (a:A) (b:B) (f:F) (g:G) (h:H) (l:L) (p:P) (q:Q) (s:S) (t:T) (u:U) : False := hn ⟨perm7 ![3,1,2,0,4,5,6] (by decide),⟨(Γ.adj_symm h),(Γ.adj_symm l),g,(Γ.adj_symm a),(Γ.adj_symm b),p,q,s,t,u,f⟩⟩
 have CX (a:A) (b:B) (d:D) (e:E) (g:G) (h:H) (l:L) (r:R) (s:S) (t:T) (u:U) : False := hn ⟨perm7 ![0,1,2,3,4,5,6] (by decide),⟨a,b,g,h,l,d,e,s,t,u,r⟩⟩
 have CY (a:A) (b:B) (e:E) (g:G) (h:H) (l:L) (p:P) (r:R) (s:S) (t:T) (u:U) : False := hn ⟨perm7 ![3,1,2,0,4,6,5] (by decide),⟨(Γ.adj_symm h),(Γ.adj_symm l),g,(Γ.adj_symm a),(Γ.adj_symm b),p,r,t,s,(Γ.adj_symm u),e⟩⟩
 have CZ (a:A) (b:B) (d:D) (g:G) (h:H) (l:L) (q:Q) (r:R) (s:S) (t:T) (u:U) : False := hn ⟨perm7 ![3,1,2,0,5,6,4] (by decide),⟨(Γ.adj_symm h),(Γ.adj_symm l),g,(Γ.adj_symm a),(Γ.adj_symm b),q,r,u,(Γ.adj_symm s),(Γ.adj_symm t),d⟩⟩
 have a:A:=h0
 have b:B:=h1
 have g:G:=h6
 have h:H:=h7
 have l:L:=h11
 have c:¬C:=fun z=>no4 Γ h4 ⟨![0,1,2,3],by decide⟩ a b z g h l
 exact (byCases (fun (d:D)=>(byCases (fun (q:Q)=>(byCases (fun (f:F)=>(byCases (fun (p:P)=>(byCases (fun (e:E)=>(byCases (fun (r:R)=>(byCases (fun (s:S)=>(byCases (fun (k:K)=>(by let o:=fun z=>AS a b f g k z;exact byCases (fun (m:M)=>(by let i:=fun z=>AQ a b d g z m;let n:=fun z=>AW b d e m z s;let u:=fun z=>CE a e f g h k l m p s z;exact AL n o u)) (fun m=>(by let t:=nn (fun z=>AK m o z);let i:=fun z=>AU a d f z k t;let u:=fun z=>AZ d e f s t z;let n:=fun z=>BS a d f g h k l z q s t;exact AL n o u)))) (fun k=>(byCases (fun (o:O)=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let j:=fun z=>AT a d e i z s;let u:=fun z=>CF b e f g h i l o p s z;exact AI j k u)) (fun i=>(by let t:=nn (fun z=>AH i k z);let m:=fun z=>AX b d f z o t;let u:=fun z=>AZ d e f s t z;let j:=fun z=>BT b d f g h z l o q s t;exact AI j k u)))) (fun o=>(byCases (fun (t:T)=>(by let u:=fun z=>AZ d e f s t z;let j:=nn (fun z=>AI z k u);let n:=nn (fun z=>AL z o u);exact AR a b e g j n)) (fun t=>(by let i:=nn (fun z=>AH z k t);let m:=nn (fun z=>AK z o t);exact AQ a b d g i m)))))))) (fun s=>(byCases (fun (t:T)=>(byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let m:=nn (fun z=>AJ z n s);let i:=fun z=>AQ a b d g z m;let o:=fun z=>AX b d f m z t;let u:=fun z=>CM a e f g h j l m p t z;exact AL n o u)) (fun j=>(by let i:=nn (fun z=>AG z j s);let m:=fun z=>AQ a b d g i z;let k:=fun z=>AU a d f i z t;let u:=nn (fun z=>AI j k z);let n:=nn (fun z=>AJ m z s);let o:=fun z=>AY b e f n z u;exact CN b e f g h i l n p t u)))) (fun t=>(by let u:=nn (fun z=>AP s t z);exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let n:=nn (fun z=>AJ m z s);let o:=nn (fun z=>AK m z t);let j:=fun z=>AR a b e g z n;let k:=fun z=>AS a b f g z o;exact AY b e f n o u)) (fun i=>(by let j:=nn (fun z=>AG i z s);let k:=nn (fun z=>AH i z t);let n:=fun z=>AR a b e g j z;let o:=fun z=>AS a b f g k z;exact AV a e f j k u)))))))) (fun r=>(byCases (fun (t:T)=>(byCases (fun (u:U)=>(by let s:=fun z=>AZ d e f z t u;exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let k:=fun z=>AU a d f i z t;let n:=fun z=>CN b e f g h i l z p t u;exact AJ m n s)) (fun i=>(by let j:=nn (fun z=>AG i z s);let n:=fun z=>AR a b e g j z;let k:=fun z=>AV a e f j z u;let m:=fun z=>CM a e f g h j l z p t u;exact AJ m n s)))) (fun u=>(byCases (fun (k:K)=>(by let o:=fun z=>AS a b f g k z;let i:=fun z=>AU a d f z k t;let n:=nn (fun z=>AL z o u);let j:=fun z=>AR a b e g z n;let s:=fun z=>BS a d f g h k l n q z t;exact AG i j s)) (fun k=>(by let j:=nn (fun z=>AI z k u);let n:=fun z=>AR a b e g j z;let o:=nn (fun z=>AL n z u);let m:=fun z=>AX b d f z o t;let s:=fun z=>BT b d f g h j l o q z t;exact AJ m n s)))))) (fun t=>(byCases (fun (u:U)=>(byCases (fun (k:K)=>(by let o:=fun z=>AS a b f g k z;let j:=fun z=>AV a e f z k u;let m:=nn (fun z=>AK z o t);let i:=fun z=>AQ a b d g z m;let s:=fun z=>CE a e f g h k l m p z u;exact AG i j s)) (fun k=>(by let i:=nn (fun z=>AH z k t);let m:=fun z=>AQ a b d g i z;let o:=nn (fun z=>AK m z t);let n:=fun z=>AY b e f z o u;let s:=fun z=>CF b e f g h i l o p z u;exact AJ m n s)))) (fun u=>(by let s:=nn (fun z=>AP z t u);exact byCases (fun (k:K)=>(by let o:=fun z=>AS a b f g k z;let m:=nn (fun z=>AK z o t);let n:=nn (fun z=>AL z o u);let i:=fun z=>AQ a b d g z m;let j:=fun z=>AR a b e g z n;exact AW b d e m n s)) (fun k=>(by let i:=nn (fun z=>AH z k t);let j:=nn (fun z=>AI z k u);let m:=fun z=>AQ a b d g i z;let n:=fun z=>AR a b e g j z;exact AT a d e i j s)))))))))) (fun e=>(byCases (fun (s:S)=>(byCases (fun (u:U)=>(by let t:=fun z=>CV a b d f g h l q s z u;exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let j:=fun z=>BD h i z p q s;let o:=fun z=>CH a b f g h i z p q s u;exact AK m o t)) (fun i=>(by let k:=nn (fun z=>AH i z t);let o:=fun z=>AS a b f g k z;let m:=fun z=>CG a b f g k l z p q s u;exact AK m o t)))) (fun u=>(byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;let i:=fun z=>BD h z j p q s;let o:=nn (fun z=>AL n z u);let k:=fun z=>AS a b f g z o;let t:=fun z=>BT b d f g h j l o q s z;exact AH i k t)) (fun j=>(by let k:=nn (fun z=>AI j z u);let o:=fun z=>AS a b f g k z;let n:=nn (fun z=>AL z o u);let m:=fun z=>BG l z n p q s;let t:=fun z=>BS a d f g h k l n q s z;exact AK m o t)))))) (fun s=>(byCases (fun (u:U)=>(byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;let m:=nn (fun z=>AJ z n s);let i:=fun z=>AQ a b d g z m;let k:=fun z=>CA a b d f j z l m p q u;let t:=fun z=>CO b d f g h j l m q z u;exact AH i k t)) (fun j=>(by let i:=nn (fun z=>AG z j s);let m:=fun z=>AQ a b d g i z;let n:=nn (fun z=>AJ m z s);let o:=fun z=>CB a b d f h i n z p q u;let t:=fun z=>CP a d f g h i l n q z u;exact AK m o t)))) (fun u=>(by let t:=nn (fun z=>AP s z u);exact byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;let m:=nn (fun z=>AJ z n s);let o:=nn (fun z=>AL n z u);let i:=fun z=>AQ a b d g z m;let k:=fun z=>AS a b f g z o;exact AX b d f m o t)) (fun j=>(by let i:=nn (fun z=>AG z j s);let k:=nn (fun z=>AI j z u);let m:=fun z=>AQ a b d g i z;let o:=fun z=>AS a b f g k z;exact AU a d f i k t)))))))))) (fun p=>(byCases (fun (r:R)=>(byCases (fun (s:S)=>(byCases (fun (t:T)=>(by let u:=fun z=>CV a b d f g h l q s t z;exact byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;let o:=fun z=>BT b d f g h j l z q s t;exact AL n o u)) (fun j=>(by let k:=nn (fun z=>AI j z u);let o:=fun z=>AS a b f g k z;let i:=fun z=>AU a d f z k t;let n:=fun z=>BS a d f g h k l z q s t;exact AL n o u)))) (fun t=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let o:=nn (fun z=>AK m z t);let k:=fun z=>AS a b f g z o;let j:=fun z=>BN a b d f i z l o q r s;let u:=fun z=>CL a b d g i l o q r s z;exact AI j k u)) (fun i=>(by let k:=nn (fun z=>AH i z t);let o:=fun z=>AS a b f g k z;let m:=nn (fun z=>AK z o t);let n:=fun z=>BM a b d f h k m z q r s;let u:=fun z=>CK a b d g h k m q r s z;exact AL n o u)))))) (fun s=>(byCases (fun (t:T)=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let k:=fun z=>AU a d f i z t;let n:=nn (fun z=>AJ m z s);let j:=fun z=>BB g h z l n q;let u:=fun z=>CP a d f g h i l n q t z;exact AI j k u)) (fun i=>(by let j:=nn (fun z=>AG i z s);let n:=fun z=>BB g h j l z q;let m:=nn (fun z=>AJ z n s);let o:=fun z=>AX b d f m z t;let u:=fun z=>CO b d f g h j l m q t z;exact AL n o u)))) (fun t=>(by let u:=nn (fun z=>AP s t z);exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let n:=nn (fun z=>AJ m z s);let o:=nn (fun z=>AK m z t);let k:=fun z=>AS a b f g z o;let e:=fun z=>AY b z f n o u;let j:=fun z=>BB g h z l n q;exact BI l n o q r u)) (fun i=>(by let j:=nn (fun z=>AG i z s);let k:=nn (fun z=>AH i z t);let o:=fun z=>AS a b f g k z;let e:=fun z=>AV a z f j k u;let n:=fun z=>BB g h j l z q;exact BF h j k q r u)))))))) (fun r=>(by let t:=nn (fun z=>AN p r z);exact byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;exact byCases (fun (m:M)=>(by let i:=fun z=>AQ a b d g z m;let o:=fun z=>AX b d f m z t;let u:=fun z=>CO b d f g h j l m q t z;exact AL n o u)) (fun m=>(by let s:=nn (fun z=>AJ m n z);let o:=fun z=>BT b d f g h j l z q s t;let u:=fun z=>CV a b d f g h l q s t z;exact AL n o u)))) (fun j=>(byCases (fun (n:N)=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let k:=fun z=>AU a d f i z t;let u:=fun z=>CP a d f g h i l n q t z;exact AI j k u)) (fun i=>(by let s:=nn (fun z=>AG i j z);let k:=fun z=>BS a d f g h z l n q s t;let u:=fun z=>CV a b d f g h l q s t z;exact AI j k u)))) (fun n=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let k:=fun z=>AU a d f i z t;let u:=nn (fun z=>AI j k z);let s:=nn (fun z=>AJ m n z);let e:=fun z=>AZ d z f s t u;exact CV a b d f g h l q s t u)) (fun i=>(by let s:=nn (fun z=>AG i j z);let u:=fun z=>CV a b d f g h l q s t z;let k:=nn (fun z=>AI j z u);let o:=nn (fun z=>AL n z u);exact AS a b f g k o)))))))))))) (fun f=>(by let r:=nn (fun z=>AC c f z);exact byCases (fun (e:E)=>(byCases (fun (t:T)=>(byCases (fun (u:U)=>(by let s:=fun z=>CX a b d e g h l r z t u;exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let n:=fun z=>CT a b d g i l z q r t u;exact AJ m n s)) (fun i=>(by let j:=nn (fun z=>AG i z s);let n:=fun z=>AR a b e g j z;let k:=fun z=>BF h j z q r u;let m:=fun z=>CS a b d g h j z q r t u;exact AJ m n s)))) (fun u=>(byCases (fun (k:K)=>(by let o:=fun z=>BC g h k l z r;let n:=nn (fun z=>AL z o u);let j:=fun z=>AR a b e g z n;let i:=fun z=>BQ a b d e z k l n q r t;let s:=fun z=>BW b d e g h k l n r z t;exact AG i j s)) (fun k=>(by let j:=nn (fun z=>AI z k u);let n:=fun z=>AR a b e g j z;let o:=nn (fun z=>AL n z u);let m:=fun z=>BR a b d e h j z o q r t;let s:=fun z=>BX a d e g h j l o r z t;exact AJ m n s)))))) (fun t=>(byCases (fun (u:U)=>(byCases (fun (k:K)=>(by let o:=fun z=>BC g h k l z r;let j:=fun z=>BF h z k q r u;let m:=nn (fun z=>AK z o t);let i:=fun z=>AQ a b d g z m;let s:=fun z=>CI b d e g h k l m r z u;exact AG i j s)) (fun k=>(by let i:=nn (fun z=>AH z k t);let m:=fun z=>AQ a b d g i z;let o:=nn (fun z=>AK m z t);let n:=fun z=>BI l z o q r u;let s:=fun z=>CJ a d e g h i l o r z u;exact AJ m n s)))) (fun u=>(by let s:=nn (fun z=>AP z t u);exact byCases (fun (k:K)=>(by let o:=fun z=>BC g h k l z r;let m:=nn (fun z=>AK z o t);let n:=nn (fun z=>AL z o u);let i:=fun z=>AQ a b d g z m;let j:=fun z=>AR a b e g z n;exact AW b d e m n s)) (fun k=>(by let i:=nn (fun z=>AH z k t);let j:=nn (fun z=>AI z k u);let m:=fun z=>AQ a b d g i z;let n:=fun z=>AR a b e g j z;exact AT a d e i j s)))))))) (fun e=>(by let u:=nn (fun z=>AF e f z);exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;exact byCases (fun (n:N)=>(by let j:=fun z=>BB g h z l n q;let o:=fun z=>BI l n z q r u;let t:=fun z=>CT a b d g i l n q r z u;exact AK m o t)) (fun n=>(by let s:=nn (fun z=>AJ m n z);let o:=fun z=>CL a b d g i l z q r s u;let t:=fun z=>CZ a b d g h l q r s z u;exact AK m o t)))) (fun i=>(byCases (fun (m:M)=>(byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;let k:=fun z=>BF h j z q r u;let t:=fun z=>CS a b d g h j m q r z u;exact AH i k t)) (fun j=>(by let s:=nn (fun z=>AG i j z);let k:=fun z=>CK a b d g h z m q r s u;let t:=fun z=>CZ a b d g h l q r s z u;exact AH i k t)))) (fun m=>(byCases (fun (j:J)=>(by let n:=fun z=>BB g h j l z q;let k:=fun z=>BF h j z q r u;let t:=nn (fun z=>AH i k z);let s:=nn (fun z=>AJ m n z);let p:=fun z=>BJ z q r s t u;exact CZ a b d g h l q r s t u)) (fun j=>(by let s:=nn (fun z=>AG i j z);let t:=fun z=>CZ a b d g h l q r s z u;let k:=nn (fun z=>AH i z t);let o:=nn (fun z=>AK m z t);exact BC g h k l o r)))))))))))) (fun q=>(by let e:=nn (fun z=>AB c z q);exact byCases (fun (r:R)=>(byCases (fun (p:P)=>(byCases (fun (s:S)=>(byCases (fun (u:U)=>(by let t:=fun z=>CX a b d e g h l r s z u;exact byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let j:=fun z=>AT a d e i z s;let o:=fun z=>CJ a d e g h i l z r s u;exact AK m o t)) (fun i=>(by let k:=nn (fun z=>AH i z t);let o:=fun z=>BC g h k l z r;let m:=fun z=>CI b d e g h k l z r s u;exact AK m o t)))) (fun u=>(byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let i:=fun z=>AT a d e z j s;let o:=nn (fun z=>AL n z u);let k:=fun z=>BC g h z l o r;let t:=fun z=>BX a d e g h j l o r s z;exact AH i k t)) (fun j=>(by let k:=nn (fun z=>AI j z u);let o:=fun z=>BC g h k l z r;let n:=nn (fun z=>AL z o u);let m:=fun z=>AW b d e z n s;let t:=fun z=>BW b d e g h k l n r s z;exact AK m o t)))))) (fun s=>(byCases (fun (u:U)=>(byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let m:=nn (fun z=>AJ z n s);let i:=fun z=>AQ a b d g z m;let k:=fun z=>CC a b d e j z l m p r u;let t:=fun z=>CQ a b e g j l m p r z u;exact AH i k t)) (fun j=>(by let i:=nn (fun z=>AG z j s);let m:=fun z=>AQ a b d g i z;let n:=nn (fun z=>AJ m z s);let o:=fun z=>CD a b d e h i n z p r u;let t:=fun z=>CR a b e g h i n p r z u;exact AK m o t)))) (fun u=>(by let t:=nn (fun z=>AP s z u);exact byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let m:=nn (fun z=>AJ z n s);let o:=nn (fun z=>AL n z u);let i:=fun z=>AQ a b d g z m;let f:=fun z=>AX b d z m o t;let k:=fun z=>BC g h z l o r;exact BH l m o p r t)) (fun j=>(by let i:=nn (fun z=>AG z j s);let k:=nn (fun z=>AI j z u);let m:=fun z=>AQ a b d g i z;let f:=fun z=>AU a d z i k t;let o:=fun z=>BC g h k l z r;exact BE h i k p r t)))))))) (fun p=>(by let s:=nn (fun z=>AM p q z);exact byCases (fun (k:K)=>(by let o:=fun z=>BC g h k l z r;exact byCases (fun (m:M)=>(by let i:=fun z=>AQ a b d g z m;let n:=fun z=>AW b d e m z s;let u:=fun z=>CI b d e g h k l m r s z;exact AL n o u)) (fun m=>(by let t:=nn (fun z=>AK m o z);let n:=fun z=>BW b d e g h k l z r s t;let u:=fun z=>CX a b d e g h l r s t z;exact AL n o u)))) (fun k=>(byCases (fun (o:O)=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let j:=fun z=>AT a d e i z s;let u:=fun z=>CJ a d e g h i l o r s z;exact AI j k u)) (fun i=>(by let t:=nn (fun z=>AH i k z);let j:=fun z=>BX a d e g h z l o r s t;let u:=fun z=>CX a b d e g h l r s t z;exact AI j k u)))) (fun o=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;let j:=fun z=>AT a d e i z s;let u:=nn (fun z=>AI j k z);let t:=nn (fun z=>AK m o z);let f:=fun z=>AZ d e z s t u;exact CX a b d e g h l r s t u)) (fun i=>(by let t:=nn (fun z=>AH i k z);let u:=fun z=>CX a b d e g h l r s t z;let j:=nn (fun z=>AI z k u);let n:=nn (fun z=>AL z o u);exact AR a b e g j n)))))))))) (fun r=>(by let f:=nn (fun z=>AC c z r);let u:=nn (fun z=>AO q r z);exact byCases (fun (p:P)=>(byCases (fun (i:I)=>(by let m:=fun z=>AQ a b d g i z;exact byCases (fun (n:N)=>(by let j:=fun z=>AR a b e g z n;let o:=fun z=>AY b e f n z u;let t:=fun z=>CN b e f g h i l n p z u;exact AK m o t)) (fun n=>(by let s:=nn (fun z=>AJ m n z);let j:=fun z=>AT a d e i z s;let t:=fun z=>AZ d e f s z u;let o:=fun z=>CF b e f g h i l z p s u;exact AK m o t)))) (fun i=>(byCases (fun (m:M)=>(byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let k:=fun z=>AV a e f j z u;let t:=fun z=>CM a e f g h j l m p z u;exact AH i k t)) (fun j=>(by let s:=nn (fun z=>AG i j z);let n:=fun z=>AW b d e m z s;let t:=fun z=>AZ d e f s z u;let k:=fun z=>CE a e f g h z l m p s u;exact AH i k t)))) (fun m=>(byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let k:=fun z=>AV a e f j z u;let t:=nn (fun z=>AH i k z);let s:=nn (fun z=>AJ m n z);exact AZ d e f s t u)) (fun j=>(by let s:=nn (fun z=>AG i j z);let t:=fun z=>AZ d e f s z u;let k:=nn (fun z=>AH i z t);let o:=nn (fun z=>AK m z t);exact AS a b f g k o)))))))) (fun p=>(by let s:=nn (fun z=>AM p q z);let t:=nn (fun z=>AN p r z);exact AZ d e f s t u)))))))) (fun d=>(by let p:=nn (fun z=>AA c d z);exact byCases (fun (e:E)=>(byCases (fun (f:F)=>(byCases (fun (s:S)=>(byCases (fun (t:T)=>(by let u:=fun z=>CU a b e f g h l p s t z;exact byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;let o:=nn (fun z=>AL n z u);let k:=fun z=>AS a b f g z o;let q:=fun z=>BV a b f g h j o p z s t;let r:=fun z=>BZ a b e g j l o p z s t;exact AO q r u)) (fun j=>(by let k:=nn (fun z=>AI j z u);let o:=fun z=>AS a b f g k z;let n:=nn (fun z=>AL z o u);let q:=fun z=>BU a b f g k l n p z s t;let r:=fun z=>BY a b e g h k n p z s t;exact AO q r u)))) (fun t=>(byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let o:=nn (fun z=>AK m z t);let k:=fun z=>AS a b f g z o;let u:=fun z=>CF b e f g h i l o p s z;let j:=nn (fun z=>AI z k u);let n:=fun z=>AR a b e g j z;let q:=fun z=>BD h i j p z s;let r:=fun z=>BL a b e f i j l o p z s;exact AO q r u)) (fun i=>(by let k:=nn (fun z=>AH i z t);let o:=fun z=>AS a b f g k z;let m:=nn (fun z=>AK z o t);let u:=fun z=>CE a e f g h k l m p s z;let n:=nn (fun z=>AL z o u);let j:=fun z=>AR a b e g z n;let q:=fun z=>BG l m n p z s;let r:=fun z=>BK a b e f h k m n p z s;exact AO q r u)))))) (fun s=>(byCases (fun (t:T)=>(byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let n:=nn (fun z=>AJ m z s);let j:=fun z=>AR a b e g z n;let u:=fun z=>CN b e f g h i l n p t z;let k:=nn (fun z=>AI j z u);let o:=fun z=>AS a b f g k z;let r:=fun z=>BE h i k p z t;let q:=fun z=>BO a b e f i k l n p z t;exact AO q r u)) (fun i=>(by let j:=nn (fun z=>AG i z s);let n:=fun z=>AR a b e g j z;let m:=nn (fun z=>AJ z n s);let u:=fun z=>CM a e f g h j l m p t z;let o:=nn (fun z=>AL n z u);let k:=fun z=>AS a b f g z o;let r:=fun z=>BH l m o p z t;let q:=fun z=>BP a b e f h j m o p z t;exact AO q r u)))) (fun t=>(by let u:=nn (fun z=>AP s t z);exact byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let n:=nn (fun z=>AJ m z s);let o:=nn (fun z=>AK m z t);let j:=fun z=>AR a b e g z n;let k:=fun z=>AS a b f g z o;exact AY b e f n o u)) (fun i=>(by let j:=nn (fun z=>AG i z s);let k:=nn (fun z=>AH i z t);let n:=fun z=>AR a b e g j z;let o:=fun z=>AS a b f g k z;exact AV a e f j k u)))))))) (fun f=>(by let r:=nn (fun z=>AC c f z);let t:=nn (fun z=>AE d f z);exact byCases (fun (j:J)=>(by let n:=fun z=>AR a b e g j z;exact byCases (fun (m:M)=>(by let i:=fun z=>BA g h z l m p;let o:=fun z=>BH l m z p r t;let u:=fun z=>CQ a b e g j l m p r t z;exact AL n o u)) (fun m=>(by let s:=nn (fun z=>AJ m n z);let o:=fun z=>BZ a b e g j l z p r s t;let u:=fun z=>CY a b e g h l p r s t z;exact AL n o u)))) (fun j=>(byCases (fun (n:N)=>(byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let k:=fun z=>BE h i z p r t;let u:=fun z=>CR a b e g h i n p r t z;exact AI j k u)) (fun i=>(by let s:=nn (fun z=>AG i j z);let k:=fun z=>BY a b e g h z n p r s t;let u:=fun z=>CY a b e g h l p r s t z;exact AI j k u)))) (fun n=>(byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let k:=fun z=>BE h i z p r t;let u:=nn (fun z=>AI j k z);let s:=nn (fun z=>AJ m n z);let q:=fun z=>BJ p z r s t u;exact CY a b e g h l p r s t u)) (fun i=>(by let s:=nn (fun z=>AG i j z);let u:=fun z=>CY a b e g h l p r s t z;let k:=nn (fun z=>AI j z u);let o:=nn (fun z=>AL n z u);exact BC g h k l o r)))))))))) (fun e=>(by let q:=nn (fun z=>AB c e z);let s:=nn (fun z=>AD d e z);exact byCases (fun (f:F)=>(byCases (fun (k:K)=>(by let o:=fun z=>AS a b f g k z;exact byCases (fun (m:M)=>(by let i:=fun z=>BA g h z l m p;let n:=fun z=>BG l m z p q s;let u:=fun z=>CG a b f g k l m p q s z;exact AL n o u)) (fun m=>(by let t:=nn (fun z=>AK m o z);let n:=fun z=>BU a b f g k l z p q s t;let u:=fun z=>CW a b f g h l p q s t z;exact AL n o u)))) (fun k=>(byCases (fun (o:O)=>(byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let j:=fun z=>BD h i z p q s;let u:=fun z=>CH a b f g h i o p q s z;exact AI j k u)) (fun i=>(by let t:=nn (fun z=>AH i k z);let j:=fun z=>BV a b f g h z o p q s t;let u:=fun z=>CW a b f g h l p q s t z;exact AI j k u)))) (fun o=>(byCases (fun (i:I)=>(by let m:=fun z=>BA g h i l z p;let j:=fun z=>BD h i z p q s;let u:=nn (fun z=>AI j k z);let t:=nn (fun z=>AK m o z);let r:=fun z=>BJ p q z s t u;exact CW a b f g h l p q s t u)) (fun i=>(by let t:=nn (fun z=>AH i k z);let u:=fun z=>CW a b f g h l p q s t z;let j:=nn (fun z=>AI z k u);let n:=nn (fun z=>AL z o u);exact BB g h j l n q)))))))) (fun f=>(by let r:=nn (fun z=>AC c f z);let t:=nn (fun z=>AE d f z);let u:=nn (fun z=>AF e f z);exact BJ p q r s t u)))))))
private theorem pull (g : SimpleGraph (Fin 7)) (p : Equiv.Perm (Fin 7)) {n : ℕ}
 (h : g.CliqueFree n) : (g.comap p).CliqueFree n := by
 intro s hs
 apply h (s.map p.toEmbedding)
 refine ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩
 intro x hx y hy hxy
 obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
 obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
 exact hs.isClique hi hj (fun h => hxy (congrArg p h))
private theorem cp (g : SimpleGraph (Fin 7)) (p : Equiv.Perm (Fin 7)) :
 (g.comap p)ᶜ = gᶜ.comap p := by
 ext i j
 simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, ne_eq, p.injective.eq_iff]
end OMA.P_E813C

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1.H1 := by
 classical
 intro H h4 h3
 obtain ⟨f,hf⟩ := OMA.P_E813C.tri H h3
 obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
   (fun i : Fin 3 => Fin.castAdd 4 i) f
   (Fin.castAdd_injective 3 4) f.injective
 have hp0 : p 0 = f 0 := hp 0
 have hp1 : p 1 = f 1 := hp 1
 have hp2 : p 2 = f 2 := hp 2
 let G := H.comap p
 have g4 : G.CliqueFree 4 := OMA.P_E813C.pull H p h4
 have g3 : Gᶜ.CliqueFree 3 := by
   rw [show Gᶜ = Hᶜ.comap p from OMA.P_E813C.cp H p]
   exact OMA.P_E813C.pull Hᶜ p h3
 have gt : G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 1 2 := by
   change H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2)
   simpa only [OMA.P_E813C.TRI,hp0,hp1,hp2] using hf
 obtain ⟨d,hd⟩ := OMA.P_E813C.dia G g4 g3 gt.1 gt.2.1 gt.2.2
 obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair
   (fun i : Fin 4 => Fin.castAdd 3 i) d
   (Fin.castAdd_injective 4 3) d.injective
 have hq0 : q 0 = d 0 := hq 0
 have hq1 : q 1 = d 1 := hq 1
 have hq2 : q 2 = d 2 := hq 2
 have hq3 : q 3 = d 3 := hq 3
 let K := G.comap q
 have k4 : K.CliqueFree 4 := OMA.P_E813C.pull G q g4
 have k3 : Kᶜ.CliqueFree 3 := by
   rw [show Kᶜ = Gᶜ.comap q from OMA.P_E813C.cp G q]
   exact OMA.P_E813C.pull Gᶜ q g3
 have kd : K.Adj 0 1 ∧ K.Adj 0 2 ∧ K.Adj 1 2 ∧ K.Adj 1 3 ∧ K.Adj 2 3 := by
   change G.Adj (q 0) (q 1) ∧ G.Adj (q 0) (q 2) ∧ G.Adj (q 1) (q 2) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 2) (q 3)
   simpa only [OMA.P_E813C.DIA,hq0,hq1,hq2,hq3] using hd
 obtain ⟨r,hr⟩ := OMA.P_E813C.spi K k4 k3 kd.1 kd.2.1 kd.2.2.1 kd.2.2.2.1 kd.2.2.2.2
 refine ⟨(r.trans q).trans p, ?_⟩
 simpa only [OMA.P_E813C.SPI,K,G,SimpleGraph.comap_adj,Equiv.trans_apply] using hr
