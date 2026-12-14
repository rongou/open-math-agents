import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
open Filter Finset Real
open scoped Classical
def H1 : Prop:=(∃ c A W : ℝ,0<c /\ 0<A /\ 1<W /\ ∀ w : ℝ,W≤w->∀ u v : ℝ,1/2≤u->u≤v->∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w
      if (if l then u≤t else u<t) /\ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w)))->
  (∀ c : ℝ,0<c->∃ A W N : ℝ,0<A /\ ∀ w z r : ℝ,W≤w->
    let B:=log z/log w
    N≤B->log B≤2*log w->(199/100)*B≤r->r≤(23/10)*B->
    let e:=fun p : ℕ=>log p/log w
    let P:=(Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let F:=P.powerset.filter fun s=>∀ p∈s,let t:=s.filter (p ≤ ·)
      Even t.card->max (2*e p) (e p+2)≤r-∑ q∈t,e q
    0<z->B^2*(∑ s∈F,(∏ p∈s,(p:ℝ)⁻¹)*exp (-c*(r-∑ q∈s,e q)))≤A)->
  ∃ C N W : ℝ,0<C /\ ∀ w b r : ℝ,∀ h : Bool,W≤w->N≤b->log b≤log w->
    199/100*b≤r->r≤23/10*b->
    let e:=fun p : ℕ=>log p/log w
    let P:=(Nat.primesLE ⌊w^b⌋₊).filter fun p : ℕ=>w^2<(p:ℝ) /\ (h=true \/ (p:ℝ)<w^b)
    let L:=(Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let F (P : Fs ℕ) (i : Bool) (v : ℝ):=P.powerset.filter fun s=>∀ p∈s,let t:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card)->max (2*e p) (e p+2)≤v-∑ q∈t,e q
    let a:=fun s : Fs ℕ=>(-1:ℝ)^s.card/(∏p∈s,(p:ℝ))
    let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
      (fun _ g v=>1+c*∫t in (1:ℝ)..max 1 v,g (t-1)/max 1 t) ⌈u⌉₊ u
    let f (i : Bool) (s : ℝ):=exp eulerMascheroniConstant/s*
      (if i then d 1 (s-1)+d (-1) (s-1) else if s≤2 then 0 else d 1 (s-1)-d (-1) (s-1))
    |∑u∈F P false r,a u*(let t:=r-∑q∈u,e q; let i:=decide (Odd u.card)
      (∑v∈F L i t,a v)-(∏p∈L,(1-(p:ℝ)⁻¹))*f i (t/2))| ≤ C/b^2
def H2 : Prop:=(∃ c A W : ℝ,0<c /\ 0<A /\ 1<W /\ ∀ w : ℝ,W≤w->∀ u v : ℝ,1/2≤u->u≤v->∀ l h : Bool,
    |(∑ p∈Nat.primesLE ⌊w^v⌋₊,let t:=log p/log w
      if (if l then u≤t else u<t) /\ (if h then t≤v else t<v) then (p:ℝ)⁻¹ else 0)-(log v-log u)|
      ≤ A*exp (-c*sqrt (u*log w)))->
  (∃ c A X : ℝ,0<c /\ 0<A /\ 2≤X /\ ∀ x : ℝ,X≤x->
    |(∏ p∈(Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,(1-(1:ℝ)/p))/(exp (-eulerMascheroniConstant)/log x)-1|
      ≤ A*exp (-c*sqrt (log x)))->
  (∃ C N W : ℝ,0<C /\ ∀ w b r : ℝ,∀ h : Bool,W≤w->N≤b->log b≤log w->
    199/100*b≤r->r≤23/10*b->
    let e:=fun p : ℕ=>log p/log w
    let P:=(Nat.primesLE ⌊w^b⌋₊).filter fun p : ℕ=>w^2<(p:ℝ) /\ (h=true \/ (p:ℝ)<w^b)
    let L:=(Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let F (P : Fs ℕ) (i : Bool) (v : ℝ):=P.powerset.filter fun s=>∀ p∈s,let t:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card)->max (2*e p) (e p+2)≤v-∑ q∈t,e q
    let a:=fun s : Fs ℕ=>(-1:ℝ)^s.card/(∏p∈s,(p:ℝ))
    let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
      (fun _ g v=>1+c*∫t in (1:ℝ)..max 1 v,g (t-1)/max 1 t) ⌈u⌉₊ u
    let f (i : Bool) (s : ℝ):=exp eulerMascheroniConstant/s*
      (if i then d 1 (s-1)+d (-1) (s-1) else if s≤2 then 0 else d 1 (s-1)-d (-1) (s-1))
    |∑u∈F P false r,a u*(let t:=r-∑q∈u,e q; let i:=decide (Odd u.card)
      (∑v∈F L i t,a v)-(∏p∈L,(1-(p:ℝ)⁻¹))*f i (t/2))| ≤ C/b^2)->
  ∀ K η : ℝ,0 < K->0 < η->∃ N W : ℝ,∀ w : ℝ,W ≤ w->
    ∀ m : ℕ,m.Prime->let b:=log m / log w
    N ≤ b->b ≤ K * (log w)^2->∀ r : ℝ,2 ≤ r/b->r/b ≤ 11/5->
    let P:=(Nat.primesLE (m-1)).filter fun p : ℕ=>w < (p:ℝ)
    let e:=fun p : ℕ=>log p / log w
    let F:=P.powerset.filter fun s=>∀ p∈s,let t:=s.filter (p ≤ ·)
      Even t.card->max (2*e p) (e p+2) ≤ r-∑ q∈t,e q
    (∑ s∈F,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤
      (2*exp eulerMascheroniConstant*log (r/b-1)/(r/b)+η)*(∏ p∈P,(1-(p:ℝ)⁻¹))
def H3 : Prop:=(∀ K η : ℝ,0 < K->0 < η->∃ N W : ℝ,∀ w : ℝ,W ≤ w->
    ∀ m : ℕ,m.Prime->let b:=log m / log w
    N ≤ b->b ≤ K * (log w)^2->∀ r : ℝ,2 ≤ r/b->r/b ≤ 11/5->
    let P:=(Nat.primesLE (m-1)).filter fun p : ℕ=>w < (p:ℝ)
    let e:=fun p : ℕ=>log p / log w
    let F:=P.powerset.filter fun s=>∀ p∈s,let t:=s.filter (p ≤ ·)
      Even t.card->max (2*e p) (e p+2) ≤ r-∑ q∈t,e q
    (∑ s∈F,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤
      (2*exp eulerMascheroniConstant*log (r/b-1)/(r/b)+η)*(∏ p∈P,(1-(p:ℝ)⁻¹)))->
  ∀ K b : ℝ,0<K->1<b->∀ᶠ z : ℝ in atTop,
  let L:=log z; let w:=L/(log L)^2
  let P:=(Icc (⌊w⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  let Q:=(range (⌊w⌋₊+1)).filter Nat.Prime
  let v:=fun S : Fs ℕ=>∏ p∈S,(1-(p:ℝ)⁻¹)
  let e:=fun p : ℕ=>log p/log w
  ∀ m∈P,exp (K*(log w)^3) ≤ m->(m:ℝ) ≤ exp (b*K*(log w)^3)->
  ∀ r : ℝ,2 ≤ r/e m->r/e m ≤ 11/5->
    let U:=(P.filter (· < m)).powerset.filter fun s=>∀ p∈s,
      let A:=s.filter (p ≤ ·)
      Even A.card->max (2*e p) (e p+2) ≤ r-∑ q∈A,e q
    v Q*(∑ s∈U,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤
      (2*exp eulerMascheroniConstant*log (r/e m-1)/(r/e m)+1/500)*v (Nat.primesLE m)
theorem main : H1->H2->H3->OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4:=by
  intro h k t p v o
  exact t (k p v (h p o))
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
namespace OMACombCase1
section
section
open Filter Finset Real Asymptotics Topology
namespace PrimeTailWindow
noncomputable def primes (z w : ℝ):=(Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
def Harmonic : Prop:=
  ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1/2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,let t:=log p / log w
        if (if lc then u ≤ t else u < t) /\ (if rc then t ≤ v else t < v)
        then (p:ℝ)⁻¹ else 0) - (log v-log u)| ≤ C*exp (-c*sqrt (u*log w))
end PrimeTailWindow
open Finset Real Filter
open scoped Classical Topology
namespace PrimeTailWindow
noncomputable def reward (n : ℕ) (c g : ℝ) : ℝ:=if (n:ℝ) < g then exp (-c*g) else 0
end PrimeTailWindow
open Filter Finset Real Topology
open scoped Classical
namespace PrimeTailWindow
noncomputable def ratio (z w : ℝ):=log z/log w
noncomputable def gap (w : ℝ) (Y : ℕ) (s : Fs ℕ):=
  log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
noncomputable def family (z w : ℝ) (Y : ℕ) : Fs (Fs ℕ):=
  let e (p : ℕ):=log p/log w
  (primes z w).powerset.filter fun s=>∀ p ∈ s,let t:=s.filter fun q=>p ≤ q
    Even t.card->max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
noncomputable def coefficient (s : Fs ℕ):=|(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))|
noncomputable def mass (z w : ℝ) (Y n : ℕ) (c : ℝ):=(ratio z w)^2 *
  ∑ s ∈ family z w Y,coefficient s * reward n c (gap w Y s)
end PrimeTailWindow
end
section
open Filter MeasureTheory Set Real
open scoped ENNReal Classical
namespace PrimeLogBoxes
end PrimeLogBoxes
end
section
open Finset
open scoped Classical
namespace SprintAudit
inductive Side | even | odd deriving DecidableEq
def Side.flip : Side->Side | .even=>.odd | .odd=>.even
noncomputable def zzA (w : ℝ) (p : ℕ) : ℝ:=Real.log p / Real.log w
def ao : Side->ℝ->ℝ->Prop
  | .even,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x
noncomputable def admitted (w : ℝ) : Side->ℝ->List ℕ->Prop
  | _,_,[] => True
  | i,r,p::ps => ao i r (zzA w p) /\ admitted w i.flip (r-zzA w p) ps
def eS : Side->ℕ | .even=>0 | .odd=>1
def gC (s : Fs ℕ) (p : ℕ):=s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Fs ℕ):=
  ∀ p ∈ s,(gC s p).card % 2 = eS i->
  max (2 * zzA w p) (zzA w p + 2) ≤ r - ∑ q ∈ gC s p,zzA w q
theorem jh (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    admitted w i r l ↔ Flat w i r l.toFinset:=by
  induction l generalizing i r with
  | nil => simp [admitted,Flat]
  | cons h l ih => 
    obtain ⟨hgt,hl'⟩:=List.pairwise_cons.mp hl
    have hn : h ∉ l.toFinset:=by
      intro hh
      exact (lt_irrefl h) (hgt h (List.mem_toFinset.mp hh))
    have hh : gC (insert h l.toFinset) h = {h}:=by
      ext q
      simp only [gC,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hq | hq,hle⟩
        · exact hq
        · exact False.elim ((not_lt_of_ge hle) (hgt q (List.mem_toFinset.mp hq)))
      · rintro rfl
        exact ⟨Or.inl rfl,le_rfl⟩
    have hf (q : ℕ) (hq : q ∈ l.toFinset) :
        gC (insert h l.toFinset) q = insert h (gC l.toFinset q):=by
      have hle:=(hgt q (List.mem_toFinset.mp hq)).le
      simp [gC,filter_insert,hle]
    have hnf (q : ℕ) : h ∉ gC l.toFinset q:=fun hw=>hn (mem_filter.mp hw).1
    have kV (m : ℕ) : (m+1)%2 = eS i ↔ m%2 = eS i.flip:=by
      cases i <;> simp [eS,Side.flip] <;> omega
    have lz : ao i r (zzA w h) ↔
        1 % 2 = eS i->max (2 * zzA w h) (zzA w h + 2) ≤ r - zzA w h:=by
      cases i <;> simp [eS,ao]
    rw [admitted,ih i.flip (r-zzA w h) hl',lz,List.toFinset_cons]
    constructor
    · rintro ⟨hc,ht⟩ q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa only [hh,card_singleton,sum_singleton] using hc (by simpa only [hh,card_singleton] using hqp)
      · rw [hf q hq,card_insert_of_notMem (hnf q)] at hqp
        have hk:=ht q hq ((kV _).mp hqp)
        rw [hf q hq,sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht:=ha h (mem_insert_self h _) (by simpa only [hh,card_singleton] using hk)
        simpa only [hh,sum_singleton] using ht
      · intro q hq hk
        have ht:=ha q (mem_insert_of_mem hq) (by rw [hf q hq,card_insert_of_notMem (hnf q)]; exact (kV _).mpr hk)
        rw [hf q hq,sum_insert (hnf q)] at ht
        linarith
theorem nj (w r : ℝ) (s : Fs ℕ) :
    admitted w .even r (s.sort (· ≥ ·)) ↔ Flat w .even r s:=by
  simpa only [Finset.sort_toFinset] using jh w .even r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
end SprintAudit
open Finset Real
namespace SprintAudit
lemma ni (w : ℝ) (hw : 1 < w) :
    ∀ (l : List ℕ) (r : ℝ),l.Pairwise (· > ·)->(∀ p ∈ l,0 < p)->
      2 ≤ r->(∀ p ∈ l,zzA w p + 2 ≤ r)->
      admitted w .even r l->2 ≤ r - (l.map (zzA w)).sum
  | [],r,_,_,hr,_,_ => by simpa using hr
  | [x],r,_,_,_,h,_ => by simpa using (show 2 ≤ r - zzA w x by linarith [h x (by simp)])
  | x :: y :: l,r,hp,hz,_,_,ha => by
    have hp':=(List.pairwise_cons.mp (List.pairwise_cons.mp hp).2)
    have hy : 0 < y:=hz y (by simp)
    have he : 0 ≤ zzA w y:=div_nonneg (log_nonneg (by exact_mod_cast hy)) (log_pos hw).le
    have kc : max (2 * zzA w y) (zzA w y + 2) ≤
        r - zzA w x - zzA w y:=ha.2.1
    have hb:=(le_max_right _ _).trans kc
    have pt:=ni w hw l (r - zzA w x - zzA w y) hp'.2
      (fun p h=>hz p (by simp [h])) (by linarith)
      (by
        intro p h
        have hp0 : 0 < (p:ℝ):=by exact_mod_cast hz p (by simp [h])
        have hle : (p:ℝ) ≤ y:=by exact_mod_cast (hp'.1 p h).le
        have:=div_le_div_of_nonneg_right (log_le_log hp0 hle) (log_pos hw).le
        dsimp only [zzA] at hb ⊢
        linarith) ha.2.2
    simp only [List.map_cons,List.sum_cons]
    linarith
open Filter Topology
end SprintAudit
end
section
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop:=
  (if leftClosed then a ≤ t else a < t) /\ (if rightClosed then t ≤ b else t < b)
end PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeEndpoints
noncomputable def zzA (w : ℝ) (p : ℕ) : ℝ:=Real.log p / Real.log w
noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ:=by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (zzA w p) then (p : ℝ)⁻¹ else 0
lemma aX {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t:=by
  rw [div_le_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
lemma bU {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t:=by
  rw [div_lt_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
lemma kB {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p:=by
  rw [le_div_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]
lemma bm {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p:=by
  rw [lt_div_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]
end PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
end
section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos687PrimeBoxes
noncomputable section
open PrimeTransport.Arithmetic.ErdosPrimeInputs
open HarmonicPrimeMeasure PrimeEndpoints
end
end Erdos687PrimeBoxes
end
section
open Finset Filter Set MeasureTheory Real
open scoped ENNReal Classical Topology
namespace PrimeTailTransfer
open PrimeTailWindow PrimeLogBoxes Erdos687PrimeBoxes
end PrimeTailTransfer
end
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop:=
  (if leftClosed then a ≤ t else a < t) /\ (if rightClosed then t ≤ b else t < b)
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def zzA (w : ℝ) (p : ℕ) : ℝ:=Real.log p / Real.log w
noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ:=by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (zzA w p) then (p : ℝ)⁻¹ else 0
lemma aX {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t:=by
  rw [div_le_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
namespace OAI
namespace Erdos970
section
open Set MeasureTheory
namespace ErdosMonotoneQuadrature
theorem bY {S : Set ℝ} {u v : ℝ}
    (hS : S.OrdConnected) (hne : S.Nonempty) (ax : S ⊆ Icc u v) :
    ∃ a b : ℝ,u ≤ a /\ a ≤ b /\ b ≤ v /\
      (S = Icc a b \/ S = Ico a b \/ S = Ioc a b \/ S = Ioo a b):=by
  have hb : BddBelow S:=⟨u,fun x hx=>(ax hx).1⟩
  have ha : BddAbove S:=⟨v,fun x hx=>(ax hx).2⟩
  have hu : u ≤ sInf S:=le_csInf hne (fun x hx=>(ax hx).1)
  have hv : sSup S ≤ v:=csSup_le hne (fun x hx=>(ax hx).2)
  obtain ⟨x,hx⟩:=hne
  have hab : sInf S ≤ sSup S:=(csInf_le hb hx).trans (le_csSup ha hx)
  have hc : IsConnected S:=⟨⟨x,hx⟩,hS.isPreconnected⟩
  have hi:=mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
    (hc.Ioo_csInf_csSup_subset hb ha) (subset_Icc_csInf_csSup hb ha)
  exact ⟨sInf S,sSup S,hu,hab,hv,hi⟩
theorem bE (μ ν : Measure ℝ) (u v E : ℝ)
    (hE : 0 ≤ E)
    (hinterval : ∀ a b : ℝ,u ≤ a->a ≤ b->b ≤ v->
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E /\
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E /\
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E /\
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {S : Set ℝ} (hS : S.OrdConnected) (ax : S ⊆ Icc u v) :
    |μ.real S-ν.real S| ≤ E:=by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hE
  obtain ⟨a,b,hu,hab,hv,he⟩:=bY hS hne ax
  obtain ⟨hcc,hco,hoc,hoo⟩:=hinterval a b hu hab hv
  rcases he with rfl | rfl | rfl | rfl
  · exact hcc
  · exact hco
  · exact hoc
  · exact hoo
end ErdosMonotoneQuadrature
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
variable {α : Type*} [MeasurableSpace α]
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
theorem bM
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α->ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hfm : Integrable f μ) (hfn : Integrable f ν)
    (hloμ : 0 ≤ᵐ[μ] f) (hloν : 0 ≤ᵐ[ν] f)
    (hhiμ : f ≤ᵐ[μ] (fun _=>K)) (hhiν : f ≤ᵐ[ν] (fun _=>K))
    (hd : ∀ t ∈ Ioc 0 K,|μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ E) :
    |(∫ x,f x ∂μ) - ∫ x,f x ∂ν| ≤ E*K:=by
  have hm : Antitone (fun t : ℝ=>μ.real {x | t ≤ f x}):=by
    intro s t hst
    exact measureReal_mono (fun x hx=>hst.trans hx)
  have hn : Antitone (fun t : ℝ=>ν.real {x | t ≤ f x}):=by
    intro s t hst
    exact measureReal_mono (fun x hx=>hst.trans hx)
  have him : IntegrableOn (fun t : ℝ=>μ.real {x | t ≤ f x}) (Ioc 0 K):=
    ((hm.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun t : ℝ=>ν.real {x | t ≤ f x}) (Ioc 0 K):=
    ((hn.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hfm.integral_eq_integral_Ioc_meas_le hloμ hhiμ,
    hfn.integral_eq_integral_Ioc_meas_le hloν hhiν,← integral_sub him hin]
  calc
    _ ≤ ∫ t in Ioc 0 K,|μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}|:=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 K,E:=integral_mono_ae (him.sub hin).abs (integrable_const E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht=>hd t ht))
    _ = E*K:=by simp [Real.volume_real_Ioc,max_eq_left hK,mul_comm]
theorem cr {f : ℝ->ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hf : MonotoneOn f J \/ AntitoneOn f J) (t : ℝ) :
    ({x | t ≤ f x} ∩ J).OrdConnected:=by
  constructor
  intro x hx y hy z hz
  have hzJ : z ∈ J:=hJ.out hx.2 hy.2 hz
  refine ⟨?_,hzJ⟩
  rcases hf with hm | ha
  · exact hx.1.trans (hm hx.2 hzJ hz.1)
  · exact hy.1.trans (ha hzJ hy.2 hz.2)
theorem aE
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v K E : ℝ) (hK : 0 ≤ K) (f : ℝ->ℝ)
    (hf : MonotoneOn f (Icc u v) \/ AntitoneOn f (Icc u v))
    (hlo : ∀ x ∈ Icc u v,0 ≤ f x) (hhi : ∀ x ∈ Icc u v,f x ≤ K)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc u v->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(∫ x in J,f x ∂μ) - ∫ x in J,f x ∂ν| ≤ E*K:=by
  have hfm : IntegrableOn f (Icc u v) μ:=by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hfn : IntegrableOn f (Icc u v) ν:=by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have lF : MonotoneOn f J \/ AntitoneOn f J:=hf.elim
    (fun hm=>Or.inl (hm.mono ax)) (fun ha=>Or.inr (ha.mono ax))
  apply bM (μ.restrict J) (ν.restrict J) f K E hK
    (hfm.mono_set ax) (hfn.mono_set ax)
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hlo x (ax hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hlo x (ax hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hhi x (ax hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hhi x (ax hx))
  · intro t _ht
    rw [measureReal_restrict_apply' hJ.measurableSet,measureReal_restrict_apply' hJ.measurableSet]
    exact hd _ (cr hJ lF t) (fun x hx=>ax hx.2)
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
noncomputable def reciprocalWeight (u x : ℝ) : ℝ:=(max u x)⁻¹
theorem bH {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < reciprocalWeight u x:=inv_pos.mpr (hu.trans_le (le_max_left _ _))
theorem dv {u : ℝ} (hu : 0 < u) (x : ℝ) :
    reciprocalWeight u x ≤ u⁻¹:=inv_anti₀ hu (le_max_left _ _)
theorem bb {u : ℝ} (hu : 0 < u) :
    Continuous (reciprocalWeight u):=
  (continuous_const.max continuous_id).inv₀ (fun x=>ne_of_gt (hu.trans_le (le_max_left u x)))
theorem br {u x : ℝ} (hx : u ≤ x) : reciprocalWeight u x=x⁻¹:=by
  simp only [reciprocalWeight,max_eq_right hx]
noncomputable def reciprocalMeasure (μ : Measure ℝ) (u : ℝ) : Measure ℝ:=
  μ.withDensity (fun x=>ENNReal.ofReal (reciprocalWeight u x))
theorem bt (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    IsFiniteMeasure (reciprocalMeasure μ u):=by
  have h : Integrable (reciprocalWeight u) μ:=
    Integrable.of_bound (bb hu).measurable.aestronglyMeasurable u⁻¹
      (Filter.Eventually.of_forall fun x=>by
        simpa only [Real.norm_eq_abs,abs_of_pos (bH hu x)] using dv hu x)
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
theorem aG (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    (g : ℝ->ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,g x ∂reciprocalMeasure μ u) = ∫ x in J,reciprocalWeight u x*g x ∂μ:=by
  have h:=setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ:=μ) ((bb hu).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) g hJ
  simpa only [reciprocalMeasure,ENNReal.toReal_ofReal (bH hu _).le,smul_eq_mul] using h
theorem bL (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (reciprocalMeasure μ u).real J = ∫ x in J,reciprocalWeight u x ∂μ:=by
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using
    aG μ hu (fun _=>(1:ℝ)) hJ
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
theorem aQ
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hD : 0 ≤ D) (g : ℝ->ℝ)
    (hg : MonotoneOn g (Icc u v) \/ AntitoneOn g (Icc u v))
    (aV : ∀ x ∈ Icc u v,|g x| ≤ D)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc u v->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(∫ x in J,g x ∂μ) - ∫ x in J,g x ∂ν| ≤ 3*E*D:=by
  have hgm : IntegrableOn g J μ:=by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set ax
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set ax
  have hgn : IntegrableOn g J ν:=by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set ax
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set ax
  have eC : MonotoneOn (fun x=>g x+D) (Icc u v) \/
      AntitoneOn (fun x=>g x+D) (Icc u v):=by
    rcases hg with hm | ha
    · exact Or.inl (fun x hx y hy hxy=>by dsimp; linarith [hm hx hy hxy])
    · exact Or.inr (fun x hx y hy hxy=>by dsimp; linarith [ha hx hy hxy])
  have fD : ∀ x ∈ Icc u v,0 ≤ g x+D:=by
    intro x hx
    have h:=(abs_le.mp (aV x hx)).1
    linarith
  have hhi : ∀ x ∈ Icc u v,g x+D ≤ 2*D:=by
    intro x hx
    have h:=(abs_le.mp (aV x hx)).2
    linarith
  have h:=aE μ ν u v (2*D) E
    (by positivity) (fun x=>g x+D) eC fD hhi hd hJ ax
  have heq : (∫ x in J,g x ∂μ) - ∫ x in J,g x ∂ν =
      ((∫ x in J,g x+D ∂μ) - ∫ x in J,g x+D ∂ν) - D*(μ.real J-ν.real J):=by
    rw [integral_add hgm (integrable_const D),integral_add hgn (integrable_const D)]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J,g x+D ∂μ) - ∫ x in J,g x+D ∂ν| + |D*(μ.real J-ν.real J)|:=
      abs_sub _ _
    _ ≤ E*(2*D) + D*E:=add_le_add h (by
      rw [abs_mul,abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_left (hd J hJ ax) hD)
    _ = 3*E*D:=by ring
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
end ErdosMonotoneQuadrature
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.HarmonicReferenceMeasure
open _root_.MeasureTheory _root_.Set
open ErdosMonotoneQuadrature ErdosPrimeInputs.PrimeEndpoints
noncomputable def referenceMeasure (u v : ℝ) : Measure ℝ:=
  reciprocalMeasure (volume.restrict (Icc u v)) u
theorem dx {u v : ℝ} (hu : 0 < u) : IsFiniteMeasure (referenceMeasure u v):=
  bt _ hu
theorem dP {u v : ℝ} (hu : 0 < u) {J : Set ℝ}
    (hJ : MeasurableSet J) (ax : J ⊆ Icc u v) :
    (referenceMeasure u v).real J=∫ x in J,(1:ℝ)/x:=by
  rw [referenceMeasure,bL _ hu hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr ax]
  apply setIntegral_congr_fun hJ
  intro x hx
  rw [br (ax hx).1,one_div]
theorem ec {u v a b : ℝ} (hua : u ≤ a) (hbv : b ≤ v) (lc rc : Bool) :
    {x | intervalGuard lc rc a b x} ⊆ Icc u v:=by
  intro x hx
  have ha : a ≤ x:=by cases lc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.1]
  have hb : x ≤ b:=by cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.2]
  exact ⟨hua.trans ha,hb.trans hbv⟩
theorem aM (lc rc : Bool) (a b : ℝ) : MeasurableSet {x | intervalGuard lc rc a b x}:=by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability
theorem ca {u v a b : ℝ} (hu : 0 < u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (lc rc : Bool) :
    (referenceMeasure u v).real {x | intervalGuard lc rc a b x}=Real.log b-Real.log a:=by
  rw [dP hu (aM lc rc a b) (ec hua hbv lc rc)]
  have ha : 0 < a:=hu.trans_le hua
  have hb : 0 < b:=ha.trans_le hab
  have dL : (∫ x in Ioc a b,(1:ℝ)/x)=Real.log b-Real.log a:=by
    rw [← intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha hb,Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  cases lc <;> cases rc
  · change (∫ x in Ioo a b,(1:ℝ)/x)=_
    rw [← integral_Ioc_eq_integral_Ioo]
    exact dL
  · exact dL
  · change (∫ x in Ico a b,(1:ℝ)/x)=_
    rw [integral_Ico_eq_integral_Ioc]
    exact dL
  · change (∫ x in Icc a b,(1:ℝ)/x)=_
    rw [integral_Icc_eq_integral_Ioc]
    exact dL
end NumberTheoryLean.HarmonicReferenceMeasure
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.HarmonicPrimeAtomicMeasure
open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
noncomputable def primeAtom (w : ℝ) (p : ℕ) : Measure ℝ:=
  ENNReal.ofReal ((p:ℝ)⁻¹) • Measure.dirac (zzA w p)
noncomputable def primeMeasure (w V : ℝ) : Measure ℝ:=
  ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,primeAtom w p
instance primeAtom_finite (w : ℝ) (p : ℕ) : IsFiniteMeasure (primeAtom w p):=by
  constructor
  simp [primeAtom,Measure.smul_apply]
instance primeMeasure_finite (w V : ℝ) : IsFiniteMeasure (primeMeasure w V):=by
  unfold primeMeasure
  infer_instance
theorem ed (w : ℝ) (p : ℕ) (F : ℝ->ℝ) : Integrable F (primeAtom w p):=by
  unfold primeAtom
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
theorem dR (w V : ℝ) (F : ℝ->ℝ) :
    (∫ x,F x ∂primeMeasure w V)=∑ p ∈ Nat.primesLE ⌊w^V⌋₊,(p:ℝ)⁻¹*F (zzA w p):=by
  unfold primeMeasure
  rw [integral_finsetSum_measure (fun p _=>ed w p F)]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [primeAtom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity)]
  rfl
theorem bu (w V : ℝ) (F : ℝ->ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,F x ∂primeMeasure w V)=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*F (zzA w p) else 0:=by
  rw [← integral_indicator hJ,dR]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hp : zzA w p ∈ J <;> simp [hp]
theorem dS (w V : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (primeMeasure w V).real J=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹ else 0:=by
  have h:=bu w V (fun _=>(1:ℝ)) hJ
  simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one] using h
theorem aM (lc rc : Bool) (a b : ℝ) :
    MeasurableSet {x | intervalGuard lc rc a b x}:=by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability
theorem dQ {w a b V : ℝ} (hw : 1 < w) (hbV : b ≤ V) (lc rc : Bool) :
    (primeMeasure w V).real {x | intervalGuard lc rc a b x}=harmonicMass w lc rc a b:=by
  rw [dS w V (aM lc rc a b),harmonicMass]
  have hw0 : 0 < w:=by linarith
  have nc : w^b ≤ w^V:=Real.rpow_le_rpow_of_exponent_le hw.le hbV
  have ax : Nat.primesLE ⌊w^b⌋₊ ⊆ Nat.primesLE ⌊w^V⌋₊:=by
    intro p hp
    obtain ⟨hpB,aJ⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpB.trans (Nat.floor_mono nc),aJ⟩
  symm
  apply Finset.sum_subset ax
  intro p hpV hpB
  have aJ:=(Nat.mem_primesLE.mp hpV).2
  have hp0 : 0 < (p:ℝ):=by exact_mod_cast aJ.pos
  have gD : ¬intervalGuard lc rc a b (zzA w p):=by
    intro hguard
    have hxp : zzA w p ≤ b:=by
      have hh:=hguard.2
      cases rc with
      | false => exact hh.le
      | true => exact hh
    have hpx:=(aX hw hp0).mp hxp
    exact hpB (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 b).le).mpr hpx,aJ⟩)
  exact if_neg gD
end NumberTheoryLean.HarmonicPrimeAtomicMeasure
end
section
open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
noncomputable def boundaryPrimeError (c C w : ℝ) : ℝ:=C*Real.exp (-c*Real.sqrt (Real.log w))
theorem bZ {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (boundaryPrimeError c C) atTop (𝓝 0):=by
  have h:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) c hc).const_mul C
  have h' : Tendsto (fun x : ℝ=>C*Real.exp (-c*x)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul,mul_zero] using h
  exact h'.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
theorem fx
    (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ J : Set ℝ,J.OrdConnected->J ⊆ Icc 1 2->
      |(primeMeasure w 2).real J-(referenceMeasure 1 2).real J| ≤ boundaryPrimeError c C w:=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=aJ
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw J hJ ax
  have hw1 : 1 < w:=hw₀.trans_le hw
  apply bE (primeMeasure w 2) (referenceMeasure 1 2) 1 2
    (boundaryPrimeError c C w) (by unfold boundaryPrimeError; positivity) _ hJ ax
  intro a b ha hab hb
  have os (lc rc : Bool) :
      |(primeMeasure w 2).real {x | intervalGuard lc rc a b x}-
        (referenceMeasure 1 2).real {x | intervalGuard lc rc a b x}| ≤ boundaryPrimeError c C w:=by
    rw [dQ hw1 hb,ca (by norm_num : (0:ℝ)<1) ha hab hb]
    have hh:=h w hw a b (by linarith) hab lc rc
    have hs : Real.sqrt (Real.log w) ≤ Real.sqrt (a*Real.log w):=by
      apply Real.sqrt_le_sqrt
      have fi:=(Real.log_pos hw1).le
      nlinarith
    have he : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ Real.exp (-c*Real.sqrt (Real.log w)):=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hh.trans (mul_le_mul_of_nonneg_left he hC.le)
  exact ⟨os true true,os true false,os false true,os false false⟩
theorem fA : (referenceMeasure 1 2).real (Icc 1 2)=Real.log 2:=by
  have h:=ca (u:=1) (v:=2) (a:=1) (b:=2)
    (by norm_num) le_rfl (by norm_num) le_rfl true true
  simpa only [intervalGuard,ite_true,Real.log_one,sub_zero] using! h
theorem gG
    (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->
      (primeMeasure w 2).real (Icc 1 2) ≤ 1 /\
      ∀ J : Set ℝ,J.OrdConnected->J ⊆ Icc 1 2->
        |(primeMeasure w 2).real J-(referenceMeasure 1 2).real J| ≤ boundaryPrimeError c C w:=by
  obtain ⟨c,C,wH,hc,hC,hwH,h⟩:=fx aJ
  have fi : Real.log 2 < 1:=by
    have hh:=Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
    norm_num at hh
    exact hh
  have he:=(bZ hc C).eventually
    (Iio_mem_nhds (by linarith : (0:ℝ)<1-Real.log 2))
  obtain ⟨wE,hwE⟩:=eventually_atTop.mp he
  refine ⟨c,C,max wH wE,hc,hC,hwH.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hwh : wH ≤ w:=(le_max_left _ _).trans hw
  have hwe:=hwE w ((le_max_right _ _).trans hw)
  refine ⟨?_,h w hwh⟩
  have hm:=h w hwh (Icc 1 2) ordConnected_Icc (subset_refl _)
  rw [fA] at hm
  have fI:=(abs_le.mp hm).2
  change boundaryPrimeError c C w < 1-Real.log 2 at hwe
  linarith
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open MeasureTheory Set
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature
theorem fu {g : ℝ->ℝ} {L : NNReal}
    (hg : LipschitzOnWith L g (Icc 1 2)) :
    MonotoneOn (fun x=>g x+(L:ℝ)*x) (Icc 1 2):=by
  intro x hx y hy hxy
  have h:=hg.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at h
  have hle:=le_abs_self (g x-g y)
  dsimp only
  nlinarith
theorem ft
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : ℝ->ℝ) (L : NNReal) (D E : ℝ) (hD : 0 ≤ D)
    (hg : LipschitzOnWith L g (Icc 1 2)) (aV : ∀ x ∈ Icc 1 2,|g x| ≤ D)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc 1 2->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc 1 2) :
    |(∫ x in J,g x ∂μ)-(∫ x in J,g x ∂ν)| ≤ 3*E*(D+4*(L:ℝ)):=by
  let A : ℝ->ℝ:=fun x=>g x+(L:ℝ)*x
  let B : ℝ->ℝ:=fun x=>(L:ℝ)*x
  have hL : 0 ≤ (L:ℝ):=L.property
  have hA : MonotoneOn A (Icc 1 2):=fu hg
  have hB : MonotoneOn B (Icc 1 2):=fun x _ y _ hxy=>mul_le_mul_of_nonneg_left hxy hL
  have hBb : ∀ x ∈ Icc 1 2,|B x| ≤ 2*(L:ℝ):=by
    intro x hx
    rw [abs_of_nonneg (mul_nonneg hL (by linarith [hx.1]))]
    nlinarith [hx.2]
  have hAb : ∀ x ∈ Icc 1 2,|A x| ≤ D+2*(L:ℝ):=by
    intro x hx
    exact (abs_add_le _ _).trans (add_le_add (aV x hx) (hBb x hx))
  have hqa:=aQ μ ν 1 2 (D+2*(L:ℝ)) E
    (by positivity) A (Or.inl hA) hAb hd hJ ax
  have hqb:=aQ μ ν 1 2 (2*(L:ℝ)) E
    (by positivity) B (Or.inl hB) hBb hd hJ ax
  have hAm : IntegrableOn A J μ:=(hA.integrableOn_isCompact isCompact_Icc).mono_set ax
  have hAn : IntegrableOn A J ν:=(hA.integrableOn_isCompact isCompact_Icc).mono_set ax
  have hBm : IntegrableOn B J μ:=(hB.integrableOn_isCompact isCompact_Icc).mono_set ax
  have hBn : IntegrableOn B J ν:=(hB.integrableOn_isCompact isCompact_Icc).mono_set ax
  have he : g = fun x=>A x-B x:=by funext x; dsimp [A,B]; ring
  have heq : (∫ x in J,g x ∂μ)-(∫ x in J,g x ∂ν) =
      ((∫ x in J,A x ∂μ)-(∫ x in J,A x ∂ν))-
        ((∫ x in J,B x ∂μ)-(∫ x in J,B x ∂ν)):=by
    rw [he,integral_sub hAm hBm,integral_sub hAn hBn]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J,A x ∂μ)-(∫ x in J,A x ∂ν)|+
        |(∫ x in J,B x ∂μ)-(∫ x in J,B x ∂ν)|:=abs_sub _ _
    _ ≤ 3*E*(D+2*(L:ℝ))+3*E*(2*(L:ℝ)):=add_le_add hqa hqb
    _ = _:=by ring
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI.Erdos970
section
namespace NumberTheoryLean.FinitePathGeometry
inductive Side | even | odd deriving DecidableEq
def Side.flip : Side->Side | .even=>.odd | .odd=>.even
end NumberTheoryLean.FinitePathGeometry
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.HarmonicPrimeMeasure
lemma bU {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t:=by
  rw [div_lt_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
lemma kB {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p:=by
  rw [le_div_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]
lemma bm {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p:=by
  rw [lt_div_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]
end ErdosPrimeInputs.HarmonicPrimeMeasure
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.PrimePrefixMass
open Finset
noncomputable def primesBetween (a b : ℝ) : Fs ℕ:=
  (Nat.primesLE ⌊b⌋₊).filter (fun p=>a < (p : ℝ))
def an (s : Fs ℕ) : Fs (List ℕ):=
  s.powerset.image (fun t=>t.sort (· ≥ ·))
noncomputable def prefixWeight (l : List ℕ) : ℝ:=(l.map (fun p : ℕ=>(p : ℝ)⁻¹)).prod
lemma ay {s : Fs ℕ} {l : List ℕ} :
    l ∈ an s ↔ l.Pairwise (· > ·) /\ ∀ p ∈ l,p ∈ s:=by
  constructor
  · intro hl
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hl
    refine ⟨t.sortedGT_sort.pairwise,?_⟩
    intro p hp
    apply (Finset.mem_powerset.mp ht)
    simpa using hp
  · rintro ⟨hp,hs⟩
    have hn : l.Nodup:=hp.imp (fun h=>ne_of_gt h)
    have hge : l.Pairwise (· ≥ ·):=hp.imp (fun h=>le_of_lt h)
    apply Finset.mem_image.mpr
    refine ⟨l.toFinset,Finset.mem_powerset.mpr ?_,(List.toFinset_sort (· ≥ ·) hn).mpr hge⟩
    intro p hp
    exact hs p (List.mem_toFinset.mp hp)
lemma jk (l : List ℕ) : 0 ≤ prefixWeight l:=by
  unfold prefixWeight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
  positivity
end ErdosPrimeInputs.PrimePrefixMass
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceAdmission
open FinitePathGeometry ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
def ao : Side->ℝ->ℝ->Prop
  | .even,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x
noncomputable def admitted (w : ℝ) : Side->ℝ->List ℕ->Prop
  | _,_,[] => True
  | i,r,p::ps => ao i r (zzA w p) /\ admitted w i.flip (r-zzA w p) ps
noncomputable def referencePrefixes (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) : Fs (List ℕ):=by
  classical
  exact (an P).filter (admitted w i r)
noncomputable def referencePolynomial (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) : ℝ:=
  ∑ ps ∈ referencePrefixes w P i r,(-1:ℝ)^ps.length*prefixWeight ps
noncomputable def boundaryPrimes (w : ℝ) : Fs ℕ:=primesBetween w (w^(2:ℝ))
end NumberTheoryLean.ReferenceAdmission
end
end OAI.Erdos970
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.ReferencePruning
open scoped Classical
open ErdosPrimeInputs.PrimePrefixMass
noncomputable def suffixPrimes (P : Fs ℕ) (pre : List ℕ) : Fs ℕ:=
  P.filter (fun q=>∀ p ∈ pre,q < p)
theorem eo {P : Fs ℕ} {pre suf : List ℕ}
    (hpre : pre ∈ an P) :
    pre++suf ∈ an P ↔ suf ∈ an (suffixPrimes P pre):=by
  obtain ⟨hpp,hpm⟩:=ay.mp hpre
  constructor
  · intro h
    obtain ⟨hp,hm⟩:=ay.mp h
    obtain ⟨_,hs,hcross⟩:=List.pairwise_append.mp hp
    apply ay.mpr
    refine ⟨hs,?_⟩
    intro q hq
    apply Finset.mem_filter.mpr
    exact ⟨hm q (List.mem_append.mpr (Or.inr hq)),fun p hp=>hcross p hp q hq⟩
  · intro h
    obtain ⟨hs,hm⟩:=ay.mp h
    apply ay.mpr
    refine ⟨List.pairwise_append.mpr ⟨hpp,hs,?_⟩,?_⟩
    · intro p hp q hq
      exact (Finset.mem_filter.mp (hm q hq)).2 p hp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpm p hp
      · exact (Finset.mem_filter.mp (hm p hp)).1
noncomputable def completions (P : Fs ℕ) (pre : List ℕ) : Fs (List ℕ):=
  (an (suffixPrimes P pre)).image (fun suf=>pre++suf)
end NumberTheoryLean.ReferencePruning
end
end Erdos970
end OAI
namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferencePrefixRecurrence
open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferencePruning
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable def nonemptyPrefixes (P : Fs ℕ) : Fs (List ℕ):=
  (an P).filter (fun ps=>ps ≠ [])
theorem fp {P : Fs ℕ} {p : ℕ} (hp : p ∈ P) : [p] ∈ an P:=by
  apply ay.mpr
  exact ⟨by simp,by intro q hq; simpa using List.mem_singleton.mp hq ▸ hp⟩
theorem fs (P : Fs ℕ) :
    nonemptyPrefixes P=P.biUnion (fun p=>completions P [p]):=by
  ext ps
  constructor
  · intro hp
    obtain ⟨hpD,hne⟩:=Finset.mem_filter.mp hp
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons p ps => 
      have hpP : p ∈ P:=(ay.mp hpD).2 p (by simp)
      have ht:=(eo (fp hpP)).mp hpD
      exact Finset.mem_biUnion.mpr ⟨p,hpP,Finset.mem_image.mpr ⟨ps,ht,rfl⟩⟩
  · intro hp
    obtain ⟨p,hpP,hps⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨tail,cc,rfl⟩:=Finset.mem_image.mp hps
    exact Finset.mem_filter.mpr ⟨(eo (fp hpP)).mpr cc,by simp⟩
theorem gf (P : Fs ℕ) :
    (P:Set ℕ).PairwiseDisjoint (fun p=>completions P [p]):=by
  intro p _hp q _hq hne
  apply Finset.disjoint_left.mpr
  intro ps hp hq
  obtain ⟨sp,_hsp,he⟩:=Finset.mem_image.mp hp
  obtain ⟨sq,_hsq,hf⟩:=Finset.mem_image.mp hq
  have hh:=he.trans hf.symm
  simp only [List.singleton_append] at hh
  exact hne (List.cons.inj hh).1
theorem gL (P : Fs ℕ) (F : List ℕ->ℝ) :
    (∑ ps ∈ an P,F ps)=F []+
      ∑ p ∈ P,∑ ps ∈ an (P.filter (fun q=>q<p)),F (p::ps):=by
  have he : (an P).filter (fun ps=>ps=[])= {[]}:=by
    ext ps
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · exact fun h=>h.2
    · intro h
      subst ps
      exact ⟨ay.mpr ⟨by simp,by simp⟩,rfl⟩
  have hs:=Finset.sum_filter_add_sum_filter_not (an P) (fun ps=>ps=[]) F
  rw [he,Finset.sum_singleton] at hs
  change F []+(∑ ps ∈ nonemptyPrefixes P,F ps)=(∑ ps ∈ an P,F ps) at hs
  rw [← hs,fs,Finset.sum_biUnion (gf P)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  unfold completions
  rw [Finset.sum_image]
  · have pS : suffixPrimes P [p]=P.filter (fun q=>q<p):=by simp [suffixPrimes]
    rw [pS]
    apply Finset.sum_congr rfl
    intro ps _
    rfl
  · intro a _ b _ h
    exact List.append_cancel_left h
end NumberTheoryLean.ReferencePrefixRecurrence
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceProductsBasics
open ErdosPrimeInputs.PrimePrefixMass
noncomputable def availablePrimes (a x : ℝ) (closed : Bool) : Fs ℕ:=
  (primesBetween a x).filter (fun p=>closed=true \/ (p:ℝ)<x)
@[simp] theorem availablePrimes_closed (a x : ℝ) : availablePrimes a x true=primesBetween a x:=by
  simp [availablePrimes]
end NumberTheoryLean.ReferenceProductsBasics
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace NumberTheoryLean.PrimeTiltGeometry
noncomputable def capGuard (closed : Bool) (cap x : ℝ) : Prop:=
  if closed then x ≤ cap else x < cap
end NumberTheoryLean.PrimeTiltGeometry
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceSourcePrimeSets
open Finset PrimeTiltGeometry ReferenceAdmission ReferenceProductsBasics ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable def sourcePrimes (w b : ℝ) (closed : Bool) : Fs ℕ:=availablePrimes w (w^b) closed
theorem aS {a x : ℝ} (hx : 0 ≤ x) (closed : Bool) (p : ℕ) :
    p ∈ availablePrimes a x closed ↔ p.Prime /\ a<(p:ℝ) /\ (if closed then (p:ℝ) ≤ x else (p:ℝ)<x):=by
  simp only [availablePrimes,primesBetween,Finset.mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hx]
  cases closed
  · simp only [Bool.false_eq_true,false_or,ite_false]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,ha⟩,hx⟩
      exact ⟨hp,ha,hx⟩
    · rintro ⟨hp,ha,hx⟩
      exact ⟨⟨⟨hx.le,hp⟩,ha⟩,hx⟩
  · simp only [true_or,ite_true,and_true]
    tauto
theorem av {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ sourcePrimes w b closed ↔ p.Prime /\ 1<zzA w p /\ capGuard closed b (zzA w p):=by
  rw [sourcePrimes,aS (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ):=by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · exact (bm hw hp0).mpr (by simpa only [Real.rpow_one] using hlo)
    · cases closed with
      | false => exact (bU hw hp0).mpr hhi
      | true => exact (aX hw hp0).mpr hhi
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ):=by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · simpa only [Real.rpow_one] using (bm hw hp0).mp hlo
    · cases closed with
      | false => exact (bU hw hp0).mp hhi
      | true => exact (aX hw hp0).mp hhi
theorem fX {w : ℝ} (hw : 1 < w) {p : ℕ} (hp : p.Prime) :
    w^zzA w p=(p:ℝ):=by
  have hw0 : 0 < w:=by linarith
  rw [Real.rpow_def_of_pos hw0]
  have he : Real.log w*zzA w p=Real.log p:=by
    unfold zzA
    field_simp [ne_of_gt (Real.log_pos hw)]
  rw [he,Real.exp_log (by exact_mod_cast hp.pos)]
theorem gB {w b : ℝ} (hw : 1 < w) (closed : Bool) {p : ℕ}
    (hp : p ∈ sourcePrimes w b closed) :
    sourcePrimes w (zzA w p) false=(sourcePrimes w b closed).filter (fun q=>q<p):=by
  have hpM:=(av hw b closed p).mp hp
  have oC : zzA w p ≤ b:=by
    cases closed with
    | false => exact hpM.2.2.le
    | true => exact hpM.2.2
  ext q
  rw [av hw,Finset.mem_filter,av hw]
  constructor
  · rintro ⟨hq,hqLo,lV⟩
    have lV' : zzA w q < zzA w p:=lV
    have hqP : q<p:=by
      have oy:=(bU hw (by exact_mod_cast hq.pos)).mp lV'
      rw [fX hw hpM.1] at oy
      exact_mod_cast oy
    refine ⟨⟨hq,hqLo,?_⟩,hqP⟩
    cases closed with
    | false => exact lV'.trans_le oC
    | true => exact lV'.le.trans oC
  · rintro ⟨⟨hq,hqLo,_hqCap⟩,hqp⟩
    refine ⟨hq,hqLo,?_⟩
    apply (bU hw (by exact_mod_cast hq.pos)).mpr
    rw [fX hw hpM.1]
    exact_mod_cast hqp
end NumberTheoryLean.ReferenceSourcePrimeSets
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace ErdosContinuousBoundary
open Set NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
noncomputable def upperCutoff : Side->ℝ->ℝ->ℝ
  | .even,_,b => max 1 (min 2 b)
  | .odd,r,b => max 1 (min (min 2 b) ((r-2)/2))
theorem bC (i : Side) (r b : ℝ) : 1 ≤ upperCutoff i r b /\ upperCutoff i r b ≤ 2:=by
  cases i
  · exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _,max_le (by norm_num) ((min_le_left _ _).trans (min_le_left _ _))⟩
theorem gW (i : Side) :
    Continuous (fun p : ℝ×ℝ=>upperCutoff i p.1 p.2):=by
  cases i <;> unfold upperCutoff <;> fun_prop
theorem iz {r b : ℝ} (hr : r ≤ 4) : upperCutoff .odd r b=1:=by
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)
theorem fa {r x : ℝ} (hx : x ≤ 2) :
    ao .odd r x ↔ x ≤ (r-2)/2:=by
  change max (2*x) (x+2) ≤ r-x ↔ x ≤ (r-2)/2
  rw [max_eq_right (by linarith : 2*x ≤ x+2)]
  constructor <;> intro h <;> linarith
theorem el {x t : ℝ} (hx : 1 < x) : x ≤ max 1 t ↔ x ≤ t:=by
  rw [le_max_iff]
  exact or_iff_right (not_le_of_gt hx)
theorem kx (i : Side) (r b x : ℝ) :
    x ∈ Ioc 1 (upperCutoff i r b) ↔
      1 < x /\ x ≤ 2 /\ x ≤ b /\ ao i r x:=by
  constructor
  · intro hx
    cases i with
    | even => 
      have h : x ≤ min 2 b:=(el hx.1).mp hx.2
      exact ⟨hx.1,(le_min_iff.mp h).1,(le_min_iff.mp h).2,trivial⟩
    | odd => 
      have h : x ≤ min (min 2 b) ((r-2)/2):=(el hx.1).mp hx.2
      obtain ⟨hb,kc⟩:=le_min_iff.mp h
      obtain ⟨hx2,hxb⟩:=le_min_iff.mp hb
      exact ⟨hx.1,hx2,hxb,(fa hx2).mpr kc⟩
  · rintro ⟨hx,hx2,hxb,kc⟩
    refine ⟨hx,?_⟩
    cases i with
    | even => exact (el hx).mpr (le_min hx2 hxb)
    | odd => exact (el hx).mpr (le_min (le_min hx2 hxb) ((fa hx2).mp kc))
end ErdosContinuousBoundary
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
theorem gK (i : Side) (r : ℝ) :
    LipschitzWith 1 (fun b=>upperCutoff i r b):=by
  cases i with
  | even => exact (LipschitzWith.id.const_min (2:ℝ)).const_max 1
  | odd => exact ((LipschitzWith.id.const_min (2:ℝ)).min_const ((r-2)/2)).const_max 1
theorem gJ (i : Side) (b : ℝ) :
    LipschitzWith 1 (fun r=>upperCutoff i r b):=by
  cases i with
  | even => 
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp [upperCutoff]
  | odd => 
    have h : LipschitzWith 1 (fun r : ℝ=>(r-2)/2):=by
      apply LipschitzWith.of_dist_le_mul
      intro r s
      simp only [Real.dist_eq,NNReal.coe_one,one_mul]
      have he : (r-2)/2-(s-2)/2=(r-s)/2:=by ring
      rw [he,abs_div]
      norm_num
    exact (h.const_min (min 2 b)).const_max 1
theorem gA (i : Side) (r b c : ℝ) :
    |upperCutoff i r b-upperCutoff i r c| ≤ |b-c|:=by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (gK i r).dist_le_mul b c
theorem gz (i : Side) (b r s : ℝ) :
    |upperCutoff i r b-upperCutoff i s b| ≤ |r-s|:=by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (gJ i b).dist_le_mul r s
end ErdosContinuousBoundary
end
end OAI.Erdos970
namespace OAI
namespace Erdos970
section
open MeasureTheory Set
namespace ErdosContinuousBoundary
theorem dt
    (F G : ℝ->ℝ) (hF : Continuous F) (hG : Continuous G)
    (a b D : ℝ) (ha : a ∈ Icc 1 2) (hD : 0 ≤ D)
    (hFG : ∀ x,|F x-G x| ≤ D) (hGb : ∀ x,|G x| ≤ 1) :
    |(∫ x in (1:ℝ)..a,F x)-(∫ x in (1:ℝ)..b,G x)| ≤ D+|a-b|:=by
  have hs:=intervalIntegral.integral_sub (hF.intervalIntegrable (μ:=volume) 1 a) (hG.intervalIntegrable (μ:=volume) 1 a)
  have hadd:=intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (μ:=volume) 1 b) (hG.intervalIntegrable (μ:=volume) b a)
  have he : (∫ x in (1:ℝ)..a,F x)-(∫ x in (1:ℝ)..b,G x) =
      (∫ x in (1:ℝ)..a,F x-G x)+(∫ x in b..a,G x):=by
    rw [hs]
    linarith
  have iV:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=a)
    (f:=fun x=>F x-G x) (C:=D) (fun x _=>by simpa only [Real.norm_eq_abs] using hFG x)
  have mX:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=a)
    (f:=G) (C:=1) (fun x _=>by simpa only [Real.norm_eq_abs] using hGb x)
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [ha.1] : 0 ≤ a-1)] at iV
  rw [Real.norm_eq_abs,one_mul] at mX
  have iV' : |∫ x in (1:ℝ)..a,F x-G x| ≤ D:=by
    apply iV.trans
    nlinarith [ha.2]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add iV' mX)
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open MeasureTheory Set
namespace ErdosContinuousBoundary
theorem eH
    (F : (ℝ×ℝ)->ℝ->ℝ) (hF : Continuous F.uncurry)
    (c : (ℝ×ℝ)->ℝ) (hc : Continuous c) :
    Continuous (fun p=>∫ x in (1:ℝ)..c p,F p x):=by
  let G : (ℝ×ℝ)->ℝ->ℝ:=fun p t=>F p ((c p-1)*t+1)
  have hG : Continuous G.uncurry:=by
    change Continuous (F.uncurry ∘ (fun q : (ℝ×ℝ)×ℝ=>(q.1,(c q.1-1)*q.2+1)))
    apply hF.comp
    exact continuous_fst.prodMk
      (((hc.comp continuous_fst).sub continuous_const).mul continuous_snd |>.add continuous_const)
  have hi : Continuous (fun p=>∫ t in Icc (0:ℝ) 1,G p t):=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (p : ℝ×ℝ) : (c p-1)*(∫ t in Icc (0:ℝ) 1,G p t)=∫ x in (1:ℝ)..c p,F p x:=by
    have h:=intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) (fun x=>F p x) (c p-1) 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc] at h
    simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,G] using h
  exact ((hc.sub continuous_const).mul hi).congr heq
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
noncomputable def zzF : ℕ->Side->ℝ->ℝ->ℝ
  | 0,_,_,_ => 1
  | n+1,i,r,b => ∫ x in (1:ℝ)..upperCutoff i r b,zzF n i.flip (r-x) x/(max 1 x)
theorem gU (n : ℕ) (i : Side) :
    Continuous (fun p : ℝ×ℝ=>zzF n i p.1 p.2):=by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih => 
    let F : (ℝ×ℝ)->ℝ->ℝ:=fun p x=>zzF n i.flip (p.1-x) x/(max 1 x)
    have jI : Continuous (fun q : (ℝ×ℝ)×ℝ=>zzF n i.flip (q.1.1-q.2) q.2):=
      (ih i.flip).comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_snd)
    have nJ : Continuous (fun q : (ℝ×ℝ)×ℝ=>(max 1 q.2)⁻¹):=
      (continuous_const.max continuous_snd).inv₀ (fun q=>ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 q.2)))
    have hF : Continuous F.uncurry:=by
      have he : F.uncurry = (fun q : (ℝ×ℝ)×ℝ=>zzF n i.flip (q.1.1-q.2) q.2) *
          (fun q=>(max 1 q.2)⁻¹):=by
        funext ⟨p,x⟩
        exact div_eq_mul_inv _ _
      rw [he]
      exact jI.mul nJ
    exact eH F hF (fun p=>upperCutoff i p.1 p.2) (gW i)
theorem gS (n : ℕ) (i : Side) (r b : ℝ) :
    zzF (n+1) i r b =
      ∫ x in (1:ℝ)..upperCutoff i r b,zzF n i.flip (r-x) x/x:=by
  change (∫ x in (1:ℝ)..upperCutoff i r b,zzF n i.flip (r-x) x/(max 1 x)) = _
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (bC i r b).1] at hx
  dsimp only
  rw [max_eq_right hx.1]
theorem eX (n : ℕ) {r b : ℝ} (hr : r ≤ 4) :
    zzF (n+1) .odd r b=0:=by
  rw [zzF,iz hr,intervalIntegral.integral_same]
theorem gT (n : ℕ) (i : Side) {r b : ℝ} (hr : r ≤ (n:ℝ)+1) :
    zzF (n+2) i r b=0:=by
  induction n generalizing i r b with
  | zero => 
    cases i with
    | odd => exact eX 1 (by norm_num at hr; linarith)
    | even => 
      rw [zzF]
      calc
        _ = ∫ _x in (1:ℝ)..upperCutoff .even r b,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (bC .even r b).1] at hx
          dsimp only [Side.flip]
          rw [eX 0 (by norm_num at hr; linarith [hx.1]),zero_div]
        _ = 0:=by simp
  | succ n ih => 
    rw [show n+1+2=(n+2)+1 by omega,zzF]
    calc
      _ = ∫ _x in (1:ℝ)..upperCutoff i r b,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (bC i r b).1] at hx
        dsimp only
        have jI : r-x ≤ (n:ℝ)+1:=by push_cast at hr; linarith [hx.1]
        rw [ih i.flip jI,zero_div]
      _ = 0:=by simp
end ErdosContinuousBoundary
end
section
open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
noncomputable def boundaryIntegrand (n : ℕ) (i : Side) (r x : ℝ) : ℝ:=
  zzF n i.flip (r-x) x/(max 1 x)
theorem bB (n : ℕ) (i : Side) (r : ℝ) :
    Continuous (boundaryIntegrand n i r):=by
  have hc : Continuous (fun x : ℝ=>zzF n i.flip (r-x) x):=
    (gU n i.flip).comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hd : Continuous (fun x : ℝ=>(max 1 x)⁻¹):=
    (continuous_const.max continuous_id).inv₀ (fun x=>ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 x)))
  have he : boundaryIntegrand n i r = (fun x=>zzF n i.flip (r-x) x)*(fun x=>(max 1 x)⁻¹):=by
    funext x
    exact div_eq_mul_inv _ _
  rw [he]
  exact hc.mul hd
theorem eK (n : ℕ) (i : Side) (r b : ℝ) : |zzF n i r b| ≤ 1:=by
  induction n generalizing i r b with
  | zero => norm_num [zzF]
  | succ n ih => 
    have hf (x : ℝ) : |zzF n i.flip (r-x) x/(max 1 x)| ≤ 1:=by
      have hd : 0 < max (1:ℝ) x:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [abs_div,abs_of_pos hd]
      exact (div_le_one hd).mpr ((ih i.flip (r-x) x).trans (le_max_left 1 x))
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=upperCutoff i r b)
      (C:=1) (f:=fun x=>zzF n i.flip (r-x) x/(max 1 x))
      (fun x _=>by simpa only [Real.norm_eq_abs] using hf x)
    have hc:=bC i r b
    change |zzF (n+1) i r b| ≤ 1
    rw [Real.norm_eq_abs,one_mul,abs_of_nonneg (by linarith : 0 ≤ upperCutoff i r b-1)] at h
    exact h.trans (by linarith)
theorem dM (n : ℕ) (i : Side) (r x : ℝ) :
    |boundaryIntegrand n i r x| ≤ 1:=by
  have hd : 0 < max (1:ℝ) x:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [boundaryIntegrand,abs_div,abs_of_pos hd]
  exact (div_le_one hd).mpr ((eK n i.flip (r-x) x).trans (le_max_left 1 x))
end ErdosContinuousBoundary
end
section
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
theorem gr (n : ℕ) (i : Side) (b r s : ℝ) :
    |zzF n i r b-zzF n i s b| ≤ (n:ℝ)*|r-s|:=by
  induction n generalizing i b r s with
  | zero => simp [zzF]
  | succ n ih => 
    let D : ℝ:=(n:ℝ)*|r-s|
    have hD : 0 ≤ D:=by dsimp [D]; positivity
    have hFG (x : ℝ) : |boundaryIntegrand n i r x-boundaryIntegrand n i s x| ≤ D:=by
      have hd : 0 < max (1:ℝ) x:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ka:=ih i.flip x (r-x) (s-x)
      have he : (r-x)-(s-x)=r-s:=by ring
      rw [he] at ka
      unfold boundaryIntegrand
      rw [← sub_div,abs_div,abs_of_pos hd]
      exact (div_le_div_of_nonneg_right ka hd.le).trans (div_le_self hD (le_max_left 1 x))
    have h:=dt
      (boundaryIntegrand n i r) (boundaryIntegrand n i s)
      (bB n i r) (bB n i s)
      (upperCutoff i r b) (upperCutoff i s b) D (bC i r b) hD hFG
      (dM n i s)
    have hc:=gz i b r s
    have hh : |zzF (n+1) i r b-zzF (n+1) i s b| ≤ D+|r-s|:=
      h.trans (add_le_add le_rfl hc)
    simpa only [D,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hh
theorem gs (n : ℕ) (i : Side) (r b c : ℝ) :
    |zzF n i r b-zzF n i r c| ≤ |b-c|:=by
  cases n with
  | zero => simp [zzF]
  | succ n => 
    have h:=dt
      (boundaryIntegrand n i r) (boundaryIntegrand n i r)
      (bB n i r) (bB n i r)
      (upperCutoff i r b) (upperCutoff i r c) 0 (bC i r b) le_rfl
      (by intro x; simp) (dM n i r)
    have hh : |zzF (n+1) i r b-zzF (n+1) i r c| ≤
        |upperCutoff i r b-upperCutoff i r c|:=by simpa only [zero_add] using! h
    exact hh.trans (gA i r b c)
theorem fE (n : ℕ) (i : Side) (r : ℝ) :
    LipschitzWith ((n:NNReal)+1) (fun x=>zzF n i (r-x) x):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  have h1:=gr n i x (r-x) (r-y)
  have he : (r-x)-(r-y)=-(x-y):=by ring
  rw [he,abs_neg] at h1
  have h2:=gs n i (r-y) x y
  calc
    _ = |(zzF n i (r-x) x-zzF n i (r-y) x)+
        (zzF n i (r-y) x-zzF n i (r-y) y)|:=by congr 1; ring
    _ ≤ |zzF n i (r-x) x-zzF n i (r-y) x|+
        |zzF n i (r-y) x-zzF n i (r-y) y|:=abs_add_le _ _
    _ ≤ (n:ℝ)*|x-y|+|x-y|:=add_le_add h1 h2
    _ = _:=by ring
end ErdosContinuousBoundary
end
section
open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
open ErdosMonotoneQuadrature
def ar (i : Side) (r b : ℝ) (closed : Bool) : Set ℝ:=
  {x | 1 < x /\ x ≤ 2 /\ (if closed then x ≤ b else x < b) /\ ao i r x}
theorem cI (i : Side) (r b : ℝ) :
    ar i r b true=Ioc 1 (upperCutoff i r b):=by
  ext x
  exact (kx i r b x).symm
theorem gk (i : Side) (r b : ℝ) :
    ar i r b false=Ioc 1 (upperCutoff i r b) ∩ Iio b:=by
  rw [← cI]
  ext x
  change (1 < x /\ x ≤ 2 /\ x < b /\ ao i r x) ↔
    (1 < x /\ x ≤ 2 /\ x ≤ b /\ ao i r x) /\ x < b
  constructor
  · rintro ⟨h1,h2,hb,hg⟩
    exact ⟨⟨h1,h2,hb.le,hg⟩,hb⟩
  · rintro ⟨⟨h1,h2,_hb,hg⟩,hb⟩
    exact ⟨h1,h2,hb,hg⟩
theorem gt (i : Side) (r b : ℝ) :
    ar i r b false=Ioc 1 (upperCutoff i r b) \ {b}:=by
  rw [← cI]
  ext x
  change (1 < x /\ x ≤ 2 /\ x < b /\ ao i r x) ↔
    (1 < x /\ x ≤ 2 /\ x ≤ b /\ ao i r x) /\ x ≠ b
  constructor
  · rintro ⟨h1,h2,hb,hg⟩
    exact ⟨⟨h1,h2,hb.le,hg⟩,ne_of_lt hb⟩
  · rintro ⟨⟨h1,h2,hb,hg⟩,hne⟩
    exact ⟨h1,h2,lt_of_le_of_ne hb hne,hg⟩
theorem ci (i : Side) (r b : ℝ) (closed : Bool) :
    (ar i r b closed).OrdConnected:=by
  cases closed with
  | false => rw [gk]; exact ordConnected_Ioc.inter ordConnected_Iio
  | true => rw [cI]; exact ordConnected_Ioc
theorem dG (i : Side) (r b : ℝ) (closed : Bool) :
    ar i r b closed ⊆ Icc 1 2:=fun _ hx=>⟨hx.1.le,hx.2.1⟩
theorem fO (g : ℝ->ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (ax : J ⊆ Icc 1 2) :
    (∫ x in J,g x ∂referenceMeasure 1 2)=∫ x in J,g x/x:=by
  rw [referenceMeasure,aG _ (by norm_num : (0:ℝ)<1) _ hJ,
    Measure.restrict_restrict hJ,inter_eq_left.mpr ax]
  apply setIntegral_congr_fun hJ
  intro x hx
  dsimp only
  rw [br (ax hx).1]
  simp only [div_eq_mul_inv,mul_comm]
theorem gj (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool) :
    (∫ x in ar i r b closed,zzF n i.flip (r-x) x ∂referenceMeasure 1 2)=
      zzF (n+1) i r b:=by
  rw [fO _ (ci i r b closed).measurableSet
    (dG i r b closed),gS,
    intervalIntegral.integral_of_le (bC i r b).1]
  cases closed with
  | true => rw [cI]
  | false => 
    rw [gt]
    exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton b))
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
noncomputable def truncatedReference (N : ℕ) (i : Side) (r b : ℝ) : ℝ:=
  ∑ n ∈ Finset.range N,(-1:ℝ)^n*zzF n i r b
theorem gi (n : ℕ) (hn : 2 ≤ n) (i : Side) {r b : ℝ}
    (hr : r ≤ (n:ℝ)-1) : zzF n i r b=0:=by
  have he : n=(n-2)+2:=by omega
  rw [he]
  apply gT
  have hc : ((n-2:ℕ):ℝ)=(n:ℝ)-2:=by rw [Nat.cast_sub hn]; norm_num
  linarith
theorem en {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (i : Side) {r b : ℝ} (hr : r ≤ (N:ℝ)-1) :
    truncatedReference N i r b=truncatedReference M i r b:=by
  unfold truncatedReference
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro n _hnM hnN
  have hNn : N ≤ n:=le_of_not_gt (by simpa only [Finset.mem_range] using hnN)
  have hrn : r ≤ (n:ℝ)-1:=hr.trans (sub_le_sub_right (by exact_mod_cast hNn) 1)
  rw [gi n (hN.trans hNn) i hrn,mul_zero]
noncomputable def referenceDepth (r : ℝ) : ℕ:=⌈max r 0⌉₊+3
theorem cT (r : ℝ) : 2 ≤ referenceDepth r /\ r ≤ (referenceDepth r : ℝ)-1:=by
  have h:=Nat.le_ceil (max r 0)
  have hr : r ≤ max r 0:=le_max_left _ _
  unfold referenceDepth
  constructor
  · omega
  · push_cast
    linarith
noncomputable def boundaryReference (i : Side) (r b : ℝ) : ℝ:=
  truncatedReference (referenceDepth r) i r b
theorem fm (N : ℕ) (hN : 2 ≤ N) (i : Side)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) : boundaryReference i r b=truncatedReference N i r b:=by
  unfold boundaryReference
  rcases le_total (referenceDepth r) N with h | h
  · exact en (cT r).1 h i (cT r).2
  · exact (en hN h i hr).symm
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure
theorem fP (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->(primeMeasure w 2).real (Icc 1 2) ≤ 1 /\
      ∀ (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool),
        |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ ar i r b closed then
          (p:ℝ)⁻¹*zzF n i.flip (r-zzA w p) (zzA w p) else 0)-
          zzF (n+1) i r b| ≤ (12*(n:ℝ)+15)*boundaryPrimeError c C w:=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=gG aJ
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw
  obtain ⟨fI,hdiscr⟩:=h w hw
  refine ⟨fI,?_⟩
  intro n i r b closed
  have hJ:=ci i r b closed
  have ax:=dG i r b closed
  let:=dx (u:=1) (v:=2) (by norm_num)
  have hq:=ft (primeMeasure w 2) (referenceMeasure 1 2)
    (fun x=>zzF n i.flip (r-x) x) ((n:NNReal)+1) 1 (boundaryPrimeError c C w)
    (by norm_num) (fE n i.flip r).lipschitzOnWith
    (fun x _=>eK n i.flip (r-x) x) hdiscr hJ ax
  rw [bu w 2 _ hJ.measurableSet,gj] at hq
  simp only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] at hq
  calc
    _ ≤ 3*boundaryPrimeError c C w*(1+4*((n:ℝ)+1)):=hq
    _ = _:=by ring
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.DiscreteBoundaryTerms
open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferencePruning ReferencePrefixRecurrence
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable def D (n : ℕ) (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) : ℝ:=
  ∑ ps ∈ (referencePrefixes w P i r).filter (fun ps=>ps.length=n),prefixWeight ps
theorem oF (n : ℕ) (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) :
    D n w P i r=∑ ps ∈ an P,
      if admitted w i r ps /\ ps.length=n then prefixWeight ps else 0:=by
  rw [D,referencePrefixes,Finset.filter_filter,Finset.sum_filter]
theorem pi (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) : D 0 w P i r=1:=by
  have he : (referencePrefixes w P i r).filter (fun ps=>ps.length=0)={[]}:=by
    ext ps
    simp only [Finset.mem_filter,List.length_eq_zero_iff,Finset.mem_singleton]
    constructor
    · exact fun h=>h.2
    · intro hp
      subst ps
      refine ⟨Finset.mem_filter.mpr ⟨ay.mpr ⟨by simp,by simp⟩,trivial⟩,rfl⟩
  rw [D,he,Finset.sum_singleton]
  simp [prefixWeight]
theorem lR (n : ℕ) (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) :
    D (n+1) w P i r=∑ p ∈ P,if ao i r (zzA w p) then
      (p:ℝ)⁻¹*D n w (P.filter (fun q=>q<p)) i.flip (r-zzA w p) else 0:=by
  rw [oF,gL]
  have oV : (if admitted w i r [] /\ ([]:List ℕ).length=n+1 then prefixWeight [] else 0)=0:=by simp
  rw [oV,zero_add]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hc : ao i r (zzA w p)
  · rw [if_pos hc,oF,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ps _hps
    simp only [admitted,hc,true_and,List.length_cons,Nat.add_right_cancel_iff]
    split_ifs <;> simp [prefixWeight]
  · simp [admitted,hc]
end NumberTheoryLean.DiscreteBoundaryTerms
end
section
namespace NumberTheoryLean.DiscreteBoundaryDepth
open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission DiscreteBoundaryTerms
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
theorem jl {w r : ℝ} {p : ℕ} (hp : 1 < zzA w p) (hr : r ≤ 4) :
    ¬ao .odd r (zzA w p):=by
  intro h
  have hh:=(le_max_right (2*zzA w p) (zzA w p+2)).trans h
  nlinarith
theorem jr (n : ℕ) (w : ℝ) (P : Fs ℕ) {r : ℝ}
    (hP : ∀ p ∈ P,1 < zzA w p) (hr : r ≤ 4) : D (n+1) w P .odd r=0:=by
  rw [lR]
  apply Finset.sum_eq_zero
  intro p hp
  rw [if_neg (jl (hP p hp) hr)]
theorem mT (w : ℝ) (P : Fs ℕ) (i : Side) {r : ℝ}
    (hP : ∀ p ∈ P,1 < zzA w p) (hr : r ≤ 1) : D 2 w P i r=0:=by
  cases i with
  | odd => exact jr 1 w P hP (by linarith)
  | even => 
    rw [show (2:ℕ)=1+1 from rfl,lR]
    apply Finset.sum_eq_zero
    intro p hp
    have ht : D 1 w (P.filter (fun q=>q<p)) .odd (r-zzA w p)=0:=
      jr 0 w _ (fun q hq=>hP q (Finset.mem_filter.mp hq).1) (by have hx:=hP p hp; linarith)
    simp only [ao,ite_true,Side.flip,ht,mul_zero]
theorem oa (n : ℕ) (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ)
    (hP : ∀ p ∈ P,1 < zzA w p) (hr : r ≤ (n:ℝ)+1) : D (n+2) w P i r=0:=by
  induction n generalizing P i r with
  | zero => exact mT w P i hP (by simpa only [Nat.cast_zero,zero_add] using hr)
  | succ n ih => 
    rw [show n+1+2=(n+2)+1 by omega,lR]
    apply Finset.sum_eq_zero
    intro p hp
    have hx:=hP p hp
    have hr' : r-zzA w p ≤ (n:ℝ)+1:=by
      push_cast at hr
      linarith
    have hz:=ih (P:=P.filter (fun q=>q<p)) (i:=i.flip) (r:=r-zzA w p)
      (fun q hq=>hP q (Finset.mem_filter.mp hq).1) hr'
    simp only [hz,mul_zero,ite_self]
theorem iC {w : ℝ} {P : Fs ℕ} {ps : List ℕ}
    (hP : ∀ p ∈ P,1 < zzA w p) (hm : ∀ p ∈ ps,p ∈ P) : 0 < prefixWeight ps:=by
  induction ps with
  | nil => simp [prefixWeight]
  | cons p ps ih => 
    have hp:=hP p (hm p (by simp))
    have hp0 : p ≠ 0:=by
      intro he
      simp only [he,zzA,Nat.cast_zero,Real.log_zero,zero_div] at hp
      linarith
    have hpr : 0 < (p:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hp0
    have ht:=ih (fun q hq=>hm q (by simp [hq]))
    simpa only [prefixWeight,List.map_cons,List.prod_cons] using mul_pos (inv_pos.mpr hpr) ht
theorem jf {w r : ℝ} {P : Fs ℕ} {i : Side} {ps : List ℕ}
    (hP : ∀ p ∈ P,1 < zzA w p) (hp : ps ∈ referencePrefixes w P i r) :
    0 < D ps.length w P i r:=by
  apply Finset.sum_pos' (fun qs _=>jk qs)
  refine ⟨ps,Finset.mem_filter.mpr ⟨hp,rfl⟩,?_⟩
  exact iC hP (ay.mp (Finset.mem_filter.mp hp).1).2
theorem jR {w r : ℝ} {P : Fs ℕ} {i : Side} {N : ℕ}
    (hP : ∀ p ∈ P,1 < zzA w p) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1)
    {ps : List ℕ} (hp : ps ∈ referencePrefixes w P i r) : ps.length<N:=by
  by_contra hn
  have oQ : N ≤ ps.length:=le_of_not_gt hn
  have px : 2 ≤ ps.length:=hN.trans oQ
  have he : ps.length-2+2=ps.length:=Nat.sub_add_cancel px
  have oE : (N:ℝ) ≤ (ps.length:ℝ):=by exact_mod_cast oQ
  have hecast : ((ps.length-2:ℕ):ℝ)+2=(ps.length:ℝ):=by exact_mod_cast he
  have hr' : r ≤ ((ps.length-2:ℕ):ℝ)+1:=by linarith
  have hz:=oa (ps.length-2) w P i r hP hr'
  rw [he] at hz
  have fD:=jf hP hp
  rw [hz] at fD
  linarith
end NumberTheoryLean.DiscreteBoundaryDepth
end
section
namespace NumberTheoryLean.DiscreteBoundaryExpansion
open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission DiscreteBoundaryTerms DiscreteBoundaryDepth
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
theorem fd (w : ℝ) (P : Fs ℕ) (i : Side) (r : ℝ) (N : ℕ)
    (hP : ∀ p ∈ P,1 < zzA w p) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1) :
    referencePolynomial w P i r=∑ n ∈ Finset.range N,(-1:ℝ)^n*D n w P i r:=by
  have ok : ∀ ps ∈ referencePrefixes w P i r,ps.length ∈ Finset.range N:=by
    intro ps hp
    exact Finset.mem_range.mpr (jR hP hN hr hp)
  have hf:=Finset.sum_fiberwise_of_maps_to (g:=List.length) ok
    (fun ps : List ℕ=>(-1:ℝ)^ps.length*prefixWeight ps)
  calc
    _ = ∑ n ∈ Finset.range N,∑ ps ∈ (referencePrefixes w P i r).filter (fun ps=>ps.length=n),
        (-1:ℝ)^ps.length*prefixWeight ps:=hf.symm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [D,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ps hp
      rw [(Finset.mem_filter.mp hp).2]
end NumberTheoryLean.DiscreteBoundaryExpansion
end
section
namespace NumberTheoryLean.ActualDiscreteBoundaryTerms
open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferenceProductsBasics ReferenceSourcePrimeSets
open DiscreteBoundaryTerms DiscreteBoundaryDepth DiscreteBoundaryExpansion
open ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable def actualD (n : ℕ) (w b : ℝ) (closed : Bool) (i : Side) (r : ℝ) : ℝ:=
  D n w (availablePrimes w (w^b) closed) i r
theorem lO (w b : ℝ) (closed : Bool) (i : Side) (r : ℝ) : actualD 0 w b closed i r=1:=
  pi w _ i r
theorem dl {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) {p : ℕ}
    (hp : p ∈ availablePrimes w (w^b) closed) : 1 < zzA w p /\ zzA w p ≤ b:=by
  obtain ⟨_hp,hlo,iF⟩:=(av hw b closed p).mp hp
  refine ⟨hlo,?_⟩
  cases closed
  · exact iF.le
  · exact iF
theorem gX {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) {p : ℕ}
    (hp : p ∈ availablePrimes w (w^b) closed) :
    availablePrimes w (w^zzA w p) false=
      (availablePrimes w (w^b) closed).filter (fun q=>q<p):=
  gB hw closed hp
theorem lP (n : ℕ) {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (i : Side) (r : ℝ) :
    actualD (n+1) w b closed i r=
      ∑ p ∈ availablePrimes w (w^b) closed,if ao i r (zzA w p) then
        (p:ℝ)⁻¹*actualD n w (zzA w p) false i.flip (r-zzA w p) else 0:=by
  unfold actualD
  rw [lR]
  apply Finset.sum_congr rfl
  intro p hp
  rw [gX hw b closed hp]
theorem gH {w b : ℝ} (hw : 1 < w) (_hb1 : 1 ≤ b) (hb2 : b ≤ 2) (closed : Bool) :
    ∀ p ∈ availablePrimes w (w^b) closed,1 < zzA w p /\ zzA w p ≤ 2:=by
  intro p hp
  have h:=dl hw b closed hp
  exact ⟨h.1,h.2.trans hb2⟩
theorem fR {w b : ℝ} (hw : 1 < w) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (N : ℕ) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1) :
    referencePolynomial w (availablePrimes w (w^b) closed) i r=
      ∑ n ∈ Finset.range N,(-1:ℝ)^n*actualD n w b closed i r:=
  fd w _ i r N (fun p hp=>(gH hw hb1 hb2 closed p hp).1) hN hr
end NumberTheoryLean.ActualDiscreteBoundaryTerms
end
section
open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.ReferenceProductsBasics NumberTheoryLean.ReferenceSourcePrimeSets
open NumberTheoryLean.ActualDiscreteBoundaryTerms NumberTheoryLean.HarmonicPrimeAtomicMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure
theorem gu {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2) (closed : Bool) :
    availablePrimes w (w^b) closed ⊆ Nat.primesLE ⌊w^(2:ℝ)⌋₊:=by
  intro p hp
  have hpm:=(av hw b closed p).mp hp
  have hx:=(dl hw b closed hp).2.trans hb
  have oO:=(aX hw (by exact_mod_cast hpm.1.pos)).mp hx
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0 < w) 2).le).mpr oO,hpm.1⟩
theorem ez {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊) :
    zzA w p ∈ ar i r b closed ↔
      p ∈ availablePrimes w (w^b) closed /\ ao i r (zzA w p):=by
  have aJ:=(Nat.mem_primesLE.mp hp).2
  constructor
  · intro h
    refine ⟨(av hw b closed p).mpr ⟨aJ,h.1,?_⟩,h.2.2.2⟩
    exact h.2.2.1
  · rintro ⟨hP,kc⟩
    have h:=(av hw b closed p).mp hP
    have hx2:=(dl hw b closed hP).2.trans hb
    exact ⟨h.2.1,hx2,h.2.2,kc⟩
theorem jQ {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (F : ℕ->ℝ) :
    (∑ p ∈ availablePrimes w (w^b) closed,if ao i r (zzA w p) then
      (p:ℝ)⁻¹*F p else 0) =
    ∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ ar i r b closed then
      (p:ℝ)⁻¹*F p else 0:=by
  have ax:=gu hw hb closed
  calc
    _ = ∑ p ∈ availablePrimes w (w^b) closed,if zzA w p ∈ ar i r b closed then
        (p:ℝ)⁻¹*F p else 0:=by
      apply Finset.sum_congr rfl
      intro p hp
      have he : zzA w p ∈ ar i r b closed ↔ ao i r (zzA w p):=by
        rw [ez hw hb closed i r (ax hp)]
        simp only [hp,true_and]
      simp only [he]
    _ = _:=Finset.sum_subset ax (by
      intro p hp gD
      apply if_neg
      intro kc
      exact gD ((ez hw hb closed i r hp).mp kc).1)
theorem iH (n : ℕ) {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) :
    actualD (n+1) w b closed i r =
      ∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ ar i r b closed then
        (p:ℝ)⁻¹*actualD n w (zzA w p) false i.flip (r-zzA w p) else 0:=by
  rw [lP n hw b closed i r]
  exact jQ hw hb closed i r _
theorem gq (w : ℝ) (i : Side) (r b : ℝ) (closed : Bool)
    (F G : ℕ->ℝ) (A : ℝ)
    (hFG : ∀ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,zzA w p ∈ ar i r b closed->|F p-G p| ≤ A) :
    |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ ar i r b closed then (p:ℝ)⁻¹*F p else 0)-
      (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ ar i r b closed then (p:ℝ)⁻¹*G p else 0)| ≤
      A*(primeMeasure w 2).real (ar i r b closed):=by
  rw [dS w 2 (ci i r b closed).measurableSet,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  by_cases hg : zzA w p ∈ ar i r b closed
  · rw [if_pos hg,if_pos hg,if_pos hg,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
    have h:=mul_le_mul_of_nonneg_left (hFG p hp hg) (by positivity : 0 ≤ (p:ℝ)⁻¹)
    simpa only [mul_comm] using h
  · simp only [hg,ite_false,sub_self,abs_zero,mul_zero,le_refl]
end ErdosContinuousBoundary
end
section
open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.ActualDiscreteBoundaryTerms NumberTheoryLean.HarmonicPrimeAtomicMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure
theorem fy (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ (n : ℕ) (w : ℝ),w₀ ≤ w->∀ (i : Side) (r b : ℝ) (closed : Bool),
      1 ≤ b->b ≤ 2->
      |actualD n w b closed i r-zzF n i r b| ≤ 15*(n:ℝ)^2*boundaryPrimeError c C w:=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,hControl⟩:=fP aJ
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro n
  induction n with
  | zero => 
    intro w _hw i r b closed _hb1 _hb2
    rw [lO]
    norm_num [zzF]
  | succ n ih => 
    intro w hw i r b closed _hb1 hb2
    have hw1 : 1 < w:=hw₀.trans_le hw
    obtain ⟨ke,hStep⟩:=hControl w hw
    let E:=boundaryPrimeError c C w
    have hE : 0 ≤ E:=by dsimp [E,boundaryPrimeError]; positivity
    let A:=15*(n:ℝ)^2*E
    have hA : 0 ≤ A:=by dsimp [A]; positivity
    let J:=ar i r b closed
    let F : ℕ->ℝ:=fun p=>actualD n w (zzA w p) false i.flip (r-zzA w p)
    let G : ℕ->ℝ:=fun p=>zzF n i.flip (r-zzA w p) (zzA w p)
    have hFG : ∀ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,zzA w p ∈ J->|F p-G p| ≤ A:=by
      intro p _hp hJ
      exact ih w hw i.flip (r-zzA w p) (zzA w p) false hJ.1.le hJ.2.1
    have fg:=gq w i r b closed F G A hFG
    have hM : (primeMeasure w 2).real J ≤ 1:=
      (measureReal_mono (dG i r b closed)).trans ke
    have fg' :
        |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*F p else 0)-
          (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*G p else 0)| ≤ A:=by
      exact fg.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hA)
    have kR:=hStep n i r b closed
    have heq:=iH n hw1 hb2 closed i r
    rw [heq]
    calc
      _ ≤ A+(12*(n:ℝ)+15)*E:=by
        have he :
            (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*F p else 0)-zzF (n+1) i r b =
            ((∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*F p else 0)-
              (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*G p else 0))+
            ((∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*G p else 0)-zzF (n+1) i r b):=by ring
        change |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*F p else 0)-zzF (n+1) i r b| ≤ _
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add fg' kR)
      _ = (15*(n:ℝ)^2+(12*(n:ℝ)+15))*E:=by dsimp [A]; ring
      _ ≤ 15*((n+1:ℕ):ℝ)^2*E:=by
        apply mul_le_mul_of_nonneg_right _ hE
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) n]
end ErdosContinuousBoundary
end
section
open _root_.MeasureTheory _root_.Set _root_.Finset _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.ReferenceProductsBasics NumberTheoryLean.ActualDiscreteBoundaryTerms
theorem iq {c C w : ℝ} (hC : 0 ≤ C) (hw : 1 < w)
    (hterms : ∀ (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool),1 ≤ b->b ≤ 2->
      |actualD n w b closed i r-zzF n i r b| ≤ 15*(n:ℝ)^2*boundaryPrimeError c C w)
    (N : ℕ) (hN : 2 ≤ N) (i : Side) (r b : ℝ) (closed : Bool)
    (hr : r ≤ (N:ℝ)-1) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    |referencePolynomial w (availablePrimes w (w^b) closed) i r-boundaryReference i r b| ≤
      15*(N:ℝ)^3*boundaryPrimeError c C w:=by
  rw [fR hw hb1 hb2 closed i r N hN hr,
    fm N hN i hr,truncatedReference,← Finset.sum_sub_distrib]
  have hE : 0 ≤ boundaryPrimeError c C w:=by unfold boundaryPrimeError; positivity
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        |(-1:ℝ)^n*actualD n w b closed i r-(-1:ℝ)^n*zzF n i r b|:=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range N,15*(N:ℝ)^2*boundaryPrimeError c C w:=by
      apply Finset.sum_le_sum
      intro n hn
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply (hterms n i r b closed hb1 hb2).trans
      have hnN : (n:ℝ) ≤ N:=by exact_mod_cast (Finset.mem_range.mp hn).le
      gcongr
    _ = _:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
theorem dV (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ /\ ∀ w : ℝ,w₀ ≤ w->∀ (i : Side) (r b : ℝ) (closed : Bool),
      r ≤ R->1 ≤ b->b ≤ 2->
      |referencePolynomial w (availablePrimes w (w^b) closed) i r-boundaryReference i r b| ≤ eps:=by
  obtain ⟨c,C,wD,hc,hC,hwD,hD⟩:=fy aJ
  let N:=referenceDepth R
  have hN : 2 ≤ N:=(cT R).1
  have oX : R ≤ (N:ℝ)-1:=(cT R).2
  have ht:=(bZ hc C).const_mul (15*(N:ℝ)^3)
  have he:=ht.eventually (Iio_mem_nhds (by simpa only [mul_zero] using heps))
  obtain ⟨wE,hwE⟩:=eventually_atTop.mp he
  refine ⟨max wD wE,hwD.trans_le (le_max_left _ _),?_⟩
  intro w hw i r b closed hr hb1 hb2
  have hwd : wD ≤ w:=(le_max_left _ _).trans hw
  have hwe:=hwE w ((le_max_right _ _).trans hw)
  have hh:=iq hC.le (hwD.trans_le hwd)
    (fun n j s a cl ha1 ha2=>hD n w hwd j s a cl ha1 ha2)
    N hN i r b closed (hr.trans oX) hb1 hb2
  exact hh.trans hwe.le
theorem gF (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ /\ ∀ w : ℝ,w₀ ≤ w->∀ (i : Side) (r : ℝ),r ≤ R->
      |referencePolynomial w (boundaryPrimes w) i r-boundaryReference i r 2| ≤ eps:=by
  obtain ⟨w₀,hw₀,h⟩:=dV aJ R eps heps
  refine ⟨w₀,hw₀,?_⟩
  intro w hw i r hr
  simpa only [availablePrimes_closed,boundaryPrimes] using h w hw i r 2 true hr (by norm_num) le_rfl
end ErdosContinuousBoundary
end
end Erdos970
end OAI
namespace OAI.Erdos970
section
namespace LocalBoundary
open ErdosPrimeInputs.HarmonicPrimeMeasure
def Harmonic : Prop:=∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))
open Filter Topology Finset Real
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
open NumberTheoryLean.ReferenceSourcePrimeSets
open ErdosContinuousBoundary
noncomputable def M (w : ℝ):=∑ p ∈ boundaryPrimes w,(p:ℝ)⁻¹
noncomputable def V (w : ℝ):=∏ p ∈ boundaryPrimes w,(1-(p:ℝ)⁻¹)
theorem lN {w : ℝ} (hw : 1 < w) : M w = harmonicMass w false true 1 2:=by
  classical
  unfold M boundaryPrimes primesBetween harmonicMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p:ℝ):=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have up : (p:ℝ) ≤ w^(2:ℝ):=(Nat.le_floor_iff (rpow_pos_of_pos (by linarith) _).le).mp (Nat.mem_primesLE.mp hp).1
  have he : ErdosPrimeInputs.PrimeEndpoints.intervalGuard false true 1 2 (zzA w p) ↔ w < p:=by
    change (1 < log p/log w /\ log p/log w ≤ 2) ↔ w < p
    rw [bm hw hp0,aX hw hp0,Real.rpow_one,and_iff_left up]
  simp only [he]
theorem jX (hp : Harmonic) : Tendsto M atTop (𝓝 (log 2)):=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=hp
  have hl:=bZ hc C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hl : Tendsto (fun w=>log 2 - boundaryPrimeError c C w) atTop (𝓝 (log 2)))
    (by simpa using tendsto_const_nhds.add hl : Tendsto (fun w=>log 2 + boundaryPrimeError c C w) atTop (𝓝 (log 2)))
  all_goals
    filter_upwards [eventually_ge_atTop w₀] with w hw
    have he:=h w hw 1 2 (by norm_num) (by norm_num) false true
    rw [← lN (hw₀.trans_le hw),log_one,sub_zero,one_mul] at he
    dsimp only [boundaryPrimeError]
    obtain ⟨h1,h2⟩:=abs_le.mp he
    linarith
theorem jP (hp : Harmonic) : Tendsto V atTop (𝓝 (1/2)):=by
  let μ:=fun p : ℕ=>(p:ℝ)⁻¹
  have hM:=jX hp
  have kS : Tendsto (fun w : ℝ=>(2/w)*M w) atTop (𝓝 0):=by
    simpa only [zero_mul,mul_zero,div_eq_mul_inv] using
      ((tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_inv_atTop_zero).mul hM
  have hh : Tendsto (fun w=>log (V w) + M w) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ kS
    filter_upwards [eventually_gt_atTop (2:ℝ)] with w hw
    have aV p (h : p ∈ boundaryPrimes w) : 0 ≤ μ p /\ μ p ≤ 1/w /\ μ p < 1/2:=by
      have hwp : w < (p:ℝ):=(Finset.mem_filter.mp h).2
      dsimp [μ]
      refine ⟨by positivity,?_,?_⟩ <;> rw [one_div] <;> apply_rules [inv_anti₀,inv_strictAnti₀] <;> linarith
    have hn p (h : p ∈ boundaryPrimes w) : 1-μ p ≠ 0:=by linarith [(aV p h).2.2]
    change |log (∏ p ∈ boundaryPrimes w,(1-μ p)) + ∑ p ∈ boundaryPrimes w,μ p| ≤ _
    rw [log_prod hn,← Finset.sum_add_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    obtain ⟨hm,hw',hl⟩:=aV p h
    have h':=abs_log_sub_add_sum_range_le (x:=μ p) (by rw [abs_of_nonneg hm]; linarith) 1
    simp only [Finset.sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_of_nonneg hm] at h'
    calc
      |log (1-μ p) + μ p| = |μ p + log (1-μ p)|:=by rw [add_comm]
      _ ≤ (μ p)^2/(1-μ p):=by simpa using h'
      _ ≤ 2*(μ p)^2:=(div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg (sq_nonneg (μ p)) (show 0 ≤ 1-2*μ p by linarith)])
      _ ≤ (2/w)*μ p:=by rw [show 2/w = 2*(1/w) by ring]; nlinarith only [mul_le_mul_of_nonneg_right hw' hm]
  have ht:=(hh.sub hM).rexp
  have cZ : exp (0-log 2) = (1/2:ℝ):=by rw [zero_sub,exp_neg,exp_log (by norm_num)]; norm_num
  rw [cZ] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with w hw
  simp only [add_sub_cancel_right]
  apply exp_log
  apply Finset.prod_pos
  intro p hp
  have hwp : w < (p:ℝ):=(Finset.mem_filter.mp hp).2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
end LocalBoundary
end
end OAI.Erdos970
namespace OmissionBound
open Finset Real
theorem omitted_bound (P : Fs ℕ) (good : Fs ℕ->Prop) [DecidablePred good]
    (a : ℕ->ℝ) (ha : ∀ p ∈ P,0 ≤ a p) (r : ℝ)
    (hg : ∀ s ⊆ P,2*(s.card:ℝ)+4 ≤ r->good s) :
    |(∑ s ∈ P.powerset.filter good,(-1:ℝ)^s.card * ∏ p ∈ s,a p) -
      ∏ p ∈ P,(1-a p)| ≤ exp (2 * ∑ p ∈ P,a p) * exp ((2-r/2)*log 2):=by
  classical
  let m (s : Fs ℕ):=∏ p ∈ s,a p
  let v (s : Fs ℕ):=(-1:ℝ)^s.card * m s
  have pj : (∑ s ∈ P.powerset,v s) = ∏ p ∈ P,(1-a p):=by
    rw [show (∏ p ∈ P,(1-a p))=(∏ p ∈ P,(1+(-a p))) by simp only [sub_eq_add_neg],
      Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.prod_neg,v,m]
  have he:=sum_filter_add_sum_filter_not P.powerset good v
  have eqn : (∑ s ∈ P.powerset.filter good,v s)-(∏ p ∈ P,(1-a p)) =
      -(∑ s ∈ P.powerset.filter (fun s=>¬good s),v s):=by rw [← pj,← he]; ring
  change |(∑ s ∈ P.powerset.filter good,v s)-(∏ p ∈ P,(1-a p))| ≤ _
  rw [eqn,abs_neg]
  let mU:=exp ((2-r/2)*log 2)
  have pN (s : Fs ℕ) (hs : s ∈ P.powerset.filter (fun s=>¬good s)) :
      1 ≤ (2:ℝ)^s.card * mU:=by
    have oQ : r < 2*(s.card:ℝ)+4:=lt_of_not_ge (fun h=>(mem_filter.mp hs).2 (hg s (mem_powerset.mp (mem_filter.mp hs).1) h))
    have hl : 0 ≤ ((s.card:ℝ)+2-r/2)*log 2:=mul_nonneg (by linarith) (log_pos (by norm_num)).le
    dsimp [mU]
    rw [← exp_log (show (0:ℝ)<2 by norm_num)] at ⊢
    simp only [log_exp]
    rw [← exp_nat_mul,← exp_add,one_le_exp_iff]
    rw [exp_log (by norm_num : (0:ℝ)<2)]
    linarith only [hl]
  calc
    _ ≤ ∑ s ∈ P.powerset.filter (fun s=>¬good s),|v s|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.powerset.filter (fun s=>¬good s),((2:ℝ)^s.card*m s)*mU:=by
      apply sum_le_sum
      intro s hs
      have hm : 0 ≤ m s:=prod_nonneg (fun p h=>ha p (mem_powerset.mp (mem_filter.mp hs).1 h))
      simp only [v,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg hm]
      nlinarith only [mul_le_mul_of_nonneg_right (pN s hs) hm]
    _ ≤ (∑ s ∈ P.powerset,(2:ℝ)^s.card*m s)*mU:=by
      rw [sum_mul]
      apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs _
      exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg (fun p h=>ha p (mem_powerset.mp hs h)))) (exp_pos _).le
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      calc
        _ = ∏ p ∈ P,(1+2*a p):=by
          rw [Finset.prod_one_add]
          apply sum_congr rfl
          intro s _
          simp [m,Finset.prod_mul_distrib]
        _ ≤ ∏ p ∈ P,exp (2*a p):=Finset.prod_le_prod (fun p h=>by linarith [ha p h]) (fun p _=>by linarith [Real.add_one_le_exp (2*a p)])
        _ = _:=by rw [← Real.exp_sum,Finset.mul_sum]
end OmissionBound
namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.PrimePrefixMass
open Finset
lemma jV (s : Fs ℕ) :
    prefixWeight (s.sort (· ≥ ·)) = ∏ p ∈ s,(p : ℝ)⁻¹:=by
  have h:=List.prod_toFinset (fun p : ℕ=>(p : ℝ)⁻¹) (s.sort_nodup (· ≥ ·))
  simpa only [Finset.sort_toFinset,prefixWeight] using h.symm
end ErdosPrimeInputs.PrimePrefixMass
end
end OAI.Erdos970
namespace OAI.Erdos970
section
namespace LocalBoundary
open Filter Topology Real Finset
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open scoped Classical
def eS : Side->ℕ | .even=>0 | .odd=>1
def gC (s : Fs ℕ) (p : ℕ):=s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Fs ℕ):=
  ∀ p ∈ s,(gC s p).card % 2 = eS i->
  max (2 * zzA w p) (zzA w p + 2) ≤ r - ∑ q ∈ gC s p,zzA w q
theorem jh (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    admitted w i r l ↔ Flat w i r l.toFinset:=by
  induction l generalizing i r with
  | nil => simp [admitted,Flat]
  | cons h l ih => 
    obtain ⟨hgt,hl'⟩:=List.pairwise_cons.mp hl
    have hn : h ∉ l.toFinset:=by
      intro hh
      exact (lt_irrefl h) (hgt h (List.mem_toFinset.mp hh))
    have hh : gC (insert h l.toFinset) h = {h}:=by
      ext q
      simp only [gC,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hq | hq,hle⟩
        · exact hq
        · exact False.elim ((not_lt_of_ge hle) (hgt q (List.mem_toFinset.mp hq)))
      · rintro rfl
        exact ⟨Or.inl rfl,le_rfl⟩
    have hf (q : ℕ) (hq : q ∈ l.toFinset) :
        gC (insert h l.toFinset) q = insert h (gC l.toFinset q):=by
      have hle:=(hgt q (List.mem_toFinset.mp hq)).le
      simp [gC,filter_insert,hle]
    have hnf (q : ℕ) : h ∉ gC l.toFinset q:=fun hw=>hn (mem_filter.mp hw).1
    have kV (m : ℕ) : (m+1)%2 = eS i ↔ m%2 = eS i.flip:=by
      cases i <;> simp [eS,Side.flip] <;> omega
    have lz : ao i r (zzA w h) ↔
        1 % 2 = eS i->max (2 * zzA w h) (zzA w h + 2) ≤ r - zzA w h:=by
      cases i <;> simp [eS,ao]
    rw [admitted,ih i.flip (r-zzA w h) hl',lz,List.toFinset_cons]
    constructor
    · rintro ⟨hc,ht⟩ q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa only [hh,card_singleton,sum_singleton] using hc (by simpa only [hh,card_singleton] using hqp)
      · rw [hf q hq,card_insert_of_notMem (hnf q)] at hqp
        have hk:=ht q hq ((kV _).mp hqp)
        rw [hf q hq,sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht:=ha h (mem_insert_self h _) (by simpa only [hh,card_singleton] using hk)
        simpa only [hh,sum_singleton] using ht
      · intro q hq hk
        have ht:=ha q (mem_insert_of_mem hq) (by rw [hf q hq,card_insert_of_notMem (hnf q)]; exact (kV _).mpr hk)
        rw [hf q hq,sum_insert (hnf q)] at ht
        linarith
theorem nj (w r : ℝ) (s : Fs ℕ) :
    admitted w .even r (s.sort (· ≥ ·)) ↔ Flat w .even r s:=by
  simpa only [Finset.sort_toFinset] using jh w .even r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
theorem fZ (w r : ℝ) (P : Fs ℕ) (i : Side) :
    referencePolynomial w P i r =
      ∑ s ∈ P.powerset.filter (Flat w i r),(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ)):=by
  classical
  unfold referencePolynomial referencePrefixes an
  rw [Finset.filter_image,Finset.sum_image]
  · apply Finset.sum_congr
    · apply Finset.filter_congr
      intro s _
      simpa only [Finset.sort_toFinset] using jh w i r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
    · intro s _
      rw [jV,Finset.length_sort,div_eq_mul_inv,Finset.prod_inv_distrib]
  · intro a _ b _ h
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h
theorem jp (w r : ℝ) (P : Fs ℕ) (i : Bool) :
    referencePolynomial w P (if i then .odd else .even) r =
    ∑ s ∈ P.powerset.filter (fun s=>∀ p ∈ s,let t : Fs ℕ:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card)->max (2*zzA w p) (zzA w p+2) ≤
        r-∑ q ∈ t,zzA w q),(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ)):=by
  rw [fZ]
  apply Finset.sum_congr _ (fun _ _=>rfl)
  ext s
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Flat,gC,eS,Nat.odd_iff,Nat.even_iff]
open Filter Topology Real Finset
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission NumberTheoryLean.ReferenceSourcePrimeSets
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass ErdosContinuousBoundary
open scoped Classical
theorem kF {w : ℝ} (hw : 1 < w) (s : Fs ℕ) (ax : s ⊆ boundaryPrimes w)
    (i : Side) (r : ℝ) (hr : 2*(s.card:ℝ)+4 ≤ r) : Flat w i r s:=by
  intro p hp _
  have bound {p : ℕ} (hp : p ∈ s) : zzA w p ≤ 2:=by
    have hm:=(av hw 2 true p).1
      (show p ∈ sourcePrimes w 2 true from by simpa only [sourcePrimes,NumberTheoryLean.ReferenceProductsBasics.availablePrimes_closed,boundaryPrimes] using ax hp)
    exact hm.2.2
  have ht : ∑ q ∈ gC s p,zzA w q ≤ ∑ _ ∈ gC s p,(2:ℝ):=
    sum_le_sum fun q hq=>bound (mem_filter.mp hq).1
  have hn : ((gC s p).card:ℝ) ≤ s.card:=by exact_mod_cast card_le_card (filter_subset (p ≤ ·) s)
  simp only [sum_const,nsmul_eq_mul] at ht
  have hx:=bound hp
  exact max_le (by linarith) (by linarith)
theorem kv (hh : Harmonic) : ∀ᶠ w in atTop,∀ (i : Side) (r : ℝ),
   |referencePolynomial w (boundaryPrimes w) i r - V w| ≤
      exp 2 * exp ((2-r/2)*log 2):=by
  have hm:=(jX hh).eventually (eventually_le_nhds (by linarith [Real.log_two_lt_d9] : log 2 < 1))
  filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with w hw hw1
  intro i r
  have h:=OmissionBound.omitted_bound (boundaryPrimes w) (Flat w i r) (fun p=>(p:ℝ)⁻¹)
    (fun _ _=>by positivity) r (fun s hs hr=>kF hw1 s hs i r hr)
  have heq : referencePolynomial w (boundaryPrimes w) i r =
      (∑ s ∈ (boundaryPrimes w).powerset.filter (Flat w i r),(-1:ℝ)^s.card * (∏ p ∈ s,(p:ℝ)⁻¹)):=by
    rw [fZ]
    simp only [div_eq_mul_inv,Finset.prod_inv_distrib]
  rw [heq]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply exp_le_exp.mpr
  dsimp only [M] at hw
  linarith
end LocalBoundary
end
end OAI.Erdos970
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.PairedDeficitPositivity
open Filter Set
open scoped Topology
theorem ff {b : ℝ->ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u,∃ v,HasDerivAt (fun s=>s * b s) v t /\ m ≤ v) :
    m ≤ b u:=by
  have hcM : ContinuousOn (fun s=>s * b s) (Icc l u):=continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s=>s * b s) (interior (Icc l u)):=by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v,hv,_⟩:=hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have lG : ∀ t ∈ interior (Icc l u),m ≤ deriv (fun s=>s * b s) t:=by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v,hv,hm⟩:=hd t ht
    simpa only [hv.deriv] using hm
  have h:=(convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM lG
    l ⟨le_rfl,hlu⟩ u ⟨hlu,le_rfl⟩ hlu
  have dL : l * m ≤ l * b l:=mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u:=lt_of_lt_of_le hl hlu
  nlinarith
theorem db {b : ℝ->ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1),m ≤ b s)
    (hd : ∀ s,r + 1 < s->
      ∃ v,HasDerivAt (fun t=>t * b t) v s /\ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Icc r (r + 1 + n),m ≤ b s:=by
  induction n with
  | zero => simpa using hi
  | succ n ih => 
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1,hsn⟩
    · have dL : r + 1 + n < s:=lt_of_not_ge hsn
      apply ff (l:=r + 1 + n) (by positivity) dL.le
      · exact hc.mono (fun t ht=>by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],le_rfl⟩
      · intro t ht
        obtain ⟨v,hv,hvb⟩:=hd t (by linarith [ht.1,Nat.cast_nonneg (α:=ℝ) n])
        refine ⟨v,hv,le_trans (ih (t - 1) ⟨?_,?_⟩) hvb⟩
        · linarith [ht.1,Nat.cast_nonneg (α:=ℝ) n]
        · push_cast at hs
          linarith [ht.2,hs.2]
theorem cu {b : ℝ->ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1),m ≤ b s)
    (hd : ∀ s,r + 1 < s->
      ∃ v,HasDerivAt (fun t=>t * b t) v s /\ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s:=by
  obtain ⟨n,hn⟩:=exists_nat_ge (s - r - 1)
  exact db hr hc hi hd n s ⟨hs,by linarith⟩
theorem da {b d : ℝ->ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1),0 < b s)
    (hp : ∀ s,r < s->0 < d s)
    (hd : ∀ s,r + 1 < s->
      HasDerivAt (fun t=>t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0):=by
  have lG : ∀ s,r + 1 < s->
      ∃ v,HasDerivAt (fun t=>t * b t) v s /\ b (s - 1) ≤ v:=by
    intro s hs
    exact ⟨_,hd s hs,by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s,r ≤ s->0 ≤ b s:=by
    apply fun s hs=>cu hr hc ?_ lG hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h,hz]
    · exact (hi s ⟨h,hs.2⟩).le
  have fD : ∀ s ∈ Icc (r + 1) (r + 2),0 < b s:=by
    intro s hs
    have eU : StrictMonoOn (fun t=>t * b t) (Icc (r + 1) s):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t=>t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have fI : (r + 1) * b (r + 1) ≤ s * b s:=
      eU.monotoneOn ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ hs.1
    have iV : 0 < b (r + 1):=hi _ ⟨by linarith,le_rfl⟩
    have oJ : 0 < (r + 1) * b (r + 1):=mul_pos (by linarith) iV
    have po : 0 < s:=by linarith [hs.1]
    nlinarith
  obtain ⟨m,hm,hmin⟩:=isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) fD
  have cc : ∀ s,r + 1 ≤ s->m ≤ b s:=by
    intro s hs
    apply cu (r:=r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc,one_add_one_eq_two] using hmin
    · intro t ht
      exact lG t (by linarith)
  intro cZ
  have gd : ∀ᶠ s in atTop,b s < m:=(tendsto_order.mp cZ).2 m hm
  obtain ⟨s,hs,hsm⟩:=(gd.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (cc s hsm)) hs
theorem ef {z : ℝ->ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Icc 1 2,0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r,2 < r /\ z r = 0 /\ ∀ s ∈ Ico 1 r,0 < z s:=by
  have h2 : 0 < z 2:=hi _ ⟨by norm_num,le_rfl⟩
  have hS2 : 2 < S:=by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS,le_of_not_gt h⟩)
  let Z : Set ℝ:=Icc 2 S ∩ z ⁻¹' {0}
  have kZ : ContinuousOn z (Icc 2 S):=hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have lb : IsCompact Z:=isCompact_Icc.of_isClosed_subset
    (kZ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,ht,hzt⟩:=intermediate_value_Icc' hS2.le kZ ⟨hzS,h2.le⟩
  have hne : Z.Nonempty:=⟨t,ht,hzt⟩
  obtain ⟨r,hr⟩:=lb.exists_isLeast hne
  have hr2 : 2 ≤ r:=hr.1.1.1
  have hrS : r ≤ S:=hr.1.1.2
  have hzr : z r = 0:=hr.1.2
  have hr2' : 2 < r:=lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r,hr2',hzr,?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1,hs2⟩
  · by_contra h
    have hz : z s ≤ 0:=le_of_not_gt h
    have hcs : ContinuousOn z (Icc 2 s):=hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t,ht,hzt⟩:=intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz,h2.le⟩
    have htr : r ≤ t:=hr.2 ⟨⟨ht.1,by linarith [ht.2,hs.2]⟩,hzt⟩
    linarith [ht.2,hs.2]
theorem ex {a c : ℝ->ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r,0 < c s)
    (fg : ∀ s,1 ≤ s->0 < a s + c s)
    (hd : ∀ s,2 < s->HasDerivAt (fun t=>t * a t) (-c (s - 1)) s)
    (cZ : Tendsto a atTop (𝓝 0)) : False:=by
  let b : ℝ->ℝ:=fun s=>-a s
  have hbc : ContinuousOn b (Ici r):=ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have lZ : ∀ s,2 < s->HasDerivAt (fun t=>t * b t) (c (s - 1)) s:=by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1),0 < b s:=by
    intro s hs
    have hm : StrictMonoOn (fun t=>t * b t) (Icc r s):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht=>ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t=>t * b t) t
      rw [(lZ t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1],by linarith [ht.2,hs.2]⟩
    have fI:=hm ⟨le_rfl,hs.1.le⟩ ⟨hs.1.le,le_rfl⟩ hs.1
    have hbr : b r = 0:=by simp [b,har]
    change r * b r < s * b s at fI
    rw [hbr,mul_zero] at fI
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp fI
  apply da (d:=fun s=>a s + c s) (by linarith) hbc
    (by simp [b,har]) hbi (fun s hs=>fg s (by linarith)) ?_
  · simpa only [b,neg_zero] using cZ.neg
  · intro s hs
    convert! lZ s (by linarith) using 1
    dsimp [b]
    ring
theorem paired_pos {a c : ℝ->ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Icc 1 2,0 < a s) (hci : ∀ s ∈ Icc 1 2,0 < c s)
    (fg : ∀ s,1 ≤ s->0 < a s + c s)
    (hda : ∀ s,2 < s->HasDerivAt (fun t=>t * a t) (-c (s - 1)) s)
    (hdc : ∀ s,2 < s->HasDerivAt (fun t=>t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s,1 ≤ s->0 < a s /\ 0 < c s:=by
  intro S hS
  by_contra h
  have oZ : min (a S) (c S) ≤ 0:=by
    exact le_of_not_gt (fun fD=>h (lt_min_iff.mp fD))
  obtain ⟨r,hr,di,hpre⟩:=ef (ha.inf hc)
    (fun s hs=>lt_min (hai s hs) (hci s hs)) hS oZ
  by_cases harc : a r ≤ c r
  · have har : a r = 0:=by simpa only [min_eq_left harc] using di
    exact ex hr ha har (fun s hs=>(lt_min_iff.mp (hpre s hs)).2) fg hda hla
  · have hcr : c r = 0:=by simpa only [min_eq_right (le_of_not_ge harc)] using di
    exact ex hr hc hcr (fun s hs=>(lt_min_iff.mp (hpre s hs)).1)
      (fun s hs=>by simpa only [add_comm] using fg s hs) hdc hlc
end NumberTheoryLean.PairedDeficitPositivity
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open scoped BigOperators
namespace ErdosAverageCertificates
def dN (A : Fs ℕ) : Prop:=
  (A : Set ℕ).Pairwise Nat.Coprime
def cS (n : ℕ) (A : Fs ℕ) : Prop:=
  A ⊆ Finset.Ico 1 n /\ dN A
noncomputable def admissibleSets (n : ℕ) : Fs (Fs ℕ):=by
  classical
  exact (Finset.Ico 1 n).powerset.filter (cS n)
@[simp]
theorem jA {n : ℕ} {A : Fs ℕ} :
    A ∈ admissibleSets n ↔ cS n A:=by
  simp [admissibleSets,cS]
@[simp]
theorem ko (n : ℕ) : cS n ∅:=by
  simp [cS,dN]
def it (m y : ℕ) : Prop:=
  m = 1 \/ ∀ p : ℕ,p.Prime->p ∣ m->y < p
@[simp]
theorem lS (y : ℕ) : it 1 y:=
  Or.inl rfl
end ErdosAverageCertificates
end
section
open scoped BigOperators
namespace ErdosAverageCertificates
noncomputable section
noncomputable def roughSet (x y : ℕ) : Fs ℕ:=by
  classical
  exact (Finset.Icc 1 x).filter fun m ↦ it m y
@[simp]
theorem lw {x y m : ℕ} :
    m ∈ roughSet x y ↔ 1 ≤ m /\ m ≤ x /\ it m y:=by
  classical
  simp [roughSet,and_assoc]
noncomputable def roughLayer (x y z : ℕ) : Fs ℕ:=by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ y < m.minFac /\ m.minFac ≤ z
@[simp]
theorem kL {x y z m : ℕ} :
    m ∈ roughLayer x y z ↔
      2 ≤ m /\ m ≤ x /\ y < m.minFac /\ m.minFac ≤ z:=by
  classical
  simp [roughLayer,and_assoc]
noncomputable def leastPrimeFiber (x p : ℕ) : Fs ℕ:=by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ m.minFac = p
@[simp]
theorem jm {x p m : ℕ} :
    m ∈ leastPrimeFiber x p ↔ 2 ≤ m /\ m ≤ x /\ m.minFac = p:=by
  classical
  simp [leastPrimeFiber,and_assoc]
def fv (y z : ℕ) : Fs ℕ:=
  (Finset.Ioc y z).filter Nat.Prime
@[simp]
theorem ky {y z p : ℕ} :
    p ∈ fv y z ↔ y < p /\ p ≤ z /\ p.Prime:=by
  simp [fv,and_assoc]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal
lemma bN :
    IntegrableOn (fun t=>(1 - exp (-t)) / t) (Ioc 0 1):=by
  have lH : ∀ t ∈ Set.Ioc 0 1,(1 - Real.exp (-t)) / t ≤ 1:=by
    exact fun t ht=>by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t=>1,by norm_num,by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ),Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht=>by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1,ht.2 ] ) ht.1.le ) ] ; exact lH t ht ]
lemma cE :
    IntegrableOn (fun t=>exp (-t) / t) (Ioi 1):=by
  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>Real.exp (-t)) (Set.Ioi 1):=by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' aa.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht=>ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;
lemma bq :
    Tendsto (fun ε=>∫ t in ε..1,(1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1,(1 - exp (-t)) / t)):=by
  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>(1 - Real.exp (-t)) / t) (Set.Ioc 0 1):=by
    exact bN;
  have jK : ContinuousOn (fun ε=>∫ t in (ε)..1,(1 - Real.exp (-t)) / t) (Set.Icc 0 1):=by
    have jK : ContinuousOn (fun ε=>∫ t in (1 : ℝ)..ε,(1 - Real.exp (-t)) / t) (Set.Icc 0 1):=by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( jK.fun_neg ) fun x hx=>by rw [ ← intervalIntegral.integral_symm ] ;
  have:=jK 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self
lemma cG :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1,(1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ),exp (-t) / t:=by
  have dr : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0,Real.exp (-t) * Real.log t:=by
    have dr : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0,Real.exp (-t) * Real.log t:=by
      have dr : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0,t^0 * Real.exp (-t) * Real.log t:=by
        have lf : ∀ s > 0,Real.Gamma s = ∫ t in Set.Ioi 0,t^(s-1) * Real.exp (-t):=by
          exact fun s hs=>by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;
        have ja : Filter.Tendsto (fun h=>∫ t in Set.Ioi 0,(t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0,Real.log t * Real.exp (-t))):=by
          have jJ : ∀ h ∈ Set.Ioo 0 1,∀ t ∈ Set.Ioi 0,abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1):=by
            intros h hh t ht
            have pH : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1):=by
              obtain ⟨c,hc⟩ : ∃ c ∈ Set.Ioo 0 h,t^h - 1 = h * t^c * Real.log t:=by
                have il : ∃ c ∈ Set.Ioo 0 h,deriv (fun x=>t^x) c = (t^h - 1) / h:=by
                  have:=exists_deriv_eq_slope ( f:=fun x=>t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx=>by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx=>by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht,mul_assoc,mul_comm,mul_left_comm ] at *;
                exact il.imp fun x hx=>⟨ hx.1,by rw [ hx.2,mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul,mul_assoc,mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul,abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];
          have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0):=by
            have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0):=by
              have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0):=by
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1):=by
                  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * abs (Real.log t)) (Set.Ioc 0 1):=by
                    have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.log t) (Set.Ioc 0 1):=by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' aa.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1.le ] ;
                  refine' aa.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1):=by
                  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * t) (Set.Ioi 1):=by
                    have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t^2 * Real.exp (-t)) (Set.Ioi 1):=by
                      have kd : ∫ t in Set.Ioi 0,t^2 * Real.exp (-t) = Real.Gamma 3:=by
                        rw [ lf ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! kd; rw [ MeasureTheory.integral_undef kd ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact aa.congr_fun ( fun x hx=>by ring ) measurableSet_Ioi;
                  refine' aa.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ=>t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ=>t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact aa.congr_fun ( fun x hx=>by ring ) measurableSet_Ioi;
            have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0):=by
              have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1):=by
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t)) (Set.Ioc 0 1):=by
                  have aa : ∫ t in Set.Ioc 0 1,abs (Real.log t) = 1:=by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=>abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ),← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! aa; rw [ MeasureTheory.integral_undef aa ] ; norm_num );
                refine' aa.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( aa.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1):=by
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t)) (Set.Ioi 1):=by
                  have:=@integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' aa.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ=>|Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ=>|Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t=>|Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht=>jJ h hh t ht;
          · exact aa;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul,Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );
        have io : Filter.Tendsto (fun h=>(Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)):=by
          have io : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1:=by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m=>by linarith );
          simpa [ div_eq_inv_mul ] using io.tendsto_slope_zero_right;
        have iY : ∀ h > 0,(Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0,(t^h - 1) / h * Real.exp (-t):=by
          intro h hh; rw [ lf ( 1 + h ) ( by linarith ),lf 1 zero_lt_one ] ; simp +decide [ sub_mul,div_mul_eq_mul_div,MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have:=@integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have:=@this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc,mul_comm,mul_left_comm ] using tendsto_nhds_unique io ( ja.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx=>iY x hx ▸ rfl );
      aesop;
    rw [ ← dr,Real.eulerMascheroniConstant_eq_neg_deriv ];
  have ot : ∫ t in Set.Ioi 0,Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1,Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1,Real.exp (-t) * Real.log t):=by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have aa : MeasureTheory.IntegrableOn (fun t=>Real.log t) (Set.Ioc 0 1):=by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' aa.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) aa.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul,Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1,hx.2 ] ) ;
    ·
      have mI : MeasureTheory.IntegrableOn (fun t : ℝ=>Real.exp (-t) * t) (Set.Ioi 1):=by
        have aa : ∫ t in Set.Ioi 0,Real.exp (-t) * t = Real.Gamma 2:=by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! aa; rw [ MeasureTheory.integral_undef aa ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' mI.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht=>ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs,abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
  have ee : ∫ t in Set.Ioc 0 1,Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t) / s:=by
    have ee : ∀ t ∈ Set.Ioc 0 1,Real.log t = -∫ s in t..1,1 / s:=by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=>by rw [ ee x hx ] ; simp +decide [ div_eq_mul_inv,mul_comm ] ;
  have iZ : ∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t) / s = ∫ s in Set.Ioc 0 1,∫ t in Set.Ioc 0 s,Real.exp (-t) / s:=by
    have iZ : ∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t) / s = ∫ t in Set.Ioc 0 1,∫ s in Set.Ioc 0 1,(if t ≤ s then Real.exp (-t) / s else 0):=by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht=>_;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ iZ,← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator,Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x=>∫ y in Set.Ioc 0 x,Real.exp ( -y ) / x;
          ·
            have im : ∀ x ∈ Set.Ioc 0 1,∫ y in Set.Ioc 0 x,Real.exp (-y) / x = (1 - Real.exp (-x)) / x:=by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx=>im x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x=>1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx=>ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1,hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1,hx.2,Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );
  have kC : ∫ t in Set.Ioi 1,Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1,∫ s in (1 : ℝ)..t,Real.exp (-t) / s:=by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht=>_;
    norm_num [ div_eq_mul_inv,ht.out.le ];
  have cL : ∫ t in Set.Ioi 1,∫ s in (1 : ℝ)..t,Real.exp (-t) / s = ∫ s in Set.Ioi 1,∫ t in Set.Ioi s,Real.exp (-t) / s:=by
    have cL : ∫ t in Set.Ioi 1,∫ s in (1 : ℝ)..t,Real.exp (-t) / s = ∫ s in Set.Ioi 1,∫ t in Set.Ioi 1,Real.exp (-t) / s * (if s ≤ t then 1 else 0):=by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht=>_;
        rw [ intervalIntegral.integral_of_le ht.out.le,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            have aa : MeasureTheory.IntegrableOn (fun y=>Real.exp (-t) / y) (Set.Ioc 1 t):=by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx=>ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h=>h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at aa;
            rw [ MeasureTheory.integrable_congr ];
            convert aa.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x=>∫ y in Set.Ioc 1 x,Real.exp ( -x ) / y;
            ·
              have im : ∀ x ∈ Set.Ioi 1,∫ y in Set.Ioc 1 x,Real.exp (-x) / y = Real.exp (-x) * Real.log x:=by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv,hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) im ) ];
              have aa : MeasureTheory.IntegrableOn (fun x=>Real.exp (-x) * x) (Set.Ioi 1):=by
                have aa : MeasureTheory.IntegrableOn (fun x=>Real.exp (-x) * x) (Set.Ioi 0):=by
                  have aa : ∫ x in Set.Ioi 0,Real.exp (-x) * x = Real.Gamma 2:=by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! aa; rw [ MeasureTheory.integral_undef aa ] ; positivity );
                exact aa.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' aa.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ cL ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs=>_;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ),← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv,← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const,integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic,← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=>by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology
open scoped Interval
namespace ErdosAverageCertificates
noncomputable section
theorem cv :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s,Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)):=by
  have dL:=bq
  have cc : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ),Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ),Real.exp (-t) / t)):=
    tendsto_const_nhds
  have cZ:=dL.neg.add cc
  have ia :
      -(∫ t in (0 : ℝ)..1,(1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ),Real.exp (-t) / t =
        -Real.eulerMascheroniConstant:=by
    rw [cG]
    ring
  rw [ia] at cZ
  refine cZ.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s:=hs0
  have jZ : s ≤ 1:=hs1.le
  have ij : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht':=Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have nu : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht':=Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have kl : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1:=
    (Set.Ioc_union_Ioi_eq_Ioi jZ).symm
  have nI : Disjoint (Set.Ioc s 1) (Set.Ioi 1):=
    Set.Ioc_disjoint_Ioi_same
  have kQ : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1):=
    cE
  have kn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1):=by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le jZ]
  rw [kl,setIntegral_union nI measurableSet_Ioi kn kQ]
  have fi : (∫ t in s..1,(1 : ℝ) / t) = -Real.log s:=by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have ax :
      (∫ t in s..1,(1 - Real.exp (-t)) / t) =
        (∫ t in s..1,(1 : ℝ) / t) -
          ∫ t in s..1,Real.exp (-t) / t:=by
    rw [← intervalIntegral.integral_sub nu ij]
    congr 1
    funext t
    ring
  rw [ax,fi]
  rw [← intervalIntegral.integral_of_le jZ]
  ring
theorem cw :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s,Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))):=by
  have h:=(continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp cv
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s,Real.exp (-t) / t) = _
  rw [Real.exp_add,Real.exp_log hs]
theorem cf
    (f : ℝ->ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (aV : ∀ u : ℝ,1 ≤ u->|f u| ≤ C)
    (cZ : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1,f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L):=by
  let F : ℝ->ℝ->ℝ:=fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ->ℝ:=fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ->ℝ:=fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have nY : Integrable B:=by
    have fk : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0):=
      integrableOn_exp_neg_Ioi 0
    have kW : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0):=
      fk.const_mul C
    simpa [B,integrable_indicator_iff measurableSet_Ioi] using kW
  have mP : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0:=ne_of_gt hs
    have fw : Measurable (fun t : ℝ ↦ f (t / s)):=
      hf.comp (measurable_id.div_const s)
    have bO : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)):=
      fw.mul ((continuous_exp.comp continuous_neg).measurable)
    exact bO.aestronglyMeasurable.indicator measurableSet_Ioi
  have lJ : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ,‖F s t‖ ≤ B t:=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s:=hs
      have ht0 : 0 < t:=hs0.trans hst
      have cK : 1 ≤ t / s:=by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC:=aV (t / s) cK
      have mo : t ∈ Set.Ioi s:=hst
      have iR : t ∈ Set.Ioi (0 : ℝ):=ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem mo,Set.indicator_of_mem iR]
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have gD : t ∉ Set.Ioi s:=hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem gD,norm_zero]
      by_cases ht0 : 0 < t
      · have iR : t ∈ Set.Ioi (0 : ℝ):=ht0
        rw [Set.indicator_of_mem iR]
        positivity
      · have iR : t ∉ Set.Ioi (0 : ℝ):=ht0
        rw [Set.indicator_of_notMem iR]
  have nV : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)):=by
    filter_upwards with t
    by_cases ht : 0 < t
    · have gd : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),s < t:=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have cK : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop:=by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have mD:=cZ.comp cK
      have eE : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))):=
        tendsto_const_nhds
      have bO:=mD.mul eE
      have bO' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))):=bO
      have hG : G t = L * Real.exp (-t):=by simp [G,ht]
      rw [hG]
      apply bO'.congr'
      filter_upwards [gd] with s hst
      simp [F,hst]
    · have ht0 : t ≤ 0:=le_of_not_gt ht
      have gd : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),0 < s:=
        self_mem_nhdsWithin
      have di : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=tendsto_const_nhds
      have di' : G t = 0:=by simp [G,ht]
      rw [di']
      apply di.congr'
      filter_upwards [gd] with s hs
      have gD : ¬s < t:=by linarith
      simp [F,gD]
  have ii:=MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B mP lJ nY nV
  have nT : (∫ t : ℝ,G t) = L:=by
    have nS : (∫ t : ℝ,G t) =
        ∫ t in Set.Ioi (0 : ℝ),L * Real.exp (-t):=by
      rw [← integral_indicator measurableSet_Ioi]
    rw [nS,integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  rw [nT] at ii
  refine ii.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s:=hs
  have nn : s ≠ 0:=hs0.ne'
  have gb:=integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have gb' :
      (∫ u in Set.Ioi (1 : ℝ),f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s,f (t / s) * Real.exp (-t):=by
    simpa [nn,smul_eq_mul] using gb
  have nU : (∫ t : ℝ,F s t) =
      ∫ t in Set.Ioi s,f (t / s) * Real.exp (-t):=by
    rw [← integral_indicator measurableSet_Ioi]
  rw [nU]
  rw [gb']
  simp [nn]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology
namespace ErdosAverageCertificates
noncomputable section
theorem eb
    {F : ℝ->ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (fD : ∀ s : ℝ,0 < s->0 < 1 + F s)
    (hode : ∀ s : ℝ,0 < s->
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (jH : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ,0 < s->
      1 + F s = Real.exp
        (∫ t in Set.Ioi s,Real.exp (-t) / t):=by
  intro s hs
  have km : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x:=by
    intro x hx
    have hx0 : 0 < x:=lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x:=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have eD : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x:=
      hFx.hasDerivAt.const_add 1
    have fi:=(Real.hasDerivAt_log (fD x hx0).ne').comp x eD
    have oG : x ≠ 0:=hx0.ne'
    have pe : 1 + F x ≠ 0:=(fD x hx0).ne'
    have cK : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x:=by
      rw [inv_mul_eq_div]
      field_simp [oG,pe]
      nlinarith [hode x hx0]
    exact fi.congr_deriv cK
  have lE : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0):=by
    have eD : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1):=by
      simpa using (tendsto_const_nhds.add jH)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp eD
  have oP : ∀ x ∈ Set.Ioi s,-Real.exp (-x) / x ≤ 0:=by
    intro x hx
    have hx0 : 0 < x:=hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have ii:=MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    km oP lE
  have mz : Real.log (1 + F s) =
      ∫ t in Set.Ioi s,Real.exp (-t) / t:=by
    have kT : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x):=by
      funext x
      ring
    rw [kT,integral_neg] at ii
    linarith
  rw [← mz,Real.exp_log (fD s hs)]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.DelayConstruction
open MeasureTheory Filter
open scoped Topology
noncomputable def kernel (f : ℝ->ℝ) (t : ℝ) : ℝ:=f (t - 1) / max 1 t
theorem dh {f : ℝ->ℝ} (hf : Continuous f) : Continuous (kernel f):=by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h:=le_max_left (1 : ℝ) t
  linarith
noncomputable def stepApprox (σ : ℝ) : ℕ->ℝ->ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ n) t
theorem dO (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n):=by
  induction n with
  | zero => exact continuous_const
  | succ n ih => 
      have hk:=dh ih
      have dF : Continuous (fun u : ℝ=>∫ t in (1 : ℝ)..u,kernel (stepApprox σ n) t):=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (dF.comp (continuous_const.max continuous_id)))
theorem dC (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u:=by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero,zero_add] at hu; simp [stepApprox,max_eq_left hu]
  | succ n ih => 
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ=>1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have ig : max 1 u ≤ (n : ℝ) + 2:=by
        apply max_le
        · have hn0:=Nat.cast_nonneg (α:=ℝ) n
          linarith
        · push_cast at hu
          linarith
      have hZ : t - 1 ≤ (n : ℝ) + 1:=by linarith [ht.2]
      unfold kernel
      rw [ih hZ]
theorem dd (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u:=by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => 
      rw [dC σ m,ih]
      have oE : (n : ℝ) ≤ m:=by exact_mod_cast hm
      linarith
noncomputable def delay (σ u : ℝ) : ℝ:=stepApprox σ ⌈u⌉₊ u
theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u:=by
  unfold delay
  have iX : u ≤ (⌈u⌉₊ : ℝ) + 1:=by have h:=Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact dd σ h hu
  · exact (dd σ h iX).symm
theorem delay_continuous (σ : ℝ) : Continuous (delay σ):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n:=⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1:=by have h:=Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n:=by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (dO σ n).continuousAt
theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1:=by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl
theorem eg (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u,kernel (delay σ) t:=by
  let n:=⌈u⌉₊
  have hu : u ≤ (n : ℝ):=Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ=>1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have ig : max 1 u ≤ (n : ℝ) + 1:=max_le (by have hn0:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith)
  have hZ : t - 1 ≤ (n : ℝ) + 1:=by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n hZ]
theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u,delay σ (t - 1) / t:=by
  rw [eg σ u,max_eq_right hu]
  apply congrArg (fun I : ℝ=>1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel,max_eq_right ht.1]
theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u:=by
  have hk:=dh (delay_continuous σ)
  have dF:=intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have nO:=(dF.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x=>1 + σ * ∫ t in (1 : ℝ)..x,kernel (delay σ) t):=by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [eg σ x,max_eq_right hx.le]
  have hD:=nO.congr_of_eventuallyEq heq
  simpa only [kernel,max_eq_right hu.le,mul_div_assoc] using hD
end NumberTheoryLean.DelayConstruction
end
section
namespace NumberTheoryLean.DelayUniqueness
theorem eq (σ : ℝ) (F G : ℝ->ℝ)
    (hFinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->F u = 1)
    (hGinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->G u = 1)
    (hFrec : ∀ u : ℝ,2 < u->F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,F t / t)
    (hGrec : ∀ u : ℝ,2 < u->G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,G t / t)
    (n : ℕ) : ∀ u : ℝ,1 ≤ u->u ≤ (n : ℝ) + 2->F u = G u:=by
  induction n with
  | zero => 
      intro u hu1 hu2
      have hu : u ≤ 2:=by simpa only [Nat.cast_zero,zero_add] using hu2
      rw [hFinit u hu1 hu,hGinit u hu1 hu]
  | succ n ih => 
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2,hGinit u hu1 hu2]
      · have hu : 2 < u:=lt_of_not_ge hu2
        rw [hFrec u hu,hGrec u hu]
        apply congrArg (fun I : ℝ=>1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]
theorem shifted_unique (σ : ℝ) (F G : ℝ->ℝ)
    (hFinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->F u = 1)
    (hGinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->G u = 1)
    (hFrec : ∀ u : ℝ,2 < u->F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,F t / t)
    (hGrec : ∀ u : ℝ,2 < u->G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u:=by
  apply eq σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h:=Nat.le_ceil u
  linarith
end NumberTheoryLean.DelayUniqueness
end
section
namespace NumberTheoryLean.Dickman
open MeasureTheory Filter
open scoped Topology
noncomputable def rho : ℝ->ℝ:=DelayConstruction.delay (-1)
theorem rho_continuous : Continuous rho:=DelayConstruction.delay_continuous (-1)
theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1:=DelayConstruction.delay_initial (-1) hu
theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u:=by
  simpa only [rho,neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu
theorem gZ {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u,rho (t - 1) / t:=by
  simpa only [rho,neg_one_mul,sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu
theorem eA {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u:=by
  rw [gZ hu1]
  have dF : (∫ t in (1 : ℝ)..u,rho (t - 1) / t) = ∫ t in (1 : ℝ)..u,1 / t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [dF,integral_one_div_of_pos (by norm_num) (by linarith),div_one]
noncomputable def primitive (u : ℝ) : ℝ:=∫ t in (0 : ℝ)..u,rho t
theorem co : Continuous primitive:=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous
theorem cn (u : ℝ) : HasDerivAt primitive (rho u) u:=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt
noncomputable def identityDifference (u : ℝ) : ℝ:=u * rho u - (primitive u - primitive (u - 1))
theorem ct : Continuous identityDifference:=
  (continuous_id.mul rho_continuous).sub (co.sub
    (co.comp (continuous_id.sub continuous_const)))
theorem cs {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u:=by
  have jb:=(hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have mK:=(cn (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have mb:=jb.sub ((cn u).sub mK)
  have jD : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0:=by
    dsimp only [id_eq]
    field_simp
    ring
  rw [jD] at mb
  convert! mb using 1
theorem dE : identityDifference 1 = 0:=by
  have hp1 : primitive 1 = 1:=by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1,rho t) = ∫ _t in (0 : ℝ)..1,(1 : ℝ):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1:=by simp
  have hp0 : primitive 0 = 0:=by simp [primitive]
  simp only [identityDifference,rho_initial (le_refl 1),one_mul,sub_self,hp1,hp0,sub_zero]
theorem ba {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u,rho t:=by
  have di : identityDifference u = 0:=by
    have nX:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      ct.continuousOn
      (fun x hx=>cs hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero,dE,sub_zero] using nX.symm
  have dF:=intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ:=volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u,rho t) = primitive u at dF
  unfold identityDifference at di
  linarith
theorem cm (b : ℝ)
    (lW : ∀ t : ℝ,0 ≤ t->t ≤ b - 1->0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lW (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])
theorem fz (n : ℕ) : ∀ u : ℝ,0 ≤ u->u ≤ (n : ℝ) + 1->0 ≤ rho u:=by
  induction n with
  | zero => 
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero,zero_add] using hu)]
      norm_num
  | succ n ih => 
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2:=by push_cast at hu; linarith
      have eU : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)):=
        cm _ (fun t ht0 htb=>ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u:=lt_of_not_ge hu1
        have mv : ∀ t ∈ Set.Icc (u - 1) u,rho u ≤ rho t:=by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact eU ⟨ht1,ht.2.trans hub⟩ ⟨hu1'.le,hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h:=eU ⟨le_rfl,by linarith⟩ ⟨hu1'.le,hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have ii:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u) mv
        have eE : (∫ _t in u - 1..u,rho u) = rho u:=by simp
        rw [eE,← ba hu1'.le] at ii
        have bO : 0 ≤ (u - 1) * rho u:=by nlinarith
        exact nonneg_of_mul_nonneg_right bO (by linarith)
theorem cJ (u : ℝ) : 0 ≤ rho u:=by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply fz ⌈u⌉₊ u (by linarith)
    have h:=Nat.le_ceil u
    linarith
theorem ek : Antitone rho:=by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy,rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y:=lt_of_not_ge hy
    have eU:=cm y (fun t _ _=>cJ t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h:=eU ⟨le_rfl,hy1.le⟩ ⟨hy1.le,le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact eU ⟨le_of_not_ge hx,hxy⟩ ⟨hy1.le,le_rfl⟩ hxy
theorem ev {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u:=by
  have eE:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) (u - 1 / 2))
    (fun t ht=>ek ht.2)
  have jD : (∫ _t in u - 1..u - 1 / 2,rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2):=by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [jD] at eE
  have ax:=intervalIntegral.integral_mono_interval (μ:=volume)
    (a:=u - 1) (b:=u - 1 / 2) (c:=u - 1) (d:=u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t=>cJ t))
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
  rw [← ba hu] at ax
  nlinarith
theorem dX {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u:=by
  have h1:=ev (u:=u) (by linarith)
  have h2:=ev (u:=u - 1 / 2) (by linarith)
  have nf : u - 1 / 2 - 1 / 2 = u - 1:=by ring
  rw [nf] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2):=h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u):=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u:=by ring
    _ ≤ 4 * u ^ 2 * rho u:=mul_le_mul_of_nonneg_right (by nlinarith) (cJ u)
theorem dI {u : ℝ} (hu : u ≤ 2) : 0 < rho u:=by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u:=lt_of_not_ge hu1
    rw [eA hu1'.le hu]
    have pw : Real.log 2 < 1:=by
      have h:=Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have pv:=Real.log_le_log (show 0 < u by linarith) hu
    linarith
theorem gY (n : ℕ) : ∀ u : ℝ,u ≤ (n : ℝ) + 2->0 < rho u:=by
  induction n with
  | zero => intro u hu; exact dI (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih => 
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact dI hu2
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        have lW : 0 < rho (u - 1):=ih (u - 1) (by push_cast at hu; linarith)
        have aV:=dX hu2'.le
        by_contra gD
        have lC : rho u ≤ 0:=le_of_not_gt gD
        have bO:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) lC
        linarith
theorem rho_pos (u : ℝ) : 0 < rho u:=by
  apply gY ⌈u⌉₊ u
  have h:=Nat.le_ceil u
  linarith
theorem de {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1):=by
  have dF:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rho (u - 1)) volume (u - 1) u)
    (fun t ht=>ek ht.1)
  have eE : (∫ _t in u - 1..u,rho (u - 1)) = rho (u - 1):=by simp
  rw [eE,← ba hu] at dF
  exact dF
end NumberTheoryLean.Dickman
end
section
namespace NumberTheoryLean.DickmanDecay
open MeasureTheory Filter
open scoped Topology
open Dickman
noncomputable def hazard (u : ℝ) : ℝ:=rho (u - 1) / (u * rho u)
theorem es {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u:=by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp
theorem gE {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u:=by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using de (u:=u) (by linarith)
theorem eG {u aj : ℝ} (hu : 1 < u) (hrate : aj ≤ hazard u) :
    deriv rho u ≤ -aj * rho u:=by
  rw [es hu] at hrate
  have h:=(le_div_iff₀ (rho_pos u)).mp hrate
  linarith
theorem bf (T aj a b : ℝ) (hT : 2 ≤ T)
    (cc : ∀ t : ℝ,T ≤ t->aj ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-aj * (b - a)):=by
  let H : ℝ->ℝ:=fun t=>Real.exp (aj * t) * rho t
  have lh : Continuous H:=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have lg : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (aj * t) * (deriv rho t + aj * rho t)) t:=by
    intro t ht
    have ht1 : 1 < t:=by linarith [ht.1]
    have pg:=((hasDerivAt_id t).const_mul aj).exp
    have pc:=(rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have jb:=pg.mul pc
    convert! jb using 1
    simp only [id_eq,mul_one]
    ring
  have nR : AntitoneOn H (Set.Icc a b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) lh.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (lg t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(lg t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd:=eG (u:=t) (aj:=aj) (by linarith [ht.1]) (cc t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a:=nR ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (aj * a) * rho a / Real.exp (aj * b):=by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (aj * a) * rho a / Real.exp (aj * b):=hQ
    _ = rho a * (Real.exp (aj * a) / Real.exp (aj * b)):=by ring
    _ = rho a * Real.exp (-aj * (b - a)):=by rw [← Real.exp_sub]; congr 1; congr 1; ring
theorem cW (aj u : ℝ) (hrate : aj ≠ 0) :
    (∫ t in u - 1..u,Real.exp (-aj * (t - (u - 1)))) = (1 - Real.exp (-aj)) / aj:=by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ=>Real.exp (-aj * t)) (u - 1)]
  simp only [sub_self,sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate),integral_exp]
  simp only [mul_zero,mul_one,Real.exp_zero,smul_eq_mul]
  field_simp
  ring
theorem fl (T aj u : ℝ) (hT : 2 ≤ T) (hrate : 0 < aj)
    (cc : ∀ t : ℝ,T ≤ t->aj ≤ hazard t) (hu : T + 1 ≤ u) :
    aj / (1 - Real.exp (-aj)) ≤ hazard u:=by
  have hu1 : 1 ≤ u:=by linarith
  have fw : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-aj * (t - (u - 1))):=by
    intro t ht
    exact bf T aj (u - 1) t hT cc (by linarith) ht.1
  have lh : Continuous (fun t : ℝ=>rho (u - 1) * Real.exp (-aj * (t - (u - 1)))):=by fun_prop
  have dF:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
    (lh.intervalIntegrable (μ:=volume) (u - 1) u) fw
  rw [← ba hu1,intervalIntegral.integral_const_mul,
    cW aj u (ne_of_gt hrate)] at dF
  have he : 0 < 1 - Real.exp (-aj):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at dF
  have kW:=(le_div_iff₀ hrate).mp dF
  nlinarith
theorem dH (L aj : ℝ) (hrate1 : 1 ≤ aj) (hrateL : aj ≤ L) :
    aj + Real.exp (-L) ≤ aj / (1 - Real.exp (-aj)):=by
  have oL : 0 < aj:=by linarith
  have he0 : 0 < Real.exp (-aj):=Real.exp_pos _
  have hd0 : 0 < Real.exp (-L):=Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-aj):=Real.exp_le_exp.mpr (by linarith)
  have nJ : 0 < 1 - Real.exp (-aj):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ nJ).mpr
  nlinarith [mul_nonneg (show 0 ≤ aj - 1 by linarith) he0.le,mul_nonneg hd0.le he0.le]
theorem eV (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ,(n : ℝ) + 2 ≤ u->
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u:=by
  induction n with
  | zero => 
      intro u hu
      simp only [Nat.cast_zero,zero_mul,add_zero,min_eq_right hL]
      exact gE (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih => 
      intro u hu
      let d:=Real.exp (-L)
      let aj:=min L (1 + (n : ℝ) * d)
      have hd : 0 < d:=Real.exp_pos _
      have hr1 : 1 ≤ aj:=le_min hL (by have hn:=Nat.cast_nonneg (α:=ℝ) n; nlinarith)
      have hrL : aj ≤ L:=min_le_left _ _
      have cc : ∀ t : ℝ,(n : ℝ) + 2 ≤ t->aj ≤ hazard t:=fun t ht=>ih t ht
      have mH:=fl ((n : ℝ) + 2) aj u
        (by have hn:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith) cc
        (by push_cast at hu; linarith)
      have nC:=dH L aj hr1 hrL
      have kR : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ aj + d:=by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : aj = L:=min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : aj = 1 + (n : ℝ) * d:=min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm:=min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact kR.trans (nC.trans mH)
theorem eF (aj : ℝ) :
    ∃ T : ℝ,2 ≤ T /\ ∀ u : ℝ,T ≤ u->aj ≤ hazard u:=by
  let L:=max 1 aj
  let d:=Real.exp (-L)
  have hL : 1 ≤ L:=le_max_left _ _
  have hd : 0 < d:=Real.exp_pos _
  obtain ⟨n,hn⟩:=exists_nat_ge ((L - 1) / d)
  have mu : L ≤ 1 + (n : ℝ) * d:=by
    have h:=(div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2,by have h:=Nat.cast_nonneg (α:=ℝ) n; linarith,?_⟩
  intro u hu
  have h:=eV L hL n u hu
  rw [min_eq_left mu] at h
  exact (le_max_right 1 aj).trans h
theorem dm (aj : ℝ) :
    ∃ C : ℝ,0 < C /\ ∃ T : ℝ,2 ≤ T /\ ∀ u : ℝ,T ≤ u->
      rho u ≤ C * Real.exp (-aj * u):=by
  obtain ⟨T,hT,cc⟩:=eF aj
  refine ⟨rho T * Real.exp (aj * T),mul_pos (rho_pos T) (Real.exp_pos _),T,hT,?_⟩
  intro u hu
  have h:=bf T aj T u hT cc le_rfl hu
  have heq : Real.exp (-aj * (u - T)) = Real.exp (aj * T) * Real.exp (-aj * u):=by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h
theorem cF (aj : ℝ) :
    Tendsto (fun u : ℝ=>Real.exp (aj * u) * rho u) atTop (𝓝 0):=by
  obtain ⟨C,hC,T,_,aV⟩:=dm (aj + 1)
  have mJ : (fun u : ℝ=>Real.exp (aj * u) * rho u) ≤ᶠ[atTop]
      (fun u=>C * Real.exp (-u)):=by
    apply eventually_atTop.mpr
    refine ⟨T,?_⟩
    intro u hu
    have h:=mul_le_mul_of_nonneg_left (aV u hu) (Real.exp_pos (aj * u)).le
    have heq : Real.exp (aj * u) * (C * Real.exp (-(aj + 1) * u)) = C * Real.exp (-u):=by
      calc
        _ = C * (Real.exp (aj * u) * Real.exp (-(aj + 1) * u)):=by ring
        _ = _:=by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have mN : (0 : ℝ->ℝ) ≤ᶠ[atTop] (fun u : ℝ=>Real.exp (aj * u) * rho u):=
    Filter.Eventually.of_forall (fun u=>mul_nonneg (Real.exp_pos _).le (cJ u))
  have mO : Tendsto (fun u : ℝ=>C * Real.exp (-u)) atTop (𝓝 0):=by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' mN mJ mO
theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0):=by
  simpa only [zero_mul,Real.exp_zero,one_mul] using cF 0
end NumberTheoryLean.DickmanDecay
end
section
namespace NumberTheoryLean.DickmanFiniteDecay
open Dickman
theorem kH (u : ℝ) : rho u ≤ 1:=by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]
  · have h:=ek (le_of_lt (lt_of_not_ge hu))
    simpa only [rho_initial (le_refl (1:ℝ))] using h
theorem kG {t u : ℝ} (ht : 1 ≤ t) (htu : t ≤ u) (n : ℕ) :
    t^n*rho (u+(n:ℝ)) ≤ rho u:=by
  induction n with
  | zero => simp
  | succ n ih => 
    have hn : 0 ≤ (n:ℝ):=Nat.cast_nonneg n
    have hh:=de (u:=u+(n:ℝ)+1) (by linarith)
    have hs : t*rho (u+(n:ℝ)+1) ≤ rho (u+(n:ℝ)):=by
      have hm:=mul_le_mul_of_nonneg_right (show t ≤ u+(n:ℝ)+1 by linarith)
        (cJ (u+(n:ℝ)+1))
      simp only [add_sub_cancel_right] at hh
      exact hm.trans hh
    have kW:=mul_le_mul_of_nonneg_left hs (pow_nonneg (by linarith : 0 ≤ t) n)
    push_cast
    rw [pow_succ]
    simpa only [add_assoc,mul_assoc] using kW.trans ih
theorem kI {u : ℝ} (hu : 2 ≤ u) :
    rho u ≤ 1/(u/2)^⌊u/2⌋₊:=by
  have hu0 : 0 < u:=by linarith
  have hf:=Nat.floor_le (by linarith : 0 ≤ u/2)
  have hh:=kG (t:=u/2) (u:=u-(⌊u/2⌋₊:ℝ))
    (by linarith) (by linarith) ⌊u/2⌋₊
  simp only [sub_add_cancel] at hh
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < u/2) _)).mpr
  rw [mul_comm]
  exact hh.trans (kH _)
theorem ll {u : ℝ} (hu : 8 ≤ u) :
    rho u ≤ Real.exp (-(1/16:ℝ)*u*Real.log (u+2)):=by
  have hu0 : 0 < u:=by linarith
  have ht0 : 0 < u/2:=by linarith
  have hn : u/4 ≤ (⌊u/2⌋₊:ℝ):=by
    have hf:=Nat.lt_floor_add_one (u/2)
    linarith
  have hl0 : 0 ≤ Real.log u:=Real.log_nonneg (by linarith)
  have hlh : Real.log u/2 ≤ Real.log (u/2):=by
    have hm:=Real.log_le_log hu0 (show u ≤ (u/2)^2 by nlinarith)
    rw [Real.log_pow] at hm
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hl2 : Real.log (u+2) ≤ 2*Real.log u:=by
    have hm:=Real.log_le_log (show 0 < u+2 by linarith) (show u+2 ≤ u^2 by nlinarith)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hm
  have nc : (1/16:ℝ)*u*Real.log (u+2) ≤ (⌊u/2⌋₊:ℝ)*Real.log (u/2):=by
    have hm:=mul_le_mul hn hlh (by linarith : 0 ≤ Real.log u/2) (Nat.cast_nonneg ⌊u/2⌋₊)
    nlinarith [mul_le_mul_of_nonneg_left hl2 hu0.le]
  calc
    _ ≤ 1/(u/2)^⌊u/2⌋₊:=kI (by linarith)
    _ = Real.exp (-(⌊u/2⌋₊:ℝ)*Real.log (u/2)):=by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log ht0]
      exact one_div _
    _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith)
end NumberTheoryLean.DickmanFiniteDecay
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.LinearSieveFunctions
open MeasureTheory Filter
open scoped Topology
noncomputable def plus : ℝ->ℝ:=DelayConstruction.delay 1
theorem dJ : Continuous plus:=DelayConstruction.delay_continuous 1
theorem eR {u : ℝ} (hu : u ≤ 1) : plus u = 1:=DelayConstruction.delay_initial 1 hu
noncomputable def f (A s : ℝ) : ℝ:=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)
noncomputable def F (A s : ℝ) : ℝ:=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)
theorem aZ (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0:=by simp only [f,if_pos hs]
theorem aW (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s):=by
  by_cases hs : s ≤ 2
  · rw [aZ A hs,eR (by linarith),Dickman.rho_initial (by linarith)]
    simp
  · simp only [f,if_neg hs]
theorem dZ {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2:=by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox,DelayConstruction.kernel,one_mul,neg_one_mul]
  ring
theorem mj (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)):=by
  rw [aW]
  field_simp
theorem mk (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)):=by
  unfold F
  field_simp
theorem cC (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s:=by
  unfold F
  rw [dZ (by linarith)]
  field_simp
theorem dc (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s:=by
  have ka : Continuous (fun x : ℝ=>A * (plus (x - 1) - Dickman.rho (x - 1))):=
    continuous_const.mul ((dJ.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have kU : ContinuousAt (fun x : ℝ=>A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s:=
    ka.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (aW A))).mpr kU
theorem eW (A : ℝ) : Continuous (f A):=by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _=>0):=by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact aZ A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact dc A hs
theorem cN (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s:=by
  have ka : Continuous (fun x : ℝ=>A * (plus (x - 1) + Dickman.rho (x - 1))):=
    continuous_const.mul ((dJ.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact ka.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)
theorem em (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s:=by
  rw [aW]
  unfold F
  have hs0 : s ≠ 0:=by linarith
  field_simp
  ring
theorem dg (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x=>x * f A x) (F A (s - 1)) s:=by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1):=by
    simpa only [plus,one_mul] using DelayConstruction.delay_hasDerivAt 1 (u:=s - 1) (by linarith)
  have ie:=hp.comp s ((hasDerivAt_id s).sub_const 1)
  have ic:=(Dickman.rho_hasDerivAt (u:=s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have kU:=(ie.sub ic).const_mul (A / 2)
  have heq : (fun x=>x * f A x) =ᶠ[𝓝 s]
      (fun x=>(A / 2) * (plus (x - 1) - Dickman.rho (x - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mj A (ne_of_gt hx)
  have hd:=kU.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring
theorem dU (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x=>x * F A x) (f A (s - 1)) s:=by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1):=by
    simpa only [plus,one_mul] using DelayConstruction.delay_hasDerivAt 1 (u:=s - 1) (by linarith)
  have ie:=hp.comp s ((hasDerivAt_id s).sub_const 1)
  have ic:=(Dickman.rho_hasDerivAt (u:=s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have kU:=(ie.add ic).const_mul (A / 2)
  have heq : (fun x=>x * F A x) =ᶠ[𝓝 s]
      (fun x=>(A / 2) * (plus (x - 1) + Dickman.rho (x - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mk A (ne_of_gt hx)
  have hd:=kU.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [aW]
  field_simp
  ring
theorem gm (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0):=by
  intro s hs
  exact (cN A (ne_of_gt hs)).continuousWithinAt
theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s:=by
  rw [em A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)
end NumberTheoryLean.LinearSieveFunctions
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open scoped Interval
open MeasureTheory
open Filter
namespace ErdosAverageCertificates
noncomputable section
noncomputable def zzC : ℕ->ℝ->ℝ
  | 0,_ => 1
  | n + 1,u => 
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1,zzC n t / t
@[simp] theorem buchstabStage_zero (u : ℝ) : zzC 0 u = 1:=rfl
theorem ai {n : ℕ} {u : ℝ} (hu : 2 < u) :
    zzC (n + 1) u =
      1 + ∫ t in 1..u - 1,zzC n t / t:=by
  rw [zzC,if_neg (not_le_of_gt hu)]
theorem cH {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    zzC (n + 1) u = zzC n u:=by
  induction n generalizing u with
  | zero => 
      have hu2 : u ≤ 2:=by simpa using hun
      simp [zzC,hu2]
  | succ n ih => 
      by_cases hu2 : u ≤ 2
      · simp [zzC,hu2]
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        rw [ai hu2',
          ai hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have ly : t ≤ n + 2:=by
          norm_num at hun ⊢
          linarith [ht'.2]
        change zzC (n + 1) t / t = zzC n t / t
        rw [ih ht'.1 ly]
theorem bR {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    zzC n u = zzC m u:=by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => 
      have hun : u ≤ n + 2:=by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [cH hu1 hun,ih]
noncomputable def buchstabAux (u : ℝ) : ℝ:=
  if u < 1 then 0 else zzC ⌈u⌉₊ u
noncomputable def zzB (u : ℝ) : ℝ:=
  if u < 1 then 0 else buchstabAux u / u
theorem aq {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = zzC n u:=by
  rw [buchstabAux,if_neg (not_lt_of_ge hu1)]
  let k : ℕ:=max ⌈u⌉₊ n
  have ml : u ≤ (⌈u⌉₊ : ℝ) + 2:=
    (Nat.le_ceil u).trans (by norm_num)
  have mG : ⌈u⌉₊ ≤ k:=le_max_left _ _
  have hnk : n ≤ k:=le_max_right _ _
  calc
    zzC ⌈u⌉₊ u = zzC k u:=
      (bR hu1 ml mG).symm
    _ = zzC n u:=bR hu1 hun hnk
theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    zzB u = buchstabAux u / u:=by
  rw [zzB,if_neg (not_lt_of_ge hu)]
theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1:=by
  simpa using aq (n:=0) hu1 (by simpa using hu2)
theorem aA {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    zzB u = u⁻¹:=by
  rw [buchstabFunction_eq_aux_div hu1,buchstabAux_eq_one hu1 hu2]
  exact one_div u
theorem cq {u : ℝ} (hu : 1 ≤ u) :
    u * zzB u = buchstabAux u:=by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]
theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1,zzB t:=by
  let n : ℕ:=⌈u⌉₊
  have hu1 : 1 ≤ u:=by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2:=by
    dsimp [n]
    have iX:=Nat.le_ceil u
    norm_num at iX ⊢
    linarith
  rw [aq hu1 hun,
    ai hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2:=by
    dsimp [n]
    have iX:=Nat.le_ceil u
    linarith [ht'.2]
  change zzC n t / t = zzB t
  rw [← aq ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]
noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ:=
  zzC n (max t 1) / max t 1
theorem bF {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1,buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1,zzC n t / t:=by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand,max_eq_left ht'.1]
theorem bz : ∀ n : ℕ,
    Continuous (zzC n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have mq:=bz n
      have ig : Continuous (fun t : ℝ ↦ max t 1):=
        continuous_id.max continuous_const
      have nA : ∀ t : ℝ,max t 1 ≠ 0:=fun t ↦ by
        have : (1 : ℝ) ≤ max t 1:=le_max_right _ _
        linarith
      have ii : Continuous (buchstabStageIntegrand n):=by
        unfold buchstabStageIntegrand
        exact (mq.comp ig).div ig (nA)
      have gc : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1,buchstabStageIntegrand n t):=by
        have jF : Continuous (fun v : ℝ ↦
            ∫ t in 1..v,buchstabStageIntegrand n t):=
          (intervalIntegral.differentiable_integral_of_continuous ii).continuous
        exact continuous_const.add
          (jF.comp (continuous_id.sub continuous_const))
      rw [show zzC (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1,buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [zzC,hu]
        · rw [zzC,if_neg hu,
            bF (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact gc.continuousOn
      · rintro u rfl
        norm_num
theorem ds : ContinuousOn buchstabAux (Set.Ici 1):=by
  intro u hu
  let n : ℕ:=⌈u⌉₊
  have jY : u < (n : ℝ) + 2:=by
    dsimp [n]
    have iX:=Nat.le_ceil u
    linarith
  have mA : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = zzC n v:=by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds jY),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact aq hv1 hvBound.le
  exact (bz n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    mA (aq hu jY.le)
theorem af :
    ContinuousOn zzB (Set.Ici 1):=by
  have op : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)):=
    ds.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact op.congr fun u hu ↦ buchstabFunction_eq_aux_div hu
noncomputable def zzE (t : ℝ) : ℝ:=
  zzB (max t 1)
theorem bk :
    Continuous zzE:=by
  have ig : Continuous (fun t : ℝ ↦ max t 1):=
    continuous_id.max continuous_const
  unfold zzE
  simpa only [Function.comp_def] using
    af.comp_continuous ig
      (fun t ↦ le_max_right t 1)
theorem bc {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1,zzE t) =
      ∫ t in 1..u - 1,zzB t:=by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [zzE,max_eq_left ht'.1]
theorem bP {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (zzB (u - 1)) u:=by
  have mE:=bk
  have nr:=intervalIntegral.integral_hasDerivAt_right
    (a:=(1 : ℝ)) (b:=u - 1)
    (mE.intervalIntegrable _ _)
    mE.aestronglyMeasurable.stronglyMeasurableAtFilter mE.continuousAt
  have fw:=nr.comp u ((hasDerivAt_id u).sub_const 1)
  have gc : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1,zzE t)
      (zzE (u - 1)) u:=by
    have h:=fw.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1,zzE t)
      (zzE (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1,zzE t:=by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      bc hv.le]
  have h:=gc.congr_of_eventuallyEq heq
  simpa [zzE,max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h
theorem bX {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * zzB v)
      (zzB (u - 1)) u:=by
  have heq : (fun v : ℝ ↦ v * zzB v) =ᶠ[nhds u] buchstabAux:=by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact cq hv.le
  exact (bP hu).congr_of_eventuallyEq heq
theorem ak {u : ℝ} (hu : 2 < u) :
    HasDerivAt zzB
      ((zzB (u - 1) - zzB u) / u) u:=by
  have hu0 : u ≠ 0:=by linarith
  have lU:=(bP hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u,zzB v = buchstabAux v / v:=by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h:=lU.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq,one_mul]
  rw [← cq (show 1 ≤ u by linarith)]
  field_simp
theorem cx : ∀ n : ℕ,∀ {u : ℝ},1 ≤ u->
    0 ≤ zzC n u
  | 0,_,_ => by simp [zzC]
  | n + 1,u,hu => by
      by_cases hu2 : u ≤ 2
      · simp [zzC,hu2]
      · rw [ai (lt_of_not_ge hu2)]
        have dF : 0 ≤ ∫ t in 1..u - 1,zzC n t / t:=by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t:=by linarith [ht.1]
          exact div_nonneg (cx n ht1) (by linarith)
        linarith
theorem eh : ∀ n : ℕ,∀ {u : ℝ},1 ≤ u->
    1 ≤ zzC n u
  | 0,_,_ => by simp [zzC]
  | n + 1,u,hu => by
      by_cases hu2 : u ≤ 2
      · simp [zzC,hu2]
      · rw [ai (lt_of_not_ge hu2)]
        have dF : 0 ≤ ∫ t in 1..u - 1,zzC n t / t:=by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t:=by linarith [ht.1]
          exact div_nonneg (cx n ht1) (by linarith)
        linarith
theorem eI {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u:=by
  rw [aq (n:=⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact eh _ hu
theorem bJ {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ zzB u:=by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (eI hu |>.trans' zero_le_one) (by linarith)
theorem aI : ∀ n : ℕ,
    ∀ {u : ℝ},1 ≤ u->u ≤ n + 2->zzB u ≤ 1
  | 0,u,hu1,hu2 => by
      rw [aA hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1,u,hu1,huN => by
      by_cases hu2 : u ≤ 2
      · rw [aA hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have dF : (∫ t in 1..u - 1,zzB t) ≤ u - 2:=by
          have kZ : ContinuousOn zzB (Set.Icc (1 : ℝ) (u - 1)):=
            af.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1,zzB t) ≤
                ∫ _t in 1..u - 1,(1 : ℝ):=by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t:=ht.1
                have htu : t ≤ n + 2:=by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact aI n ht1 htu
            _ = u - 2:=by simp; ring
        linarith
theorem bK {u : ℝ} (hu : 1 ≤ u) :
    zzB u ≤ 1:=by
  let n : ℕ:=⌈u⌉₊
  apply aI n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)
theorem ad {u : ℝ} (hu : 1 ≤ u) :
    |zzB u| ≤ 1:=by
  rw [abs_of_nonneg (bJ hu)]
  exact bK hu
theorem bp {u : ℝ} (hu : 2 < u) :
    |deriv zzB u| ≤ 2 / u:=by
  rw [(ak hu).deriv,abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have ka : |zzB (u - 1) - zzB u| ≤ 2:=by
    calc
      |zzB (u - 1) - zzB u| ≤
          |zzB (u - 1)| + |zzB u|:=abs_sub _ _
      _ ≤ 1 + 1:=add_le_add
        (ad (by linarith))
        (ad (by linarith))
      _ = 2:=by norm_num
  exact div_le_div_of_nonneg_right ka (by linarith)
theorem aY {u : ℝ} (hu : 3 < u) :
    |zzB u - zzB (u - 1)| ≤ 2 / (u - 1):=by
  have ju : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ zzB x:=by
    intro x hx
    exact (ak (by linarith [hx.1])).differentiableAt
  have aV : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv zzB x‖ ≤ 2 / (u - 1):=by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv zzB x| ≤ 2 / x:=
        bp (by linarith [hx.1])
      _ ≤ 2 / (u - 1):=by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv:=(convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    ju aV (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring,norm_one,mul_one,Real.norm_eq_abs] using hmv
theorem aH {u : ℝ}
    (hu : 3 < u) :
    |deriv zzB u| ≤ 2 / (u * (u - 1)):=by
  rw [(ak (by linarith)).deriv,abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h:=aY hu
  rw [abs_sub_comm] at h
  calc
    |zzB (u - 1) - zzB u| / u ≤
        (2 / (u - 1)) / u:=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)):=by
      field_simp [show u ≠ 0 by linarith,show u - 1 ≠ 0 by linarith]
theorem bA :
    ContinuousOn (deriv zzB) (Set.Ioi 2):=by
  have hω : ContinuousOn zzB (Set.Ioi (2 : ℝ)):=
    af.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have eC : ContinuousOn (fun u : ℝ ↦ zzB (u - 1))
      (Set.Ioi 2):=by
    apply af.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have kX : ContinuousOn
      (fun u : ℝ ↦ (zzB (u - 1) - zzB u) / u)
      (Set.Ioi 2):=
    (eC.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact kX.congr fun u hu ↦
    (ak (Set.mem_Ioi.mp hu)).deriv
theorem bw :
    IntegrableOn (deriv zzB) (Set.Ioi 3):=by
  have jG : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3):=
    (integrableOn_add_rpow_Ioi_of_lt (a:=(-2 : ℝ)) (c:=(3 : ℝ))
      (m:=(-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply jG.mono'
  · exact (bA.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x:=Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv zzB x| ≤ 2 / (x * (x - 1)):=
        aH hx3
      _ ≤ 2 / ((x - 1) * (x - 1)):=by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ):=by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv,zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]
noncomputable def buchstabLimit : ℝ:=
  limUnder atTop zzB
theorem tendsto_buchstabFunction_atTop :
    Tendsto zzB atTop (nhds buchstabLimit):=by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a:=(3 : ℝ))
    (fun x hx ↦ ((ak
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    bw
noncomputable def buchstabLaplace (s : ℝ) : ℝ:=
  ∫ u in Set.Ioi (1 : ℝ),zzB u * Real.exp (-s * u)
theorem ag : Measurable zzB:=by
  have ol : ContinuousOn zzB (Set.Iio (1 : ℝ)):=by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ),zzB u = 0:=by
      intro u hu
      rw [zzB,if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have lr : ContinuousOn zzB (Set.Ici (1 : ℝ)):=
    af
  have mw : zzB = (Set.Ici (1 : ℝ)).piecewise
      zzB (fun _ ↦ 0):=by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise,hu,zzB,lt_of_not_ge hu]
  rw [mw]
  exact lr.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici
theorem az {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      zzB u * Real.exp (-s * u)) (Set.Ioi 1):=by
  have fk : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1):=
    exp_neg_integrableOn_Ioi 1 hs
  apply fk.mono'
  · have bO : Measurable (fun u : ℝ ↦
        zzB u * Real.exp (-s * u)):=
      ag.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact bO.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (ad (Set.mem_Ioi.mp hu).le)
theorem aO {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1):=by
  let f : ℝ->ℝ:=fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0):=by
    have h:=Real.GammaIntegral_convergent (s:=(2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f,Real.rpow_one,mul_comm]
  have fw : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0):=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have ib : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0):=
    Integrable.const_mul fw s⁻¹
  have ia : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0):=by
    apply ib.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact ia.mono_set (Set.Ioi_subset_Ioi (by norm_num))
theorem ap {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * zzB u * Real.exp (-s * u)) (Set.Ioi 1):=by
  have jG:=aO hs
  apply jG.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * zzB u * Real.exp (-s * u)):=
      (measurable_id.neg.mul ag).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u:=(Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos (Real.exp_pos _),abs_neg,abs_of_pos (by linarith : 0 < u)]
    calc
      u * |zzB u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u):=by
        gcongr
        exact ad hu1
      _ = u * Real.exp (-s * u):=by ring
theorem bi {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * zzB u * Real.exp (-s * u))) s:=by
  let P : ℝ->ℝ->ℝ:=fun x u ↦
    zzB u * Real.exp (-x * u)
  let P' : ℝ->ℝ->ℝ:=fun x u ↦
    -u * zzB u * Real.exp (-x * u)
  let b : ℝ->ℝ:=fun u ↦
    u * Real.exp (-(s / 2) * u)
  have ms : 0 < s / 2:=by linarith
  have nx : Set.Ioi (s / 2) ∈ nhds s:=Ioi_mem_nhds (by linarith)
  have mM : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)):=by
    filter_upwards with x
    have hm : Measurable (P x):=by
      unfold P
      exact ag.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have nP : Integrable (P s) (volume.restrict (Set.Ioi 1)):=by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using az hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)):=by
    have hm : Measurable (P' s):=by
      unfold P'
      exact (measurable_id.neg.mul ag).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have nL : Integrable b (volume.restrict (Set.Ioi 1)):=by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using aO ms
  have aV : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2),‖P' x u‖ ≤ b u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u:=(Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u:=zero_le_one.trans hu1
    have fk : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u):=by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg hu0,abs_of_pos (Real.exp_pos _)]
    dsimp [P',b]
    calc
      u * |zzB u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u):=by
        gcongr
        exact ad hu1
      _ ≤ u * Real.exp (-(s / 2) * u):=by
        simpa using mul_le_mul_of_nonneg_left fk hu0
  have ju : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2),HasDerivAt (P · u) (P' x u) x:=by
    filter_upwards with u
    intro x hx
    have fk : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x:=by
      have eD : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x:=by
        simpa [mul_neg,neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply eD.exp.congr_deriv
      ring
    dsimp [P,P']
    have hc:=fk.const_mul (zzB u)
    apply hc.congr_deriv
    ring
  have lY:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=P) (x₀:=s) (s:=Set.Ioi (s / 2)) (bound:=b)
    nx mM nP hP'meas aV nL ju
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      zzB u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * zzB u * Real.exp (-s * u))) s
  simpa [P,P'] using lY.2
theorem bQ :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0):=by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (bi (Set.mem_Ioi.mp hs)).differentiableAt
theorem bG {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      zzB (u - 1) * Real.exp (-s * u)) (Set.Ioi 2):=by
  have fk : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2):=
    exp_neg_integrableOn_Ioi 2 hs
  apply fk.mono'
  · have hm : Measurable (fun u : ℝ ↦
        zzB (u - 1) * Real.exp (-s * u)):=
      (ag.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1:=by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (ad hu1)
theorem bd {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * zzB u) * (-s * Real.exp (-s * u))) (Set.Ioi 2):=by
  have dL:=ap hs
  have ib : IntegrableOn (fun u : ℝ ↦
      s * (-u * zzB u * Real.exp (-s * u))) (Set.Ioi 1):=
    Integrable.const_mul dL s
  have mF : IntegrableOn (fun u : ℝ ↦
      (u * zzB u) * (-s * Real.exp (-s * u))) (Set.Ioi 1):=by
    apply ib.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact mF.mono_set (Set.Ioi_subset_Ioi (by norm_num))
theorem bn {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * zzB u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          zzB (u - 1) * Real.exp (-s * u):=by
  let g : ℝ->ℝ:=fun u ↦ u * zzB u
  let g' : ℝ->ℝ:=fun u ↦ zzB (u - 1)
  let e : ℝ->ℝ:=fun u ↦ Real.exp (-s * u)
  let e' : ℝ->ℝ:=fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ),HasDerivAt g (g' u) u:=by
    intro u hu
    exact bX (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ),HasDerivAt e (e' u) u:=by
    intro u hu
    dsimp [e,e']
    have eD : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply eD.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)):=by
    change IntegrableOn (fun u : ℝ ↦
      (u * zzB u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact bd hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)):=by
    change IntegrableOn (fun u : ℝ ↦
      zzB (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact bG hs
  have di : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))):=by
    have hω2 : ContinuousAt zzB 2:=
      af.continuousAt
        (Ici_mem_nhds (by norm_num))
    have bO : ContinuousAt (fun u : ℝ ↦
        (u * zzB u) * Real.exp (-s * u)) 2:=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * zzB u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * zzB 2) * Real.exp (-s * 2))):=
      bO.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * zzB u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [aA (u:=(2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have jH : Tendsto (g * e) atTop (nhds 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u:=zero_le_one.trans hu
      change ‖(u * zzB u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg hu0,abs_of_pos (Real.exp_pos _)]
      calc
        u * |zzB u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u):=by
          gcongr
          exact ad hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u):=by
          rw [Real.rpow_one,mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have mB:=integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e di jH
  have kb : (∫ u in Set.Ioi (2 : ℝ),g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ),g u * e u:=by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [kb] at mB
  dsimp [g,g',e] at mB ⊢
  have hs0 : s ≠ 0:=hs.ne'
  let A:=∫ u in Set.Ioi (2 : ℝ),
    u * zzB u * Real.exp (-s * u)
  let B:=∫ u in Set.Ioi (2 : ℝ),
    zzB (u - 1) * Real.exp (-s * u)
  let E:=Real.exp (-s * 2)
  have hAB : s * A = E + B:=by
    dsimp [A,B,E]
    linarith [mB]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s:=(eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B:=by field_simp [hs0]
theorem bg {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      zzB (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s:=by
  let h : ℝ->ℝ:=fun u ↦
    zzB (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        zzB (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ,(Set.Ioi (2 : ℝ)).indicator h u:=by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ,(Set.Ioi (2 : ℝ)).indicator h (v + 1):=by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ,(Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (zzB v * Real.exp (-s * v))) v:=by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring,Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ),Real.exp (-s) *
          (zzB v * Real.exp (-s * v)):=by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s:=by
      rw [integral_const_mul]
      rfl
theorem bo {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * zzB u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s):=by
  let q : ℝ->ℝ:=fun u ↦
    (u * zzB u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)):=by
    have h:=(ap hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)):=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have fh:=intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have ij : (∫ u in (1 : ℝ)..2,q u) =
      ∫ u in (1 : ℝ)..2,Real.exp (-s * u):=by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2:=by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [aA hu'.1 hu'.2]
    have hu0 : u ≠ 0:=ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have nG : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1):=exp_neg_integrableOn_Ioi 1 hs
  have nF : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2):=exp_neg_integrableOn_Ioi 2 hs
  have fj:=intervalIntegral.integral_interval_add_Ioi nG nF
  have iW (c : ℝ) :
      (∫ u in Set.Ioi c,Real.exp (-s * u)) = Real.exp (-s * c) / s:=by
    have h:=integral_exp_mul_Ioi (a:=-s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [iW 1,iW 2] at fj
  rw [ij] at fh
  have cc:=bn hs
  rw [bg] at cc
  dsimp [q] at fh ⊢
  rw [cc] at fh
  have hs0 : s ≠ 0:=hs.ne'
  field_simp [hs0] at fj fh ⊢
  nlinarith [fh,fj]
theorem bS {s : ℝ} : 0 ≤ buchstabLaplace s:=by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (bJ (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le
theorem eu {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0:=by
  have hd:=(bi hs).deriv
  rw [integral_neg] at hd
  have mm:=bo hs
  rw [hd,mm]
  field_simp [hs.ne']
  ring
theorem ck :
    Tendsto buchstabLaplace atTop (nhds 0):=by
  apply squeeze_zero' (g:=fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact bS
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s:=zero_lt_one.trans_le hs1
    have nW:=az hs
    have fk : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1):=exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ),Real.exp (-s * u):=by
      apply setIntegral_mono_on nW fk measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (bK (Set.mem_Ioi.mp hu).le)
    have nH : (∫ u in Set.Ioi (1 : ℝ),Real.exp (-s * u)) =
        Real.exp (-s) / s:=by
      have h:=integral_exp_mul_Ioi (a:=-s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [nH] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero
theorem aL {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s,Real.exp (-t) / t):=by
  exact eb bQ
    (fun x hx ↦ by linarith [bS (s:=x)])
    (fun x hx ↦ eu hx)
    ck s hs
theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant):=by
  let l:=nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have di : Tendsto (fun s : ℝ ↦ s) l (nhds 0):=
    tendsto_id.mono_left inf_le_left
  have kb : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit):=by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit):=
      cf zzB buchstabLimit 1
        ag (by norm_num)
        (fun u hu ↦ ad hu)
        tendsto_buchstabFunction_atTop
    have fg:=di.add hab
    simpa [mul_add] using fg
  have gc : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))):=by
    apply cw.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [aL hs]
  exact tendsto_nhds_unique kb gc
end
end ErdosAverageCertificates
end
section
namespace NumberTheoryLean.BuchstabBridge
open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions
theorem er {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s:=by
  apply DelayUniqueness.shifted_unique 1 (fun u=>plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact eR (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus,one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u:=u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu,one_mul]
    apply congrArg (fun I : ℝ=>1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs
theorem cD {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.zzB s:=by
  rw [er hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm
theorem ea (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.zzB s:=by
  rw [← cD hs,aW]
  unfold F
  have hs0 : s ≠ 0:=by linarith
  field_simp
  ring
noncomputable def sieveA : ℝ:=2 * Real.exp Real.eulerMascheroniConstant
theorem cd : 0 < sieveA:=by unfold sieveA; positivity
theorem fn : 2 < sieveA:=by
  have mC : 0 < Real.eulerMascheroniConstant:=by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have fk : 1 < Real.exp Real.eulerMascheroniConstant:=Real.one_lt_exp_iff.mpr mC
  unfold sieveA
  linarith
theorem dW : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2:=by
  unfold sieveA
  rw [mul_assoc,← Real.exp_add]
  simp
theorem aN :
    Tendsto (fun s : ℝ=>F sieveA s + f sieveA s) atTop (𝓝 2):=by
  have cZ:=ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    dW] at cZ
  apply cZ.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (ea sieveA hs).symm
theorem cb (A : ℝ) :
    Tendsto (fun s : ℝ=>F A s - f A s) atTop (𝓝 0):=by
  have eC : Tendsto (fun s : ℝ=>s - 1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1,fun s hs=>by linarith⟩
  have oK:=DickmanDecay.rho_tendsto_zero.comp eC
  have cZ:=(oK.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ=>s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at cZ
  apply cZ.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [em A hs,div_eq_mul_inv]
  rfl
theorem dq : Tendsto (F sieveA) atTop (𝓝 1):=by
  have cZ:=(aN.add (cb sieveA)).div_const 2
  norm_num at cZ
  apply cZ.congr
  intro s
  ring
theorem dp : Tendsto (f sieveA) atTop (𝓝 1):=by
  have cZ:=(aN.sub (cb sieveA)).div_const 2
  norm_num at cZ
  apply cZ.congr
  intro s
  ring
end NumberTheoryLean.BuchstabBridge
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.NormalizedDeficits
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge
noncomputable def zzG (s : ℝ) : ℝ:=1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ:=F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ:=F sieveA s - f sieveA s
theorem gy (s : ℝ) : zzG s + upperDeficit s = gap s:=by
  unfold zzG upperDeficit gap
  ring
theorem mR {s : ℝ} (hs : 1 ≤ s) : gap s = sieveA * Dickman.rho (s - 1) / s:=
  em sieveA hs
theorem bI : Continuous zzG:=
  continuous_const.sub (eW sieveA)
theorem cV : ContinuousOn upperDeficit (Ici 1):=
  ((gm sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const
theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s:=
  LinearSieveFunctions.gap_pos cd hs
theorem cA {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t=>t * zzG t) (-upperDeficit (s - 1)) s:=by
  convert! (hasDerivAt_id s).sub (dg sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring
theorem cz {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t=>t * upperDeficit t) (-zzG (s - 1)) s:=by
  convert! (dU sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [zzG]
    ring
theorem cY : Tendsto zzG atTop (𝓝 0):=by
  convert! dp.const_sub 1 using 1
  simp
theorem cU : Tendsto upperDeficit atTop (𝓝 0):=by
  convert! dq.sub_const 1 using 1
  simp
theorem dj {s : ℝ} (hs : 1 ≤ s) : 0 < zzG s /\ 0 < upperDeficit s:=by
  apply PairedDeficitPositivity.paired_pos bI.continuousOn
    cV ?_ ?_ ?_ (fun _ h=>cA h)
    (fun _ h=>cz h) cY cU s hs
  · intro t ht
    simp only [zzG,aZ sieveA ht.2,sub_zero,zero_lt_one]
  · intro t ht
    have ht0 : 0 < t:=lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [cC sieveA ht0 (by linarith [ht.2])]
    have h:=(lt_div_iff₀ ht0).mpr (show 1 * t < sieveA by linarith [fn,ht.2])
    linarith
  · intro t ht
    rw [gy]
    exact gap_pos ht
end NumberTheoryLean.NormalizedDeficits
end
end Erdos970
end OAI
open OAI.Erdos970.NumberTheoryLean.DelayConstruction in
theorem lj (c : ℝ) (n : ℕ) :
  Nat.rec (motive:=fun _=>ℝ->ℝ)
    (fun _=>1) (fun _ g v=>1 + c * ∫ t in (1 : ℝ)..max 1 v,
      g (t - 1) / max 1 t) n = stepApprox c n:=by
  induction n with
  | zero => rfl
  | succ n ih => 
    change (fun v=>1 + c * ∫ t in (1 : ℝ)..max 1 v,_ / max 1 t) = _
    rw [ih]
    rfl
namespace OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
open LinearSieveFunctions BuchstabBridge NormalizedDeficits Dickman DickmanFiniteDecay
noncomputable def zzD : Bool->ℝ->ℝ
  | false => f sieveA
  | true => F sieveA
@[simp] theorem benchmark_even_below_two {s : ℝ} (hs : s ≤ 2) : zzD false s=0:=
  aZ sieveA hs
theorem ei (i : Bool) {s : ℝ} (hs : 1 ≤ s) :
    |zzD i s-1| ≤ gap s:=by
  obtain ⟨hl,hu⟩:=dj hs
  have fg:=gy s
  cases i with
  | false => 
    have he : zzD false s-1 = -zzG s:=by unfold zzD zzG; ring
    rw [he,abs_neg,abs_of_pos hl]
    linarith
  | true => 
    change |upperDeficit s| ≤ gap s
    rw [abs_of_pos hu]
    linarith
theorem li {s : ℝ} (hs : 1 ≤ s) : gap s ≤ sieveA*rho (s-1):=by
  rw [mR hs]
  exact div_le_self (mul_nonneg cd.le (cJ _)) hs
theorem iu {s : ℝ} (hs : 1 ≤ s) : gap s ≤ sieveA:=by
  calc
    _ ≤ sieveA*rho (s-1):=li hs
    _ ≤ sieveA*1:=mul_le_mul_of_nonneg_left (kH _) cd.le
    _ = _:=mul_one _
theorem jN {r : ℝ} (hr : 18 ≤ r) :
    rho (r/2-1) ≤ Real.exp (-(1/128:ℝ)*r*Real.log (r+2)):=by
  have hu : 8 ≤ r/2-1:=by linarith
  have hr0 : 0 < r:=by linarith
  have hul : r/4 ≤ r/2-1:=by linarith
  have fi : Real.log (r+2) ≤ 2*Real.log (r/2-1+2):=by
    have hp : 0 < r+2:=by linarith
    have hsq : r+2 ≤ (r/2-1+2)^2:=by nlinarith
    have hm:=Real.log_le_log hp hsq
    simpa only [Real.log_pow,Nat.cast_ofNat] using hm
  have hl0 : 0 ≤ Real.log (r+2)/2:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have kW:=mul_le_mul hul (show Real.log (r+2)/2 ≤ Real.log (r/2-1+2) by linarith)
    hl0 (by linarith : 0 ≤ r/2-1)
  calc
    _ ≤ Real.exp (-(1/16:ℝ)*(r/2-1)*Real.log (r/2-1+2)):=ll hu
    _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith)
theorem gI : ∃ C : ℝ,0 < C /\
    ∀ r : ℝ,2 ≤ r->∀ i : Bool,
      |zzD i (r/2)-1| ≤ C*Real.exp (-(1/128:ℝ)*r*Real.log (r+2)):=by
  let C : ℝ:=sieveA*Real.exp ((1/128:ℝ)*18*Real.log 20)
  have hC : 0 < C:=mul_pos cd (Real.exp_pos _)
  have hCA : sieveA ≤ C:=by
    apply le_mul_of_one_le_right cd.le
    apply Real.one_le_exp_iff.mpr
    positivity
  refine ⟨C,hC,?_⟩
  intro r hr i
  have hs : 1 ≤ r/2:=by linarith
  have hb:=ei i hs
  by_cases hlarge : 18 ≤ r
  · calc
      _ ≤ gap (r/2):=hb
      _ ≤ sieveA*rho (r/2-1):=li hs
      _ ≤ sieveA*Real.exp (-(1/128:ℝ)*r*Real.log (r+2)):=
        mul_le_mul_of_nonneg_left (jN hlarge) cd.le
      _ ≤ _:=mul_le_mul_of_nonneg_right hCA (Real.exp_nonneg _)
  · have pU : r ≤ 18:=le_of_lt (lt_of_not_ge hlarge)
    have hl : Real.log (r+2) ≤ Real.log 20:=Real.log_le_log (by linarith) (by linarith)
    have hm : r*Real.log (r+2) ≤ 18*Real.log 20:=
      mul_le_mul pU hl (Real.log_nonneg (by linarith)) (by norm_num)
    have he : 1 ≤ Real.exp ((1/128:ℝ)*18*Real.log 20+(-(1/128:ℝ)*r*Real.log (r+2))):=
      Real.one_le_exp_iff.mpr (by nlinarith)
    calc
      _ ≤ sieveA:=hb.trans (iu hs)
      _ ≤ sieveA*Real.exp ((1/128:ℝ)*18*Real.log 20+(-(1/128:ℝ)*r*Real.log (r+2))):=
        le_mul_of_one_le_right cd.le he
      _ = _:=by dsimp only [C]; rw [Real.exp_add]; ring
end OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
namespace OAI.Erdos970
section
namespace LocalBoundary
open _root_.Filter _root_.Set _root_.Finset _root_.Real
open scoped Topology Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission ErdosContinuousBoundary
open NumberTheoryLean.DeepBoundaryExp
open NumberTheoryLean.BuchstabBridge
def bit : Side->Bool | .even=>false | .odd=>true
noncomputable def anomaly (w : ℝ) (i : Side) (r : ℝ):=referencePolynomial w (boundaryPrimes w) i r - V w * zzD (bit i) (r/2)
noncomputable def continuousAnomaly (i : Side) (r : ℝ):=boundaryReference i r 2 - (1/2)*zzD (bit i) (r/2)
theorem prod_le_one (w : ℝ) : |V w| ≤ 1:=by
  have hp p (h : p ∈ boundaryPrimes w) : 1 ≤ (p:ℝ):=by
    exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.one_le
  have hl p (h : p ∈ boundaryPrimes w) : 0 ≤ 1-(p:ℝ)⁻¹:=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp p h))
  unfold V
  rw [abs_of_nonneg (prod_nonneg hl)]
  apply Finset.prod_le_one hl
  intro p _
  simp
theorem fJ (aJ : Harmonic) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ /\ ∀ w : ℝ,w₀ ≤ w->∀ (i : Side) (r : ℝ),2 ≤ r->r ≤ R->
      |anomaly w i r-continuousAnomaly i r| ≤ eps:=by
  let A : ℝ:=sieveA+1
  have hA : 0 < A:=by dsimp [A]; linarith [cd]
  obtain ⟨wQ,hwQ,hQ⟩:=gF aJ R (eps/2) (by positivity)
  have ht:=((jP aJ).sub_const (1/2)).abs
  have he:=ht.eventually (Iio_mem_nhds (by simpa only [sub_self,abs_zero] using
    (div_pos heps (by positivity : 0 < 2*A))))
  obtain ⟨wP,hwP⟩:=eventually_atTop.mp he
  refine ⟨max wQ wP,hwQ.trans_le (le_max_left _ _),?_⟩
  intro w hw i r hr hrR
  have hqw:=hQ w ((le_max_left _ _).trans hw) i r hrR
  have hpw:=hwP w ((le_max_right _ _).trans hw)
  have dev:=(ei (bit i) (by linarith : 1 ≤ r/2)).trans (iu (by linarith))
  have hb : |zzD (bit i) (r/2)| ≤ A:=by
    have hb':=abs_add_le (zzD (bit i) (r/2)-1) 1
    simp only [sub_add_cancel,abs_one] at hb'
    dsimp [A]; linarith
  have hpb : |V w-1/2| * |zzD (bit i) (r/2)| ≤ (eps/(2*A))*A:=
    mul_le_mul hpw.le hb (abs_nonneg _) (by positivity)
  have hi : anomaly w i r-continuousAnomaly i r =
      (referencePolynomial w (boundaryPrimes w) i r-boundaryReference i r 2)-
      (V w-1/2)*zzD (bit i) (r/2):=by unfold anomaly continuousAnomaly; ring
  rw [hi]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ eps/2+(eps/(2*A))*A:=add_le_add hqw hpb
    _ = eps:=by field_simp [ne_of_gt hA]; ring
theorem common_anomaly_exponential (aJ : Harmonic) : ∃ C c w₀ : ℝ,0 < C /\ 0 < c /\ 1 < w₀ /\
    (∀ w : ℝ,w₀ ≤ w->∀ r : ℝ,2 ≤ r->∀ i : Side,|anomaly w i r| ≤ C*exp (-c*r)) /\
    (∀ r : ℝ,2 ≤ r->∀ i : Side,|continuousAnomaly i r| ≤ C*exp (-c*r)):=by
  obtain ⟨A,hA,hb⟩:=gI
  let c:=min (log 2/2) (log 4/128)
  have hc : 0 < c:=lt_min (div_pos (log_pos (by norm_num)) (by norm_num)) (div_pos (log_pos (by norm_num)) (by norm_num))
  obtain ⟨W,hW⟩:=eventually_atTop.mp (kv aJ)
  let C:=exp 2 * exp (2*log 2) + A
  have hC : 0 < C:=by dsimp [C]; positivity
  have pM : ∀ w ≥ max 2 W,∀ r ≥ 2,∀ i,|anomaly w i r| ≤ C*exp (-c*r):=by
    intro w hw r hr i
    have ht:=hW w ((le_max_right _ _).trans hw) i r
    have he : exp ((2-r/2)*log 2) ≤ exp (2*log 2) * exp (-c*r):=by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have:=mul_le_mul_of_nonneg_right (min_le_left (log 2/2) (log 4/128)) (show 0 ≤ r by linarith)
      dsimp [c]
      linarith
    have hh : exp (-(1/128:ℝ)*r*log (r+2)) ≤ exp (-c*r):=by
      apply exp_le_exp.mpr
      have fi:=log_le_log (by norm_num : (0:ℝ)<4) (show 4 ≤ r+2 by linarith)
      have hkc : c ≤ log (r+2)/128:=(min_le_right _ _).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hkc (by linarith : 0 ≤ r)]
    have pP : anomaly w i r = (referencePolynomial w (boundaryPrimes w) i r - V w) - V w*(zzD (bit i) (r/2)-1):=by
      unfold anomaly; ring
    rw [pP]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have d:=mul_le_mul_of_nonneg_left he (exp_pos 2).le
    have e:=(hb r hr (bit i)).trans (mul_le_mul_of_nonneg_left hh hA.le)
    have k:=mul_le_mul (prod_le_one w) e (abs_nonneg _) zero_le_one
    dsimp only [C]
    linarith only [ht.trans d,k,show (exp 2*exp (2*log 2)+A)*exp (-c*r) = exp 2*(exp (2*log 2)*exp (-c*r))+A*exp (-c*r) by ring]
  refine ⟨C,c,max 2 W,hC,hc,lt_of_lt_of_le (by norm_num) (le_max_left _ _),pM,?_⟩
  intro r hr i
  have cZ : Tendsto (fun w=>anomaly w i r) atTop (𝓝 (continuousAnomaly i r)):=by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨w₀,_,hw⟩:=fJ aJ r (ε/2) (by positivity)
    refine ⟨w₀,fun w h=>?_⟩
    rw [Real.dist_eq]
    exact (hw w h i r hr le_rfl).trans_lt (by linarith)
  apply le_of_tendsto cZ.abs
  filter_upwards [eventually_ge_atTop (max 2 W)] with w hw using pM w hw r hr i
end LocalBoundary
end
end OAI.Erdos970
open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OMA.RadialPrimeReplacement
noncomputable def W (z : ℝ):=log z/(log (log z))^2
noncomputable def Y (z : ℝ):=⌊z^2/(log z)^2⌋₊
noncomputable def B (z : ℝ):=log z/log (W z)
noncomputable def G (z : ℝ) (s : Fs ℕ):=
  log (((Y z):ℝ)/(∏ p ∈ s,(p:ℝ)))/log (W z)+2-1/100
noncomputable def T (z : ℝ) : Fs (Fs ℕ):=
    let e (p : ℕ):=log p/log (W z)
    let P:=(Finset.Icc (⌊(W z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T:=P.powerset.filter fun s=>∀ p ∈ s,let t:=s.filter fun q=>p ≤ q
      Even t.card->max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (W z)+2-1/100
    T
noncomputable def mass (s : Fs ℕ):=1/(∏ p ∈ s,(p:ℝ))
end OMA.RadialPrimeReplacement
open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OmaRootGeometry
open Asymptotics
end OmaRootGeometry
open Filter Finset Real
open scoped Classical Topology
namespace SignedReplacement
end SignedReplacement
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean NumberTheoryLean.FinitePathGeometry OAI.Erdos970.ErdosContinuousBoundary LocalBoundary
open NumberTheoryLean.ReferenceAdmission ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open OMA.RadialPrimeReplacement NumberTheoryLean.DeepBoundaryExp NumberTheoryLean.BuchstabBridge NumberTheoryLean.LinearSieveFunctions
namespace WeightedEndpoint
noncomputable def tests (w : ℝ):=
    let e (p : ℕ):=log p/log w
    let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
      (fun _ g v=>1+c*∫ t in (1:ℝ)..max 1 v,g (t-1)/max 1 t) ⌈u⌉₊ u
    let A:=2*exp eulerMascheroniConstant
    let m (i : Bool) (s : ℝ):=if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
      else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
    let u:=(Finset.Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let b (i : Bool) (r : ℝ):=(∑ s ∈ u.powerset.filter (fun s=>∀ p ∈ s,
      let t : Fs ℕ:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card)->max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),
      (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) -
      (∏ p ∈ u,(1-(p:ℝ)⁻¹))*m i (r/2)
    let U (i : Bool) (r b : ℝ):=if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
    let K (v : Bool->ℝ->ℝ->ℝ) (i : Bool) (r b : ℝ):=
      ∫ x in (1:ℝ)..U i r b,v (!i) (r-x) x/max 1 x
    let h (i : Bool) (r : ℝ):=(∑ n ∈ range (⌈max r 0⌉₊+3),
      (-1:ℝ)^n*(K^[n] (fun _ _ _=>1)) i r 2) - m i (r/2)/2
    (b,h)
def side (i : Bool) : Side:=if i then .odd else .even
noncomputable def K (v : Bool->ℝ->ℝ->ℝ) (i : Bool) (r b : ℝ):=
  ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)),v (!i) (r-x) x/max 1 x
theorem pO (n : ℕ) (i : Bool) (r b : ℝ) :
    zzF n (side i) r b = (K^[n] (fun _ _ _=>1)) i r b:=by
  induction n generalizing i r b with
  | zero => rfl
  | succ n ih => 
    rw [Function.iterate_succ_apply']
    cases i <;> simp only [zzF,side,Bool.false_eq_true,ite_false,ite_true,Side.flip,upperCutoff,K,Bool.not_false,Bool.not_true] <;>
      apply intervalIntegral.integral_congr <;> intro x _
    · exact congrArg (fun t : ℝ=>t/max 1 x) (ih true (r-x) x)
    · exact congrArg (fun t : ℝ=>t/max 1 x) (ih false (r-x) x)
theorem qb {w : ℝ} (hw : 1 < w) : boundaryPrimes w = (Finset.Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime:=by
  ext p
  simp only [boundaryPrimes,ErdosPrimeInputs.PrimePrefixMass.primesBetween,Real.rpow_two,
    Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Icc,← Nat.floor_lt (show 0 ≤ w by linarith)]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩
  · exact ⟨⟨by omega,h₁⟩,h₂⟩
  · exact ⟨⟨h₂,h₃⟩,by omega⟩
theorem tests_eq {w : ℝ} (hw : 1 < w) (i : Bool) (r : ℝ) :
    (tests w).1 i r = anomaly w (side i) r /\ (tests w).2 i r = continuousAnomaly (side i) r:=by
  have hu : ∀ i r b,boundaryReference (side i) r b =
      ∑ n ∈ range (⌈max r 0⌉₊+3),(-1:ℝ)^n*(K^[n] (fun _ _ _=>1)) i r b:=by
    intro j v k
    simp only [boundaryReference,truncatedReference,referenceDepth,pO]
  have hk : (fun (v : Bool->ℝ->ℝ->ℝ) (i : Bool) (r b : ℝ)=>∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)),v (!i) (r-x) x/max 1 x) = K:=by
    funext v j t a
    cases j <;> rfl
  unfold tests anomaly continuousAnomaly
  dsimp only
  rw [hu]
  simp only [hk]
  simp only [side,jp,V,qb hw,lj] at *
  cases i <;> simp only [bit,zzD,f,F,sieveA,plus,Dickman.rho,DelayConstruction.delay,Bool.false_eq_true,ite_false,ite_true,zzA] <;> constructor <;> first | trivial | (apply congrArg₂ (· - ·) <;> first | rfl | ring)
end WeightedEndpoint
end
namespace H3MoveH1
open Filter Finset Real
open scoped Classical
lemma terminal_gap_ge_two {w b r : ℝ} {h : Bool} (hw : 1 < w) (hb : 4 ≤ b)
    (hr : 199 / 100 * b ≤ r) :
    let e:=fun p : ℕ=>log p / log w
    let P:=(Nat.primesLE ⌊w ^ b⌋₊).filter fun p : ℕ=>w ^ 2 < (p : ℝ) /\ (h = true \/ (p : ℝ) < w ^ b)
    let F:=P.powerset.filter fun s=>∀ p ∈ s,let t:=s.filter (p ≤ ·)
      Even t.card->max (2 * e p) (e p + 2) ≤ r - ∑ q ∈ t,e q
    ∀ u ∈ F,2 ≤ r - ∑ q ∈ u,e q:=by
  intro e P F u hu
  have hw0 : 0 < w:=by linarith
  have js : 0 < log w:=log_pos hw
  have kO:=Finset.mem_filter.mp hu
  have oH : u ⊆ P:=Finset.mem_powerset.mp kO.1
  have mV:=kO.2
  by_cases hne : u.Nonempty
  · let p:=u.min' hne
    have iS : p ∈ u:=Finset.min'_mem u hne
    have oN:=Finset.mem_filter.mp (oH iS)
    have oA : p.Prime:=(Nat.mem_primesLE.mp oN.1).2
    have lX : p ≤ ⌊w ^ b⌋₊:=(Nat.mem_primesLE.mp oN.1).1
    have ns : (p : ℝ) ≤ w ^ b:=
      (Nat.le_floor_iff (Real.rpow_nonneg hw0.le b)).mp lX
    have nt : w ^ 2 < (p : ℝ):=oN.2.1
    have hep_gt2 : 2 < e p:=by
      dsimp [e]
      rw [lt_div_iff₀ js]
      have fi:=Real.log_lt_log (sq_pos_of_pos hw0) nt
      rw [Real.log_pow] at fi
      push_cast at fi
      linarith
    have hep_le_b : e p ≤ b:=by
      dsimp [e]
      rw [div_le_iff₀ js]
      have fi:=Real.log_le_log (by exact_mod_cast oA.pos) ns
      rwa [Real.log_rpow hw0] at fi
    by_cases hev : Even u.card
    · have nE : u.filter (p ≤ ·) = u:=by
        apply Finset.filter_eq_self.mpr
        intro q hq
        exact Finset.min'_le u q hq
      have la:=mV p iS
      rw [nE] at la
      have ig:=la hev
      have h1 : 2 * e p ≤ r - ∑ q ∈ u,e q:=le_trans (le_max_left _ _) ig
      linarith
    · let u':=u.erase p
      by_cases hne' : u'.Nonempty
      · let p':=u'.min' hne'
        have hp'_u' : p' ∈ u':=Finset.min'_mem u' hne'
        have hp'_mem : p' ∈ u:=Finset.mem_of_mem_erase hp'_u'
        have hp'_ne : p' ≠ p:=Finset.ne_of_mem_erase hp'_u'
        have oj' : p ≤ p':=Finset.min'_le u p' hp'_mem
        have oi' : p < p':=lt_of_le_of_ne oj' hp'_ne.symm
        have nE' : u.filter (p' ≤ ·) = u':=by
          ext q
          simp only [Finset.mem_filter,Finset.mem_erase,u']
          constructor
          · rintro ⟨hqu,hle⟩
            refine ⟨?_,hqu⟩
            intro hqp; subst hqp; omega
          · rintro ⟨hqne,hqu⟩
            exact ⟨hqu,Finset.min'_le u' q (Finset.mem_erase.mpr ⟨hqne,hqu⟩)⟩
        have hev' : Even u'.card:=by
          have mZ : u'.card + 1 = u.card:=Finset.card_erase_add_one iS
          rcases Nat.even_or_odd u'.card with h1 | h1
          · exact h1
          · exfalso
            obtain ⟨k,hk⟩:=h1
            exact hev ⟨k + 1,by omega⟩
        have la:=mV p' hp'_mem
        rw [nE'] at la
        have ig:=la hev'
        have h2 : e p' + 2 ≤ r - ∑ q ∈ u',e q:=le_trans (le_max_right _ _) ig
        have fg : e p + ∑ q ∈ u',e q = ∑ q ∈ u,e q:=Finset.add_sum_erase u e iS
        have hep_lt : e p < e p':=by
          dsimp [e]
          apply div_lt_div_of_pos_right _ js
          exact Real.log_lt_log (by exact_mod_cast oA.pos) (by exact_mod_cast oi')
        linarith
      · have kP : u' = ∅:=Finset.not_nonempty_iff_eq_empty.mp hne'
        have fg : ∑ q ∈ u,e q = e p:=by
          have h1:=Finset.add_sum_erase u e iS
          change e p + ∑ q ∈ u',e q = ∑ q ∈ u,e q at h1
          rw [kP,Finset.sum_empty,add_zero] at h1
          exact h1.symm
        rw [fg]
        linarith
  · have kP : u = ∅:=Finset.not_nonempty_iff_eq_empty.mp hne
    rw [kP,Finset.sum_empty,sub_zero]
    linarith
lemma f_eq_m {i : Bool} {s : ℝ} (hs : s ≠ 0) :
    let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
      (fun _ g v=>1 + c * ∫ t in (1 : ℝ)..max 1 v,g (t - 1) / max 1 t) ⌈u⌉₊ u
    let A:=2 * exp eulerMascheroniConstant
    exp eulerMascheroniConstant / s *
      (if i then d 1 (s - 1) + d (-1) (s - 1) else if s ≤ 2 then 0 else d 1 (s - 1) - d (-1) (s - 1)) =
    (if i then A * (d 1 (s - 1) + d (-1) (s - 1)) / (2 * s)
      else if s ≤ 2 then 0 else A * (d 1 (s - 1) - d (-1) (s - 1)) / (2 * s)):=by
  intro d A
  cases i
  · simp only [Bool.false_eq_true,ite_false]
    split_ifs
    · ring
    · dsimp [A]; field_simp [hs]
  · simp only [ite_true]
    dsimp [A]; field_simp [hs]
end H3MoveH1
theorem aD :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1:=by
  open Filter Finset Real in
  intro hHarm hOcc
  have hh : OAI.Erdos970.LocalBoundary.Harmonic:=by
    obtain ⟨c,A,W,hc,hA,hW,h⟩:=hHarm
    refine ⟨c,A,W,hc,hA,hW,?_⟩
    intro w hw u v hu hv lc rc
    specialize h w hw u v hu hv lc rc
    convert h using 3
    apply Finset.sum_congr rfl
    intro p _
    by_cases hi : OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints.intervalGuard lc rc u v
        (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.zzA w p)
    · exact (if_pos hi).trans (if_pos hi).symm
    · exact (if_neg hi).trans (if_neg hi).symm
  obtain ⟨CA,c,wA,hCA,hc,hwA,hdisc,_⟩:=OAI.Erdos970.LocalBoundary.common_anomaly_exponential hh
  obtain ⟨AO,WO,NO,hAO,hO⟩:=hOcc c hc
  refine ⟨CA * AO,max NO 4,max (max wA WO) 2,mul_pos hCA hAO,?_⟩
  intro w b r h hw hb lq fH kr e P L F a d f
  have hwA' : wA ≤ w:=le_trans (le_trans (le_max_left wA WO) (le_max_left _ 2)) hw
  have hwO' : WO ≤ w:=le_trans (le_trans (le_max_right wA WO) (le_max_left _ 2)) hw
  have hw2 : (2 : ℝ) ≤ w:=le_trans (le_max_right _ 2) hw
  have hw1 : 1 < w:=by linarith
  have hw0 : 0 < w:=by linarith
  have js : 0 < log w:=log_pos hw1
  have qa : NO ≤ b:=le_trans (le_max_left NO 4) hb
  have hb4 : 4 ≤ b:=le_trans (le_max_right NO 4) hb
  have hb0 : 0 < b:=by linarith
  let z : ℝ:=w ^ b
  have hz0 : 0 < z:=Real.rpow_pos_of_pos hw0 b
  have mc : log z / log w = b:=by
    dsimp [z]
    rw [Real.log_rpow hw0,mul_div_cancel_right₀ b js.ne']
  have nQ:=hO w z r hwO' (by rw [mc]; exact qa)
    (by rw [mc]; linarith) (by rw [mc]; exact fH) (by rw [mc]; exact kr) hz0
  rw [mc] at nQ
  let nZ:=(Icc (⌊w ^ 2⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime
  let mh:=nZ.powerset.filter fun s=>∀ p ∈ s,let t:=s.filter (p ≤ ·)
    Even t.card->max (2 * e p) (e p + 2) ≤ r - ∑ q ∈ t,e q
  have pd : P ⊆ nZ:=by
    intro p hp
    have iS:=Finset.mem_filter.mp hp
    have oB:=Nat.mem_primesLE.mp iS.1
    have hfloor_lt : ⌊w ^ 2⌋₊ < p:=(Nat.floor_lt (sq_nonneg w)).mpr iS.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,oB.1⟩,oB.2⟩
  have pf : F P false r ⊆ mh:=by
    intro u hu
    have kO:=Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp kO.1).trans pd),?_⟩
    simpa only [Bool.false_eq_true,ite_false] using kO.2
  have pm : ∀ u ∈ F P false r,
      |a u * (let t:=r - ∑ q ∈ u,e q; let i:=decide (Odd u.card)
        (∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2))| ≤
      CA * ((∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q))):=by
    intro u hu
    let t:=r - ∑ q ∈ u,e q
    let i:=decide (Odd u.card)
    have ht2 : 2 ≤ t:=H3MoveH1.terminal_gap_ge_two hw1 hb4 fH u (by
      simpa only [F,Bool.false_eq_true,ite_false] using hu)
    have mn : t / 2 ≠ 0:=by linarith
    have nd : (∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2) =
        (WeightedEndpoint.tests w).1 i t:=by
      unfold WeightedEndpoint.tests
      dsimp only
      apply congrArg₂ (· - ·)
      · apply Finset.sum_congr _ (fun _ _=>rfl)
        ext s
        simp [F,L,e]
      · exact congrArg _ (H3MoveH1.f_eq_m mn)
    have pR:=(WeightedEndpoint.tests_eq hw1 i t).1
    have pG : |(∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2)| ≤
        CA * exp (-c * t):=by
      rw [nd,pR]
      exact hdisc w hwA' t ht2 (WeightedEndpoint.side i)
    have hau : |a u| = ∏ p ∈ u,(p : ℝ)⁻¹:=by
      dsimp [a]
      rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,
        abs_of_nonneg (Finset.prod_nonneg (fun _ _=>Nat.cast_nonneg _)),
        one_div,Finset.prod_inv_distrib]
    rw [abs_mul,hau]
    have nq : 0 ≤ ∏ p ∈ u,(p : ℝ)⁻¹:=Finset.prod_nonneg (fun _ _=>by positivity)
    calc
      (∏ p ∈ u,(p : ℝ)⁻¹) * |(∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2)|
          ≤ (∏ p ∈ u,(p : ℝ)⁻¹) * (CA * exp (-c * t)):=
        mul_le_mul_of_nonneg_left pG nq
      _ = CA * ((∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * t)):=by ring
  have oe : |∑ u ∈ F P false r,a u * (let t:=r - ∑ q ∈ u,e q; let i:=decide (Odd u.card)
        (∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2))| ≤
      CA * ∑ u ∈ mh,(∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q)):=by
    calc
      _ ≤ ∑ u ∈ F P false r,|a u * (let t:=r - ∑ q ∈ u,e q; let i:=decide (Odd u.card)
            (∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2))|:=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ F P false r,CA * ((∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q))):=
        Finset.sum_le_sum pm
      _ = CA * ∑ u ∈ F P false r,(∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q)):=
        (Finset.mul_sum _ _ _).symm
      _ ≤ CA * ∑ u ∈ mh,(∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q)):=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg pf (fun _ _ _=>by positivity)) hCA.le
  have nw : ∑ u ∈ mh,(∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q)) ≤ AO / b ^ 2:=by
    rw [le_div_iff₀ (sq_pos_of_pos hb0),mul_comm]
    exact nQ
  calc
    _ ≤ CA * ∑ u ∈ mh,(∏ p ∈ u,(p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u,e q)):=oe
    _ ≤ CA * (AO / b ^ 2):=mul_le_mul_of_nonneg_left nw hCA.le
    _ = CA * AO / b ^ 2:=by ring
end OMACombCase1
namespace OMACombCase2
section
open Finset Real
open scoped Classical
namespace PrimeTailWindow
noncomputable def ratio (z w : ℝ):=log z/log w
noncomputable def gap (w : ℝ) (Y : ℕ) (s : Fs ℕ):=
  log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
end PrimeTailWindow
end
section
open Finset Real
open scoped Classical
namespace SprintAudit
noncomputable def zzA (w : ℝ) (p : ℕ) : ℝ:=Real.log p / Real.log w
theorem kt (s : Fs ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ=>(p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ=>(n:ℝ)):=by
  change ((s.sup fun n=>({(n:ℝ)} : Fs ℝ)).filter (fun q=>(p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp
end SprintAudit
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop:=
  (if leftClosed then a ≤ t else a < t) /\ (if rightClosed then t ≤ b else t < b)
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def zzA (w : ℝ) (p : ℕ) : ℝ:=Real.log p / Real.log w
noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ:=by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (zzA w p) then (p : ℝ)⁻¹ else 0
lemma aX {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t:=by
  rw [div_le_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
namespace OAI
namespace Erdos970
section
open Set MeasureTheory
namespace ErdosMonotoneQuadrature
theorem bY {S : Set ℝ} {u v : ℝ}
    (hS : S.OrdConnected) (hne : S.Nonempty) (ax : S ⊆ Icc u v) :
    ∃ a b : ℝ,u ≤ a /\ a ≤ b /\ b ≤ v /\
      (S = Icc a b \/ S = Ico a b \/ S = Ioc a b \/ S = Ioo a b):=by
  have hb : BddBelow S:=⟨u,fun x hx=>(ax hx).1⟩
  have ha : BddAbove S:=⟨v,fun x hx=>(ax hx).2⟩
  have hu : u ≤ sInf S:=le_csInf hne (fun x hx=>(ax hx).1)
  have hv : sSup S ≤ v:=csSup_le hne (fun x hx=>(ax hx).2)
  obtain ⟨x,hx⟩:=hne
  have hab : sInf S ≤ sSup S:=(csInf_le hb hx).trans (le_csSup ha hx)
  have hc : IsConnected S:=⟨⟨x,hx⟩,hS.isPreconnected⟩
  have hi:=mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
    (hc.Ioo_csInf_csSup_subset hb ha) (subset_Icc_csInf_csSup hb ha)
  exact ⟨sInf S,sSup S,hu,hab,hv,hi⟩
theorem bE (μ ν : Measure ℝ) (u v E : ℝ)
    (hE : 0 ≤ E)
    (hinterval : ∀ a b : ℝ,u ≤ a->a ≤ b->b ≤ v->
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E /\
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E /\
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E /\
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {S : Set ℝ} (hS : S.OrdConnected) (ax : S ⊆ Icc u v) :
    |μ.real S-ν.real S| ≤ E:=by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hE
  obtain ⟨a,b,hu,hab,hv,he⟩:=bY hS hne ax
  obtain ⟨hcc,hco,hoc,hoo⟩:=hinterval a b hu hab hv
  rcases he with rfl | rfl | rfl | rfl
  · exact hcc
  · exact hco
  · exact hoc
  · exact hoo
end ErdosMonotoneQuadrature
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
variable {α : Type*} [MeasurableSpace α]
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
theorem bM
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α->ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hfm : Integrable f μ) (hfn : Integrable f ν)
    (hloμ : 0 ≤ᵐ[μ] f) (hloν : 0 ≤ᵐ[ν] f)
    (hhiμ : f ≤ᵐ[μ] (fun _=>K)) (hhiν : f ≤ᵐ[ν] (fun _=>K))
    (hd : ∀ t ∈ Ioc 0 K,|μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ E) :
    |(∫ x,f x ∂μ) - ∫ x,f x ∂ν| ≤ E*K:=by
  have hm : Antitone (fun t : ℝ=>μ.real {x | t ≤ f x}):=by
    intro s t hst
    exact measureReal_mono (fun x hx=>hst.trans hx)
  have hn : Antitone (fun t : ℝ=>ν.real {x | t ≤ f x}):=by
    intro s t hst
    exact measureReal_mono (fun x hx=>hst.trans hx)
  have him : IntegrableOn (fun t : ℝ=>μ.real {x | t ≤ f x}) (Ioc 0 K):=
    ((hm.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun t : ℝ=>ν.real {x | t ≤ f x}) (Ioc 0 K):=
    ((hn.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hfm.integral_eq_integral_Ioc_meas_le hloμ hhiμ,
    hfn.integral_eq_integral_Ioc_meas_le hloν hhiν,← integral_sub him hin]
  calc
    _ ≤ ∫ t in Ioc 0 K,|μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}|:=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 K,E:=integral_mono_ae (him.sub hin).abs (integrable_const E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht=>hd t ht))
    _ = E*K:=by simp [Real.volume_real_Ioc,max_eq_left hK,mul_comm]
theorem cr {f : ℝ->ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hf : MonotoneOn f J \/ AntitoneOn f J) (t : ℝ) :
    ({x | t ≤ f x} ∩ J).OrdConnected:=by
  constructor
  intro x hx y hy z hz
  have hzJ : z ∈ J:=hJ.out hx.2 hy.2 hz
  refine ⟨?_,hzJ⟩
  rcases hf with hm | ha
  · exact hx.1.trans (hm hx.2 hzJ hz.1)
  · exact hy.1.trans (ha hzJ hy.2 hz.2)
theorem aE
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v K E : ℝ) (hK : 0 ≤ K) (f : ℝ->ℝ)
    (hf : MonotoneOn f (Icc u v) \/ AntitoneOn f (Icc u v))
    (hlo : ∀ x ∈ Icc u v,0 ≤ f x) (hhi : ∀ x ∈ Icc u v,f x ≤ K)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc u v->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(∫ x in J,f x ∂μ) - ∫ x in J,f x ∂ν| ≤ E*K:=by
  have hfm : IntegrableOn f (Icc u v) μ:=by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hfn : IntegrableOn f (Icc u v) ν:=by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have lF : MonotoneOn f J \/ AntitoneOn f J:=hf.elim
    (fun hm=>Or.inl (hm.mono ax)) (fun ha=>Or.inr (ha.mono ax))
  apply bM (μ.restrict J) (ν.restrict J) f K E hK
    (hfm.mono_set ax) (hfn.mono_set ax)
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hlo x (ax hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hlo x (ax hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hhi x (ax hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx=>hhi x (ax hx))
  · intro t _ht
    rw [measureReal_restrict_apply' hJ.measurableSet,measureReal_restrict_apply' hJ.measurableSet]
    exact hd _ (cr hJ lF t) (fun x hx=>ax hx.2)
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
noncomputable def reciprocalWeight (u x : ℝ) : ℝ:=(max u x)⁻¹
theorem bH {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < reciprocalWeight u x:=inv_pos.mpr (hu.trans_le (le_max_left _ _))
theorem dv {u : ℝ} (hu : 0 < u) (x : ℝ) :
    reciprocalWeight u x ≤ u⁻¹:=inv_anti₀ hu (le_max_left _ _)
theorem bb {u : ℝ} (hu : 0 < u) :
    Continuous (reciprocalWeight u):=
  (continuous_const.max continuous_id).inv₀ (fun x=>ne_of_gt (hu.trans_le (le_max_left u x)))
theorem gp {u : ℝ} (hu : 0 < u) :
    Antitone (reciprocalWeight u):=by
  intro x y hxy
  exact inv_anti₀ (hu.trans_le (le_max_left u x)) (max_le_max_left u hxy)
theorem br {u x : ℝ} (hx : u ≤ x) : reciprocalWeight u x=x⁻¹:=by
  simp only [reciprocalWeight,max_eq_right hx]
noncomputable def reciprocalMeasure (μ : Measure ℝ) (u : ℝ) : Measure ℝ:=
  μ.withDensity (fun x=>ENNReal.ofReal (reciprocalWeight u x))
theorem bt (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    IsFiniteMeasure (reciprocalMeasure μ u):=by
  have h : Integrable (reciprocalWeight u) μ:=
    Integrable.of_bound (bb hu).measurable.aestronglyMeasurable u⁻¹
      (Filter.Eventually.of_forall fun x=>by
        simpa only [Real.norm_eq_abs,abs_of_pos (bH hu x)] using dv hu x)
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
theorem aG (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    (g : ℝ->ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,g x ∂reciprocalMeasure μ u) = ∫ x in J,reciprocalWeight u x*g x ∂μ:=by
  have h:=setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ:=μ) ((bb hu).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) g hJ
  simpa only [reciprocalMeasure,ENNReal.toReal_ofReal (bH hu _).le,smul_eq_mul] using h
theorem bL (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (reciprocalMeasure μ u).real J = ∫ x in J,reciprocalWeight u x ∂μ:=by
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using
    aG μ hu (fun _=>(1:ℝ)) hJ
theorem fq
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v E : ℝ) (hu : 0 < u)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc u v->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(reciprocalMeasure μ u).real J-(reciprocalMeasure ν u).real J| ≤ E*u⁻¹:=by
  rw [bL μ hu hJ.measurableSet,bL ν hu hJ.measurableSet]
  exact aE μ ν u v u⁻¹ E (inv_nonneg.mpr hu.le)
    (reciprocalWeight u) (Or.inr ((gp hu).antitoneOn _))
    (fun x _=>(bH hu x).le) (fun x _=>dv hu x) hd hJ ax
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
theorem aQ
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hD : 0 ≤ D) (g : ℝ->ℝ)
    (hg : MonotoneOn g (Icc u v) \/ AntitoneOn g (Icc u v))
    (aV : ∀ x ∈ Icc u v,|g x| ≤ D)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc u v->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(∫ x in J,g x ∂μ) - ∫ x in J,g x ∂ν| ≤ 3*E*D:=by
  have hgm : IntegrableOn g J μ:=by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set ax
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set ax
  have hgn : IntegrableOn g J ν:=by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set ax
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set ax
  have eC : MonotoneOn (fun x=>g x+D) (Icc u v) \/
      AntitoneOn (fun x=>g x+D) (Icc u v):=by
    rcases hg with hm | ha
    · exact Or.inl (fun x hx y hy hxy=>by dsimp; linarith [hm hx hy hxy])
    · exact Or.inr (fun x hx y hy hxy=>by dsimp; linarith [ha hx hy hxy])
  have fD : ∀ x ∈ Icc u v,0 ≤ g x+D:=by
    intro x hx
    have h:=(abs_le.mp (aV x hx)).1
    linarith
  have hhi : ∀ x ∈ Icc u v,g x+D ≤ 2*D:=by
    intro x hx
    have h:=(abs_le.mp (aV x hx)).2
    linarith
  have h:=aE μ ν u v (2*D) E
    (by positivity) (fun x=>g x+D) eC fD hhi hd hJ ax
  have heq : (∫ x in J,g x ∂μ) - ∫ x in J,g x ∂ν =
      ((∫ x in J,g x+D ∂μ) - ∫ x in J,g x+D ∂ν) - D*(μ.real J-ν.real J):=by
    rw [integral_add hgm (integrable_const D),integral_add hgn (integrable_const D)]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J,g x+D ∂μ) - ∫ x in J,g x+D ∂ν| + |D*(μ.real J-ν.real J)|:=
      abs_sub _ _
    _ ≤ E*(2*D) + D*E:=add_le_add h (by
      rw [abs_mul,abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_left (hd J hJ ax) hD)
    _ = 3*E*D:=by ring
end ErdosMonotoneQuadrature
end
section
open MeasureTheory Set
namespace ErdosMonotoneQuadrature
theorem fo
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hu : 0 < u) (hD : 0 ≤ D) (g : ℝ->ℝ)
    (hg : MonotoneOn g (Icc u v) \/ AntitoneOn g (Icc u v))
    (aV : ∀ x ∈ Icc u v,|g x| ≤ D)
    (hd : ∀ S : Set ℝ,S.OrdConnected->S ⊆ Icc u v->|μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(∫ x in J,g x/x ∂μ) - ∫ x in J,g x/x ∂ν| ≤ 3*E*D/u:=by
  let:=bt μ hu
  let:=bt ν hu
  have h:=aQ (reciprocalMeasure μ u)
    (reciprocalMeasure ν u) u v D (E*u⁻¹) hD g hg aV
    (fun S hS hs=>fq μ ν u v E hu hd hS hs) hJ ax
  have hm : (∫ x in J,g x ∂reciprocalMeasure μ u) = ∫ x in J,g x/x ∂μ:=by
    rw [aG μ hu g hJ.measurableSet]
    apply setIntegral_congr_fun hJ.measurableSet
    intro x hx
    dsimp only
    rw [br (ax hx).1]
    simp only [div_eq_mul_inv,mul_comm]
  have hn : (∫ x in J,g x ∂reciprocalMeasure ν u) = ∫ x in J,g x/x ∂ν:=by
    rw [aG ν hu g hJ.measurableSet]
    apply setIntegral_congr_fun hJ.measurableSet
    intro x hx
    dsimp only
    rw [br (ax hx).1]
    simp only [div_eq_mul_inv,mul_comm]
  rw [hm,hn] at h
  convert! h using 1
  ring
theorem ep
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hu : 0 < u) (hD : 0 ≤ D) (hE : 0 ≤ E) (g : ℝ->ℝ)
    (hg : MonotoneOn g (Icc u v) \/ AntitoneOn g (Icc u v))
    (aV : ∀ x ∈ Icc u v,|g x| ≤ D)
    (hinterval : ∀ a b : ℝ,u ≤ a->a ≤ b->b ≤ v->
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E /\
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E /\
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E /\
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (ax : J ⊆ Icc u v) :
    |(∫ x in J,g x/x ∂μ) - ∫ x in J,g x/x ∂ν| ≤ 3*E*D/u:=
  fo μ ν u v D E hu hD g hg aV
    (fun _ hS hs=>bE μ ν u v E hE hinterval hS hs) hJ ax
end ErdosMonotoneQuadrature
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.HarmonicReferenceMeasure
open _root_.MeasureTheory _root_.Set
open ErdosMonotoneQuadrature ErdosPrimeInputs.PrimeEndpoints
noncomputable def referenceMeasure (u v : ℝ) : Measure ℝ:=
  reciprocalMeasure (volume.restrict (Icc u v)) u
theorem dx {u v : ℝ} (hu : 0 < u) : IsFiniteMeasure (referenceMeasure u v):=
  bt _ hu
theorem dP {u v : ℝ} (hu : 0 < u) {J : Set ℝ}
    (hJ : MeasurableSet J) (ax : J ⊆ Icc u v) :
    (referenceMeasure u v).real J=∫ x in J,(1:ℝ)/x:=by
  rw [referenceMeasure,bL _ hu hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr ax]
  apply setIntegral_congr_fun hJ
  intro x hx
  rw [br (ax hx).1,one_div]
theorem eM {u v : ℝ} (hu : 0 < u) (g : ℝ->ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (ax : J ⊆ Icc u v) :
    (∫ x in J,g x/x ∂referenceMeasure u v)=∫ x in J,g x/x^2:=by
  rw [referenceMeasure,aG _ hu _ hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr ax]
  apply setIntegral_congr_fun hJ
  intro x hx
  dsimp only
  rw [br (ax hx).1]
  simp only [div_eq_mul_inv,pow_two,mul_inv_rev]
  ring
theorem ec {u v a b : ℝ} (hua : u ≤ a) (hbv : b ≤ v) (lc rc : Bool) :
    {x | intervalGuard lc rc a b x} ⊆ Icc u v:=by
  intro x hx
  have ha : a ≤ x:=by cases lc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.1]
  have hb : x ≤ b:=by cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.2]
  exact ⟨hua.trans ha,hb.trans hbv⟩
theorem aM (lc rc : Bool) (a b : ℝ) : MeasurableSet {x | intervalGuard lc rc a b x}:=by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability
theorem ca {u v a b : ℝ} (hu : 0 < u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (lc rc : Bool) :
    (referenceMeasure u v).real {x | intervalGuard lc rc a b x}=Real.log b-Real.log a:=by
  rw [dP hu (aM lc rc a b) (ec hua hbv lc rc)]
  have ha : 0 < a:=hu.trans_le hua
  have hb : 0 < b:=ha.trans_le hab
  have dL : (∫ x in Ioc a b,(1:ℝ)/x)=Real.log b-Real.log a:=by
    rw [← intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha hb,Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  cases lc <;> cases rc
  · change (∫ x in Ioo a b,(1:ℝ)/x)=_
    rw [← integral_Ioc_eq_integral_Ioo]
    exact dL
  · exact dL
  · change (∫ x in Ico a b,(1:ℝ)/x)=_
    rw [integral_Ico_eq_integral_Ioc]
    exact dL
  · change (∫ x in Icc a b,(1:ℝ)/x)=_
    rw [integral_Icc_eq_integral_Ioc]
    exact dL
end NumberTheoryLean.HarmonicReferenceMeasure
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.HarmonicPrimeAtomicMeasure
open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
noncomputable def primeAtom (w : ℝ) (p : ℕ) : Measure ℝ:=
  ENNReal.ofReal ((p:ℝ)⁻¹) • Measure.dirac (zzA w p)
noncomputable def primeMeasure (w V : ℝ) : Measure ℝ:=
  ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,primeAtom w p
instance primeAtom_finite (w : ℝ) (p : ℕ) : IsFiniteMeasure (primeAtom w p):=by
  constructor
  simp [primeAtom,Measure.smul_apply]
instance primeMeasure_finite (w V : ℝ) : IsFiniteMeasure (primeMeasure w V):=by
  unfold primeMeasure
  infer_instance
theorem ed (w : ℝ) (p : ℕ) (F : ℝ->ℝ) : Integrable F (primeAtom w p):=by
  unfold primeAtom
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
theorem dR (w V : ℝ) (F : ℝ->ℝ) :
    (∫ x,F x ∂primeMeasure w V)=∑ p ∈ Nat.primesLE ⌊w^V⌋₊,(p:ℝ)⁻¹*F (zzA w p):=by
  unfold primeMeasure
  rw [integral_finsetSum_measure (fun p _=>ed w p F)]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [primeAtom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity)]
  rfl
theorem bu (w V : ℝ) (F : ℝ->ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,F x ∂primeMeasure w V)=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹*F (zzA w p) else 0:=by
  rw [← integral_indicator hJ,dR]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hp : zzA w p ∈ J <;> simp [hp]
theorem dS (w V : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (primeMeasure w V).real J=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if zzA w p ∈ J then (p:ℝ)⁻¹ else 0:=by
  have h:=bu w V (fun _=>(1:ℝ)) hJ
  simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one] using h
theorem aM (lc rc : Bool) (a b : ℝ) :
    MeasurableSet {x | intervalGuard lc rc a b x}:=by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability
theorem dQ {w a b V : ℝ} (hw : 1 < w) (hbV : b ≤ V) (lc rc : Bool) :
    (primeMeasure w V).real {x | intervalGuard lc rc a b x}=harmonicMass w lc rc a b:=by
  rw [dS w V (aM lc rc a b),harmonicMass]
  have hw0 : 0 < w:=by linarith
  have nc : w^b ≤ w^V:=Real.rpow_le_rpow_of_exponent_le hw.le hbV
  have ax : Nat.primesLE ⌊w^b⌋₊ ⊆ Nat.primesLE ⌊w^V⌋₊:=by
    intro p hp
    obtain ⟨hpB,aJ⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpB.trans (Nat.floor_mono nc),aJ⟩
  symm
  apply Finset.sum_subset ax
  intro p hpV hpB
  have aJ:=(Nat.mem_primesLE.mp hpV).2
  have hp0 : 0 < (p:ℝ):=by exact_mod_cast aJ.pos
  have gD : ¬intervalGuard lc rc a b (zzA w p):=by
    intro hguard
    have hxp : zzA w p ≤ b:=by
      have hh:=hguard.2
      cases rc with
      | false => exact hh.le
      | true => exact hh
    have hpx:=(aX hw hp0).mp hxp
    exact hpB (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 b).le).mpr hpx,aJ⟩)
  exact if_neg gD
end NumberTheoryLean.HarmonicPrimeAtomicMeasure
end
section
open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
end ErdosContinuousBoundary
end
section
namespace NumberTheoryLean.ActualPrimeQuadrature
open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open HarmonicPrimeAtomicMeasure HarmonicReferenceMeasure
theorem fS
    (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,2 ≤ u->u ≤ v->∀ a b : ℝ,u ≤ a->a ≤ b->b ≤ v->
      ∀ lc rc : Bool,
        |(primeMeasure w v).real {x | intervalGuard lc rc a b x}-
          (referenceMeasure u v).real {x | intervalGuard lc rc a b x}| ≤
          C*Real.exp (-c*Real.sqrt (u*Real.log w)):=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=aJ
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw u v hu _huv a b hua hab hbv lc rc
  have hw1 : 1 < w:=hw₀.trans_le hw
  have hu0 : 0 < u:=by linarith
  rw [dQ hw1 hbv,ca hu0 hua hab hbv]
  have hh:=h w hw a b (by linarith) hab lc rc
  have hm : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ Real.exp (-c*Real.sqrt (u*Real.log w)):=by
    apply Real.exp_le_exp.mpr
    have hs:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hua (Real.log_pos hw1).le)
    nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_left hm hC.le)
theorem eY
    (aJ : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,2 ≤ u->u ≤ v->∀ D : ℝ,0 ≤ D->∀ g : ℝ->ℝ,
      (MonotoneOn g (Icc u v) \/ AntitoneOn g (Icc u v))->
      (∀ x ∈ Icc u v,|g x| ≤ D)->∀ J : Set ℝ,J.OrdConnected->J ⊆ Icc u v->
        |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊,if zzA w p ∈ J then
            (p:ℝ)⁻¹*g (zzA w p)/zzA w p else 0)-
          ∫ x in J,g x/x^2| ≤ (C*D/u)*Real.exp (-c*Real.sqrt (u*Real.log w)):=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=fS aJ
  refine ⟨c,3*C,w₀,hc,by positivity,hw₀,?_⟩
  intro w hw u v hu huv D hD g hg aV J hJ ax
  have hu0 : 0 < u:=by linarith
  let:=dx (v:=v) hu0
  let E:=C*Real.exp (-c*Real.sqrt (u*Real.log w))
  have oR : ∀ a b : ℝ,u ≤ a->a ≤ b->b ≤ v->
      |(primeMeasure w v).real (Icc a b)-(referenceMeasure u v).real (Icc a b)| ≤ E /\
      |(primeMeasure w v).real (Ico a b)-(referenceMeasure u v).real (Ico a b)| ≤ E /\
      |(primeMeasure w v).real (Ioc a b)-(referenceMeasure u v).real (Ioc a b)| ≤ E /\
      |(primeMeasure w v).real (Ioo a b)-(referenceMeasure u v).real (Ioo a b)| ≤ E:=by
    intro a b hua hab hbv
    have hh:=h w hw u v hu huv a b hua hab hbv
    exact ⟨hh true true,hh true false,hh false true,hh false false⟩
  have hq:=ep (primeMeasure w v) (referenceMeasure u v)
    u v D E hu0 hD (by dsimp [E]; positivity) g hg aV oR hJ ax
  rw [bu w v _ hJ.measurableSet,
    eM hu0 g hJ.measurableSet ax] at hq
  calc
    _ ≤ 3*E*D/u:=by simpa only [mul_div_assoc] using hq
    _ = _:=by dsimp [E]; ring
end NumberTheoryLean.ActualPrimeQuadrature
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.PairedDeficitPositivity
open Filter Set
open scoped Topology
theorem ff {b : ℝ->ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u,∃ v,HasDerivAt (fun s=>s * b s) v t /\ m ≤ v) :
    m ≤ b u:=by
  have hcM : ContinuousOn (fun s=>s * b s) (Icc l u):=continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s=>s * b s) (interior (Icc l u)):=by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v,hv,_⟩:=hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have lG : ∀ t ∈ interior (Icc l u),m ≤ deriv (fun s=>s * b s) t:=by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v,hv,hm⟩:=hd t ht
    simpa only [hv.deriv] using hm
  have h:=(convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM lG
    l ⟨le_rfl,hlu⟩ u ⟨hlu,le_rfl⟩ hlu
  have dL : l * m ≤ l * b l:=mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u:=lt_of_lt_of_le hl hlu
  nlinarith
theorem db {b : ℝ->ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1),m ≤ b s)
    (hd : ∀ s,r + 1 < s->
      ∃ v,HasDerivAt (fun t=>t * b t) v s /\ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Icc r (r + 1 + n),m ≤ b s:=by
  induction n with
  | zero => simpa using hi
  | succ n ih => 
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1,hsn⟩
    · have dL : r + 1 + n < s:=lt_of_not_ge hsn
      apply ff (l:=r + 1 + n) (by positivity) dL.le
      · exact hc.mono (fun t ht=>by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],le_rfl⟩
      · intro t ht
        obtain ⟨v,hv,hvb⟩:=hd t (by linarith [ht.1,Nat.cast_nonneg (α:=ℝ) n])
        refine ⟨v,hv,le_trans (ih (t - 1) ⟨?_,?_⟩) hvb⟩
        · linarith [ht.1,Nat.cast_nonneg (α:=ℝ) n]
        · push_cast at hs
          linarith [ht.2,hs.2]
theorem cu {b : ℝ->ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1),m ≤ b s)
    (hd : ∀ s,r + 1 < s->
      ∃ v,HasDerivAt (fun t=>t * b t) v s /\ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s:=by
  obtain ⟨n,hn⟩:=exists_nat_ge (s - r - 1)
  exact db hr hc hi hd n s ⟨hs,by linarith⟩
theorem da {b d : ℝ->ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1),0 < b s)
    (hp : ∀ s,r < s->0 < d s)
    (hd : ∀ s,r + 1 < s->
      HasDerivAt (fun t=>t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0):=by
  have lG : ∀ s,r + 1 < s->
      ∃ v,HasDerivAt (fun t=>t * b t) v s /\ b (s - 1) ≤ v:=by
    intro s hs
    exact ⟨_,hd s hs,by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s,r ≤ s->0 ≤ b s:=by
    apply fun s hs=>cu hr hc ?_ lG hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h,hz]
    · exact (hi s ⟨h,hs.2⟩).le
  have fD : ∀ s ∈ Icc (r + 1) (r + 2),0 < b s:=by
    intro s hs
    have eU : StrictMonoOn (fun t=>t * b t) (Icc (r + 1) s):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t=>t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have fI : (r + 1) * b (r + 1) ≤ s * b s:=
      eU.monotoneOn ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ hs.1
    have iV : 0 < b (r + 1):=hi _ ⟨by linarith,le_rfl⟩
    have oJ : 0 < (r + 1) * b (r + 1):=mul_pos (by linarith) iV
    have po : 0 < s:=by linarith [hs.1]
    nlinarith
  obtain ⟨m,hm,hmin⟩:=isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) fD
  have cc : ∀ s,r + 1 ≤ s->m ≤ b s:=by
    intro s hs
    apply cu (r:=r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc,one_add_one_eq_two] using hmin
    · intro t ht
      exact lG t (by linarith)
  intro cZ
  have gd : ∀ᶠ s in atTop,b s < m:=(tendsto_order.mp cZ).2 m hm
  obtain ⟨s,hs,hsm⟩:=(gd.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (cc s hsm)) hs
theorem ef {z : ℝ->ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Icc 1 2,0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r,2 < r /\ z r = 0 /\ ∀ s ∈ Ico 1 r,0 < z s:=by
  have h2 : 0 < z 2:=hi _ ⟨by norm_num,le_rfl⟩
  have hS2 : 2 < S:=by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS,le_of_not_gt h⟩)
  let Z : Set ℝ:=Icc 2 S ∩ z ⁻¹' {0}
  have kZ : ContinuousOn z (Icc 2 S):=hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have lb : IsCompact Z:=isCompact_Icc.of_isClosed_subset
    (kZ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,ht,hzt⟩:=intermediate_value_Icc' hS2.le kZ ⟨hzS,h2.le⟩
  have hne : Z.Nonempty:=⟨t,ht,hzt⟩
  obtain ⟨r,hr⟩:=lb.exists_isLeast hne
  have hr2 : 2 ≤ r:=hr.1.1.1
  have hrS : r ≤ S:=hr.1.1.2
  have hzr : z r = 0:=hr.1.2
  have hr2' : 2 < r:=lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r,hr2',hzr,?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1,hs2⟩
  · by_contra h
    have hz : z s ≤ 0:=le_of_not_gt h
    have hcs : ContinuousOn z (Icc 2 s):=hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t,ht,hzt⟩:=intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz,h2.le⟩
    have htr : r ≤ t:=hr.2 ⟨⟨ht.1,by linarith [ht.2,hs.2]⟩,hzt⟩
    linarith [ht.2,hs.2]
theorem ex {a c : ℝ->ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r,0 < c s)
    (fg : ∀ s,1 ≤ s->0 < a s + c s)
    (hd : ∀ s,2 < s->HasDerivAt (fun t=>t * a t) (-c (s - 1)) s)
    (cZ : Tendsto a atTop (𝓝 0)) : False:=by
  let b : ℝ->ℝ:=fun s=>-a s
  have hbc : ContinuousOn b (Ici r):=ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have lZ : ∀ s,2 < s->HasDerivAt (fun t=>t * b t) (c (s - 1)) s:=by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1),0 < b s:=by
    intro s hs
    have hm : StrictMonoOn (fun t=>t * b t) (Icc r s):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht=>ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t=>t * b t) t
      rw [(lZ t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1],by linarith [ht.2,hs.2]⟩
    have fI:=hm ⟨le_rfl,hs.1.le⟩ ⟨hs.1.le,le_rfl⟩ hs.1
    have hbr : b r = 0:=by simp [b,har]
    change r * b r < s * b s at fI
    rw [hbr,mul_zero] at fI
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp fI
  apply da (d:=fun s=>a s + c s) (by linarith) hbc
    (by simp [b,har]) hbi (fun s hs=>fg s (by linarith)) ?_
  · simpa only [b,neg_zero] using cZ.neg
  · intro s hs
    convert! lZ s (by linarith) using 1
    dsimp [b]
    ring
theorem paired_pos {a c : ℝ->ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Icc 1 2,0 < a s) (hci : ∀ s ∈ Icc 1 2,0 < c s)
    (fg : ∀ s,1 ≤ s->0 < a s + c s)
    (hda : ∀ s,2 < s->HasDerivAt (fun t=>t * a t) (-c (s - 1)) s)
    (hdc : ∀ s,2 < s->HasDerivAt (fun t=>t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s,1 ≤ s->0 < a s /\ 0 < c s:=by
  intro S hS
  by_contra h
  have oZ : min (a S) (c S) ≤ 0:=by
    exact le_of_not_gt (fun fD=>h (lt_min_iff.mp fD))
  obtain ⟨r,hr,di,hpre⟩:=ef (ha.inf hc)
    (fun s hs=>lt_min (hai s hs) (hci s hs)) hS oZ
  by_cases harc : a r ≤ c r
  · have har : a r = 0:=by simpa only [min_eq_left harc] using di
    exact ex hr ha har (fun s hs=>(lt_min_iff.mp (hpre s hs)).2) fg hda hla
  · have hcr : c r = 0:=by simpa only [min_eq_right (le_of_not_ge harc)] using di
    exact ex hr hc hcr (fun s hs=>(lt_min_iff.mp (hpre s hs)).1)
      (fun s hs=>by simpa only [add_comm] using fg s hs) hdc hlc
end NumberTheoryLean.PairedDeficitPositivity
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open scoped BigOperators
namespace ErdosAverageCertificates
def dN (A : Fs ℕ) : Prop:=
  (A : Set ℕ).Pairwise Nat.Coprime
def cS (n : ℕ) (A : Fs ℕ) : Prop:=
  A ⊆ Finset.Ico 1 n /\ dN A
noncomputable def admissibleSets (n : ℕ) : Fs (Fs ℕ):=by
  classical
  exact (Finset.Ico 1 n).powerset.filter (cS n)
@[simp]
theorem jA {n : ℕ} {A : Fs ℕ} :
    A ∈ admissibleSets n ↔ cS n A:=by
  simp [admissibleSets,cS]
@[simp]
theorem ko (n : ℕ) : cS n ∅:=by
  simp [cS,dN]
def it (m y : ℕ) : Prop:=
  m = 1 \/ ∀ p : ℕ,p.Prime->p ∣ m->y < p
@[simp]
theorem lS (y : ℕ) : it 1 y:=
  Or.inl rfl
end ErdosAverageCertificates
end
section
open scoped BigOperators
namespace ErdosAverageCertificates
noncomputable section
noncomputable def roughSet (x y : ℕ) : Fs ℕ:=by
  classical
  exact (Finset.Icc 1 x).filter fun m ↦ it m y
@[simp]
theorem lw {x y m : ℕ} :
    m ∈ roughSet x y ↔ 1 ≤ m /\ m ≤ x /\ it m y:=by
  classical
  simp [roughSet,and_assoc]
noncomputable def roughLayer (x y z : ℕ) : Fs ℕ:=by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ y < m.minFac /\ m.minFac ≤ z
@[simp]
theorem kL {x y z m : ℕ} :
    m ∈ roughLayer x y z ↔
      2 ≤ m /\ m ≤ x /\ y < m.minFac /\ m.minFac ≤ z:=by
  classical
  simp [roughLayer,and_assoc]
noncomputable def leastPrimeFiber (x p : ℕ) : Fs ℕ:=by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ m.minFac = p
@[simp]
theorem jm {x p m : ℕ} :
    m ∈ leastPrimeFiber x p ↔ 2 ≤ m /\ m ≤ x /\ m.minFac = p:=by
  classical
  simp [leastPrimeFiber,and_assoc]
def fv (y z : ℕ) : Fs ℕ:=
  (Finset.Ioc y z).filter Nat.Prime
@[simp]
theorem ky {y z p : ℕ} :
    p ∈ fv y z ↔ y < p /\ p ≤ z /\ p.Prime:=by
  simp [fv,and_assoc]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal
lemma bN :
    IntegrableOn (fun t=>(1 - exp (-t)) / t) (Ioc 0 1):=by
  have lH : ∀ t ∈ Set.Ioc 0 1,(1 - Real.exp (-t)) / t ≤ 1:=by
    exact fun t ht=>by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t=>1,by norm_num,by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ),Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht=>by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1,ht.2 ] ) ht.1.le ) ] ; exact lH t ht ]
lemma cE :
    IntegrableOn (fun t=>exp (-t) / t) (Ioi 1):=by
  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>Real.exp (-t)) (Set.Ioi 1):=by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' aa.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht=>ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;
lemma bq :
    Tendsto (fun ε=>∫ t in ε..1,(1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1,(1 - exp (-t)) / t)):=by
  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>(1 - Real.exp (-t)) / t) (Set.Ioc 0 1):=by
    exact bN;
  have jK : ContinuousOn (fun ε=>∫ t in (ε)..1,(1 - Real.exp (-t)) / t) (Set.Icc 0 1):=by
    have jK : ContinuousOn (fun ε=>∫ t in (1 : ℝ)..ε,(1 - Real.exp (-t)) / t) (Set.Icc 0 1):=by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( jK.fun_neg ) fun x hx=>by rw [ ← intervalIntegral.integral_symm ] ;
  have:=jK 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self
lemma cG :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1,(1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ),exp (-t) / t:=by
  have dr : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0,Real.exp (-t) * Real.log t:=by
    have dr : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0,Real.exp (-t) * Real.log t:=by
      have dr : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0,t^0 * Real.exp (-t) * Real.log t:=by
        have lf : ∀ s > 0,Real.Gamma s = ∫ t in Set.Ioi 0,t^(s-1) * Real.exp (-t):=by
          exact fun s hs=>by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;
        have ja : Filter.Tendsto (fun h=>∫ t in Set.Ioi 0,(t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0,Real.log t * Real.exp (-t))):=by
          have jJ : ∀ h ∈ Set.Ioo 0 1,∀ t ∈ Set.Ioi 0,abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1):=by
            intros h hh t ht
            have pH : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1):=by
              obtain ⟨c,hc⟩ : ∃ c ∈ Set.Ioo 0 h,t^h - 1 = h * t^c * Real.log t:=by
                have il : ∃ c ∈ Set.Ioo 0 h,deriv (fun x=>t^x) c = (t^h - 1) / h:=by
                  have:=exists_deriv_eq_slope ( f:=fun x=>t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx=>by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx=>by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht,mul_assoc,mul_comm,mul_left_comm ] at *;
                exact il.imp fun x hx=>⟨ hx.1,by rw [ hx.2,mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul,mul_assoc,mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul,abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];
          have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0):=by
            have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0):=by
              have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0):=by
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1):=by
                  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * abs (Real.log t)) (Set.Ioc 0 1):=by
                    have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.log t) (Set.Ioc 0 1):=by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' aa.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1.le ] ;
                  refine' aa.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1):=by
                  have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t) * t) (Set.Ioi 1):=by
                    have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t^2 * Real.exp (-t)) (Set.Ioi 1):=by
                      have kd : ∫ t in Set.Ioi 0,t^2 * Real.exp (-t) = Real.Gamma 3:=by
                        rw [ lf ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! kd; rw [ MeasureTheory.integral_undef kd ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact aa.congr_fun ( fun x hx=>by ring ) measurableSet_Ioi;
                  refine' aa.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ=>t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ=>t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact aa.congr_fun ( fun x hx=>by ring ) measurableSet_Ioi;
            have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0):=by
              have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1):=by
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t)) (Set.Ioc 0 1):=by
                  have aa : ∫ t in Set.Ioc 0 1,abs (Real.log t) = 1:=by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=>abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ),← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! aa; rw [ MeasureTheory.integral_undef aa ] ; norm_num );
                refine' aa.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( aa.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1):=by
                have aa : MeasureTheory.IntegrableOn (fun t : ℝ=>t * Real.exp (-t)) (Set.Ioi 1):=by
                  have:=@integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' aa.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ=>|Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ=>|Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t=>|Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht=>jJ h hh t ht;
          · exact aa;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul,Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );
        have io : Filter.Tendsto (fun h=>(Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)):=by
          have io : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1:=by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m=>by linarith );
          simpa [ div_eq_inv_mul ] using io.tendsto_slope_zero_right;
        have iY : ∀ h > 0,(Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0,(t^h - 1) / h * Real.exp (-t):=by
          intro h hh; rw [ lf ( 1 + h ) ( by linarith ),lf 1 zero_lt_one ] ; simp +decide [ sub_mul,div_mul_eq_mul_div,MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have:=@integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have:=@this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc,mul_comm,mul_left_comm ] using tendsto_nhds_unique io ( ja.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx=>iY x hx ▸ rfl );
      aesop;
    rw [ ← dr,Real.eulerMascheroniConstant_eq_neg_deriv ];
  have ot : ∫ t in Set.Ioi 0,Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1,Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1,Real.exp (-t) * Real.log t):=by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have aa : MeasureTheory.IntegrableOn (fun t=>Real.log t) (Set.Ioc 0 1):=by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' aa.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) aa.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul,Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1,hx.2 ] ) ;
    ·
      have mI : MeasureTheory.IntegrableOn (fun t : ℝ=>Real.exp (-t) * t) (Set.Ioi 1):=by
        have aa : ∫ t in Set.Ioi 0,Real.exp (-t) * t = Real.Gamma 2:=by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! aa; rw [ MeasureTheory.integral_undef aa ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' mI.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht=>ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs,abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
  have ee : ∫ t in Set.Ioc 0 1,Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t) / s:=by
    have ee : ∀ t ∈ Set.Ioc 0 1,Real.log t = -∫ s in t..1,1 / s:=by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=>by rw [ ee x hx ] ; simp +decide [ div_eq_mul_inv,mul_comm ] ;
  have iZ : ∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t) / s = ∫ s in Set.Ioc 0 1,∫ t in Set.Ioc 0 s,Real.exp (-t) / s:=by
    have iZ : ∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t) / s = ∫ t in Set.Ioc 0 1,∫ s in Set.Ioc 0 1,(if t ≤ s then Real.exp (-t) / s else 0):=by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht=>_;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ iZ,← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator,Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x=>∫ y in Set.Ioc 0 x,Real.exp ( -y ) / x;
          ·
            have im : ∀ x ∈ Set.Ioc 0 1,∫ y in Set.Ioc 0 x,Real.exp (-y) / x = (1 - Real.exp (-x)) / x:=by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx=>im x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x=>1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx=>ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1,hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1,hx.2,Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );
  have kC : ∫ t in Set.Ioi 1,Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1,∫ s in (1 : ℝ)..t,Real.exp (-t) / s:=by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht=>_;
    norm_num [ div_eq_mul_inv,ht.out.le ];
  have cL : ∫ t in Set.Ioi 1,∫ s in (1 : ℝ)..t,Real.exp (-t) / s = ∫ s in Set.Ioi 1,∫ t in Set.Ioi s,Real.exp (-t) / s:=by
    have cL : ∫ t in Set.Ioi 1,∫ s in (1 : ℝ)..t,Real.exp (-t) / s = ∫ s in Set.Ioi 1,∫ t in Set.Ioi 1,Real.exp (-t) / s * (if s ≤ t then 1 else 0):=by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht=>_;
        rw [ intervalIntegral.integral_of_le ht.out.le,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            have aa : MeasureTheory.IntegrableOn (fun y=>Real.exp (-t) / y) (Set.Ioc 1 t):=by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx=>ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h=>h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at aa;
            rw [ MeasureTheory.integrable_congr ];
            convert aa.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x=>∫ y in Set.Ioc 1 x,Real.exp ( -x ) / y;
            ·
              have im : ∀ x ∈ Set.Ioi 1,∫ y in Set.Ioc 1 x,Real.exp (-x) / y = Real.exp (-x) * Real.log x:=by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv,hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) im ) ];
              have aa : MeasureTheory.IntegrableOn (fun x=>Real.exp (-x) * x) (Set.Ioi 1):=by
                have aa : MeasureTheory.IntegrableOn (fun x=>Real.exp (-x) * x) (Set.Ioi 0):=by
                  have aa : ∫ x in Set.Ioi 0,Real.exp (-x) * x = Real.Gamma 2:=by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! aa; rw [ MeasureTheory.integral_undef aa ] ; positivity );
                exact aa.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' aa.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator,← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ cL ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs=>_;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ),← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv,← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const,integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic,← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=>by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology
open scoped Interval
namespace ErdosAverageCertificates
noncomputable section
theorem cv :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s,Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)):=by
  have dL:=bq
  have cc : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ),Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ),Real.exp (-t) / t)):=
    tendsto_const_nhds
  have cZ:=dL.neg.add cc
  have ia :
      -(∫ t in (0 : ℝ)..1,(1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ),Real.exp (-t) / t =
        -Real.eulerMascheroniConstant:=by
    rw [cG]
    ring
  rw [ia] at cZ
  refine cZ.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s:=hs0
  have jZ : s ≤ 1:=hs1.le
  have ij : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht':=Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have nu : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht':=Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have kl : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1:=
    (Set.Ioc_union_Ioi_eq_Ioi jZ).symm
  have nI : Disjoint (Set.Ioc s 1) (Set.Ioi 1):=
    Set.Ioc_disjoint_Ioi_same
  have kQ : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1):=
    cE
  have kn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1):=by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le jZ]
  rw [kl,setIntegral_union nI measurableSet_Ioi kn kQ]
  have fi : (∫ t in s..1,(1 : ℝ) / t) = -Real.log s:=by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have ax :
      (∫ t in s..1,(1 - Real.exp (-t)) / t) =
        (∫ t in s..1,(1 : ℝ) / t) -
          ∫ t in s..1,Real.exp (-t) / t:=by
    rw [← intervalIntegral.integral_sub nu ij]
    congr 1
    funext t
    ring
  rw [ax,fi]
  rw [← intervalIntegral.integral_of_le jZ]
  ring
theorem cw :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s,Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))):=by
  have h:=(continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp cv
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s,Real.exp (-t) / t) = _
  rw [Real.exp_add,Real.exp_log hs]
theorem cf
    (f : ℝ->ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (aV : ∀ u : ℝ,1 ≤ u->|f u| ≤ C)
    (cZ : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1,f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L):=by
  let F : ℝ->ℝ->ℝ:=fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ->ℝ:=fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ->ℝ:=fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have nY : Integrable B:=by
    have fk : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0):=
      integrableOn_exp_neg_Ioi 0
    have kW : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0):=
      fk.const_mul C
    simpa [B,integrable_indicator_iff measurableSet_Ioi] using kW
  have mP : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0:=ne_of_gt hs
    have fw : Measurable (fun t : ℝ ↦ f (t / s)):=
      hf.comp (measurable_id.div_const s)
    have bO : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)):=
      fw.mul ((continuous_exp.comp continuous_neg).measurable)
    exact bO.aestronglyMeasurable.indicator measurableSet_Ioi
  have lJ : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ,‖F s t‖ ≤ B t:=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s:=hs
      have ht0 : 0 < t:=hs0.trans hst
      have cK : 1 ≤ t / s:=by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC:=aV (t / s) cK
      have mo : t ∈ Set.Ioi s:=hst
      have iR : t ∈ Set.Ioi (0 : ℝ):=ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem mo,Set.indicator_of_mem iR]
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have gD : t ∉ Set.Ioi s:=hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem gD,norm_zero]
      by_cases ht0 : 0 < t
      · have iR : t ∈ Set.Ioi (0 : ℝ):=ht0
        rw [Set.indicator_of_mem iR]
        positivity
      · have iR : t ∉ Set.Ioi (0 : ℝ):=ht0
        rw [Set.indicator_of_notMem iR]
  have nV : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)):=by
    filter_upwards with t
    by_cases ht : 0 < t
    · have gd : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),s < t:=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have cK : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop:=by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have mD:=cZ.comp cK
      have eE : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))):=
        tendsto_const_nhds
      have bO:=mD.mul eE
      have bO' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))):=bO
      have hG : G t = L * Real.exp (-t):=by simp [G,ht]
      rw [hG]
      apply bO'.congr'
      filter_upwards [gd] with s hst
      simp [F,hst]
    · have ht0 : t ≤ 0:=le_of_not_gt ht
      have gd : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),0 < s:=
        self_mem_nhdsWithin
      have di : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=tendsto_const_nhds
      have di' : G t = 0:=by simp [G,ht]
      rw [di']
      apply di.congr'
      filter_upwards [gd] with s hs
      have gD : ¬s < t:=by linarith
      simp [F,gD]
  have ii:=MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B mP lJ nY nV
  have nT : (∫ t : ℝ,G t) = L:=by
    have nS : (∫ t : ℝ,G t) =
        ∫ t in Set.Ioi (0 : ℝ),L * Real.exp (-t):=by
      rw [← integral_indicator measurableSet_Ioi]
    rw [nS,integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  rw [nT] at ii
  refine ii.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s:=hs
  have nn : s ≠ 0:=hs0.ne'
  have gb:=integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have gb' :
      (∫ u in Set.Ioi (1 : ℝ),f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s,f (t / s) * Real.exp (-t):=by
    simpa [nn,smul_eq_mul] using gb
  have nU : (∫ t : ℝ,F s t) =
      ∫ t in Set.Ioi s,f (t / s) * Real.exp (-t):=by
    rw [← integral_indicator measurableSet_Ioi]
  rw [nU]
  rw [gb']
  simp [nn]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology
namespace ErdosAverageCertificates
noncomputable section
theorem eb
    {F : ℝ->ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (fD : ∀ s : ℝ,0 < s->0 < 1 + F s)
    (hode : ∀ s : ℝ,0 < s->
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (jH : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ,0 < s->
      1 + F s = Real.exp
        (∫ t in Set.Ioi s,Real.exp (-t) / t):=by
  intro s hs
  have km : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x:=by
    intro x hx
    have hx0 : 0 < x:=lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x:=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have eD : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x:=
      hFx.hasDerivAt.const_add 1
    have fi:=(Real.hasDerivAt_log (fD x hx0).ne').comp x eD
    have oG : x ≠ 0:=hx0.ne'
    have pe : 1 + F x ≠ 0:=(fD x hx0).ne'
    have cK : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x:=by
      rw [inv_mul_eq_div]
      field_simp [oG,pe]
      nlinarith [hode x hx0]
    exact fi.congr_deriv cK
  have lE : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0):=by
    have eD : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1):=by
      simpa using (tendsto_const_nhds.add jH)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp eD
  have oP : ∀ x ∈ Set.Ioi s,-Real.exp (-x) / x ≤ 0:=by
    intro x hx
    have hx0 : 0 < x:=hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have ii:=MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    km oP lE
  have mz : Real.log (1 + F s) =
      ∫ t in Set.Ioi s,Real.exp (-t) / t:=by
    have kT : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x):=by
      funext x
      ring
    rw [kT,integral_neg] at ii
    linarith
  rw [← mz,Real.exp_log (fD s hs)]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.DelayConstruction
open MeasureTheory Filter
open scoped Topology
noncomputable def kernel (f : ℝ->ℝ) (t : ℝ) : ℝ:=f (t - 1) / max 1 t
theorem dh {f : ℝ->ℝ} (hf : Continuous f) : Continuous (kernel f):=by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h:=le_max_left (1 : ℝ) t
  linarith
noncomputable def stepApprox (σ : ℝ) : ℕ->ℝ->ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ n) t
theorem dO (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n):=by
  induction n with
  | zero => exact continuous_const
  | succ n ih => 
      have hk:=dh ih
      have dF : Continuous (fun u : ℝ=>∫ t in (1 : ℝ)..u,kernel (stepApprox σ n) t):=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (dF.comp (continuous_const.max continuous_id)))
theorem dC (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u:=by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero,zero_add] at hu; simp [stepApprox,max_eq_left hu]
  | succ n ih => 
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ=>1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have ig : max 1 u ≤ (n : ℝ) + 2:=by
        apply max_le
        · have hn0:=Nat.cast_nonneg (α:=ℝ) n
          linarith
        · push_cast at hu
          linarith
      have hZ : t - 1 ≤ (n : ℝ) + 1:=by linarith [ht.2]
      unfold kernel
      rw [ih hZ]
theorem dd (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u:=by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => 
      rw [dC σ m,ih]
      have oE : (n : ℝ) ≤ m:=by exact_mod_cast hm
      linarith
noncomputable def delay (σ u : ℝ) : ℝ:=stepApprox σ ⌈u⌉₊ u
theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u:=by
  unfold delay
  have iX : u ≤ (⌈u⌉₊ : ℝ) + 1:=by have h:=Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact dd σ h hu
  · exact (dd σ h iX).symm
theorem delay_continuous (σ : ℝ) : Continuous (delay σ):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n:=⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1:=by have h:=Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n:=by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (dO σ n).continuousAt
theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1:=by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl
theorem eg (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u,kernel (delay σ) t:=by
  let n:=⌈u⌉₊
  have hu : u ≤ (n : ℝ):=Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u,kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ=>1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have ig : max 1 u ≤ (n : ℝ) + 1:=max_le (by have hn0:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith)
  have hZ : t - 1 ≤ (n : ℝ) + 1:=by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n hZ]
theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u,delay σ (t - 1) / t:=by
  rw [eg σ u,max_eq_right hu]
  apply congrArg (fun I : ℝ=>1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel,max_eq_right ht.1]
theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u:=by
  have hk:=dh (delay_continuous σ)
  have dF:=intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have nO:=(dF.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x=>1 + σ * ∫ t in (1 : ℝ)..x,kernel (delay σ) t):=by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [eg σ x,max_eq_right hx.le]
  have hD:=nO.congr_of_eventuallyEq heq
  simpa only [kernel,max_eq_right hu.le,mul_div_assoc] using hD
end NumberTheoryLean.DelayConstruction
end
section
namespace NumberTheoryLean.DelayUniqueness
theorem eq (σ : ℝ) (F G : ℝ->ℝ)
    (hFinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->F u = 1)
    (hGinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->G u = 1)
    (hFrec : ∀ u : ℝ,2 < u->F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,F t / t)
    (hGrec : ∀ u : ℝ,2 < u->G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,G t / t)
    (n : ℕ) : ∀ u : ℝ,1 ≤ u->u ≤ (n : ℝ) + 2->F u = G u:=by
  induction n with
  | zero => 
      intro u hu1 hu2
      have hu : u ≤ 2:=by simpa only [Nat.cast_zero,zero_add] using hu2
      rw [hFinit u hu1 hu,hGinit u hu1 hu]
  | succ n ih => 
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2,hGinit u hu1 hu2]
      · have hu : 2 < u:=lt_of_not_ge hu2
        rw [hFrec u hu,hGrec u hu]
        apply congrArg (fun I : ℝ=>1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]
theorem shifted_unique (σ : ℝ) (F G : ℝ->ℝ)
    (hFinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->F u = 1)
    (hGinit : ∀ u : ℝ,1 ≤ u->u ≤ 2->G u = 1)
    (hFrec : ∀ u : ℝ,2 < u->F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,F t / t)
    (hGrec : ∀ u : ℝ,2 < u->G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1,G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u:=by
  apply eq σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h:=Nat.le_ceil u
  linarith
end NumberTheoryLean.DelayUniqueness
end
section
namespace NumberTheoryLean.Dickman
open MeasureTheory Filter
open scoped Topology
noncomputable def rho : ℝ->ℝ:=DelayConstruction.delay (-1)
theorem rho_continuous : Continuous rho:=DelayConstruction.delay_continuous (-1)
theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1:=DelayConstruction.delay_initial (-1) hu
theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u:=by
  simpa only [rho,neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu
theorem gZ {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u,rho (t - 1) / t:=by
  simpa only [rho,neg_one_mul,sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu
theorem eA {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u:=by
  rw [gZ hu1]
  have dF : (∫ t in (1 : ℝ)..u,rho (t - 1) / t) = ∫ t in (1 : ℝ)..u,1 / t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [dF,integral_one_div_of_pos (by norm_num) (by linarith),div_one]
noncomputable def primitive (u : ℝ) : ℝ:=∫ t in (0 : ℝ)..u,rho t
theorem co : Continuous primitive:=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous
theorem cn (u : ℝ) : HasDerivAt primitive (rho u) u:=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt
noncomputable def identityDifference (u : ℝ) : ℝ:=u * rho u - (primitive u - primitive (u - 1))
theorem ct : Continuous identityDifference:=
  (continuous_id.mul rho_continuous).sub (co.sub
    (co.comp (continuous_id.sub continuous_const)))
theorem cs {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u:=by
  have jb:=(hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have mK:=(cn (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have mb:=jb.sub ((cn u).sub mK)
  have jD : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0:=by
    dsimp only [id_eq]
    field_simp
    ring
  rw [jD] at mb
  convert! mb using 1
theorem dE : identityDifference 1 = 0:=by
  have hp1 : primitive 1 = 1:=by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1,rho t) = ∫ _t in (0 : ℝ)..1,(1 : ℝ):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1:=by simp
  have hp0 : primitive 0 = 0:=by simp [primitive]
  simp only [identityDifference,rho_initial (le_refl 1),one_mul,sub_self,hp1,hp0,sub_zero]
theorem ba {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u,rho t:=by
  have di : identityDifference u = 0:=by
    have nX:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      ct.continuousOn
      (fun x hx=>cs hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero,dE,sub_zero] using nX.symm
  have dF:=intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ:=volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u,rho t) = primitive u at dF
  unfold identityDifference at di
  linarith
theorem cm (b : ℝ)
    (lW : ∀ t : ℝ,0 ≤ t->t ≤ b - 1->0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lW (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])
theorem fz (n : ℕ) : ∀ u : ℝ,0 ≤ u->u ≤ (n : ℝ) + 1->0 ≤ rho u:=by
  induction n with
  | zero => 
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero,zero_add] using hu)]
      norm_num
  | succ n ih => 
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2:=by push_cast at hu; linarith
      have eU : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)):=
        cm _ (fun t ht0 htb=>ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u:=lt_of_not_ge hu1
        have mv : ∀ t ∈ Set.Icc (u - 1) u,rho u ≤ rho t:=by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact eU ⟨ht1,ht.2.trans hub⟩ ⟨hu1'.le,hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h:=eU ⟨le_rfl,by linarith⟩ ⟨hu1'.le,hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have ii:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u) mv
        have eE : (∫ _t in u - 1..u,rho u) = rho u:=by simp
        rw [eE,← ba hu1'.le] at ii
        have bO : 0 ≤ (u - 1) * rho u:=by nlinarith
        exact nonneg_of_mul_nonneg_right bO (by linarith)
theorem cJ (u : ℝ) : 0 ≤ rho u:=by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply fz ⌈u⌉₊ u (by linarith)
    have h:=Nat.le_ceil u
    linarith
theorem ek : Antitone rho:=by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy,rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y:=lt_of_not_ge hy
    have eU:=cm y (fun t _ _=>cJ t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h:=eU ⟨le_rfl,hy1.le⟩ ⟨hy1.le,le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact eU ⟨le_of_not_ge hx,hxy⟩ ⟨hy1.le,le_rfl⟩ hxy
theorem ev {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u:=by
  have eE:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) (u - 1 / 2))
    (fun t ht=>ek ht.2)
  have jD : (∫ _t in u - 1..u - 1 / 2,rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2):=by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [jD] at eE
  have ax:=intervalIntegral.integral_mono_interval (μ:=volume)
    (a:=u - 1) (b:=u - 1 / 2) (c:=u - 1) (d:=u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t=>cJ t))
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
  rw [← ba hu] at ax
  nlinarith
theorem dX {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u:=by
  have h1:=ev (u:=u) (by linarith)
  have h2:=ev (u:=u - 1 / 2) (by linarith)
  have nf : u - 1 / 2 - 1 / 2 = u - 1:=by ring
  rw [nf] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2):=h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u):=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u:=by ring
    _ ≤ 4 * u ^ 2 * rho u:=mul_le_mul_of_nonneg_right (by nlinarith) (cJ u)
theorem dI {u : ℝ} (hu : u ≤ 2) : 0 < rho u:=by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u:=lt_of_not_ge hu1
    rw [eA hu1'.le hu]
    have pw : Real.log 2 < 1:=by
      have h:=Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have pv:=Real.log_le_log (show 0 < u by linarith) hu
    linarith
theorem gY (n : ℕ) : ∀ u : ℝ,u ≤ (n : ℝ) + 2->0 < rho u:=by
  induction n with
  | zero => intro u hu; exact dI (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih => 
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact dI hu2
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        have lW : 0 < rho (u - 1):=ih (u - 1) (by push_cast at hu; linarith)
        have aV:=dX hu2'.le
        by_contra gD
        have lC : rho u ≤ 0:=le_of_not_gt gD
        have bO:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) lC
        linarith
theorem rho_pos (u : ℝ) : 0 < rho u:=by
  apply gY ⌈u⌉₊ u
  have h:=Nat.le_ceil u
  linarith
theorem de {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1):=by
  have dF:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rho (u - 1)) volume (u - 1) u)
    (fun t ht=>ek ht.1)
  have eE : (∫ _t in u - 1..u,rho (u - 1)) = rho (u - 1):=by simp
  rw [eE,← ba hu] at dF
  exact dF
end NumberTheoryLean.Dickman
end
section
namespace NumberTheoryLean.DickmanDecay
open MeasureTheory Filter
open scoped Topology
open Dickman
noncomputable def hazard (u : ℝ) : ℝ:=rho (u - 1) / (u * rho u)
theorem es {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u:=by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp
theorem gE {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u:=by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using de (u:=u) (by linarith)
theorem eG {u aj : ℝ} (hu : 1 < u) (hrate : aj ≤ hazard u) :
    deriv rho u ≤ -aj * rho u:=by
  rw [es hu] at hrate
  have h:=(le_div_iff₀ (rho_pos u)).mp hrate
  linarith
theorem bf (T aj a b : ℝ) (hT : 2 ≤ T)
    (cc : ∀ t : ℝ,T ≤ t->aj ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-aj * (b - a)):=by
  let H : ℝ->ℝ:=fun t=>Real.exp (aj * t) * rho t
  have lh : Continuous H:=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have lg : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (aj * t) * (deriv rho t + aj * rho t)) t:=by
    intro t ht
    have ht1 : 1 < t:=by linarith [ht.1]
    have pg:=((hasDerivAt_id t).const_mul aj).exp
    have pc:=(rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have jb:=pg.mul pc
    convert! jb using 1
    simp only [id_eq,mul_one]
    ring
  have nR : AntitoneOn H (Set.Icc a b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) lh.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (lg t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(lg t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd:=eG (u:=t) (aj:=aj) (by linarith [ht.1]) (cc t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a:=nR ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (aj * a) * rho a / Real.exp (aj * b):=by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (aj * a) * rho a / Real.exp (aj * b):=hQ
    _ = rho a * (Real.exp (aj * a) / Real.exp (aj * b)):=by ring
    _ = rho a * Real.exp (-aj * (b - a)):=by rw [← Real.exp_sub]; congr 1; congr 1; ring
theorem cW (aj u : ℝ) (hrate : aj ≠ 0) :
    (∫ t in u - 1..u,Real.exp (-aj * (t - (u - 1)))) = (1 - Real.exp (-aj)) / aj:=by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ=>Real.exp (-aj * t)) (u - 1)]
  simp only [sub_self,sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate),integral_exp]
  simp only [mul_zero,mul_one,Real.exp_zero,smul_eq_mul]
  field_simp
  ring
theorem fl (T aj u : ℝ) (hT : 2 ≤ T) (hrate : 0 < aj)
    (cc : ∀ t : ℝ,T ≤ t->aj ≤ hazard t) (hu : T + 1 ≤ u) :
    aj / (1 - Real.exp (-aj)) ≤ hazard u:=by
  have hu1 : 1 ≤ u:=by linarith
  have fw : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-aj * (t - (u - 1))):=by
    intro t ht
    exact bf T aj (u - 1) t hT cc (by linarith) ht.1
  have lh : Continuous (fun t : ℝ=>rho (u - 1) * Real.exp (-aj * (t - (u - 1)))):=by fun_prop
  have dF:=intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
    (lh.intervalIntegrable (μ:=volume) (u - 1) u) fw
  rw [← ba hu1,intervalIntegral.integral_const_mul,
    cW aj u (ne_of_gt hrate)] at dF
  have he : 0 < 1 - Real.exp (-aj):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at dF
  have kW:=(le_div_iff₀ hrate).mp dF
  nlinarith
theorem dH (L aj : ℝ) (hrate1 : 1 ≤ aj) (hrateL : aj ≤ L) :
    aj + Real.exp (-L) ≤ aj / (1 - Real.exp (-aj)):=by
  have oL : 0 < aj:=by linarith
  have he0 : 0 < Real.exp (-aj):=Real.exp_pos _
  have hd0 : 0 < Real.exp (-L):=Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-aj):=Real.exp_le_exp.mpr (by linarith)
  have nJ : 0 < 1 - Real.exp (-aj):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ nJ).mpr
  nlinarith [mul_nonneg (show 0 ≤ aj - 1 by linarith) he0.le,mul_nonneg hd0.le he0.le]
theorem eV (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ,(n : ℝ) + 2 ≤ u->
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u:=by
  induction n with
  | zero => 
      intro u hu
      simp only [Nat.cast_zero,zero_mul,add_zero,min_eq_right hL]
      exact gE (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih => 
      intro u hu
      let d:=Real.exp (-L)
      let aj:=min L (1 + (n : ℝ) * d)
      have hd : 0 < d:=Real.exp_pos _
      have hr1 : 1 ≤ aj:=le_min hL (by have hn:=Nat.cast_nonneg (α:=ℝ) n; nlinarith)
      have hrL : aj ≤ L:=min_le_left _ _
      have cc : ∀ t : ℝ,(n : ℝ) + 2 ≤ t->aj ≤ hazard t:=fun t ht=>ih t ht
      have mH:=fl ((n : ℝ) + 2) aj u
        (by have hn:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith) cc
        (by push_cast at hu; linarith)
      have nC:=dH L aj hr1 hrL
      have kR : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ aj + d:=by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : aj = L:=min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : aj = 1 + (n : ℝ) * d:=min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm:=min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact kR.trans (nC.trans mH)
theorem eF (aj : ℝ) :
    ∃ T : ℝ,2 ≤ T /\ ∀ u : ℝ,T ≤ u->aj ≤ hazard u:=by
  let L:=max 1 aj
  let d:=Real.exp (-L)
  have hL : 1 ≤ L:=le_max_left _ _
  have hd : 0 < d:=Real.exp_pos _
  obtain ⟨n,hn⟩:=exists_nat_ge ((L - 1) / d)
  have mu : L ≤ 1 + (n : ℝ) * d:=by
    have h:=(div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2,by have h:=Nat.cast_nonneg (α:=ℝ) n; linarith,?_⟩
  intro u hu
  have h:=eV L hL n u hu
  rw [min_eq_left mu] at h
  exact (le_max_right 1 aj).trans h
theorem dm (aj : ℝ) :
    ∃ C : ℝ,0 < C /\ ∃ T : ℝ,2 ≤ T /\ ∀ u : ℝ,T ≤ u->
      rho u ≤ C * Real.exp (-aj * u):=by
  obtain ⟨T,hT,cc⟩:=eF aj
  refine ⟨rho T * Real.exp (aj * T),mul_pos (rho_pos T) (Real.exp_pos _),T,hT,?_⟩
  intro u hu
  have h:=bf T aj T u hT cc le_rfl hu
  have heq : Real.exp (-aj * (u - T)) = Real.exp (aj * T) * Real.exp (-aj * u):=by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h
theorem cF (aj : ℝ) :
    Tendsto (fun u : ℝ=>Real.exp (aj * u) * rho u) atTop (𝓝 0):=by
  obtain ⟨C,hC,T,_,aV⟩:=dm (aj + 1)
  have mJ : (fun u : ℝ=>Real.exp (aj * u) * rho u) ≤ᶠ[atTop]
      (fun u=>C * Real.exp (-u)):=by
    apply eventually_atTop.mpr
    refine ⟨T,?_⟩
    intro u hu
    have h:=mul_le_mul_of_nonneg_left (aV u hu) (Real.exp_pos (aj * u)).le
    have heq : Real.exp (aj * u) * (C * Real.exp (-(aj + 1) * u)) = C * Real.exp (-u):=by
      calc
        _ = C * (Real.exp (aj * u) * Real.exp (-(aj + 1) * u)):=by ring
        _ = _:=by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have mN : (0 : ℝ->ℝ) ≤ᶠ[atTop] (fun u : ℝ=>Real.exp (aj * u) * rho u):=
    Filter.Eventually.of_forall (fun u=>mul_nonneg (Real.exp_pos _).le (cJ u))
  have mO : Tendsto (fun u : ℝ=>C * Real.exp (-u)) atTop (𝓝 0):=by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' mN mJ mO
theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0):=by
  simpa only [zero_mul,Real.exp_zero,one_mul] using cF 0
end NumberTheoryLean.DickmanDecay
end
section
namespace NumberTheoryLean.DickmanFiniteDecay
open Dickman
end NumberTheoryLean.DickmanFiniteDecay
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.LinearSieveFunctions
open MeasureTheory Filter
open scoped Topology
noncomputable def plus : ℝ->ℝ:=DelayConstruction.delay 1
theorem dJ : Continuous plus:=DelayConstruction.delay_continuous 1
theorem eR {u : ℝ} (hu : u ≤ 1) : plus u = 1:=DelayConstruction.delay_initial 1 hu
noncomputable def f (A s : ℝ) : ℝ:=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)
noncomputable def F (A s : ℝ) : ℝ:=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)
noncomputable def startingExtension (A s : ℝ) : ℝ:=A * Real.log (s - 1) / s
theorem aZ (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0:=by simp only [f,if_pos hs]
theorem aW (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s):=by
  by_cases hs : s ≤ 2
  · rw [aZ A hs,eR (by linarith),Dickman.rho_initial (by linarith)]
    simp
  · simp only [f,if_neg hs]
theorem dZ {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2:=by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox,DelayConstruction.kernel,one_mul,neg_one_mul]
  ring
theorem mj (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)):=by
  rw [aW]
  field_simp
theorem mk (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)):=by
  unfold F
  field_simp
theorem cC (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s:=by
  unfold F
  rw [dZ (by linarith)]
  field_simp
theorem dc (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s:=by
  have ka : Continuous (fun x : ℝ=>A * (plus (x - 1) - Dickman.rho (x - 1))):=
    continuous_const.mul ((dJ.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have kU : ContinuousAt (fun x : ℝ=>A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s:=
    ka.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (aW A))).mpr kU
theorem eW (A : ℝ) : Continuous (f A):=by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _=>0):=by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact aZ A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact dc A hs
theorem cN (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s:=by
  have ka : Continuous (fun x : ℝ=>A * (plus (x - 1) + Dickman.rho (x - 1))):=
    continuous_const.mul ((dJ.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact ka.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)
theorem em (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s:=by
  rw [aW]
  unfold F
  have hs0 : s ≠ 0:=by linarith
  field_simp
  ring
theorem dg (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x=>x * f A x) (F A (s - 1)) s:=by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1):=by
    simpa only [plus,one_mul] using DelayConstruction.delay_hasDerivAt 1 (u:=s - 1) (by linarith)
  have ie:=hp.comp s ((hasDerivAt_id s).sub_const 1)
  have ic:=(Dickman.rho_hasDerivAt (u:=s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have kU:=(ie.sub ic).const_mul (A / 2)
  have heq : (fun x=>x * f A x) =ᶠ[𝓝 s]
      (fun x=>(A / 2) * (plus (x - 1) - Dickman.rho (x - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mj A (ne_of_gt hx)
  have hd:=kU.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring
theorem dU (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x=>x * F A x) (f A (s - 1)) s:=by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1):=by
    simpa only [plus,one_mul] using DelayConstruction.delay_hasDerivAt 1 (u:=s - 1) (by linarith)
  have ie:=hp.comp s ((hasDerivAt_id s).sub_const 1)
  have ic:=(Dickman.rho_hasDerivAt (u:=s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have kU:=(ie.add ic).const_mul (A / 2)
  have heq : (fun x=>x * F A x) =ᶠ[𝓝 s]
      (fun x=>(A / 2) * (plus (x - 1) + Dickman.rho (x - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mk A (ne_of_gt hx)
  have hd:=kU.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [aW]
  field_simp
  ring
theorem gm (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0):=by
  intro s hs
  exact (cN A (ne_of_gt hs)).continuousWithinAt
theorem kz (A : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * f A s = ∫ t in (2 : ℝ)..s,F A (t - 1):=by
  have dF : IntervalIntegrable (fun t : ℝ=>F A (t - 1)) volume 2 s:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hF:=cN A (s:=t - 1) (by linarith [ht.1])
    have eC : ContinuousAt (fun x : ℝ=>x - 1) t:=(continuous_id.sub continuous_const).continuousAt
    exact (hF.comp (f:=fun x : ℝ=>x - 1) (x:=t) eC).continuousWithinAt
  have nX:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_id.mul (eW A)).continuousOn
    (fun t ht=>dg A ht.1) dF
  simpa only [Pi.mul_apply,id_eq,aZ A (le_refl 2),mul_zero,sub_zero] using nX.symm
theorem iv (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    f A s = A * Real.log (s - 1) / s:=by
  have ke:=kz A hs2
  have dF : (∫ t in (2 : ℝ)..s,F A (t - 1)) = A * Real.log (s - 1):=by
    calc
      (∫ t in (2 : ℝ)..s,F A (t - 1)) = ∫ t in (2 : ℝ)..s,A / (t - 1):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change F A (t - 1) = A / (t - 1)
        exact cC A (by linarith [ht.1]) (by linarith [ht.2])
      _ = ∫ t in (1 : ℝ)..s - 1,A / t:=by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_right (fun t : ℝ=>A / t) 1 (a:=2) (b:=s)
      _ = A * ∫ t in (1 : ℝ)..s - 1,1 / t:=by
        simp only [div_eq_mul_inv,one_mul,intervalIntegral.integral_const_mul]
      _ = _:=by rw [integral_one_div_of_pos (by norm_num) (by linarith),div_one]
  rw [dF] at ke
  apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
  nlinarith
theorem startingExtension_eq_f (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    startingExtension A s = f A s:=(iv A hs2 hs4).symm
theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s:=by
  rw [em A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)
end NumberTheoryLean.LinearSieveFunctions
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open scoped Interval
open MeasureTheory
open Filter
namespace ErdosAverageCertificates
noncomputable section
noncomputable def zzC : ℕ->ℝ->ℝ
  | 0,_ => 1
  | n + 1,u => 
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1,zzC n t / t
@[simp] theorem buchstabStage_zero (u : ℝ) : zzC 0 u = 1:=rfl
theorem ai {n : ℕ} {u : ℝ} (hu : 2 < u) :
    zzC (n + 1) u =
      1 + ∫ t in 1..u - 1,zzC n t / t:=by
  rw [zzC,if_neg (not_le_of_gt hu)]
theorem cH {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    zzC (n + 1) u = zzC n u:=by
  induction n generalizing u with
  | zero => 
      have hu2 : u ≤ 2:=by simpa using hun
      simp [zzC,hu2]
  | succ n ih => 
      by_cases hu2 : u ≤ 2
      · simp [zzC,hu2]
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        rw [ai hu2',
          ai hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have ly : t ≤ n + 2:=by
          norm_num at hun ⊢
          linarith [ht'.2]
        change zzC (n + 1) t / t = zzC n t / t
        rw [ih ht'.1 ly]
theorem bR {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    zzC n u = zzC m u:=by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => 
      have hun : u ≤ n + 2:=by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [cH hu1 hun,ih]
noncomputable def buchstabAux (u : ℝ) : ℝ:=
  if u < 1 then 0 else zzC ⌈u⌉₊ u
noncomputable def zzB (u : ℝ) : ℝ:=
  if u < 1 then 0 else buchstabAux u / u
theorem aq {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = zzC n u:=by
  rw [buchstabAux,if_neg (not_lt_of_ge hu1)]
  let k : ℕ:=max ⌈u⌉₊ n
  have ml : u ≤ (⌈u⌉₊ : ℝ) + 2:=
    (Nat.le_ceil u).trans (by norm_num)
  have mG : ⌈u⌉₊ ≤ k:=le_max_left _ _
  have hnk : n ≤ k:=le_max_right _ _
  calc
    zzC ⌈u⌉₊ u = zzC k u:=
      (bR hu1 ml mG).symm
    _ = zzC n u:=bR hu1 hun hnk
theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    zzB u = buchstabAux u / u:=by
  rw [zzB,if_neg (not_lt_of_ge hu)]
theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1:=by
  simpa using aq (n:=0) hu1 (by simpa using hu2)
theorem aA {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    zzB u = u⁻¹:=by
  rw [buchstabFunction_eq_aux_div hu1,buchstabAux_eq_one hu1 hu2]
  exact one_div u
theorem cq {u : ℝ} (hu : 1 ≤ u) :
    u * zzB u = buchstabAux u:=by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]
theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1,zzB t:=by
  let n : ℕ:=⌈u⌉₊
  have hu1 : 1 ≤ u:=by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2:=by
    dsimp [n]
    have iX:=Nat.le_ceil u
    norm_num at iX ⊢
    linarith
  rw [aq hu1 hun,
    ai hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2:=by
    dsimp [n]
    have iX:=Nat.le_ceil u
    linarith [ht'.2]
  change zzC n t / t = zzB t
  rw [← aq ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]
noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ:=
  zzC n (max t 1) / max t 1
theorem bF {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1,buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1,zzC n t / t:=by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand,max_eq_left ht'.1]
theorem bz : ∀ n : ℕ,
    Continuous (zzC n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have mq:=bz n
      have ig : Continuous (fun t : ℝ ↦ max t 1):=
        continuous_id.max continuous_const
      have nA : ∀ t : ℝ,max t 1 ≠ 0:=fun t ↦ by
        have : (1 : ℝ) ≤ max t 1:=le_max_right _ _
        linarith
      have ii : Continuous (buchstabStageIntegrand n):=by
        unfold buchstabStageIntegrand
        exact (mq.comp ig).div ig (nA)
      have gc : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1,buchstabStageIntegrand n t):=by
        have jF : Continuous (fun v : ℝ ↦
            ∫ t in 1..v,buchstabStageIntegrand n t):=
          (intervalIntegral.differentiable_integral_of_continuous ii).continuous
        exact continuous_const.add
          (jF.comp (continuous_id.sub continuous_const))
      rw [show zzC (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1,buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [zzC,hu]
        · rw [zzC,if_neg hu,
            bF (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact gc.continuousOn
      · rintro u rfl
        norm_num
theorem ds : ContinuousOn buchstabAux (Set.Ici 1):=by
  intro u hu
  let n : ℕ:=⌈u⌉₊
  have jY : u < (n : ℝ) + 2:=by
    dsimp [n]
    have iX:=Nat.le_ceil u
    linarith
  have mA : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = zzC n v:=by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds jY),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact aq hv1 hvBound.le
  exact (bz n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    mA (aq hu jY.le)
theorem af :
    ContinuousOn zzB (Set.Ici 1):=by
  have op : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)):=
    ds.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact op.congr fun u hu ↦ buchstabFunction_eq_aux_div hu
noncomputable def zzE (t : ℝ) : ℝ:=
  zzB (max t 1)
theorem bk :
    Continuous zzE:=by
  have ig : Continuous (fun t : ℝ ↦ max t 1):=
    continuous_id.max continuous_const
  unfold zzE
  simpa only [Function.comp_def] using
    af.comp_continuous ig
      (fun t ↦ le_max_right t 1)
theorem bc {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1,zzE t) =
      ∫ t in 1..u - 1,zzB t:=by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [zzE,max_eq_left ht'.1]
theorem bP {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (zzB (u - 1)) u:=by
  have mE:=bk
  have nr:=intervalIntegral.integral_hasDerivAt_right
    (a:=(1 : ℝ)) (b:=u - 1)
    (mE.intervalIntegrable _ _)
    mE.aestronglyMeasurable.stronglyMeasurableAtFilter mE.continuousAt
  have fw:=nr.comp u ((hasDerivAt_id u).sub_const 1)
  have gc : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1,zzE t)
      (zzE (u - 1)) u:=by
    have h:=fw.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1,zzE t)
      (zzE (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1,zzE t:=by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      bc hv.le]
  have h:=gc.congr_of_eventuallyEq heq
  simpa [zzE,max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h
theorem bX {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * zzB v)
      (zzB (u - 1)) u:=by
  have heq : (fun v : ℝ ↦ v * zzB v) =ᶠ[nhds u] buchstabAux:=by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact cq hv.le
  exact (bP hu).congr_of_eventuallyEq heq
theorem ak {u : ℝ} (hu : 2 < u) :
    HasDerivAt zzB
      ((zzB (u - 1) - zzB u) / u) u:=by
  have hu0 : u ≠ 0:=by linarith
  have lU:=(bP hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u,zzB v = buchstabAux v / v:=by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h:=lU.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq,one_mul]
  rw [← cq (show 1 ≤ u by linarith)]
  field_simp
theorem cx : ∀ n : ℕ,∀ {u : ℝ},1 ≤ u->
    0 ≤ zzC n u
  | 0,_,_ => by simp [zzC]
  | n + 1,u,hu => by
      by_cases hu2 : u ≤ 2
      · simp [zzC,hu2]
      · rw [ai (lt_of_not_ge hu2)]
        have dF : 0 ≤ ∫ t in 1..u - 1,zzC n t / t:=by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t:=by linarith [ht.1]
          exact div_nonneg (cx n ht1) (by linarith)
        linarith
theorem eh : ∀ n : ℕ,∀ {u : ℝ},1 ≤ u->
    1 ≤ zzC n u
  | 0,_,_ => by simp [zzC]
  | n + 1,u,hu => by
      by_cases hu2 : u ≤ 2
      · simp [zzC,hu2]
      · rw [ai (lt_of_not_ge hu2)]
        have dF : 0 ≤ ∫ t in 1..u - 1,zzC n t / t:=by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t:=by linarith [ht.1]
          exact div_nonneg (cx n ht1) (by linarith)
        linarith
theorem eI {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u:=by
  rw [aq (n:=⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact eh _ hu
theorem bJ {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ zzB u:=by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (eI hu |>.trans' zero_le_one) (by linarith)
theorem aI : ∀ n : ℕ,
    ∀ {u : ℝ},1 ≤ u->u ≤ n + 2->zzB u ≤ 1
  | 0,u,hu1,hu2 => by
      rw [aA hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1,u,hu1,huN => by
      by_cases hu2 : u ≤ 2
      · rw [aA hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u:=lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have dF : (∫ t in 1..u - 1,zzB t) ≤ u - 2:=by
          have kZ : ContinuousOn zzB (Set.Icc (1 : ℝ) (u - 1)):=
            af.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1,zzB t) ≤
                ∫ _t in 1..u - 1,(1 : ℝ):=by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t:=ht.1
                have htu : t ≤ n + 2:=by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact aI n ht1 htu
            _ = u - 2:=by simp; ring
        linarith
theorem bK {u : ℝ} (hu : 1 ≤ u) :
    zzB u ≤ 1:=by
  let n : ℕ:=⌈u⌉₊
  apply aI n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)
theorem ad {u : ℝ} (hu : 1 ≤ u) :
    |zzB u| ≤ 1:=by
  rw [abs_of_nonneg (bJ hu)]
  exact bK hu
theorem bp {u : ℝ} (hu : 2 < u) :
    |deriv zzB u| ≤ 2 / u:=by
  rw [(ak hu).deriv,abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have ka : |zzB (u - 1) - zzB u| ≤ 2:=by
    calc
      |zzB (u - 1) - zzB u| ≤
          |zzB (u - 1)| + |zzB u|:=abs_sub _ _
      _ ≤ 1 + 1:=add_le_add
        (ad (by linarith))
        (ad (by linarith))
      _ = 2:=by norm_num
  exact div_le_div_of_nonneg_right ka (by linarith)
theorem aY {u : ℝ} (hu : 3 < u) :
    |zzB u - zzB (u - 1)| ≤ 2 / (u - 1):=by
  have ju : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ zzB x:=by
    intro x hx
    exact (ak (by linarith [hx.1])).differentiableAt
  have aV : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv zzB x‖ ≤ 2 / (u - 1):=by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv zzB x| ≤ 2 / x:=
        bp (by linarith [hx.1])
      _ ≤ 2 / (u - 1):=by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv:=(convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    ju aV (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring,norm_one,mul_one,Real.norm_eq_abs] using hmv
theorem aH {u : ℝ}
    (hu : 3 < u) :
    |deriv zzB u| ≤ 2 / (u * (u - 1)):=by
  rw [(ak (by linarith)).deriv,abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h:=aY hu
  rw [abs_sub_comm] at h
  calc
    |zzB (u - 1) - zzB u| / u ≤
        (2 / (u - 1)) / u:=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)):=by
      field_simp [show u ≠ 0 by linarith,show u - 1 ≠ 0 by linarith]
theorem bA :
    ContinuousOn (deriv zzB) (Set.Ioi 2):=by
  have hω : ContinuousOn zzB (Set.Ioi (2 : ℝ)):=
    af.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have eC : ContinuousOn (fun u : ℝ ↦ zzB (u - 1))
      (Set.Ioi 2):=by
    apply af.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have kX : ContinuousOn
      (fun u : ℝ ↦ (zzB (u - 1) - zzB u) / u)
      (Set.Ioi 2):=
    (eC.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact kX.congr fun u hu ↦
    (ak (Set.mem_Ioi.mp hu)).deriv
theorem bw :
    IntegrableOn (deriv zzB) (Set.Ioi 3):=by
  have jG : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3):=
    (integrableOn_add_rpow_Ioi_of_lt (a:=(-2 : ℝ)) (c:=(3 : ℝ))
      (m:=(-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply jG.mono'
  · exact (bA.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x:=Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv zzB x| ≤ 2 / (x * (x - 1)):=
        aH hx3
      _ ≤ 2 / ((x - 1) * (x - 1)):=by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ):=by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv,zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]
noncomputable def buchstabLimit : ℝ:=
  limUnder atTop zzB
theorem tendsto_buchstabFunction_atTop :
    Tendsto zzB atTop (nhds buchstabLimit):=by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a:=(3 : ℝ))
    (fun x hx ↦ ((ak
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    bw
noncomputable def buchstabLaplace (s : ℝ) : ℝ:=
  ∫ u in Set.Ioi (1 : ℝ),zzB u * Real.exp (-s * u)
theorem ag : Measurable zzB:=by
  have ol : ContinuousOn zzB (Set.Iio (1 : ℝ)):=by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ),zzB u = 0:=by
      intro u hu
      rw [zzB,if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have lr : ContinuousOn zzB (Set.Ici (1 : ℝ)):=
    af
  have mw : zzB = (Set.Ici (1 : ℝ)).piecewise
      zzB (fun _ ↦ 0):=by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise,hu,zzB,lt_of_not_ge hu]
  rw [mw]
  exact lr.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici
theorem az {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      zzB u * Real.exp (-s * u)) (Set.Ioi 1):=by
  have fk : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1):=
    exp_neg_integrableOn_Ioi 1 hs
  apply fk.mono'
  · have bO : Measurable (fun u : ℝ ↦
        zzB u * Real.exp (-s * u)):=
      ag.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact bO.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (ad (Set.mem_Ioi.mp hu).le)
theorem aO {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1):=by
  let f : ℝ->ℝ:=fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0):=by
    have h:=Real.GammaIntegral_convergent (s:=(2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f,Real.rpow_one,mul_comm]
  have fw : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0):=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have ib : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0):=
    Integrable.const_mul fw s⁻¹
  have ia : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0):=by
    apply ib.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact ia.mono_set (Set.Ioi_subset_Ioi (by norm_num))
theorem ap {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * zzB u * Real.exp (-s * u)) (Set.Ioi 1):=by
  have jG:=aO hs
  apply jG.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * zzB u * Real.exp (-s * u)):=
      (measurable_id.neg.mul ag).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u:=(Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos (Real.exp_pos _),abs_neg,abs_of_pos (by linarith : 0 < u)]
    calc
      u * |zzB u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u):=by
        gcongr
        exact ad hu1
      _ = u * Real.exp (-s * u):=by ring
theorem bi {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * zzB u * Real.exp (-s * u))) s:=by
  let P : ℝ->ℝ->ℝ:=fun x u ↦
    zzB u * Real.exp (-x * u)
  let P' : ℝ->ℝ->ℝ:=fun x u ↦
    -u * zzB u * Real.exp (-x * u)
  let b : ℝ->ℝ:=fun u ↦
    u * Real.exp (-(s / 2) * u)
  have ms : 0 < s / 2:=by linarith
  have nx : Set.Ioi (s / 2) ∈ nhds s:=Ioi_mem_nhds (by linarith)
  have mM : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)):=by
    filter_upwards with x
    have hm : Measurable (P x):=by
      unfold P
      exact ag.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have nP : Integrable (P s) (volume.restrict (Set.Ioi 1)):=by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using az hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)):=by
    have hm : Measurable (P' s):=by
      unfold P'
      exact (measurable_id.neg.mul ag).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have nL : Integrable b (volume.restrict (Set.Ioi 1)):=by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using aO ms
  have aV : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2),‖P' x u‖ ≤ b u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u:=(Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u:=zero_le_one.trans hu1
    have fk : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u):=by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg hu0,abs_of_pos (Real.exp_pos _)]
    dsimp [P',b]
    calc
      u * |zzB u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u):=by
        gcongr
        exact ad hu1
      _ ≤ u * Real.exp (-(s / 2) * u):=by
        simpa using mul_le_mul_of_nonneg_left fk hu0
  have ju : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2),HasDerivAt (P · u) (P' x u) x:=by
    filter_upwards with u
    intro x hx
    have fk : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x:=by
      have eD : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x:=by
        simpa [mul_neg,neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply eD.exp.congr_deriv
      ring
    dsimp [P,P']
    have hc:=fk.const_mul (zzB u)
    apply hc.congr_deriv
    ring
  have lY:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=P) (x₀:=s) (s:=Set.Ioi (s / 2)) (bound:=b)
    nx mM nP hP'meas aV nL ju
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      zzB u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * zzB u * Real.exp (-s * u))) s
  simpa [P,P'] using lY.2
theorem bQ :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0):=by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (bi (Set.mem_Ioi.mp hs)).differentiableAt
theorem bG {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      zzB (u - 1) * Real.exp (-s * u)) (Set.Ioi 2):=by
  have fk : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2):=
    exp_neg_integrableOn_Ioi 2 hs
  apply fk.mono'
  · have hm : Measurable (fun u : ℝ ↦
        zzB (u - 1) * Real.exp (-s * u)):=
      (ag.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1:=by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (ad hu1)
theorem bd {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * zzB u) * (-s * Real.exp (-s * u))) (Set.Ioi 2):=by
  have dL:=ap hs
  have ib : IntegrableOn (fun u : ℝ ↦
      s * (-u * zzB u * Real.exp (-s * u))) (Set.Ioi 1):=
    Integrable.const_mul dL s
  have mF : IntegrableOn (fun u : ℝ ↦
      (u * zzB u) * (-s * Real.exp (-s * u))) (Set.Ioi 1):=by
    apply ib.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact mF.mono_set (Set.Ioi_subset_Ioi (by norm_num))
theorem bn {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * zzB u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          zzB (u - 1) * Real.exp (-s * u):=by
  let g : ℝ->ℝ:=fun u ↦ u * zzB u
  let g' : ℝ->ℝ:=fun u ↦ zzB (u - 1)
  let e : ℝ->ℝ:=fun u ↦ Real.exp (-s * u)
  let e' : ℝ->ℝ:=fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ),HasDerivAt g (g' u) u:=by
    intro u hu
    exact bX (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ),HasDerivAt e (e' u) u:=by
    intro u hu
    dsimp [e,e']
    have eD : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply eD.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)):=by
    change IntegrableOn (fun u : ℝ ↦
      (u * zzB u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact bd hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)):=by
    change IntegrableOn (fun u : ℝ ↦
      zzB (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact bG hs
  have di : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))):=by
    have hω2 : ContinuousAt zzB 2:=
      af.continuousAt
        (Ici_mem_nhds (by norm_num))
    have bO : ContinuousAt (fun u : ℝ ↦
        (u * zzB u) * Real.exp (-s * u)) 2:=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * zzB u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * zzB 2) * Real.exp (-s * 2))):=
      bO.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * zzB u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [aA (u:=(2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have jH : Tendsto (g * e) atTop (nhds 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u:=zero_le_one.trans hu
      change ‖(u * zzB u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg hu0,abs_of_pos (Real.exp_pos _)]
      calc
        u * |zzB u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u):=by
          gcongr
          exact ad hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u):=by
          rw [Real.rpow_one,mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have mB:=integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e di jH
  have kb : (∫ u in Set.Ioi (2 : ℝ),g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ),g u * e u:=by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [kb] at mB
  dsimp [g,g',e] at mB ⊢
  have hs0 : s ≠ 0:=hs.ne'
  let A:=∫ u in Set.Ioi (2 : ℝ),
    u * zzB u * Real.exp (-s * u)
  let B:=∫ u in Set.Ioi (2 : ℝ),
    zzB (u - 1) * Real.exp (-s * u)
  let E:=Real.exp (-s * 2)
  have hAB : s * A = E + B:=by
    dsimp [A,B,E]
    linarith [mB]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s:=(eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B:=by field_simp [hs0]
theorem bg {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      zzB (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s:=by
  let h : ℝ->ℝ:=fun u ↦
    zzB (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        zzB (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ,(Set.Ioi (2 : ℝ)).indicator h u:=by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ,(Set.Ioi (2 : ℝ)).indicator h (v + 1):=by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ,(Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (zzB v * Real.exp (-s * v))) v:=by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring,Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ),Real.exp (-s) *
          (zzB v * Real.exp (-s * v)):=by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s:=by
      rw [integral_const_mul]
      rfl
theorem bo {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * zzB u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s):=by
  let q : ℝ->ℝ:=fun u ↦
    (u * zzB u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)):=by
    have h:=(ap hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)):=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have fh:=intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have ij : (∫ u in (1 : ℝ)..2,q u) =
      ∫ u in (1 : ℝ)..2,Real.exp (-s * u):=by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2:=by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [aA hu'.1 hu'.2]
    have hu0 : u ≠ 0:=ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have nG : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1):=exp_neg_integrableOn_Ioi 1 hs
  have nF : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2):=exp_neg_integrableOn_Ioi 2 hs
  have fj:=intervalIntegral.integral_interval_add_Ioi nG nF
  have iW (c : ℝ) :
      (∫ u in Set.Ioi c,Real.exp (-s * u)) = Real.exp (-s * c) / s:=by
    have h:=integral_exp_mul_Ioi (a:=-s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [iW 1,iW 2] at fj
  rw [ij] at fh
  have cc:=bn hs
  rw [bg] at cc
  dsimp [q] at fh ⊢
  rw [cc] at fh
  have hs0 : s ≠ 0:=hs.ne'
  field_simp [hs0] at fj fh ⊢
  nlinarith [fh,fj]
theorem bS {s : ℝ} : 0 ≤ buchstabLaplace s:=by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (bJ (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le
theorem eu {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0:=by
  have hd:=(bi hs).deriv
  rw [integral_neg] at hd
  have mm:=bo hs
  rw [hd,mm]
  field_simp [hs.ne']
  ring
theorem ck :
    Tendsto buchstabLaplace atTop (nhds 0):=by
  apply squeeze_zero' (g:=fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact bS
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s:=zero_lt_one.trans_le hs1
    have nW:=az hs
    have fk : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1):=exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ),Real.exp (-s * u):=by
      apply setIntegral_mono_on nW fk measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (bK (Set.mem_Ioi.mp hu).le)
    have nH : (∫ u in Set.Ioi (1 : ℝ),Real.exp (-s * u)) =
        Real.exp (-s) / s:=by
      have h:=integral_exp_mul_Ioi (a:=-s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [nH] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero
theorem aL {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s,Real.exp (-t) / t):=by
  exact eb bQ
    (fun x hx ↦ by linarith [bS (s:=x)])
    (fun x hx ↦ eu hx)
    ck s hs
theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant):=by
  let l:=nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have di : Tendsto (fun s : ℝ ↦ s) l (nhds 0):=
    tendsto_id.mono_left inf_le_left
  have kb : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit):=by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit):=
      cf zzB buchstabLimit 1
        ag (by norm_num)
        (fun u hu ↦ ad hu)
        tendsto_buchstabFunction_atTop
    have fg:=di.add hab
    simpa [mul_add] using fg
  have gc : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))):=by
    apply cw.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [aL hs]
  exact tendsto_nhds_unique kb gc
end
end ErdosAverageCertificates
end
section
namespace NumberTheoryLean.BuchstabBridge
open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions
theorem er {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s:=by
  apply DelayUniqueness.shifted_unique 1 (fun u=>plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact eR (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus,one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u:=u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu,one_mul]
    apply congrArg (fun I : ℝ=>1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs
theorem cD {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.zzB s:=by
  rw [er hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm
theorem ea (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.zzB s:=by
  rw [← cD hs,aW]
  unfold F
  have hs0 : s ≠ 0:=by linarith
  field_simp
  ring
noncomputable def sieveA : ℝ:=2 * Real.exp Real.eulerMascheroniConstant
theorem cd : 0 < sieveA:=by unfold sieveA; positivity
theorem fn : 2 < sieveA:=by
  have mC : 0 < Real.eulerMascheroniConstant:=by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have fk : 1 < Real.exp Real.eulerMascheroniConstant:=Real.one_lt_exp_iff.mpr mC
  unfold sieveA
  linarith
theorem dW : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2:=by
  unfold sieveA
  rw [mul_assoc,← Real.exp_add]
  simp
theorem aN :
    Tendsto (fun s : ℝ=>F sieveA s + f sieveA s) atTop (𝓝 2):=by
  have cZ:=ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    dW] at cZ
  apply cZ.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (ea sieveA hs).symm
theorem cb (A : ℝ) :
    Tendsto (fun s : ℝ=>F A s - f A s) atTop (𝓝 0):=by
  have eC : Tendsto (fun s : ℝ=>s - 1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1,fun s hs=>by linarith⟩
  have oK:=DickmanDecay.rho_tendsto_zero.comp eC
  have cZ:=(oK.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ=>s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at cZ
  apply cZ.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [em A hs,div_eq_mul_inv]
  rfl
theorem dq : Tendsto (F sieveA) atTop (𝓝 1):=by
  have cZ:=(aN.add (cb sieveA)).div_const 2
  norm_num at cZ
  apply cZ.congr
  intro s
  ring
theorem dp : Tendsto (f sieveA) atTop (𝓝 1):=by
  have cZ:=(aN.sub (cb sieveA)).div_const 2
  norm_num at cZ
  apply cZ.congr
  intro s
  ring
end NumberTheoryLean.BuchstabBridge
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.NormalizedDeficits
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge
noncomputable def zzG (s : ℝ) : ℝ:=1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ:=F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ:=F sieveA s - f sieveA s
theorem gy (s : ℝ) : zzG s + upperDeficit s = gap s:=by
  unfold zzG upperDeficit gap
  ring
theorem bI : Continuous zzG:=
  continuous_const.sub (eW sieveA)
theorem cV : ContinuousOn upperDeficit (Ici 1):=
  ((gm sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const
theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s:=
  LinearSieveFunctions.gap_pos cd hs
theorem cA {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t=>t * zzG t) (-upperDeficit (s - 1)) s:=by
  convert! (hasDerivAt_id s).sub (dg sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring
theorem cz {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t=>t * upperDeficit t) (-zzG (s - 1)) s:=by
  convert! (dU sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [zzG]
    ring
theorem cY : Tendsto zzG atTop (𝓝 0):=by
  convert! dp.const_sub 1 using 1
  simp
theorem cU : Tendsto upperDeficit atTop (𝓝 0):=by
  convert! dq.sub_const 1 using 1
  simp
theorem dj {s : ℝ} (hs : 1 ≤ s) : 0 < zzG s /\ 0 < upperDeficit s:=by
  apply PairedDeficitPositivity.paired_pos bI.continuousOn
    cV ?_ ?_ ?_ (fun _ h=>cA h)
    (fun _ h=>cz h) cY cU s hs
  · intro t ht
    simp only [zzG,aZ sieveA ht.2,sub_zero,zero_lt_one]
  · intro t ht
    have ht0 : 0 < t:=lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [cC sieveA ht0 (by linarith [ht.2])]
    have h:=(lt_div_iff₀ ht0).mpr (show 1 * t < sieveA by linarith [fn,ht.2])
    linarith
  · intro t ht
    rw [gy]
    exact gap_pos ht
end NumberTheoryLean.NormalizedDeficits
end
end Erdos970
end OAI
namespace OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
open LinearSieveFunctions BuchstabBridge NormalizedDeficits Dickman DickmanFiniteDecay
noncomputable def zzD : Bool->ℝ->ℝ
  | false => f sieveA
  | true => F sieveA
@[simp] theorem benchmark_even_below_two {s : ℝ} (hs : s ≤ 2) : zzD false s=0:=
  aZ sieveA hs
end OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
namespace OAI.Erdos970.ErdosPrimeInputs.MertensStrong
end OAI.Erdos970.ErdosPrimeInputs.MertensStrong
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeAbel
end OAI.Erdos970.ErdosPrimeInputs.PrimeAbel
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
end OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixTail
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixTail
namespace OAI.Erdos970.ErdosPrimeInputs.StrongChebyshev
end OAI.Erdos970.ErdosPrimeInputs.StrongChebyshev
namespace OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
end OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
namespace OAI.Erdos970.NumberTheoryLean.ActualPrimeHigh
end OAI.Erdos970.NumberTheoryLean.ActualPrimeHigh
namespace OAI.Erdos970.NumberTheoryLean.ActualPrimeQuadrature
end OAI.Erdos970.NumberTheoryLean.ActualPrimeQuadrature
namespace OAI.Erdos970.NumberTheoryLean.BoundaryAnomaly
end OAI.Erdos970.NumberTheoryLean.BoundaryAnomaly
namespace OAI.Erdos970.NumberTheoryLean.BuchstabBridge
end OAI.Erdos970.NumberTheoryLean.BuchstabBridge
namespace OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
end OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
namespace OAI.Erdos970.NumberTheoryLean.DerivativeWeights
end OAI.Erdos970.NumberTheoryLean.DerivativeWeights
namespace OAI.Erdos970.NumberTheoryLean.Dickman
end OAI.Erdos970.NumberTheoryLean.Dickman
namespace OAI.Erdos970.NumberTheoryLean.DickmanDecay
end OAI.Erdos970.NumberTheoryLean.DickmanDecay
namespace OAI.Erdos970.NumberTheoryLean.DickmanFiniteDecay
end OAI.Erdos970.NumberTheoryLean.DickmanFiniteDecay
namespace OAI.Erdos970.NumberTheoryLean.ExponentialMesh
end OAI.Erdos970.NumberTheoryLean.ExponentialMesh
namespace OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
end OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
namespace OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
end OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
namespace OAI.Erdos970.NumberTheoryLean.HighGapResidual
end OAI.Erdos970.NumberTheoryLean.HighGapResidual
namespace OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
end OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
namespace OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
end OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
namespace OAI.Erdos970.NumberTheoryLean.NormalizedPrimeBins
end OAI.Erdos970.NumberTheoryLean.NormalizedPrimeBins
namespace OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
end OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
namespace OAI.Erdos970.NumberTheoryLean.PrimeHistories
end OAI.Erdos970.NumberTheoryLean.PrimeHistories
namespace OAI.Erdos970.NumberTheoryLean.PrimeKilledChain
end OAI.Erdos970.NumberTheoryLean.PrimeKilledChain
namespace OAI.Erdos970.NumberTheoryLean.PrimeRatioBins
end OAI.Erdos970.NumberTheoryLean.PrimeRatioBins
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
end OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltPrefixes
end OAI.Erdos970.NumberTheoryLean.PrimeTiltPrefixes
namespace OAI.Erdos970.NumberTheoryLean.ReferenceAdmission
end OAI.Erdos970.NumberTheoryLean.ReferenceAdmission
namespace OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
end OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
end OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCutoffRecurrence
end OAI.Erdos970.NumberTheoryLean.ReferenceCutoffRecurrence
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
end OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
namespace OAI.Erdos970.NumberTheoryLean.ReferenceEulerRecurrence
end OAI.Erdos970.NumberTheoryLean.ReferenceEulerRecurrence
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
end OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
namespace OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
end OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
namespace OAI.Erdos970.NumberTheoryLean.ReferencePruning
end OAI.Erdos970.NumberTheoryLean.ReferencePruning
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourceDecomposition
end OAI.Erdos970.NumberTheoryLean.ReferenceSourceDecomposition
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
end OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
namespace OAI.Erdos970.NumberTheoryLean.SourceNodeCoordinates
end OAI.Erdos970.NumberTheoryLean.SourceNodeCoordinates
namespace OAI.Erdos970.NumberTheoryLean.TransitionKernels
end OAI.Erdos970.NumberTheoryLean.TransitionKernels
namespace OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
end OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
namespace OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
end OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
namespace OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
end OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
namespace OAI.Erdos970.NumberTheoryLean.WeightFutureIntegrals
end OAI.Erdos970.NumberTheoryLean.WeightFutureIntegrals
namespace OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
end OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
section
namespace OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
end
section
namespace OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open scoped Classical
theorem eL {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t=>t * upperDeficit t) (-zzG (s - 1)) s:=by
  by_cases hs2 : 2 < s
  · exact cz hs2
  · have heq : (fun t=>t * upperDeficit t) =ᶠ[𝓝 s] (fun t=>sieveA - t):=by
      filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 3 by linarith)] with t ht
      change t * (F sieveA t - 1) = sieveA - t
      rw [cC sieveA ht.1 ht.2.le]
      field_simp [ne_of_gt ht.1]
    have h:=((hasDerivAt_const s sieveA).sub (hasDerivAt_id s)).congr_of_eventuallyEq heq
    convert! h using 1
    simp only [zzG,aZ sieveA (s:=s - 1) (by linarith),sub_zero,zero_sub]
theorem fG (s : ℝ) : 0 ≤ zzG s:=by
  by_cases hs : 1 ≤ s
  · exact (dj hs).1.le
  · simp only [zzG,aZ sieveA (by linarith : s ≤ 2),sub_zero,zero_le_one]
end OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
end
section
namespace OAI.Erdos970.NumberTheoryLean.DerivativeWeights
open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits DeficitFutureIntegrals
open scoped Classical
noncomputable def evenInitial (s : ℝ) : ℝ:=
  sieveA * (s / (s - 1) - Real.log (s - 1))
noncomputable def phiEven (s : ℝ) : ℝ:=
  if s ≤ 2 then evenInitial s else s * (zzG s + upperDeficit (s - 1))
noncomputable def phiOdd (s : ℝ) : ℝ:=
  if s ≤ 3 then sieveA else s * (upperDeficit s + zzG (s - 1))
theorem bv {s : ℝ} (hs : s ≤ 3) : phiOdd s = sieveA:=by
  simp only [phiOdd,if_pos hs]
theorem fB {s : ℝ} (hs : s ≤ 2) : phiEven s = evenInitial s:=by
  simp only [phiEven,if_pos hs]
theorem bT {s : ℝ} (hs : 2 ≤ s) :
    phiEven s = s * (zzG s + upperDeficit (s - 1)):=by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    norm_num [phiEven,evenInitial,zzG,upperDeficit,
      aZ,cC sieveA (s:=1) (by norm_num) (by norm_num)]
    ring
  · exact if_neg (not_le_of_gt h)
theorem ce {s : ℝ} (hs : 1 ≤ s) :
    phiOdd s = s * (upperDeficit s + zzG (s - 1)):=by
  by_cases hs3 : s ≤ 3
  · rw [bv hs3]
    simp only [upperDeficit,zzG,aZ sieveA (s:=s - 1) (by linarith),
      cC sieveA (s:=s) (by linarith) hs3]
    field_simp
    ring
  · exact if_neg hs3
theorem kk {s : ℝ} (hs : 1 < s) (hs4 : s ≤ 4) :
    phiEven s = evenInitial s:=by
  by_cases hs2 : s ≤ 2
  · exact fB hs2
  · rw [bT (by linarith)]
    unfold zzG upperDeficit evenInitial
    rw [iv sieveA (by linarith) hs4,
      cC sieveA (s:=s - 1) (by linarith) (by linarith)]
    field_simp
    ring
theorem ge {g : ℝ->ℝ} {s v : ℝ} (hs : s ≠ 0)
    (hm : HasDerivAt (fun t=>t * g t) v s) :
    HasDerivAt g ((v - g s) / s) s:=by
  have heq : g =ᶠ[𝓝 s] (fun t=>(t * g t) / t):=by
    filter_upwards [eventually_ne_nhds hs] with t ht
    field_simp
  have h:=(hm.div (hasDerivAt_id s) hs).congr_of_eventuallyEq heq
  convert! h using 1
  simp only [id_eq,mul_one]
  field_simp
theorem cB {s : ℝ} (hs : 2 < s) :
    HasDerivAt zzG (-phiEven s / s ^ 2) s:=by
  have h:=ge (by linarith : s ≠ 0) (cA hs)
  convert! h using 1
  rw [bT hs.le]
  field_simp
  ring
theorem dw {s : ℝ} (hs : 1 < s) :
    HasDerivAt upperDeficit (-phiOdd s / s ^ 2) s:=by
  have h:=ge (by linarith : s ≠ 0) (eL hs)
  convert! h using 1
  rw [ce hs.le]
  field_simp
  ring
theorem ir {s : ℝ} (hs : 1 < s) :
    HasDerivAt evenInitial (-s / (s - 1) ^ 2 * sieveA) s:=by
  have hn : s - 1 ≠ 0:=by linarith
  have h:=(((hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hn).sub
    (((hasDerivAt_id s).sub_const 1).log hn)).const_mul sieveA
  convert! h using 1
  simp only [id_eq,one_mul,mul_one]
  field_simp
  ring
theorem ga {s : ℝ} (hs : 1 < s) :
    HasDerivAt phiEven (-s / (s - 1) ^ 2 * phiOdd (s - 1)) s:=by
  by_cases hs3 : s < 3
  · have heq : phiEven =ᶠ[𝓝 s] evenInitial:=by
      filter_upwards [Ioo_mem_nhds hs hs3] with t ht
      exact kk ht.1 (by linarith [ht.2])
    rw [bv (s:=s - 1) (by linarith)]
    exact (ir hs).congr_of_eventuallyEq heq
  · have hs2 : 2 < s:=by linarith
    have hU:=(dw (s:=s - 1) (by linarith)).comp s
      ((hasDerivAt_id s).sub_const 1)
    have h:=(hasDerivAt_id s).mul ((cB hs2).add hU)
    have heq : phiEven =ᶠ[𝓝 s] (fun t=>t * (zzG t + upperDeficit (t - 1))):=by
      filter_upwards [Ioi_mem_nhds hs2] with t ht
      exact bT ht.le
    have hd:=h.congr_of_eventuallyEq heq
    convert! hd using 1
    simp only [id_eq,Pi.add_apply,Function.comp_apply,one_mul,mul_one]
    rw [bT hs2.le]
    field_simp
    ring
theorem gw {s : ℝ} (hs : 3 < s) :
    HasDerivAt phiOdd (-s / (s - 1) ^ 2 * phiEven (s - 1)) s:=by
  have hA:=(cB (s:=s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have h:=(hasDerivAt_id s).mul ((dw (by linarith : 1 < s)).add hA)
  have heq : phiOdd =ᶠ[𝓝 s] (fun t=>t * (upperDeficit t + zzG (t - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
    exact ce ht.le
  have hd:=h.congr_of_eventuallyEq heq
  convert! hd using 1
  simp only [id_eq,Pi.add_apply,Function.comp_apply,one_mul,mul_one]
  rw [ce (by linarith)]
  field_simp
  ring
theorem iO {s : ℝ} (hs : 1 < s) : 0 < phiEven s:=by
  by_cases hs2 : 2 ≤ s
  · rw [bT hs2]
    exact mul_pos (by linarith) (add_pos (dj (by linarith)).1
      (dj (s:=s - 1) (by linarith)).2)
  · rw [fB (by linarith)]
    unfold evenInitial
    have fi : Real.log (s - 1) < 0:=Real.log_neg (by linarith) (by linarith)
    exact mul_pos cd (sub_pos.mpr (lt_trans fi (div_pos (by linarith) (by linarith))))
theorem jw (s : ℝ) : 0 < phiOdd s:=by
  by_cases hs3 : s ≤ 3
  · rw [bv hs3]
    exact cd
  · rw [ce (by linarith)]
    exact mul_pos (by linarith) (add_pos (dj (by linarith)).2
      (dj (s:=s - 1) (by linarith)).1)
theorem iP {s : ℝ} (hs : 1 < s) : ContinuousAt phiEven s:=
  (ga hs).continuousAt
theorem jW : Continuous phiOdd:=by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs3 : s < 3
  · have heq : phiOdd =ᶠ[𝓝 s] (fun _=>sieveA):=by
      filter_upwards [Iio_mem_nhds hs3] with t ht
      exact bv ht.le
    exact continuousAt_const.congr_of_eventuallyEq heq
  · have heq : phiOdd =ᶠ[𝓝 s] (fun t=>t * (upperDeficit t + zzG (t - 1))):=by
      filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
      exact ce ht.le
    have hcU : ContinuousAt upperDeficit s:=
      (cN sieveA (by linarith)).sub continuousAt_const
    have hcA : ContinuousAt (fun t=>zzG (t - 1)) s:=
      (bI.comp (continuous_id.sub continuous_const)).continuousAt
    exact (continuousAt_id.mul (hcU.add hcA)).congr_of_eventuallyEq heq
theorem kh {s : ℝ} (hs : 0 < s) :
    HasDerivAt (F sieveA) (-phiOdd s / s ^ 2) s:=by
  by_cases hs1 : 1 < s
  · convert! (dw hs1).add_const 1 using 1
    ext t
    change F sieveA t = (F sieveA t - 1) + 1
    ring
  · have heq : F sieveA =ᶠ[𝓝 s] (fun t=>sieveA / t):=by
      filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
      exact cC sieveA ht.1 ht.2.le
    have hd:=((hasDerivAt_const s sieveA).div (hasDerivAt_id s) (ne_of_gt hs)).congr_of_eventuallyEq heq
    convert! hd using 1
    rw [bv (by linarith)]
    simp only [id_eq,zero_mul,zero_sub,mul_one]
theorem iN : StrictAntiOn phiEven (Ioi 1):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro s hs
    exact (iP hs).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 1 < s at hs
    rw [(ga hs).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith)
      (sq_pos_of_pos (by linarith))) (jw _)
theorem kw : Antitone phiOdd:=by
  have cc : AntitoneOn phiOdd (Ici 3):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3) jW.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (gw hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 3 < s at hs
      rw [(gw hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (iO (by linarith)).le
  intro x y hxy
  by_cases hy : y ≤ 3
  · rw [bv hy,bv (le_trans hxy hy)]
  · by_cases hx : x ≤ 3
    · rw [bv hx,← bv (s:=3) le_rfl]
      exact cc (by simp) (le_of_not_ge hy) (le_of_not_ge hy)
    · exact cc (le_of_not_ge hx) (le_of_not_ge hy) hxy
end OAI.Erdos970.NumberTheoryLean.DerivativeWeights
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceWeightDomination ReferenceResidualErrors
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def primeError (c w t : ℝ) : ℝ:=Real.exp (-c*Real.sqrt (t*Real.log w))
theorem dY (c w t : ℝ) : 0 < primeError c w t:=Real.exp_pos _
theorem fF {c w t s : ℝ} (hc : 0 ≤ c) (hw : 1 < w) (hts : t ≤ s) :
    primeError c w s ≤ primeError c w t:=by
  apply Real.exp_le_exp.mpr
  have h:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hts (Real.log_pos hw).le)
  nlinarith
theorem jo {c C w t : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w) (ht : 2 ≤ t) :
    (C/t)*primeError c w t ≤ (C/2)*primeError c w 2:=by
  apply mul_le_mul (div_le_div_of_nonneg_left hC (by norm_num : (0:ℝ)<2) ht)
    (fF hc hw ht) (dY _ _ _).le (by positivity)
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
open ReferenceProductErrorBounds
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
open _root_.Filter
open scoped Topology
open ReferenceProductErrorBounds ExponentialMesh
open scoped Classical
theorem jU (c w : ℝ) :
    primeError c w 2=Real.exp (-(c*Real.sqrt 2)*Real.sqrt (Real.log w)):=by
  unfold primeError
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferencePruning
open scoped BigOperators
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail
open scoped Classical
noncomputable def survivorProduct (P : Fs ℕ) : ℝ:=∏ p ∈ P,(1-(p : ℝ)⁻¹)
end OAI.Erdos970.NumberTheoryLean.ReferencePruning
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
open _root_.Finset
open ReferencePruning ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.MertensStrong
open scoped Classical
theorem gO {p : ℕ} (hp : p.Prime) : 0 < 1-(p:ℝ)⁻¹:=by
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
theorem jd (P : Fs ℕ) (x : ℝ) :
    (P.filter (fun p : ℕ=>(p:ℝ)=x)).card ≤ 1:=by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have he:=(Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  exact_mod_cast he
end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open scoped Classical
theorem eT : Antitone zzG:=by
  have cc : AntitoneOn zzG (Ici 2):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2) bI.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (cB hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 2 < s at hs
      rw [(cB hs).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (iO (by linarith)).le) (sq_nonneg _)
  intro x y hxy
  by_cases hy : y ≤ 2
  · simp only [zzG,aZ sieveA hy,aZ sieveA (hxy.trans hy),sub_zero,le_refl]
  · by_cases hx : x ≤ 2
    · have hh:=cc (show (2:ℝ) ∈ Ici 2 by norm_num) (le_of_not_ge hy) (le_of_not_ge hy)
      simpa only [zzG,aZ sieveA hx,aZ sieveA (le_refl (2:ℝ)),sub_zero] using hh
    · exact cc (le_of_not_ge hx) (le_of_not_ge hy) hxy
theorem fU {s : ℝ} (hs : 0 < s) : 0 < upperDeficit s:=by
  by_cases hs1 : 1 ≤ s
  · exact (dj hs1).2
  · change 0 < F sieveA s-1
    rw [cC sieveA hs (by linarith)]
    have h : 1 < sieveA/s:=(one_lt_div hs).mpr (by linarith [fn])
    linarith
theorem eO : AntitoneOn upperDeficit (Ioi 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro s hs
    exact ((cN sieveA (ne_of_gt hs)).sub continuousAt_const).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact ((kh hs).sub_const 1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change deriv (fun t=>F sieveA t-1) s ≤ 0
    rw [((kh hs).sub_const 1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (jw s).le) (sq_nonneg _)
end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
open Set
open DerivativeWeights TransitionKernels
open scoped Classical
inductive Side | even | odd deriving DecidableEq
def Side.flip : Side->Side | .even=>.odd | .odd=>.even
noncomputable def aT : Side->ℝ->ℝ | .even=>phiEven | .odd=>phiOdd
def dk : Side->ℝ->Prop
  | .even,s => 198 / 100 ≤ s
  | .odd,s => 95 / 100 ≤ s
theorem lp {i : Side} {s : ℝ} (hs : dk i s) : 0 < s:=by
  cases i <;> dsimp [dk] at hs <;> linarith
theorem fT {i : Side} {s : ℝ} (hs : dk i s) : 0 < aT i s:=by
  cases i with
  | even => exact iO (by dsimp [dk] at hs; linarith)
  | odd => exact jw s
end OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
end
section
namespace OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
open Set
open DerivativeWeights WeightFutureIntegrals FinitePathGeometry
open scoped Classical
noncomputable def baseRatio : Side->ℝ | .even=>198 / 100 | .odd=>95 / 100
theorem iy (i : Side) : dk i (baseRatio i):=by cases i <;> exact le_rfl
theorem lM {i : Side} {s : ℝ} (hs : dk i s) : baseRatio i ≤ s:=by
  cases i <;> exact hs
theorem ku {i : Side} {s t : ℝ} (hs : dk i s) (ht : dk i t) (hst : s ≤ t) :
    aT i t ≤ aT i s:=by
  cases i with
  | even => 
    exact iN.antitoneOn
      (by change 1 < s; dsimp [dk] at hs; linarith)
      (by change 1 < t; dsimp [dk] at ht; linarith) hst
  | odd => exact kw hst
end OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualPrimeHigh ActualBoundaryDomain
open SourceNodeCoordinates ReferenceSourceDecomposition ReferenceResidualPointwise ReferenceProductErrorBounds
open ReferenceLocalResidual TwoStepDensityBounds
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail
open scoped Classical
theorem iI : ∃ W : ℝ,0 < W /\ ∀ i s,dk i s->aT i s ≤ W:=by
  let W:=max (aT .even (baseRatio .even)) (aT .odd (baseRatio .odd))
  refine ⟨W,(fT (iy .even)).trans_le (le_max_left _ _),?_⟩
  intro i s hs
  have h:=ku (iy i) hs (lM hs)
  cases i with
  | even => exact h.trans (le_max_left _ _)
  | odd => exact h.trans (le_max_right _ _)
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
end
section
namespace OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ActualPrimeHigh SourceNodeCoordinates
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
def cy : Side->ℝ->Prop
  | .even,r => 4 ≤ r
  | .odd,r => 2 ≤ r
end OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open Dickman DickmanFiniteDecay
open scoped Classical
noncomputable def zzD : Side->ℝ->ℝ
  | .even => f sieveA
  | .odd => F sieveA
end OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge ReferenceBenchmarkDecay
open scoped Classical
noncomputable def parentBenchmark : Side->ℝ->ℝ
  | .even,s => if s ≤ 2 then startingExtension sieveA s else f sieveA s
  | .odd,s => F sieveA s
def aw : Side->ℝ->Prop
  | .even,s => 1 < s
  | .odd,s => 0 < s
theorem dz {s : ℝ} (hs : s ≤ 4) :
    parentBenchmark .even s = startingExtension sieveA s:=by
  simp only [parentBenchmark]
  split_ifs with h
  · rfl
  · exact (startingExtension_eq_f sieveA (le_of_lt (lt_of_not_ge h)) hs).symm
theorem be {s : ℝ} (hs : 2 ≤ s) :
    parentBenchmark .even s = zzD .even s:=by
  simp only [parentBenchmark,zzD]
  split_ifs with h
  · exact startingExtension_eq_f sieveA hs (by linarith)
  · rfl
theorem hV (i : Side) {s : ℝ} (hs : aw i s) :
    HasDerivAt (fun t=>t*parentBenchmark i t) (zzD i.flip (s-1)) s:=by
  cases i with
  | even => 
    change 1 < s at hs
    by_cases hs2 : 2 < s
    · have heq : (fun t=>t*parentBenchmark .even t) =ᶠ[𝓝 s] (fun t=>t*f sieveA t):=by
        filter_upwards [Ioi_mem_nhds hs2] with t ht
        rw [be ht.le]
        rfl
      exact (dg sieveA hs2).congr_of_eventuallyEq heq
    · have jZ : s ≤ 2:=le_of_not_gt hs2
      have heq : (fun t=>t*parentBenchmark .even t) =ᶠ[𝓝 s] (fun t=>sieveA*Real.log (t-1)):=by
        filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
        rw [dz (by linarith [ht.2] : t ≤ 4)]
        unfold startingExtension
        field_simp [show t ≠ 0 by linarith [ht.1]]
      have hd:=((((hasDerivAt_id s).sub_const 1).log (by linarith : s-1 ≠ 0)).const_mul sieveA)
      have h:=hd.congr_of_eventuallyEq heq
      convert! h using 1
      change F sieveA (s-1) = _
      rw [cC sieveA (by linarith) (by linarith)]
      simp only [id_eq]
      ring
  | odd => 
    change 0 < s at hs
    by_cases hs2 : 2 < s
    · exact dU sieveA hs2
    · have jZ : s ≤ 2:=le_of_not_gt hs2
      have heq : (fun t=>t*parentBenchmark .odd t) =ᶠ[𝓝 s] (fun _=>sieveA):=by
        filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
        change t*F sieveA t=sieveA
        rw [cC sieveA ht.1 ht.2.le]
        field_simp [ne_of_gt ht.1]
      have hd:=(hasDerivAt_const s sieveA).congr_of_eventuallyEq heq
      convert! hd using 1
      change f sieveA (s-1)=0
      exact aZ sieveA (by linarith)
theorem iM (i : Side) {r b : ℝ} (hb : 0 < b)
    (hdomain : aw i (r/b)) :
    HasDerivAt (fun x=>(parentBenchmark i (r/x)-1)/x)
      (-(zzD i.flip (r/b-1)-1)/b^2) b:=by
  have hrb : 0 < r/b:=by cases i <;> simp only [aw] at hdomain <;> linarith
  have hr : 0 < r:=(div_pos_iff.mp hrb).resolve_right (by intro h; linarith [h.2]) |>.1
  have fI:=(hV i hdomain).sub (hasDerivAt_id (r/b))
  have fw:=fI.comp b ((hasDerivAt_const b r).div (hasDerivAt_id b) (ne_of_gt hb))
  have h:=fw.div_const r
  have heq : (fun x=>(parentBenchmark i (r/x)-1)/x) =ᶠ[𝓝 b]
      (fun x=>((r/x)*parentBenchmark i (r/x)-r/x)/r):=by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    change 0 < x at hx
    field_simp [ne_of_gt hr,ne_of_gt hx]
  have hh:=h.congr_of_eventuallyEq heq
  convert! hh using 1
  simp only [zero_mul,mul_one,zero_sub]
  field_simp
end OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
open _root_.MeasureTheory _root_.Set
open FinitePathGeometry LinearSieveFunctions BuchstabBridge ReferenceBenchmarkDecay
open ReferenceDifferentiation ReferenceAdmission
open scoped Classical
theorem jx (i : Side) {s t : ℝ} (hs : aw i s) (hst : s ≤ t) :
    aw i t:=by cases i <;> simp only [aw] at hs ⊢ <;> linarith
theorem cp (i : Side) {r b : ℝ} (hb : 0 < b)
    (hs : aw i (r/b)) : 0 < r:=by
  have hrb : 0 < r/b:=by cases i <;> simp only [aw] at hs <;> linarith
  exact ((div_pos_iff.mp hrb).resolve_right (by intro h; linarith [h.2])).1
theorem aU (i : Side) {r b x : ℝ} (hb : 2 ≤ b)
    (hs : aw i (r/b)) (hx : x ∈ Icc 2 b) : aw i (r/x):=by
  have hr:=cp i (by linarith : 0 < b) hs
  exact jx i hs (div_le_div_of_nonneg_left hr.le (by linarith [hx.1]) hx.2)
theorem eB (i : Side) {r x : ℝ} (hx : 0 < x)
    (hs : aw i (r/x)) :
    ContinuousAt (fun t=>(zzD i.flip (r/t-1)-1)/t^2) x:=by
  have ok : ContinuousAt (fun t : ℝ=>r/t-1) x:=
    (continuousAt_const.div continuousAt_id (ne_of_gt hx)).sub continuousAt_const
  have jI : ContinuousAt (fun t=>zzD i.flip (r/t-1)) x:=by
    cases i with
    | even => 
      have hF : ContinuousAt (F sieveA) (r/x-1):=
        cN sieveA (by change 1 < r/x at hs; linarith)
      exact hF.comp (f:=fun t=>r/t-1) ok
    | odd => exact (eW sieveA).continuousAt.comp ok
  exact (jI.sub continuousAt_const).div (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt hx))
theorem eZ (i : Side) {r b : ℝ} (hb : 2 ≤ b)
    (hs : aw i (r/b)) :
    IntervalIntegrable (fun x=>(zzD i.flip (r/x-1)-1)/x^2) volume 2 b:=by
  apply ContinuousOn.intervalIntegrable_of_Icc hb
  intro x hx
  exact (eB i (by linarith [hx.1])
    (aU i hb hs hx)).continuousWithinAt
theorem eN (i : Side) {r b : ℝ} (hb : 2 ≤ b)
    (hs : aw i (r/b)) :
    (parentBenchmark i (r/2)-1)/2-(parentBenchmark i (r/b)-1)/b-
      (∫ x in (2:ℝ)..b,(zzD i.flip (r/x-1)-1)/x^2)=0:=by
  have oW : ∀ x ∈ uIcc 2 b,
      HasDerivAt (fun t=>(parentBenchmark i (r/t)-1)/t)
        (-(zzD i.flip (r/x-1)-1)/x^2) x:=by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact iM i (by linarith [hx.1]) (aU i hb hs hx)
  have ii : IntervalIntegrable (fun x=>-(zzD i.flip (r/x-1)-1)/x^2) volume 2 b:=by
    convert! (eZ i hb hs).neg using 1
    funext x
    exact neg_div _ _
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt oW ii
  simp_rw [neg_div] at h
  rw [intervalIntegral.integral_neg] at h
  linarith
end OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open scoped Classical
theorem bj (s : ℝ) : |zzD .even s-1| = zzG s:=by
  have he : zzD .even s-1 = -zzG s:=by unfold zzD zzG; ring
  rw [he,abs_neg,abs_of_nonneg (fG s)]
theorem bs {s : ℝ} (hs : 0 < s) : |zzD .odd s-1| = upperDeficit s:=
  abs_of_pos (fU hs)
theorem dB (i : Side) {r u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hs : aw i (r/v)) :
    MonotoneOn (fun x=>|zzD i.flip (r/x-1)-1|) (Icc u v):=by
  have hv : 2 ≤ v:=hu.trans huv
  have hr:=cp i (by linarith : 0 < v) hs
  intro x hx y hy hxy
  have nf : r/y-1 ≤ r/x-1:=sub_le_sub_right
    (div_le_div_of_nonneg_left hr.le (by linarith [hx.1]) hxy) 1
  cases i with
  | even => 
    have hdx:=aU .even hv hs ⟨hu.trans hx.1,hx.2⟩
    have hdy:=aU .even hv hs ⟨hu.trans hy.1,hy.2⟩
    change 1 < r/x at hdx
    change 1 < r/y at hdy
    change |zzD .odd (r/x-1)-1| ≤ |zzD .odd (r/y-1)-1|
    rw [bs (by linarith),bs (by linarith)]
    exact eO (by change 0 < r/y-1; linarith) (by change 0 < r/x-1; linarith) nf
  | odd => 
    change |zzD .even (r/x-1)-1| ≤ |zzD .even (r/y-1)-1|
    rw [bj,bj]
    exact eT nf
theorem fL (i : Side) {r u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hs : aw i (r/v)) :
    (i=.even->MonotoneOn (fun x=>zzD i.flip (r/x-1)-1) (Icc u v)) /\
    (i=.odd->AntitoneOn (fun x=>zzD i.flip (r/x-1)-1) (Icc u v)):=by
  have hm:=dB i hu huv hs
  cases i with
  | even => 
    refine ⟨?_,by intro h; cases h⟩
    intro _ x hx y hy hxy
    have hp:=hm hx hy hxy
    have hxD:=aU .even (hu.trans huv) hs ⟨hu.trans hx.1,hx.2⟩
    have hyD:=aU .even (hu.trans huv) hs ⟨hu.trans hy.1,hy.2⟩
    change 1 < r/x at hxD
    change 1 < r/y at hyD
    change zzD .odd (r/x-1)-1 ≤ zzD .odd (r/y-1)-1
    change |zzD .odd (r/x-1)-1| ≤ |zzD .odd (r/y-1)-1| at hp
    rw [bs (by linarith),bs (by linarith)] at hp
    exact hp
  | odd => 
    constructor
    · intro h
      cases h
    intro _ x hx y hy hxy
    have hp:=hm hx hy hxy
    change |zzD .even (r/x-1)-1| ≤ |zzD .even (r/y-1)-1| at hp
    rw [bj,bj] at hp
    change f sieveA (r/y-1)-1 ≤ f sieveA (r/x-1)-1
    unfold zzG at hp
    linarith
end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open ReferenceDeviationMonotonicity
open scoped Classical
theorem eP {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    parentBenchmark .even s ≤ 0:=by
  rw [dz (by linarith)]
  unfold startingExtension
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos cd.le (Real.log_nonpos (by linarith) (by linarith))) (by linarith)
theorem jL {s : ℝ} (hs : 1 < s) : parentBenchmark .even s ≤ 1:=by
  by_cases hs2 : 2 ≤ s
  · rw [be hs2]
    have h:=fG s
    change 0 ≤ 1-f sieveA s at h
    change f sieveA s ≤ 1
    linarith
  · exact (eP hs (le_of_lt (lt_of_not_ge hs2))).trans (by norm_num)
theorem iw {s : ℝ} (hs : 1 < s) :
    |parentBenchmark .even s-1| = 1-parentBenchmark .even s:=by
  rw [abs_of_nonpos (sub_nonpos.mpr (jL hs))]
  ring
theorem gn (i : Side) {s : ℝ} (hs : aw i s) :
    aT i s = s*(|parentBenchmark i s-1|+|zzD i.flip (s-1)-1|):=by
  cases i with
  | even => 
    change 1 < s at hs
    change phiEven s = s*(|parentBenchmark .even s-1|+|zzD .odd (s-1)-1|)
    rw [iw hs,bs (by linarith)]
    by_cases hs2 : 2 ≤ s
    · rw [bT hs2,be hs2]
      rfl
    · have jZ : s ≤ 2:=le_of_lt (lt_of_not_ge hs2)
      rw [fB jZ,dz (by linarith)]
      unfold evenInitial startingExtension upperDeficit
      rw [cC sieveA (by linarith) (by linarith)]
      field_simp
      ring
  | odd => 
    change 0 < s at hs
    change phiOdd s = s*(|zzD .odd s-1|+|zzD .even (s-1)-1|)
    rw [bs hs,bj]
    by_cases hs1 : 1 ≤ s
    · exact ce hs1
    · rw [bv (by linarith)]
      unfold upperDeficit zzG
      rw [cC sieveA hs (by linarith),aZ sieveA (by linarith)]
      field_simp
      ring
theorem du {i : Side} {s : ℝ} (hs : dk i s) : aw i s:=by
  cases i <;> simp only [dk,aw] at hs ⊢ <;> linarith
theorem iJ {i : Side} {s : ℝ} (hs : dk i s) :
    |parentBenchmark i s-1|+|zzD i.flip (s-1)-1| ≤ 2*aT i s:=by
  have hd:=du hs
  have fD:=lp hs
  have he:=gn i hd
  have hs2 : (1/2:ℝ) ≤ s:=by cases i <;> simp only [dk] at hs <;> linarith
  have fg : 0 ≤ |parentBenchmark i s-1|+|zzD i.flip (s-1)-1|:=by positivity
  nlinarith
theorem fC (i : Side) {s : ℝ} (hs : aw i s) :
    |zzD i s-1| ≤ |parentBenchmark i s-1|:=by
  cases i with
  | odd => exact le_rfl
  | even => 
    change 1 < s at hs
    rw [bj,iw hs]
    by_cases hs2 : 2 ≤ s
    · rw [be hs2]
      exact le_rfl
    · have jZ:=le_of_lt (lt_of_not_ge hs2)
      have h:=eP hs jZ
      simp only [zzG,aZ sieveA jZ,sub_zero]
      linarith
theorem fQ (i : Side) {s t : ℝ} (hs : aw i s) (hst : s ≤ t) :
    |zzD i t-1| ≤ |zzD i s-1|:=by
  cases i with
  | even => rw [bj,bj]; exact eT hst
  | odd => 
    change 0 < s at hs
    rw [bs (hs.trans_le hst),bs hs]
    exact eO hs (hs.trans_le hst) hst
theorem cX (i : Side) {r b x : ℝ} (hb : 2 ≤ b)
    (hs : dk i (r/b)) (hx : x ∈ Set.Icc 2 b) :
    |parentBenchmark i (r/b)-1|+|zzD i (r/2)-1|+
      |zzD i.flip (r/x-1)-1| ≤ 4*aT i (r/b):=by
  have hd:=du hs
  have hr:=cp i (by linarith : 0 < b) hd
  have cK : r/b ≤ r/2:=div_le_div_of_nonneg_left hr.le (by norm_num) hb
  have ls:=(fQ i hd cK).trans (fC i hd)
  have eU:=dB i (u:=2) le_rfl hb hd
  have hnext:=eU hx (show b ∈ Set.Icc 2 b from ⟨hb,le_rfl⟩) hx.2
  have fg:=iJ hs
  have hn:=abs_nonneg (zzD i.flip (r/b-1)-1)
  linarith
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
open _root_.Set
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits DerivativeWeights
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination ReferenceDeviationMonotonicity
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem jO (i : Side) {r : ℝ} (hr : cy i r) :
    parentBenchmark i (r/2)=zzD i (r/2):=by
  cases i with
  | even => exact be (by change 4 ≤ r at hr; linarith)
  | odd => rfl
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceMertens ReferenceResidualErrors ReferenceIntervalCutoff
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
open _root_.Set _root_.MeasureTheory _root_.Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel
open scoped Classical
noncomputable def decay (c t : ℝ) : ℝ:=Real.exp (-c * Real.sqrt (Real.log t))
end OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open _root_.Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay
open scoped Classical
lemma bU {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t:=by
  rw [div_lt_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
lemma bm {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p:=by
  rw [lt_div_iff₀ (Real.log_pos hw),← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]
def PrimeInput7 : Prop:=∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))
theorem ik [h : Fact PrimeInput7] : PrimeInput7:=h.out
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open _root_.Filter Asymptotics _root_.Finset
open scoped Topology
open PrimeAbel PrimeErrorDecay
open scoped Classical
lemma reciprocal_le_decay {c x : ℝ} (hc : c ≤ 1) (hx : 0 < x) (fi : 1 ≤ Real.log x) :
    1 / x ≤ decay c x:=by
  have hs:=Real.sqrt_nonneg (Real.log x)
  have hs2:=Real.sq_sqrt (show 0 ≤ Real.log x by linarith)
  have kS : Real.sqrt (Real.log x) ≤ Real.log x:=by nlinarith
  have fk : -Real.log x ≤ -c * Real.sqrt (Real.log x):=by nlinarith
  calc
    1 / x = Real.exp (-Real.log x):=by rw [Real.exp_neg,Real.exp_log hx,one_div]
    _ ≤ decay c x:=Real.exp_le_exp.mpr fk
noncomputable def primeProduct (x : ℝ) : ℝ:=
  ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1 - (1:ℝ) / p)
def ProductInput7 : Prop:=∃ c C x₀ : ℝ,0 < c /\ 0 < C /\ 2 ≤ x₀ /\
    ∀ x : ℝ,x₀ ≤ x->
      |primeProduct x / (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
        C * Real.exp (-c * Real.sqrt (Real.log x))
theorem prime_product_strong [h : Fact ProductInput7] : ProductInput7:=h.out
end OAI.Erdos970.ErdosPrimeInputs.MertensStrong
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
open _root_.Finset
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay HarmonicPrimeMeasure
open scoped Classical
noncomputable def primesBetween (a b : ℝ) : Fs ℕ:=
  (Nat.primesLE ⌊b⌋₊).filter (fun p=>a < (p : ℝ))
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
open _root_.Finset
open ReferencePruning ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.MertensStrong
open scoped Classical
noncomputable def availablePrimes (a x : ℝ) (closed : Bool) : Fs ℕ:=
  (primesBetween a x).filter (fun p=>closed=true \/ (p:ℝ)<x)
noncomputable def availableProduct (a x : ℝ) (closed : Bool) : ℝ:=
  survivorProduct (availablePrimes a x closed)
@[simp] theorem availablePrimes_closed (a x : ℝ) : availablePrimes a x true=primesBetween a x:=by
  simp [availablePrimes]
theorem dn (x : ℝ) : primeProduct x=survivorProduct (Nat.primesLE ⌊x⌋₊):=by
  have he : (Ioc 0 ⌊x⌋₊).filter Nat.Prime=Nat.primesLE ⌊x⌋₊:=by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hpx⟩,hp⟩
      exact ⟨hpx,hp⟩
    · rintro ⟨hpx,hp⟩
      exact ⟨⟨hp.pos,hpx⟩,hp⟩
  unfold primeProduct survivorProduct
  rw [he]
  simp only [one_div]
theorem dA (x : ℝ) : 0 < primeProduct x:=by
  rw [dn]
  exact Finset.prod_pos (fun p hp=>gO (Nat.mem_primesLE.mp hp).2)
theorem ej (a x : ℝ) (closed : Bool) : 0 < availableProduct a x closed:=by
  unfold availableProduct survivorProduct
  apply Finset.prod_pos
  intro p hp
  exact gO (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
theorem hI {a x : ℝ} (ha : 0 ≤ a) :
    primesBetween a x=Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊a⌋₊:=by
  ext p
  simp only [primesBetween,Finset.mem_filter,Finset.mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpx,hp⟩,hap⟩
    refine ⟨⟨hpx,hp⟩,?_⟩
    intro hpa
    have h : (p:ℝ) ≤ a:=(Nat.le_floor_iff ha).mp hpa.1
    linarith
  · rintro ⟨⟨hpx,hp⟩,gD⟩
    refine ⟨⟨hpx,hp⟩,?_⟩
    by_contra hn
    exact gD ⟨(Nat.le_floor_iff ha).mpr (le_of_not_gt hn),hp⟩
theorem je {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    availableProduct a x true=primeProduct x/primeProduct a:=by
  have ax : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊x⌋₊:=by
    intro p hp
    obtain ⟨hpa,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpa.trans (Nat.floor_mono hax),hp⟩
  apply (eq_div_iff (ne_of_gt (dA a))).mpr
  rw [availableProduct,availablePrimes_closed,hI ha,
    dn,dn]
  exact Finset.prod_sdiff ax
theorem gR {a x : ℝ} (hx : 0 ≤ x) :
    availableProduct a x true = availableProduct a x false \/
    availableProduct a x true = availableProduct a x false*(1-x⁻¹):=by
  let P:=primesBetween a x
  have hpx : ∀ p ∈ P,(p:ℝ) ≤ x:=by
    intro p hp
    exact (Nat.le_floor_iff hx).mp (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
  have on : P.filter (fun p : ℕ=>¬(p:ℝ)<x)=P.filter (fun p : ℕ=>(p:ℝ)=x):=by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hn⟩
      exact ⟨hp,le_antisymm (hpx p hp) (le_of_not_gt hn)⟩
    · rintro ⟨hp,he⟩
      exact ⟨hp,by rw [he]; exact lt_irrefl _⟩
  have bO:=Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ=>(p:ℝ)<x) (fun p=>1-(p:ℝ)⁻¹)
  rw [on] at bO
  have hbd : (∏ p ∈ P.filter (fun p : ℕ=>(p:ℝ)=x),(1-(p:ℝ)⁻¹)) =
      (1-x⁻¹)^(P.filter (fun p : ℕ=>(p:ℝ)=x)).card:=by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hbd] at bO
  have oD : availableProduct a x false=survivorProduct (P.filter (fun p : ℕ=>(p:ℝ)<x)):=by
    simp only [availableProduct,availablePrimes,Bool.false_eq_true,false_or,P]
  have jg : availableProduct a x true=survivorProduct P:=by
    simp only [availableProduct,availablePrimes_closed,P]
  have mZ:=jd P x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp mZ with di | nu
  · left
    rw [di,pow_zero,mul_one] at bO
    exact jg.trans (bO.symm.trans oD.symm)
  · right
    rw [nu,pow_one] at bO
    rw [jg,oD]
    exact bO.symm
theorem gQ {a x : ℝ} (hx : 2 ≤ x) :
    |availableProduct a x false/availableProduct a x true-1| ≤ 2/x:=by
  have hc:=ej a x true
  have ho:=ej a x false
  rcases gR (a:=a) (by linarith : 0 ≤ x) with he | he
  · rw [he,div_self (ne_of_gt ho),sub_self,abs_zero]
    positivity
  · have hx0 : 0 < x:=by linarith
    have hx1 : x⁻¹ ≤ 1/2:=by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hx
    have oU : 0 < 1-x⁻¹:=by linarith
    have cK : availableProduct a x false/availableProduct a x true-1=x⁻¹/(1-x⁻¹):=by
      rw [he,div_mul_eq_div_div,div_self (ne_of_gt ho)]
      rw [div_sub_one (ne_of_gt oU)]
      congr 1
      ring
    rw [cK,abs_of_nonneg (div_nonneg (inv_nonneg.mpr hx0.le) oU.le)]
    apply (div_le_iff₀ oU).mpr
    have kS : 0 ≤ x⁻¹:=inv_nonneg.mpr hx0.le
    rw [div_eq_mul_inv]
    nlinarith
end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
open _root_.MeasureTheory _root_.Set _root_.Finset
open FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open ReferenceDeviationMonotonicity ReferenceWeightDomination ActualPrimeQuadrature
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem fV : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ u v b r : ℝ,2 ≤ u->u ≤ v->v ≤ b->∀ i : Side,
      dk i (r/b)->∀ J : Set ℝ,J.OrdConnected->J ⊆ Icc u v->
        |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊,if zzA w p ∈ J then
          (p:ℝ)⁻¹*(zzD i.flip (r/zzA w p-1)-1)/zzA w p else 0)-
          ∫ x in J,(zzD i.flip (r/x-1)-1)/x^2| ≤
          (C*aT i (r/b)/u)*Real.exp (-c*Real.sqrt (u*Real.log w)):=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=eY aJ.out
  refine ⟨c,4*C,w₀,hc,by positivity,hw₀,?_⟩
  intro w hw u v b r hu huv hvb i hs J hJ ax
  have hb : 2 ≤ b:=hu.trans (huv.trans hvb)
  have lB:=du hs
  have pl : aw i (r/v):=aU i hb lB ⟨hu.trans huv,hvb⟩
  let g : ℝ->ℝ:=fun x=>zzD i.flip (r/x-1)-1
  have eU : MonotoneOn g (Icc u v) \/ AntitoneOn g (Icc u v):=by
    have hm:=fL i hu huv pl
    cases i with
    | even => exact Or.inl (hm.1 rfl)
    | odd => exact Or.inr (hm.2 rfl)
  have aV : ∀ x ∈ Icc u v,|g x| ≤ 4*aT i (r/b):=by
    intro x hx
    have hh:=cX i hb hs ⟨hu.trans hx.1,hx.2.trans hvb⟩
    have hp:=abs_nonneg (parentBenchmark i (r/b)-1)
    have hbnd:=abs_nonneg (zzD i (r/2)-1)
    dsimp only [g]
    linarith
  have hq:=h w hw u v hu huv (4*aT i (r/b)) (by have hp:=fT hs; positivity)
    g eU aV J hJ ax
  calc
    _ ≤ (C*(4*aT i (r/b))/u)*Real.exp (-c*Real.sqrt (u*Real.log w)):=hq
    _ = _:=by ring
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
open FinitePathGeometry ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def childRatio (w r : ℝ) (p : ℕ) : ℝ:=r / zzA w p - 1
noncomputable def capGuard (closed : Bool) (cap x : ℝ) : Prop:=
  if closed then x ≤ cap else x < cap
end OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeHistories
open FinitePathGeometry PrimeTiltGeometry PrimeTiltPrefixes
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
structure Node where
  side : Side
  ratio : ℝ
  gap : ℝ
  cutoff : ℝ
  closed : Bool
end OAI.Erdos970.NumberTheoryLean.PrimeHistories
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
noncomputable def highInterval (b : ℝ) (closed : Bool) : Set ℝ:=
  {x | 2<x /\ capGuard closed b x}
theorem fM (b : ℝ) (closed : Bool) : (highInterval b closed).OrdConnected:=by
  cases closed
  · exact ordConnected_Ioo
  · exact ordConnected_Ioc
theorem jn (b : ℝ) (closed : Bool) : highInterval b closed ⊆ Icc 2 b:=by
  intro x hx
  refine ⟨hx.1.le,?_⟩
  cases closed
  · exact hx.2.le
  · exact hx.2
theorem iE {b : ℝ} (hb : 2 ≤ b) (closed : Bool) (F : ℝ->ℝ) :
    (∫ x in highInterval b closed,F x)=∫ x in (2:ℝ)..b,F x:=by
  cases closed
  · change (∫ x in Ioo 2 b,F x)=_
    rw [← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hb]
  · exact (intervalIntegral.integral_of_le hb).symm
end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
open _root_.Set _root_.Finset
open FinitePathGeometry PrimeTiltGeometry PrimeTiltPrefixes PrimeHistories
open PrimeRatioBins NormalizedPrimeBins PrimeKilledChain
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
def cO (z : Node) : Prop:=z.cutoff = z.gap/z.ratio
end OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem dy {z : Node} (hs : dk z.side z.ratio) (hz : cO z)
    (hb : 0 < z.cutoff) : z.ratio=z.gap/z.cutoff:=by
  have he:=(eq_div_iff (ne_of_gt (lp hs))).mp hz
  apply (eq_div_iff (ne_of_gt hb)).mpr
  nlinarith
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
open _root_.Filter Asymptotics
open scoped Topology
open ReferenceProductsBasics ErdosPrimeInputs.MertensStrong
open scoped Classical
noncomputable def normalization (w : ℝ) : ℝ:=
  Real.exp (-Real.eulerMascheroniConstant)/(Real.log w*primeProduct w)
noncomputable def referenceProduct (w b : ℝ) (closed : Bool) : ℝ:=
  availableProduct w (w^b) closed
theorem dT {w : ℝ} (hw : 1 < w) : 0 < normalization w:=
  div_pos (Real.exp_pos _) (mul_pos (Real.log_pos hw) (dA w))
theorem gh {w b : ℝ} (hw : 1 < w) (hb : 1 ≤ b) :
    referenceProduct w b true/(normalization w/b)=
      primeProduct (w^b)/(Real.exp (-Real.eulerMascheroniConstant)/Real.log (w^b)):=by
  have hw0 : 0 < w:=by linarith
  have hb0 : 0 < b:=by linarith
  have hwb : w ≤ w^b:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw.le hb
  rw [referenceProduct,je hw0.le hwb,normalization,Real.log_rpow hw0]
  field_simp [ne_of_gt (dA w),ne_of_gt (Real.log_pos hw),ne_of_gt hb0]
theorem et {c₁ c₂ t : ℝ} (hc : c₂ ≤ c₁) :
    Real.exp (-c₁*Real.sqrt t) ≤ Real.exp (-c₂*Real.sqrt t):=
  Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg t])
end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
open _root_.Filter Asymptotics
open scoped Topology
open ReferenceProductsBasics ErdosPrimeInputs.MertensStrong
open scoped Classical
variable [bO : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem ew : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ b : ℝ,2 ≤ b->∀ closed : Bool,
      |referenceProduct w b closed/(normalization w/b)-1| ≤
        C*Real.exp (-c*Real.sqrt (b*Real.log w)):=by
  obtain ⟨c,C,x₀,hc,hC,hx₀,bO⟩:=prime_product_strong
  let c':=min c 1
  let W:=max x₀ (Real.exp 1)
  have hc' : 0 < c':=lt_min hc zero_lt_one
  refine ⟨c',3*C+2,W,hc',by positivity,
    (by have hh:=le_max_left x₀ (Real.exp 1); dsimp [W]; linarith),?_⟩
  intro w hw b hb closed
  have hwX : x₀ ≤ w:=(le_max_left _ _).trans hw
  have hwE : Real.exp 1 ≤ w:=(le_max_right _ _).trans hw
  have hw1 : 1 < w:=by linarith [hx₀.trans hwX]
  have hw0 : 0 < w:=by linarith
  have hb1 : 1 ≤ b:=by linarith
  have hb0 : 0 < b:=by linarith
  have hxw : w ≤ w^b:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw1.le hb1
  have hx2 : 2 ≤ w^b:=(hx₀.trans hwX).trans hxw
  have hx0 : 0 < w^b:=Real.rpow_pos_of_pos hw0 b
  have fi : 1 ≤ Real.log (w^b):=by
    have hh:=Real.log_le_log (Real.exp_pos 1) (hwE.trans hxw)
    simpa only [Real.log_exp] using hh
  let E:=Real.exp (-c'*Real.sqrt (b*Real.log w))
  have pK : 0 < E:=Real.exp_pos _
  have hE1 : E ≤ 1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _))
  have jg : |referenceProduct w b true/(normalization w/b)-1| ≤ C*E:=by
    rw [gh hw1 hb1]
    have h:=bO (w^b) (hwX.trans hxw)
    have hm:=et (t:=Real.log (w^b)) (min_le_left c 1)
    rw [Real.log_rpow hw0] at h hm ⊢
    exact h.trans (mul_le_mul_of_nonneg_left hm hC.le)
  cases closed with
  | true => exact jg.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 3*C+2) pK.le)
  | false => 
    let D:=normalization w/b
    let q:=referenceProduct w b true/D
    let k:=referenceProduct w b false/referenceProduct w b true
    have hD : 0 < D:=div_pos (dT hw1) hb0
    have hP : 0 < referenceProduct w b true:=ej _ _ _
    have hq0 : 0 < q:=div_pos hP hD
    have hq : q ≤ C+1:=by
      have hh:=(abs_le.mp jg).2
      have hh':=mul_le_mul_of_nonneg_left hE1 hC.le
      dsimp only [q,D]
      linarith
    have hk : |k-1| ≤ 2/(w^b):=gQ hx2
    have pt : 1/(w^b) ≤ E:=by
      have h:=ErdosPrimeInputs.MertensStrong.reciprocal_le_decay (min_le_right c 1) hx0 fi
      simpa only [E,ErdosPrimeInputs.PrimeErrorDecay.decay,Real.log_rpow hw0] using h
    have heq : referenceProduct w b false/D=k*q:=by
      dsimp only [k,q]
      field_simp
    change |referenceProduct w b false/D-1| ≤ (3*C+2)*E
    rw [heq]
    calc
      _ = |(k-1)*q+(q-1)|:=by congr 1; ring
      _ ≤ |(k-1)*q|+|q-1|:=abs_add_le _ _
      _ = |k-1| *q+|q-1|:=by rw [abs_mul,abs_of_pos hq0]
      _ ≤ (2/(w^b))*(C+1)+C*E:=
        add_le_add (mul_le_mul hk hq hq0.le (by positivity)) jg
      _ ≤ 2*E*(C+1)+C*E:=by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ C+1)
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left pt (by norm_num : (0:ℝ) ≤ 2)
      _ = _:=by ring
end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
open _root_.Finset
open FinitePathGeometry PrimeTiltGeometry ReferenceAdmission ReferencePruning ReferenceProductsBasics
open ReferenceMertens ReferenceCutoffRecurrence
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open scoped Classical
noncomputable def sourcePrimes (w b : ℝ) (closed : Bool) : Fs ℕ:=availablePrimes w (w^b) closed
noncomputable def highPrimes (w b : ℝ) (closed : Bool) : Fs ℕ:=
  (sourcePrimes w b closed).filter (fun p=>w^(2:ℝ)<(p:ℝ))
theorem aS {a x : ℝ} (hx : 0 ≤ x) (closed : Bool) (p : ℕ) :
    p ∈ availablePrimes a x closed ↔ p.Prime /\ a<(p:ℝ) /\ (if closed then (p:ℝ) ≤ x else (p:ℝ)<x):=by
  simp only [availablePrimes,primesBetween,Finset.mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hx]
  cases closed
  · simp only [Bool.false_eq_true,false_or,ite_false]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,ha⟩,hx⟩
      exact ⟨hp,ha,hx⟩
    · rintro ⟨hp,ha,hx⟩
      exact ⟨⟨⟨hx.le,hp⟩,ha⟩,hx⟩
  · simp only [true_or,ite_true,and_true]
    tauto
theorem av {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ sourcePrimes w b closed ↔ p.Prime /\ 1<zzA w p /\ capGuard closed b (zzA w p):=by
  rw [sourcePrimes,aS (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ):=by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · exact (bm hw hp0).mpr (by simpa only [Real.rpow_one] using hlo)
    · cases closed with
      | false => exact (bU hw hp0).mpr hhi
      | true => exact (aX hw hp0).mpr hhi
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ):=by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · simpa only [Real.rpow_one] using (bm hw hp0).mp hlo
    · cases closed with
      | false => exact (bU hw hp0).mp hhi
      | true => exact (aX hw hp0).mp hhi
theorem fb {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ highPrimes w b closed ↔ p.Prime /\ 2<zzA w p /\ capGuard closed b (zzA w p):=by
  rw [highPrimes,Finset.mem_filter,av hw]
  constructor
  · rintro ⟨⟨hp,_hlo,iF⟩,hhi⟩
    exact ⟨hp,(bm hw (by exact_mod_cast hp.pos)).mpr hhi,iF⟩
  · rintro ⟨hp,hhi,iF⟩
    exact ⟨⟨hp,by linarith,iF⟩,(bm hw (by exact_mod_cast hp.pos)).mp hhi⟩
end OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def boundaryProductError (w : ℝ) (z : Node) : ℝ:=
  (referenceProduct w 2 true-normalization w/2)*(zzD z.side (z.gap/2)-1)
noncomputable def parentProductError (w : ℝ) (z : Node) : ℝ:=
  (referenceProduct w z.cutoff z.closed-normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)
noncomputable def primeProductError (w : ℝ) (z : Node) : ℝ:=
  ∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
    (referenceProduct w (zzA w p) false-normalization w/zzA w p)*
    (zzD z.side.flip (childRatio w z.gap p)-1)
noncomputable def quadratureError (w : ℝ) (z : Node) : ℝ:=
  (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
    (zzD z.side.flip (childRatio w z.gap p)-1)/zzA w p)-
  ∫ x in highInterval z.cutoff z.closed,(zzD z.side.flip (z.gap/x-1)-1)/x^2
theorem is (w : ℝ) {z : Node} (hs : dk z.side z.ratio) (hz : cO z)
    (hb : 2 ≤ z.cutoff) (kY : cy z.side z.gap) :
    (normalization w/2)*(zzD z.side (z.gap/2)-1)-
      (normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)-
      normalization w*(∫ x in highInterval z.cutoff z.closed,(zzD z.side.flip (z.gap/x-1)-1)/x^2)=0:=by
  have hr:=dy hs hz (by linarith)
  have hd : aw z.side (z.gap/z.cutoff):=by rw [← hr]; exact du hs
  have hc:=eN z.side hb hd
  rw [jO z.side kY,← hr] at hc
  rw [iE hb]
  have hm:=congrArg (fun t : ℝ=>normalization w*t) hc
  convert! hm using 1 <;> ring
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceWeightDomination ReferenceResidualErrors
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem fN {c C w : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w)
    (hP : ∀ t : ℝ,2 ≤ t->∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/t)*primeError c w t)
    {z : Node} (hs : dk z.side z.ratio) (hz : cO z) (hb : 2 ≤ z.cutoff) :
    |boundaryProductError w z| ≤ 2*C*aT z.side z.ratio*primeError c w 2 /\
    |parentProductError w z| ≤ 2*C*aT z.side z.ratio*primeError c w 2 /\
    |primeProductError w z| ≤ (2*C*aT z.side z.ratio*primeError c w 2)*
      (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹):=by
  have hφ:=fT hs
  have hE:=dY c w 2
  have hr:=dy hs hz (by linarith)
  have hs' : dk z.side (z.gap/z.cutoff):=by rwa [← hr]
  have hD:=cX z.side hb hs' ⟨hb,le_rfl⟩
  rw [← hr] at hD
  have lB : |parentBenchmark z.side z.ratio-1| ≤ 4*aT z.side z.ratio:=by
    linarith [abs_nonneg (zzD z.side (z.gap/2)-1),abs_nonneg (zzD z.side.flip (z.ratio-1)-1)]
  have ls : |zzD z.side (z.gap/2)-1| ≤ 4*aT z.side z.ratio:=by
    linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (zzD z.side.flip (z.ratio-1)-1)]
  have gb : ∀ t : ℝ,2 ≤ t->∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/2)*primeError c w 2:=by
    intro t ht closed
    exact (hP t ht closed).trans (jo hc hC hw ht)
  constructor
  · unfold boundaryProductError
    rw [abs_mul]
    have h:=mul_le_mul (gb 2 le_rfl true) ls (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  constructor
  · unfold parentProductError
    rw [abs_mul]
    have h:=mul_le_mul (gb z.cutoff hb z.closed) lB (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  · unfold primeProductError
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_hprime,hxp,iF⟩:=(fb hw z.cutoff z.closed p).mp hp
    have hxb : zzA w p ≤ z.cutoff:=by
      cases hcl : z.closed with
      | false => have h : zzA w p < z.cutoff:=by simpa [capGuard,hcl] using iF
                 exact h.le
      | true => simpa [capGuard,hcl] using iF
    have oq:=cX z.side hb hs' ⟨hxp.le,hxb⟩
    rw [← hr] at oq
    have jI : |zzD z.side.flip (childRatio w z.gap p)-1| ≤ 4*aT z.side z.ratio:=by
      unfold childRatio
      linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (zzD z.side (z.gap/2)-1)]
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
    have kb:=mul_le_mul_of_nonneg_left (gb (zzA w p) hxp.le false)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
    have h:=mul_le_mul kb jI (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeTiltGeometry ReferenceAdmission ReferencePruning
open ReferenceSourcePrimeSets ReferenceEulerRecurrence ReferenceMertens ReferenceDifferentiation
open ReferenceBenchmarkDecay ReferenceCancellation BoundaryAnomaly
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def sourceResidual (w : ℝ) (z : Node) : ℝ:=
  referenceProduct w 2 true*(zzD z.side (z.gap/2)-1)-
    referenceProduct w z.cutoff z.closed*(parentBenchmark z.side z.ratio-1)-
    ∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (zzA w p) false*
      (zzD z.side.flip (childRatio w z.gap p)-1)
end OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem gM (w : ℝ) {z : Node} (hs : dk z.side z.ratio) (hz : cO z)
    (hb : 2 ≤ z.cutoff) (kY : cy z.side z.gap) :
    sourceResidual w z=boundaryProductError w z-parentProductError w z-primeProductError w z-
      normalization w*quadratureError w z:=by
  have hc:=is w hs hz hb kY
  have hp : (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (zzA w p) false*
        (zzD z.side.flip (childRatio w z.gap p)-1))=
      primeProductError w z+normalization w*(∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
        (zzD z.side.flip (childRatio w z.gap p)-1)/zzA w p):=by
    rw [primeProductError,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  unfold sourceResidual boundaryProductError parentProductError quadratureError
  rw [hp]
  nlinarith
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceResidualQuadrature ReferenceHighIntervals
open scoped Classical
theorem iA (w : ℝ) {z : Node} (hs : dk z.side z.ratio) (hz : cO z)
    (hb : 2 ≤ z.cutoff) (kY : cy z.side z.gap) :
    |sourceResidual w z| ≤ |boundaryProductError w z|+|parentProductError w z|+
      |primeProductError w z|+|normalization w*quadratureError w z|:=by
  rw [gM w hs hz hb kY]
  have h1:=abs_sub (boundaryProductError w z-parentProductError w z-primeProductError w z)
    (normalization w*quadratureError w z)
  have h2:=abs_sub (boundaryProductError w z-parentProductError w z) (primeProductError w z)
  have h3:=abs_sub (boundaryProductError w z) (parentProductError w z)
  linarith
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
open _root_.Filter
open scoped Topology
open ReferenceProductsBasics ReferenceMertens
open scoped Classical
variable [bO : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem df : ∀ᶠ w : ℝ in atTop,1/2 ≤ normalization w /\ normalization w ≤ 2:=by
  obtain ⟨c,C,W,hc,hC,hW,he⟩:=ErdosPrimeInputs.MertensStrong.prime_product_strong
  have ht:=(Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc)).const_mul C
  have kS:=ht.eventually (Iio_mem_nhds (show C * 0 < 1/2 by simp))
  filter_upwards [kS,eventually_ge_atTop W] with w hw hW'
  simp only [Function.comp_apply] at hw
  have h:=he w hW'
  let q:=ErdosPrimeInputs.MertensStrong.primeProduct w / (Real.exp (-Real.eulerMascheroniConstant)/Real.log w)
  have hq : |q-1| < 1/2:=h.trans_lt (by simpa only [neg_mul] using hw)
  have hlims:=abs_lt.mp hq
  have fD : 0 < q:=by linarith
  have hn : normalization w = 1/q:=by unfold normalization q; field_simp
  rw [hn]
  exact ⟨(le_div_iff₀ fD).mpr (by linarith),(div_le_iff₀ fD).mpr (by linarith)⟩
theorem fY : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->1/2 ≤ normalization w /\ normalization w ≤ 2 /\
      ∀ b : ℝ,2 ≤ b->∀ closed : Bool,
        |referenceProduct w b closed-normalization w/b| ≤
          (C/b)*Real.exp (-c*Real.sqrt (b*Real.log w)):=by
  obtain ⟨c,C,wM,hc,hC,hwM,h⟩:=ew
  obtain ⟨wN,hwN⟩:=eventually_atTop.mp df
  refine ⟨c,2*C,max wM wN,hc,by positivity,hwM.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hwm : wM ≤ w:=(le_max_left _ _).trans hw
  have hwn:=hwN w ((le_max_right _ _).trans hw)
  refine ⟨hwn.1,hwn.2,?_⟩
  intro b hb closed
  have hw1 : 1 < w:=hwM.trans_le hwm
  have hb0 : 0 < b:=by linarith
  have hD : 0 < normalization w/b:=div_pos (dT hw1) hb0
  have hh:=h w hwm b hb closed
  rw [div_sub_one (ne_of_gt hD),abs_div,abs_of_pos hD] at hh
  have hm:=(div_le_iff₀ hD).mp hh
  calc
    _ ≤ (C*Real.exp (-c*Real.sqrt (b*Real.log w)))*(normalization w/b):=hm
    _ ≤ (C*Real.exp (-c*Real.sqrt (b*Real.log w)))*(2/b):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwn.2 hb0.le) (by positivity)
    _ = _:=by ring
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
theorem iT {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) :
    highPrimes w b closed=(Nat.primesLE ⌊w^b⌋₊).filter (fun p=>zzA w p ∈ highInterval b closed):=by
  ext p
  rw [fb hw,Finset.mem_filter]
  constructor
  · rintro ⟨hp,hlo,iF⟩
    have hup : zzA w p ≤ b:=by
      cases closed
      · exact iF.le
      · exact iF
    have hpx:=(aX hw (by exact_mod_cast hp.pos)).mp hup
    have oS:=(Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le).mpr hpx
    exact ⟨Nat.mem_primesLE.mpr ⟨oS,hp⟩,hlo,iF⟩
  · rintro ⟨hp,hlo,iF⟩
    exact ⟨(Nat.mem_primesLE.mp hp).2,hlo,iF⟩
theorem jt {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (F : ℕ->ℝ) :
    (∑ p ∈ highPrimes w b closed,F p)=
      ∑ p ∈ Nat.primesLE ⌊w^b⌋₊,if zzA w p ∈ highInterval b closed then F p else 0:=by
  rw [iT hw,Finset.sum_filter]
theorem gx {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) :
    (∑ p ∈ highPrimes w b closed,(p:ℝ)⁻¹)=harmonicMass w false closed 2 b:=by
  rw [jt hw,harmonicMass]
  apply Finset.sum_congr rfl
  intro p _hp
  simp only [highInterval,capGuard,intervalGuard,Bool.false_eq_true,ite_false,Set.mem_ofPred_eq]
  split_ifs <;> rfl
end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem iU : ∃ C w₀ : ℝ,0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ b : ℝ,2 ≤ b->∀ closed : Bool,
      (∑ p ∈ highPrimes w b closed,(p:ℝ)⁻¹) ≤ C*(1+Real.log b):=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=ik
  refine ⟨C+1,w₀,by positivity,hw₀,?_⟩
  intro w hw b hb closed
  have hw1 : 1 < w:=hw₀.trans_le hw
  rw [gx hw1]
  have hh:=h w hw 2 b (by norm_num) hb false closed
  have he : Real.exp (-c*Real.sqrt (2*Real.log w)) ≤ 1:=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
  have hu:=(abs_le.mp hh).2
  have fi : 0 ≤ Real.log b:=Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2:ℝ):=Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left he hC.le]
end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceResidualErrors ReferenceProductErrorBounds ReferenceHighIntervals
open ReferenceWeightedQuadrature
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem gV : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ z : Node,dk z.side z.ratio->cO z->2 ≤ z.cutoff->
      |quadratureError w z| ≤ (C*aT z.side z.ratio/2)*primeError c w 2:=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩:=fV
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz hb
  have hw1 : 1 < w:=hw₀.trans_le hw
  have hr:=dy hs hz (by linarith)
  have hs' : dk z.side (z.gap/z.cutoff):=by rwa [← hr]
  have hh:=h w hw 2 z.cutoff z.cutoff z.gap le_rfl hb le_rfl z.side hs'
    (highInterval z.cutoff z.closed) (fM _ _) (jn _ _)
  rw [← hr] at hh
  unfold quadratureError
  rw [jt hw1]
  simpa only [childRatio,primeError] using hh
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceResidualQuadrature ReferenceHighIntervals
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [bO : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem go : ∃ c C w₀ : ℝ,0 < c /\ 0 < C /\ 1 < w₀ /\
    ∀ w : ℝ,w₀ ≤ w->∀ z : Node,dk z.side z.ratio->cO z->2 ≤ z.cutoff->
      cy z.side z.gap->
      |sourceResidual w z| ≤ C*aT z.side z.ratio*(1+Real.log z.cutoff)*primeError c w 2:=by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩:=fY
  obtain ⟨cQ,CQ,wQ,hcQ,hCQ,hwQ,hQ⟩:=gV
  obtain ⟨CH,wH,hCH,_hwH,hH⟩:=iU
  let c:=min cP cQ
  let C:=4*CP+2*CP*CH+CQ
  have hc : 0 < c:=lt_min hcP hcQ
  refine ⟨c,C,max wP (max wQ wH),hc,by dsimp [C]; positivity,
    hwP.trans_le (le_max_left _ _),?_⟩
  intro w hw z hs hz hb kY
  have hwp : wP ≤ w:=(le_max_left _ _).trans hw
  have hwq : wQ ≤ w:=((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwh : wH ≤ w:=((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w:=hwP.trans_le hwp
  obtain ⟨_hNlo,hNhi,jb⟩:=hP w hwp
  have hP' : ∀ t : ℝ,2 ≤ t->∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (CP/t)*primeError c w t:=by
    intro t ht closed
    have he:=et (t:=t*Real.log w) (min_le_left cP cQ)
    exact (jb t ht closed).trans (mul_le_mul_of_nonneg_left he (div_nonneg hCP.le (by linarith)))
  obtain ⟨hB,hPar,mL⟩:=fN hc.le hCP.le hw1 hP' hs hz hb
  have hφ:=fT hs
  have hQ' : |quadratureError w z| ≤ (CQ*aT z.side z.ratio/2)*primeError c w 2:=by
    have he:=et (t:=2*Real.log w) (min_le_right cP cQ)
    exact (hQ w hwq z hs hz hb).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hN : |normalization w| ≤ 2:=by rw [abs_of_pos (dT hw1)]; exact hNhi
  have hNQ : |normalization w*quadratureError w z| ≤ CQ*aT z.side z.ratio*primeError c w 2:=by
    rw [abs_mul]
    have hh:=mul_le_mul hN hQ' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    convert! hh using 1
    ring
  have ke:=hH w hwh z.cutoff hb z.closed
  have hE:=dY c w 2
  have mL' : |primeProductError w z| ≤
      (2*CP*aT z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)):=
    mL.trans (mul_le_mul_of_nonneg_left ke (by positivity))
  have pQ:=iA w hs hz hb kY
  have hL : 1 ≤ 1+Real.log z.cutoff:=by have hh:=Real.log_nonneg (show 1 ≤ z.cutoff by linarith); linarith
  have pV : (4*CP+CQ)*aT z.side z.ratio*primeError c w 2 ≤
      (4*CP+CQ)*aT z.side z.ratio*primeError c w 2*(1+Real.log z.cutoff):=
    le_mul_of_one_le_right (by positivity) hL
  calc
    _ ≤ (4*CP+CQ)*aT z.side z.ratio*primeError c w 2+
      (2*CP*aT z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)):=by
        nlinarith only [pQ,hB,hPar,mL',hNQ]
    _ ≤ (4*CP+CQ)*aT z.side z.ratio*primeError c w 2*(1+Real.log z.cutoff)+
      (2*CP*aT z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)):=
        add_le_add_left pV _
    _ = _:=by dsimp [C]; ring
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceMertens ReferenceResidualErrors ReferenceIntervalCutoff
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors ReferenceParentMonotonicity
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceProductErrorBounds ReferenceResidualErrors ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceWeightedQuadrature
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual ReferenceHighIntervals
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceIntervalProductBounds ReferenceIntervalQuadrature
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual ReferenceHighIntervals
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceIntervalProductBounds ReferenceIntervalQuadrature
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [bO : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DerivativeWeights WeightFutureIntegrals
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
open FinitePathGeometry DerivativeWeights WeightDickmanComparison TwoStepDensityBounds
open Dickman DickmanDecay DickmanFiniteDecay
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
open FinitePathGeometry WeightDistantDecay GlobalResidualScale
open scoped Classical
end OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.HighGapResidual
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceLocalResidual ReferenceResidualErrors ReferenceResidualPointwise ReferenceProductErrorBounds
open ReferenceIntervalCutoff ReferenceIntervalBound ReferenceResidualSum GlobalResidualScale WeightPowerBounds
open scoped Classical
variable [aJ : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [bO : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
end OAI.Erdos970.NumberTheoryLean.HighGapResidual
end
section
namespace OAI.Erdos970.NumberTheoryLean.ExponentialMesh
open _root_.Set _root_.Filter
open scoped Topology
open scoped Classical
theorem lx (n : ℕ) {w : ℝ} (hw : 0 ≤ Real.log w) :
    (Real.sqrt (Real.log w))^(2*n) = (Real.log w)^n:=by
  rw [pow_mul,Real.sq_sqrt hw]
theorem iD (C : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ=>C*(Real.log w)^n*Real.exp (-c*Real.sqrt (Real.log w))) atTop (𝓝 0):=by
  have dL : Tendsto (fun x : ℝ=>C*x^(2*n)*Real.exp (-c*x)) atTop (𝓝 0):=by
    have h:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n:ℕ):ℝ) c hc).const_mul C
    simpa only [Real.rpow_natCast,mul_zero,mul_assoc] using h
  apply Tendsto.congr' _ (dL.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0:ℝ))] with w hw
  simp only [Function.comp_apply,lx n hw]
end OAI.Erdos970.NumberTheoryLean.ExponentialMesh
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
open _root_.Filter
open scoped Topology
open ReferenceProductErrorBounds ExponentialMesh
open scoped Classical
theorem dK (C : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ=>C*(Real.log w)^n*primeError c w 2) atTop (𝓝 0):=by
  have h:=iD C n (mul_pos hc (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  simpa only [jU] using h
end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end
open OAI.Erdos970.NumberTheoryLean
open ReferenceDifferentiation ReferenceBenchmarkDecay LinearSieveFunctions BuchstabBridge
open FinitePathGeometry PrimeHistories ActualBoundaryDomain ReferenceProductErrorBounds ReferenceLogScale
open ReferenceResidualPointwise HighGapResidual GlobalResidualScale WeightPowerBounds ReferenceLocalResidual PrimeBinMembership ReferenceResidualSum
open Filter Real Finset
open scoped Topology Classical
namespace SourceResidualSum
end SourceResidualSum
end
section
open Finset Real Filter
open scoped Classical Topology
namespace SourceBandCancellation
noncomputable def A (e : ℕ->ℝ) (k : ℕ) (r : ℝ) (s : Fs ℕ) : Prop:=
  ∀ p ∈ s,let t:=s.filter (p ≤ ·)
    (k+t.card)%2 = 0->max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q
noncomputable def W (s : Fs ℕ) : ℝ:=(-1:ℝ)^s.card / ∏ p ∈ s,(p:ℝ)
noncomputable def T (e : ℕ->ℝ) (k : ℕ) (r : ℝ) (P : Fs ℕ)
    (v : ℕ->ℝ->ℝ) : ℝ:=
  ∑ s ∈ P.powerset.filter (A e k r),W s*v (k+s.card) (r-∑ q ∈ s,e q)
theorem fK {H L : Fs ℕ} (h : ∀ x ∈ H,∀ y ∈ L,y<x) :
    Disjoint H L:=Finset.disjoint_left.mpr fun x hx hy=>(lt_irrefl x) (h x hx x hy)
theorem jC (e : ℕ->ℝ) (k : ℕ) (r : ℝ) {u v : Fs ℕ}
    (h : ∀ x ∈ u,∀ y ∈ v,y<x) :
    A e k r (u ∪ v) ↔ A e k r u /\ A e (k+u.card) (r-∑ x ∈ u,e x) v:=by
  have hh (p : ℕ) (hp : p ∈ u) :
      (u ∪ v).filter (p ≤ ·) = u.filter (p ≤ ·):=by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,hpx⟩
      · exact ⟨hx,hpx⟩
      · exact False.elim ((not_lt_of_ge hpx) (h p hp x hx))
    · exact fun hx=>⟨Or.inl hx.1,hx.2⟩
  have hl (p : ℕ) (hp : p ∈ v) :
      (u ∪ v).filter (p ≤ ·) = u ∪ v.filter (p ≤ ·):=by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,hpx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx,hpx⟩
    · rintro (hx|⟨hx,hpx⟩)
      · exact ⟨Or.inl hx,(h x hx p hp).le⟩
      · exact ⟨Or.inr hx,hpx⟩
  have hd (p : ℕ) : Disjoint u (v.filter (p ≤ ·)):=
    (fK h).mono_right (filter_subset _ _)
  constructor
  · intro a
    constructor
    · intro p hp
      simpa only [hh p hp] using a p (mem_union_left v hp)
    · intro p hp
      simpa only [hl p hp,card_union_of_disjoint (hd p),sum_union (hd p),Nat.add_assoc,sub_sub] using
        a p (mem_union_right u hp)
  · rintro ⟨ah,al⟩ p hp
    rcases mem_union.mp hp with hp | hp
    · simpa only [hh p hp] using ah p hp
    · simpa only [hl p hp,card_union_of_disjoint (hd p),sum_union (hd p),Nat.add_assoc,sub_sub] using al p hp
theorem lv (H L : Fs ℕ) (hd : Disjoint H L) (f : Fs ℕ->ℝ) :
    (∑ s ∈ (H ∪ L).powerset,f s) = ∑ u ∈ H.powerset,∑ v ∈ L.powerset,f (u ∪ v):=by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _=>x.1 ∪ x.2)
  · intro x hx
    obtain ⟨a,b⟩:=mem_product.mp hx
    exact mem_powerset.mpr (Finset.union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro x hx y hy he
    obtain ⟨ah,al⟩:=mem_product.mp hx
    obtain ⟨bh,bl⟩:=mem_product.mp hy
    have huv {u v : Fs ℕ} (hu : u ⊆ H) (hv : v ⊆ L) :
        (u ∪ v) ∩ H = u /\ (u ∪ v) ∩ L = v:=by
      constructor <;> ext n <;> simp only [mem_union,mem_inter]
      · constructor
        · rintro ⟨a|b,c⟩
          · exact a
          · exact False.elim (Finset.disjoint_left.mp hd c (hv b))
        · exact fun a=>⟨Or.inl a,hu a⟩
      · constructor
        · rintro ⟨a|b,c⟩
          · exact False.elim (Finset.disjoint_left.mp hd (hu a) c)
          · exact b
        · exact fun b=>⟨Or.inr b,hv b⟩
    have hx':=huv (mem_powerset.mp ah) (mem_powerset.mp al)
    have hy':=huv (mem_powerset.mp bh) (mem_powerset.mp bl)
    rw [he] at hx'
    exact Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2)
  · intro s hs
    refine ⟨(s ∩ H,s ∩ L),mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right),
      mem_powerset.mpr (inter_subset_right)⟩,?_⟩
    exact (Finset.inter_union_distrib_left _ _ _).symm.trans (Finset.inter_eq_left.mpr (mem_powerset.mp hs))
  · intro _ _
    rfl
theorem lk (e : ℕ->ℝ) (k : ℕ) (r : ℝ) (H L : Fs ℕ)
    (sep : ∀ x ∈ H,∀ y ∈ L,y<x) (v : ℕ->ℝ->ℝ) :
    T e k r (H ∪ L) v = T e k r H (fun i g=>T e i g L v):=by
  classical
  unfold T
  simp only [Finset.sum_filter]
  rw [lv H L (fK sep)]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hA : A e k r a
  · rw [if_pos hA,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have mr:=fun x hx y hy=>sep x (mem_powerset.mp ha hx) y (mem_powerset.mp hb hy)
    have hd:=fK mr
    simp only [jC _ _ _ mr,hA,true_and]
    by_cases hB : A e (k+a.card) (r-∑ x ∈ a,e x) b
    · rw [if_pos hB,if_pos hB]
      simp only [W,card_union_of_disjoint hd,sum_union hd,prod_union hd,pow_add,Nat.add_assoc,sub_sub]
      ring
    · simp [hB]
  · rw [if_neg hA]
    apply Finset.sum_eq_zero
    intro b hb
    have mr:=fun x hx y hy=>sep x (mem_powerset.mp ha hx) y (mem_powerset.mp hb hy)
    simp [jC _ _ _ mr,hA]
noncomputable def realGate (w Y : ℝ) (s : Fs ℕ) : Prop:=
  ∀ p ∈ s,let t : Fs ℝ:=s.filter fun q=>(p:ℝ) ≤ q
    Even t.card->max (2*(log (p:ℝ)/log w)) (log (p:ℝ)/log w+2) ≤
      log (Y/∏ q ∈ t,q)/log w+2-1/100
lemma kt (s : Fs ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ=>(p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ=>(n:ℝ)):=by
  change ((s.sup fun n=>({(n:ℝ)} : Fs ℝ)).filter (fun q=>(p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp
lemma kM (w Y : ℝ) (hY : Y ≠ 0) (s : Fs ℕ) (hp : ∀ q ∈ s,0 < q) :
    log Y / log w + 2 - 1/100 - (∑ q ∈ s,log (q:ℝ)/log w) =
      log (Y / ∏ q ∈ s,(q:ℝ))/log w+2-1/100:=by
  have hn (q : ℕ) (hq : q ∈ s) : (q:ℝ) ≠ 0:=by exact_mod_cast (hp q hq).ne'
  rw [log_div hY (prod_ne_zero_iff.mpr hn),log_prod hn,sub_div,sum_div]
  ring
lemma ou (w Y : ℝ) (hY : Y ≠ 0) (s : Fs ℕ) (hp : ∀ q ∈ s,0 < q) :
    A (fun p=>log (p:ℝ)/log w) 0 (log Y/log w+2-1/100) s ↔ realGate w Y s:=by
  unfold A realGate
  have py : Function.Injective (fun n : ℕ=>(n:ℝ)):=Nat.cast_injective
  simp only [kt,card_image_of_injective _ py,prod_image py.injOn,Nat.even_iff,zero_add]
  constructor <;> intro h p hps he
  · rw [← kM w Y hY _ (fun q hq=>hp q (mem_filter.mp hq).1)]
    exact h p hps he
  · rw [kM w Y hY _ (fun q hq=>hp q (mem_filter.mp hq).1)]
    exact h p hps he
noncomputable def rootSum (w Y : ℝ) (P : Fs ℕ) (v : Bool->ℝ->ℝ) : ℝ:=
  ∑ s ∈ P.powerset.filter (realGate w Y),
    W s*v (decide (Odd s.card)) (log (Y/∏ q ∈ s,(q:ℝ))/log w+2-1/100)
theorem eJ (w Y : ℝ) (hY : Y ≠ 0) (P : Fs ℕ) (hp : ∀ q ∈ P,0<q)
    (v : Bool->ℝ->ℝ) :
    rootSum w Y P v = T (fun p=>log (p:ℝ)/log w) 0 (log Y/log w+2-1/100) P
      (fun k g=>v (decide (Odd k)) g):=by
  unfold rootSum T
  apply sum_congr
  · apply filter_congr
    intro s hs
    exact (ou w Y hY s (fun q h=>hp q (mem_powerset.mp hs h))).symm
  · intro s hs
    have hsp:=mem_powerset.mp (mem_filter.mp hs).1
    rw [Nat.zero_add,kM w Y hY s (fun q h=>hp q (hsp h))]
noncomputable def lowPoly (e : ℕ->ℝ) (L : Fs ℕ) (i : Bool) (r : ℝ) : ℝ:=
    ∑ s ∈ L.powerset.filter (fun s=>∀ p ∈ s,let t : Fs ℕ:=s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card)->max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),W s
lemma nm (e : ℕ->ℝ) (L : Fs ℕ) (k : ℕ) (r : ℝ) :
    lowPoly e L (decide (Odd k)) r = T e k r L (fun _ _=>1):=by
  unfold lowPoly T
  simp only [mul_one]
  apply sum_congr _ (fun _ _=>rfl)
  apply filter_congr
  intro s _
  unfold A
  refine forall_congr' fun p=>forall_congr' fun _=>?_
  dsimp only
  by_cases hk : Odd k
  · simp only [hk,decide_true,ite_true,Nat.odd_iff]
    rw [Nat.odd_iff] at hk
    have kV (n : ℕ) : n%2=1 ↔ (k+n)%2=0:=by omega
    rw [kV]
  · simp only [hk,decide_false,Bool.false_eq_true,ite_false,Nat.even_iff]
    rw [Nat.odd_iff] at hk
    have kV (n : ℕ) : n%2=0 ↔ (k+n)%2=0:=by omega
    rw [kV]
theorem kf (w Y c : ℝ) (hY : Y ≠ 0) (H L : Fs ℕ)
    (sep : ∀ x ∈ H,∀ y ∈ L,y<x) (hp : ∀ q ∈ H ∪ L,0<q)
    (m : Bool->ℝ->ℝ) :
    rootSum w Y (H ∪ L) (fun _ _=>1) -
      rootSum w Y H (fun i r=>lowPoly (fun p=>log (p:ℝ)/log w) L i r-c*m i r) =
      c*rootSum w Y H m:=by
  have hpH:=fun q (h : q ∈ H)=>hp q (mem_union_left L h)
  rw [eJ _ _ hY _ hp,eJ _ _ hY _ hpH,eJ _ _ hY _ hpH,
    lk _ _ _ _ _ sep]
  unfold T
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [nm]
  unfold T
  ring
noncomputable def P (a b : ℝ) : Fs ℕ:=(Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
noncomputable def V (s : Fs ℕ) : ℝ:=∏ p ∈ s,(1-(p:ℝ)⁻¹)
theorem mi {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    P a t = P b t ∪ P a b /\ ∀ x ∈ P b t,∀ y ∈ P a b,y<x:=by
  have haf:=Nat.floor_mono hab
  have hbf:=Nat.floor_mono hbt
  constructor
  · ext p
    simp only [P,mem_filter,mem_union,mem_Icc]
    by_cases hpr : p.Prime
    · simp only [hpr,and_true]; omega
    · simp [hpr]
  · intro x hx y hy
    simp only [P,mem_filter,mem_Icc] at hx hy
    omega
theorem iK (w Y z B main : ℝ) (hw : w ≤ w^2) (hz : w^2 ≤ z)
    (hy : Y ≠ 0) (m : Bool->ℝ->ℝ) :
    B^2 * rootSum w Y (P w z) (fun _ _=>1) - (B * V (P w z)) * (B * main) -
      B^2 * rootSum w Y (P (w^2) z)
        (fun i r=>lowPoly (fun p=>log (p:ℝ)/log w) (P w (w^2)) i r -
          V (P w (w^2))*m i r) =
    V (P w (w^2)) * (B^2 * (rootSum w Y (P (w^2) z) m - V (P (w^2) z)*main)):=by
  obtain ⟨hP,mr⟩:=mi hw hz
  have hp : ∀ q ∈ P (w^2) z ∪ P w (w^2),0<q:=by
    rw [← hP]
    exact fun q hq=>(mem_filter.mp hq).2.pos
  have hf:=kf w Y (V (P w (w^2))) hy _ _ mr hp m
  have he : V (P w z) = V (P (w^2) z) * V (P w (w^2)):=by
    rw [hP,V,Finset.prod_union (fK mr)]
    rfl
  rw [he,hP]
  linear_combination B^2 * hf
open MeasureTheory
noncomputable def m0 (i : Bool) (r : ℝ) : ℝ:=
  let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
    (fun _ g v=>1+c*∫ t in (1:ℝ)..max 1 v,g (t-1)/max 1 t) ⌈u⌉₊ u
  let A:=2*exp eulerMascheroniConstant
  let s:=r/2
  if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
  else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
end SourceBandCancellation
section
open Filter Finset MeasureTheory Real
open scoped Classical Topology ENNReal
namespace SourceBandCancellation.Staged
end SourceBandCancellation.Staged
end
namespace SourceBandCancellation
open Finset
noncomputable def forest (e : ℕ->ℝ) (r : ℝ) (h : Fs ℕ):=
  h.powerset.filter (A e 0 r)
noncomputable def children (F : Fs (Fs ℕ)) (H s : Fs ℕ):=
  H.filter (fun p=>(∀ q ∈ s,p < q) /\ insert p s ∈ F)
theorem mf {e : ℕ->ℝ} {r : ℝ} {H s : Fs ℕ} (h : s ∈ forest e r H)
    (hs : s.Nonempty) : s.erase (s.min' hs) ∈ forest e r H:=by
  obtain ⟨hH,ha⟩:=mem_filter.mp h
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hH)),?_⟩
  let m:=s.min' hs
  have pF : ∀ p ∈ s.erase m,(s.erase m).filter (p ≤ ·) = s.filter (p ≤ ·):=by
    intro p hp
    have hlt:=s.min'_lt_of_mem_erase_min' hs hp
    ext q
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun h=>⟨h.1.2,h.2⟩
    · exact fun h=>⟨⟨(lt_of_lt_of_le hlt h.2).ne',h.1⟩,h.2⟩
  intro p hp
  dsimp only
  change ((0+((s.erase m).filter (p≤·)).card)%2=0->_)
  rw [show (s.erase m).filter (p ≤ ·) = s.filter (p ≤ ·) from pF p hp]
  exact ha p (mem_of_mem_erase hp)
theorem hX {s : Fs ℕ} {p : ℕ} (h : ∀ q ∈ s,p < q) :
    (insert p s).min' (insert_nonempty _ _) = p:=
  le_antisymm ((insert p s).min'_le _ (mem_insert_self _ _))
    ((insert p s).le_min' _ _ (by
      intro q hq
      rcases mem_insert.mp hq with rfl|hh
      · rfl
      · exact (h q hh).le))
theorem lK (e : ℕ->ℝ) (r : ℝ) (H : Fs ℕ) (g : Fs ℕ->ℝ) :
    ∑ a ∈ forest e r H,∑ p ∈ children (forest e r H) H a,g (insert p a) =
      ∑ a ∈ (forest e r H).erase ∅,g a:=by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun t _=>insert t.2 t.1)
  · intro t ht
    obtain ⟨_,ht'⟩:=mem_sigma.mp ht
    exact mem_erase.mpr ⟨(insert_nonempty _ _).ne_empty,(mem_filter.mp ht').2.2⟩
  · rintro ⟨a,p⟩ ha ⟨b,q⟩ hb he
    obtain ⟨hpa,ha'⟩:=(mem_filter.mp (mem_sigma.mp ha).2).2
    obtain ⟨hqb,hb'⟩:=(mem_filter.mp (mem_sigma.mp hb).2).2
    dsimp only at he hpa hqb
    have hp : p=q:=by
      rw [← hX hpa,← hX hqb]
      simp [he]
    subst q
    have hna : p ∉ a:=fun h=>(lt_irrefl p) (hpa p h)
    have hnb : p ∉ b:=fun h=>(lt_irrefl p) (hqb p h)
    have hab:=congrArg (fun t : Fs ℕ=>t.erase p) he
    simp only [erase_insert hna,erase_insert hnb] at hab
    cases hab
    rfl
  · intro s hs
    have hne:=Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
    let p:=s.min' hne
    let a:=s.erase p
    have hp : p∈s:=s.min'_mem hne
    have he : insert p a = s:=insert_erase hp
    have hF:=(mem_erase.mp hs).2
    have hH:=mem_powerset.mp (mem_filter.mp hF).1 hp
    refine ⟨⟨a,p⟩,mem_sigma.mpr ⟨mf hF hne,mem_filter.mpr ⟨hH,?_,he ▸ hF⟩⟩,he⟩
    exact fun q hq=>s.min'_lt_of_mem_erase_min' hne hq
  · intro _ _
    rfl
theorem lQ {s : Fs ℕ} {p : ℕ} (h : ∀ q ∈ s,p < q) :
    W (insert p s) = -W s*(p:ℝ)⁻¹:=by
  have hn : p ∉ s:=fun hp=>(lt_irrefl p) (h p hp)
  simp [W,card_insert_of_notMem hn,prod_insert hn,pow_succ,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
theorem iL (e : ℕ->ℝ) (r : ℝ) (H : Fs ℕ)
    (m U : Fs ℕ->ℝ) :
    (∑ s ∈ forest e r H,W s*m s)-U ∅ =
      ∑ s ∈ forest e r H,W s*(m s-U s-
        ∑ p ∈ children (forest e r H) H s,(p:ℝ)⁻¹*U (insert p s)):=by
  have h0 : ∅ ∈ forest e r H:=by simp [forest,A]
  have hE:=lK e r H (fun t=>W t*U t)
  have hS : (∑ s ∈ forest e r H,∑ p ∈ children (forest e r H) H s,W (insert p s)*U (insert p s)) =
      -∑ s ∈ forest e r H,W s*∑ p ∈ children (forest e r H) H s,(p:ℝ)⁻¹*U (insert p s):=by
    simp_rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro p hp
    rw [lQ (mem_filter.mp hp).2.1]
    ring
  have mQ:=sum_erase_add (s:=forest e r H) (fun s=>W s*U s) h0
  simp only [W,card_empty,prod_empty,pow_zero,div_one,one_mul] at mQ
  change (∑ a ∈ (forest e r H).erase ∅,W a*U a)+U ∅ = ∑ s ∈ forest e r H,W s*U s at mQ
  rw [← hE,hS] at mQ
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  linarith
end SourceBandCancellation
namespace SourceBandCancellation
def bV (H s : Fs ℕ):=H.filter (fun p=>∀ q ∈ s,p<q)
noncomputable def gapS (e : ℕ->ℝ) (r : ℝ) (s : Fs ℕ):=r-∑ q ∈ s,e q
theorem lL {H s : Fs ℕ} {p : ℕ} (hp : p ∈ bV H s) :
    bV H (insert p s) = H.filter (·<p):=by
  have hh:=(mem_filter.mp hp).2
  ext q
  simp only [bV,mem_filter,forall_mem_insert]
  constructor
  · exact fun h=>⟨h.1,h.2.1⟩
  · exact fun h=>⟨h.1,h.2,(fun t ht=>h.2.trans (hh t ht))⟩
theorem ks {H s : Fs ℕ} (e : ℕ->ℝ) (r : ℝ) {p : ℕ} (hp : p ∈ bV H s) :
    gapS e r (insert p s) = gapS e r s - e p:=by
  have hn : p∉s:=fun hh=>(lt_irrefl p) ((mem_filter.mp hp).2 p hh)
  simp [gapS,Finset.sum_insert hn,sub_sub,add_comm]
theorem kA {H s : Fs ℕ} (e : ℕ->ℝ) (r : ℝ) (hs : s ∈ forest e r H)
    {p : ℕ} (hp : p ∈ bV H s) :
    insert p s ∈ forest e r H ↔ ((s.card+1)%2 = 0->
      max (2*e p) (e p+2) ≤ gapS e r s-e p):=by
  obtain ⟨hpH,hps⟩:=mem_filter.mp hp
  obtain ⟨hsH,hA⟩:=mem_filter.mp hs
  have hj:=jC e 0 r (u:=s) (v:={p})
    (fun x hx y hy=>by simpa only [mem_singleton.mp hy] using hps x hx)
  have ax:=insert_subset hpH (mem_powerset.mp hsH)
  simp only [forest,mem_filter,mem_powerset,ax,true_and]
  rw [show insert p s = s∪{p} by exact (union_singleton _ _).symm,hj,and_iff_right hA]
  have pp : ({p} : Fs ℕ).filter (p ≤ ·) = {p}:=by ext q; simp; aesop
  simp [A,gapS,pp]
theorem me (H : Fs ℕ) :
    V H + (∑ p ∈ H,(p:ℝ)⁻¹ * V (H.filter (·<p))) = 1:=by
  classical
  induction H using Finset.induction_on_max with
  | empty => simp [V]
  | insert a H ha ih => 
    have han : a ∉ H:=fun hh=>(lt_irrefl a) (ha _ hh)
    have hh : (insert a H).filter (· < a) = H:=by ext q; simp_all; aesop
    have hk (q : ℕ) (hq : q∈H) : (insert a H).filter (· < q) = H.filter (· < q):=by
      rw [Finset.filter_insert,if_neg (not_lt_of_ge (ha q hq).le)]
    rw [Finset.sum_insert han,hh]
    simp_rw [Finset.sum_congr rfl (fun q hq=>by rw [hk q hq] : ∀ q ∈ H,
      (q:ℝ)⁻¹*V ((insert a H).filter (· < q)) = (q:ℝ)⁻¹*V (H.filter (· < q)))]
    have hv : V (insert a H) = (1-(a:ℝ)⁻¹)*V H:=by simp [V,han]
    rw [hv]
    linarith only [ih]
theorem iG (H s : Fs ℕ) (F : Fs (Fs ℕ))
    (c m M : ℝ) (b : ℕ->ℝ)
    (di : ∀ p ∈ bV H s,insert p s ∉ F->b p = 0) :
    c*m-(c*V (bV H s))*M-
      ∑ p ∈ children F H s,(p:ℝ)⁻¹*(c*V (H.filter (· < p)))*b p =
    c*(m-1)-(c*V (bV H s))*(M-1)-
      ∑ p ∈ bV H s,(p:ℝ)⁻¹*(c*V (H.filter (· < p)))*(b p-1):=by
  classical
  have hs : children F H s = (bV H s).filter (fun p=>insert p s ∈ F):=by
    ext
    simp [children,bV,and_assoc]
  have h1 : (∑ p ∈ children F H s,(p:ℝ)⁻¹*(c*V (H.filter (·<p)))*b p) =
      ∑ p ∈ bV H s,(p:ℝ)⁻¹*(c*V (H.filter (·<p)))*b p:=by
    rw [hs,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : insert p s ∈ F <;> simp [h,di p hp]
  have h2:=me (bV H s)
  have hf (p : ℕ) (hp : p ∈ bV H s) : (bV H s).filter (· < p) = H.filter (· < p):=by
    have hh:=(mem_filter.mp hp).2
    ext q
    simp only [mem_filter,bV]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,fun t ht=>h.2.trans (hh t ht)⟩,h.2⟩⟩
  rw [Finset.sum_congr rfl (fun (p : ℕ) hp=>congrArg (fun t=>(p:ℝ)⁻¹*V t) (hf p hp))] at h2
  rw [h1]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  have h3 : (∑ p ∈ bV H s,(p:ℝ)⁻¹*(c*V (H.filter (· < p)))) =
      c * ∑ p ∈ bV H s,(p:ℝ)⁻¹*V (H.filter (· < p)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h3]
  linear_combination -c*h2
end SourceBandCancellation
namespace SourceBandCancellation
open Finset
theorem jc (w Y z B main : ℝ) (hw : w≤w^2) (hz : w^2≤z)
    (hy : Y ≠ 0) (m : Bool->ℝ->ℝ) (a : Fs ℕ->ℝ) (lT : a ∅ = main) :
    let e:=fun p : ℕ=>Real.log (p:ℝ)/Real.log w
    let r:=Real.log Y/Real.log w+2-1/100
    let H:=P (w^2) z
    let L:=P w (w^2)
    let F:=forest e r H
    ( ∀ s ∈ F,∀ p ∈ bV H s,insert p s ∉ F->a (insert p s) = 0)->
    B^2*rootSum w Y (P w z) (fun _ _=>1)-(B*V (P w z))*(B*main)-
      B^2*rootSum w Y H (fun i g=>lowPoly e L i g-V L*m i g) =
    B^2 * ∑ s ∈ F,W s * (
      V L*(m (decide (Odd s.card)) (gapS e r s)-1) -
      (V L*V (bV H s))*(a s-1) -
      ∑ p ∈ bV H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*(a (insert p s)-1)):=by
  intro e r H L F ha
  have hp : ∀ q ∈ H,0 < q:=fun q h=>(mem_filter.mp h).2.pos
  rw [iK w Y z B main hw hz hy m,eJ w Y hy _ hp]
  let U:=fun s=>(V L*V (bV H s))*a s
  have hU : U ∅=(V L*V H)*main:=by simp [U,bV,lT]
  let f:=fun s : Fs ℕ=>V L * m (decide (Odd s.card)) (gapS e r s)
  have od:=iL e r H f U
  rw [hU] at od
  have fg : (∑ s ∈ F,W s*f s) =
      V L*T e 0 r H (fun k g=>m (decide (Odd k)) g):=by
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [f,Nat.zero_add,gapS]
    ring
  rw [fg] at od
  change V L * (B^2*(T e 0 r H (fun k g=>m (decide (Odd k)) g)-V H*main)) = _
  have fg' : (∑ s ∈ F,W s*(f s-U s-∑ p ∈ children F H s,(p:ℝ)⁻¹*U (insert p s))) =
      ∑ s ∈ F,W s*(V L*(m (decide (Odd s.card)) (gapS e r s)-1)-
      (V L*V (bV H s))*(a s-1)-
      ∑ p ∈ bV H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*(a (insert p s)-1)):=by
    apply Finset.sum_congr rfl
    intro s hs
    apply congrArg
    have ax (p : ℕ) (hp : p∈children F H s) : p∈bV H s:=
      mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    have hid : (∑ p ∈ children F H s,(p:ℝ)⁻¹*U (insert p s)) =
        ∑ p ∈ children F H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*a (insert p s):=by
      apply Finset.sum_congr rfl
      intro p hp
      simp [U,lL (ax p hp),mul_assoc]
    rw [hid]
    exact iG H s F (V L) _ _ _ (ha s hs)
  rw [fg'] at od
  linear_combination B^2*od
end SourceBandCancellation
namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real
def bD (n : ℕ) : Side:=if Odd n then .odd else .even
noncomputable def cutPrime (z : ℝ) (s : Fs ℕ) : ℝ:=
  if hs : s.Nonempty then s.min' hs else z
noncomputable def state (w R z : ℝ) (s : Fs ℕ) : Node:=
  let v:=log (cutPrime z s)/log w
  let g:=gapS (zzA w) R s
  ⟨bD s.card,g/v,g,v,decide (s=∅)⟩
theorem gP {a z : ℝ} (ha : 0≤a) (hz : 0≤z) (p : ℕ) :
    p∈P a z ↔ p.Prime /\ a < (p:ℝ) /\ (p:ℝ) ≤ z:=by
  rw [P,mem_filter,mem_Icc,Nat.succ_le_iff,Nat.floor_lt ha,Nat.le_floor_iff hz]
  tauto
theorem kE {w t : ℝ} (hw : 1<w) (ht : 0<t) :
    w^(log t/log w) = t:=by
  rw [rpow_def_of_pos (zero_lt_one.trans hw)]
  field_simp [ne_of_gt (log_pos hw)]
  rw [exp_log ht]
theorem ix {z w : ℝ} (hz : w^2≤z) (s : Fs ℕ) (hs : s⊆P (w^2) z) :
    w^2 ≤ cutPrime z s /\ cutPrime z s ≤ z:=by
  unfold cutPrime
  split_ifs with hn
  · have h:=(gP (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))
    exact ⟨h.2.1.le,h.2.2⟩
  · exact ⟨hz,le_rfl⟩
theorem kp {w z : ℝ} (hz : w^2 ≤ z) {s : Fs ℕ} (hs : s ⊆ P (w^2) z) (q : ℕ) :
    q ∈ bV (P (w^2) z) s ↔ q.Prime /\ w^2 < q /\
      (if s=∅ then (q:ℝ) ≤ cutPrime z s else (q:ℝ)<cutPrime z s):=by
  by_cases hn : s.Nonempty
  · simp only [bV,mem_filter,gP (sq_nonneg w) ((sq_nonneg w).trans hz),hn.ne_empty,
      if_false,cutPrime,dif_pos hn,Nat.cast_lt]
    constructor
    · exact fun h=>⟨h.1.1,h.1.2.1,h.2 _ (s.min'_mem hn)⟩
    · rintro ⟨h₁,h₂,h₃⟩
      have hz':=(gP (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))
      refine ⟨⟨h₁,h₂,le_trans (by exact_mod_cast h₃.le) hz'.2.2⟩,fun p hp=>h₃.trans_le (s.min'_le p hp)⟩
  · have he:=Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    simp [bV,cutPrime,gP (sq_nonneg w) ((sq_nonneg w).trans hz)]
theorem fe {w z R : ℝ} (hw : 1<w) (hz : w^2 ≤ z) {s : Fs ℕ}
    (hs : s⊆P (w^2) z) :
    referenceProduct w (state w R z s).cutoff (state w R z s).closed =
      V (P w (w^2))*V (bV (P (w^2) z) s) /\
    highPrimes w (state w R z s).cutoff (state w R z s).closed = bV (P (w^2) z) s:=by
  have hw':=zero_lt_one.trans hw
  have aV:=ix hz s hs
  have ht:=(sq_pos_of_pos hw').trans_le aV.1
  have hw2 : w ≤ w^2:=by nlinarith
  let t:=cutPrime z s
  let closed:=decide (s=∅)
  have iF : w^(state w R z s).cutoff = t:=kE hw ht
  have hc : (state w R z s).closed = closed:=rfl
  have la {q : ℕ} : (if closed then (q:ℝ) ≤ t else (q:ℝ)<t) ↔
      (if s=∅ then (q:ℝ)≤t else (q:ℝ)<t):=by by_cases hh : s=∅ <;> simp [closed,hh]
  have ha : availablePrimes w t closed = P w (w^2) ∪ bV (P (w^2) z) s:=by
    ext q
    rw [aS ht.le,mem_union,gP hw'.le (sq_nonneg w),kp hz hs,la]
    by_cases hq : (q:ℝ) ≤ w^2
    · have hg : if s=∅ then (q:ℝ) ≤ t else (q:ℝ)<t:=by
        split_ifs with hh
        · exact hq.trans aV.1
        · have hn:=Finset.nonempty_iff_ne_empty.mpr hh
          have hm:=((gP (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))).2.1
          exact hq.trans_lt (by simpa [t,cutPrime,hn] using hm)
      have hh : ¬ (w^2 < (q:ℝ)):=not_lt.mpr hq
      tauto
    · have hq':=lt_of_not_ge hq
      have hqw : w < (q:ℝ):=hw2.trans_lt hq'
      tauto
  have hd : Disjoint (P w (w^2)) (bV (P (w^2) z) s):=by
    apply disjoint_left.mpr
    intro q hq hn
    exact (not_lt_of_ge ((gP hw'.le (sq_nonneg w) q).mp hq).2.2)
      ((kp hz hs q).mp hn).2.1
  constructor
  · unfold referenceProduct availableProduct
    rw [iF,hc,ha]
    exact Finset.prod_union hd
  · unfold highPrimes sourcePrimes
    rw [iF,hc,ha,Real.rpow_ofNat]
    ext q
    rw [mem_filter,mem_union]
    have h₁:=(gP hw'.le (sq_nonneg w) q).mp
    have h₂:=(kp hz hs q).mp
    constructor
    · rintro ⟨h|h,hq⟩
      · exact False.elim ((not_lt_of_ge (h₁ h).2.2) hq)
      · exact h
    · exact fun h=>⟨Or.inr h,(h₂ h).2.1⟩
end SourceBandCancellation.NodeBridge
namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeTiltGeometry PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real
theorem kj {w : ℝ} (hw : 1<w) : referenceProduct w 2 true = V (P w (w^2)):=by
  unfold referenceProduct availableProduct
  rw [Real.rpow_ofNat]
  have he : availablePrimes w (w^2) true = P w (w^2):=by
    ext p
    rw [aS (sq_nonneg _) true p,gP (zero_lt_one.trans hw).le (sq_nonneg _)]
    rfl
  rw [he]
  rfl
theorem lo {w z : ℝ} (hw : 1<w) (hz : w^2≤z) {p : ℕ} (hp : p ∈ P (w^2) z) :
    referenceProduct w (zzA w p) false =
      V (P w (w^2))*V ((P (w^2) z).filter (· < p)):=by
  have h:=(fe (R:=0) hw hz (s:={p}) (singleton_subset_iff.mpr hp)).1
  simpa [state,cutPrime,zzA,bV] using h
noncomputable def reward (w z R : ℝ) (s : Fs ℕ):=
  let n:=state w R z s
  if s=∅ then parentBenchmark n.side n.ratio else zzD n.side n.ratio
theorem mS {w z : ℝ} (hw : 1<w) (hz : w^2≤z) {p : ℕ} (hp : p ∈ P (w^2) z) :
    2 < zzA w p:=by
  obtain ⟨hpr,he,_⟩:=(gP (sq_nonneg w) ((sq_nonneg w).trans hz) p).mp hp
  exact (bm hw (by exact_mod_cast hpr.pos)).mpr (by simpa only [Real.rpow_ofNat] using he)
theorem jT {w z R : ℝ} (hw : 1<w) {s : Fs ℕ} {p : ℕ} (hp : p∈bV (P (w^2) z) s) :
    reward w z R (insert p s) =
      zzD (state w R z s).side.flip (childRatio w (state w R z s).gap p):=by
  have hp':=(mem_filter.mp hp).2
  have hn : p ∉ s:=fun hh=>(lt_irrefl p) (hp' p hh)
  have hsd : bD (s.card+1)=(bD s.card).flip:=by
    by_cases ho : Odd s.card <;> simp [bD,Nat.odd_add_one,ho,Side.flip]
  simp only [reward,state,Finset.insert_ne_empty,if_false,card_insert_of_notMem hn,hsd,
    cutPrime,dif_pos (insert_nonempty _ _),hX hp',ks (zzA w) R hp,childRatio]
  have he : log (p:ℝ)/log w ≠ 0:=div_ne_zero (ne_of_gt (log_pos (by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt))) (ne_of_gt (log_pos hw))
  congr 1
  dsimp only [zzA]
  rw [sub_div,div_self he]
theorem kJ {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Fs ℕ}
    (hs : s∈forest (zzA w) R (P (w^2) z)) :
    reward w z R s = parentBenchmark (state w R z s).side (state w R z s).ratio:=by
  by_cases hne : s=∅
  · simp [reward,hne]
  · have hn:=nonempty_iff_ne_empty.mpr hne
    by_cases nv : Odd s.card
    · simp [reward,hne,state,bD,nv,parentBenchmark,zzD]
    · let p:=s.min' hn
      have hp : p ∈ s:=s.min'_mem hn
      have oT : s.filter (p ≤ ·) = s:=filter_eq_self.mpr fun q hq=>s.min'_le q hq
      have pJ:=Nat.not_odd_iff_even.mp nv
      have hi:=(mem_filter.mp hs).2 p hp
      simp only [oT,zero_add,Nat.even_iff.mp pJ,forall_true_left] at hi
      have he : 2 < zzA w p:=mS hw hz (mem_powerset.mp (mem_filter.mp hs).1 hp)
      have cK : 2 ≤ (state w R z s).ratio:=by
        change 2 ≤ (gapS (zzA w) R s)/(log (cutPrime z s)/log w)
        simp only [cutPrime,dif_pos hn]
        exact (le_div_iff₀ (by linarith : 0 < zzA w p)).mpr
          ((le_max_left _ _).trans hi)
      have no : (state w R z s).side=.even:=by simp [state,bD,nv]
      simp only [reward,if_neg hne,no]
      exact (be cK).symm
theorem nl {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Fs ℕ}
    (hs : s∈forest (zzA w) R (P (w^2) z)) {p : ℕ}
    (hp : p∈bV (P (w^2) z) s) (hn : insert p s ∉ forest (zzA w) R (P (w^2) z)) :
    reward w z R (insert p s) = 0:=by
  have ha:=mt ((kA (zzA w) R hs hp).mpr) hn
  push Not at ha
  rw [jT hw hp]
  have hos : Odd s.card:=by
    apply Nat.odd_iff.mpr
    omega
  have he:=mS hw hz (mem_filter.mp hp).1
  have ig : max (2*zzA w p) (zzA w p+2) = 2*zzA w p:=
    max_eq_left (by linarith)
  rw [ig] at ha
  have cK : childRatio w (state w R z s).gap p ≤ 2:=by
    change gapS (zzA w) R s/zzA w p-1 ≤ 2
    have hh:=(div_le_iff₀ (by linarith : 0<zzA w p)).mpr
      (by linarith [ha.2] : gapS (zzA w) R s ≤ 3*zzA w p)
    linarith
  change zzD (bD s.card).flip _=0
  simp [bD,hos,Side.flip,zzD,LinearSieveFunctions.f,cK]
end SourceBandCancellation.NodeBridge
namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeTiltGeometry PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real
theorem jS (w Y z B : ℝ) (hw : 1<w) (hz : w^2≤z)
    (hy : Y ≠ 0) (m : Bool->ℝ->ℝ) (main : ℝ) :
    let r:=log Y/log w+2-1/100
    let e:=zzA w
    let H:=P (w^2) z
    let L:=P w (w^2)
    (∀ n : ℕ,∀ g,m (decide (Odd n)) g = zzD (bD n) (g/2))->
    (parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main)->
    B^2*rootSum w Y (P w z) (fun _ _=>1)-(B*V (P w z))*(B*main)-
      B^2*rootSum w Y H (fun i g=>lowPoly e L i g-V L*m i g) =
      B^2 * ∑ s ∈ forest e r H,W s*sourceResidual w (state w r z s):=by
  intro r e H L hm lY
  have lT : reward w z r ∅=main:=by simpa [reward] using lY
  have ht:=jc w Y z B main (by nlinarith) hz hy m (reward w z r) lT
    (fun _ hs _ hp hn=>nl hw hz hs hp hn)
  apply ht.trans
  apply congrArg
  apply Finset.sum_congr rfl
  intro s hs
  have ax:=mem_powerset.mp (mem_filter.mp hs).1
  have hl:=kj hw
  obtain ⟨hpr,hh⟩:=fe (R:=r) hw hz ax
  apply congrArg
  unfold sourceResidual
  rw [hl,hpr,hh,kJ hw hz hs,hm s.card]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [jT hw hp,lo hw hz (mem_filter.mp hp).1]
end SourceBandCancellation.NodeBridge
namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open PrimeBinMembership ActualBoundaryDomain
open Finset Real
theorem kK {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Fs ℕ} (hn : s.Nonempty)
    (hs : s∈forest (zzA w) R (P (w^2) z)) (he : Even s.card) :
    2*(state w R z s).cutoff ≤ (state w R z s).gap:=by
  let p:=s.min' hn
  have hp : p ∈ s:=s.min'_mem hn
  have he' : 2<zzA w p:=mS hw hz (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have oT : s.filter (p ≤ ·) = s:=filter_eq_self.mpr fun q hq=>s.min'_le q hq
  have ht:=(mem_filter.mp hs).2 p hp
  simp only [oT,zero_add,Nat.even_iff.mp he,forall_true_left] at ht
  simpa [state,cutPrime,hn,zzA,gapS,p] using ((le_max_left _ _).trans ht : 2*zzA w p ≤ _)
theorem md {w z R B : ℝ} (hw : 1<w) (hz : w^2≤z) (hB : B=log z/log w)
    (hB4 : 4≤B) (hR : (199/100)*B≤R) {s : Fs ℕ}
    (hs : s∈forest (zzA w) R (P (w^2) z)) :
    let n:=state w R z s
    dk n.side n.ratio /\ cO n /\ cy n.side n.gap /\ 2≤n.cutoff /\ n.cutoff≤B:=by
  intro n
  have ax:=mem_powerset.mp (mem_filter.mp hs).1
  obtain ⟨hl,hr⟩:=ix hz s ax
  have hw':=zero_lt_one.trans hw
  have hz':=(sq_pos_of_pos hw').trans_le hz
  have ol : 2 ≤ n.cutoff:=by
    change 2 ≤ log (cutPrime z s)/log w
    rw [le_div_iff₀ (log_pos hw)]
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (sq_pos_of_pos hw') hl
  have lr : n.cutoff ≤ B:=by
    rw [hB]
    exact div_le_div_of_nonneg_right (log_le_log ((sq_pos_of_pos hw').trans_le hl) hr) (log_pos hw).le
  have pB : n.side=.even->(198/100)*n.cutoff ≤ n.gap /\ 4 ≤ n.gap:=by
    intro he
    by_cases hne : s.Nonempty
    · have kV : Even s.card:=Nat.not_odd_iff_even.mp (by intro h; simp [n,state,bD,h] at he)
      have hf:=kK hw hz hne hs kV
      change 2*n.cutoff ≤ n.gap at hf
      constructor <;> linarith
    · have hs0:=not_nonempty_iff_eq_empty.mp hne
      subst s
      change (198/100)*(log (cutPrime z ∅)/log w) ≤ gapS (zzA w) R ∅ /\ 4 ≤ gapS (zzA w) R ∅
      simp only [cutPrime,dif_neg (Finset.not_nonempty_empty),←hB,gapS,sum_empty,sub_zero]
      constructor <;> linarith
  have nv : n.side=.odd->(95/100)*n.cutoff ≤ n.gap /\ 2 ≤ n.gap:=by
    intro ho
    have hne : s.Nonempty:=by
      by_contra! he
      simp [he,n,state,bD] at ho
    let p:=s.min' hne
    let t:=s.erase p
    have hp : p∈s:=s.min'_mem hne
    have ht : t∈forest (zzA w) R (P (w^2) z):=mf hs hne
    have hp' : p∈bV (P (w^2) z) t:=mem_filter.mpr ⟨ax hp,fun q hq=>s.min'_lt_of_mem_erase_min' hne hq⟩
    have hie : insert p t = s:=insert_erase hp
    have hpn : p ∉ t:=notMem_erase _ _
    have heg : Even t.card:=by
      have mZ : s.card = t.card+1:=by rw [←hie,card_insert_of_notMem hpn]
      have ox : Odd s.card:=by by_contra h; simp [n,state,bD,h] at ho
      rw [mZ,Nat.odd_add_one] at ox
      exact Nat.not_odd_iff_even.mp ox
    have pA : n.gap = (state w R z t).gap-n.cutoff:=by
      have hh:=ks (zzA w) R hp'
      rw [hie] at hh
      simpa [n,state,cutPrime,hne,p,zzA] using hh
    by_cases hn : t.Nonempty
    · have hprior:=kK hw hz hn ht heg
      have pF : n.cutoff ≤ (state w R z t).cutoff:=by
        have hlt:=(mem_filter.mp hp').2 (t.min' hn) (t.min'_mem hn)
        change log (cutPrime z s)/log w ≤ log (cutPrime z t)/log w
        simp only [cutPrime,dif_pos hne,dif_pos hn]
        exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (mem_filter.mp (ax hp)).2.pos)
          (by exact_mod_cast hlt.le)) (log_pos hw).le
      constructor <;> linarith
    · have h0:=not_nonempty_iff_eq_empty.mp hn
      have pA' : n.gap = R-n.cutoff:=by simpa [h0,state,gapS] using pA
      constructor <;> linarith
  have oM : n.ratio=n.gap/n.cutoff:=rfl
  have hpc : 0<n.cutoff:=by linarith
  have mY (hpg : 0<n.gap) : cO n:=by
    unfold cO
    rw [oM]
    field_simp
  rcases he : n.side with _|_
  · obtain ⟨hg,hd⟩:=pB he
    exact ⟨by change 198/100 ≤ n.ratio; rw [oM]; exact (le_div_iff₀ hpc).mpr hg,
      mY (by linarith),hd,ol,lr⟩
  · obtain ⟨hg,hd⟩:=nv he
    exact ⟨by change 95/100 ≤ n.ratio; rw [oM]; exact (le_div_iff₀ hpc).mpr hg,
      mY (by linarith),hd,ol,lr⟩
end SourceBandCancellation.NodeBridge
namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open ReferenceHighIntervals ReferenceSourcePrimeSets
open Finset Real
theorem kD (e : ℕ->ℝ) (r : ℝ) (H : Fs ℕ) :
    (∑ s ∈ forest e r H,|W s|) ≤ exp (∑ p ∈ H,(p:ℝ)⁻¹):=by
  have hW (s : Fs ℕ) : |W s| = ∏ p ∈ s,(p:ℝ)⁻¹:=by
    rw [W,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Finset.prod_nonneg (fun (p : ℕ) _=>Nat.cast_nonneg (α:=ℝ) p))]
    simp [Finset.prod_inv_distrib]
  simp_rw [hW]
  trans ∑ s ∈ H.powerset,∏ p ∈ s,(p:ℝ)⁻¹
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
  rw [←Finset.prod_one_add,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _=>by positivity) (fun p _=>by
    simpa only [add_comm] using Real.add_one_le_exp ((p:ℝ)⁻¹))
theorem ki (HH : PrimeInput7) :
    ∃ K w₀ : ℝ,0<K /\ 1<w₀ /\ ∀ w z B r : ℝ,w₀ ≤ w->w^2≤z->
      B=log z/log w->2≤B->
      (∑ s ∈ forest (zzA w) r (P (w^2) z),|W s|) ≤ K*B:=by
  obtain ⟨c,C,w₀,hc,hC,hw₀,hh⟩:=HH
  refine ⟨exp C,w₀,exp_pos _,hw₀,?_⟩
  intro w z B r hw hz hb hB
  have hw':=hw₀.trans_le hw
  have lT:=(fe (s:=∅) (R:=r) hw' hz (empty_subset _)).2
  have pT : highPrimes w B true = P (w^2) z:=by
    simpa [state,cutPrime,bV,hb] using lT
  have fI:=(gx hw' B true).trans_le (by
    have h:=(abs_le.mp (hh w hw 2 B (by norm_num) hB false true)).2
    have he : exp (-c*sqrt (2*log w)) ≤ 1:=(exp_le_one_iff).mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
    have hl2 : 0 ≤ log 2:=log_nonneg (by norm_num)
    exact (show harmonicMass w false true 2 B ≤ C+log B by
      linarith only [h,mul_le_mul_of_nonneg_left he hC.le,hl2]))
  apply (kD _ _ _).trans
  rw [← pT,← exp_log (by linarith : 0<B),← exp_add]
  exact exp_le_exp.mpr (by simpa only [exp_log (by linarith : 0<B)] using fI)
end SourceBandCancellation.NodeBridge
namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceLocalResidual
open Finset Real
theorem kN (n : ℕ) (g : ℝ) :
    m0 (decide (Odd n)) g = zzD (bD n) (g/2):=by
  have hh (c : ℝ) (k : ℕ) : Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
      (fun _ f v=>1+c*∫ t in (1:ℝ)..max 1 v,f (t-1)/max 1 t) k =
      DelayConstruction.stepApprox c k:=by
    induction k with
    | zero => rfl
    | succ k ih => simp only [DelayConstruction.stepApprox,ih]; rfl
  by_cases ho : Odd n <;>
    simp only [m0,bD,ho,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,
      zzD,LinearSieveFunctions.F,LinearSieveFunctions.f,LinearSieveFunctions.plus,
      Dickman.rho,DelayConstruction.delay,BuchstabBridge.sieveA,hh]
end SourceBandCancellation.NodeBridge
end
namespace H3MoveH2
open Filter Finset Real Asymptotics
open scoped Classical Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open SourceBandCancellation SourceBandCancellation.NodeBridge
open ReferenceMertens ReferenceProductsBasics ReferenceProductErrors ReferenceSourcePrimeSets
open ReferenceProductErrorBounds ReferenceLogScale ReferenceResidualPointwise
open ReferenceResidualSum ReferenceDifferentiation ReferenceLocalResidual
open FinitePathGeometry ActualBoundaryDomain PrimeBinMembership
lemma prime_fact_of_hyp
    (hh : ∃ c A W : ℝ,0 < c /\ 0 < A /\ 1 < W /\ ∀ w : ℝ,W ≤ w->∀ u v : ℝ,1 / 2 ≤ u->u ≤ v->∀ l h : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,let t:=log p / log w
        if (if l then u ≤ t else u < t) /\ (if h then t ≤ v else t < v) then (p : ℝ)⁻¹ else 0) - (log v - log u)|
        ≤ A * exp (-c * sqrt (u * log w))) :
    PrimeInput7:=by
  obtain ⟨c,A,W,hc,hA,hW,h⟩:=hh
  refine ⟨c,A,W,hc,hA,hW,?_⟩
  intro w hw u v hu huv l k
  convert h w hw u v hu huv l k using 1
  unfold harmonicMass OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints.intervalGuard zzA
  congr! 5
lemma reference_product_lower [Fact ProductInput7] :
    ∃ w₀ : ℝ,1 < w₀ /\ ∀ w : ℝ,w₀ ≤ w->
      ∀ b : ℝ,2 ≤ b->∀ closed : Bool,1 / (4 * b) ≤ referenceProduct w b closed:=by
  obtain ⟨c,C,wP,hc,hC,hwP,hP⟩:=ew
  have oY : Tendsto (fun w=>C * primeError c w 2) atTop (𝓝 0):=by
    simpa only [pow_zero,mul_one] using dK C 0 hc
  obtain ⟨wE,hwE⟩:=eventually_atTop.mp (oY.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨wN,hwN⟩:=eventually_atTop.mp df
  refine ⟨max wP (max wE wN),hwP.trans_le (le_max_left _ _),?_⟩
  intro w hw b hb closed
  have hwp : wP ≤ w:=(le_max_left _ _).trans hw
  have hwe : wE ≤ w:=((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwn : wN ≤ w:=((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w:=hwP.trans_le hwp
  have hb0 : 0 < b:=by linarith
  have hD : 0 < normalization w / b:=div_pos (dT hw1) hb0
  have oo : |referenceProduct w b closed / (normalization w / b) - 1| ≤ 1 / 2:=by
    apply (hP w hwp b hb closed).trans
    apply le_trans (mul_le_mul_of_nonneg_left (fF hc.le hw1 hb) hC.le)
    exact hwE w hwe
  have cK : (1 / 2 : ℝ) ≤ referenceProduct w b closed / (normalization w / b):=by
    linarith [(abs_le.mp oo).1]
  have hm:=(le_div_iff₀ hD).mp cK
  have hn:=(hwN w hwn).1
  calc
    1 / (4 * b) = ((1 / 2 : ℝ) / b) / 2:=by ring
    _ ≤ (normalization w / b) / 2:=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hn hb0.le) (by norm_num)
    _ ≤ referenceProduct w b closed:=by linarith
lemma log_square_le_base {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ w : ℝ in atTop,K * (Real.log w) ^ 2 ≤ w:=by
  have h : (fun w : ℝ=>K * (Real.log w) ^ 2) =o[atTop] (fun w=>w):=by
    simpa only [Real.rpow_ofNat,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s:=1) (by norm_num)).const_mul_left K
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1),eventually_ge_atTop (0 : ℝ)] with w hw hw0
  simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hK (sq_nonneg _)),
    abs_of_nonneg hw0,one_mul] using hw
lemma ln {s s' : ℝ} (hs : 2 ≤ s) (hss' : s ≤ s') :
    2 * exp eulerMascheroniConstant * log (s' - 1) / s' -
      2 * exp eulerMascheroniConstant * log (s - 1) / s ≤
    exp eulerMascheroniConstant * (s' - s):=by
  have hs0 : 0 < s:=by linarith
  have hs'0 : 0 < s':=by linarith
  have hs1 : 1 ≤ s - 1:=by linarith
  have hs'1 : 1 ≤ s' - 1:=by linarith
  have fi' : 0 ≤ log (s' - 1):=log_nonneg hs'1
  have op : log (s' - 1) / s' ≤ log (s' - 1) / s:=
    div_le_div_of_nonneg_left fi' hs0 hss'
  have ju : log (s' - 1) - log (s - 1) ≤ (s' - s) / (s - 1):=by
    rw [← log_div (by linarith) (by linarith)]
    have h1:=log_le_sub_one_of_pos (div_pos (by linarith : 0 < s' - 1) (by linarith : 0 < s - 1))
    have h2 : (s' - 1) / (s - 1) - 1 = (s' - s) / (s - 1):=by
      field_simp [(show s - 1 ≠ 0 by linarith)]; ring
    linarith
  have lU : log (s' - 1) / s' - log (s - 1) / s ≤ (s' - s) / 2:=by
    have h1 : (log (s' - 1) - log (s - 1)) / s ≤ ((s' - s) / (s - 1)) / s:=
      div_le_div_of_nonneg_right ju hs0.le
    have h2 : ((s' - s) / (s - 1)) / s = (s' - s) / (s * (s - 1)):=by
      rw [div_div,mul_comm (s - 1) s]
    have h3 : (s' - s) / (s * (s - 1)) ≤ (s' - s) / 2:=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
    have h4 : log (s' - 1) / s - log (s - 1) / s = (log (s' - 1) - log (s - 1)) / s:=by ring
    linarith
  have hm:=mul_le_mul_of_nonneg_left lU (show 0 ≤ 2 * exp eulerMascheroniConstant by positivity)
  have hL : 2 * exp eulerMascheroniConstant * log (s' - 1) / s' -
      2 * exp eulerMascheroniConstant * log (s - 1) / s =
      2 * exp eulerMascheroniConstant * (log (s' - 1) / s' - log (s - 1) / s):=by ring
  have hR : 2 * exp eulerMascheroniConstant * ((s' - s) / 2) =
      exp eulerMascheroniConstant * (s' - s):=by ring
  linarith
lemma ob {i : Bool} {t : ℝ} (ht : t ≠ 0) :
    let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
      (fun _ g v=>1 + c * ∫ x in (1 : ℝ)..max 1 v,g (x - 1) / max 1 x) ⌈u⌉₊ u
    m0 i t = exp eulerMascheroniConstant / (t / 2) *
      (if i then d 1 (t / 2 - 1) + d (-1) (t / 2 - 1)
       else if t / 2 ≤ 2 then 0 else d 1 (t / 2 - 1) - d (-1) (t / 2 - 1)):=by
  intro d
  unfold m0
  dsimp only
  have kW : ∀ X : ℝ,(2 * exp eulerMascheroniConstant) * X / (2 * (t / 2)) =
      exp eulerMascheroniConstant / (t / 2) * X:=by
    intro X
    have ht2 : t / 2 ≠ 0:=by intro h; apply ht; linarith
    field_simp [ht2]
  cases i
  · simp only [Bool.false_eq_true,ite_false]
    split_ifs
    · ring
    · exact kW _
  · simp only [ite_true]
    exact kW _
lemma referenceProduct_eq_V {w z b' : ℝ} (hw : 1 < w) (hz : w ^ 2 ≤ z) (hb' : b' = log z / log w) :
    referenceProduct w b' true = V (P w z):=by
  have hw0 : 0 < w:=by linarith
  have hz0 : 0 < z:=(sq_pos_of_pos hw0).trans_le hz
  have nc : w ^ b' = z:=by rw [hb']; exact kE hw hz0
  unfold referenceProduct availableProduct V
  rw [nc]
  congr 1
  ext p
  rw [aS hz0.le true p,gP hw0.le hz0.le p]
  simp only [ite_true]
lemma residual_sum_bound {cR CR Wu KM w z b' r : ℝ}
    (hCR : 0 < CR) (hWu : 0 < Wu)
    (hw1 : 1 < w) (hz : w ^ 2 ≤ z) (hb' : b' = log z / log w) (hb'4 : 4 ≤ b')
    (fH' : 199 / 100 * b' ≤ r)
    (hRes : ∀ n : PrimeHistories.Node,dk n.side n.ratio->cO n->2 ≤ n.cutoff->
      cy n.side n.gap->
      |sourceResidual w n| ≤ CR * aT n.side n.ratio * (1 + log n.cutoff) * primeError cR w 2)
    (hW_le : ∀ i s,dk i s->aT i s ≤ Wu)
    (ke : ∑ s ∈ forest (zzA w) r (P (w ^ 2) z),|W s| ≤ KM * b') :
    |∑ s ∈ forest (zzA w) r (P (w ^ 2) z),W s * sourceResidual w (state w r z s)| ≤
      (KM * b') * (CR * Wu * (1 + log b') * primeError cR w 2):=by
  have hE:=dY cR w 2
  have lq'_nn : 0 ≤ 1 + log b':=by linarith [log_nonneg (show 1 ≤ b' by linarith)]
  have hpt : ∀ s ∈ forest (zzA w) r (P (w ^ 2) z),
      |W s * sourceResidual w (state w r z s)| ≤
        |W s| * (CR * Wu * (1 + log b') * primeError cR w 2):=by
    intro s hs
    obtain ⟨hval,mY,kY,hcut2,hcutb'⟩:=md hw1 hz hb' hb'4 fH' hs
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1:=hRes (state w r z s) hval mY hcut2 kY
    have h2:=hW_le _ _ hval
    have h3 : 1 + log (state w r z s).cutoff ≤ 1 + log b':=by
      linarith [log_le_log (by linarith) hcutb']
    have h4 : 0 ≤ 1 + log (state w r z s).cutoff:=by
      linarith [log_nonneg (show 1 ≤ (state w r z s).cutoff by linarith)]
    have hwt_nn : 0 ≤ aT (state w r z s).side (state w r z s).ratio:=(fT hval).le
    calc
      |sourceResidual w (state w r z s)|
          ≤ CR * aT (state w r z s).side (state w r z s).ratio *
            (1 + log (state w r z s).cutoff) * primeError cR w 2:=h1
      _ ≤ CR * Wu * (1 + log b') * primeError cR w 2:=by gcongr
  calc
    |∑ s ∈ forest (zzA w) r (P (w ^ 2) z),W s * sourceResidual w (state w r z s)|
        ≤ ∑ s ∈ forest (zzA w) r (P (w ^ 2) z),|W s * sourceResidual w (state w r z s)|:=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ forest (zzA w) r (P (w ^ 2) z),
          |W s| * (CR * Wu * (1 + log b') * primeError cR w 2):=Finset.sum_le_sum hpt
    _ = (∑ s ∈ forest (zzA w) r (P (w ^ 2) z),|W s|) *
          (CR * Wu * (1 + log b') * primeError cR w 2):=(Finset.sum_mul _ _ _).symm
    _ ≤ (KM * b') * (CR * Wu * (1 + log b') * primeError cR w 2):=
      mul_le_mul_of_nonneg_right ke (by positivity)
lemma boundary_sum_match {w z b' r CB : ℝ}
    (hw1 : 1 < w) (hz : w ^ 2 ≤ z) (hb' : b' = log z / log w) (hb'4 : 4 ≤ b')
    (fH' : 199 / 100 * b' ≤ r)
    (Y : ℝ) (ma : Y ≠ 0) (nb : log Y / log w + 2 - 1 / 100 = r)
    (hbnd_raw :
      let e:=fun p : ℕ=>log p / log w
      let P_b:=(Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ=>w ^ 2 < (p : ℝ) /\ (true = true \/ (p : ℝ) < w ^ b')
      let L:=(Icc (⌊w⌋₊ + 1) ⌊w ^ 2⌋₊).filter Nat.Prime
      let F (P : Fs ℕ) (i : Bool) (v : ℝ):=P.powerset.filter fun s=>∀ p ∈ s,let t:=s.filter (p ≤ ·)
        (if i then Odd t.card else Even t.card)->max (2 * e p) (e p + 2) ≤ v - ∑ q ∈ t,e q
      let a:=fun s : Fs ℕ=>(-1 : ℝ) ^ s.card / (∏ p ∈ s,(p : ℝ))
      let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
        (fun _ g v=>1 + c * ∫ t in (1 : ℝ)..max 1 v,g (t - 1) / max 1 t) ⌈u⌉₊ u
      let f (i : Bool) (s : ℝ):=exp eulerMascheroniConstant / s *
        (if i then d 1 (s - 1) + d (-1) (s - 1) else if s ≤ 2 then 0 else d 1 (s - 1) - d (-1) (s - 1))
      |∑ u ∈ F P_b false r,a u * (let t:=r - ∑ q ∈ u,e q; let i:=decide (Odd u.card)
        (∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2))| ≤ CB / b' ^ 2) :
    |rootSum w Y (P (w ^ 2) z)
      (fun i g=>lowPoly (zzA w) (P w (w ^ 2)) i g - V (P w (w ^ 2)) * m0 i g)| ≤
      CB / b' ^ 2:=by
  have hw0 : 0 < w:=by linarith
  have hz0 : 0 < z:=(sq_pos_of_pos hw0).trans_le hz
  have hwb' : w ^ b' = z:=by rw [hb']; exact kE hw1 hz0
  have pI : P (w ^ 2) z =
      (Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ=>w ^ 2 < (p : ℝ) /\ (true = true \/ (p : ℝ) < w ^ b'):=by
    ext p
    rw [hwb',gP (sq_nonneg w) hz0.le p]
    simp only [mem_filter,Nat.mem_primesLE,true_or,and_true]
    rw [Nat.le_floor_iff hz0.le]
    tauto
  have og : rootSum w Y (P (w ^ 2) z)
      (fun i g=>lowPoly (zzA w) (P w (w ^ 2)) i g - V (P w (w ^ 2)) * m0 i g) =
      let e:=fun p : ℕ=>log p / log w
      let P_b:=(Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ=>w ^ 2 < (p : ℝ) /\ (true = true \/ (p : ℝ) < w ^ b')
      let L:=(Icc (⌊w⌋₊ + 1) ⌊w ^ 2⌋₊).filter Nat.Prime
      let F (P : Fs ℕ) (i : Bool) (v : ℝ):=P.powerset.filter fun s=>∀ p ∈ s,let t:=s.filter (p ≤ ·)
        (if i then Odd t.card else Even t.card)->max (2 * e p) (e p + 2) ≤ v - ∑ q ∈ t,e q
      let a:=fun s : Fs ℕ=>(-1 : ℝ) ^ s.card / (∏ p ∈ s,(p : ℝ))
      let d (c u : ℝ):=Nat.rec (motive:=fun _=>ℝ->ℝ) (fun _=>1)
        (fun _ g v=>1 + c * ∫ t in (1 : ℝ)..max 1 v,g (t - 1) / max 1 t) ⌈u⌉₊ u
      let f (i : Bool) (s : ℝ):=exp eulerMascheroniConstant / s *
        (if i then d 1 (s - 1) + d (-1) (s - 1) else if s ≤ 2 then 0 else d 1 (s - 1) - d (-1) (s - 1))
      ∑ u ∈ F P_b false r,a u * (let t:=r - ∑ q ∈ u,e q; let i:=decide (Odd u.card)
        (∑ v ∈ F L i t,a v) - (∏ p ∈ L,(1 - (p : ℝ)⁻¹)) * f i (t / 2)):=by
    rw [eJ w Y ma (P (w ^ 2) z) (fun q hq=>(mem_filter.mp hq).2.pos),nb]
    unfold T
    dsimp only
    have mW : (P (w ^ 2) z).powerset.filter (A (fun p : ℕ=>log (p : ℝ) / log w) 0 r) =
        ((Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ=>w ^ 2 < (p : ℝ) /\ (true = true \/ (p : ℝ) < w ^ b')).powerset.filter
          (fun s : Fs ℕ=>∀ p : ℕ,p ∈ s->let t:=s.filter (p ≤ ·)
            (if false then Odd t.card else Even t.card)->
              max (2 * (log (p : ℝ) / log w)) (log (p : ℝ) / log w + 2) ≤ r - ∑ q ∈ t,log (q : ℝ) / log w):=by
      rw [← pI]
      ext s
      simp only [mem_filter,A,zero_add,Bool.false_eq_true,ite_false]
      apply and_congr_right; intro _
      refine forall_congr' fun (p : ℕ)=>forall_congr' fun _=>?_
      simp only [Nat.even_iff]
    apply Finset.sum_congr mW
    intro u hu
    have oI : u ∈ forest (zzA w) r (P (w ^ 2) z):=by
      rw [forest,show zzA w = (fun p : ℕ=>log (p : ℝ) / log w) from rfl,mW]
      exact hu
    have pz:=md hw1 hz hb' hb'4 fH' oI
    have kY:=pz.2.2.1
    have hgap2 : 2 ≤ (state w r z u).gap:=by
      cases hs : (state w r z u).side <;> simp only [hs,cy] at kY <;> linarith
    have pn : r - ∑ q ∈ u,log (q : ℝ) / log w ≠ 0:=by
      change (state w r z u).gap ≠ 0; linarith
    simp only [zero_add]
    apply congrArg (W u * ·)
    apply congrArg₂ (· - ·)
    · unfold lowPoly
      apply Finset.sum_congr _ (fun _ _=>rfl)
      ext s; simp [zzA,P]
    · exact congrArg (V (P w (w ^ 2)) * ·) (ob pn)
  rw [og]
  exact hbnd_raw
lemma moving_err_combine {S Vval b b' r w K η CB KM CR Wu E : ℝ}
    (hη : 0 < η) (hCB : 0 < CB) (hKM : 0 < KM) (hCR : 0 < CR) (hWu : 0 < Wu) (hE : 0 < E)
    (lD : 1 ≤ log w) (nN : 10 ≤ b) (pa : 24 * CB / η ≤ b)
    (nM : 9 * exp eulerMascheroniConstant / η ≤ b)
    (hb'_le_b : b' ≤ b) (ld' : b - b' ≤ 1 / b) (hb'_half : b / 2 ≤ b')
    (hb'_4 : 4 ≤ b') (lq' : log b' ≤ log w) (hb_hi : b ≤ K * (log w) ^ 2)
    (fH : 2 ≤ r / b) (kr : r / b ≤ 11 / 5)
    (lI : 1 / (4 * b') ≤ Vval)
    (hpoly_le : 8 * KM * CR * Wu * K ^ 2 * (log w) ^ 5 * E ≤ η / 3)
    (jE : S ≤ Vval * (2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b')) +
      CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E)) :
    S ≤ (2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b) + η) * Vval:=by
  have hb0 : 0 < b:=by linarith only [nN]
  have hb'_pos : 0 < b':=by linarith only [hb'_4]
  have pb : 0 < Vval:=lt_of_lt_of_le (by positivity) lI
  have nh : 1 ≤ 4 * b' * Vval:=by
    have:=(div_le_iff₀ (by positivity : 0 < 4 * b')).mp lI
    linarith only [this]
  have pE : 4 * CB / b' ≤ η / 3:=by
    have h1 : 4 * CB / b' ≤ 8 * CB / b:=by
      rw [div_le_div_iff₀ hb'_pos hb0]; nlinarith only [hb'_half,hCB]
    have h2 : 8 * CB / b ≤ η / 3:=by
      rw [div_le_iff₀ hb0]
      have:=(div_le_iff₀ hη).mp pa
      linarith only [this]
    linarith only [h1,h2]
  have pD : 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E)) ≤ η / 3:=by
    have hb'sq : b' ^ 2 ≤ K ^ 2 * (log w) ^ 4:=by
      have h1 : b' ≤ K * (log w) ^ 2:=hb'_le_b.trans hb_hi
      nlinarith only [mul_self_le_mul_self hb'_pos.le h1]
    have hL : 1 + log b' ≤ 2 * log w:=by linarith only [lq',lD]
    have pu : 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E)) ≤
        8 * KM * CR * Wu * K ^ 2 * (log w) ^ 5 * E:=by
      have h1 : b' ^ 2 * (1 + log b') ≤ (K ^ 2 * (log w) ^ 4) * (2 * log w):=by
        calc
          b' ^ 2 * (1 + log b') ≤ b' ^ 2 * (2 * log w):=mul_le_mul_of_nonneg_left hL (sq_nonneg _)
          _ ≤ (K ^ 2 * (log w) ^ 4) * (2 * log w):=mul_le_mul_of_nonneg_right hb'sq (by positivity)
      have h2:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * KM * CR * Wu by positivity)) hE.le
      linarith only [h2]
    exact pu.trans hpoly_le
  have pC : 2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b') -
      2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b) ≤ η / 3:=by
    have hr0 : 0 ≤ r:=by
      have:=(le_div_iff₀ hb0).mp fH
      linarith only [this,hb0]
    have pq : r / b ≤ r / b':=div_le_div_of_nonneg_left hr0 hb'_pos hb'_le_b
    have eC:=ln fH pq
    have oh : r / b' - r / b ≤ 3 / b:=by
      have heq : r / b' - r / b = (r / b) * ((b - b') / b'):=by
        field_simp [hb0.ne',hb'_pos.ne']
      have h1 : (b - b') / b' ≤ (1 / b) / (b / 2):=by
        calc
          (b - b') / b' ≤ (1 / b) / b':=div_le_div_of_nonneg_right ld' hb'_pos.le
          _ ≤ (1 / b) / (b / 2):=div_le_div_of_nonneg_left (by positivity) (by positivity) hb'_half
      have h2 : (1 / b) / (b / 2) = 2 / b ^ 2:=by field_simp [hb0.ne']
      have h3 : (r / b) * ((b - b') / b') ≤ (11 / 5) * (2 / b ^ 2):=by
        apply mul_le_mul kr (by linarith only [h1,h2]) (div_nonneg (by linarith only [hb'_le_b]) hb'_pos.le) (by norm_num)
      have h4 : (11 / 5 : ℝ) * (2 / b ^ 2) ≤ 3 / b:=by
        rw [show (11 / 5 : ℝ) * (2 / b ^ 2) = 22 / (5 * b ^ 2) by ring,
          div_le_div_iff₀ (by positivity) hb0]
        nlinarith only [nN]
      linarith only [heq,h3,h4]
    have pL : exp eulerMascheroniConstant * (3 / b) ≤ η / 3:=by
      rw [show exp eulerMascheroniConstant * (3 / b) = 3 * exp eulerMascheroniConstant / b by ring,
        div_le_iff₀ hb0]
      have:=(div_le_iff₀ hη).mp nM
      linarith only [this]
    calc
      2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b') -
          2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b)
          ≤ exp eulerMascheroniConstant * (r / b' - r / b):=eC
      _ ≤ exp eulerMascheroniConstant * (3 / b):=
        mul_le_mul_of_nonneg_left oh (exp_pos _).le
      _ ≤ η / 3:=pL
  have ny : CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E) ≤
      (4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval:=by
    have hnn : 0 ≤ CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E):=by
      have hL : 0 ≤ 1 + log b':=by linarith only [log_nonneg (show 1 ≤ b' by linarith only [hb'_4])]
      positivity
    have kR:=mul_le_mul_of_nonneg_left nh hnn
    have heq : (CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E)) * (4 * b' * Vval) =
        (4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval:=by
      field_simp [hb'_pos.ne']
    linarith only [kR,heq]
  calc
    S ≤ Vval * (2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b')) +
        (4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval:=by
      linarith only [jE,ny]
    _ = (2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b') +
        4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval:=by ring
    _ ≤ (2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b) + η) * Vval:=by
      apply mul_le_mul_of_nonneg_right _ pb.le
      linarith only [pE,pD,pC]
end H3MoveH2
theorem aC :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2:=by
  open Filter Finset Real OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
    OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
    OAI.Erdos970.ErdosPrimeInputs.MertensStrong
    SourceBandCancellation SourceBandCancellation.NodeBridge
    ReferenceMertens ReferenceProductsBasics ReferenceProductErrors ReferenceSourcePrimeSets
    ReferenceProductErrorBounds ReferenceLogScale ReferenceResidualPointwise
    ReferenceResidualSum ReferenceDifferentiation ReferenceLocalResidual
    FinitePathGeometry ActualBoundaryDomain in
  intro hHarm jb hBnd K η hK hη
  have : Fact PrimeInput7:=⟨H3MoveH2.prime_fact_of_hyp hHarm⟩
  have : Fact ProductInput7:=⟨jb⟩
  obtain ⟨CB,NB,WB,hCB,hBnd'⟩:=hBnd
  obtain ⟨cR,CR,wR,hcR,hCR,hwR,hRes⟩:=go
  obtain ⟨Wu,hWu,hW_le⟩:=iI
  obtain ⟨KM,wM,hKM,hwM,ke⟩:=ki (H3MoveH2.prime_fact_of_hyp hHarm)
  obtain ⟨wV,hwV,hV_lo⟩:=H3MoveH2.reference_product_lower
  obtain ⟨wS,hwS⟩:=eventually_atTop.mp (H3MoveH2.log_square_le_base hK.le)
  have oY:=dK (8 * KM * CR * Wu * K ^ 2) 5 hcR
  obtain ⟨wE,hwE⟩:=eventually_atTop.mp
    (oY.eventually (eventually_le_nhds (show (0 : ℝ) < η / 3 by linarith)))
  let N0 : ℝ:=max (max (max (NB + 1) 10) (24 * CB / η)) (9 * exp eulerMascheroniConstant / η)
  let W0 : ℝ:=max (max (max WB (max wR wM)) (max wV (max wS wE))) (exp 1)
  refine ⟨N0,W0,?_⟩
  intro w hw m hm_pr b hb_lo hb_hi r fH kr P_target e_target F_target
  have hwB : WB ≤ w:=le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hw
  have hwR' : wR ≤ w:=le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hw
  have hwM' : wM ≤ w:=le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hw
  have hwV' : wV ≤ w:=le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hw
  have hwS' : wS ≤ w:=le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hw
  have hwE' : wE ≤ w:=le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hw
  have ow : exp 1 ≤ w:=le_trans (le_max_right _ _) hw
  have lD : 1 ≤ log w:=by simpa only [log_exp] using log_le_log (exp_pos 1) ow
  have hw1 : 1 < w:=lt_of_lt_of_le (by linarith [add_one_le_exp (1 : ℝ)]) ow
  have hw0 : 0 < w:=by linarith
  have js : 0 < log w:=by linarith
  have hbNB : NB + 1 ≤ b:=le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hb_lo
  have nN : 10 ≤ b:=le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hb_lo
  have pa : 24 * CB / η ≤ b:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb_lo
  have nM : 9 * exp eulerMascheroniConstant / η ≤ b:=le_trans (le_max_right _ _) hb_lo
  have hb0 : 0 < b:=by linarith
  have mx : (0 : ℝ) < m:=by exact_mod_cast hm_pr.pos
  have my : b ≤ log (m : ℝ):=by
    have heq : log (m : ℝ) = b * log w:=by
      dsimp [b]; exact (div_mul_cancel₀ _ js.ne').symm
    nlinarith
  have hm_ge_b1 : b + 1 ≤ (m : ℝ):=by
    have h1:=exp_le_exp.mpr my
    rw [exp_log mx] at h1
    linarith [add_one_le_exp b]
  let z : ℝ:=((m - 1 : ℕ) : ℝ)
  have pk : z = (m : ℝ) - 1:=by
    dsimp [z]; rw [Nat.cast_sub hm_pr.one_le,Nat.cast_one]
  have oc : b ≤ z:=by linarith
  have hz0 : 0 < z:=by linarith
  have nD : ⌊z⌋₊ = m - 1:=by
    dsimp [z]; exact Nat.floor_natCast (m - 1)
  let b' : ℝ:=log z / log w
  have hb'_le_b : b' ≤ b:=by
    dsimp [b',b]
    exact div_le_div_of_nonneg_right (log_le_log hz0 (by linarith)) js.le
  have ld' : b - b' ≤ 1 / b:=by
    have ju : b - b' = log ((m : ℝ) / z) / log w:=by
      dsimp [b,b']
      rw [← sub_div,← log_div mx.ne' hz0.ne']
    have om : log ((m : ℝ) / z) ≤ 1 / z:=by
      have h1:=log_le_sub_one_of_pos (div_pos mx hz0)
      have h2 : (m : ℝ) / z - 1 = 1 / z:=by
        rw [pk]; field_simp [(show (m : ℝ) - 1 ≠ 0 by linarith)]; ring
      linarith
    have h1 : log ((m : ℝ) / z) / log w ≤ (1 / z) / log w:=
      div_le_div_of_nonneg_right om js.le
    have h2 : (1 / z) / log w ≤ 1 / z:=div_le_self (by positivity) lD
    have h3 : 1 / z ≤ 1 / b:=one_div_le_one_div_of_le hb0 oc
    linarith
  have hb'_ge_sub1 : b - 1 ≤ b':=by
    have : 1 / b ≤ 1:=(div_le_one hb0).mpr (by linarith)
    linarith
  have hb'_NB : NB ≤ b':=by linarith
  have hb'_4 : 4 ≤ b':=by linarith
  have hb'_pos : 0 < b':=by linarith
  have hb'_half : b / 2 ≤ b':=by linarith
  have or : b ≤ w:=hb_hi.trans (hwS w hwS')
  have lq'_le_logw : log b' ≤ log w:=log_le_log hb'_pos (hb'_le_b.trans or)
  have hr_ge_2b : 2 * b ≤ r:=(le_div_iff₀ hb0).mp fH
  have hr_le_115b : r ≤ (11 / 5 : ℝ) * b:=(div_le_iff₀ hb0).mp kr
  have fH' : 199 / 100 * b' ≤ r:=by linarith
  have kr' : r ≤ 23 / 10 * b':=by
    have hinv : 1 / b ≤ 1 / 10:=one_div_le_one_div_of_le (by norm_num) nN
    have h22 : 22 * b ≤ 23 * b':=by linarith
    linarith
  have iQ : w ^ 2 ≤ z:=by
    have h1 : w ^ (2 : ℝ) ≤ w ^ b':=Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)
    rw [Real.rpow_two,kE hw1 hz0] at h1
    exact h1
  let Y : ℝ:=exp ((r - 2 + 1 / 100) * log w)
  have ma : Y ≠ 0:=(exp_pos _).ne'
  have nb : log Y / log w + 2 - 1 / 100 = r:=by
    dsimp [Y]
    rw [log_exp,mul_div_cancel_right₀ _ js.ne']
    ring
  let main : ℝ:=2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b')
  have nB : parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main:=by
    have cK : (state w r z ∅).ratio = r / b':=by simp [state,gapS,cutPrime,b']
    have no : (state w r z ∅).side = .even:=by simp [state,bD]
    rw [no,cK,parentBenchmark]
    have pW : r / b' ≤ 4:=(div_le_iff₀ hb'_pos).mpr (by linarith)
    split_ifs with h
    · rfl
    · rw [← LinearSieveFunctions.startingExtension_eq_f _ (le_of_lt (lt_of_not_ge h)) pW]
      rfl
  have hwr:=jS w Y z 1 hw1 iQ ma m0 main kN (by
    simpa only [nb] using nB)
  simp only [one_pow,one_mul,nb] at hwr
  have na : P w z = P_target:=by
    ext p
    rw [gP hw0.le hz0.le p]
    simp only [P_target,mem_filter,Nat.mem_primesLE]
    rw [← Nat.le_floor_iff hz0.le,nD]
    tauto
  have lA : rootSum w Y (P w z) (fun _ _=>1) =
      ∑ s ∈ F_target,(-1 : ℝ) ^ s.card / ∏ p ∈ s,(p : ℝ):=by
    rw [eJ w Y ma (P w z) (fun q hq=>(mem_filter.mp hq).2.pos),nb]
    simp only [T,mul_one,na]
    apply Finset.sum_congr _ (fun _ _=>rfl)
    ext s
    simp only [mem_filter,A,F_target,e_target,zero_add]
    apply and_congr_right; intro _
    refine forall_congr' fun p=>forall_congr' fun _=>?_
    simp only [Nat.even_iff]
  have nK:=H3MoveH2.boundary_sum_match hw1 iQ rfl hb'_4 fH' Y ma nb
    (hBnd' w b' r true hwB hb'_NB lq'_le_logw fH' kr')
  have np:=H3MoveH2.residual_sum_bound hCR hWu hw1 iQ rfl hb'_4 fH'
    (hRes w hwR') hW_le (ke w z b' r hwM' iQ rfl (by linarith only [hb'_4]))
  have lI : 1 / (4 * b') ≤ V (P w z):=by
    rw [← H3MoveH2.referenceProduct_eq_V hw1 iQ rfl]
    exact hV_lo w hwV' b' (by linarith only [hb'_4]) true
  have jE : ∑ s ∈ F_target,(-1 : ℝ) ^ s.card / ∏ p ∈ s,(p : ℝ) ≤
      V (P w z) * main + CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * primeError cR w 2):=by
    have h1:=(abs_le.mp nK).2
    have h2:=(abs_le.mp np).2
    rw [← lA]
    linarith only [hwr,h1,h2]
  have ng : V (P w z) = ∏ p ∈ P_target,(1 - (p : ℝ)⁻¹):=by
    rw [na]; rfl
  rw [← ng]
  exact H3MoveH2.moving_err_combine hη hCB hKM hCR hWu (dY cR w 2) lD nN pa nM
    hb'_le_b ld' hb'_half hb'_4 lq'_le_logw hb_hi fH kr lI (hwE w hwE') jE
end OMACombCase2
namespace OMACombCase3
open Filter Finset Real
open scoped Topology
namespace MaierPomeranceH3
lemma weight_limit :
    Tendsto (fun z : ℝ=>log z / (log (log z))^2) atTop atTop:=by
  have h : Tendsto (fun x : ℝ=>log x ^ 2 / x) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (pow_pos (log_pos hx) _) (by linarith)
  simpa [Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp h).comp tendsto_log_atTop
lemma allow_last_factor {s m : ℝ} (hs : 2 ≤ s)
    (hm : 1000*(2*exp eulerMascheroniConstant+1) ≤ m) :
    2*exp eulerMascheroniConstant*log (s-1)/s+1/1000 ≤
      (2*exp eulerMascheroniConstant*log (s-1)/s+1/500)*(1-m⁻¹):=by
  let a:=2*exp eulerMascheroniConstant*log (s-1)/s
  change a+1/1000 ≤ (a+1/500)*(1-m⁻¹)
  have he:=exp_pos eulerMascheroniConstant
  have hl : log (s-1) ≤ s:=by
    linarith [log_le_sub_one_of_pos (show 0 < s-1 by linarith)]
  have ha : a ≤ 2*exp eulerMascheroniConstant:=
    (div_le_iff₀ (by linarith : 0 < s)).2
      (mul_le_mul_of_nonneg_left hl (by positivity))
  have nz : 0 < m:=by linarith
  have oo : (a+1/500)/m ≤ 1/1000:=(div_le_iff₀ nz).2 (by linarith)
  rw [div_eq_mul_inv] at oo
  linarith only [oo]
lemma weight_nonneg (S : Fs ℕ) (hS : ∀ p ∈ S,Nat.Prime p) :
    0 ≤ ∏ p ∈ S,(1-(p:ℝ)⁻¹):=by
  apply prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ p:=by exact_mod_cast (hS p hp).one_le
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
end MaierPomeranceH3
theorem aB : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3:=by
  classical
  intro premise K b hK hb
  obtain ⟨N,W,h⟩:=premise (b*K) (1/1000) (mul_pos (by linarith) hK) (by norm_num)
  let aT:=fun z : ℝ=>log z / (log (log z))^2
  have hw : Tendsto aT atTop atTop:=MaierPomeranceH3.weight_limit
  have hg : Tendsto (fun z=>K*(log (aT z))^2) atTop atTop:=
    (tendsto_const_mul_pow_atTop (by decide : 2 ≠ 0) hK).comp (tendsto_log_atTop.comp hw)
  filter_upwards [hw.eventually_ge_atTop W,hw.eventually_gt_atTop 1,
    hw.eventually_ge_atTop (1000*(2*exp eulerMascheroniConstant+1)),
    hg.eventually_ge_atTop N] with z hwW hw1 hwlarge hN
  let w:=aT z
  let P:=(Icc (⌊w⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  let Q:=(range (⌊w⌋₊+1)).filter Nat.Prime
  let v:=fun S : Fs ℕ=>∏ p ∈ S,(1-(p:ℝ)⁻¹)
  let e:=fun p : ℕ=>log p / log w
  dsimp only
  intro m hm hlo hhi r hr ht
  have hmP:=mem_filter.mp (show m ∈ P from hm)
  obtain ⟨hmw,hmz⟩:=mem_Icc.mp hmP.1
  have hp:=hmP.2
  have fi : 0 < log w:=log_pos hw1
  have nz : (0:ℝ) < m:=by exact_mod_cast hp.pos
  have ov : 0 ≤ w:=by change 0 ≤ aT z; linarith
  have hwm : w < (m:ℝ):=(Nat.floor_lt ov).mp (by omega)
  have pX : K*(log w)^2 ≤ e m:=by
    apply (le_div_iff₀ fi).mpr
    calc
      K*(log w)^2*log w = K*(log w)^3:=by ring
      _ ≤ log m:=by simpa using log_le_log (exp_pos _) hlo
  have pY : e m ≤ b*K*(log w)^2:=by
    apply (div_le_iff₀ fi).mpr
    calc
      log m ≤ b*K*(log w)^3:=by simpa using log_le_log nz hhi
      _ = b*K*(log w)^2*log w:=by ring
  let R:=P.filter (· < m)
  have hR : (Nat.primesLE (m-1)).filter (fun p : ℕ=>w < (p:ℝ)) = R:=by
    ext p
    simp only [R,P,mem_filter,Nat.mem_primesLE,mem_Icc,← Nat.floor_lt ov]
    have:=hp.pos
    by_cases aJ : p.Prime <;> simp [aJ]
    omega
  let U:=R.powerset.filter fun s=>∀ p∈s,let A:=s.filter (p ≤ ·)
    Even A.card->max (2*e p) (e p+2) ≤ r-∑ q∈A,e q
  let a:=2*exp eulerMascheroniConstant*log (r/e m-1)/(r/e m)
  have hs:=h w hwW m hp (le_trans hN pX) pY r hr ht
  dsimp only at hs
  rw [hR] at hs
  change (∑ s∈U,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤ (a+1/1000)*v R at hs
  change v Q*(∑ s∈U,(-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))) ≤ (a+1/500)*v (Nat.primesLE m)
  have pZ : Disjoint Q R:=by
    apply disjoint_left.mpr
    intro p hq hR'
    have hq':=mem_range.mp (mem_filter.mp hq).1
    have hp':=(mem_Icc.mp (mem_filter.mp (mem_filter.mp hR').1).1).1
    omega
  have fh : Nat.primesLE m = insert m (Q ∪ R):=by
    ext p
    simp only [Nat.mem_primesLE,mem_insert,mem_union,Q,R,P,mem_filter,mem_range,
      mem_Icc]
    by_cases heq : p = m
    · subst p
      simp [hp]
    · by_cases aJ : p.Prime <;> simp [aJ,heq]
      omega
  have gD : m ∉ Q ∪ R:=by
    simp only [Q,R,P,mem_union,mem_filter,mem_range,mem_Icc]
    omega
  have hv : v (Nat.primesLE m) = (1-(m:ℝ)⁻¹)*(v Q*v R):=by
    simp only [fh,v,prod_insert gD,prod_union pZ]
  have oz : 0 ≤ v Q:=MaierPomeranceH3.weight_nonneg Q fun p hq=>(mem_filter.mp hq).2
  have pr : 0 ≤ v R:=MaierPomeranceH3.weight_nonneg R fun p hpr=>
    (mem_filter.mp (mem_filter.mp hpr).1).2
  have hc : a+1/1000 ≤ (a+1/500)*(1-(m:ℝ)⁻¹):=
    MaierPomeranceH3.allow_last_factor hr (le_trans hwlarge hwm.le)
  rw [hv]
  calc
    _ ≤ v Q*((a+1/1000)*v R):=mul_le_mul_of_nonneg_left hs oz
    _ = (a+1/1000)*(v Q*v R):=by ring
    _ ≤ ((a+1/500)*(1-(m:ℝ)⁻¹))*(v Q*v R):=
      mul_le_mul_of_nonneg_right hc (mul_nonneg oz pr)
    _ = _:=by ring
end OMACombCase3
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4:=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.main OMACombCase1.aD OMACombCase2.aC OMACombCase3.aB
