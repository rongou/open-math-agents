import OMAReductions.R_Green14_W_3_19_R3
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
namespace OMA.R_Green14_W_3_19_R3_H3_R1
def dh (mask:ℕ) (w:ℕ->Bool):Prop:=
  w 0=true/\w 348=true/\
  (∀ x:ℕ,0<x->x<348->w x=true->mask.testBit (x%19)=true)/\
  (∀ a d:ℕ,0<d->a+2*d<349->
    ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))/\
  (∀ a d:ℕ,0<d->a+18*d<349->
    ∃ t:Fin 19,w (a+t.val*d)=true)
def H1:Prop:=
  ∀ mask ∈ ([1342,12350,131390]:List ℕ),∀ w,dh mask w->False
def H2:Prop:=
  ∀ w,dh 25662 w->w 192=true->False
def H3:Prop:=
  ∀ w,dh 25662 w->w 192=false->w 162=true->False
def H4:Prop:=
  ∀ w,dh 25662 w->w 192=false->w 162=false->False
theorem main:H1->H2->H3->H4->OMA.R_Green14_W_3_19_R3.H3:=by
  intro three firstRed secondRed bothBlue mask membership w first last supported noRed hits
  have db:dh mask w:=⟨first,last,supported,noRed,hits⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl
  · exact three _ (by simp) w db
  · exact three _ (by simp) w db
  · cases color192:w 192 with
    | false=>
      cases color162:w 162 with
      | false=>exact bothBlue w db color192 color162
      | true=>exact secondRed w db color192 color162
    | true=>exact firstRed w db color192
  · exact three _ (by simp) w db
end OMA.R_Green14_W_3_19_R3_H3_R1
namespace OMACombCase1
namespace Green14W319R3H3
open OMA.R_Green14_W_3_19_R3 (single_bit packed_ban packed_row_hit)
open scoped Classical
theorem dx {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->¬(w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (b0:ℕ) (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (cert :
      let bit (x:ℕ):=Nat.shiftLeft 1 x
      let dv:ℕ:=(1 <<< 349)-1
      let ba (v:(ℕ × ℕ × ℕ × ℕ)) (i:ℕ):(ℕ × ℕ × ℕ × ℕ):=
        (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
         if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
         if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
      let bk (v:(ℕ × ℕ × ℕ × ℕ)) (i:ℕ):=
        let raw:=(((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
          ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
        raw ^^^ (raw &&& bit i)
      let ca (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ):(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ):=
        ((ba s.1.1 x,s.1.2 ||| bit x),(s.2 ||| bk s.1.1 x) &&& dv)
      let bw (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ):(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ):=(s.1,s.2 ||| bit x)
      let bx (b:ℕ):(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=
        [((ba (ba (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
      let bi (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d:ℕ):(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=
        if 0<d/\a+18*d<349 then
          let row:=(((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
          let cn:=row ^^^ (row &&& s.2)
          if cn=0 then tail
          else if cn=bit (Nat.log2 cn) then ca s (Nat.log2 cn) :: tail
          else s::tail
        else s::tail
      let cb (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token:ℕ):(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=
        match stack with
        | []=>[]
        | s::tail=>
          if token<7000 then bi s tail (token%349) (token/349)
          else ca s (token-7000) :: bw s (token-7000) :: tail
      let run (n code:ℕ) (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))):=
        Nat.rec (motive:=fun _=>ℕ->(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))->(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
          (fun _ s=>s) (fun _ bo c s=>bo (c >>> 13) (cb s (c%8192))) n code stack
      let dj (rs:List ℕ) (b:ℕ):(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ):=
        ((rs.foldl ba (0,0,0,0),rs.foldl (fun v i=>v ||| bit i) 0),b)
      ∀ P:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))->Prop,P (bx b0)->
      (∀ n c s,P s->P (run n c s))->P []):False:=by
  let bit (x:ℕ):=Nat.shiftLeft 1 x
  let dv:ℕ:=(1 <<< 349)-1
  let ba (v:(ℕ × ℕ × ℕ × ℕ)) (i:ℕ):(ℕ × ℕ × ℕ × ℕ):=
    (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
     if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1,
     if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2))
  let bk (v:(ℕ × ℕ × ℕ × ℕ)) (i:ℕ):=
    let raw:=(((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
      ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1)/2))
    raw ^^^ (raw &&& bit i)
  let ca (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ):(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ):=
    ((ba s.1.1 x,s.1.2 ||| bit x),(s.2 ||| bk s.1.1 x) &&& dv)
  let bw (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ):(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ):=(s.1,s.2 ||| bit x)
  let bx (b:ℕ):(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=
    [((ba (ba (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
  let bi (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d:ℕ):(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=
    if 0<d/\a+18*d<349 then
      let row:=(((1 <<< (19*d))-1)/((1 <<< d)-1)) <<< a
      let cn:=row ^^^ (row &&& s.2)
      if cn=0 then tail
      else if cn=bit (Nat.log2 cn) then ca s (Nat.log2 cn) :: tail
      else s::tail
    else s::tail
  let cb (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (token:ℕ):(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=
    match stack with
    | []=>[]
    | s::tail=>
      if token<7000 then bi s tail (token%349) (token/349)
      else ca s (token-7000) :: bw s (token-7000) :: tail
  let run (n code:ℕ) (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))):=
    Nat.rec (motive:=fun _=>ℕ->(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))->(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)))
      (fun _ s=>s) (fun _ bo c s=>bo (c >>> 13) (cb s (c%8192))) n code stack
  let dj (rs:List ℕ) (b:ℕ):(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ):=
    ((rs.foldl ba (0,0,0,0),rs.foldl (fun v i=>v ||| bit i) 0),b)
  let red (x:ℕ):=x<349/\w x=true
  have eg:∀ x d:ℕ,0<d->¬(red x/\red (x+d)/\red (x+2*d)):=by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩
  let bt (b:ℕ):=∀ j:ℕ,b.testBit j=true->¬red j
  let bq (v:ℕ × ℕ × ℕ × ℕ):=
    (∀ t:ℕ,v.1.testBit t=true->t≤348/\red (348-t))/\
    (∀ t:ℕ,v.2.1.testBit t=true->∃ k,t=2*k/\red k)/\
    (∀ t:ℕ,v.2.2.1.testBit t=true->red (2*t))/\
    (∀ t:ℕ,v.2.2.2.testBit t=true->red (2*t+1))
  let cf (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=bq s.1.1/\bt s.2
  let bn (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))):=∃ s ∈ stack,cf s
  have co {x y:ℕ} (hx:bt x) (hy:bt y):bt (x ||| y):=by
    intro j hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    exact hj.elim (hx j) (hy j)
  have cv (v k j:ℕ):(v ||| bit k).testBit j=true ↔ v.testBit j=true\/k=j:=by
    change (v ||| ((1:ℕ) <<< k)).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  have cc (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bq (ba v i):=by
    have cg:=hi.1
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.1 _ h
      · exact ⟨by omega,by rwa [show 348-(348-i)=i by omega]⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.2.1 _ h
      · exact ⟨i,rfl,hi⟩
    · intro t ht
      by_cases ev:i%2=0
      · change (if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1).testBit t=true at ht
        rw [if_pos ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.1 _ present
        · rwa [show 2*(i/2)=i by omega]
      · exact hv.2.2.1 t (by simpa only [ba,if_neg ev] using ht)
    · intro t ht
      by_cases ev:i%2=0
      · exact hv.2.2.2 t (by simpa only [ba,if_pos ev] using ht)
      · change (if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2)).testBit t=true at ht
        rw [if_neg ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.2 _ present
        · rwa [show 2*(i/2)+1=i by omega]
  have de (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bt (bk v i):=by
    intro j hj
    simp only [bk,Nat.testBit_xor,Nat.testBit_and,bit] at hj
    change _=_ at hj
    rw [show (Nat.shiftLeft 1 i).testBit j=decide (i=j) from single_bit i j] at hj
    by_cases eq:i=j
    · simp [eq] at hj
    · simp only [decide_eq_false eq,Bool.and_false,Bool.xor_false] at hj
      exact packed_ban eg 348 _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hi (Ne.symm eq) hj
  have ce (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:red x):cf (ca s x):=by
    refine ⟨cc s.1.1 ok.1 x hr,?_⟩
    intro j hj
    change ((s.2 ||| bk s.1.1 x) &&& dv).testBit j=true at hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact co ok.2 (de s.1.1 ok.1 x hr) j hj.1
  have cd (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:¬red x):cf (bw s x):=by
    refine ⟨ok.1,co ok.2 ?_⟩
    intro j hj
    change ((1:ℕ) <<< x).testBit j=true at hj
    rw [single_bit,decide_eq_true_eq] at hj
    exact hj ▸ hr
  have hit (a d:ℕ) (hd:0<d) (cg:a+18*d<349):∃ t:Fin 19,red (a+t.val*d):=by
    obtain ⟨t,ht⟩:=hit19 a d hd cg
    have le:=Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have dq (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d:ℕ) (live:bn (s::tail)) :
      bn (bi s tail a d):=by
    unfold bi
    split <;> rename_i cg
    · dsimp only
      rcases live with ⟨t,mem,ok⟩
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        obtain ⟨j,hj,hr⟩:=packed_row_hit hit ok.2 cg.1 cg.2
        split <;> rename_i shape
        · rw [shape] at hj
          simp at hj
        · split <;> rename_i sing
          · rw [sing] at hj
            change ((1:ℕ) <<< _).testBit j=true at hj
            rw [single_bit,decide_eq_true_eq] at hj
            exact ⟨_,List.mem_cons_self,ce s _ ok (hj.symm ▸ hr)⟩
          · exact ⟨s,List.mem_cons_self,ok⟩
      · split
        · exact ⟨t,mem,ok⟩
        · split <;> exact ⟨t,List.mem_cons_of_mem _ mem,ok⟩
    · exact live
  have da (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (c:ℕ) (live:bn s):bn (cb s c):=by
    cases s with
    | nil=>exact live
    | cons h tail=>
      by_cases row:c<7000
      · simpa only [cb,if_pos row] using dq h tail (c%349) (c/349) live
      · simp only [cb,if_neg row]
        obtain ⟨v,hv,ok⟩:=live
        rcases List.mem_cons.mp hv with eq|inTail
        · subst v
          by_cases pr:red (c-7000)
          · exact ⟨_,List.mem_cons_self,ce h _ ok pr⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,cd h _ ok pr⟩
        · exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail),ok⟩
  have af (n code:ℕ) (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (h:bn s):bn (run n code s):=by
    induction n generalizing code s with
    | zero=>exact h
    | succ n ih=>
      exact ih _ _ (da _ _ h)
  have dw:bn (bx b0):=by
    refine ⟨_,List.mem_cons_self,?_,?_⟩
    · apply cc _ _ 348 ⟨by decide,last⟩
      apply cc _ _ 0 ⟨by decide,first⟩
      simp [bq]
    · intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have ed:=cert bn dw af
  simp [bn] at ed
abbrev bd:=ℕ × ℕ × ℕ × ℕ
abbrev ab:=(bd × ℕ) × ℕ
def bit (x:ℕ):ℕ:=Nat.shiftLeft 1 x
def dv:ℕ:=(1 <<< 349)-1
def ba (v:bd) (i:ℕ):bd:=
  (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
   if i%2=0 then v.2.2.1 ||| bit (i / 2) else v.2.2.1,
   if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i / 2))
def bk (v:bd) (i:ℕ):ℕ:=
  let raw:=(((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
    ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1) / 2))
  raw ^^^ (raw &&& bit i)
def ca (s:ab) (x:ℕ):ab:=
  ((ba s.1.1 x,s.1.2 ||| bit x),(s.2 ||| bk s.1.1 x) &&& dv)
def bw (s:ab) (x:ℕ):ab:=
  (s.1,s.2 ||| bit x)
def bx (b:ℕ):List ab:=
  [((ba (ba (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)]
def bi (s:ab) (tail:List ab) (a d:ℕ):List ab:=
  if 0<d/\a+18*d<349 then
    let row:=(((1 <<< (19*d))-1) / ((1 <<< d)-1)) <<< a
    let cn:=row ^^^ (row &&& s.2)
    if cn=0 then tail
    else if cn=bit (Nat.log2 cn) then ca s (Nat.log2 cn) :: tail
    else s :: tail
  else s :: tail
def cb (stack:List ab) (token:ℕ):List ab:=
  match stack with
  | []=>[]
  | s :: tail=>
    if token<7000 then bi s tail (token%349) (token / 349)
    else ca s (token-7000) :: bw s (token-7000) :: tail
def run (n code:ℕ) (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab->List ab)
    (fun _ s=>s) (fun _ bo c s=>bo (c >>> 13) (cb s (c%8192))) n code stack
def dj (rs:List ℕ) (b:ℕ):ab:=
  ((rs.foldl ba (0,0,0,0),rs.foldl (fun v i=>v ||| bit i) 0),b)
theorem bz {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (bu:∀ P:List ab->Prop,P (bx b0)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=by
  apply dx no3 hit19 first last m support b0 shape
  intro bit dv ba bk ca bw bx bi cb run dj P dw af
  exact bu P dw af
end Green14W319R3H3
namespace Green14W319R3H3
def bm (ad:Array Nat)
    (firstBits secondBits thirdBits code:Nat):Nat × Nat:=
  let ch (index:Nat):Nat:=
    ((ad.getD (index / 48) 0) >>> (13*(index%48)))%8192
  if code%2=0 then
    (ch ((code >>> 1)%(1 <<< firstBits)),1+firstBits)
  else if code%4=1 then
    (ch ((1 <<< firstBits)+(code >>> 2)%(1 <<< secondBits)),2+secondBits)
  else if code%8=3 then
    (ch ((1 <<< firstBits)+(1 <<< secondBits)+(code >>> 3)%(1 <<< thirdBits)),
      3+thirdBits)
  else ((code >>> 3)%8192,16)
def ae (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>Nat->List ab->List ab)
    (fun _ s=>s)
    (fun _ bo code s=>
      let (token,used):=bm ad firstBits secondBits thirdBits code
      bo (code >>> used) (cb s (token%8192)))
    actions packed stack
theorem be (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab) (holds:P stack) :
    P (ae ad firstBits secondBits thirdBits actions packed stack):=by
  induction actions generalizing packed stack with
  | zero=>exact holds
  | succ n ih=>
    let bo:=bm ad firstBits secondBits thirdBits packed
    change P (ae ad firstBits secondBits thirdBits n
      (packed >>> bo.2) (cb stack (bo.1%8192)))
    have dg:P (cb stack (bo.1%8192)):=af 1 bo.1 stack holds
    exact ih (packed >>> bo.2) (cb stack (bo.1%8192)) dg
theorem aa (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    {ad:Array Nat} {firstBits secondBits thirdBits actions packed:Nat}
    {before after:List ab}
    (checked:ae ad firstBits secondBits thirdBits actions packed before=after)
    (holds:P before):P after:=
  Eq.mp (congrArg P checked)
    (be P af ad firstBits secondBits thirdBits actions packed before holds)
def bp (count code:ℕ):List ℕ:=
  Nat.rec (motive:=fun _=>ℕ->List ℕ)
    (fun _=>[]) (fun _ rest n=>n%512 :: rest (n >>> 9)) count code
def bv (b ay redCode az blueCode:ℕ):ab:=
  let red:=0 :: 348 :: bp ay redCode
  let dd:=red.foldl ca (((0,0,0,0),0),b)
  (bp az blueCode).foldl bw dd
def ac (ag entries packed:ℕ):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab)
    (fun _=>[])
    (fun _ bo code=>
      let ay:=code%32
      let az:=(code >>> 5)%32
      let red:=(code >>> 10)%(1 <<< (9*ay))
      let dy:=(code >>> (10+9*ay))%(1 <<< (9*az))
      bv ag ay red az dy ::
        bo (code >>> (10+9*(ay+az))))
    entries packed
namespace Board1342
def ad:Array Nat:=#[
  0xe1527cf7a5c52e0f2cc7809bbfe177021464200e221ce433fc17dd6489967cda6dfc23598eb1cb5a327437c1c2ce05b91a638e00109ac198c7c503950da37bcf1e58f328965ce3278426ece4a35e,
  0x26c8ea863825f1250893835bccba9d77a3e0799e18b7b4ea41a1df8ef2deb262825107ac35a618191882c705c3d6e26ee1e705b4e15eee94a21c5df0dcc5e694a9e0cb3613abbe50ff711a670b44,
  0x647a8bd4106702798c266a8c5150618007482ffe326fd63c6a1a4e107456cc7172668c483b1c659b12c64eb8456e202dd945684a32670fb80e211dde5ce9e8edb031c13d77e8e283a69890b6bbcd,
  0xf4074b79ef6b4de9dc0b424ef1da0d1463c25a12608c438f3528df18687441abe1fef7f777bb9798b3a8c285b9121874c365c783c297689b821e4e7216c902239dccc1894427762e2f1537e7bd4,
  0x6da2d0140c9972e60ea04d223710ef14f8311de7c836a996a8f64311c4c97439517d0bab8c7c0ddf3ef89c0471228991a088831012306b372845b1990c2c4ae2450d76f3a6bcf4d6ee0c7c5f220e,
  0x12c87e4385c41a3e3d11e42f0d5aba91543683e37f93fc9e04b61cb870437fba7dc92ccd09e73d3931980c9648d1a48884339c058f0bdf5bb4c8b5b3ad40e706fe315933c9922200eaf1b292f07c,
  0x1db0cc461426b0f271db783ba899e4cba426b2c4f0a340f0663729291b88d245d1b88d60640258dd74249c18b784fca7351a88983a49c1071c37e10571a993ab904571ea4e024a923f11f07b435c,
  0x1c90c305f02f6df96e9690147d98cc20e0d8f937a5b1ad740b9c578a6bd3527892ca93b89c033618e8a3c4ac24411986f835e189993c6fd5f49aa44b2228f2a63b2fa177cbb05a82d313b4994435,
  0x22b90c86f61fae105d0abe95e8aee425a11ef05709ae31412906472220cdd44c724811ec8f43b81c809a841a1ed0ed716785b0c88384191ec0b6452c22e8f767603881bc4c4a6012ee14a08fa458,
  0x574a70107078b28b129c9424912380cc05d82300ea0700369ba69a64ce9e04de6657ad51640b0d57921c10b88493cc1cdcc805ef2e3923879033317e89c03f61e6b97d751c40e1f4fa2174bb24b4,
  0x1b58b9846818cdcb62426c132c834bdb1b84cc563231356d8b1a58427d53789a747e1d74e96613303976cb6c5822be138896e3b71d28e106962d2136887f8a3c1bb9fc1f5e66cb2625addd636b04,
  0x17bcce664331883f37a1baacc15b1ad453c49a845521d4f7a71436a14046d226c0cdee6e8ef0607a33c95914c4c503a78d372908474a26cf9e7973bc1dc4ec672c38318f8bda5ec24791a88823ca,
  0x4f922f11508973b79c64ce866633217fcb765022338fc06aa2320f3861616d0a484841960bae346e1b3ad9aeb0b582a8f93a699c4672254e4e7233769baccbc64e302929094044a2218df06d8346,
  0xa4ed20a64131d98d4726130f817b73c39baec775bfa7d93988e347023450e286f3d61b80cbe6532d014987dc3d01e70e846de3441680a478675daa3d51e66513268e23c19bdecae6442bb148ea05,
  0x991480a3df1c6865c295e8af35793b899ba8dc16d732c1918c7e627ad95656b1850ca77d39e98d4392120ebe68430896ccb645a32c815e09d846b2228f707463591ab0d0c5a82c40ccf1eb8cf5e0,
  0xbddd56bf15d8a3c4dc66bf1c58dec2e20fef737b8b6b5b4eda463b2ec175eb6a57c2bc147ea1c4ca23e916086e41b1cfce746152f5940098c4bc25a915486037d19c0a4030fc90e336e1ae77730,
  0xf285e6bbf4aba4d4c923b70dc851c1aa0cce15707371db50cfd67db19965ab075752999430a0e4cd239d17c8bd3b99d94ebc6db36c1944c9a64a28a14209664a324a11205ce2c61498a14506247,
  0x8e746f214505e7b6bd69eaef03722b6d9962c7963c3149724b895a92c5d5e6a6752aa8b93749954c9a6491e88a744220c906279c3c31dc8ea074c39b1848b9058e2c015d8a064db20f0f784e41f7,
  0x52927ed31c91c48d243d212907466a2050788303cf1c00c745a224b0ed4722357e3bdccebd55e4af1d74690d485a3b4cee4131dc]
def ag:ℕ:=0x7fd60ffac1ff583feb07fd60ffac1ff583feb07fd64ffac1ff583feb07fd60ffac1ff583feb07fd60ffac0
def bc:List ab:=bx ag
def al:List ab:=
  ac ag 6 0x144103214410a68ecc851084763a188c056642893451a70ec743015990a24d188a4863e8e8602b4821cf97636d90c251275389a310f0ad
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cu (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bc):P al:=by
  let s1:List ab:=ac ag 8 0x2882064288213b3214411431d0c8511d84386271d0c8511d8448a431d0c851270ec22c31f51474321449c3b08d147d3a190a24e1d807
  let c1:ℕ:=0x161c9cae602b5b7c8cf8f54fa1c776249e65e69dd59bbbfd4215a5d6ca9100b412d7374830dd5aead2ac542ae98e51bed2da0b26b62579636bed52d9bb5771502be66e69d8cbc613d8fb4bb9a7af2fd0302bc137ac72646164df23b85f70d7915f4cfb8c8ef925fe9b04044d33ee323b9bbbbb483cc0cb37916c30c64df632f2b5f8d2d7c6cb187712c30db7352d85f72bd74134a3564af5f6cc837e58aadd6c5fee48f6cf66caf5f6cf701e8548542d36c36e4d6b7158b56898f883c2dd5e45750ab247d530daddcb234f6c90e4f40f914f77182106ee810b41a13a0b407ca8ebd85a05746ee810acd4abf22614b808a3a24a6cfaf0f2911461f7549228fd5243b36eadd3afa9f46614852cfc340c61805858134078b143d8a7d895cd0d4cfb524f55f126ba5fff8460d3cd9ce28e8371febad5215443ace51930cc96055a0ce74dfbf0af36fa8f21da26ad7e8b926bf5672218cbf602ad8cbc35403a3a024f5409b0fb43cd2cd75183d9761dfb7416340cd2e861def674d32ca9867f964f30f360487e57516fa969c66585623f85306167938c874f5a467f843cc1d6b653a16431867258c0c61384836bf63f460116fab9cfe4592e0cd9ade94c3cf70d9f9a2cdfbc5be932cf97cee79e26cc4e381dbcefece009acdad54b64368590d20192cd0cffce15883eb9e7643237310b316fa0654ec13610e04d3d1a5d9c57d3524a2d1de837efb9c734e4461b03544e4a575b2363b5fe6e10ee73c63e8f9a3297eb40ba371840acb6f313da663d5c53de4604deddfb9a6fff3d84e15d4a2c66f1ed50b6d3da6731fae04d0220f6ce0214b408f6c8d4b4fbe9f9413a147afa11341b84ca93999f5b02610f32998f5712db1ebe854ec414ecf63f1cc59a19902b1851effeefa59a3373813d931ebcc7714b5e8d80b6d2cfd5ca731fae23916b4302cfd53732346134bdab20351915bdfd7
  have e1:ae ad 7 8 9 512 c1 bc=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0xa208190a2084ecc8510450c7c3a1cec8511d883863a1cee57c32144762123d0c7d3a1cef872b214476295b6d444479f8f872b5990a2501d8e8353513a878f3f1f0e56db59a6c859a8940993b1d06e
  let c2:ℕ:=0xe95c02c9aee4d232cfa2dd132eb89ed2d40b82a52d440ab7f34ebb8025fac18d812d5559b7da0de8feeca37cc2af609efa2e65d80abdf341368380f4b4255ba7bb011525ec35b442e69df54ce19f5cd44665532f151f7133452b0c44ac42d72e33e8f4ce99a0c453e66729b6c4ec18d72f7ce326ef41023e9e3b5f2842caee5ae111b031c5015faf4132c492ab17296c387a5322e46ad28c4ec20c18f7d521704b563373207655233b563813713f04dcd9b7f2b31fad622062bcd254872ce52cdcd2518240b74987bb16e7dd2d20f44dcc18d8352da8d4ecdcc5b40dacdd58a3209f6b524a736ead4dce2115527e7c120b05b24ca7e444fb124063ad4dcf8f3d6125240b7492d61eec5f0b9b294f3dbeb6377e90dc4ee79ea2d3ac16deb96f06e0aee14ae036033977134826706e0ace4d38dd6e2ce2ac019f331cf80bf638b3889f4e4d5d4c3f2be60ec33150255b8fbe9ad21c45eb018d469cf6e0ace4d2b8822f8f3c82cb59a4d10b4e4fa2fe6ee0d10b6c9210c0e4013db39358455a5916cd6db7afdb3dbc507075989dc4f919d82dd125215e49482d521284e2b776d22d5555c4c2254c68e93d10c7275513b608eb244e3455f55e5addcb54b6b3fe30a7e8333dac3397080f3e3bc167d953f45a5e03fae973df0204830c3f4430494311ddacd60abb0f76e30c8686cd153879370b36baf3ea684d3d02b8c643c1415667d1454b9d8c1520c30c20dacff8f76e31c8d3d6c4a0d590d0081c477f2060cb4b63348a90c7255938fe81881bbc0fa114bf8d3d0552cf95e8bfe318f04317a4abf3546c9ee029ee8fdc16c6ec9951b4886f75330820a14928fdebb7f6101fe32e52b8902f0fed7e5c8ce4ca77d25ab38c4f415e8b38799953a15ebcde457ba0718c553a13b139321bfb87e881f9867f5c701775183e5aeb393a520664dac35e9499ae305b7ef024
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x2882064288214d1d990a2108ec742b321449a18e18a03b1d190a24d15884862b4ec7464289409a2b10b14861d8e854642b544a04d158a6
  let c3:ℕ:=0xf4227f044fd089fc60124fb11801a60224f8339cf38cecd0a0565b247f6d9b47f955a6e86154ee81c6eec9acb22a7316ebd1e01fe59c4281682eda69d232e9b630cf126f6bd135bbafdfaedf34b8c424f29c9804d8b0ed89175303793fc356eb60bb9980b6c5e53036b6395fe09170b10dd5593df7cc3ace5c83f44989d123543bf30cc9601f8548fd56ea13f4490c12d72f1175490ad2e365a036dda01c81783b5b3b62695435fd2242911e25c2eba0c6375460fb9110bb37323461083f4560d0fe1e0a02eb247c7734d565b13e782511ca07c175055fbf84e2c90a1f5605f550b820c7c5ef810996dd55d49076cbab2cf9424ef9672e71c90eb2fa0bc3cf96c32c97d54250176c9737a0831d22dcaef157b92b363aab2eb6f31bb4db70b57b5a4f9f03a1499b5fdfda93f967196fb98b8b68dd557b2e183f853bd52eb373326db22dc07ca6b0c8014ebf8248e57dc32c83aab6251ce9091f2b16e81c9136c1d588f777f5353650553b761cc9170b21cebaff8d0dacd85e0944612257220dd585e70c434283a7acb0c923d5c7911842acf92b55a9aa4c2d8cb32922c944e8d89d350d5e334ae30eefb7c543fe5c566a4e20f40d636989a550d54247090ec4032e618f32c76f2f53e00cc95f02d3a630fb0b3f9597eb363cde12e0cc9746d0db25b6e9cd5a14dd112425b6db567412242950e956c7c88968bd4db800d6e8c6c3ed64b0c487aaa4cbb14f57f80fab1abcc902dda387b45548b5200e482ddd6f4fe03dfbdf34e308604ebaf3754d15bef9f3346237d4ebf5b4058e448de852d0c0b42171240b768cd2c16dea3d8c374b7a36dbdc6a9215ec508df5215c314071b7125b35bd249115125482dd03208f4f63da5cf73161fac61485787b925ebe6ee0d1a7b0cd83de757af68b15374
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x247f7c1265a9b6785f356b9f04e8d6114c31bbb041137266b8da92d6db11dd6150e8122ce1e9615d864d653b5bb53995e17f8089033363fc314ab72bcd5fc0a785fa933e72522ff0d56c522e4d6531c5a0a03729f0d5bafc7857ec3156c5ed313144848cb2b8cd29539b0a1c8b7c10c5150c430111db1006363e06aae95113480c45cc735573b923b61c0c8d54a2d2855a51bfbc2322e25cb9f7173a56f11cdc0356852d8120135527448f0d8d776f558f8f6ea00e1a36bad3523557235c2c60c44483341a004fc356e83870d5fc1006a0ba87bd25a92d6d99ede4d89a0bc3ea3da38a6385cdcf8972700db6061bb8f8f49492f0e83996829b59c0ef5cce6e95003baa04e45b6f589a54dd9d6991b785f92bb3b0cd7c7b0417b7fb4d5f04b29c984a3b04421bbd04f6c31805ca1654da9b664bee520f82b1824205b6f55bac038c480cb60045519ecc9f9422c7f1db41620dd56b31b631c94b3fa20ce2ef1a5318322ee2e9ca5e767bf9748c33e2e923d0c552387338b183bafc6cb2e7c59edd571b73d5f160757a72eb18483a158202e20c9081e6da52343b6cb7e509e09789c73c255c04b406747c507f94bafe187338b183284aaebe351fe116955d48ef1f859edb6dbbd0b962b70bceb6080bcebca370be0acbb8760d2b8c9801bcbdf6f1355b2e71fa66d8ede5f435788c3ce94d0eeebd2979db2ef1888e3815214c9f88d9cd753150a05355a6e4cd64da36af0ca1f95e4e85421bb4db793473ac4209314b303d460052dfd1a80d933550898e21356e86d485672535356ebf160e18d0ef88dda05123e5008b607f334525226e9e2385d657dbbc5e200bac831e39c05c73dfd05b2b4a192645d936a4b5b6317516f4f7db520f494618311bcba13125215e42ec5b24d5f03c4490e016961ba035114b
  have e4:ae ad 7 8 9 512 c4 s3=al:=by decide +kernel
  have h4:P al:=aa P af e4 h3
  exact h4
def ak:List ab:=
  ac ag 7 0x288206db214420c3990db51084d564439b6a210d909b47a261cdb6aa88846430d5e9b44c39b6d55123ca5642bd127733d5e1cdb6ab0d448f3989ca9
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ct (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P al):P ak:=by
  let s1:List ab:=ac ag 10 0x2882064288215626910766428882612b13476642891041be9589a3b32184a244108ac4d1d8c43a7d32184a2440b8a657ab13a9a3b0e9f4c86128910621718eac4ea68ec541d3e990c257a89106217190ac4ea691276348e9f4c8612bd4488311505c74a691a7634be990c257a89128839988c054170508d
  let c1:ℕ:=0x2f9369f2e680eb85376c833e7f033253edaf530c8e411b1f96f18cb1a0eb6444ece2f4833b8c0d9178085f4db4dfac4ef6940097c945f6d75c472efa188d1df428b54408115fb394b1bc28b38ec59205dba84d4be3b79302623ef339432de0a4fcad854c6796cbb6d313bfe2e68da9c3e7c66b7884b83bf1922c4bcfd8f91e0180cd413e887fb518e788e498e7848a5cbb2145808b098fd152d94c2ebc579c7058b32ec28ce5e5edf03019e5341c5d4e2eb122fcfd4f2b258b562c8ab355b6495ec8ac34ec6f20c00ee9bf5d7d22bb0844402d05f4accd522b6d67d37f8b8dee90ec42f195b2ebbc7fb6cd86c73701d6b6cc70bafb53e5f110daff8b8deea61aab6c785f13cd9cd853631ca5577843cd0edb2d0d5c3ab24302336b3652ad511a6a2c996cc9601285fa511cf95acfd2cead70093d4a834cd58b4f88189a550d95b3ab0a411ed488ef92c4d8df176c7382512b3357051a02a04e7e53a5abd57d6233202444d03178d0d0a0e444eaf4d2151dba0439b514e3d4db270c693e3e5f158aaa4d92e49eeba41f19418b0128e9d72c09ae6f535620dd58e0fba2c0230845a9952f40dacde4e48e00b2eef1e3b88eeb0a2a8b6cbe52e614c85fc180ceced4180853c83c33c7b109243752ec034d7d22b34501085c2c5eb343b3bba1f6b3785f47430b3fb6a95be0e5c4cc2da56ff97355b64b4d85323bed5413ec7b3a3fe78402df8c3325ed7517c504e2a217f834d41fe7b1e10cac6b60034fbadad08197f9517843004cdcc992e6d4f2a4d80ac360d3033317f1fe2a587c8b4494872f170bad3e4bfe215815ac00db1944a193594d41fe4331d593455f55e4d56b772f92c3239314d95cb818521210c6434b3d632e48d5813b6c7f00d606c5010cfce25c469c3032a5d97
  have e1:ae ad 7 8 9 512 c1 al=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x51040c851042ac4d220ecc851104d6612b1347630ce990a244218c56b2b134769d32144884318486
  let c2:ℕ:=0x2842083b5ae38e572f1ad3b1bdc310b966c65121516d94d41cd49ad70b315bad016927f8c4a312348e908eeebb5d834ae313bc54c0d81bd0ef83ad36f5899c3a0a5516f29689a1380d38de8feef20c614818c544ed81e1788e5ebdc9afb58c5c447af72a65a73f111b0332546ae3e28639c3ed65bc2e9ad83f11204d3de570ad2270fb57af7feb481765970093d40d3037c4e3b80c374b0c746c31c97c3f0326b43b617e51626b8896485792418c42f3031a9c8b3f45921b59d89e8bf9b2226127292c5f8e30b01019392836e564e410391008e259705a3122cee70e5b84fb57af796f876ddc883873701c98f80db0837599434448974faf41e65dea5a16f1ad1afdac71ff1acc73ef4e38e3db9afe2396f9425873026c0cece39ce31f33e41adf8d41b824dfaef4d7ce7197491781f396245e07ce395db8a93e26ff3837596b38c48115113cf616cdefff6121d031b7a0c4776f970596b057485fd6e90af784f545e17bff02705d83c65ba2ed9b9effe391f25262b5e1708874170b2590d56bacb42d04ab487e33e2eb98432d803325d1b436214ab48567701fe5368cb1a6a4c0cdd341a6a7114d742e71cbc3ff9b1947e38f773f5b2312183d0fdfe26565f8d70093e6e3d6dd4e94fe60c452cda9b1634cb82982857730616022cba793514e0094ce84c5ccb0432ed52e5cc1131b8c487730cc9568f2ee20f9f1580deeb133643723ac0c375a9925ed914b56a442ce1348c6a5ed4bb0e215bed20b3f82d50542499b7cb02d340c5e313b7c40a67a73bb6c1658f57ed920016e0b4b56a4adca54c9c7011815f8fe148387f7e6c303ab8d2283e1ff3c94b258b05873e1bc6510240d4e62695436653db1648f324823458bbe588e930f3967db0a97b3030eb78ecc2ceb
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x1441036d90a21061cc86da88426ab221cdb51086c84da261cdb6aa886464224eb0e6db55449b195908920c39b6d55126cea33321130e6db55449b3a90447
  let c3:ℕ:=0x1770045053db438e0d35bc608288bb1404b715f09cca2eec851af70ac5c7c3594fd31f1fae4eb1e7b65d4a3844887ab9d0cc3f20829d8f6f39698c1efdabc3f038fbcad20300aa89402ea0e0dc6b03b994f98df8e33d8ffd3d75e6d0ef38e0168a632245b1983650fdc0401a35ea4bd319b5f3823661d35b563ae448e1d36441f09ec012e0dd65a29b38e08d91006876f4f593b3dbff977db9d3e714e26c9aeded06c90023009c5642ec0febefe0ce10c77bce0edae26d58ef4c66d7ccb932065fb4482962e423d12c70adaded4f84a1d00b1a8cb1006ba974eb1f7f1f0f35bd6a690b505760972c12e26e0cf16dede4461c40fb3d8fe67c37ed3ba97276eeee2e1db8b546b11497c0b1f0f1edf8360cdc51ab260de3ff174d9656162edc6bff4cfa5ce0cce7e157e0c7d9cca2c111a89488c059c67d70cd704b837b4ff4dfbd6e2100f53432071cf5cb3e8f483ae833ab409f812f14e26e5d7d38cbe84c87c5bb6bfd3e45fafef24369b04b0240519b5f304638da0e5714698976d71bfc5fcf21e059a12989488fa270e2401900aa00be859dfc0a0e529a82297e971af82e838e3662719b160e1c7f609f5ae64db5480221119a6c040855fe73ce33d8f486ffc37f502f9cc5106412d233e220cce0c7dbc7c7c12ea8510a79cf38ed0ef9fdd242eddc8b1bd52c51881850f0e3ff2b4457608ba9b7eb2b3354b192804c87853d37bdc33c7b21418a0fd2c8ed4188bc7b2f37d581798ddf78079c354b8ddf8c2e4dcecede01e2156e14c85fc180ce31ca7c3e12062c5b1803030e32456803b28ea11698f9c34d8b1ec8decff9504852c04069e8d33ea7beeb133b14cecb977ba73e93624ff950dcdb940c2cfed346bf9315f1ea39c36d4fd80ab727a473150d06cdb1bbc08c67a59434adecff1fe501060335065bd4c32f9d1b21672f15c0404180cd4150da3e8b563e5e93d2b96133
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2c0fd09afbfbd319b5f3339f843b6b89b36b1418314c714b77e43dc8bab4500206d20d70c29311a42e9942dae26cce7e34c6d183b7b6736d65a491b6697d7adfb156ef5b3d4d0f181cf1d7a492c06fc9cd0a0e140036b570dc6ecae5d3e2f8d55ad22bbd4e0c86b113031b3387935280172729b487159971dc65155e58060f8dbc1e878bc9cdb0494c04e3d8c3246db158e00b336db8b191b582d019cbec3ec1b501ba0fc250186812d64c6d6402adcd4a300d892aed01448b2ab2c665734f892fc9cd7a61148b9d8087c89af49926990842129d1919ddd70df927b063a6420e613932c108c7bbfd8bb187bbedae10f917e92de9d400fbf0714f718d2c58b84bd94a1f9bc32e001c17b9d4004bf876d0a05da3405104fdc04cf85fe01af88b000d4c20f6218dbe9f8084ab45402c2953b1106dfc78d800860815306bc57009a7a31462ada576375e8d1e6a0db71579a4c765bd74020a25848e134917abd13b04faecf9b0f540270a6bbd6c5321cb275fc8228b2c8e6e9ed480660950eadcd03b2ce856b58f52086c66c419db69ed3139196e70de814326e70d143e065e05174b7b404e30506cc1ec1ccd9ed2e354a639b0fec1b5ed467f507e532df82381d18a048b5082352123561f9c4d953dea5f908bb3e67e48d413c8989a824c107e968b2454d554c35e6088ee402184006ab260500b0d7404c26d05016375cfacbee098150ecec04fcacec26c417e4c09b734c8387018c87b3ed1988b15352ecb2454d5130d79e017b7361001ab894273402c128dcd0e1c1017b2c7fb2d54125254e87c9cd7c772c04f81594c54f24429bb54c8210a4015512465323f4d0e1c68bc8be467c598c4c75c10fbe698b0e1c82e63474b1cb4218433b127e4a041
  have e4:ae ad 7 8 9 512 c4 s3=ak:=by decide +kernel
  have h4:P ak:=aa P af e4 h3
  exact h4
def ai:List ab:=
  ac ag 7 0x51040db642884187321b6a2109aac83d439b6a218daac861ad5328d8736d447a311aac861ad51a738736d44993d18ad56430d6a8d8736d44993d1cca6
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cs (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ak):P ai:=by
  let s1:List ab:=ac ag 10 0x288206db214420c3990db51084d5641ea1cdb510c6d5642361cdb511e8646ab21610e6da891a7a195aac832439b6b051234f433354a90e6dac1448d3d190476b355830e7c36d60a2469e8c854138d50e7d3e1b6d6692d560a2469e8e6642a09c0f
  let c1:ℕ:=0xb0b183015d14e27448de19eaae4dee082e609016bd155d14e6e3ed64c685aa632c3a261905312203148bbeb70eeb109b1e3715f09cc8516851af75d54e73ce47cd8a1e5d09b00bc2a6369b1e3947ab68ae15354cb6e1330f026e83ea0c5d3d480daa518a1d88ff39a63cb478f39ce354593835235dce39b0f6e681750068d7a91ed974835c5cc217d3ce63b593b3710f339f8356cf38d53b20da6fd3ce67153b078c88c5cc69c56a615923db51875db25a9fa78f5403430fb44013d1438c26c918ed438005a3445441adc864e153e3d14cb394bd800f81f33c424c54eeaf9ad68c7ed1e7ebce3db4ba25112eccd01342f8124600294f1401770339d3bbabfb312394a2604e055470864da83913e00253711fb426691c42e0b03b577ffd3549c17564c7cde3a03872903db5bec3b426507cfc113e940dc47ccaee080078bee5064d6b53e07ed09577f1c2c7a1ec1f39486354796f96ce50a07cc5d0f678cc8529d064b8e50a2019cb24b6b55250aa8924b4bb3e6c11a7099a102c6d2f3db640190020d0c614705f507be80e141a2c64dc63e073c3bdb640c10fec50491948ca6514900640179dac500312e83f50b0f72c0821b18612e2e7ed253353e87c9cd4ebef61e31c6a9a661a1362b79a46d2f392fc5099d1c30957250f9484b45d4d36ebd010b9cd8ebf93b612ba97ba0fd6c4489f4edaf0e8ebdf0991a6a1804f91413d4fd68ebd0a32df153b32d321ab2610051e353943f6c93edc4c4a362bb601301404c016069c509b1c3a0b6d5dceda18bb18c85176d08d8ac4863894286321a0033ba4b758321418791465a0a0f5da7d4dad205814e3051c4d2312b1715f09cca2eec851af468e92a0c7bbe3309c2ead77b28466d7ce38da2dc2eb854c43c9a6
  have e1:ae ad 7 8 9 512 c1 ak=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0xa2081b6c8510830e6436d4421355907a8736d4431b55908d8736d447a191d0d5642c1110e6da891a7a295f0e86ab2160af39c821cec6dab1448d441e8e97c3a1aac8581ce410e7636d5eac5126d1a883d13ccc
  let c2:ℕ:=0x3e2f1da1c16c695b9449ac559cc4256d11a517812250b84d0002e0e626e07eb333b4d3e57b9dcfb0badb5589a3c840ec2504949d4ecebefad59ffe739c41b9e963b3794e2fb809da34d3ee6e083d62e0a303eb36c52ede5e57b9dcf5820f6ac89547522ccb405088c11944d8d88d29215b103bfe040e296c94860ab812208321ad006406fe23580d00c452f52f428381aab37ef046810a2d48bd041ec1cd35d6ca002c4cb424d653524514839a64500120fc10c4c8521955492f3ec8158b28123847990c406cd8c202bfce09d1236ad42930440a71496e2a002630a6751c937e2c2ce5440e3a44311c1009494832284af57051027048f1994c455246f0e680b47b87460c2ebc3888259a574d6fbc3ae66fe369017088b81d20379bb7b1a3af61d93409d1543076eec71d128b22352588e251624f2e3a8b5aeca52a114afbce586379d71a3af480e1d7940907434e0a39b9a74259d1e72b4279d8c6c3e295bd8b8384d498b692def6df09ed05d7449d2232674a174e8ae2adaede55434e47949a4b79d72e3a222a9e9a47bace11076015e9cda58754c8a09a5e7ee6207522d1d084549d0a08282a641557eff860c579cb825628ac47e3f860cb82562824f9b6da920e0914be614b8ab48254860d0e1df88e642dffb92c392203bee083a2e6090e6d00994d4984470681008687041845609611af574e8ad3a71b9b81e2818e6a0914f414531733ef8543a2bcabef62378835ea439156d2d216368aebdb7b3808c17c9316f741e4404338b4008645e874525ccd08487c5eb3a2bf8daf02846514e32d88ef6c5b3c579d05ffa0e10a3ddcb8e154cb14352ee958c53536af9d4e295624279d274c86afbc8d9de21133818467b0e102522b0636ce2c05825ed1e
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 12 0x51040db642884187321b6a2109aac83d439b6a218daac85aa361cdb511e88486be1aa8d8736d6aa23d10b0d6aa651b0e7c36d6aa23d10d0d6aafd1a60873e1b6b551264f453c35aabf57a6d1a73873e1b6b551264f4603a21ad55fa34e6671dc39f0db5aabd449d4c9e8c075435aabf4e1cc770e7c36d6aaf51275327a33980cb868ee1cf86db196aaf51275389944218f467300f050
  let c3:ℕ:=0x2e6f4341ca50df5157daa3a25dc9fdaf68a147dcc80a218e5dafb44f2814e51938b3f26a59317430dc111a895db69ed1ef22e401ed244e52eb2894f59c2e3a8461b7d8b389421c23473944b8ea8da93847727dbd3865b82402252a1161148d06bc885d2902f7690e2752955dbe3a82c5afc5a7fdccc73e9353023172b345c7cafbcecc0a757863d208efa5135991b1bb8efb4a13c47edcaf9d160286003836d8f9d33ebb8bd64ecf7d114a5667c869d11a002880f8547a11a52bf2d6a4b3454df04f02e3d54bf96f2dab7d3433d5027862b544255abbdad510956a2872dce465fd34d491ed6b9779cc1d0e34409bda2463973fc6152a74db013f81fb1646bab833f193fb3afbf33b4b3b397464fc9262fb3ebb8bd64ece0ad0da8bec64d5102e6b72b8244c14f1295a85dda400eb000a5128df2a4b860082cf3caf20295b004a3b9b125007445c09e20862e2e7cbd9d6c10c00a2c21bfb4a4298b319421bfb523935491232238450ec50b09b1c312328559a81d09bae778c62c6913478c70f00a949b4c62c4d3f402eaac89fecd4c26c68b914895c59e6e3d600e21119b10364fd763a4744e009aec1d763d9558d20e2804c66d34dd17154ad7a7845648fe7429e81a62576558eb12ec142d67f74488716c4190ccdb4c1ac02095217016dae157fbce78a561441bec1d19b3f536c31baa7b99718c054b5636b30b461b6b1064283437b6d100b6486c59242d86ef24004838c3b649451e651a70849714c7b7cccdc846daec501cf19eab3e3cf642b6690828b24bbe7a069894e80a4b05277dd074de7f516234e4297d35a781e24295a5bedd0e0c8694213ddbab0439006661d15c98249e542d74d6f6266bb3f45809036cc5809beca270630369dbc1616db25528de96e6518e61d94639
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2727a09140cba23023f6370bab661825cb5fba2326afefaeef2439e9f35cef7540ad0eccce3802c32fc0f18b9ddbb936fbc0914f6e724790b4ed388d4d16300ad0ee31d173beba71f465a3269885cb43b6cb135b4e25e23f24443b3f70102720115508c60c2d70b1099b01656dc2d7ee08e95c90e2008d9f5e3a20d3ce015cba2388302b99b754056a169f82f8960158d6733659ef023a633302388406cb1eef3f6b80acccc08dfabebc40b91a63172dbbc24000190e7106ace809b9100614ae5b8dc57d3653454a861483d00b3a570e58d9a1002b8cf0bb0310ab520d2df840f55f9551b185213c424c6ac8128c4d939537f3e6431c4908a080071328f4574c0274cf8e41c4d3b919f28c8c1b05a4b16b93ddb7d39d7b8253e3c02ac8b0ab8c63e7b032e914417ac10fad135c4c392066dda2110585003ad91b3336d3c1469c144002759ebaa7814335db47fad16cf8c57af00c6c5ce46f1ec335d353e350124046024d0c83dcffd494cd98c800d97dccdef1178c25f2be8aea42ed33c5125fcf997a6a8ef6cf85d513353ac92f8d8900623025938e296a5d6402e38456a2031c37633d4a9183900462c4d1e3197f014d90438875910143a06ae405805d8ccdb4dd8c69ec6a50bb0b03bf81c3cb478f39afb36684c1ccb1be699872cd258294b5fbeb498fd844e13cde5d10a436729d97d446aeccb446e2ac1010daec118dd7eb671765f511ab2d28445c044f22463a5d4db916b93d5f25d4adc5dcb4bbf286a4b79d7543dcb8031b48be9b6235db43766c0092d0de8384c4d75ab95437259b4db8a6e536d82c5000a07b492eacbd9b4e6c8dac1433cf8092e92de75cfad0c5be487efecf591a1462372471fbf249a386ec22f2ddabfbebbbe70a8adb48265dd64ecce0fdce92ded3d6ea9e92959d4007ee2ce258e1a08
  have e4:ae ad 7 8 9 512 c4 s3=ai:=by decide +kernel
  have h4:P ai:=aa P af e4 h3
  exact h4
def ah:List ab:=
  ac ag 8 0x288206db214420c39ccc86da886287320e8e66da88638732136877336d44742121cc84ea651a873ab99b6a24d9d0e5873213a99439f0eae66da89368d3a1cd0d6aa7532873ab99b6c05126d1a7c3a0ecc9
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ai):P ah:=by
  let s1:List ab:=ac ag 8 0xa2081b6c8510830e6436d4421355907a30439b6a220daac84c9ea1cdb511808486be1aac83d439b6a24c980a59c4d240f86ab20f50e86b6d4499301cd347dbe1d8d5641ea8d3887435f8e76db19449945180ec
  let c1:ℕ:=0x6a0958bd962874d58d998661b40685268894e3783c1ad5528c4bf06852d12a46aa36c3dec4b46199c758bb9a9ba74cf17919c44ed1d1a414660a6cb5744896751b14de0f1dc65c1b4744ab68f081f001469aa2ed28c02095dbb4b159ef86c891a3e496d3cdf59168cb4f0b3664d94b8ed399598d6c306400fa3d4cbcdec91765c12c5cc89da66eec9ae74e497900f4a3ca661896e87db54cba977e3c189e841e34a5c1535cefe2302b43bc53563744092a2cf0579ba587a41f73bf16a1ae404efb1a30f02c817e074ca4a81c840b19d2745820b2bd562a1542d0a726d51ee48b101df33a90922cd8261e33f79aeb9a3478fc8a5a41a33f5c80841e8e7100629808de8c2adc8352c046647fc2c219d6a404b2e4f391004392558d5d04b3686ef66553b16cd702202f610102bb03d440b2d3eb5c9c4019d9373916172f5b30d570215900a102468cc73c429173be7ce88ee4c5138022c6fb1c3c5570580a683e0b1bbdf229468d5d40155e8dd1af468f39a4025b9d8d72cd4e914054ae39499f302bc55390e026a342442c4dabcf12959db0c01563868d4d9d840040f74c2d490aff0e15ef15dfd449ac3d461f4a06bf7638a5715d11a84b2f8547a39d8e26b4416a9480094ec98399ad880b47b5a31620ff09b3c4a5a43f40f0c052be9b2345098fd801bdf2188e89473c86848d9da239f3155bad1a546acb02135a92fa38fe66d67bcf1a231541d3800323e01968de87c892d66c36e5ee18e000d91964e72044ae7c9486167bc90e38a845243d151ece5074283b6202d7ed1ef0172e88e92ffdf15c4f99be3242e0bb8fb7a4baa30e455896f9f239411b935c6f9f36cb0457ece56d1ff03d8407d13a6cb24339411eb5e8c09b2881230289528ebd102be3ef7a3145939e01187e
  have e1:ae ad 7 8 9 512 c1 ai=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 10 0x51040db642884187321b6a2109aac83d1821cdb51106f86ab21328f3d439b6a230188d5642651e8d44218f475873e1b6a23024ad5642651e8944218f475873e1b6a246981266ab21328f44218f4763ac39f0db51235126049daac8582651e88431e8eb0e7c36d448d449d8c0943559099479e8eb0e7c36d60a246a24ec733013ccb
  let c2:ℕ:=0x16ae0931197668f64b4895ab737036dd01a76900e3b3950562432fc8c0eceaeeabb3c91c2042c33638e65cce01111767cfc902578ed89f2303b3abbac03cb22ad40d3bd7e500b4a596f5a92e2cda0c02cf3e2c2d28cc9d8de1f668322b1a401e002c4ec214730c47aab68368d4d63662b8e789ebcb46926014f329416ae2ade5625053c1a0cb7862b835221dc011b50de339278d400297450a42b2c95adb86ffc4313b78114bcca08908c821cdb0cb2650f1b6f41000a53c6e60064c81cd89f1bcdb3cca8d77d41488d290cb78d6804a84860694a40cd2d2016029a58ecd4d28358276b1a6fbd93ac12f14fc2e7dc6af73ed29b2253cd7ec08cccdb4dd8c691361ac5ef0cf89bac6545e1ef54160dcd37673533c00c64e08267fdd18ed3ae49984dadd18ec12c0d76bdb669414e5c93d83530334cfb76592558d62fd1e03540cd08acee5d6b27668023ba36b18b6d37631a4a1a40841108acee573700f55f48ac34d50f2931df6f50553231968d1a9d596e381da8fbdc213420c8d42c10275ad5904a35c6f58381d2d3044f52a970b390cf1424a984d91bedb5444e43eae910abc65b6d2390cf06aca00261fcc5cd012f3cdb13ba43c5336dbd57f8ec5e4378490d84edd931191278718586929320d0c614002976dda7894a4296c31d34a48311390877e004c4fbcb074dd2c32cbcd42ee7be30c1ad054a35b76280cb32414b0111940004832cc850836d583da670212450876d052c04c490583bafcf23083a85c77f24d0afcee9d1426e14b2051839dea87c8c4d2f350ba5432d69473f445a2df23563761828363cb29d3488d5e032d42e1d8d7000369284a95d44710953cb45e958ba6689c414469e0f0511b1936af7194c8bb0e45574b81b73b0138a563b4
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 10 0xa2081b6c8510830e73321b6a218a1cc83a399b6a218e1cc843b99b6a23a0c8c860b99b6a2439d04564224eae66db0544873a0ccc83a99dccdb60a8912873a0cefc641d5ccdb60a8912873a19c68642811a7c3abf1ccdb60a8912873a19ca9
  let c3:ℕ:=0x944e5024b4dbb8d6ada6dc841c861b2e373952d6812541da647dd0b105bcbef7ade0194fd06bb8408fd72104113e3e263117701b8a9b0dcc34500240c92c6945a4458e6ea19a30133e0007b55438f9924e450c91114985f8cfb1241e0cacf1d8eba7b6ab23b4b461451a002a9a328b0db45002a1140092d44f9525a2c892c549d67c330f5437b76bf38bbaa5264500b746118db355b6488ed418eb223e13217e8db59f20cabc54561ed3ae2941717c574b013563e2fbc288b78720ded1e97422583989b5768adb59fe02910a6f510e626d4cc3d3eafb8e0668b2689b7b511423fc4f5363636f397bc344517488732034c291a2c541a2e22d357cf15dcdd2c04f20dadf27d08d0bb0820603678636f51546005ecd5f44d711deb5b4a8326b7459daaad602c79780976479d1f4dfac2dd4cb0b876f95248879ed97480de6c19834d90d652a0c02f2d783543d7601401a3af5bec80c85170e9eed16e5c582570c55a83ed3c674b013446017936b5bcc57deb123bcdbb0a26502025005e0c414c960940182c8bd29ed5e9dad0e798d0e7321302f534fb88b10953cb45e939bc8c600dea8713b2c5010cf2a146c64db2d0803b321ac14932d11b64143be3c6530390071dc65e9763cb62ade5d64aecc86aacc226e9c9dc7446d4378e69d1323c145ed6e684c8643ef2dfdb249ba7c7799e6783c8202c31e3cdb786c500308b0e89875e12939a321a90af9c76db469da730d2046fdd29378d53414f0ca8ed293d432ee2f598342bdfdd1b61df8268d700495b7b1131044387013f1e1310aff2bb627c6c0ef00f2c8abc078ca6cd9fc76014ccdb4dd8c6954c25ab734a6de5a564095f1b39540acee525410d5564f9db640e0a128c028ee3d043676182141bff6
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xdf40168ba0ae42529c24532ab0b3247608b24302f7e4e8ebfb8f50fc04168c2815123909be4c836e3cf9d00b142082ab4110fad49e4b0d3bc79d784f939db71583a3411247088ac65a3771ceb894a13d73ac007270de155b98c81cdc33a31768050c10904709fd8dd7f74a0c419e5e3924e792cc3f5a02870891e1aa9cbb7549aa001e24321a8400b7b33e6a94900564095f48ac34e1850e35b70c71e1a04a3b242ac78dac97350838894cfb6bbbc901d61bfa3c4b246939a0024415f78034cf8c0a18e35b70d56c26dfd8e3fa068bd73047b54e4a0c41657004504539d7b9334ab4e51d887892c5eb5740913553b0e6c124ac1085f465991fcc4e49fad4a4228dbd740e02870849e74e21394acc0905ae086fd7ae839718b9f7374d002482193504b8140d976d8edbee0d08885e5041439ebdc62163b7960d943f576ff8122102422a8c41d43aac9340bcf47194080eb476694ae7ddc77c46f10cbbf79a534578e0ac2242d3ac20fd025cbe8f33aef008b647a5b9d756f3ee7dc0d4a5197642ff417f5fbc331c59d7bf7cc377b994f98df5e3405efdee4c3af17abe8324519eb62154d7ad0960fe4c5ef1ad157cb0c7cdead54c91c2dc68d43bf2c31f386bb274da35d50e8606b1f32a8dd7da24b085d1147ac73444645d24831d21bc5395e2fb027e9dcaf0a620dd5a53e45d9a8798ffee85b736371afcac66c62429c40efdbf39641aebc3ff0e54f99713aa766931f8ffc8113334d271ace0dd9fc3aa3586bc3d05c2eb57dd9b024e466cfadb81ed069c5da2445d88aa8235b103bf5c91c95aa205f108a07a491f832c711c843e97ca77bf7106994279e03c6b50fae637deadc67c20211def843f93c6ab4d3490890bd130934a491c20e00cc085e3bd4e54a652cd2e1e553cdd200cd053941ac24d5cf3248c19e03fa1
  have e4:ae ad 7 8 9 512 c4 s3=ah:=by decide +kernel
  have h4:P ah:=aa P af e4 h3
  exact h4
def am:List ab:=
  ac ag 6 0x51040db64288418739990db510c50e6421cee763a9d1ccdb511e8ce72b2110763a9d0c2e66da890e7a3398cc83b1d0c2e66da893288439e8ce632b1348b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cq (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ah):P am:=by
  let s1:List ab:=ac ag 7 0xa2081b6c8510830e73321b6a218a1cc83a399b6a218e1caf4ea6ceee66db0d447432104a7873555e9b47b99b6c3511dce864209510e69abd1ee672b6daac35fa88ee74321048b
  let c1:ℕ:=0x616552560d7e7b422f36cdacbd833574f51eb0c3cc548cb18e04b2f65dd64ecf2924026e2e1da43a3c6b2bf8be7a0698979d4a766fb5944e8c4144551be7a0698963ccd069492234465548490a6cf91625ba9728c85de5270ce8f4ded4a0c415e5474d46308a97096af717a46bb088ebc3fccea9a8c0919518c080ccd6cc2da8d5d52759a1410d24dee02bef91b3e618d51c23029b3e5107cfe9f2639091a4e6aa2efb151ef7090d2c42ff5838436fcf5417462cbac914d60b4356aec953730c0d299c5b64b35313f724001eb90b1255d5445ee56d25446a8b143759c53036974e670f0b51c5125959e54ef44d2fbc21c59d084bdb2a5f78f32f49204ee71dc5cc5e1767826dcdd4434a1024f529446e2ac78c10dcd75b3c593df5157c68bd4ebdf79acb3ffe2a98d82f03cf24bec64d689a79c77f24d8ee153da580be8364b37716e0a02dd0213c2f70add0213c2f45d9a5f7e0939eb035333c787f96592e1ed82e0924833c9354ba44920cda8d5963aed9040cf18df8746a8814e0ef85231032cd8194a13caa6995de33861e04b74a443df24821a8df20e00bf4894e44369fd34e8c5ec850d3ba97e335f7e143504b4d1f3593425f1f30e1cfa53ac4140b14034dd4b6e45b5756a82cf02e30d6cf30797dfa3d18866791474cddf1431bf58d34b8bb0eba00ed35dcc4cd76c79d108e9174241e46fb4c2d0a61683e434ef5b3d422e914473733b4d89436e1821e34bbdf610be0dbfbd2fbfa5eb1e0877be3e9c5d574983d00d37e0f7d1058d6edfb7563dae74ec3aa636e7dcf1d1fb7df750a05195f1023085397468be6b30b360a5e8c2cee008cc2cb231575db036aaa21976bfbc90da6c6918bd0c644ffb52638fc55c23971a0577b7c422e6126b7ab583aec24a509a3402f57959cd7cdbb9d7626bcb
  have e1:ae ad 7 8 9 512 c1 ah=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x288206db214420c39ccc86da886287320ea747336d4441c39acc860ab112741e399b6b3511d5059c439acc860ab112747336d66a23a8f106
  let c2:ℕ:=0x73f4b825306406fd355bbb36bf923b975932a0c292f579935410651d2ad210502e41d11c6a978d5ec1cde8d939e4003e0d41608d784ea0cf0d35931f8daa8d35d435b4281494e2107b1c4d0a16cd506cec96747bd48907b0730055731958ebcc34aa3c4cb8b2bb183f8a42a9ecc42ccd002687107b654f132aa9939a80ee8d224ecd48e90f5bc50efd0bfc295d460c68bd83655305f1ea3d28db902416ae9f955f1b14c4eb9d0208125376f1319dd00113ef3458d0c361478fda534512c802242eb8811279b20823de835bcf9540d4d6a878fd85004d10b3d6b4c40090218590bffbaece956d1d1f5b5858419d740238fdc100d7690a9192dbb820747a3cc54b188db966557ecc42cdd11c4190082183343aab8740232c48a536747e8307b07300d2bc3837460d131f93941ccd5ae5530636c3afad784f2674a48c74b554c7f8274ec3aa6363d06b72b634ae00d756adfb7df75a564b1eb13f7a4c763ba53bf4f0e0d33120aa30bc53e24293c01bd5736cbd06748a942995dda767d742e179c74cc0d6ef4fb550749a0ee5d663531793e3477f9cd7eadc6d3198340687594f31965a4e35c858d505e03c8a9e1df86538d568f8abcec96cd3327d86545163bbd4ef3d34596dcc31103ca08453b2a106ad371bb1b1e141b3c65f34a1148193453b6354d573b9406f5567b34375a9b8064d005aa4aa1b5315c44d902eab31a9054a0819f749005444fbc4f9f1ce6830d12cc18255769004e206e0493234da6e819005a98573cc48652fd126315412cb6df53549ed807ac39a5f73260b8c366df37b913e46f1240d6ec09544fdcd6c902cd21c2cdaf598b32f79d153746733b3614435ad6ae5d8e15374bab790b364bd00379f8e1537418335b57540996acbd2db1432cc834d9b8
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0xa2081b6c8510830e73321b6a218a1cc83b9d8ea747336d4461c39908f3b9d4e8e66da88ec6243990773a9d0c6e66da891e7631590c1469dce8e66da891e873b18ca7
  let c3:ℕ:=0x2434c400f50916e8e77b4246dd4aab04f706f6e425f003c29a3b8a64b6f311eb536b87107b44ece4571b6377c66e193f49092678513bd9a4b6d82d52f3205096efa730d2193d83486d1236c5c6d6cf519ccd2d4b44c8a9f51b909175a0a557519e632db38337b345ecf1868014cf1a8ed33c1a8bccc982c9331723694c8d1a93234188e6357074a55b8127298f8f4a610f30dede91ec9b9730dec00fa55035d8c17cb4130734a4a4c06cb8da9b8c437154913f76a6e10141c8e84da9c69ebae2490b016c5ffb877e291293d207300c6692d0a4f68d962556a3fb0055588def9e81a488d29073735390db0af7b07fafa8f49c12632fb23be436cb417ff332fb5a13491b1ba34e58e691d8d8a5e8b9498c2aa8710046748821860a1263e1720cf493317238ed7d56b6e3940bccca6e365cc05502ea9007a47600e63964b90d7452d3332c80d44b6e4d6fd1eb0b3696d95002fdcc6b0797e90ccd6f3d6cd315cd5000e1ab30ddb6206a8d37844ea995be3c15a5b8d740138c1cd55654494e4e36a415b685e7b739cb4a4531f06e351a7a2179cd15ce7d19683a2b0d074e97dccef3d5946040c316a6b8d1b8d4d5736e3349ad036b36a73de2b544a491c2148cd0c63f402c62f358e6352a579286a9596a8d79c23546fdbe549293455f5d0b5e75849d1b0a0e4e373b346a415083f16ccdcee97df7be15129332aa33458c66c6c1cc49f432024b80c35374938c72d14e3ae1563e3f9a1d8e66815c238d5195672184207d6ecc40e8581b9a3bf5f514b1eb6e3674f341eb34140e2f6399aca5f53ebb3149ac4f784d21cb4439b65731eb46aa303548f530636d24c85100647472aaa5b482455b477b22199558d2208601bb04e0c2ccc4e5ad0c019da20382a18bf5d11c6a8da597e44b
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x210134912a9d3805b4503ae1b41100b5100b23fe5484bf900e814bfb614c52c6c3d1424c87f97b3104a12a5e275e9377bba078f6fa63833f6ab79d7f24cbbc8064f0ee89e852d20168276f74dfbe60d031501b0db3fb0745371379f37772c9f02445e75292933777cd51d02379f36af68308531fd551241bf527a0698963aa9d1e8e401d5abdf7dddc406d12c52c0242ecc62f5ed18f81144937b3c802d75099d3c0048a0d99333f741dc53022e74cca32d530bd74c2d320a82dab28092a77dfb3193a26eae0cfe409c6a5d8c90065e1683002844ba0b1adf452df0457434930b3696903c0a84f59c2b321a0e46d0c36944aa2d01a21142e89833f71555945abdc77df75823859c6fc107b545e10eb2bb2a77101b068e1b7c994193a2786f5d5575023e14c874e587436e508023e976c8422cf941a0d02c6dc22f3dc735683fab003522bb015a0d5178709f2390993771746499d5e4d29ae82da851797210a53f332fbecc259ef99b75bb350a3f78c500208aefc919308b286090034016892bbdc45d26d4003c2604554ec01e4610ebceeae890f7c0a05d6e2a4a541b16cf157a4f15983e7529293e43377747772d4902e890463480cb321a02b56cd02253321a3034c2432450b600112c0be98e1b72a6b08331eeccf137ef02528435b6016b544ee554c1b5f5c2396f90eb81400e70ce8f31bf4b6c31dd8cbd097c74f0afd35bcc491d8c2da8f21ae348c5355cf3dc5baecc6e030c4916fa54982b179be4692238eb3442193cb1fe0cf9ad5d7c5cd18dc6cdadc86ff90d06fc5cc208351e1fed55e721dc1f882a49ae2cbdc5bbe46989639bd3d05171f06b7807ceb243284a94cb8c16814b1ff9ad5d7da1b8f940bcd1294c66ff0ed510a606b1349150b427441cf4c490ecd18b1b4ccd31a23b37603d674516cc62d0148a1
  have e4:ae ad 7 8 9 512 c4 s3=am:=by decide +kernel
  have h4:P am:=aa P af e4 h3
  exact h4
def as:List ab:=
  ac ag 10 0x288206db2186a2185d2db6430d443136d909a3e3a586a220ddcdb4d3a586a23e0c8db61269dce961a88f832b6d348d773a586c2511f0666da8134ee74b0d84a2469f0676da6912ee74b0d84a250234f834269dce96330d84a250235127c3490c2c
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dn (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P am):P as:=by
  let s1:List ab:=ac ag 6 0x51040db6428841873b1ccc86da88828739990a04d3b1b6a228e1ce6693216aa08f3b1b6a24d264c6873996aa03a479d8db69289349945190a9
  let c1:ℕ:=0x34bd09d64f75a064b8380089b9b05ee25cb958adee54135230476915374262bb4c7f06ecb810e49ee53d6e896cb892d19a325b3348127440cdd3046193dd682522d54252201bd637654e06cf51d70de2fb825e4aa44ad1065e909489b925462c07d2e0948ae5ba224c006c02fd04916c48c80d6868ec2cb8e82522733bad55ad973b94213633a7cba43fd645b2a4f4e0a68cd522d55ad09588317f3b84902522207286eda8c17cbbad2e634d4ab695e9f80d5223ad55ad067d3f1e1aa2100b763032a61388425225ab8f6fd245b8f3d6115e9255b98f732d1064aac16161fb41dfc649393234f8b2e793ad525e351fc649394cb7084c4de7cb19d7514532c6c0a1ac468d1a5345c802551b5e27522b17b426f70112cc11a6f402c21190ea45ac4dbcf7c50831030c5bda00ef838e401bd125b515beb00156e133498c55b6093a44a8f73254da5374e078006358c0b18cb455f08134a86a001152b34402d01e1400155281da84e3a86a874cfd92ecb8f4c8c30ea061d2ecb58494ed1b806fd73234f8b2e790b850ccaa000d245accf7c54db0831030c67eeb1a5000e536ed80ae3d1e00694ddd4021eac0054ac9fb006eaa7306081b802381af96f52ebc46a14e3ecb38ac6a91430e3d1832374bd600125793add36461a62552465004835bd66e2e1da4d000523ef38f3aafc41b35ae4682a1148452963950f72e02b9084d05013815ebe38fefade9c4ca30014b7696e306c68f8f9812c52c5020a009694d0009514bc4462109139588fc1ac4d9d37cbe880b07cccfd4c3cf39d3d4197a2013ab90a02b04658e0721273402144736f4db83205001c113410849c70311cda5dc84278416f46504123a9384fa5c138a3b2fb6a
  have e1:ae ad 7 8 9 512 c1 am=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0x288206db214420c39d8e664309b6a228a1cfa76399a4c844b6d84a238e1cfa7c3b1ccc844b6da4c2511c91287431f4ec7332112f86db4984a24161d0c7d3b1cc9c893e1b6d261288c68743216fa76399ad127c3b9b6d261289409c3a61cec9044a16fb7c3b9b6d46930982a2502704e
  let c2:ℕ:=0xc7659054597495c35490497b9ca45d9444d3b2aa92531840bb6c4d160228971d344bc0c4f73d47cfbcc699d9440cb861d93bf47af312539aedb3d47cfb6c3100afa024b46950f11384cba734b0b86128af3d47cfb9a3103caaa59903461791e7f2cd62f1cc754a696999a1531d36c31abf0619cf71cc61ffb1d39a1eb03599634b8c1d1d619deca440d4dea4d17e6e08d607ea8574bbf5951ab0f52b881d604b6c754c125f9b834475474ca098c36084bcc8ab8b846162d818af059920562990b3694392353dea475c42e376fb04163aad5c1a4b76076acf51ea2faf10ea2923bc2ee44ef2e0b8d81a8d23aff668ea1913036714b337b8a5d3a81f6e06329ff590f18c40cd9544228495d3a81f699ee1d731e5b5e64604f2de10c75ccbcca430f31e5b74372643a818634b8c1d10386778755369958f076b2b06c8e11f8b342e790b86ecb008c876d05ee2c6fb0cb3e540444512eccc805808581c19057fb1af8f4787c7a8c299231607063222d28c44a7af923b8f3d2b9608202852cc80118889795b4802a184ce821bf9ea07d3202b33e2b5367dee34d2444580819ac6c08158b206042016023a095799174ea134d04f69bc0462220025419960958b49317820cc988d2d125480d5acbd3888570d0f9939f3349316138aad0cba1eec63cc0b36958b49d9b8133ca40aa578ee100616c63b8cc244f85fa1ee5862d2766e04cc43293e203aae64de86e524bf8588883871daeb6c7b4088a0e8aec6e51653507354d4a9e9d222844e6fe7a81f6b182492c5115345e485061a44d47412ccefd0e6d1c52073ccc6d45ba1f5e468a0ca156581252ba3a3055e9de0f18e728ea8e3ce51a2bd49a22e2b73b53798d351f4f4caec89fc22
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x51040db6428841873e1d8e66a32184db511c50e7c3b9d8e664309b6d4511c70e7c3b1ccc2431d1dcdb6a288e491439f0ec733090cee6db5144743961cf8763a5ccc2913b9b6d4511d0c690439ccc2604e244ee74b6da8c657a89407c3a09cad
  let c3:ℕ:=0x1a8c023aa86d1c6450cd1ab7a481cf6f321959c644ec37b6ac5039c5528fa1f650c31d3a6bde3d3bf4b6fbb4aea5de14d346e0f42321503f0a85c3095d0ccd0c324088677a35e639f6d52f38e424aa16be153fa922bdab36cf1537465bd34d10e402710f4fad09c843bad550b1b5b0de3a001b912d40e153d02a95e1264282086c68f490a6dcacda4ff479f8f796fc3d984cebebed6a3746138441a3a0eed03d9788dd1efb546c7dcf4e3c2ecdf6448f461cc584ea74821b19b9e1b27b3afa557f08927bb4b3c73ccc6d45304695528356fb693fd123d186a07d4e1abb5545d032083002a9a1400024418431cf72b3160a2a22984c7d4db845d079011b43d90113063375f9b4ba6718f902003b825b4bb43641257a55756415cf922a7dcc58f6a824ee0074364337430d7538b485c3b56e6e92ed0d6151ba808385af6363d4cbc737418431cacc58423aa732a329281218a654dccb8185258f44061597c1ce8ad2461ba4b30bbfaff4614ef4b445c6c4190a1bf9ea07d237fd0bba67925012e2892eca5c11d5810554dcc15540fe9810379ba91d43d72a4cf9334ab34540d8160cece524e62bafd7f382b6a5abb39136644d54ec503f06f3999f730cd536a88538b6b5a9152142549334581d932e3527d57912679c160713658f5c8b8e933df9154d1503664a1bb0d7472c42e31d4fa3cd18eefc4beb60599ce494cd2e328bf4cd153747f3beb1435030343d52a7eb7bd2fb5234e470cb29029323d7b4e4d84d3eb3a475399e721090346a94a9c295433b424d1503ea6a92929e782bf0906e6817502c19115edbb6b59be5b7436430c3375a5edb1a540c6511abda359bb544ec18cf51d32fb6f651abb56e6bc1a51e13d2570d8130493cb782b9f5257f3ab3
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x3a8e477f5d8d9a2c99041386b1340cf8b2e790bb8d386e149615d84e190ad628e93257acc02d3a7490bb282b424db9e36a0c1c63055656d440e9045c215d85810bb30718c61650c1255940ea0a73c259538ad6329e77f391382b44bba33a442b8d1a3f7705aad813a4ccd64d3046131003efb3a660e4d2f5412430560d24cbc3cf1103a5c0e60e892e8ff9934c1185aee09584ce9913c91db210c432e0d1a88a7ce4f7607138d325aac2a40622ae0d1e35bf7e5921bec54a7fc0194a7fb13a490a128b064c4605483ed3a52e62b99265b006ca8fb88838e9d009025360e34c96ab3aa64c5e18a9b88321b44b2659edc8e3e3e22856e495b4644fd153bf0428a8cf196bed337b78478fa521b596f2f7d005f0de1537bd859ee490b430b525b70000c5e91d22f41c03727b13a5c5f07652e34fb34bb4b8e34c6857860bbb388e6014280d59422d61924b525b2e3dfbd84a75f04f02da4ff2c996933a791bdf860ffb04d9ec1d25b9640d2b7c373ed9c4d0c3ec14ef8821b193d9a82503a8fa0542ef93e8b95abb8346992e32dbde235f9cf532f6ac39d9780f3d9a321aca54df06e3083867995963fda81f778d14dcc2356139eb1d103dea5d12a89d632086447ac7c552a898bb1f5eb1f2179dba940865771b094d0e83b1580cd4aac38e1f52c75ab9935e2c51a14c1103bf466c28038ae99a81eb58ba677a44fc2f20ea697aa8df2f20eb915ca868d05070f157e58add1188fc0118c64df9d0263ac834141eba8274d244d3a1168c6c1a5cdb0d8a894939f4500140c390f616be153fa90f401ead763d4a7f309d6c3be3de10ae741e348dbf1b94d040988ea4d33c0e9689321a5efdabea6d114decca885af0f6153ceb2179998537503083de3a58b124f5fef018cde5b78b207a90ab
  have e4:ae ad 7 8 9 512 c4 s3=as:=by decide +kernel
  have h4:P as:=aa P af e4 h3
  exact h4
def ar:List ab:=
  ac ag 8 0x1441036daac861a88817db6d90c36aa88826db21869b7db554441b6da6c861b04e6fb6aa89366236da6d264305f6d55126ce652b6db2d3643057eb5563edaad259a89367341db6d3643057eb556271f6d96ab4966a24d9cd08
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dm (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P as):P ar:=by
  let s1:List ab:=ac ag 5 0x51040db6430d4430ba5b6c861a88626db21849a431f1d2c351187127d36d90c24d1f2751e74ba186a2430e8e8
  let c1:ℕ:=0x2c5eeb1332a3d87dcfb1eafcb384e0e5ae1596bd86e0d19a611a365af61ed39a4abd6e23f2fab61f05808e96d06d2f3a6b0e30fb9362865a3628cc030a94982d60eb6cf0c0006d2f35eea8a60b2c579ae6deea0ceda17d844657936233e300a031a5fb583453d04a142ca2a793423426680c4182cb9143e3805d6395142c0178d89aa91206026f33637fb1c2b31002564e953b04d62522cd8ed6c1325125f611194accb906d76e0e5ea3611006a86936d5a0ced9380accb9b51343106c484cc58e8c8cbc3c913f440197ad60da106c4992a4eb926430ea62fe34fbcdaa2da36f6d88de03d0d52e3a805ae05e59110063232e0a0222464bc4b39162e10c2eca8bdb2a561323a03acab58aef6e381f44fc8f573408e97ae92def6db568d65036d136d4f583160a7ab553921a020840959d53d04f8c18e5921c2cdad64e690c16805e6c28418596fe94f3575493ba3c43bfd73631789b9767a2098fb012ae4cd53b354f41d2432fec42f44d2ac70c297ae9968c2954cfb253d4a9fdc634b3966e0d12a3d8561e53a7072b755c0c252a36f3f1064f2b54b9a615d84950c8462ab17c62ab1368243065a8e67f5658876b2bcbdf40182432dcddcc328b6158f03a0e00401dcc4cd76e34fe2c2ecb952d87100158d1b6fd71486700c152d450001d5856449fd6fb08cb579865b015c032d6cae490b42ee50136198bdab1ca2723080fbe60c127f2ce1383855601d644306a6312b5705a8faa8818104cdc8c2341173d4d876ac983ec01e6eeba2621cd4b282a560fb98c40f5d5dfbea287e421790e743004fd644013a3f62a70401b7ee60a73c4ffccdaee637ca77bf73b3aebafb96afafd85b36bd1a9bfe1a5a64ae894e5c0ea697d7ae9ae391c49b56933353970
  have e1:ae ad 7 8 9 512 c1 as=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x288206db2186a2185d8e96db2186a2209d2db642813a887630d4461ba5b6d664309409d433b186a244208e96db5990c259a813aec61a891086415d2db6b321409d7d3b186b3512210c6731184ca
  let c2:ℕ:=0xb7b7e303323b25680d0876d052f7d00cfd3022d26127abd1343b63b96fe94021aa0926c8c754f413e399baeb43b9a4305964e18c32051017b820cf42bb8c499617917161dbbfbf2624e20fa7b0076d0956d25703327cad52ed188f0c3619a5f1ac624df12543159fd59621d960d052151d96c937aee64fe88430c1f1ea3c34c510061b6319e0aa6b2984aad083b4ddc362040e1c0338a3306d67220e1c0cdc0798419620e1c0c282ab7c2541910bc14ad00f34196141188895a59fd5d3046222006eb743051b59f6dadb06578a0fd2c8edb1e8264d051895a0c45b4e2a0e0020da4893e513d0c5b0401e984c514820318974e8ac53b9880179384a4818e0283808d5ae4c56b44ac8d7dbd410306bd0c5477bbfa33590c16887f8d01038a56a5a5230e0242bc4c5762a79170c7c49bbef1945915f6c2c8d7d9c22458082979644401a21fe04e95eab16e422da04ac1d2b6d591a95f19a314f0bd6a523315db98ab5ac809a8826b161314b00700c50de49342248b1d1419e2756f61276cf8d90e8c1908aadf1059b44021d6cc99db2835e7a5e735082e48efaa48c12f751fc5394d5f38d007035db8397a56fc236f34292b6d443a88ec409992139000b94231532df61f6be35c0c402193a9b8a0e9dad100b40500189a070380e021a6f690feb4c055644a49496c4e5159db7cb27aa00e6f64a80c6d705a648990e6c3456450a13b8dac4d280fe2cb9e4d25c0eb1265b0b9437a1bcd42eb2c8ad76f4afe55ea9be4002e5b8baa11af057a265c215a851af0596bb9cf339f857b2d2071fc6ffd1ad65f96a3b2dd2e01e41cc8e2d18e3cf004eb74d918821b18c1b12cfa8b984476d0a050c8d32a
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0xa2081b6c861a8861763a5ccdb6430986a2309d8e97439dccdb6430d84a238e1aec74ba1ccdb64225cec36128904773b1d2e66db215a8986b9d86c25120b34763a5ccdb56a269b0d7739d86c251264e8
  let c3:ℕ:=0x9613ef3c57384be541b96f919c46faed92b93ecc5bc0ac4245c4b43c265b091707a88807c269374402d494c98a1d552c557085bb894b36bab521bcfc0ae12fc0402d2861444e41c25906321b3262ae11d561d8ad21b48e4827e76100561d20c0e7a91d4439006c4eea00aca8c3209e4fa10a6956090ca8523457142354ec2458d9a6a1064376a834b18956093afa0ca81d6225ac40017e7483039604cec6ffea006c94d82a2f93aed52a266e7d1bff33b01bc9310a6286a82432a1486199e6b2d8b766bafdace1b469325b6e710959aa24760d1e28c22853e9037d41ee8bf6e6a1019a14836d7041efc1cae66442030b5e4496d05042f3eaa294dc522c5ce09b0154f4654d49aa2f50239b7d53be9496fc198ece65d249080c127c260cb3fd05bbb72b553f130a75021d93016de8050cde5330e8233c44091c45d9e1fc5726d1cd33c608e19e63c5201890d01549499204e9ea61490e2fb153bb45e9101bffe600566f7b1ce1823915c59ecb525b51b1005402f04e38682334e196ca9be61d35167b46bcc5160d2c22d61765d50e1cb26cdde9a6abb453124080f5e967b207c0985138a005d93e45c280e60196257f6b29b0a86b247cc41484e9d74a26a0b50c500289f1e9458d1b03350c1914b1a38bcb693955914cb27eb261a893da176d980db4a4f0e5707fc7333396be95711c7f18b2f61802090a2a33a4ad86c6a965921b9032553840ce15c422ce1e962063280d64b0b4b54846ffee8ebcf30d90058d37bb5c704e850e7117b73de9a587a657738d2a39a133167e203aac4c9ea2f4996ca8b4825b924b529f08b0c04ea145656049892b32224b4e5f611194821b1b456137a87b62256690cd1416c215ba842cc0205032f9
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xf3485a2396caa656b82c13005404b9b2f98ff707fadbea9c75aded586600ba356e6d4336e4ff6711bc4d0654ec433a5b295004d09b06d6b2c5ed7653ee1cc4d09b707fb3bd6b3c356bc34081bc8283b0dfa061e4649a99497a7243890c7943ccf2dfccce0e1aead9832cff0a476f1059ba7db93d05500f3ab4c4e310936444adfa96c4ae6858f90a0e5c34d3cd3f2bb97708cd38c5e849a146b4cb2cc8b6cf6202c02f6572f2a5d3c388595b84566422c821b1891f26a0a324c1608dbb34bdc93fa240a2a3686c184feda76fbd810cfd9f39b462fb196beae9471fd71974d938b70306b0010467f85af289740b4351bb4ba4364f749769aeb1bff807a94238662703ea8673da8346c0c61423a9aad08cf57e19e5b5d9fd85018d9a5e14007117ca3293f63103d5fb36407e66f88e9cd02a2d5831a82645081ca09300546c402391c0faaa19934b6850cf2cd25e56d0f30fb53aae4e96367ccc1b167bc08e9ae12faee914856fbce9689a5f6f3f8e475d33a44009b0311b8ab04305702c39005d6c2eca75cf0dd537905001accf3aaa6faed46c61c0f1000e4011defebb51b645d2fe2710cf0c174c996c144e9e58424e1cd3cebac0ac821b7dcd3de9157ea764e50188358d767fc13ed1350d2f12530fb7fd4f44039007a9e64fb2e6a030499a20da7506161804ad282086c6613a76fbda23b85a9ae391e69813857618a1d524f3a6026dc0086a76dd312fae28496048d6c387a5a80c1246d9254d9f72df2a890644d2e28619968432e14fb766bacf05cf1b1bf3eacf993ca6cd3383664d1ff43311f915401c144da361124441b5680633262b24c28c0996ca867b0b749281871df11b7ac41d62a94d520141b1defebb7e4559e6409391476ca88a67b0b5211091629218807778a79c3d10f05b399
  have e4:ae ad 7 8 9 512 c4 s3=ar:=by decide +kernel
  have h4:P ar:=aa P af e4 h3
  exact h4
def aq:List ab:=
  ac ag 8 0xa2081b6d56430d4440bedb6c861abd36636aa88e285b9db6c861a6cc6d557a88e374b9db6d36430d366385b557eb357a890673b6da6c86330d366385ba5aabf59abd4483bb9cedb69b21869b85ba5aac65facd5ea2311d2e76db4d869b85bb9d2d5632fd66af51188aa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dl (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ar):P aq:=by
  let s1:List ab:=ac ag 6 0xa2081b6d56430d4440bedb6c861b55444136dacc861b0936fb6aa88c36db5990c360a6df6d561288c46db59a4c84dd1df6fa6ab0982a250270a9
  let c1:ℕ:=0x146bd265b2f6fbd137098a1d66de96e6001b8d29b246ad7b7d93a573f4eee24e96ca505b7a2b4da41a1423f2b7f4b8391cc10317a12aa518a85d1a3a45e6eb2a86d1c49033424b92143d3af4951400f0431ff32c66d427032b95aa4191d7b3138cb95a1bdd8b48edb1a908230c7c726c9ea90eb1c0996c163bb1464158d86181be7ace7052d167a2536001b7d5aa49c340e00b69b95b13eca07b53471b89f73d7a3fb6f6fd2b37a98710d8aead3bb044a2dfedc059b120df2c4e1112d29500a96f6d2dd0f14c2d85b374e17a2636b018655e13fb3c4e90d0290fef6f4b3a63fd1b7f2e83f489db9ef38f15e8d91a34dc15ae38e5d0cb5f346b6812bf67cd54d85c97624d3d1e96ca51817468e91bd38f1440deb4b3a63480db23ee624dbd8b1d3a4b73bbf5b46b182a451d23a147889340ca4987ab138a4c8d0e11c61cd5ad3cd3ee459f466c716f474dcccacc18d7b39e99d3234983ab4db678703561bd367479917bb385f8a9dc4c4ea29221bfa27cec67430b2593cd5ac3cfa0d2920167907700a0c2f3ea766daff2ca5313a95f127be8492f710db1956f3ce0d3ec9acc4e157edee69105a61502a4ef138161ae28c23fad60cf0e31449871b160c6a316ca63fdd933b6d75acf0cf5dc4d84ad9d235ed9879bb7b86b9b3fab61b485c121bf7cdc4f0c8d0bbad7215010561f3b143c35ebeaa210b474b011f18672b32041047154260842e8145457a9a63e7921a6e32c448840078f9b25eda592a09153acf0e16d959c5398d145c1fc31a8f0e127e09e5315b0b012315426b202591254800a1ce5d19b10b3c3f6414e298880996c433462b4710a6851ae08318888116970463e05e988c16a8b6fce3cf2ac851e53d89666278735d7602b0dc8b68b
  have e1:ae ad 7 8 9 512 c1 ar=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0x1441036daac861a88817db6d90c331b5544513edb6d46430d84d55118cc37dba5b6d46430daac25118cc47db6da8c861a1cc8e96ab094463395f6db6a32186ac44191d2d5612890e63419f6ec6db5190c33242dd2d56128940884398cac753edb6d46430cc90b763a5aac251281108731958cb
  let c2:ℕ:=0x46afdfbbb0e2a77431adbae84283915522a696e15c054c9e45b67661cd4a9c04ee50a0e263435ca9adad6a7dddc4ae1c90346c0c1463dbd282a90de3fdeee4373adec9434a2c7b6905d5e7e59498cba2137b917f0d3edc9935294de6c52debb06c2d7221b6e430b1b506680dc89aa90a56372e2b44f4fc5ce4ea62b75a71b2144710c63571c05dd144717730b5d92e00e4b6957b82b2ccf148ef78be5528cd7d52946ea890059a6d6ba082be16d58b24ee197f8e36903f8f6f78b6d52aa80512093645e2b4a0a594340480e0cffecc16cc4f10e50ca93bbf667acc2c7167696ca5146bd8a9f4e1d5b265b0516103aa8b917a6844cc2dd261eec5fcb384e0fb105bfcb38585ec4c4d58c4f9c839188cd3594a1603921c4ad48d4866a09aaca0800d08a26b51c35c046222a3bb2b96b13dc98b0e1cce98bebe309b9a82a4572d7c5fd5c0b59537cca423284661b0cc2bfd88cb1f7b20ffce572cad66e72c02d7253a3d03d23b62873ebc02a1a3af6c4ecafdec36d454759d5151d701c5953d3522a4aacfaf49006750879eb22db172c3df265d145b0510066c42c7192342423d2b50b80ce44da44d578a0d84aa9269a5f5eb30b994d1a0700a5acf6c3864938321ba6203d6554db5766bae96dea293bb144d2f48e92c4d3edd95d78d82c2a6aa0c6d5a97ac29e9a4eb10c528a4eedc45c76d64d8af0ece1a0702ca03144daead48575fa082832296933bb6d56348f4de6cc4fe141b86bc6bce2c39f4c4ea57c554c3cc98a964430e168508e28b82a80dc2b146144f4ebc3d7efade37c9c2eca24083871aab92c7f90a260613552407dc67c911a3766baf8db0488ba5970237e9195d620eeec1222ead59adf8d7eafb020a062469b8ffe785d5e9c3848d6862b9970
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0x51040db6ab2186a2205f6db6430d36636aa88c285bedcedb6430cc6d55126ce37dbe5cedb6430cc70b6aafd449b395f6db6430d1a6385be5aabf5126cc67db6d906321c2df2d55fa89368d29df6db6419cc70b7cb557ea24da3486543edb6c831c2df2d55fa89368d3390c89
  let c3:ℕ:=0x14154da0d2ddd595e91e45422c47d517a3cd3abd066d0aa21a693955eee059b79003e835a53d80b486e59dc9a6f0a41141bf1739b469135413edd9aaf33329647dc96407c0876dcac65fc7b5ad61612684707bb4161af127c2cee212c12cdec51ab34f47b7e12f958336cb64f422931d9ade34e0bfc2edd05fcced2ad82191e55f8d414905db5e876c5d991fc882e5554f8fffc1747d717d70c2db6767a93d6cb64ed6b56b6f3fb6723ec5d9064313db685b0b3c6b584e4fb88385b0861442989a08325906015e2fa94f475ee0ab62c4d3e531ef132c9f0a4b01076fc4d48fb0b0110550e83564688595b07d84b146bc3c337267ff9537bec1732c7f645237e12fc4d0505be53993adba2db40d1db17424df8cec184d540a411ec6c1f4514ab1c5717e12c3537bec4e98a1d6211c56b3cb011196558c958ba82ceb230f90756222461738f35d1f1f799265b0def954141198ff4935046d98fff4b68e575f2c7fcf32694b2fb0a7e95e9ee3cf3e2b44560b0c14a747d613654d4cb828e9c6000e3a75dac9ecacc7818c283818c8002dd7a0a1e000377173fd2b9018fd838c14ce90e3644f78b4ae4467c3606f6a9eb700048b82bdb459db893313f448840edd0fb825643e22e0a0fb77729b0738dd77772711ea4780e7a0fbce063d1bb6bbb45755c45c53c56a7d25f35e9a9e8b90d0eb95cad9dec489b591b46eeef5560c4749454495a43adba14486385bb5a9fe336afc7867253c47015a9fb34f99a566c3ed7b3a0fc4aac384103501317a68302839a146b5c696e24fe92b89910f35c650f7226cc4e15775a10a46b5c61582402a5e9237c74c312b3ae1b6765155bba5b3264665d2352a714692c4d654f4760c4695bcb90d7c35e364bd782c150d150e1055030b818d8040cd250eda452e
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x64d4569c629775b07d6a2f0f2cc3b6fdff645ac038e9d76b6c1f52b5eca4e8862c691364cc70c35d147ad0ce128356d7f5a35c5030179303ec14ef9e59334a1b4019d1e887a12b9184d95847a870c38fd070d949c9b515012c8c22116c1f75ed45522857128c887df6679591a9118b9cbe81f47901e2d3ba43fd17a838e4cf2d03bd42246be369ccd6fdbd1b53c70c0ef5b508b9b88995860484d8e3c5e171006747b3970a26c6936d5013a43d4f75da6406c651e3f0b3b9ef46965c16cdb2593ee83f6b53b787008f0660cdc03a8b86ec7c1b346352712656dc7e596bb3d50114a7bd1356cc62f419b4699eb02353a4501d3b5bb8a5000ed7275a56bb3c99a0a1e80538af63472cd7051dad1838c7d7547153bb430f6655150895b868953b14c6b755451c595807b1907668fdc3df01c4516b3f1cddee67fe6509331518e91e3534edcc95c338d4f1014ff1e17216ca0dde924b468631fbae29e74a85b0cbc336d933b16fdfcb3470fea652f455bb66a76617e0b223ce47eebb3c99141f529f2532dd78a9c56f8c578863193f2470fe950a24baf6ce657807b0bc39d618c64f82c88c7ef39123ef650a90d7e95a265bb353f65bb2e53d284ae257424e23ecd015bb8a4a4fef07ab89005336d970c2b8946c05294f8d3181c669fc1ac9212cfdee08ab310369f0bafab3240828664bd88ff8ffdc43d747dd50d440cfd1c3933ce561767993c47d265b279655626a3570b1e50f7c9864f0d501ce47a017ef03e2b7684ae15c04cd16ae9ff65bf7dbcfce9b434d31c57ce1cdeaccd2c041c553d9da72a6265c768c02b2e6ffcec885d06bd75e34805809a6fedcbb0a554d48da6d5eeb03392eba7d5d7c69f663106b728830d4b2653d5d7fd94a506bfcedb4bde572bbf4996c0a6653fad2c6f16beaf3b43a1368522c841
  have e4:ae ad 7 8 9 512 c4 s3=aq:=by decide +kernel
  have h4:P aq:=aa P af e4 h3
  exact h4
def ap:List ab:=
  ac ag 5 0x288206db55a4c861a88a173b6daac861a65a4a2309b6d56430d3699439d4e6e7692891a9236daac861a650e753999dced25126d1a893a18d28
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dk (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P aq):P ap:=by
  let s1:List ab:=ac ag 4 0x1441036daac861a88817db99b6c861abd36636aa890273b4d6a9b4398e4f0b7335584bf59a89409a3489ccc
  let c1:ℕ:=0x1851e3585911c629775a4e24d713f6c9a66716c0c53bcb5c0d1b521b5c659d44eca7e12bf66a2cc5b95c2d010c994c2e3080e296459d2c681b15b7f59251582cc99d14848c591427997d45a3b75c1eb3886e45101c645101e265fbc0f898add23a4b138135c5187e1bfeeadc67e50ce137b9083428293a5c47dba7d65409c4c2e29364f172d4b021c496ddd7bf74fb68648f79b673b3716d2acd93c41ad430188b346821ced5b9b486dea52f016e486ffc383384bb05f5c416e42dc2c17f62ff0e16c86c96cd9e535c7c000d9d8b854e1883e7e719f1831c5c93cd9ce62fd68dc8dddc70e4cf6ffd8579b5870177634eb854eacd8585bd5bf8471724f367361470dc8d979b58502d5ce6d21b7ad74003269747e080d94b6ee46f2b4d6f313f5c57d39b5b8cc9ecee1e555ce6d38640ef1647c5674d095d24d99b5459e193e59565972945e858bcc698c20d5cc2114c7c1b0c440d5cdecea13361ae138795864fefb59461c9cad066db05f854e1e63c4af3f6b794d9860277b0f3574c8c65cc5710269b2f0f3654165dbff84709661521bf84195a336706fc35016dea4300c3818f52193e16c86ef0cdc03384c4da51e966151262311aafc271d8140f304b96aedf8e57e6b5a38542ce858f8f364d6f925f119eecee79daad910a146e7124244c780081711951b707c0d3e7ee3ff262a7723ddfdb451f604d71385c08814c7d5359d265b03df6d2d8b532f710f2db461e18b2dbefb405e34b05b4f49079716c385c372c17ebf7e1512bc0496f38913edd97578ddb480902016c4af9b07d62e218a2411451e3835fb9bfa8bd405bdce635378be44a0a6878d7af85443144bf64c1e6b06857669cfb016deb718d5e5c462c32c4de76754a5a0710546520d7835f41bf173d7b041976ffe979d4c9c3eef0cdee28df70ec7729cfbefd92c1fb4a5c959
  have e1:ae ad 7 8 9 512 c1 aq=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x51040db6ab4990c351142db6ab21869969288a273b6daac861b49449928df6db6ab21869b439cdced257a89327a419b6c861a6d1a8739bedced259abd44993d1d0db6430d368739bedced259abd4499469e8c9
  let c2:ℕ:=0x1a22966690e5e870ad11b96b745c64478492f28656447a00db92d09e7688e593cd853c4fafddbcb585498e502a60475056fa6001074411149d1e40691bb47a63fd260e45560475fa0567df6982747901adba41ff222e29a401b2465bba20051ec1be878e89aed28726ed3276002b99f35c6fd3b16593203a136ac61141be80224c780328e89961a618d168a697c31c13c0bb25c5f47bbdb4e5c0e818789aedf09c30d046914e32d237d4ddc47623cd3000e455e2b813b9f463eab87805f0c4ff45348df5345ccfba6f11bca0ca92b6797814c38c529d61314461d5a185738752b62a4838c8edd6f4d280eb146b278be4636295c701774a0513d30731a638d0cd283597632ad414111a4f512b777d9c239690e50ead2035bb402c38e570d4985d1a7a1c250ead2030f435ce41cc3536419d8699665088f9cc3568433f347a52ee1e55287cd8a1d05c88172076c5daedf223b05f3d4280078a2ebb7d68dd824e789a64be25e0b2230d5a0ded0cfcd5bb403e2b468e9238e72e60c290d629c05dd3a4012310f0ee9d76b414e9485f3ecb001283429313856caad48e2575fa9dce981d7b1ae1530e3b8b85e19da59dbe0b5c596f1e03c38ddac0d461eae0a014cdb628697b16fdf78b4ae4184531732b73cd88d5ae50d018c991f0f343b6cb549dbfa060e0443ce9b639128d96e26ea480a68920119ce44a400d752c1194834d93137763dbd0290de3ffd8eaf411aaed5b9b7cd775ccc76f894cb741bfd0795d5b9b7cd5bbc0635e25c808d9508a56540661703b835b5fc11e26500ecb0cd9267e9eb30b7a5cb890026d41217662fc1adca290a7017756ee29733c1b06153335cad8d93f6cac36cc19468262b6eade5ca30a41140834c125650d9267e7c58610a95e4f30f3
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 10 0x51040db6ab4990c351142e76db5590c34cb49446136daac861a650ee769288c37c36daac861b0540993a39da4a243a490c7c3b1b6d56430d82993a39da4a25021d45863e1b6d66ab2186c14c9d1d8e7692894087519d2db6ab2186c14c9d1d8e76b34944a043a0f358a36daac860a64e920763a5ced669289408742628db6a9d26b2086bb9d8e973b59a4a25021c8c
  let c3:ℕ:=0x2d855e46f1034dba0426f545d0469c99c5391a6a556aa2305f2c782b3ed480d36becebb3705e95c2ce44a1a361541d5142871f2fa6d953bba47cdd5570a8c0100096a6b03bfb6d2c3f1b1a24751eb7faad482870ed68a919ba6b18dd955a81901b2536e305f2c60acdc8a8c65a34e8291058e6d1cc6a4ac122b128397d2b2b3020a9486b057d94d0382fb042aad4b504104b295920a6fb084a0ec15c204cd893c00eb52cc9e9b5a676f3a2160daa4d53b04d143bc0608762d73966c4dea13b18465eec952c9b4ccefacb01d22b02001c944beca9a2a1ce4e943f401076621b208218b010b94a7f4ad504d07481d919e497a20741078952c984e036c0a92b4b8e87a92451d991c14cb8eb10e92451d2800623ddef9cbc928629224f99b8490f14f47309c5c552b4ca5b12b326451de2c7ac74d28392db5343ee62f928019cb468e0f009cb4a18724a9857016369269ed3c38935f3703bb42394e8530ca9b9f203ab4b97cc68e92ed9c6955e16fe34d4acc18dac3a440a5b12bbd31d30e6c0d1acc916b3131e8cd43cc539d74793f080103bee9bc9236e0d1f143915621f4cb6d4d42f751522c5ac0079eadb53f0aaadbce4acd8f119d18cdb3d5ecbeea4fe9b21733ee9b849fd7402685ad11a99f4c9001ee4fa1def383b27e36bf15ef92bbfbc21e88e0b20d75e4435d9a16b0e308c2eb401c8bbb6203ec14ef89ec65449cb460eb99b3244091b27edb9f084a0dc92a599fbba978a69b8501d3b5a9f1bb20dab00f6e5644fdcee11d661efdf214cc9ec3915700ca1c38894fd15cef53bf7464d091fbf7464e39c1b8e32fdd19329d78eca3c541611809316bbb788087ee35983e74cedeed0929525e6699747fc09ba6d88fd518e992f9a7f8d70aca8dc00a907fbac7008a2ca87ef9d
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x8e509e7622eed1e8e4a4cf0f5f134336f3f41708e59568b45d5b9b479013a4a13c3050115dacc17014eb6d811d73810ef1e530076612e1c094c010a8b0f93c303646b23e488f0c1aefecebede5303a44511b47bbb533453a7a818cf93c306bb4aeca43f30948356fbdbac8c918d3b62b834e911b47bbb4a0f9903c30257f0f0c01ec1cc39e62a316b5c5f5bb7955cd70c262f9ded7221004667f7eaa630e0dbef488cc30ac999a6409c763867f1a307867ae9f56b68b88b8dd7ea0756ad717fdd56bf6301e7bb26cabb7c85809cae64e0bfdc8fc299a52835cb663fcc93a4f0c07a714337bb42e55c26d3cdc507e82000459cc34daefddcb440c01df7b0db09b38d75c843b009867f5016b40a411b8ab04372b00ce4c32d807ddfeb4c528354b4a6c896db5cc650126bfeb36123c307a25bcd3255e96e40d0d622cb18b380b47ba2390a34a8c1adc8005ac21ca9a961e907d012af6224df8dbadc2b0eb575fae9fa58702a41f6656aa50d7fa67fe647d5d7f890820ef78cf8904feb3c3017629664a95ddada4893c30f6d1669bd1efd8d8ec08c46e2ac10d61b2d806084ab5cce479c819d8eeeed63b2c884783d62874337e1a3324e93c301e43311671ec7da910807b0f740e00888893c3062b2c073a456919bbc6e9cea0cf0c1dcfb8e8b0790ce2adc378d1ec2cddc018e8789b6a59d0380238b9430d57010d0ccd2d6aed28bfb223c5c383007b0732a316b063a00a24934c52d29b22689a209b783105f0f0c048c00fb1a808cb1c8fd857685b7206255e8e0c01ba0bfd6a9902730006dad5e4051e2ac46fe0b31b9b4ccf82db4d4d34bd260475bece52a73a2430752ef05afcd0f692ef2ed88054a276e1808e828c171df0437ac16e1336bebcccca75f56d32def0cd
  have e4:ae ad 7 8 9 512 c4 s3=ap:=by decide +kernel
  have h4:P ap:=aa P af e4 h3
  exact h4
def ao:List ab:=
  ac ag 7 0x5127040612893820b0558a24eb0938413e182a24e9ccce4f612d5589c391f0c151274e6671d3096aac4e13ce57c305449d3499d84b5562709e3a319f0c151274cec25aab13869278e8a7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dc (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ap):P ao:=by
  let s1:List ab:=ac ag 8 0x51040db6ab4990c3602718ca2389cedb6ab4990c360319449c38e6adb6ab4990c3601528ee7632893882cd5b6d56932186c03ad1dcec651270a8834d5f4e66db55a4c86051dcec651270ea5441e6af876399b6d56932181477d39d8ca24e1d4a8943b1b6d56932181477d3e1d0e7632fd449c3a950cb
  let c1:ℕ:=0xf68a18846d09170118889196191ea8a45ac86df8f37300f899f698f68a18846d09188897011187df2b0498ea8a45ae9cecce553a7d102b63b1fb192ff7561d426965fb7391bcadcaae36ab964cbbddd5c7eed183fa526d79db613744ebe846daed6cd6f3cf4c35954c9b4a771908d1d4e5c179b2f05818aa656a76fb39814e2b5153dd8cbda4af4b8ebf908478de5ffb326d17159812f76a97de3cc46d8888f9326d224c75854c9b49c48d62ac97529dd2812b75b855747c75746fdc0b8216ba4cf4a1407ebb75b7e5979940302f750d811d4b8ebc0fb4ebd326d159188d48fa4ae23a6851aded454faf4e9a146b12bac362b85c0e7111561285ac94d2c7d64b2d4f79d32cbd12b774f0c9b5c71747ceeba7ebc3c16da4ed3aa29b13460fc045aeed12b776b0dbad0995b7195ec34c3e43b936e4f326b0fbef4ab4dab78c0102347b777c90237eb935762083bc217d3e9ba3635000a42cddba7e387cc9ac3efbd2ad36ade300408d1eddd8b30237eb935762211b4d153d093c39446e69bc0010de14844577bcd6dea2858d5a9fc06b0ddd00438c584afd93c3636755c2c7e6d1154015c3f60db5c7b6c2c4ae9ddb7d9da6549aedac3f64f0c1dac7001a133b5aa43d15eb728a90c287059a16aef4f0eca6a90fc111dd15a19eb63676c46c6d47bd1728f0fcee0d7dba7e9cc6d00300beea7aedb48ea2829780d004a9999053a7410d28e800c9ea6af34950657001391ab6e1bff4ecc4f28d8ac46e2ac10d51292c3c32671a4c2de30a7dd2a502ad483cb034a7b18ef6a647d283557615f660d4c872f6e2c4ac45c2ecef44ae0d48325505d666c9aede5854750d55014e2adaefb1e55c4632499f9a1183ce53e459050abd3b8a4f0c39d1e5a9f7854708f0c109296919cc5ad70c196ef16bb
  have e1:ae ad 7 8 9 512 c1 ap=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x5127040612893820a893ac24e084c3513093a9c10d80a246c2d86c256275383331980a24342dacc3612b13a9c468f889
  let c2:ℕ:=0xa0e98bfc20b3379182b021c5a56bf304326ef16709fd41385475584b79376726ef167090a9731c04dbb41a7d0485fcdb5f794d66d567c68a338fb36d71cb5bcf967f8138afa209ac5111677537510de0c8c8d1e48838f9eab0a663f366ef3f366061e599323695683f32c199848a99c5e654d0c09b2cabb6d0190e33d3a454d083777a568699b4529dd124a17aee27d40455eaa2e9455703208a324fd0d6d0ad264c1f5a4c86d183fa54442dd25bcfce92b6290e7015d45aeedb41b660cb3ff5d7917ae9fa2c06316369a55fbbc05b84512b156b0c5acadb41566dfbb21b460fe9698dcbc4c11f19f3933ae9b4f3b1486b812a5f08c4ad7e26dc6c0cb4929e30f34d3af69502229035d3e8b0d4991f70ec0812f83558240805bb4dcda514c0eee3080cf2bd03b02ac3bb6d3450e3053a740ecc9625c468a4f1029d76b326d09a29b4dcdaf2b0041d2c0410bb4eaa2a608464f04584454f12bf669cda1ac3c06fd265dd004f4f8af88b62c592842ea1de98c5bd8bace64996ab306190fbe6367e1f43910bc067d16bbb6d3cec5920013c38a69b70f0c5a8d088a416ed07d182a7a59034d3af401ac1f5469f714dd530262e2903a9ba1648d1d06773494200bc5e467da514c2455ee13c7f3bb6622a99f09e85e6669e200451a76d008550c54de2005485cf05e63d4c0816efb9846d70f3d8c9b49a47d187276b925c512825b8a4940851f17919f1095a03cea8a45af7211c19110062d661e9314f946fc316f9f8c1ad85128e6894f0c2605870cee5a2ce8d92b075cac0117274d39c586bdc5664cf1e2192fe7564c5a91f262504490c797f02cf169b11673696913bcaec26c38c5b895d1b41b454055ed74c48f0c2f85b45beb4f6265d35a1f451be9820c6
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0x1449c10184a24e082c151275849c189a8a24eb09829c18df4a24ea21a8c260a70847c2893ad4613053888195449d433e1a8c260a711033289409d7c35184c14e2210c33a88cef86a30982a04e2210c73311504b
  let c3:ℕ:=0xf4d445ef6ecd8d98cad40d84860aa4afc8e0ba4102844389cc7952b9059abef59fb66163f3b166038065bd63a1da1ab5c9b1e93516f5f78271484861685c9f150fff55b9e0bd7eda87784158286e6f428db3f8196fd504143b968cd70ec1f57b82518af5b93c11897d9835f541cb70390425040aa6454f2950cfcd15bb0bf56a5f9b4b3f34f4ec1b2373332b0e09411ed5c72ec1a5418294a435e401ea55f49d3abf553916d78b50e04a97d5263437ace14ed9fd41159a467f853b72f4d9abcb83825b641160a9f5780d5049052cf79e0e37d544593e1b64590458433f34f4ed904f8748ec4e7add1bc3f3733b6709a941158a9dcc94b2d916662c73b91cbc9b17b30b1256f8748ec4ec2ceedccd5afd5bd472c5b09900f314aaa5c9b1c2d7fd106919fe1954733a62a5d61cb028cde5f1ba322b65cce757c4b83825225e582a42d0a915cb897de0f5540e54e08cfcf04cf4d10e63de44fb825ca3455f3137332033b488b898c8872d2ed3967fded26ca6727ae73f26e89fc1c27344479de4c5ce8ade4c5ac51a6512c26415aff319b0e021e4edee7fd1c16ab5987968c9b5db924b59145ef89186fa49eb503bb733442fccbc9b32b3239c64ccb66c9b5812789752b5f35496bef63ec18790a0ec9b59610a55e5034a20b8cbc0bb1c160a71b1e691513b3780717bdd59818851b5981b797c9c995aedcccf2e2f2ccf3db057f4b925bd5ed91b59996e28c5ce5672596cc2a6f584af506380a904083b0990732e8cd78496a98ccdb4dd8d514aced0eee479a56f8233397ac925a5434b5916b2a91208bc9b661e5a042cfcc283879506492eec59242de4c259a8ce979d604a98f5361e7b96d1642838ed9027d65eee3265a871010599259120b6499456c4840197d003c1b7131e60ac59
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xc962d8c43ce1d8c1e58880ded0339b63ecd0fb91e44598b040e1ce44b50bb3e4c51664a9429bd626824898c1bb95b7753cead3916e03f15b54104164653eb7373bdeb64593fb19589a941380eb1859810b4f33dff2d6a1ce643656724dad41e16ad166a52cfe4f3507f904ac5f33850deeeb999459266b251653234f0d56c6531591eec45433f3456d612044941b1a54eac283850d7d2210b46b917fd648f2c68013b9d34791c027210753045a40879de74d1ca57790245b68645641bfe779fd425fe040ed37e0fc55f442c791336142dbebc26b10a436a9ff78547409c840f91e7c94d3126fcfa43753626d93ab985d9a19116d7d0b42ed85994590a1064143de6d916428e6e5cd457531e410d8c40f958a9f1427262c38738547459295b13ab44485e14295945bbd459062161ad06f79fe56d16785995413efd6d9c26baccc3139bfa37c721626d9726b90630a9bd65012b530406383b4d9ee5f12c67516d4ce00935681c1e4450a0f38e61ade541b376d9c2408d2afd8ffb79b6709453634f16641a9bb5339b04565854049f0614b099042aa5628a76568482e62b5143625f6f38d324f4dfd2a133a94ed1e470116119069f8572196f57c4400a56d111335f670f4d113738a36186e629418ddf047c1e5a1e3534c5a61fad76ea52c046c41858087279684556a335f6a5f547966906c59242dfc1e4e009689cd10c199a41214cac483d2f454d321c0cde0fe009cdf192401c892e0a904599988df82a9bd4cac895f39040a016b8140d850ea17a65ae417b57df3ab5a1f377af056ffd107fce416a7fd32b163de906f1909cdfda8709906eb09907f1f0514d338021e751e34b8719858d789cd14efdc3395bae0b78d7c534cb058cc6d985939b
  have e4:ae ad 7 8 9 512 c4 s3=ao:=by decide +kernel
  have h4:P ao:=aa P af e4 h3
  exact h4
def av:List ab:=
  ac ag 4 0x51270406931984a24d270a163309449a4334938513a18cc05128134ee6a349609c431f0c7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem du (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ao):P av:=by
  let s1:List ab:=ac ag 5 0xa24e080c2512693830b0980a24e268626931984a2602713441b1984a2431d9a4c04e268a4
  let c1:ℕ:=0x4f6b0b0fe8aeeb13db3463e864d6a82f51b369dbef6b35d5003da4c15130f7e8a06ec58d187c85935310035b456d5d46546cdd05791e2c58d986d334f89d187d64f32c58c30de3539365b36f7334f89e933fda758d462d2550b9b1826854f885e1255938634bb6f4dd9c7a1c26d306287a4cf96544d12dcecc137424ecd3349125ba077431bb4bb6f4dd7664125e8e57f45b60052e0ee9ed8b8910f21a7504e35fd5c0cd4aff4aed288d273b73de588083ba3b5c0462225431cbc84a0edf9383b221cb5130f77afaf1aafa950305372415a7b065b718cdda4710db6c72c1a0ec3d3fb32b2618122eb1cb1c3b570118888cade25d195995fb567bf3ac08c05167099053ef78e00bf0fccb82a7ec69376795b6d31375206e4945bf32e7a931cbad06c4979613802ba3f32e0a7db5d7a4c2a9a41c0ba02ee5752e0abe51cf80bad7541be412c2422d9858d888811e9f54f96a479c663ae491e6e8f9186635a4598c30e38c26413f33b5689cd10c50ea162c71e3907092e4f80bd7caeb8062a93616029145990709baa849ccaa01a3364618e3abfbdeaf44c90da6ce552be80eb8e78aed96fcf645b2fe96632e4f789731b3f33b49cd10c1ab2f821afaadf6dfd32b1276014caed9c95aacc0d952b3f3ee4c6c590e32b7897c05b648eaed90a0e5b7f592b6506c4a999858d10ed91e5dcecad88881098ff55373042c12dd84589b6506efcca93afce1164967dbe9344361545bd43ff3ad9bc6a49cdfd79b41b86b42816931df6d43795a4d5663301e4fcc9cd10d54d65ac915d9143900f6fcf5a0ff5346b4fb64e23de544d75ceccb3f366388aa4da0165450c728dbc61ac50c728dbd5695b4e263de512a41bfe4599043b898e4b5ff52123482e16fefade6d62f52d47944398f70a8fb2d4dcff10464ff7940ec48a871b1314ecfd4ef564
  have e1:ae ad 7 8 9 512 c1 ao=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0xa24e080c2512693830be1d0d46430980a2562713471be1d0d46130160a243321589c4d208f874351a4c2602890cc8582b1389a41640e861300ecee6b34990b5582b1389a3d0f8ab
  let c2:ℕ:=0x6c56df34812633abd80a0e77b687fd427c8a6c00d86f052d482e68d2139382bdbb5b40d175190ac85793059c2482f80331c13f9993bc87b9362d9e3569944856d113016641c24e6f85224d53b41ee910ab6e6650c449913e28d8957af973743b5099d456c49278d6958628cd715d913e28c5990709148fba0a3f7d8f1b5b5c17f6816d1e0ab0a0e463b49d9bb5ea04feee9db5c107b65b8174dba66ed315066180736ccd0ad715df1913e28d067eea5ef59f4397bafb8c9c9a66142b663cbba6dd8eb9bb9e3ba49afcd715ff6f00e3e3fd0c9d3b678ee95a15b003bc4a4f80d5a01c3b678ee946565c5760b16774e41c2697be82d04ff12800ca0dd9fdc783ef61e0aed3113ef49685823dc711773bd2213d842b9b3d25d4aed3129bb9516f1d3930a3db0fb7f78cd75deb2e0a46275680d16b2a3003ad3a6a59731bf2366af2ab3c458e61deb3cb4367a08e06caad310c47a17dde2c35213421ef4fc7842b76ab3e40c4906ee36d6a959f94f83cd1ed8c0e457185e4ce60c5cec849f3d87be072665273706f3a4dd24bc4b322205b99e3ba6d4c8a9d0956f69c76020ecedf93033a471d8083bd634c691c430ab4c676f3bfb3c4419a377e3ed00f84a65785fa1bda6198eb8083b48ba05b658ec98e3fe1397ba555196357511b03b554cdb0980ac1639638e3277512bbfa055ee58f68a2f85a567e88fbceb24336b8f773c5a9f356136462e21784bb435bd5c4cdd85334f49ed9abd19eabb53783fe3328b21366632f50e85668afb708ce74a2e58fa0edeab80565e28c3bb733274c4fce9bc3babda4c400e513a3546c16da458ad99518d6385fb980681ba6f2ed1ed84cb770178a2bc5eba5ff5b6774c9eee50a0e263d47d044e9d8e572ef42230163da617dcc6f8cfb94bb6f568cade25f7ccd9662bbda48bf1e0c6d099f8cd2eda6fb922e4b9d458da168d0d92dd
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x512704063309449a4e102c2512690c7a63270a27430980ac51268f4c64e218e3602b1449a441e9d0c64e218c4602b1449a3d3a18c9c44218a5
  let c3:ℕ:=0xab9ab1e1099d45625a779b837fb9634d500f9eec5ae7028cfb8085bd7376f144d66fdb3844c72c58d98d8a2a956556d5edfeef9cf3dd79ecf9952c9f22a755b9932c7f1b5bb5355b91b7fb0338fbbe7f12a995b930632f2299456c1321e7b59578e070c71d50665785f5b7ead31fd75a64c5ecb15a6d6ed4df2f8e5cd456e41265c85595212d9b9fbbe7f41188889cf50c15ac1138665af192e9dca2c81c200fb8a9fb91b046222ba3cc3f7b08bc056e9dcb05f2c22f1a9ba4aa64c8a46d4521274731727e063ecdd6e61ed43fcfee46e4d628b41034ff922bb6345b521262b63af17a3bd05c6f3d9b4737b3d73b5b8b4701188889db2322ba5742111975916d7938b19f6ef81386e9fd6bb3e6dae974d4ed273a2c82044369b08c23293217f1e0485e1535903b639e3ba6d8dd0c58f3af0b58e073fb1865448da5cde7dc260f6ed0945023633e5bd7e04311db15b6d6e4d59b201b3fc7228882efab58db7868b228ac9db63741638fb533bc0bbde15b281068aefaccea2eccefb885a8ccc2c485dacaf17b6377b1602185a127448d793a2d4c50b200db823483ba49d1234e937810c47e672062c692464db5b8d7f136b7a40fdd4f3b568cfee5ee58cb19d45c8a23eb0cc7020cc7a2c886dbb3d6f0e11a22d07bf88638021b3a7644ff20e2e9289c3b5c10db376e91cb124d542fdef810dbba458e3ec15864e58e17a2c82027548455bd7903fdbba4232044c82190dbba481c9fc636f81113aca220ba5351630c6190d520f3d4536e07be6c464bef921678f014ceb1c9fc54cc331e8882138178fffd7b961ba220ae9743bface1392315e7a220b5b7c4d54b925d6399195a561e0a0e147a64a82c6d310032631434cb0479850ffff6b566473933db2741898ceee30590a0e363a56f53b473895919913c9cd10d111642b74e41c252ecf1483
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2cad66c8ac34e037b8034c22036590bf016c5bcf24fad750c779fb0bb6d6a92071d521775b08e4b15d90d35b50900c50c79ded46cc5bc8ad41d580cc308a664b9bb14207b6221c936a3355b003105cefb9b2837661f8db823711773b403ac64b723e41bbcf410e08c207bab628ffc23da61deb213343b9ba9b54b84458f7ac84c7aa918e60db2ab163b7bdeb43608e06e8cd00d3a8186f751bec592ec57236a790dafcaac4bbe7d21274bb627aa9ed66f30f38414033042191d0f381527b4034e376c13ebb3d6cc8ecaf5caaff92159b305c1cebe056199c36c65eb33fbe53f6184ea6eab5dbb07909eedb958e9d4c072ec19147706f9f576cd89ed9cfee6fdc1bec15e7d0544166730e1807656d22bac27be53f67af705598cc23909660f444f1cf3af9b540316f1c7f983420f4cad09269650bfd98c61bd096d60164e2bf9ebe30d3dd4c1d4522d6d50beb3dd53914cc6d9cfd987d893ff99236bfb9a7ef366df28bc3352b30197b2fbcd683fc9a45bb8570dd4a2f1ec2cde64e592bd7705137c08b1b7f9152fee6f4b0dafe56c859246775c7b06b3b3a37cb04f017bccad20535c081bde056b061bd2930f691471828cf53608f3afb30c1527b726403f49b04c1535199cfd987cd2ea96544978821b1afb3a6274ff55a528c23ac50cb5de28c76fa19db719864a399bf3d98dd4e6ce62d88887011f28b2056c413fbba76985f7d334e2f779830b0f782227500ce2ecad66ee9b9b23420b55131b500f1d660eb8535a51cdf6fa0b19b50a7aee0d35403da36995655d00c84d9ae9115bd5ec1b23845a511381b0c5cefacc6591b224639735a51cfe4d0956d08c837d44ec122044d500cf9deb35ee85b43008e7bb5b21359578b5c9ba46ee9162b403f41159b1d1135957403662138fb42ba1b44b30544e5117bde68ed698015bdc177c724db9ed9b0ccc118ce6d56e86d694734037b3a1be7b59578b6e9
  have e4:ae ad 7 8 9 512 c4 s3=av:=by decide +kernel
  have h4:P av:=aa P af e4 h3
  exact h4
def au:List ab:=
  ac ag 2 0x63309449c4d140c25128138618936d8cb056a6d147c3a90caa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dt (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P av):P au:=by
  let s1:List ab:=ac ag 5 0x51271343031980a24e2688160289409c30319589a28d90a24e1e9d8e8632b1346021990a24e3b1d0c656268f4693015069
  let c1:ℕ:=0x322756aecde9e1b9bbba7349d8d5695e9cc8b2c6bd0d3c1cb2f86c18f856d11323b49cd10de9b08493b83475163198f2c84d5544176eb742bc44f2f19329bb52705e03d08c8b2c6ae0c94e40c0cf2c61badd69984c926c6ac210f6d819ab3cb55530ca2e6dd31b835e6e5b9b77c4f072cb3b40cd796332cb4c5a8c64bc1931315e19ad9a64e35547598063303727d552cb9c126a381556e64ced49bb055484e31998ccb2c453e3656ba31cb9e581c1304ad3bf64212336eb47b99b63ba458add5dd323308b4cb6e2866364c3555f5d460edc1ad4f6ee8c72e79903f0697b39350598e9fd2a31137ad4f6edd40b9b97326b5243db644ff4312581c17cb2737cbf462531e41669ade0c2c2ed26d99588cc4821dd34c5c8e9b9b766da7390675349b3f36eba6732dbadc99e2628328362a98f7f429b51bb3459233b9b7664c355406df5186ebb67fd09790359e48d6eb1678b74e933d90f6ce4c755e30462226b6793db606716ebb6494dad186ebb6774ee8e79284cf8be42e094592339e5adf9b4add3cd4dbf5233060037cb783f4a1f758cace8d5f41607669e68974669e55eeeda834a575f2f5bf09ad26c8cd9a795a32b7897b759110fb98b8bd072e796b742c72f58cade25d591995fb750f409cd10d6f5c151c743a0c38ade65e8ef54cfef69a6b661fe2b70471be9d3d03531c405b9b2e301471408ddf1220592a9fd453b6c3a81446bc5eba5d6f5c56cc05cbfdc821b1b229d63e783b5d588a0b844f3975bc0577281b2b513c8a29fb2e63e74c0ece98c76197079afa907d4a7cfad093338eb7e6e71c50d21de724781be628d334736637539b364ff463fd594d14c85dc33e61b5aa2c815b46441d63a06f104dc91d10dc19b30e20bbc41370681b771d20b98f7b048b02d0a046138be5d6910044abcb450fe23a79d50f5b545322f8bcde15b38b
  have e1:ae ad 7 8 9 512 c1 av=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x184a24e2688060289389a61102a24e26910763a3098061289388a441d984c03a146d6511f0ecc2602bd588a3a19087
  let c2:ℕ:=0x6035f58888bac4ced6c1050c82c41de6dccf994302f5f0e486acfecaad80d3959b075302b339f8433453cd32d756643bb03a3a7417f6cb886a3bebb834b554f69989d30d556037d4ed166e0d2ddd48ccf8e3a58dbad26f752836033a3474aac8cd9b7cd1185a1746f8c406ac8ecc0bd2837c33b48cf753fb7fb476aec28f215652b0c37f13892e16aef60c28dbac599736b6e8fd2eaee00c094c4666b052e0a054aace16d40bcede2830569380e024664bcfc4e25ec52d355032f5d0e1f4cb83944d80f580d233cf37c3d2ee440187921526fb910069e167258033f36630fa70504e6cf750eb85310d7366331b3b50951333976c35a0f6892b1f3045285af9186f76ac175f0593b5587966ce30bc74316526d9b38c1c905448d8f8a995b2cab44a7c4b7fbc233cb90a064ec94d82619e66ac84dbd5d89b042b253d549d1239abdeb9e64ed6bd19813ef217fc36693d0a1d4e82a71d431b34f4286b58d78d15c3456d48b4cb2d111e6e9c84e8101663df58c6cf0d6e34c528656cc2882e606ade0ea0faad8d3cccc8142ba1bc6701bd5e810144ec60b4d83d1bd5d0ae1950786d24d3168bb052d973d673f534a2179db8e48c57dd2120b6b5318cb7d54160f442b9ab3cbf455790a28193b90bf0b32139e4c1e0d759ab4cb7786e81d687509e767993b68bed5e0e6ae7993bb74c2c0819e66ba0615c0699fc06b729e5e0dd4c7bddceb9ab344bd4c3a064ed9ae401e3928b4c7538059ae4ec097eb64e752bcc66ad30d9add4e8193b98f766b52f4a64b8c2884f0115f775331b7f457df1976ca53022dc5424a2ebb7ec2d3d1c7b6238eed9c5d1f5bbc05e089f45568193b1ed83cb2139e661c65ece86d50e79c85d930892e38a3c3549fad86d419abb83cba064ef42db961bc3549f9a0b4c4956579f5d0b441766b3b526c8cd10d11565b9b09e31cb94d54f07062cb
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 5 0xc251271344031980a24e26914c230580a24e269145463308c260289389a451e98cc24c950c460289389a4531984993d150a5
  let c3:ℕ:=0x168b2cf9598add8cc94d81c107b90c7776c4cd04d02f12d8cf191258056ed5555507162d2a19bc057784ed02f125de0710ac94cf2c056336c3d959b2afc2d98e101e99e97656656083286e352bc4b6335a034ab2af12d8d3cb4e03113030836e338029d5c532b4c366b78225a0b4c49d65e466037d742d9ae6e5c886acfec117d8cb2d30a31ab185a1387c35e33fb7c3942c321785c8729465b9b0b5712a17a66e5df15f4e8882db8ae48428c8d7a0a31abb56e79c1991197a6e79f0dddbc7712d557a70e3a4636204edc4b7adf52a794f43cfb075e0ff6f58ed5eab062d3cab97316fc64b0b3697c0f8329154d53d51b9a1115493100624553bd2d3c3419b0ef03d9e0ecab2c3941fb6ca0dbbe26b4d690a3493c2322f43c855e9e101e6ec28c0be8fd0c6cf854d4ed562a5288b0674b15c6d3159b6eb73cbdc3c37dedd2b5d5760e79de735c4b63336a335a9ab20b71bae74fa3acab2d39b371b1b30674ad472617c4455828da5acfa061b3455f0c52c6cd78c0dc346cc8870e3b9ed485377706ace0473a8c8a9f811c54b95b9c44611a6d18e62f850cd7100688bee45dae74503731c446b9ee4186ce31569e52413041eb6067ef796e340b36af2c67cd760f793e8f9e47ade0cb4d8cf299fbda12711fe735e15486cc20f2aef37add360e794b306c4b9452075e0ee0490c3c341938d15533505d4d78d62e06c28cfd63360475056fd28cf493ee67958f2d811d4850a3ae74fa0a5136fe75aaa4fb9931597d742d9aebd3049b06041648cca96b6e8cb028eaee00c6cff95653144ca8dd90484760e79603803dd48cf7944b073306015536323b75f6df0c213f36eb49b233abb1e428e00f752339244bbd096eb993302f45ef32dbadf6cc8d419149ba58766663b0579636eb0877568803474216eb49b5228312ac4391df832abac4e8a0d70ea5
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xc336637997213e45b574287228b1b60e796038030d532db53ce5f03ad327622e385cf8e3588b2766e5f72d8e385f6cc28f81d2b322cb9404af17ac0c39b978e179e2762d58a2c820cd4c93c1e9de058b400b66c59fecf916ed8c887381275793aaecbddebc5c42dd356db385ee398b2178569be04716a8b2080580bb8ea90a33b7b986d002de6b07ee51b389e168b234cfb8e62d069f854768b23f5c4b13076507ef8915b36f761bfa3dc3e06c6d86e2dd0648db028e8b2321841c5a64df62221c7c105a159b63e7b08526d105c8ced8d655cb2d26cf9f5d0b66b0a3564494864bc18c59d4bcc3084da8d0ae86cb2ccb9ed655e7591b46331b57b1727a1b2cb441763e752598212334c3555f5be658c15662a6571120e70b1f0c37ea544885c29425a468b2e1100d78bddf1969b54eddb76957b46339b6333574073185ad55a4ed64df1c1066edd0dbadd949cf6d9882d82195d8adf22dd15bc64c5786830ab40bb26d55544b2ef8ecf2c711cc84e6cc714b228b1882f1dc6579633806018124c564d95b4812aee00e0dbf7533bef5683c20dc0cd4f4699abd2d661f4b53d6f366c9b457ea3ace4f28f7edc0e11d57164ff6e4f0931664206eae313d2e33931d686d2d125d8790eb5a64aee0f7512362d32cb44a74447533493bc4943504428ca4df988b6640815d204abb803fab42b033218fdbb1e569413ac04508f8feaf750a708e82e0d2d7c1e5e15ed0af1162598a3b56a3acb0a508c2de3758c4493562695dd52d45b36322cb1a4417a3f74c5d4fb91006abb1e600d2d162177046050a4405be957b6f3ee7756f57663cb72b5e43add2305aff5cc2ebce6d4968f8ee82d0aef966b4c4401883ff5cc2ebce6ef942ba1bb745a6cd68ea2eb12d3d55d8b4791db4142ebce6d837542b316756f3060336a3dd5554c366ba6b2a8b598a048d968f5ceaac851006abb803
  have e4:ae ad 7 8 9 512 c4 s3=au:=by decide +kernel
  have h4:P au:=aa P af e4 h3
  exact h4
def ax:List ab:=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P au):P ax:=by
  let c1:ℕ:=0x286cf2c6998f75b24b4cb2d111e81133c14150530852b22d9a58ef239c56c31ab053c8b0534c3cc340725909ee01e100c9ad1926d550536638066eab525e1f6d3966b8380c0403682337c3073513a44dd67776628f4b7e3dd4f9958032ff72f972086c60fba74b8eaf932e815d588b8e8fce81661cbde235b0c6ad3d485d6d923fe914c28c42b9d25b228b356339e5d128409b4cebad9360c7a213119288f77791778677bb556f2816038eb1e6339e53242feaadcc7b79b8c28c780d9b97ffb777b10c3bccfbe6528c47bb12d37ea2c8aa2d3b833cb213a0508d62f7a614ec15cfb423e6525d4e2cfaeab7902c6cd32e19ce52791705595aa77290d2be962fa93930bbad48dfaeb4b4c853e361b1ab6647ed518c85e1580e79533cd4a58b7e9646674cce9153ef335633047ab21455c36435e7ed88de48fe08542679062a9e1cf866cfb8e40d80f3561b0a3e1789603c87813b681e17894d56919dca2c815b10593ffb2ed4d493068edece0155a0580e19c44b4d20c30e6af7adf0d44e0ede65f90c0f79c7575b7b28d834c1230171b3413cd60ec1ef4102ccae06edcc51664a4e3d0de0c32855681603d0b3a3fd712cb4ce8cdbdfb946361bb1b849b3d333a32abb00ecabc4b143bbab5d6e14e4ac74f0d2c3c75937cfcd9ac2ac3afe8c54dd3f6d15a5ef0ab440270d5a5e1b3cd5f5be3d0302f5f0ec195283cab2d3146e070a37d56f5d9512524e567b0c1101f7b
  have e1:ae ad 7 8 9 399 c1 au=ax:=by decide +kernel
  have h1:P ax:=aa P af e1 root
  exact h1
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem bu (P:List ab->Prop) (root:P (bx ag))
    (af:∀ n code stack,P stack->P (run n code stack)):P []:=by
  have p1:P al:=cu P af root
  have p2:P ak:=ct P af p1
  have p3:P ai:=cs P af p2
  have p4:P ah:=cr P af p3
  have p5:P am:=cq P af p4
  have p6:P as:=dn P af p5
  have p7:P ar:=dm P af p6
  have p8:P aq:=dl P af p7
  have p9:P ap:=dk P af p8
  have p10:P ao:=dc P af p9
  have p11:P av:=du P af p10
  have p12:P au:=dt P af p11
  have p13:P ax:=dr P af p12
  exact p13
theorem closed {w:ℕ->Bool}
    (first:w 0=true) (last:w 348=true)
    (support:∀ x:ℕ,0<x->x<348->w x=true->
      (1342:ℕ).testBit (x%19)=true)
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true):False:=
  bz no3 hit19 first last 1342 ag support (by decide +kernel) bu
end Board1342
namespace Board12350
def ad:Array Nat:=#[
  0x59f1c4f779bb07192cd91045da1d20e684065fe2e470d96cc4bf10147977984a13cc8eb0cd01f9e11180b8b9c50830577b7ace464386fa9b4c8be2fb0d1091e1fb3a6f043890727de24c737f9362,
  0x31d18c09662160db866e90f217597278d1a07391c70d606751cb840129043a75c105f193855bde3b98da37e5bce90642914568323050d38629c40df16f8160c4ff1a30c0b834b6e4390ed06d9c2c,
  0x17b0984450215e1f70d77e34ad99e42d9f02f3578433613d69bb48d22a91407853b4161061820e0f7efa773d0928323d6c6c030a17d08c43d1c52e176fd372cb7630917904b3c1be024d111d8898,
  0x51ba2e90a87542f716409324902348f005dc2430f3877436dc6ee15f03f811896aea3d65e8ec755b2284541070133017409ca4b72468df84ae2470f8701f7fbbb186e2c696209d7446163098e455,
  0xde1d762120f0f6f3373195ec635ce2e516f4a054f0a73d19c8b24251d80e002f8173093c3aa1abdf9dcc66e50b86f9286d3e699e41a1c7093039011087dc3b81a4e3b70b775133a98d2e315e4af0,
  0xdfae23ac115e09af4ce265132699043320d10626fd323189eb825aa2ba93fa9ea48923f91b08c644b22510cc8403d49e0cef476f3979c989da4ca23f11ec76c23c106874437fc49e20f08f82fc05,
  0xd786b43461910c2ef877bfbd7afa4d5a38f088798bc35c40dfc64ead213a09c54dca3811788a841b1f38f1a7703af9d74e827363929c40ce050b28111308823861900b705a42300c4f16f8a7c51,
  0xf207078a9c3de0ceeeb771b8aa3fd1e269d1c06ef36c19aec9b62d31356b8a51517a8654129ce43d21b8f7e7823aa9ce8e125b4289936494649123991607943a21c90b4057824e11488283a81ca,
  0x1f70dec6e636b1978c784e826212308d046621e0e486738f1bb9dd2d82aba5322901c3021350747b1bc89e2ede8644aec96449bd4ca9d08e6e7243891908c5062428093707903b81ba0ccc4d21e5,
  0x12c08ec3a61c2e336eef6f189ac4c51f26c13258dfc3220d4f33790b811964ca7636b12d680b18584289138890647b23d117a88d3bd9d2ce466f633e1938c3a5dc2ec16f8b4059827792d490a45f,
  0x8f3472614d07e8363ca9e52f02780b8399facf35c52dbd65aaec516a8413ea90a42420c0f2a74a3a49c50dd46db33a1958c8661c2be134898c4b6239119c7b43d21bf8cec66432818e8b5059025a,
  0x42e2130f1c7723841bb0da668632618e0c2a5b62d513e09924be25012388fa46b226910c8723b51c88da46c23451a18c7057c26d12289104401900c46f2f729894c485cbebc94829b54c9263d318,
  0xbaadd4ee6f600afb576a96b4a9a4cd25a8fb4759ba47b63891c28dec6ee1a90ae82f3e49edaf507833759b84ca65bc2ddd6a6b515a4acb1646afc52aa90546c9df4e6a6a52108e4468a335106867,
  0x1aa8bbc5c827d13a8958334175e4170ff79bba9dc96e0b13988c]
def ag:ℕ:=0x7e7e0fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e4fcfc1f9f83f3f07e7e0fcfc1f9f83f3f07e7e0fcfc0
def bc:List ab:=bx ag
def al:List ab:=
  ac ag 3 0xc0081ccd660082bf52248e86c3218cc4d660218ec733096107
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cu (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bc):P al:=by
  let s1:List ab:=ac ag 7 0x60040e660042c15624510e660104d66530570ac441d0b12a7330122891020cd660ae158883a19254e6653012289101ced660ae158a4441d254e665301228932080e86b30570ac3a4a9ccca60291228932080a9
  let c1:ℕ:=0x12d17040a2349a19598932fe6010210285a2e20c51dc76d665016d4e46ba87bb76a9fe5d522419ef4487a31247ed47a6f4703163a9241e087a2276d03531dff99d7c9a9c0ea8d330a42a49d16004dc29611f0f21d8b3bb4cc4916d1343d1c06e8143d6c16b5a4d166397d75cefd1d62abb45bfc67077e101163cfa9e151db9a4f3a0786287c8cfa318fddb73695c45df8405879f53c2274217bf7a47f1c676d626cc4173a21cf710d4514251db03272ee7c39b01916cd19d250ed840e5dc4d0f698dfc2dd5b20798a5cc91acaf963b9775e7204d0e6db9f72ee8c9f0f0a180e31a6205cfc2b1d07c1faf60b5ac75d9c488562b5843a9ca0b60cdc4978fb822bc17f4883562307ceac942cc0297e81a20600cf7a24ac3cac1e85b1a7c061c25177f4403999f2b0c0b57674673f8b509ecb51773de707652d703fb1d1758d5266e99ceb2414491ee324817a0f59f2a4dfab589739bc8af5aa7213d8ad4c829e523538c8d02a4198ec479c2b1e6181c3aa317c349bca2ead6c5bf16123524f5217ec439cae46728475fdbd413ef5929ca99730cc19121e6b6b2aeb1a63419127206502a6204ba24235442fc079ec64fd99ca3206f90fc4ade7953c4c90c9bd703e51f52655e64de4f0eb69227dbacafb4aa8b9bfe78f624762c11d1215d8f2ead471f4e43a5c55f12a844bd35bbd651a873cc52ffbf103900ea41f0470afb289735dbf5c63cb73233795f4d5851201da751278bc390afb074886af808d761f1a6d9863563499f67c60e47e1e12b67e4cd9106583a46618db07949a89067b356980e7c336368f0664a38ad301d1a86ac6bf0113232b4c074832c263a56980e1406448092168b594451f159fd8a3fb10121e1c0c74fb42de0c7
  have e1:ae ad 7 8 8 512 c1 bc=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x60040e66b3004173191acc0109cc74310f9acc032106e63a189acc0320f864
  let c2:ℕ:=0xd29a453bd628f246c904a25058165056ec26218fa009eb4476dada20d8f1d5fbc495d6d0f19c2c78e2aa537a6b69ebb21f72192bb612dc3ea8b1655d10744a01ace2ca0ba475442810729c2cad89eb2187e2c004404669f2946010b2985920cd1b2d62a9d50ac60c8f320d0a11002bb829860adce0e1334bb7d2b5acf00e7298b5492413f8268d36d5bd9207b3ceed8ab103173d006286284a8acd87b129baf50f4d7e9d6f45edcc617eba3e97fc2ddb379eff2ef7e1ab35042d95103704323f1f85c12f91c8e59fe1ed39fc13469b6a69b0c87fd84b254d2b7194b344fe581cbacb56a8818bfb4ae178dc5f122158d4c9dc078ff61b26453cec02db4ae140d0a8e3fc0bd032243d6ee43fe19de3312f01650e7d99a28f90f38e8d0f751b4fe8188a2430614a468c1b85189335958f73a72bb042e7a4ca2ad2278f3a22de5d5aca8ab5964410a040d81caf0cee8811ca3cfcbd1128c38fc589ccca129e9dad8eaf730a9ebbe942b90272d62e326c9162c24201bd125bad83855a8f0ccdecc4ead301df98040ffa2446f6d802f546c936801067b659a4373974586a94daf3b58cc3fa0e055e52ad9e69c63fec231706595851778e6a099ffceae70af4bd2a0e29d74bf73aeb9c2ad39b486e7c2cc5b964ea7d2e02116902c10290e8b1dbba85af81b7a80200ebc3eba3e3e1ca54e326c838c45a41a27403e816471d815177a390d4377c91b8115774cb7bd75fe4381d39ac69b1fd03d9291b6f405581cb03b44580ac48b22822c58d2d9c333360295176a2fa20028e1d0672bb0459f394e1247b4f9bcc91bebf475069b6a85fef48aa2db6c9055d82637a0e7a73c0ff21c0e029d0e64360b434eb719ffe601024cf57edaa373adc28e2c750ed4083e0050569549b05177
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 11 0x18010399acc0105cc74323598031398c8581e359807420dcc9b43991acc03a16084732b53664230c9acc0439d0b062b995a9b320c854d66021ce8582318d04732b536641935980873a1608c2a31dccaf56a6cc8328235980873a1608c2a321ccad3218c65046b3015e873a1608c2a2a5ccad320ca08d6602bd0e74319608c33150508c
  let c3:ℕ:=0x1067a637ad31a4abc9f521c7d9215ee41be315eacf31b376862d5b22276b63cdd6de8d60bd321c5efde01d3b1e71aea3c9eda0c2b4fe121873147889f45a3c2ff2b1ac8764d9bcc461f35b81e11315e13e6dff3505321ea9419f5a69ee8879752177b69b796aea3c42fe2d1f6d38fe1187aa0cbc89dd5bdcd3b203b1bbcc364e0919d4b968f793425f5d735ce39b684bebacd30062828a0cfa12fe950a43af96d3330ebb3ec93e13717c507c86a2d1fcb7597579898a9eab3906dd6db70ff0e6b213fcc6935d599b5fd1b36c839dd1ee77cd31f724e0e4a2ae9599878e0f1c702d447ea93a6dc21484e6089b3a60820c0ed84c406fbc9989bd85756051f09bd5801b6cb1e9c8f3664b22f7b6cdcd9d880b637083a75064cb3a84741e14f1dba081128e60a181f2c82864c10a08ad0b1dd71217f0befba6c4d1d893e4edd64143267ca8a3ae39046f9d7334826bb4d8f0f6b8c251d66ede444ea2d4a00ae376081e01575ac660e1163bfd488597d420dd2bdd03a6eba0bf6533fd01c28fc1ffd78bbc20ac124ec1998bf989fa731c54197b0dffecb9bdc28b851bcfe7c803047ba851d600ae34e608b704142ba08089c248f8ae70b90cf5b11fa0383ff833ff47116e8fb3d59b6d496bda555b7b58dffb229ecc5fd9206ebeb089394d026eb96f7a43b4dcdba29facaf963ec2e7cce39b3bc866585a9a64f91361616ae418e309baffe31cff3585414cbf3a6722641be418e309baf97b92f0b86bc17b37922c768faf699a00ce17b42529573b8cd284890165994105e1782f391f5ed94541710562df244491f5ed6fcf0540051297b3c98c39ac62bc617dd9c72b834b546fba439ca63b93be7652c1b2861c92b6ceea82ca249da541d2b4f4c1d5b4075ee111e715c1bdd9ad31840141bc1fb9b14ecea578f766e86b419a08df7dd372955ddcaf16520f96614326029c2f4fe74c08450f6009490c19c8eb2d7ed
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xe99c40f97159af9a7b248470a057ce11924c18e3ab6d1bee3cb41f08ea4921ef69aa7114a226e5925a0f040154b697ce11d418569bd6b378b311220ff5ab3756dad129a7bccdd4ee8cadc479a45d97b3009f35ec4201c8b1bcfcce0b34034276cf2a34f9add1c2a97712ed95dead422e01967a8b1dba4cde880374abe6114c99f226c45083cde4804083a6dac4bca82428fed39edb25080f50dbe54d9976c810b014810d34a6558242153d4a52552051a0301207941bc2ced2a2a0224f516a28a8492cddcb53cc10406c14d14756b313803504d8005114ecda441f4d55399f7965e723ee89903141912266357200f280554077941c8219851803abbc423e1e561008c539a71cd33ac840d320b030b579a356998b93dbee75de84a107f7c97c1af3649e8b4605a422a12c89dbe93c394307716954bb90628dba9ff5da5d31079d833de6d5506e694bccc802cd970256728d26162c0e6292b38fb915f1ba9d34ff6995622b1b317987db821521c8c4190171a1347de23c8df398a893a0f5a6a94f93eb02bbbc380c456ffaff9082a6483c44f0256930aabea02b97ed88dde9222ff961ace78cdd8adc0706c45609f319ab721abc600490144155884f1be156e03833a7d22ac06f2fb20fcd7434674a834695b833f4074ca4b98d1aa08835d409bb6f3fc773b2ebf4b48c6d66668bfa9a9ea3af389fea18e1cb035b731658f1239c710a3525627fe91282c9fef8dd2295b762a9f5c54e799de36530be3a3e8f24584d1066d7e06d2b96ad3c66994f74afaea530cdcdeef1316e79e95dc5fea2a4a78cd329ef16f7b8bf28fcd1363b7f81a2be4f25fd135c598745900f4ca7df6c9b2eb86497c3d8dc0eeadd1ada94e114f72da55e0fde9c8b241e0082b24f842d8c578077c
  have e4:ae ad 7 8 8 512 c4 s3=al:=by decide +kernel
  have h4:P al:=aa P af e4 h3
  exact h4
def ak:List ab:=
  ac ag 4 0x6027040743013820b01489243189d09c288ecf874359709c492290e75321182b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ct (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P al):P ak:=by
  let s1:List ab:=ac ag 4 0xc0081ccd66130061733590c7661300827c3c1d0e66b1d9bcc260218c4
  let c1:ℕ:=0x1318a709c01127271ee73c37f68d585f8a84fdc04dbe1f5a87191d288a6e53659341c028e1c7b9cc9821709b3073b59e5f20afba5936b8532e90af82555cb3b969a9866253e2c1503191a1b5f633c48270ebb8f082af76f0c1e40fe3e8c1a2821f918a0bb6b2b148d513fce5fe0ca40928bd654b3247853d10c2a5a10ba98d5b5fb5f693497491acf455f2f71a85ec4da09346adcc7c05684cd8d1852fd46907f86dddc16a2847b3ff8854a09336be3451d0a73ddab1c3f86dc784157bb78369dc723e932f5fd246b3d059e1bade78e87af3a68f24ac5383681717f16d3fa469aaa30d63519614bd6f3ce99d819cb21691f1e7fb3be68066401dc3fee95c1942d0be4c7209dbbb82d450b51b83bb82d46f9e02829ca4e18a10a0cc99f052853f5496eb95b982306bc24ace5930a2527db9822af88180328408c537178512140449583629e53f8f706b1a9b61b79640be1d2856d9efb25206b70638340b8262767e286d04d5ba17cf08408c531e9f1e3f5c4f13f7c363c8a6bfdb296655ef0a94b97b5689336be346891266d7c68a3a1285356e51a27042e2ab70fc7d67c18cae49dfa7440a51b2c210176112cd5dcedc757c40953fecc198c5d10cb7c96cf87982d269a48959f1bc169372dd37c98853e28d6d3dcbe789f4bd6842c56e4d90f8fcf8c2c98251677e66c0efe99e63ad252f8c7e08cb71ae6dae1bdcf51e8592305514e4c3647511d13642365f58a70ae9704c740c89ddf28d13113ddb0a9898e026df01ce530a557c508ee7b46cf3e8f3cc728571d6f3cb75e6232eb9feb4e5b824c7f1be6842555514c722f5e7e147dcfdea672d355e41589abc31e7c76a12d02aa9325198f8f08425b9972fe2aaca9125085a61e77149606842d81a621abd1224f911775
  have e1:ae ad 7 8 8 512 c1 al=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x18010399acc24d300816b35196c258291bac04d1871e6b35196c25837580a44d188d66a32d84b043479bac052268c582359a8cb58479bcdd60291348629daccb5847a08f86f37580a44d21869
  let c2:ℕ:=0x72a5414e411d021361168826ea7cc3a88c154ea61c40338a109c99fa38c7b7764b4e4aa5272cba2813054951a68144f200e0495f17dad55850457e38aaa28250123e5a4011f9e52c7c7a8b8d79d10440589998ecab885ebc9895f680b45ea9832bb216255f4875cdfdcf280d5357e6e73d595322083312b0500438e4f026af826d203040449bb6601eb35f78c0b2977950701deb147cfac688256903ab26806f571c406448c03d04202b7e95960d50906721192762320284426454c3fd98479827b3fba926c9841a19d4c5414aabacf657a0b3a9939131190a6c9814e314b86d43a19d68f8b7490227db50e7072dad2d36675108310a168b54427c4684226df8290cec236084c6159c1ed13f635bcb6cda26c956c132884e4018cf9452640a51118229119fbb898ee31ae00032b96981303d382cb1b71e3ddc634464ecfb898c12337c4f3200705a403515e7153e7f7172898b0a4aca0f10341085067989282725662ae6ee3c64455f26b14045f69998606a92398132a0e3f9332508026611234ac41a0134c1213146395a8a4474d88248d332c29318ba65ba6e400a474d3cb7a61e519c6d8685e13400c8d13b90f51cdb0b0136f82e64c04dbe11d282b755125bdeaa08b036f192a688d704323c4f7914130105e08968ec019b1a31e66e2cd50c515a40d044c3600028a056cddaaa25c4436dadacabac49e8f282bb1dcc225d1a23988aafa44389988ba4a042aaf01b8713f45128f705702192881f06dc348204a009ac2141b8233228fd1c47bdf51f6b96753add73a174c3135f33049e92a2a82bb31284d22eb638b0548808ea351677027275247bde598a689345854c
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x1809c101d0c04e082c043189d09c189a4c0313a1388618e41047c300c4e8692710c523e1aac16018a08e8692710c52b00c52a94c7e1f0481bc1d0e672b55a49c431144f
  let c3:ℕ:=0xa77d0e819d328572866cea20ee93791c78c7d439d19ae7f9a0fc1a26bef2e814641da43b74048010de0817da549c38f8312a70e216b3284927152253010bc43978d3f4d9e4f0e20169d94bbc610d93233284b524888cd92ae40c289290ec754200ef3524a2a8d8ea9fa71028c6b15a62a29345aa9c40ac50d6879e56cbd7cbc7c43fea041f808b925440b263259f65d10b24e14d662ebdd140bb3d5d4522cd7ef2056286b577ede296a4077984149aa9c51d8106652c41d68ff101a1911b88a7adee68b2a8a25586637d2f1a82d653ae007311bee3d20009708b15a84c4322a0e38b34a620e9994fa3ef5ecb57773ceb05522f32046acd188b10e30e623730063f3421375c21c2c7689b12c33d31ac65bc394a2be30ac4df043145982005936db32646085c39699dea359ea4d74626c9832df5d8571a20aca829d49157057f1fdb7d72a29797c5c5a8edb35162ac5b964a8e8b9dab51473ab6a649d20a3623c78224f5309e50574c228e216155894d09f019d5e9376fdc923626927c24f479415d24e95c07cd8858943f5651e9275d89f9cc9bfbd06f07b8c45b03804895a9a3eaf0d8b98ba6e5905f8b2e7fc9b5e97dcee3d098324dde4dae771e66ee7fd19e8e45736a8429e026df09cad3010f62d2f4afacb2a4db3029dc7d21bc0a34c93367c5c5a7e982f0045422ab321a2b4c150522173307c5372b9364d08c668e15ca994d1497330789b116610848e73b7b2c595769da980acc93fec7dc9b978e08fa3146431c9ac164039d562d5e0c192903e61dc4ccc7655c4307cf999cdb5ae99541d730bd57992961c980ac4c7c7a2becd42a1c32712b93d09671f9e98d93dd8efe0dd75bc6b68361d4d12a0505712d9
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x5d6ecaa395453b44fd1172ffe66d5f24f72d4e32939add18601ff2d8d481ba356d587b9b76b9247d39acb496888429102a965a4676c9fef09f04f8d92435b0bd7dd9dc482f887b4c7f7b6b519492dccb124e2313646524b2c47e7870846348f1a06c31bd88077c90ea87b620ada1eb924a6ae6b69f0c5030e0b0234b9c5219d2d9bcd481ba356154ee4f57b6b8b5b5cfa2439a9222c6cdadae735f458491a77007de2b460c39a4b54e9b3b47aef89d95c6f5dcb93b2a5a3a75e9dd7678bb1ce288b060c5cffa54ec7937ea9eb6ed1ad81eb171403346ccae9115d0fa6362ce3e7eae6be154b2975dbbc1ebdbdb6ed6ceaf35efbd239da1cb2571763db671582a926959c54da1a3acf56c7795b6a965235c9621c8c6eadd02a9fbed6f620081da432406c7d6c8290d9e1c53480d8cc23f39f98b880da5b4100e71f3921992f2290bcedb4bc97ca91b545c0469a88e290b2b64cd467817dfd33a573438fa2c977754e48668384740e9d943364d3511c4d9aa281faa305459f6241387a5a4bb7855f6491552915b904b2fb24e96e75e5df9691de51f76aa81c846588fe628d92b3a2afa467afbaa9a7179daf21cc75a73d2052464813f80132f6f72741e7bc348d9837a9466a308a8edd399cbbd73eae6b5d1e5c5e5d1e04cad9727fa3ff779903068848d677f90926a42a075999767974797278cbc6d8be8a8bc53e89f382bf6da5f2a46d517013b39a0ea134884936bbbb779a12b40e96a128d31dde56ead306f446f79e43937eac831846b3b88d59f901439d5a91fb61808bed627e2c9058bc231e7be0db33e2dc01b0c8a28327948d5cffdc466f2f651c4d92760af5a9ce0d0170c0ebb412089e7828ffee38b1eef40dcdf7691ce76f25f5a60a0b29cf
  have e4:ae ad 7 8 8 512 c4 s3=ak:=by decide +kernel
  have h4:P ak:=aa P af e4 h3
  exact h4
def ai:List ab:=
  ac ag 6 0x180b04e0c0d26027114b020580ac4e26914d258144c05bab1388a3f349609a4c89cc572b7580b756ab1388a692c134993f09d0672b016ead5627114dd692c134993f09ce7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cs (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ak):P ai:=by
  let s1:List ab:=ac ag 5 0x6027040783a1bcd4602b1949c309d0de6a30160ac783293861ba1ccde6b35180ac431d9e0ca58270fc92bc5d0de6b35170863b561e0e6652c1389a3f18509
  let c1:ℕ:=0x401cd68e30cbf498dd70c76e56a699c9881d9d10b551910d55b40d029e871b69482fd0a7a134caa4109503a7d09bd1b95a6b75b4d40243566aef29b1e0ecbadc936f2769aa56a1274fa06034416a151dd0cb1f0024be2706614f50768034c7f4c77587356b5716e425cd2c4b69030bf84b4e3418c7bffdb498e7cd01c8659d6286d4b53448697c1c656b7c951d6e1692c8a618f0d0ba979c1363b58b6f2d68b2d874fa036b16a7868e0f8da8cae186a00e18e84dab0c7869c94fd2ecabe805c22eaa38ca232978caa4006123cfdabb27f0f0e55b3d8dcf7873953ac519a3f52dc87351d66509654b1201d8723ab5321f300c2ac618f16df233b329009b000a6dc22d47ae3ed7392873390b51323e9f58baad5dc651194280c44975b99d6d526642a1b70c7feb542d3467602bd074d5f4977a951152b650305dbcdc7844ddfb9a6a001be8945915c9a3e690071fc70fd911e5117688ba24cc05905f9d54605391ad548cf2296dfd787b16d7315ef71054fd8216060931e7e0c80d8498eb1585cccc13cbdbc39ca645e631b180431e2dbb671d53595488c04511d9468519a046d93f706c68319a1a4b55ad69a208cd8ad479e57c6fa0ec750e4f69e2de37f796e1962456370d236218f16df2339322d70c61aae4d8a00896fa85da7b265ab1dc6511944428c69d5b549626f12d43df2346865184148c8ceaee15acb0d310b99f045c04d7d01299259d1ba7bdbca09b1c94ed414b024b66f106c33ab6a5af1103ca681d192c0118785c9e5fadb00e232307adb0acdac214855a6d85145b1804d334bf902ee593d8d1f4b002a134822bb19c4952450e8c144db0915c606d3a2cb462c1d2b7d2a0199a158e1f
  have e1:ae ad 7 8 8 512 c1 ak=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0x602c13830301388a580c2c056271608a189ccd26027160ac45106d2602712287732c1588a291a4c05ba953887732c158914518ad25ba913887732c158a548a28a6692bd0ee6582b14aa448a2912343490ee669ac15eac52a91228a449ac4b
  let c2:ℕ:=0x35634696c40865980ec258dc76c514405cf62745a04c20c320731407aafc58503e0ac4d5f29a5a04a072374e53fe4b5e1a99158d1973cddee1a0e942eeab96b881374b88c3aad2f91f02d60bfe58a0a4640bf6e98bc082fd6e5e8dcbbf5c942db80e687c63ddf1554a4509b116658fddda1a0e143f6842a62f7f0c2f59188826012b50590074bb096a8f4953b0c31027c5b59cb6765ad8075af569da7dcd590ed876ab73a66842096b4c0a16ca5c0525cb3abee9979435c9efc9ddd39312767ca680a1b579435fa934470fe050c4002978c8d13369910420542802f753c94cbc1810f197d73dace4683991ca689c42ea4a9747dd9c42a62b4a90c88726112a7e4fcd207deb04e3b9fc273e1b2c38d3d2c1831321a9d5741c213a54ae44612e7dec2986468f91e1cd1c8ca0513bbc110a8e1e82c310b5e08b1d20cc6b818c2a401cdca15d382d2db5152985686037037e691813da125b378dfbf3d8460115094ea2119036f500780ddbefdafa6ede54e793740159060c79275ea5ea854ae608bde5bec09d291fe901d12bf7daf2a15a8ccdd81658e95e2b70849e327e80f1590696f9158521df751b80fbefc5b20cc822fe949d6cae31df011bfe7c55c3170ed015c025674154ae8d7e1c4ee0b6bd21ce56148539206d4d597a644f7861c82206f36e6c9633b16a672e0ac92ab5da64e692d624dde4d1f0c7928d54e34eb9282a0e2028efffe3716f6bf40cd339ce3b923922494ef1b704921d07622482dbc097e0c427cc8b944d0a58669cf981d882a974a9c3aa80e8ba7534cf281692687432300c31e082062a1fae5a2e20c3950c7f7443bddccf952324570dc8015054917ded6db51853c7bbb220cf734d863c40680d5493d07ac32d46d1
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 3 0xc058270606027114b0185bcca5627134769e479d0b8582451489230f8ca
  let c3:ℕ:=0x35366842b84e8228a887cf719bb5e467a686a9b065263108a6ce8747c357c559623fee4a428dd376bde4f4d0d06a47fdb694b42f4a1032e9863ef3bcc8035e9d3bde5001d98d0dfa41038c0b0f9d8b016c7aeb8b8e9d061a37059afcd8af375502e860bbe55827de2606436931cb09dfcb36c5420df7b6184f584d5227e84c0c7acd1ef2c32af537b84b1baf73dee4cf86c2f5552632da09d06694f705134022a5c36d290e30603a88ac0d710f01d8b76ce1767b7b02d60bed2bb7b81e0dd37f56604c5d1e5b5e04ce5613533d13d9a6ed1933fe85dd3040050d2606ca479de88747af62d5369226eafdf78e333c62f9e5a1e6e3f84e93b36842c2621aa0c5d5eb2aeaa4d008ab7a5c7556ed16677893173a4540dc959c2d6627f71a2e00dc7d397558d8b30d78cdc9094315fbc81f6b356a968ce27376ceb09887eadc18a695f517698b8c4f0307ef015346d92b74658acb20de72c3c2ba4797366496d5ac0da1823be786a0ed0436e0d1b290627be3a2eca0bb6b80850271ddf1c3efc90a232ed036c058739ebe21adab0ec2bfcb2a119c944ee612bd63a7b1e73865875fafce81712b62985862ef6838b1f158752cd204dd162354b6dc0e5587668ceba82544186b170ee7b4085974b11623b7c14f1eb852b0c69a308014e73caacc31e01375e410cda1aa5b30b1103927858f2b0226c1ba1cfeb62c6b335d072062ca5f94e689b92c385178d66189b188e570016d0bfcb06b691929d4bdcf681a357a5299627b78b787635b590b1a8ceabd204f69c5d8605987e6c1d432a745b52cf0c363fed8d4e67658fc769083330fb62de8db80dc537f72062661f6c5150a026e95a603bb868dd6a2307007a54ec74e672fbf625645f3cdddc8c1c2fdc614d3f
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x14d20f9732c7202fd0c75bee0bd8284df6c269a7f546871f62c80b97ab590e0c0233667a9ecf35a74d5348571977ee93bd6f22222a0df8913427078ed948518f4497506e4620c71bbda7834ab3a1966fa9ab0aa1a20ae2259ada130c24086304d4eab20b45150f44ad0c09841d6ed63d84526a63acdb9097cb507ab924d673f2947fc6c51e52da1eca0ae165b2844020c66ec49498930266d77a16248686037eb94cf0f68b09661ae897ca4893a3dcf42c759e7598936e38ab4949df4a164c5d000c6fde24c481a61c6c1d24748e8b98aee5a9bc17f07234474a418e4d6b715144e0e9801641542151057d3d591907a19354a43ac9aa6ccea29c839fd5f6004172a646a796e70d5a1cb8d84dd90a72d7c4ee5a82f526b915fe835cb8a6b68f6a4a16d98bfb8583af3b08959c8295e79d91a8428b87263805c87341a2a8c497c36e2a059edc497df413bd4d45af0050e78aeeb7c9f235e0c1c822a2615aa559b848669163d6885b48d9e43e6c186949651e12c854355685354cb2f665d32525976886bb0f0583d7422fa691426c459b2258f318d5117b04c034c85892e32d3c5ea288a90b79dff5aa8cfe2c417178cd5fbeab370149e2ef8a7cbad2928b14a417014b2212e7dbe25aee27de0af58974304b96c4f77d9e1e3a4d5645927fa960614c81e54ba3e184e7d3d0f1aa2640f2a65019a1381a0ea80c480858a6587a3405300f1e6b48db7ac8ddca2547fd25645c12a430b90ea8e464689a86865725b13d6867878683aa28bfa661c58ed222fa64331d41325a1125c8554180324ea2aa03d645f21431200e45470c13e8f34684e391bc0d77ce5e07f49c13fd5a81af049319c510da3498cad16639f2a33118d2436f72a093
  have e4:ae ad 7 8 8 512 c4 s3=ai:=by decide +kernel
  have h4:P ai:=aa P af e4 h3
  exact h4
def ah:List ab:=
  ac ag 4 0x7430980b8582bd589c652fd5aa441184c05c2c15e9c443a194bf56a90e561b0960af4e3a194bf56a91148829d84b057a71d0ca61afd5aa44522088
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ai):P ah:=by
  let s1:List ab:=ac ag 5 0x30160ac4e100c0582710cac205f0c058271588620980b04e229f0ac43106c05c2c1f0e9743095eac4521868
  let c1:ℕ:=0x2f9ea405a04e3238053bb2c6cced6a78bc3f80464adeb39e2f739b536c80829d423ced71eb97aa18ec8068dace81231383818e6c39be54cbc11a43f6208c660f8a7089588afaa3a36f77b483acd2cb011453c460219d181cd80c2e5d8a24318f28abd0d7b85159fa97fe812dd35f9e80f229b8c8a7fbcf2669ecfc1d7fba045ea0b226e64d13a2d48188c75357919af07e48e45a87d56695f80a474fc71b977ba8c96250b03f468f81b2bb9e552c4a19e91520511a75484065d936c8cda2141b558e031ab63bf64658f468718a69202102285a9362891489363df274996a44ee12c326436bc5cf8fcc9125c64664c43e6f4a9926cc48e8ed643355921704a4081887318499a626e66dd04dd282680fe322343d20eb5c45cab0d1ae54ed994f38681372c2b15a1000278c8fb51a2ec46220c61b4c07d1043d8a0d62087a36cd0438dac50b56efb56e0774596589420c8816c99319c35dd8d9e5054b1a5a52129763d376d0cc606b352c6898188929ac56980e8f72d821a26204957ff301a8655c4d526f4cd56da5435a5234b5dac7bac2810a81c29042a00d30e45e77990c712fa1c04d449975d65f0c0194cd397a0aca79400af8602e2929b429fd86a8f0088254d63ed651be847ab9383363da80f601cbc2da1a0d553d247a1b80145bcd8f21a80830604b90ebb12d79ab366d6b0c75c9c292022ca8672ec94b3c892dce1b769c533ac842ecb92f1c79b281c06ec5a16414cdf204fa549d0090d10449484e971d654180247e4c9ac8030b3752fe5a8286b132177aedf805c8af5d65ee57ebbca5151e5c6fb56611ec4d538630d570941bee13f030bd63adf86dc5d435f6a07f1d50e5281e40f
  have e1:ae ad 7 8 8 512 c1 ai=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 4 0xc0582b1384034984c0582710cac305ccd461301609c692b0c27d3a1ccc258271e0d4692b0c4
  let c2:ℕ:=0x2662b0ed36aaec4d21da48b1e38ac9dfb340e3c30293bcd86c13b4a92373cce0494873f5d36682e852ab47ee2c90e1d3c6c1541c49d8623ce464a8857b11a683aeeb305d1e4296907ef699378a4ffb0a3f8f9bb4bf2956145dc9219ba18bba0ca8ff4a0e62aee87692e8f016c93c2bcb703916feca1684e055522a5fdd832c8cc0fd432588538a42c652662dbc84183a60adf27c5dd96c81404943750830e0682ed623ac238670645cdad968869fdc776868f0a51d9cfdf11defbe197e184d9ebd83729d94ea50a02bea19be4219fb40080cd15758bb8768ad3d8ba14ec88fea32a22bd394ed135471188b06f0218ba1524aaaf1a2a68434c82658a1ba7017419b42001202c397c65edc079685e27bf82900f483f2937bf68543728041536df2a6c1a02e118121cb8051410b2f7f969863c8b610d861a1e53c96645efadca664e8ff0501250dd78b4224675c19ff863eb11fe2c7ad6680400b11551d810c1120093087a5222519efbd2d521572d9a13b9b5450d9b2d220cbb0f09984fce7b1e3a4e09cb2a390033870a8fe84bb4f9215a783caa5ed51f63af75e4c13e0fbe0cbe70e021d98eefcb40da6589910caa897bfd283498b7f67201d2793d9c93c350bbfc64589c303f56eef36186664589c05290ba10e30f10d4f9ee3352341ffb60df535411852c4cd0bb1418589c032202265c6c5dbe525805e260c44a68d433811fad967783128ba1418ec5891c1640008a28739a48380b4219d3403409187e9c381c8c545199128139d6b53c3c35c90f7b41b4823073a59627025f4a5bae119d1166d534f1488c16445dd6f92e5a216c0b8323bb2c28dea1cffde67c9fee0cf6ad4b1380a221840f6
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x180b8582b1385030160ac4e26924b830580b05627124883a2e1347135180b0522712474362e1348840dccd45827124741e2e1489a441c8d458271243c732e1489a440e8a6
  let c3:ℕ:=0x910b78d54f27576d9366581730376318732b03a75b4440954b84298f231080898d360a48a80008610444bcc95e82a5c31cb6ca341a2382a482104536793199274a1686093d6ef08d93085b063286d3319444a09994d944a81c31e13b7098226ef58812ac0aea234b14e13ebac4157d540fe3dd9a5e93b48886eb1c5cb031c9223c8ac40c01b71f07e2891f27230ef0091259e33f4cc92763bc1bf2243c4cb331c0414d6eb5ffb0c8f122a477d03092ba169d45142c0c32708da61ec68b73b3408e0494949c261474f49a8ef81e66b938f94e1a92d0a6bd4e38e885f43c49f7bad09c0511494f0c34f174a4c0396074cf8d3e02865f28f73e14472442af67e87ecc2a13a1c26fccbba9c5e30af7399c3d671d66abd3a35cfff1ad4ad3c0113a5ad293052709ae8c133d157593a9f4e5cc40b5e43115192a0a9f638ebbd881d9f8c421c31082e244285d092602e6d59338971d1e81a206180cf88add59fab849e83ef527f28c3528d1c140590ec3818e22f0cf921d50f2bb0bba6e6d1464cbbaa5e4a4b285566dbe4218d5417b4878e904430e857921d50c9f44c93340962c488618085c6593f5d0c302a5de2d65ece7052bbf06258867823d99a18225340211e50fc397bdd631b0ca960b17b5542ae15e025a2a1ce285811e22462e9ebd595460e9b2c9db5870a1f9dd4c9120836658943f476c3338c23028aeed873dd771a2875b00d8b0116250851105aca960b2642044f1422cf8d31550618600c0c5dd5e8e705b05332a390051488f1517794c10df1aab20be1564a51f1ef10acb93d8edc317741885086bc9984aa857338c6eed72f22b428e2bb116258860a053234
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x190a4e8f12c95097a802a4113c30d493ab86270e312654863e926e3b3a080bf47056ddd767411f5d9601871c1fd40a70c034f16b38eb3525a6a2496c82fd8b20585b94e96c4b7ad1ce8e0df1b03f472c5bfc4967ec63ebf2f958383e18c651174601840964afa7065cf57f9ed65da8589328ab3d2aa94b3724d78a0f3ca5763b270e8b2c953cc4032c0446230f56d093d3289376bd5feda7ce65850f3a4c28d093d587c7176e24cb2a8aa8dd0ce1c7432c7c12ba0535359813c8aa0c44f0d4356f1ec09c054d2c9877eef02248017812c17240ba18b0579bb3ae9239432b8cb0870524576a2cc1925e3d78255666f0f5f2187fa844e3097874885ca0e0cf608400160208b8e5d47bc848b46305786505c7418eb589432a4e920cad20a1fa86759a9aa54e86ecb8d2484654d8bc13e6b1e46021bd40c2499f83f73582fc0435225d38d3fc2116353f182b5214db8ecaeb172b91c30bced74ab81ae39e0a587eb7a8924f21da21c69fe2685992aa2c70f907f9d7b96473166085c5e187e41ee78b0b8e6069648bcc804969646d19aca82162433b2e675eefcd3c1f05a9b4773d908c5d1f38ab8535020b47b5469aded7a4590504164140239a54591dd2e6721754f811d2480218f0600218f248f9e41de15d13fcb7bce13c445787738501dc0b0c505abaadc55d99bd989da829666f32458001180659a61291373833d8210817464a9bdc4c5a213c2a46a778b21da9c33d4854c6092680302cca3474209b66519134aa98261ba55dcfca9db84468e2a2353b1183893e38925ad9e2e51a3be5e26e2aedb8e0c16811156b8654a1d8f739cf31dfa5a3c80022f432a5743e0aaf573b2c32e6b6b9
  have e4:ae ad 7 8 8 512 c4 s3=ah:=by decide +kernel
  have h4:P ah:=aa P af e4 h3
  exact h4
def am:List ab:=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cq (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ah):P am:=by
  let c1:ℕ:=0x31f4804cb839e186a4a8d61fc663cbc7f45546442e70e4a0c1046aee536f4ba4bf40ba847bff18
  have e1:ae ad 7 8 8 29 c1 ah=am:=by decide +kernel
  have h1:P am:=aa P af e1 root
  exact h1
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem bu (P:List ab->Prop) (root:P (bx ag))
    (af:∀ n code stack,P stack->P (run n code stack)):P []:=by
  have p1:P al:=cu P af root
  have p2:P ak:=ct P af p1
  have p3:P ai:=cs P af p2
  have p4:P ah:=cr P af p3
  have p5:P am:=cq P af p4
  exact p5
theorem closed {w:ℕ->Bool}
    (first:w 0=true) (last:w 348=true)
    (support:∀ x:ℕ,0<x->x<348->w x=true->
      (12350:ℕ).testBit (x%19)=true)
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true):False:=
  bz no3 hit19 first last 12350 ag support (by decide +kernel) bu
end Board12350
namespace Board131390
def ad:Array Nat:=#[
  0x3b18d138c1c2a7a3acf9e10af0105f022bbcda62508d4b7a531c8e58d19b5074d26687af8285dadef2cbb8a5c3a0e2f0b37f0b06e286ef26c477f0fcefb9456dc4df027cf809c2e392b7d9c00237,
  0x790b7695e47703ae9207889c40e05c241f02e4672127351308701c771a96ec8d043917b8b984f31c10c805f4211e0f6f89e3cbac5a2229041dbc87b5a820b203b40fa6f3b758b8658f2724e54a19,
  0xa54d276678b6450d87ec3ee1c0dd137a1b60ca25b3233894846722d8d7066c31e18807a3835c01de66ee2e5f3385a8274137a7371d208cdc64b5458221f8eb873639399c060c2f8e2a6fc7775062,
  0x1bf0de04ba2430ddf1db82ede66752ce96589a846a1e0cebe74b314177091a46e0ff70f77970925b02d011508363ac98d06641d1dfae25a8f9352786b7a9b54b084551ce4b6858c1750af04801bf,
  0x106f0fb80f5daa4bb881baca154e71990c1c5f227792c08ee368118881f84fbf2dedef3dee2e266e12e41630a4546517608fc2f6122873833fc1bbaaada96548ae43117f89c04b62598ee0750392,
  0xdd44c9264131e91342da0e0f31785b7f1956c635a92be13469974852208ee671726b123c8ac3f012c895c48fba6b99c1f20c8e0c63ab199738b8a595aba91c871132618e0c244ed1db0b505a4234,
  0x657ade9636a414efa2450687923c29c50e264c926392dc9223a21960910449c78dfa6e526dd36099346fde0cdd466c32317189e34d523e91e08963d79ea4c306021c80c7061830a10d06bf863bdf,
  0xea8708312179df9dcc6c115e08f8c2f1e96f336e832c9896b1a528a8c943e9bb4251e24ede7603a51cf4e466242f413c09b24641cf0dbc383c4ddcb57a2bb95d49af4c8a198f2270837e9b68dae,
  0x3d29d18e026ff2e115e09d235814188b43a7c66e32710783389286c3c95b48c8b628a7d53de8ba44221310908323c31dc4e927263789968c945c82d0137498c4c31ed0db06d635618c8b904cc232,
  0x47b22550b885b3ca9dc8ebc7503a61cccd0063e3089280888369123074835a1ab0d4718f85bc2be02ef96e8134e99d46fa10107e8363c09c44cd5644b17d740af4502a4591ba8bc45da2ad10a83c,
  0x22c11047bc3dc1e70f287883951bd8c345cc2c41600af84d220a0f287877c3bb5c485d4ebf15d8a4151fe69932c851425a0c0f7d7b6bd65e18e1c65ab1396aeb3d532a8f94129f94f32771378993,
  0xde6e272bc55d2a3bcc6a3bb1dc8e2c7021b908c8343db9eb6e3470736b1982cb064f326d914c5058a2bb13ec9f245ba1b90607ac3cb9ce8e247003771bacca264e31d1850b6c5a62c713b099449d,
  0x4f026d934e98c48d23811368814279e64ed86fd3301804b925b229113f09b44a2248123891447c23591a872238f1bf8d1468633f18e8b4052625a12c094c44222010f07983a81b20cd8668319c3f,
  0x724339197cc8f632313588ec465cead45682b3f533a8fd4049f4]
def ag:ℕ:=0x6ff60dfec1bfd837fb06ff60dfec1bfd837fb06ff64dfec1bfd837fb06ff60dfec1bfd837fb06ff60dfec0
def bc:List ab:=bx ag
def al:List ab:=
  ac ag 4 0x18010399ac74600c2e66a2f160746b300a26a2c138833a190a8e26b301788d380b8e7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cu (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bc):P al:=by
  let s1:List ab:=ac ag 7 0x300207330021441d8e8e6600c49c441d1ccc03b0c6d63a151ccc04e1d8c8329d0a84a73359809c3b19066691d1ccd660270ec64250a848
  let c1:ℕ:=0x13cc85fef2c03a102a903d45e720ec3ff4babf45e83500b7fc64e059467ecd6daf4911064de13782f2c734c61426abb5b11deb48f7fc165519e64c3c9e1d15a2802182b3642e1868ad3f120cfa3d772585986f2f07fe0d0b1b70ac65a0e55adea31c1f0a5fbce430d676f6f3e7066eb4dea9fc1d03d2dea9db52a4d9fd6e85fe91b642c1ddc175147589b62e901fd1783f1d68c9803ae4c75a326080dea9fd19c382b469e0a60543e916dc3e43206404833720df185c9a2b4841c48445c7154110f061db87177553f747de9e9b2f4d7ae430c9238fa13465581f9faf4023641331d99c6e6685d0d3e85743191f18ffd65f9a8bba935b5931ff190b14b166bdef9d614b1ae7d75ee5254a1439094212ece228a2ee36c3282d346cc9a93d651964681931f85f3b828d314ae337014f7a90dba3a07d6a2ee34e5d9c542bd6aa040995508ddfc76c8e6a71290dace23bb95b2d6ebd3cc757720c3b6d4f50c55d8d3906ecce791ca44d9dd3c9b3dee0485f99bde902c251c3906cd04f232eda2cf2ba9fac5ef4f5993a8ae30485f9eb24216708ca76fdbda216fcc9bba8f6f8254b1fd8edb87725e19ab500126da689dddaf20832a13f9dd5c9c916ee8e6435e2cf25197217f3ecc93d75ec31736cad8b8055dec12b9b494c8e074b5e7b8ee9b8b20f8250a145e2d88a37140996210dd3dc977e619ab0ad9c236d7de82aeae7da13b502c41959f60ed559ebc86059b3ea712f8e7f919c9a911260db6b056116af9c72788c3af6d32a7c84f5def55dfd4bb58024da4ae2d348b1a79305bc2815711098c98fef146a780f846b2de6ece9adc9fc53c3d10f0586d8e0db42e50ed20cffc451b90eb727f11c1f76e1fb8a2f1c47733529127618145195db893dc51b4188db2807de3e9c10da188a5ad6a8684439b9e0c7
  have e1:ae ad 7 8 8 512 c1 bc=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0xc0081cc7460082e661300e821449f4e672b09807420e3d127d3e1cd487e39584c03a060a7893e9ad48a2c7a16fc72b0980740c0086b
  let c2:ℕ:=0x484772430fdc82115f51ea74bcbda505547569eabb3b0e67a8f152e286bb831e633e86d8c93c40160d2e79da2f85d0c51051d39180d0d1832696ce2c619258d14405a93c1857b1800218c5f219e4d3bacd2d8a0ca7a38000d3460c9e2e5b38b0c51050a071bd298de246eae28dc91d18649df5013c43820359d85fdbc6400fda3aa0068e4e31f671e0a86ff38f05da7b99e64d101b79833f79c742efd451db6a52e21ab4f61d88b8e9ab468f877b8f136cd8bcec83eaf19b0b2c2030d4469e2477be3a9ece360ae7ce8da337a0f5a7eaf79dc4f9d04337ae435b9fc67739feace52a55de8b7f7498f886d7ff8db1f4521914e7d60162e50333f340b8410cd4cd2a914fd42260a1949cfad234f3b59cfd510b535d1340e7dbb67c9500b535b475b45bbfea42e00d0d6d1a3d99cad16558712b956bcf2693eabc22beacc7c9d89e2014bff4b0ef9e4c19ba2063eadb81980c83a705123f5445c82b26b77fd422805728f4ec6bbb54c71eb0ebb378992bede5ed278e31536ae8085340f3fd44f52b58981b831b571cbedb87ddabf026e7c614c06d855e5dd7c8e863f8b41548f7e9578573260920702daa5d5fcaf4bb5483c128cb20461c82e5b9bf834f4ac23a50b4514dcfdc90bb7047841bb59346418f843b56e13a4c6a14522bc1fbfb73680e4d817930269f638961859c13126793a844a02898b87d1cf64b5b1f446d70de934f86d46585af675941303a756918a2b56a4b002209d57b2418f60cbdf5901776d79f6bc73fd4a05cde1d122902c802dad42454caf6d60cddb2ae78b9992b9b1c1ea58fde851539f530714b1c9987a7d99b550dcbbc08b4c21a8223266627e0ad41c8ab4f48e175cd685654d9a7a65ee02df09ec9d5a5eec5285a8fef46415c889519cb511e3b
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x3002073358e8c0185ccb03a35980313e9cc746b3016031b9978763a3edf4d6602c0856a431f6fa6b30160963d1d8c84a140082d
  let c3:ℕ:=0x3e6444914522be9df5705153c491b04af9c5baa60155e67f3cb740c45004a6ecc05e2645498113406d4218c13c68dc9862d13cbc84f7d84a482c8302086927c84c658597ba6a2a83372fff3c4029d029e686c6579dda1b6a5a4e8b20dd39326922370667b093c84adc8ebd63a5b8c207efad906e9a9a0a051e544a23478e893546828c3d3659dc7135eb5822403463442a1ae81225513659c03020835a32b516cfae5a67a68cb900e90c7ca22d41051715b8d3b5b93b70e8eda7d021a3c051a2e782201c651c2ed3a7ec13850962d3f7b6e59b541359dc4a239b8d8e0181040086110db29614b18597748e3894ea9e8e0a346816a8260488b80a8ba004854d8044a9c4a4f470c3c34a0f9e96b3e09711433c2e490d8ca7833cd06bb064498c325af6148b1d466524d5e004063d90001e0c445186b92850b00eb9393f4c8ae0327edb859369251de171432fe18a025aa26239482f028329b2528cd00c2268a291c8a520eab748a0e062e5a29b61a30d2160d16e0e3b4a5199c5a950a0b7560c8890b597e681712ab9fd2e422c8ca65280b234eeb21a9662748630b90dbe145906056a987242008e8b324e63b300faa61fbdc62512c29b9b12d11093c7189050a8f84dad501186ecb9298c4d83574d60cb28da7d088c23c5a830b221e12390a36a9064225aa4190786430d6a900c14a21e075d308117442b94b284a0a1ce447e15bb686bf5693b834f7c27b26e1c7ae6ccb5095eb1e59b6709dc76c30fd04add76f900d64ef1447d6d4729b0085301a696f6b486fc4f49e8b50c747642d0185d233dd3f852f9a7000d30b0571f488e9de7217442b94b21ce6193ffa12a61e4eca2bccd
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2ad1fb907fb14f90b406879e8fb13caebf6d6b524401e07251d705b5323472070a12bd3466a03c421c851f425c17119943b734e079356741bc2ef5d601231eea1a97cbaf271eb9e776415b647a78b5993134fac76698a680d0b8f055fa50b5080cc5c37a903dd8f71e01d9734a8f11160dc6221c5b6f0e9f15e5f748cc3b04fa0ca147c1ce53203bc7d38d830b700ec9556bc2e3073e3c2d6a80ef4c22ad41cb728014a07601d92a79974e62dc4b4a50459e4b1c1e0aa8ac2a6aa2e294151744e52735e8da380edcefee0bbf380d08039b0eac3db6af554148e7004473994b01f82fe2175f9ce11a5003fecb461b20091cfec5dfec09a50c284d429003d76994d2508522c79c6973da9eb34abb29614dc37d5c4fe877588a9ef33d378edbafd73ff21b16687e84cd3375f90dcf3b11939dc73ec4ce5dc71909734a88af0e93d11430fc323dfd790a5123b7db83d063c1620a09f754eee113cf0d6326e6bc9eb0b6bb0eee91070627a0cefa80babf6acca8a284f965296e14ce8c80c245007525928a14206671e0799194b64a00436557692001b4c3921274c0cc922abf7932d5e578581ae812ae54b758031eff8e893a6d3559e558403a4329901de00287b1645c200b5305ca27a68fb805c2d47019340f3ffa6871d127692429001534942d08b490a40432e1e8887fcd20130e0169711e32a66e55962c063a22a7bcaf05fea24e95924256e0065be99bdd66c0080ad536e3689b2b6f382e3f493abd65a170bb47961abc5217fce7229b5f80240ec9145014609f828ca426aa0bcd7896f0eb3cca1a025a774566d6c76fd8f0585bf858ffebcaeeef8a5cd383b92d3087f9b5ce3fd37b648f636a127701c71b2f98f23bf2e0d7406103
  have e4:ae ad 7 8 8 512 c4 s3=al:=by decide +kernel
  have h4:P al:=aa P af e4 h3
  exact h4
def ak:List ab:=
  ac ag 5 0xc04e080e86a301589c205f0e86a301589c20a1ce86a301f0ac4e106e86330a1cf86b33d60ac4e1e868
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ct (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P al):P ak:=by
  let s1:List ab:=ac ag 8 0xc0081ccd6631d18040b99acbc501d8e8c660184e67135940763a31980bc30df4e66b34952a03b1d244e2633017864419f4e66cb59a4a03b1d244e26330178a93220efc7d399acaf501d244f5713658cc05e2a536643a9ccaf501d244fc7dbd5c4d96330178a94d9908c
  let c1:ℕ:=0x5563093b62e62977616d82dad0be1a6cb284d413ffd6b33a73d7dd8ebf023a50564e75bbff275aefa78ce626b973455ac796015dea68b96c6005328ed6ce1db3a3ceaf277768cd2db45b5f763afd712a2832ab68c1f54a2a2479ce52d75005471d848522500bee9ac07110484db638d7e0b7c8a395db45a14f7be2001acf72458e189f8f9099b0e363cf441fae4c26e71274f06f6f6f1f1acf806c556e4ac9cd40812b1360a40b717d9e32dc161256087e55cdb1fb8cf3a24132a29cb58e8f38d2e5d9187c2ef26c230f728c0f0e376ef0261298c32bf0589228e4a9838ac24e9848e268bf2d564afa24e8becda782a81d86c40408a895312570b992506914dd75c6a2777160e8076665ac24b8471bb6b1afb5f4da7828a558f75c1d05d009e8ed8e35f8d87deaa38d6aecf0a3ac49d5455af759b07ab918b17316b1df8269b92c4b900cc5a5d083c65b1c6bf754b314bf340eef1d467a68e19791422a26e613c4029d91405efb00026f05d1e246d5b2fda00e6751d00d79bb6b1d4826651242dfde9146258ac8494e8c1cdbfe8465a99b90a238a0a6478587cdbc369ab0350786c49a8a0700d7c2c5a229d254e175d24d787c84db130281b611c2627a461402a933db5aa135198e1dc9639e2ba0056a0d29de1d6714a0e997143360ba266d3ae6a5663ba542ade4ca3882822885ba7438914039f7358e74838cd4826058f6feefd0b585bc3aceb078981c64b406f3625d708e2c28c69183da0edda6460f6e7003a92d46cc9a93744cda74bae5246a2286785c99a69206e79df84d7fa01885d4206a08a2843978743ef006b919061b14a166ca8a9c4511c22d4bb52182665386e506d530677abe9ee9
  have e1:ae ad 7 8 8 512 c1 al=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 3 0xc0081ccd663258e8c0285cce26b3498c7460258c2
  let c2:ℕ:=0x7c120c1ae84841042b1d40424456459089b7dc40b55684dc23899521fb1b5004b2f0d1af940a78c82835b739e0410387c120c1ae836ee60184bd57b8beacb50641e0a74c14aca922cc876b5c4300dc602a4ca2d3621738d179b0fcf2cf3e063957d3d793d2a0485230903fa69c933e2724c0830153eab7f640d3b9c7207f4e05501476d221c566ab2ea5e6a015f4bcc9f1c266d3a00bceeab3babc42cf595121d2b0fd2416e6351b2ec4ba40a73ad25d430c88038d6f1b64ba8e3328eace4b75f6a55390660712864573370bf6cb060c8a3579919458d524712cb998763d8241ae36d375cb18ca48f3370923c413126698cbcc9223805d4908bb502e7612df26cba4e9a80865a18c49f480e5d6cb33a458d3e33d86dd15a862e23afc420d8e3a57919229932073458537835717662c9865fd12fcc1ff0675282d4193d08e2f9b540f64b4c4b991b2203ca30cdb6842be9c7a952c724d48508d70534140a1e381eba5b405a6873cc70d126e0e8d13312f7868137038c3a9e415c7ae1af60d8b57ca244df69d3c43851a24c0d82a70a5a403463442a1ae81225661a8714c885c5abe511538a441c7fa651f61e599711dc0913d17897b2ba43a0583624fb1db0270524ea42900fdf7d1e36d9790a56d5c605dcc3761a56a596b2b6c2fb1da68a66bb5a28d42ec81bf630651c0a403a4323bdc35932fb9d7875269f09325191ca8ce3e8f899952b021a063844c7c34475e4712dfbe8bc4be75e491d4e328c09b855871eac1409c46f19db2676010ded076ed5c62b2299b909b84ac1c58d732d12624db3bb16792e3afcdfa2c2498452eee116d6b5e7b6d9ca0e8af57aa7cc866e77f7dce3c
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x6027040743013820b1980bc583a1384130178b03d3a18c9c20d80b032181d0c656270f442bb160e86a319589c3d18047
  let c3:ℕ:=0x1328167274f39644e38c2816cbb265815551c286850d62b83331ed35a6b15918cc45ca78c1d04886441a3afe37bc208d9467944fa41bd73509420ef4d860d599bd5cb5469ab81dc5b3dff9970afd326f9b545e5ce790dcf18a2d43b3162b866333fc4c409b4401b30086d28e8181046f915df1517f7d55583bcc4052120d60d7d95dea5a2a7c23fa221cd43806d22c9dc53ce618355d599884651165739a9624bec327cb1a29633442e3628f7273d2f786463d6032258cd485e8883314ac6a2ff94c495e33e0f843a16c79615302ff8fa4e71ecb8afc35e84b019827bb369f0f3f3042cee5d5f75e542ae23648d324d6852d496e11c455983494227994365ed4aa67b3f076b97373199767c451fc7dde19a8704164d685251c4a77ca6bc4fff31af1f75700f67e0edcb0a3fc116e9b313f5a70b2f4c11bd39d6ee5b84aaf198276b4d5113e7ad41dc4b3e6f5dcaf89f250baacaa5b5a86b0160ab435cb44d5d1d66cb3b46a33b6d45a6424461138b45cc339e086325a227cd42d0f218c754ec6eb32d4cad37599898f0530e5111567dd6c9dc63ff79ca133033b6c299e7390d5652e5d42302a987a3a9bb553ab327c96cb1bafcffdbf6515df8377838a191f439594d12e600b535c7949bbe109a6dd94815882aee648a6eacb485d3686af4cb5d3c24b60d0eecb9bf00750512e96c1753501cf1f788bec481b5066d18c6e029d2c26f1be4be24f91eb9baed05d4c2ad3d4a2b54101cf808b834617d0f27375f1ce7299baedd41c9033250da8e2143703fd3c8a371699dc613e4bcda7cb28a12332b0bb669c0386e4b31e173f36cb67e2a89ba4e819a4491fec8a427e06a1074738d0cd36599f6125dcd01a8f4e7aab35ad08afa980fd8ca473b8dbc3a436492edd5
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x222eab03f0afb108a3f94eb97b2a5f13c17267f0c750b5090b7aaac50faba537ac2219988045f23f2cec68fd4b5317b640c87ea5b10dd3e47c48c782835acb07a5fc9a2c9841701cc2b7898d25d72b61de28fbe4a965d167bf9a707e719a98787ae0dd196551cc1d23dbcc313da6cf7999e3685472ca4b7d59cc10882c08e21d9eb72b438ee3712a69dd516f28cf63520deb9565cda89a66988f5765776346331cc6343372b9dd869ce457218f20138709678ea910695355094238d64ba95598889f78030e59b7d5128af556a3bf56a4b666008a9eafdf294ce98645711be773f9df39895372cf18a2d2db7610ef0969450cc54334eeb9a38d64bb54ad2543714795563020cda24014a2390a5302dc9421c8534445261c10c06505406173cf512b7707474c0c8d9795a60949ce0c32cadc0a5aca56df7154b3efb78afc8879fd853d15c94b775cd136b25d5a4a2a86080e49d8d7ca3edf289cda88c82531e99acec0145be49c53aa82fc004a672ca88b129d90be55df7cb369f730d23a2ca72028130fca903f806ea72cb1c2e1c8f0d3c25b80c0fca44841470ed3809cb3c70068c9ab568a1ed9f240d26e7cda6059806041688421b2d620eeadedee295a14d1e3bc13b8a38db57c97ddff2eec56595dc45a2a7c23fa221cda270dfc0605820dc52a6f6e7d5d5683809298f419286e88026e7c8b369433e604a9c043f5d19cf5435e310656a72a14653d287809422a25369f3d003ba78b36fb3b6040078a9b091920b2dea741358a0a59bc9ed39b19924607f313dcfbfdf8f14af9d991f7705438a1a03204e940204387b7bd5cd636f57122ac752657d6c5f8555287ec4ca4dbd8073af1b394889185856c9ecaa943b22e5062815ce676f8ad5f0aaa0530f5b
  have e4:ae ad 7 8 8 512 c4 s3=ak:=by decide +kernel
  have h4:P ak:=aa P af e4 h3
  exact h4
def ai:List ab:=
  ac ag 5 0x18cc04e0c0c050270a8c620580b0502718c5420980a04e228eac658150a36028114c6582b132883a95067
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cs (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ak):P ai:=by
  let s1:List ab:=ac ag 7 0x30138203a1a8cf602b25c9c28a10ec74301592e67a70f452421d0c05e2c1592e7633d387a31610e86b30178ac504b9d8cf58270f473421d0d65e2b0c92e7633d60a04e1e8c7843a1acbc564b9d8cf58281387a32180a9
  let c1:ℕ:=0x140708ac9415006a899c218a19454e999d3ec3848865084c3f660b45c09a2d56b2e9fe193de5ad97e9792c85e82cc47aa2e94858b98f765542fbba065efee19921a0d9979775b2f5c66125913a384e8ddc6915bdaa0b3173be8ec38caca8a41d1c04b60d3f4b0f9287020dd27f6f61cacb511cf36cc81559372cdaa1021efdf7dbe31e8132000e0cb32370cb434aeab0f535f49988011c0d743824eb1b62b24203181c34957a300c0238769f95cdee6625eca019bd18061c210b49886f998156633e131b9384b19875aaf55663eb9c43eebe378d1cbbe30e2595ad723251f7890d75ac441f1e0de1b110180e736324d4c98270762437928083b5d11ceec8c6d599c43d2a19c96832eeff932329dbed4a871c3d6eea19ed4a9330990c09c394453aa80aaa0b2033da502a18585704e495a6486c22e2f5c1e6b63621297389f60ae8a932e86621e28f375a1187f772f8afefa405cf05cddb97f6dcffb9bc8e0ba39ca9a38a7fe6b866ad3d7898e1f37453ff35f1dfc4274e655a22e637c609d22e3a99985e590f4dda674aedc4d09c8dd734c34fa8fbbc439ae1d001aa6d66f929c16e7d6c7da1fb6aa19008e7a6f462ad884a0e9228eee4f5cb702cddee44929f8a3aa9a3c4255c8cf78cc08779420cd81a61a7d4d09c7d5d20fee2658eef8ec7d52f46e00fabe20effdf72b8dea2cecaf8841d176456e17dbd78970423713c177a3806484e996004ee409ce57d685292fe3d7e507745c1b3dfc3bff6abb97488650957a0c362e08367289d1c3ee08904b6e56db2bae97528ab919e1955c6bab4bd9fb351ac1ddf3292f3c6dc9612390c89ccc1050bebd1569a13c6b18649e46e07b24adbea44525e0ef941e387d90c128d9b3df8d2717baa673919e1bc96a90be2188c0
  have e1:ae ad 7 8 8 512 c1 ak=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0xc660270606028138c6185809c3a319403130138962a319407420da4c04e1518ca04b1d0846a30138872e951a4c650258e827319a8c04e174a8d2632812c873a09ca7
  let c2:ℕ:=0x140d3abc089988b330b68524945ed0df7dcee6935c750b4606d3e6e8c1945a94c5305c9973a4d71d42d2404387a7e085502f8d605389f990b48f00f86caf5efaea52110e464d4f2d6f498b5c69a9e08e23cbb96236a653aeb6c5792b461a1951626895a9dd4798e5cd486341c82d37caa107cdf1a6a782262cb13e6549211231c2dbf3c8d366eb95c643d8be786fb9dabacedd45b17160ddd2868204a4c5b80e54d8faee9e2811461692511bed6aee228628449d250c1c571c04c45856c95bebc266d00365a4bdbf4b19841d5e064ac52c8958b460b25a7185378357225119875515d408a310c218464cb1f2cc6b9190ad96333db3a6af0b321e9e63b1a7efaa28445ecab2c66224cbc8697c382ca2627f62206468998dfefaeda696a803438107094224b8863e5116a5e8d740f3b34c7858e00366c9663edbd9b3f2789ae00eaa2331d488b738eb0550044bb367511827ad7f770ee5b825a6fc00a66ea233072f31e187a3110d6a7e85faa1140ef1584a76530bcd386679f2048bbaad64c27c81326f0111b61171ee098edc294c4203968ca420580b3f511b3affebb9bf3f5218877cc22266c03f28dea402a18d04182caa3d4019a419991736ab8cfc20e52258d0f475661fca5153d591848370f4cdb1ae1f8acf147d02590ed4bc4b258a47329f31bf1eae44a0b32c45a870fc1e658f9850d7a065ee93757f07969bda1c10fa48d9fbff24000fd5a5b5d9a6244851ac93da185f6201195647ccab3ba7fd142002226a60a355b15d5b221888c1290bcb3b9120673024e810b891ba94cd025d198f762cb429a96a00dee3df2611d489c3afa7cdc7f3138787663fdccb082a8032226e77e61e1ab29cbcfe4b32c98120ca21b66375197add845538460b065
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0x319809c18180a04e318616a301789c3a1518ca030a10d460270e854632f14061b0138743215210c65e280a4602c138742a4218cbc50190a54e258e8548431978b050190864e1d0a83c8431978b050258c843ab13854843a18cbc582812c642e8f06a
  let c3:ℕ:=0x3fa349b2a0fec6055d2289838b4641ac034842b7330cf656ca2269707234724d49ae3aca230a0de0039b52dca216bdbbcbd486eb687bb5d9b4083098283ce32f08805b1365a01da180d4113210936179f15402ab1d482605965261ee0d6f6552351b413a01bca660def71b777658647f6579966f4b959c60e24e246f8962d7fca37cb01612938098519d2e2374201bcf94890d6758b5499d30742fd4696f85778b433bd0d1fe58883e258c1f4fc746d2db04914765cb6c20f141945364fb153c2f6435f64e0397c8f7a79450bdb24fa50c118d949591ff300627ad25b453d9be97611f51ed8a4f40151a14dc01200238f8307b6e8891a5b1cc95435b0a42ec46f3f82d22662146956ec3ddf2b487244c9b1d99003c34e642ba47126acb602865c6f7b0186472a24974ed496550465dc478aceaa10926ff88abc55923dcfd315a640880e005215e0e9803f4dedaa0451a904101518a518d2015184197539585f6678aa55ebbbff60f5bec4c3cd8dfea4d3adf188202a37b14a02a33daf54988e0e21785d44ddea28fff89308348f68eb7ec54a5da7d6549703aa0f81fe2158bd035a4be7ee877cfc8ef15f64e401e07d899896d14494a9ff7b076db8c962108dbc06019cec549e97ef2931714902c460688430855dd06c12ec4b955dd06811f485f8e0940efb70b1931a84d4d5e98a4952b63690b491c85abc0ca2d4a629826cf8214368f2fedd54a349136cbd2717bf8cb28ffde0394c5e33cbb87baec6d624f067a04f05e6944d60744a8b6e1f184f380f671e2066f3f2d65c349f6c85879b53a5b78072f791da66d9e6d4fa8c3d316a51ef0376f4b6a2c707802f2033c54b628efb36d
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x7d232e5fb1c6a5bc89bc4408e33d63742ecd921aaf106c36587b3862bb652f73095b949476d0d1b3462380afadba9ee0153a6ed6101c7bfa644ffe18110213e3c4917a20e094acd6b4d17d479f90c7c55244114768cbbd8d9e8a4a3b693d1c333feafc379af0c8537e076efd1aa3f0cd10242c47c78ac175fac365d679aac2f8c011a1b891b0008204e0bde0cfd49addb4d15a0a6c14f017549fb58c5e0bb98b3137371fba1da5cf85a703df193d87bb9e333fe882fe06cedc4704a574fc5a6439010286fe85de06d751079ed64fcbd7ca5f16044040ac31c565bcbfffa1855207d03bb9f89e080c81f901421347b2f8a0455c1f6c1310673c6268fa5fb0e844c6a5e75209996a5d8355eb1e3a418aa28ea41332cf4753261648020c74cd9494797f639beca8a842e934f9fd8c846249603c73b0e126053636869085806011a391a489bc1563996216fddcd21143db971c3ed2d21723485c003e4f8317bf8d67df254c62eb10601574b83d14ec694e19830ec61e5213536af94626983c826d85e1feeb441a4965a62b6dd67238626b531d59d9b7d8de14d7e5ff384de1a4124db5c75dd4fba708693c210f69139204b7f48d57fc10252af6840378745afe00f029cd2402510651d5a3da835f82ff1d71aa9e71db004814577815d77fd9ba1e452942eb087e055a3af208f7f8f0f8e3f3763680a96e89041ed8691e1301d841542dd23ac36d199d30780216d772cf19a1adebd600087d634b4b2dc8c55d3360cad7f532bd31dc51ec3ac20976c39cf419d75b0ac258c1ff533b0857648a60ff89b357a7419d7f569965e806f0559333ad2aba28cb3da9aaf583a08a5a9a43262e675fddb43a7946914858e55dfe631e9714512c07e5541a913032bac4d69
  have e4:ae ad 7 8 8 512 c4 s3=ai:=by decide +kernel
  have h4:P ai:=aa P af e4 h3
  exact h4
def ah:List ab:=
  ac ag 5 0xc6602712c4031980bc4e25881843a1a4c6602b110fc5e258e3843658cc0443f1acbf5e2b12c5346e10f863301114885bf1b2d66aafd78ac50258cb
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ai):P ah:=by
  let s1:List ab:=ac ag 6 0x319809c18180a04e1518c40b0178b0502710cc656150c361b0178b0502718cac43150c45e2c1409c4431986ac43150a55828138c661ab12c884315067
  let c1:ℕ:=0x4521c9897023ac2e79899f34ea0d5573a4a6e9cd0dc39e20151b41dbea325546986903c05202454a0de2845b7b0b9b0e670ed9ab8ceb15ccf40151a97bed88de2347eb109d3cae5d9a9cce36b8cb5ff81d07c4f81fe1f78839235d94bc2f10151ad1616551883ff2f5f901f2779dd017cf044608d281f2777b6274c13d6f5cc6a8c5b6cece28138c429e2782f7a611235751e5b6013a9e620c297639711717832562f411623b650c088bc0d9dac588e385d0985fa465c781f2d781882516925e8e188d902e26c6ca05c0dc12924b2ecfae6e780fee7188eda3d1c3149ba8f4da9b004b17a7f482348d25ddb4a5518a79e9ee3c6b2a2a409d982348d4dda092cb7c81f952115d8814ac6cabba09620890234184c18a4ae2f1b6de04e681749cfe10da1b3188edd27340c22966ebd09a7b4e7f217f2c7fd364480008d9b12c53d6e5efdd5961b02b51027fa9632d7f40905e03cd10ec72d6bade03d4940dc97516b149d9661a753d813a253483f48ca829b3b109f3f8814e46b93b1d87e6c497a071745658ba2065a3f9ec0d922198ffaad2acd733cc9deb4a560be91e226eba03ea71d5435b454f920c833b9abd060467b0379aac2fb623b4278f0de4e0cd8d6d39b903f72600f48e9326f41d8e19e0f89c9306073d1c1e200053cb080470f32300630f4701c9b652055dec99b1372438f958366c3f3a063f742c370b4b52027a8c716c6ba028499afc09e8d9036115045d9a92993dd1bd21faea8164fc818c74e21459262f65740c45411396ccc323f3b2c6b9b86e2ff0cdeb1ef1524a5eb65405a78afd0585439565812aebf8677dceeb9047d90e5392663e77eafbf52e7658bd0221494f8a7f1329ff55be26152648c8207d14fc4af5caedcedba
  have e1:ae ad 7 8 8 512 c1 ai=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 4 0x18cc04e0c0c050271345463142c05e28138602a319589a30d789c2a3b18cac4d18065
  let c2:ℕ:=0xb57d808c09a54291626639245e65d19583d5bc727561025490a458203d468edfbf65ad9f56b383821eafa2c628dbdc8cf03dd83ca0bb364cce226a73ae768c63ad59fd0aced9003ad28e7613a41e69d2aa18d7b197c475ca766f14dd3fbbd85cf03fc75ac1a85cf8eb129026ee6e9d81eb1d4faf161a0eb09a04f818f3085350b74ceb33b12b0396a66e99c409162e7c1157efbb6d0e849027006f93eb0c5b0259d8047a10f69333b1caf4c2fed85836a6a9a3d7027e980e65e264b98edf6468f7e8a8e8798ef98dfbfa54b5b1c937044b08bc1d89efccbcaa851d3aad60122c62973cc4ce3222c969c58c59b620eb26bc48fa04873dabea32674cbb2ef8d8592d192e290c12931353ca559f13456553364a3f20db9d2ba8183ef46d0fa6f5394dbf35212fa1771970c2142d0b86451e445e2e0ed8f70a04220823f0815c30eaec4ef7c49092bcaeda3c3d0391127458e7742171cddfd553b095b00a35d06aef52546ba0d5dea90a111a98adb290cfd041acb0204619fc210faab492a28451e448f1c2e52db3c469ccf1c2e841c94da017d52e7810721b9b97515d86fbc4dbef5235e8dc054869e2fa0108821d60dca76b3c56ec9e2fe82ef5980240a6438d107aa843e80a8c4ef2b740ce6265b93170b9f07dfd48c19bca5d11efe55191f862f0e5d9e3fff10bb7aa8ef7345694c5f18a41f7c197ae3015196d3451afd9cbe0c49c5af9d842089623ce403d8dd035df48c738edea424acc205e68bbbae6ba265007bb89001522ecf02044e021e6ac65af184284b2ec3e16e453ed2c7f9765165518a8f67e10ce4014b8bd39008de77d9275030dae32e2fc56d1f15ad5a4619409b5a4eb7a9dce8d200f670a132b2a3383da6b7d9843a5573a4ac132dc216449538b1
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 4 0x633013830301409c4d2591454631c2e269301409c4d228a90863258ba8234980ac50271348a2a421c4c64b17505
  let c3:ℕ:=0x32d061005649c8a472d3a6e0c78496cdb2611705140f2fec4b1435d024182da420f94528d232381005b0838bd120640a275da6335559318320240d0e06045a306516914eff50c47a25228f5f5d84aa2f91b8b175d1b9e123b3b9b11025ac1747134784b4a2c1c649092a9d14e898f0830802bcd18bc46ea2a8a61c030256a80f32b0403a1528eb24043175f0b8ff091ae8120c16a210280b5592049d025355e82516122f7b8211025ac175a50b45838cb79e75bfbdbd3f794c315f313f136f4ce018104095366f798150632084c5e9fa39b8f784184015487f2e53f741301853e35814e02d425162e781b858183910f121257701040e0b01e894b6400a8423bb2efb91995c1dab52a7049f5a96ce26e06247f88abd3513720401571539fcb1169196db2308633464ec4ee6629786750c3961e126431c1ba0a0ce6ef9bb0d169a3eff87d8bc268f1e4751ced899274db3fb15d6c2c9bf9b46168e94aaa9b9f80bd8b0b34049f6c01df041766ce831932aac730d77b35319f62a02de79b9897b3c4309db653a251a400c416a402c6ef88b80b3519d7939d190f141a5f6d2013b14c882d683051e0b82949476d3a100108040e018256e041034f54b1c4b7c182028f9e0f1582194e2c5d5269deb0ba12bc021c1a5139514680944cc67bd3fa4753b41120d1f1e4b68e7d9e4d04123b029b1c80da8b0613628412039321230819050bddb479de69d06326555255d2d1df0f24ea424ae1aadb84a3e82e392412747977aa323f90dc006a6f3b51aa61d2f114690149cad1e3d7e44a1315a78ab62ef98339095c35004b9ab1a6a494e40a0cfa0dea77038cf8aeb0c4
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x33f7e4378d79c871cff6bcceac117f589ef47a85603e42add69580f91e6eab2ba8cad0a6cd42420910d1e4394d60f81575db76b0990a55a7b33094c0245dd576950608f4cd90da4a9c1dc9cda5e1b015234b4a48866789b91c4ac91bb4b45c37b706258d086a48d6874a8d4876595614c1e914f53728c02b0dc37101f27921d80cd74692dda278aae3897070179740ea9cd8f7a5a44a2ded989d61ce0f041ca844438d2871cb565dd424cd24dd695d7699b7465ab2053c44afad150a61f28d1a08f2f69566cb9965a34598c225307181ddc06a008902963c9a2976b2d8b3e5814db092f8d6a358065ebb6e8019a02fb5314c11a55d585ad8e3752507753d431c999a69aa43b3586354c421c00a3545bc09245e60a34290d627e02d9fa2c62936eb489f214c032f5db75513345b11b83e579a8a01da8b18ad4be368ddece7028220b11b83e47d60aa6780599a7e8b18b9ecf06b90528c6edc68109c38b23e428898e06b7553db8f8555764a63d08909f7717c802a214c5ae17801dc0b243226544816e4b3e582993de4214ca07e15b875595496496098ad190a1c37841840159481522b9cc380b2230f2913ef97d472b847bffce2bd8b714be0f2d095b8bbfd39d27a0c4e697e8fc5d700062b1ca3ebc037420240622292f85aa5326e23c955a4b6db84de23a4ddc862bf55c67e54140ab70b17288200a85352bdac2e8b372b37ac2e88247626360a20aa4bc0dd9aa2b94b3bb08842d25cd7294cb74c7fc21f43969455f1493575bc1306386d3159afc4229a537c92772528a862cad20711391106a5796d80265eb4a525b36c80ae105786c32b48356ead04140dc6d094c5ee44
  have e4:ae ad 7 8 8 512 c4 s3=ah:=by decide +kernel
  have h4:P ah:=aa P af e4 h3
  exact h4
def am:List ab:=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cq (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ah):P am:=by
  let s1:List ab:=ac ag 7 0x319809c4b100c66130178b04e258c16b3498cc2602f138b04b1c4e56b31984c05e2cd38d2582590374b95acc661301789c692cd6096411cad66330980bc4e229d2d259ac12c82b958cc2602b1409c8f3b1d2d259ac15296451d4ea
  let c1:ℕ:=0x205e51aac256a4da3cd391a7e82457ec81cdc8b1ab1008f34ec4c15b23ad3b686ba9126b04687046ad14fc25c2a9cd4db6a8ce202a1089d752b68306933fa536917acd0059f0695a888109441a0a0812616418104089018eb28a06936eb4173ca44e9910563d6fcd8bd3318fdc5e8cb4af6577a5b4b2eb74cf079b7ca7196ad60dcc4152b0a6a1b476fc8c48d2251c9e82d9cfd4d1e358527c458431d82f74595660ca3847d1ab12d8c69904b1eea186ac1f78631270d9274c6585624a5242033b8438856510b01098d0a6c6ab0b630c4bdd87ca22d7f8c1dc792e094d0ee464a24354dd14495a8a495852699006af98d21d89643cdd391897c2d46991f8d5689e3f5f09c58a3b9317178c08e011e44d2374352f23dfd0d1e4a209996a5d886478527534e9b4a96a1a3cc8712b0acbd29c9d6a27682cb618c02d6182be2415c850a16c81fe2b19055c86b1356b3b52173f42db04c9316a961b73517a15e68508eaaa3060ab9315ab235609b1c6b0564f18fd82b26b0ef390a942079435fdcab677065dbb318e34b40625ed4a8ae42355656190e26bde3590e2c774c39761cda0a10d1e54db06aca121ada30588601b8b2d05c0616f9336a7b3248de94c4bce1f248d22610e515d40178859d2b173dfe2fc943479b354d2464886cf94d3a7275131fc98912e726ebb5e5655537b95dd043de23bbf72a18d4b4abfa8f4d4395d87eb0005e6354de54936d82605964ed0a9761fa01537403993ffb12bcf338d2c48f1fe06f158cb74f4f73c3511796aa04f3132868f25cd6792605e3c95b2ac7be6af2cb62d83a875de3e07c739394cda83d50d3ddf567e52ab34592b589f66c0e09fb3845ae9ea615e605eb79e3ccaac4fb390
  have e1:ae ad 7 8 8 512 c1 ah=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0xd26330138962818cc04e2652cd2285c4c6602c13896441d0a0d24ca29236330160ac5027110747134978994520af86330160ac4e220f4e2692f140994520cd663301609c441e9f0e2692f14099451cec66027240f871359a4bc502651a8a380b86c
  let c2:ℕ:=0x5521274d2840f45163ccbc293a0b8e2705718eb39088bf2a9aa7c12b275023166545550b38e1b9274f8aa1ab32a1d2da1450448ec4ffac2ac633ae695269c44d3f4953b8c4400d0a6ca49d648da918803550a54c046a979e6cd01ac4eaa8d087b6de5850cb24724993e92bc8e1a08e312c94676cf09d326a550f26890997c0966952d025381c664891e218890f3d9fa78b8f3f06c98c710718ae2d6cda200d5429533b801013eca03521fc7f8069247d3c76b90bb81310027ae012e94081060e5ab62cf4a5ea501be4c98e6c051ce200d1e75c98cdd0c080d5424a7165a1ceba8686ff5db4cc57dd9a5a337cd978b2eca1af80e8d9d62cb13593f0e5493136c717cf1aaf88ef750d75fd7f950dd8e55b60bdc080d543c16e0d9620080d54fc42fb6110e4447c458d26a189be791b8386f5380812171e09486b1e45cd997bb35fa81f9d2050ad7b685e2a2463bfe6e9495ac66e5c4f3c41a1cdb62e4ce9022488b2ae607f0a05c11b88559cfcf1c91f023710ade286a9ba0f0655f633aaca940fb8dba1bd49cb7863c8fba8dabc54dfd608a9b85429941beab125785642be3ddd258b5c1c224aea28f215f1eefb2b234828074f6f9e32f6cf043568a019c28f84b2eff7682f715664d51bb3a46148b5a599bd05a3171899f0ee2161988798579f4b997f8b3452b886b649a3dfa337ac1796310c0869a27249aea7a8f0e9407aa380ce5a17a5e84c6fc4adc10e1d1459ad4a39eb2778b0d226ae02cc9bc455453d7a37305b63c79ee388fa36ed51b22288625bd3d911cd5eab453f096b67ed2d79e931639685887aadb54c525b4b1dbffa5da0914fe230976395a1503faf627ff10cfee50ff0caf0b2ed1e6c4019d9495ba90d798ca03cc188f362ccf97d6a7390dec99fdde5af7a4b43e090d743dfbd29bc4240f80322e4372ae64d5
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 4 0x6931984c05e259f8cf4ca28c46b3498cc260259f8cf5e2651462b51a4c6613012cfc6b33d78994518cc660259f8d66a33d78994522068
  let c3:ℕ:=0x352481065e69348b06e7034e39b970767583709e42820d9c842ac92a0d29e135248a1ec0df8067501187b1c29675b6708cdb5d90be389cd5a765010a771036814ba1968e1e5baa86a83299a00d188420cd73e206d003551308a65e459870290bb0095497664e389e79b2778bb3ce01831e5a2ecbd863338d716e67df243494fd17dd129d599be9915cb748503650c0359d59fbf72686181bd8c7e140f5207b18577410e2e228f402a229a2bea136311add39cd7561115c062352822601f58057904601deb0552593da487b548a47adb1e227aec6b3ddf2b676d8efedd93a857c8b05a3062913315a11efc0d5509dd2429a1184f664e92168c18aa858146558a4cd0f2614636a2a15b441fb76aeead8bb5762c31f86cf4f72db137e4d846d7144474623548622d9a5411422356c6448d26878b0c8003037b9a224a3d08908311a550b0d0f05521af8a909f8d75decf435695992a426dab35e8cc3834c2938eac69fac6a9b5b8357a6092bf4546666642d52e1c8d5e16122b2046a8d8c6923668a858c04497a6ef61e4264902a1a7a16330fb641458687934a9a9fd36a13f408fc3548b62b15436916682cd63dd59295b73d46b9b99ba7327a1f234542c22615604dec7dbc5944d6cf0803a3fbe393c41c925161a264bc63bec590604102cd447d0a9a3410542c25d7d269790b3af9abf00960954782c691c9e5edfe9fad911c898c5cf19d7e087da14d0b190f13979659a082a161e1410b24649084a7f24c4dbf736bf1c9cd2a182cc0ca28ab6afe3c041e5ab15fdf9ecb8dc337646b32a05675e79a3ed099a274b93c6b74a1931779a0b505cf010d675a4042ca36699b7c452b72d9b3
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x5f4d033a85819d4f92c756a1d76ddb6262006a4b5418f1087182d9096606
  have e4:ae ad 7 8 8 27 c4 s3=am:=by decide +kernel
  have h4:P am:=aa P af e4 h3
  exact h4
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem bu (P:List ab->Prop) (root:P (bx ag))
    (af:∀ n code stack,P stack->P (run n code stack)):P []:=by
  have p1:P al:=cu P af root
  have p2:P ak:=ct P af p1
  have p3:P ai:=cs P af p2
  have p4:P ah:=cr P af p3
  have p5:P am:=cq P af p4
  exact p5
theorem closed {w:ℕ->Bool}
    (first:w 0=true) (last:w 348=true)
    (support:∀ x:ℕ,0<x->x<348->w x=true->
      (131390:ℕ).testBit (x%19)=true)
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true):False:=
  bz no3 hit19 first last 131390 ag support (by decide +kernel) bu
end Board131390
end Green14W319R3H3
theorem cz:OMA.R_Green14_W_3_19_R3_H3_R1.H1:=by
  intro m hm w hw
  rcases hw with ⟨first,last,support,no3,hit19⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Green14W319R3H3.Board1342.closed first last support no3 hit19
  · exact Green14W319R3H3.Board12350.closed first last support no3 hit19
  · exact Green14W319R3H3.Board131390.closed first last support no3 hit19
end OMACombCase1
namespace OMACombCase2
namespace Green14W319R3H3
open OMA.R_Green14_W_3_19_R3 (single_bit packed_ban packed_row_hit)
open scoped Classical
abbrev bd:=ℕ × ℕ × ℕ × ℕ
abbrev ab:=(bd × ℕ) × ℕ
def bit (x:ℕ):ℕ:=Nat.shiftLeft 1 x
def dv:ℕ:=(1 <<< 349)-1
def ba (v:bd) (i:ℕ):bd:=
  (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
   if i%2=0 then v.2.2.1 ||| bit (i / 2) else v.2.2.1,
   if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i / 2))
def bk (v:bd) (i:ℕ):ℕ:=
  let raw:=(((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
    ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1) / 2))
  raw ^^^ (raw &&& bit i)
def ca (s:ab) (x:ℕ):ab:=
  ((ba s.1.1 x,s.1.2 ||| bit x),(s.2 ||| bk s.1.1 x) &&& dv)
def bw (s:ab) (x:ℕ):ab:=
  (s.1,s.2 ||| bit x)
def bl (b:ℕ):ab:=
  ((ba (ba (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)
def bx (b:ℕ):List ab:=[bl b]
def bb (s:ab) (decision:ℕ × Bool):ab:=
  match decision.2 with
  | false=>bw s decision.1
  | true=>ca s decision.1
def bf (b:ℕ) (an:List (ℕ × Bool)):List ab:=
  [an.foldl bb (bl b)]
def bi (s:ab) (tail:List ab) (a d:ℕ):List ab:=
  if 0<d/\a+18*d<349 then
    let row:=(((1 <<< (19*d))-1) / ((1 <<< d)-1)) <<< a
    let cn:=row ^^^ (row &&& s.2)
    if cn=0 then tail
    else if cn=bit (Nat.log2 cn) then ca s (Nat.log2 cn) :: tail
    else s :: tail
  else s :: tail
def cb (stack:List ab) (token:ℕ):List ab:=
  match stack with
  | []=>[]
  | s :: tail=>
    if token<7000 then bi s tail (token%349) (token / 349)
    else ca s (token-7000) :: bw s (token-7000) :: tail
def run (n code:ℕ) (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab->List ab)
    (fun _ s=>s) (fun _ bo c s=>bo (c >>> 13) (cb s (c%8192))) n code stack
def dj (rs:List ℕ) (b:ℕ):ab:=
  ((rs.foldl ba (0,0,0,0),rs.foldl (fun v i=>v ||| bit i) 0),b)
theorem aw {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (an:List (ℕ × Bool))
    (correct:∀ t ∈ an,t.1<349/\w t.1=t.2)
    (bu:∀ P:List ab->Prop,P (bf b0 an)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=by
  let red (x:ℕ):=x<349/\w x=true
  have eg:∀ x d:ℕ,0<d->¬(red x/\red (x+d)/\red (x+2*d)):=by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩
  let bt (b:ℕ):=∀ j:ℕ,b.testBit j=true->¬red j
  let bq (v:ℕ × ℕ × ℕ × ℕ):=
    (∀ t:ℕ,v.1.testBit t=true->t≤348/\red (348-t))/\
    (∀ t:ℕ,v.2.1.testBit t=true->∃ k,t=2*k/\red k)/\
    (∀ t:ℕ,v.2.2.1.testBit t=true->red (2*t))/\
    (∀ t:ℕ,v.2.2.2.testBit t=true->red (2*t+1))
  let cf (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=bq s.1.1/\bt s.2
  let bn (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))):=∃ s ∈ stack,cf s
  have co {x y:ℕ} (hx:bt x) (hy:bt y):bt (x ||| y):=by
    intro j hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    exact hj.elim (hx j) (hy j)
  have cv (v k j:ℕ):(v ||| bit k).testBit j=true ↔ v.testBit j=true\/k=j:=by
    change (v ||| ((1:ℕ) <<< k)).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  have cc (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bq (ba v i):=by
    have cg:=hi.1
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.1 _ h
      · exact ⟨by omega,by rwa [show 348-(348-i)=i by omega]⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.2.1 _ h
      · exact ⟨i,rfl,hi⟩
    · intro t ht
      by_cases ev:i%2=0
      · change (if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1).testBit t=true at ht
        rw [if_pos ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.1 _ present
        · rwa [show 2*(i/2)=i by omega]
      · exact hv.2.2.1 t (by simpa only [ba,if_neg ev] using ht)
    · intro t ht
      by_cases ev:i%2=0
      · exact hv.2.2.2 t (by simpa only [ba,if_pos ev] using ht)
      · change (if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2)).testBit t=true at ht
        rw [if_neg ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.2 _ present
        · rwa [show 2*(i/2)+1=i by omega]
  have de (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bt (bk v i):=by
    intro j hj
    simp only [bk,Nat.testBit_xor,Nat.testBit_and,bit] at hj
    change _=_ at hj
    rw [show (Nat.shiftLeft 1 i).testBit j=decide (i=j) from single_bit i j] at hj
    by_cases eq:i=j
    · simp [eq] at hj
    · simp only [decide_eq_false eq,Bool.and_false,Bool.xor_false] at hj
      exact packed_ban eg 348 _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hi (Ne.symm eq) hj
  have ce (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:red x):cf (ca s x):=by
    refine ⟨cc s.1.1 ok.1 x hr,?_⟩
    intro j hj
    change ((s.2 ||| bk s.1.1 x) &&& dv).testBit j=true at hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact co ok.2 (de s.1.1 ok.1 x hr) j hj.1
  have cd (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:¬red x):cf (bw s x):=by
    refine ⟨ok.1,co ok.2 ?_⟩
    intro j hj
    change ((1:ℕ) <<< x).testBit j=true at hj
    rw [single_bit,decide_eq_true_eq] at hj
    exact hj ▸ hr
  have hit (a d:ℕ) (hd:0<d) (cg:a+18*d<349):∃ t:Fin 19,red (a+t.val*d):=by
    obtain ⟨t,ht⟩:=hit19 a d hd cg
    have le:=Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have dq (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d:ℕ) (live:bn (s::tail)) :
      bn (bi s tail a d):=by
    unfold bi
    split <;> rename_i cg
    · dsimp only
      rcases live with ⟨t,mem,ok⟩
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        obtain ⟨j,hj,hr⟩:=packed_row_hit hit ok.2 cg.1 cg.2
        split <;> rename_i shape
        · rw [shape] at hj
          simp at hj
        · split <;> rename_i sing
          · rw [sing] at hj
            change ((1:ℕ) <<< _).testBit j=true at hj
            rw [single_bit,decide_eq_true_eq] at hj
            exact ⟨_,List.mem_cons_self,ce s _ ok (hj.symm ▸ hr)⟩
          · exact ⟨s,List.mem_cons_self,ok⟩
      · split
        · exact ⟨t,mem,ok⟩
        · split <;> exact ⟨t,List.mem_cons_of_mem _ mem,ok⟩
    · exact live
  have da (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (c:ℕ) (live:bn s):bn (cb s c):=by
    cases s with
    | nil=>exact live
    | cons h tail=>
      by_cases row:c<7000
      · simpa only [cb,if_pos row] using dq h tail (c%349) (c/349) live
      · simp only [cb,if_neg row]
        obtain ⟨v,hv,ok⟩:=live
        rcases List.mem_cons.mp hv with eq|inTail
        · subst v
          by_cases pr:red (c-7000)
          · exact ⟨_,List.mem_cons_self,ce h _ ok pr⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,cd h _ ok pr⟩
        · exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail),ok⟩
  have af (n code:ℕ) (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (h:bn s):bn (run n code s):=by
    induction n generalizing code s with
    | zero=>exact h
    | succ n ih=>
      exact ih _ _ (da _ _ h)
  have cp:cf (bl b0):=by
    refine ⟨?_,?_⟩
    · change bq (ba (ba (0,0,0,0) 0) 348)
      apply cc _ _ 348 ⟨by decide,last⟩
      apply cc _ _ 0 ⟨by decide,first⟩
      simp [bq]
    · change bt b0
      intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have br (ds:List (ℕ × Bool))
      (valid:∀ t ∈ ds,t.1<349/\w t.1=t.2) (s:ab)
      (holds:cf s):cf (ds.foldl bb s):=by
    induction ds generalizing s with
    | nil=>exact holds
    | cons decision rest ih=>
      have h:=valid decision (List.mem_cons_self)
      have ef:∀ t ∈ rest,t.1<349/\w t.1=t.2:=
        fun t ht=>valid t (List.mem_cons_of_mem decision ht)
      change cf (rest.foldl bb (bb s decision))
      apply ih ef
      cases color:decision.2 with
      | false=>
        have dy:w decision.1=false:=h.2.trans color
        have dz:¬ red decision.1:=fun hr=>
          Bool.noConfusion (dy.symm.trans hr.2)
        simpa only [bb,color] using cd s decision.1 holds dz
      | true=>
        have ee:red decision.1:=⟨h.1,h.2.trans color⟩
        simpa only [bb,color] using ce s decision.1 holds ee
  have dw:bn (bf b0 an):=
    ⟨_,List.mem_cons_self,br an correct _ cp⟩
  have ed:=bu bn dw af
  simp [bn] at ed
theorem bz {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (bu:∀ P:List ab->Prop,P (bx b0)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=
  aw no3 hit19 first last m b0 support shape [] (by simp) bu
end Green14W319R3H3
namespace Green14W319R3H3
def bm (ad:Array Nat)
    (firstBits secondBits thirdBits code:Nat):Nat × Nat:=
  let ch (index:Nat):Nat:=
    ((ad.getD (index / 48) 0) >>> (13*(index%48)))%8192
  if code%2=0 then
    (ch ((code >>> 1)%(1 <<< firstBits)),1+firstBits)
  else if code%4=1 then
    (ch ((1 <<< firstBits)+(code >>> 2)%(1 <<< secondBits)),2+secondBits)
  else if code%8=3 then
    (ch ((1 <<< firstBits)+(1 <<< secondBits)+(code >>> 3)%(1 <<< thirdBits)),
      3+thirdBits)
  else ((code >>> 3)%8192,16)
def ae (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>Nat->List ab->List ab)
    (fun _ s=>s)
    (fun _ bo code s=>
      let (token,used):=bm ad firstBits secondBits thirdBits code
      bo (code >>> used) (cb s (token%8192)))
    actions packed stack
theorem be (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab) (holds:P stack) :
    P (ae ad firstBits secondBits thirdBits actions packed stack):=by
  induction actions generalizing packed stack with
  | zero=>exact holds
  | succ n ih=>
    let bo:=bm ad firstBits secondBits thirdBits packed
    change P (ae ad firstBits secondBits thirdBits n
      (packed >>> bo.2) (cb stack (bo.1%8192)))
    have dg:P (cb stack (bo.1%8192)):=af 1 bo.1 stack holds
    exact ih (packed >>> bo.2) (cb stack (bo.1%8192)) dg
theorem aa (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    {ad:Array Nat} {firstBits secondBits thirdBits actions packed:Nat}
    {before after:List ab}
    (checked:ae ad firstBits secondBits thirdBits actions packed before=after)
    (holds:P before):P after:=
  Eq.mp (congrArg P checked)
    (be P af ad firstBits secondBits thirdBits actions packed before holds)
def bp (count code:ℕ):List ℕ:=
  Nat.rec (motive:=fun _=>ℕ->List ℕ)
    (fun _=>[]) (fun _ rest n=>n%512 :: rest (n >>> 9)) count code
def bv (b ay redCode az blueCode:ℕ):ab:=
  let red:=0 :: 348 :: bp ay redCode
  let dd:=red.foldl ca (((0,0,0,0),0),b)
  (bp az blueCode).foldl bw dd
def ac (ag entries packed:ℕ):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab)
    (fun _=>[])
    (fun _ bo code=>
      let ay:=code%32
      let az:=(code >>> 5)%32
      let red:=(code >>> 10)%(1 <<< (9*ay))
      let dy:=(code >>> (10+9*ay))%(1 <<< (9*az))
      bv ag ay red az dy ::
        bo (code >>> (10+9*(ay+az))))
    entries packed
namespace Board25662
def ad:Array Nat:=#[
  0x90ff0ab7650605aa0ee043d5de86671737bdc249b14d10e3a330aec71c0bc83387b9efe98d68f49af4c60665bbc5b3711868cb10df157bb811bd899138ca16c638de70d110e0f47de670ba64dbfe,
  0xfcf08295b1cb7b22844bb45ac2470c2b7e8785afa57523e30dc2da0c083f7c54de22cb0e0c34e102714386cda6660966062c1e790b9e0ce4e5a8844286d3d70c2799e24972c854e3b712b7d55dc,
  0xe03f1037e55f864521a10947991db0c83774e4658417708e624ce088ca0c3c3a4a4ccc71b74a37baab8a173872cc485cbd412701e36710782106c64e0eab75cf5958370137c13609a638096c85c8,
  0x8ef4249e30ca459f28953fe74339c99a8c7430c1150744371c5da5fcdc9eb67963ae0c4ae6cf0d5d822a8ccd4877841c4cc146021d770f56b8a2b4451d48e9a37ce16ef8713d354320098c442200,
  0x1c70df836fc2c99c419148287a3cf1d08ce83b411a71e38a5894c4757aa138f3570337e9724b364f417188f83c013589a44be2431100797915c2be02efd6c10b7a4f1a78523465e17d096b7cf203,
  0x640ad256344dd2468c785a81ede1bf06b1415e48f83e259aec9b5bb281d1ec8da32719303e3c82e32714f837bd7ba5bcf968c8fc33e13e4397c51e0bef523c6f605a92bc0b204f526d1300790392,
  0xdd352d68fb0b883b38ed976c9d57d27d520089844b1ea0f2e78f37b93fc8f61e80ef71eb75188c9a73c799d6b8c51a27d92149063b79958c765be2d01370720245114882835bbf1904c71195eca7,
  0x4749ea49dc46b17670364190a671033c10e475d2ff17b85b82260e9e269c1cdb05a52860e20670286123c7a033c12808cc3ef60aa47cc924031ef8edc6fa0f8f1750ca8209ca25910f880c3f5c19,
  0x3b89d94d08644309144ca104e2265124074439a1ac8be04881d50da718f847496857b861b80b825acabc90b87b53d59d80e5e6ea264921c70823de19ef7e67531e8dec241edaf2171637c96f2908,
  0x5bfac914a29cf4dda6711c684c4211efcb9c5822510f5069e34b1734189ec6f4d791332992aa2c4ef9ce0c024c725b91a45ec2f0dca6272e7f4bca464daa45506a71133355d4a52516a2f109083e,
  0x1f70e6c6d3bf3a4151de65120d8ea4702376dfc659314147c9c24caa1b8f9e78b38e190cc344f025492688e84611ef0f707b43971bf89a84721d2e4971df8cf898999479dbb8cfe644aec9714b83,
  0x64a29093aa8d14582284e9472432698c4c16515281928c8fa3e612388c83ba1d40d786bb8b3740a54c84e3951c77bb3cd1e0ede66312cb93d89c64d9a0c0ef87703af1ce8e4a64b292940896a491,
  0x127871f92dc3fde5ef16bb52168573e05eeef50722b751b48cc46613145752b6f596aca93f69f4470233917a8a83c31d30cba64a2c613bc99e49922e89c84da2310f36e7a6733277bf3dade88f2b,
  0x41c1e54ee47263701980ca662530a97b48ce4562268fc071e257]
def ag:ℕ:=0x7cde0f9bc1f3783e6f07cde0f9bc1f3783e6f07cde4f9bc1f3783e6f07cde0f9bc1f3783e6f07cde0f9bc0
def an:List (ℕ × Bool):=[(192,true)]
def bc:List ab:=bf ag an
def al:List ab:=
  ac ag 5 0x73300213e3998011451f8fa77399807c20e28fa773a1cad67e399807c3123d188a3e9dce86b3f1cce5601f0e5
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cu (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bc):P al:=by
  let s1:List ab:=ac ag 7 0xe6600427c733002277399807c08e28fc7d3b9ccc03e0c9147d28914887e3b9ccc03e14afa5828910fc77399808a3e10cfa5628910fc7739980b0451f087
  let c1:ℕ:=0x5176d97a84aed192e02cc1a1eec1a4817e485dd347ad741f753f32e3acdbca44fd7c44186acaeddc91a45281d812096e54761b768e51b4513b1d34fe15459f44bfdb7c2f9ae9afb1bafd6464ca15dc778d1051a5be53a52a94866f4105403f971d8bb332852f18014666d9ad77b4463604e13cd9c9aec84d0ccc92a2ca88ed944ed049a29066f9ab0259066e1acf00cb0dc410c60cdd68aede8031dc1728fe066551181934b868d261a11dcd26353626963ae970f4893dd74b8122aa968bd4199e490386d31f38b6aadcdf99a4128e1b73cf32d00372738962a6186d07434d7e997392bc9cccd5e120579eff3bc76c4c6e8b3ed2fad387abfc3535fce7ff0d1b63a31db55b1cae902f5e2135d2f4cfbb2807697b0e996f4f9960af8cbccd973eef9d5eb61e64128e1a1c8f7642165332a3530500e29bee19f86d32f0f3d69f2e1d834963af173348251a6c3589fdd599680186d7cc8c23d15ccb717ea33fd74be82888accb4d785c3491c2c0da6a0e7410798900a757849c25955561b6837a1a2bb889b6aaa5cd00858fa8ba633156689b8725edb6d702a58c40b2bb3aaa80199ade01a035e443676d14b6268c2891f2f86ee487b0a9d57141dcad14ecb4777ad3e7652f24e395e37bdf3a16883b2e02746ca1420bd98bb27b3ea21c32c7a1222c2a14341ccb288845cbc289e85aa47bbfc6f7be745d1076db548f9b10434369d4ad14ec2c10483cd5b6148cd2d9ab10596811993b40eea0abcb400a532e3993b4020b8084ed02717ef312356701420bd2c83493d4e633a890515a29d94010f0d774e04829dd10765c4a0cd76804081db4d1a2e49431366aa80a4a93a9c5ee68ca7940399693b6c2bd2f29b13404d077891e9e1f7
  have e1:ae ad 7 8 8 512 c1 bc=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x39980109f1ccc008a28ee73300f821bb9d0c251451ccc03e108ee6b30944868a3a1ccc03e14b3a7735984a28a3a1ccc0431f0a66b34984a29d451e4e87339580a6431f08a
  let c2:ℕ:=0xeef9ac76f072eae96a3990001124d70ad6b695249cff852d4fe0bdabb062abc15f02b5d18626df2416be1b59c78e8830822615e6d97cb641bffc5068bab4d6943cd0cf25b55e4e25c48033d6418040e6e99c2d226e33d3d6f45e114ec933674ee9aced9b2231af6246e88c93a744ebf5de615a348a13aec2162b9aa4d8dcebe0a6efb5735f99c6947d75a9084e41bf1b83806c48dd11b17e14175e0a26d420df852737e0c4fcc27c43b1d217e83b9dac60f5adb4e7752ac489ce5038347189e3549f3b55a671d2b5982be082ccfee02a3044a124bcd5b111f80852166bcabb836817c85681b37356c447e341ca6f7c906e0b5eef32bb79a705efeef6983603498f322e89115d6a12eb4ff080626cc51cd3677ecd8cbae6dab52b7443701b3d04347c1cb6cd6f0df2127e31be719d75e9df35ac62baf81b32f1a1f062289f12ee3586145eedf23ad7f1001baf115f0ed1f91d3a3aeb5d563826f7d360ae77b8d425d098445d5e907b7ccf5368bebdb081a120a0b7249e0f220f89e88bf14e8eb0836330f82745979797370ed625dce65963d3daf69d12a45f1b00f345e91150f87cff5659d3926cf4f2ef227f227a1fc6ee7c7127a13f1accfde9efc16a768fecfc16a01988ebe32f844399677ac12a6605dd0debc111481e87d434e8a6ab6ce80f98d95df55a354268fba86ad79e8b86a907cbd597e686091f240ec66af3bab4b89ea8a4d03b2f1403a2a94da59e49afcdd06cd5af6eb8269daa4ead2c22e17649578d9a93215e3a1e5ae8bdd6a8d2f85f2403459f8c73abfb924f211fe5c003827680b225b9645d0368aa929f3b7ab024e2f087491edfa4feead6e38970c378e4d4f826fec3882f280f88018012997a02abb98efb85595f5e1a5e0ddeda92caff605b007e
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 11 0x73300213e3998011451f8fa77399807c20e28fa773a1f8e6601f0849947a28fa772c1f8e873300f862cca28fa772c1251e7e3a1ccc03e18d4599451f4b08f3f1d0e660248f853cca28fa581428b1e7e3a1ccc0491f0a8994520afa585163cfc7439980923e140a999451f4c8582b28b1e82bf1d0e660248f85032a65147d32161458f415f8e87330158923e140ab
  let c3:ℕ:=0xcc6e16970290bc306e5e4ef6266fe628246e7bbfd0a0a838154cd75e8b016f8a5ae42d3a16b2dfe239aff48974496cd0448de9ad1ab390c8454492079978f6acd81a418902d17c06798f227f480598a5af02e25dc4f921561456211e7b8cc9ac37bf3b501c44428dbb11588553c1575b1f8461c69a061daf88c057c6cec0b790908a15be08c321452f8eade91f96588b2c85b4a661a0e660c3b04d56628cd12ebb6bee6242ef240de36103ed4040bab32de0309b7b7785cfb57518b6a2d32357fbec0b5aef142fd054b5dd1e32f280fd36a2c5b2a6f8ee76b37640d92bc5ec1b82d02b0a6a7d92fa8addb834e0b80371b04a2d971f32a6912fd0f0505731464095ddf8bb5aa20a6946f265756828bb5a02ccd7c4aeef45543c0d10a47d37c6a297500d33e485700375ab03df69d226d8a0b09f244a111a3fe362656cdecba121173d0b7dac6069ec2ea021559a40f1836c20d05e7b842090a6946c8817566512ecf06d0fd835e4c672749a352ef3a658e2db2c38f07d9b5e7bff28df454714b5ec18a238a17f2739ec7bdffbcf79403973a676dc148f147f6c7d760ce238f69cb128077247e4e77c6e91ca065ce12c9e5a3cebeb907072760ccd83481bb6e34fcce59b8623af5f15ff8f7bd4970cf3d173d6769668f9d8e5d9fb257a9dba4007030818354cff9d666b70690bcea99f8e26b30c4aecfc710b2e6409d367c0d4d6555048f921642db73a91df92b2a24ee33452d8b0bd834d8b120ced4cd97212c85c7370619ac20e010d89b4120a734e952101a04ea4e9a95f2fca4a18b4b257188809053bbe6850915a295ebb5032751563bf37b7337203014a40924b166bbb62918ad2ed8ebe050c48022e4c25760d312c482be0f9121c3657141dd924936366404be02b412b45048f9
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x10d90ab0f3b8517b6326e3ee768e285ea2a64c688587280e01505a22a88fba0568e3ef2186abb753f649fa2811c2ed060cd4a6017482b214511951485b686f730515c14c9f63f5360af80042d2988af6fb009154477069c7ded053b06885ce529b267a7924ad336ec6c12ce4da0051da992b1dc0734f990a5a79053b2c9de31dec58fdb8903c0c64e3121707eed99019890002deffc6d79ef7612b4c85664d348018005a691fe211f8ded93a9ac8594740d1acde0f98d76069161e151d5a5698b699879be5211c544f5c0b945680f11122cea4c4d07642739c1735a468bca0525b63729382ebc46b29a1a37c63b74222690acbccb67e9acf189b515ed7872c8baecf8e9ba978630ef1280d0c68f7fd9e1f9bf6edb2024f0e434d6e1e7e57d902e570d5af29ed9a32f40a01e0d62695226f293a7afedda60d5a34180666a84f79ec5be7dd1c547090ea4d9a13c0c49123ed170adf0c1b4366768fc0e6afdc2bcbefdf1ee3b03f591f7c7c6f3dfed38d73fd157c61f0c10f7e93de71e6fc89f389f7e233de7b370595712721d925ba99b946fb02c5cee233de7625a5b325bb977707686ce0af9ee8e104a2ededa2c8a393c513d457e194f6e1f7b72139bc1e51bef8a2e23625d628c32183f459b4831dfbe28b88e2118533f663c6404cf6fec0a0fdff1f649383f70f5c07391214e61d7d6c1cf2729c7dd11c85f5da0dce5e52236227b0d22fa05998834ab2d034aab76d26ca06bda7489acaec90e7222890d33d0f9652acdddb2691276d89bdb29576cd4894856508934899652b39864024138bdc1656c346a67edeccd52a7596c09e3ba4556562673ff4980e25029070885b1f31190ae01bfeead69ecc1681a469bdff8c3973390aa0712e4110d183f7db57d9551539ff1e
  have e4:ae ad 7 8 8 512 c4 s3=al:=by decide +kernel
  have h4:P al:=aa P af e4 h3
  exact h4
def ak:List ab:=
  ac ag 7 0x3998010ab1107c733006244218f874733015841b597088431f1ccc0561d0a45c22910863e1d9ccd6602b0e862ae11488431f0b4e66b30980ac3b1d0c75c218f8e66b30980ac51200ec742d1386b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ct (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P al):P ak:=by
  let s1:List ab:=ac ag 8 0x7330021441f1ccc0109f4c25c1f1ccc044107047d308f8e6602e110423e984a68239980b8440cafa6124a08e6602e14c88199f4c21e411ccc05c299248819df5047330170a649220e84e1e0382b
  let c1:ℕ:=0x13934e50fdb100266d2b581b086a7c3fb609f34e672e42f51643189939cb8781836819d38195c9412b7032b924c6712e7ecd0730034836654912598bcb020c1f93a6bd802184858c4f34b166cb20d119a6802304b6d5b07380889f89078113259387c865ab6c01def34ae68308137490b01db8779ed551dfad8ccad891b12bb7546c432e101b35f22d3072f7acdd7d46d648fd963072cdb6c705ef9d35e295db8375328ec788e9f765cd81e92e5bec6bdb5373d35f9296a9b43642d497b6a2c70e930eff62e71cd1ea8b3377b4ca9806895e3d1acb17c724154b402c0b995ccb098614bc0587b5ee24f2053a1e99fb337628c4d9787b918319688a67f78b1e7983a6bc624d03d3776cdd2229a01b41d52f03c606ed871c69fc18918b9d7835cacb2059ab38a9852f7c17bef236ad75aa6a92defea574cda01edbbe896c27af308095d732642386b2a0eaa3fa98d8885003a2140c49636d70b0260302a00e0e4c7169ed62910786db76c3698b340d99b9254932da3d884a31308f09030c5b4d9696426cddd9441b1636cbc200c48609cdc2e3397444107ece2a6020e2c0db3b36ba58796f0b39684d9bbce88362c6d8401893b5ef3ebc23def3ddf736e4cb949ba638cedadb12692cb0b95c6bd0a79374472c15b67eab456d9ca9987c365d73467cce2f94ecb1f6af1a2eba2389ae6727389a3efc10b886e068d1d9c71535d9a3147404ebab482842f615b4cc707dabe48a321642a4015e4639cda1cffe236502e08aaca9550e7346dd8c73f126afd495d4cdee73cf79ecd363b6c4c9b4ccfcd00173b1a7408c90b10ac28ad421dd9405c2842a5193f3541dcd9b3120fdff1fe2da851a348c598ed1e136f9ef390b3468ece38a97cebb
  have e1:ae ad 7 8 8 512 c1 al=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0xe660042ac441f1ccc018910863e39980ac18dac883e39980ac430c8883e399acc05621845
  let c2:ℕ:=0x112b30e1f2196e5ded57e629ebb2e3265d188050b4858a6d12bde59d6877e20e838c68e8f7d11a0d088402a104a42e797d99da38b473f1758000726ef6304aec1d8640528fef3865f8e561b9630b405c3d766eb6dbc2583bb775e52800db87d41644c6f24461c9d9d40dcdd32742b137cabbadd0dbd88832a8322220d7012cb106e9211020f3f3fa3888af280fb192c69a78ce02107b178d9748799a3116885e765b08965c78c4989192f29b317943dc8a15b1c8cfef2a9219a8fc918ef5bb6c73ceea1c625664c598a0112ba437d7718806a173ca2848682c4acba312e3267828c542c1086a12b514d91563b7988e5c85b186196543bcc928273776c183835095d13738e8ce9da954202e6165d41025774af234ca1e96d6cd04350959eb704abfbf8814b3b0704dc375f382d427a811eb673f004921588530dfdd79c7579bdb83faba50ad10b44551255f102914f4ec75071c895e509ea50398ed7a8890b18985c0004c8f816c174dc8f8a66a4b2bf1c9e6acb9d869ad2239aacbe0869ab2a4bbc069ad66a297408f7fe34c05a426b30b28a3b17120c3aebfa3e747af85bf8e398766b7e3ff285405399507eb0485e495fb78ef4b3897285adae0007294e8ccaa0daed8edf87285216311cb90b63583a2a13b12d1165eb5991b6a1540476acc77a93468ecf7ce809642f26950f73dd7692e3f807e77219952c4cd42aa22ba024bcd42083001a8dab3178679334c51c90b06b90b63302253abce41fbf0595f9c77e150b3bb15adbbbb4d0ae86aee73ff1284118179f36b6d3c8ad287ec212dd0a24d26ba5bd6696c0bcee83e886d56943f6f92fa09ab5e71da3e7d6756bd70ad30032e3f2f3b06025673a49ddb66506115b5
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0xe660042ac441f1ccc018910863e39980ac18dd0d6441f1ccc056218846b2993892441f1d0e6602b10c62b59389244200f8e87330158a64318cd64e24914883e3a1ccc0562990c8031e30d6491f2891e7e3a1ccc0562993a8a432008c
  let c3:ℕ:=0x3e8a5e2a9d0f65cc2908a1e0f0c00752033e50d48481d46a6c053a11c5016b745378d2aa1bde145c618e1b212bc1a3057a8522ae5a7101817021ccc2482eb11521621620e639c6162c92503e5ddb7688dd09bb16990e6d3f075e4ed4247eefccbbf034f91ee2a088c935215506de405ee99bfd786b2fc9c8a7d8a8880b9017ba3c6d2cd5af2cca92ba387a33f983629d247eefccbb19a8a4ecfa9125cd4edaa580d999974abf202fb6b530ac6163b206edacc83121a14b5e54b69bf3fe891f2facf31c8e16bc17b7b7c2e639588b3ea5b97478f8df0674aebafefb3662c523f7974c278d9b66709ed4bb2f2a44868d2d90004939d2a9ebe1d5bb7b1bdf4f771e1acbff5987c255a5e19fbdf925626883e3eae06b06e3d45dd699fbdf9a273cc6be953d23639f329c907f126f464bb2cea793744c3a9d1d4715c6b0427216595f01600ee8e313a29aea24322a572eeb2bf0acf1d8a91cf24b834b109d324fc981b925987fc9b8443f1ec97a1cf51ce6a2ee375f6adf5b03ad48d7d658d9b0aa236ae8f9f89767f710177ce5d9c53530448f90b71878f49e8b4f1b080aba89f2bc6458a7aa5d4904f42a2a9831849bc5cd8c9e159ea62c18fefa5ccb129167a6a48d2e22705cd7fbb1400b66602c5a6730c932e7d482c5494a150523ee7bca73e3dccb5257b35155264aecb157712d405a6b1878828017b7c8b280e314c0f3b8be27a7d1e7bdfee8bbd4a2aa4f1545495ed75ef8805a257ad4fa0b0f5657cbd501cdc5352c7a0469ae8055281c52608e5167df0564aa2bdafdd8f6fb77aea917bd4c4a26a2b10cbaa9d4aec4d1f750c235a8bb9537478ac9f52bbe84c18c0242660eb089853c4268fbf175d0f1462cafaeba6845a738f57aefafe3318dc4f567ef496819f7ef1156325d28661e
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x1f6f2254b4e41c60749eae8a8bd08fbfeacb787e58cdea586ef629130a841e2f3203094292c3d6e0399c2519ee32bd2ace165ea6ef624090783c0941a858c417925591f062de285281d0b0a25ec9862a5a2e58ee80cf90953df8a816508189e57cf8cd438103719d693577503c92e62a33681952f96475d90a40fe3661f3444095cb30a2fcec4ade218b6eb149f29974d71ec11b9b14622b357e9b236199824acb851225f79b5485f37a9257c9ce6cc0217834b2e9aca65c11a6bc8ce276f73ae5d50823447b5c37b90a40fe3661fee44095cb310871e0db746bcd2b8ca4b2bb4c9d65478fd296a8c88a3bba0f74b05909f5a941bd5a82a8238164aa455103a9ec9ef7e2a60661ffce250e7601fbae0380b3001194cb99cfea1407c53b67b8d07d227c7997a51c89e8ecbd2eee7a8fd5ea969acb279b4cad14923f5f523545de9d123e42d884b3bc4828e965ef5156b4f15f3b37cd4340805e1ba9612b2c7aeba74d07992b13443a19d54b35a5f77e4c3a167668568a5ab4e9fb4add4fa8a61d46d9e6edf4e9fbbd6699b576745636befcf8222814045363275164a29beb2fff4a45d1a9648d39ff0464a0f738e7b1e2cba3753fd4a53e616699bda8c216d5f345b1a3934db751517f5a6b2c4531f157e4494e51dc6b7d71c1fba8a4fb331d6fcb1183d0dcb916f442c72c4052408ea94bdcfd4e7812fffd561cc941de87855283cd448a0b26581cdf9a00a515b262894c728412d30a010b3110a041f0fd4ce3860f82479c5b1228b7ce62d9a5cd3dbb93716c61bf204f90f734e02cc1330f5b2f51c7115f9dc2b59515680092290de75eb602e1a9272449a564f316d004c3350bb2d3a1e25f044520509e97909691a90254225c2bf9b69d22425c79814eb222524cd9445dd3e50d1450224d1359c4e6019921
  have e4:ae ad 7 8 8 512 c4 s3=ak:=by decide +kernel
  have h4:P ak:=aa P af e4 h3
  exact h4
def ai:List ab:=
  ac ag 7 0x1ccc260082f173309802146208fa733c584c020e08fb7d39a30f1613008499411f4f273461f6f878b098053411e4e6454ca30fb7c3c584c021e08f2734ca3d187dbe1e2c26022869
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cs (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ak):P ai:=by
  let s1:List ab:=ac ag 6 0xe660042ac441f1ccc018a28a64e24910863e1d1ccc056207144e2491086401f0e8e6602b14c8245184b84e24910863e1d1ccc0562990092ba1849244218f87474b9980b85629944803111cea
  let c1:ℕ:=0x8956740b9a45655039da57a7eaacd0564b5120a526a14510449a2a02b2c8c00773377d5317e5399cd9e4b431f832f509b6a83b587b99bb040ca45ca5dbeb53f90f509b74c651160ccd240c39222081fe6d02a0ef30b5eab0fe562ecde161823475131853e52c029bad0503c6eb47aab4e7060399aaa69c09e947c9e2f5ac867d8deb96f38d115f7884f07b4656d557a754480aa6a67a0681d7297242b2b7caa03bb0b917349e4780a8c18bbd7cbb194699b2599662387c865c02a06509bc56682b3c8c4140912b807c8e43c8d90930ab2eede24f88054b928a74551188df56d9a396f3a1109ad442b284449436b4eac3aa759104482ba084b41c6885c8d12783913115868a237439100a8065bce34621b18839189677b35f26391f49b7cb190acab0a59eeac20eaa151466b6550029ce72f24c3bcbc3ca90000b1eb1e9962db6899c2cbd47a5da4372a2c2141d6575d951670280e75662f9c1c5a656817a9030547272f51eaa3c1e4dd842099425b960bdd71c2166e5bf63d4c6570b4334481d30994b04d87bb6ba402a2434bf790a033b3e0972da130a56140d44c63d1156e892cb2ab662a13e27669e0f64341cdb5ab7d4c6319dc6741fbd92b28021a8c89fa0acbda27d5181cc78a08220bd8a758cc845951603b6ada63b60ccba058ee6862fdb60f8bc8ad0c074ba9c8d0fa2afd74833e6185fe2ad4f900b2bc7ef82cf4e24b237545d426d92c358a8bba737684be2b6b4e9113ee33da31516f5926330745d09634818e24f967399596202a03a2ce412ecb384d0a0869cd01801c3e4b8f72dd45a83b96f02ec91e7a8730a6c8b57b700fca20f5564033d187b7ccfed69cca59a00ecb39b6b4fc5
  have e1:ae ad 7 8 8 512 c1 ak=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x1ccc0085d0b856220f8e660144b856220f876743998051ae1589c441f1d0e6601d8a45cae16aac441f21f0b7cba1cce56fb015aa64e1d8cc
  let c2:ℕ:=0x2e27c538e579f19512bff9999b37250de1b3d111bffe6cc6be41ca20ce25d1d503a6791d3226622840faf6bf23b3dbc48d4bc2c5a282d1d2b450f190e928451e29162f12be9d1539de2083318b1335043df3a4b9ae316c6e2285f6467927f16a98a10fd24d157ec24d1639874b5f0795c7eb4678912904aa0e0e4756a689bd51da15fb79f35c2a4083eb625404c523e8ea247cda4eb42e6bb49c4bfdbbd6925261ea4a010e25f69b00fcb7475e84e9181940e5728b615677dba44c8037a042e99a94f943b0b02e4cd1f3b44a4e4ae6c72e96264d44df4d9ddba1d2f2291811667ae874b5070042f65d2296f725ca01089fe3498526a10894da7059caf05faca3fe24898bbe3cc9416afc2414b4ca9b15fd942c689fdd056a26264d0762cf2111e23a6acfee0c7d39dd492d8b34441de830b300844ff141a260c3bb26fe35312c0948c4637fde6ba7e856a539ddd0395c8fdef592e96d17eb87a10e622d0afdc8ce3eb2342c1afac10ab92e85055f932920a6d873a15a93cea7dcce582936d17e847f1f91d9ec35a90eaa5082c09e57a75e60eb2aa8a783b22f8544254dea6c38a0c8bfb0952fce115a7dce3074a1fb18621f6d1b8781000d1648935f982e1c2160c1f70ae12ae4bab8b7792e8f1e8be752c41df26c296c1518604c002bc776781027541a74f6189f68dc320d69f72e4980687557f2808214fbb6e86453849e0fc8c074d30020d7b77ba7d722b0611e2030bc0145a2e1458ee1ca1397a84bc0b420b9280e02b09d2d09dc303341488a2caf84fed81353e112181094037991b56e1265ab77287753cf5881b6b01193d5b338398c4444bc8a13d342a5244602213811761a5054708cbe5a89e3917d484ff3a166361
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0xe6613004178b9984c010a08e678b098021b99110478b0980224c9ccd6823c584c0440cae6451d8d90478b5984c04418887
  let c3:ℕ:=0x92f62c907a58ccdb94600eb0749953124bb7eba00b020c1309670641d5220fb360cd180f02734fa106a934a54bccd74d643016b801ba01e3a55852d22800e24744d72933893e59196542d6074bcbc9539790fb106bd40412a910f16032fa32d7990c2729418387cb1859a9256786761c0a90b0d250817b2aa84e3599f1075d2f3506a524ace06b95824553424c8335d481d63ec5c9747e194a9004aeafde4385a0312cc748b6c6eece8a865d06854a2650ba310892159798f55c1d5fbc958e1f2d012726c4cb54f6e9f20c7e159e3df45d4a98003a4dcfe63d74d16f2561a154398b3f151d24682c8fed373ae1cf319437c7ac42e3e460967319339c736c39f2617022c1ece32272a900731ebe7a2fba0aac41da027b883847a45e9b86dfa8f5d288fdf7d3ab746680fca546d22b4df23e11000a60db2832f06efeda9a263ae9e637e0646dd95a9ec5fa4a71d12069420c9eacaf8b13363b7881afa481b90b633bb6a649e43d7656a7725d0001f83daa044ee4c34a9006d3aef4dd1ecd684e4385a0328c3a687e222a17bc4150cac91c8cff40d8ddd9d150cba0b228ef73a03eb87a1d46470ae9068c6854a267941ca27960e84530e2ba7a2fe27e2d741f21d5f0b5c87ea4f258989418582a6785588a88fd68f94b555eb0454ca1b3881d7f3c9111c3a64551123e4e921936d17eeb4c075123aeb4892e34984e7f999813a5894698753e273ac83067ef3a58042d531f8f12a5a08e922116853d9f7a24dc4fa4f1efa84182cfc3c1cf1128c442e80c0255a539b81c47908a2cfdc4e5acbeac8fb193ac2a200b83a883196b0fd3094752cb04f8874911ae65da3
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2b1e4d601334f38cf926218a27b8b5268028d6228ff26dd9c727aeb36587bc141d10a7376d9b88e8945bad079eefc2e7c9b1e7dc28ff26e218a279f47f273930d0f3243278a1738ecf4f7cd9f7ed99e9ed1de1f4389ff89f7d16b27032551faf738fbc1f7cca29c49cd0d7ad0e89d783bbe766c853b3d3db0e5104b1559e9ea879f1e7f227f2ae2ec78605b03254388f9824e6972c6b617ff946fce2686184099c800c852d902a80c55402a4cf0b45f7ddc750c4d9bb6f40df42388e6024e6b4a1af7a309ab5c91c67af3aa716c1d8eeb805e9602e1fa5cdfbb2d00cc532892340e55b7b1228071240d4889f3a214acad91db2c55ed6c48c52ae971f9c5e405c11b5862fd5294eb49d9a04350e1649198e56f4f8b5a9b149f32e42599b6a8a6013c28ff2a691c9cfec704c768eb7eb7eb26f9d3e2d6a6aa053a338cd7b8db5ab2f6c3d7a7cce7bc65e005c824c095da85ee7c18b5083517505f3d0a218983c8d501ad56415a81bb13fce310627cd6ce217bc53944eba0630eb6280f230d62687b6ad86f4b5c5309bdb0d8935db59b1399508a92aa1236c4027809786910b0b58d17c22d0bd5aaaf476cd68a8efe2aa02d94d1101b10ac4ccf3b21a8aa342cf81d2c6c5e6968571db8c9320c4c9d8fdedc34d4f924006559d9474ab00092c77ab686d8bd269a9f9e950307156423ab0749d2c5a9c2baab5ae41ab3b360048b255f95cce5d26723e40f018a1d005602419a57a2b4313780a048f4f4aa445404d0ec20155f681339b478a13b190a66d40b8580380dda063e3f08545499f42198c0e93a58139a7d0835652a5396c141a815d633886ba1bb666f58526ae7e78273766af280f3e4c31566af280fa1748db18526bf86075719318cc15c742460
  have e4:ae ad 7 8 8 512 c4 s3=ai:=by decide +kernel
  have h4:P ai:=aa P af e4 h3
  exact h4
def ah:List ab:=
  ac ag 9 0x39984c0105e2e66fb098031411f4f278b99bec260146fa793c5ccd664411bec260188fa793c5ac888237d90c26014afa78b58e86c8237d90c260220a67d3c5ac742b11a08df6430980883618efa78b58ec7423411bec861301106c2b190fa78bb9ac863a0ea08df6932184c0441d8d8592b0c0ec
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ai):P ah:=by
  let s1:List ab:=ac ag 7 0x1ccc260082f173309802146208fa73349e2c260147278c45219047d39a62f1693098072c9e31047d3e1dce63fcc628f169309807441e4f18823e9f0e63f98e8b318a3c5dcd261300e884c9e31047d3e1cc7fa2cc628f17734984c03a18cea
  let c1:ℕ:=0x6eefe1b2408556da8579ba768cdc0bd69d5942fa856215e6ff1ca710a131aeab5df0f92e5ae53f07c699cf8c0faebfe2b4de71187f763ae196d618eb653987b78cbe115e680a3b3d8aac1cd72f096a4850bf19bc76cd1c86b04e114d1ad4ba0c75bd39716293f0ec41b6a76ff1bb5619f1407043532132334e79553795715a980aaac6b907db2b2339cb645f3a8c03795717133cbfff59f96cd5f2efab67dfa36cc34c82aa9ae296b5ea666bc1649173ff63c3950065ac3146c42e5922a1dc253966602a500700e224bbc6a52e3d756c4d81ba9605dc626b6cacebbc605df766d8d313faa5258fb1a752c040bb8a24ed4f919c49d4540067ed4b69faeaa5c7e18d9b1c741d13f0a975acdb377bdc2357c775284bb16848038061906409408006f0ae4958cdee3ff5c9d7348cc957868999334bb0a3fc02d777bd575201826c06681c456103545ef500088a4529cf2e4c1225f919de41f7da8a541c0cc4c95d26cb0f008cd61746c9a71279e70108bd00ec640845cf3265201879358c1c6eab8b52758053910bc2ec81a04bd732dc8d178d40233b8301a2fee1ea89c6f94eb8488e3d85e9ebc784359ce04365402a9ebc92500a9c59b319a4ced146952e47bfb711d9059a2ef7aaea7c402c4c95015b20819116c8d56cae46281265b926957590947197ff85a9a7fbee15048092e0402d00a024ada173d1d812c24c8f240326b19ecdcf381b69009cc9ba77e8cf77d633e113d39785021dc1f7d3bf462ec009a72e4d83ef1e16425a6bdc9bcf26ab37ca7717ccc513d49a07a5daacfe376ac30ebc7584d4047a89adbf46b7f1bb56189a4c3c1dbcff108d5f342716e061dd009c9b210f4e912a726f10797039644b405ae355c5b13256727ba59c51efe71b063b8d58b53926c4515d1
  have e1:ae ad 7 8 8 512 c1 ai=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x733098020bc5ccdf61300627d3c5ccdf613006378b99aca67d37d84c0211e2e66b169f4df613014c42bc5ccd657be9bec260298b4433e5e2e66b321f4df613015ea62d14ef978ba5cce56b3e9bec86130172af53168c9
  let c2:ℕ:=0x62dfe0eba8bbe2edc3f59a5f9bafa4611c1cd2c117befb198a2c8f2f31e22dbf3cc52c671de0fdcbc2c4b8b369c36aeeaaf887ab401647c02c95972a71c082d037e7653412e718c764c5dc032719e8134061c14bd062e550d43849c281b4033c062c1910035001b3d68b0f66006b684536a096101fbf4480a03bba89a5d0acde549de282d6ab742101b5a9c56da14261087631c183430ac02376b4ccb8ed62b3c21c181344019d96095b3902c8191ada6ab1b0071bb527caa1b388d35205c1054501d24c4394d414e5a54d6b69812f39eb195f962ce7e4eced4ca9db3b77cef2bb07d91e6110ee11036056065958e5538bca852800c8632a560e5267918b91cd759eef8a478a3ffc36068ad3d735c3fca75e49b06f8f77257cd3308f1c78749a0dba2b1e6e79fbadd6b6e03a5f6ef85be78614bea5b6a7ace7b1f7d215f9ce9db6a62f1e7ae2023a1f1cca189638e97963b9c7fe7bde4cf45805c18c9c4d0cb250415a5386cd8a1d52d0bad8157e20150306348738f52eb6eb9b701e63155846b0963286ce2b34a893ac9eb9bd234607742e24b2b504561016eb04612009a20f48367a80886138046b05af6a1b388ce6f99b9a3c1e24dbad6dc3783d31dc30589046165df8ae62d5413660d258437c35525a63ae6e3824d4ad5eb1cd56577d892a2cab8c314493251d91c3fc40a34c49de7f646782626f37b7aeb7b74d52387b96a58dff4c6f88ec1350492465524eaf7a8906ea63ec4d9eb09425a3b7c4966afc1db46a4b2387e0604700da8496498f9a0b891dc6ff8304a05d2eedfb52584a30b119bbbeccce8423e892a900daecd8b6a5246bd9cd8d8038ed41ddf3b370dce3076ecd314e6ed3b700f08b230c870209d9f4eee71cfd342dff3b480313810
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0xe6613004178b99bec2600c4fa793c5ccdf61300838c411f4f1733c9bec260149047d3c5cc9c8c3c9bec26014b1e823e9e2e68c3c9bec260270a6823e9e2e643190ad1e8c3c9bec260270e77d3c50c7c8f461e4df61301389a401588a
  let c3:ℕ:=0x827e73504e8bc68459735a4d3734910e1d8d09a3cf4e9083223f839b42936a97733fdc08d28551036e964b3110ee1e2866aa3cf2736e7240444ca7583f66fd0a668419b6e1d9f400ee156e1da60026c1b930c2653958682582d15b9c44bdf7032814ae6b387a4995f01ef7f7294b851548e932e2ff330744b5b30aa7db1789decd8254cc0f7bd60bd85a8eac5f3f42ae894bec69a9d0732c98c93452847e1ca029b14b35a29b5f14a1e8b36476c6a20188b342382ac77d5d5b4367151fda1804d0b419a594f5d18858eed05846af58d02ca114ba4341a87134739e7cdc5b9b3fc02a779b88b6f8fb38a986f244d53ac345619ab67654e90b3aed06e559b741859952b3c57adb928de17740b4ba8da31c47b47a886b646a7365c8d7ac052402566dd06bd76eb936ad2627d1ac672ddb8accf695e26e4a9b75799ab9e2a521d2b280d74859121daf454fb05f9e4ba3db55c6c1f659abcf55f159623ec018632863a1fbbbe657e3b5e27de258f2493b3b39fb53ce612f5a192a748bfbba83aa0b8a218ea5b465042375316f8cdeb0775fa6101446c9076bd72820ccd3ccd3fb7a24fe32db7714caffe9892ccda8fbf951ae2b150370a651b9f2a35c1232ce35740a6dabc2e1ff2cd1e7ca1f1ffae27803fb6f6ff5d548c1f557496651c89fbbbe2c983281024da32c476fc497274d1aba224b5b6a6a76ef4580b1e65d1e24b731f6daf1e7b12b914c0bfd639e8bb76bd0ca432737ce7f0e3591b06445fa340371ff4c0b74583ad809519cc42680541d14d713c45e5604106aa696b717e9d3373125c1897a6f0c1534c50c7907aae90dbd376e2a9bf4da119cc510d8e2e383f53f41588036f122977b55c662e4f552470625f15c4fd27378d4a88c1e3205963a5b3
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xf1421bdf6dc9767618029224b1637cd5899e8f5cd9283b4af8988e1cc58b43c41b67b317eafab90692c8e1f4a20016ea3d7a2631626dc912f1ed987c014d649360e52b711f19cb1170a1864e697e6cfc4952401a94001b2af2527ac2097d222c6068575b85b6df83d08829dd63b9d796ae19b74aa0cb91420701bb41920e0cd054e57142208170a4ad7491fa94c970002d123065035f36e9927273bd2db9c8f9c53b01531e397b38a7a4c79b595c9703fb66afee68e1ec4ea92f7b92f08a0557a20cf00aba2ab1006b24caf832a6daeb858159c69ec193745794bdd2af2cdab8fc96d50f142fb352ab82009b5f064d7b326d8200b16fba25926a5268fecfa600080122716bd17f28f5c83d5d83a7057d55622c019af549329c9c12101697b3e0c6ebc7079b5bf031b8a6118350ecb02263223ebcc7e01dbbe57b959b276c39315b5be7a8bab328e65a88053be4607de14761d96b1e8725052ca8ed885700a76db5267e67918f07a89da2192d926abad07c0073f21152d9b78a993e3812ac1055800cd16ea10acd4a062b6a76f7524600a02199eb912e62860cafde11dafe3539389e6b59c46ebcb3189f6d98edfdbb0c45da4619087a779e185cf341fe55b9a993e53e5760c227b357fb2d4eddf1a110b9ec48f38770967713a1e84de60a344c5887aead2328097014f26c80a4c76b443b8019c8d218a836e6cae358315130867234b2f4ec294cbd49df54513360d4a1098dfe10bcc5826fb8d0c082f405e16f8996d9c795b48684d10c2b25c71d6e094323d71e471d994384d02103b779e44ab81247b8119b3010cd88dcc563279a6488142702445e46a0372efafa54609bd43d980cf0d1272c78fdc8fd18fc4d10786151cce7cad713651a090279e76c52b
  have e4:ae ad 7 8 8 512 c4 s3=ah:=by decide +kernel
  have h4:P ah:=aa P af e4 h3
  exact h4
def am:List ab:=
  ac ag 7 0x39984c0105e2ee7337d84c0209e2e66fad4ecee61300a37337d14883b1d0d8ee613016a86395ccdf4ca2910763a3b984c05aa18d873399beaf45220fe763a435dcc2602e56a99431d4da6c42dccdf45220fe763a435dcc2602e570b557a650c75369b0ed
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cq (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ah):P am:=by
  let s1:List ab:=ac ag 5 0x733098020bc5ccdf613006286411f4f8793c5ccdf61300e38f43208fa793c5dce67c37d84c0412651e8a43208fa732b245187c3b9bec2602c108
  let c1:ℕ:=0x2a0bb33dd25499c074c284e0ea02586d8a88da8ee2f4a1ea45ba9f9e65446c0ba82e1acc846e9d2ae29d0e8c28b5248b6416712214c6ff82b927641289065c56aa9356441940034917456425e658f7d7302182e0e9495e00282ee4e87c0751a828c2ba528952ac260423162ec95a8c02a23701b97ac05715b459c015037f66076f1204380ada24ae3dea8a7eb3a12813f3b0b04ed08ea74b16aa977b2479aa0598ce8737902e3eded974357b813c1a8b0580dc9320c6aba1183a2afb247bcab813d1283ed40b356d9cce4425d82fd76f85269bee8184203368e1e8cfe80a575021830544bc7fe13a5b398c4f8cbea211a639202eadb6b23b9d718ed7b6568250c61ade0cddab1431b16a9ab29801cde28bc0bd6154313b47a5c2748092a27c0a72148524148431b686b516cf50f6626a5078cd1833be16cf2aece114948eaa62844f25d1f9aca34d2da0cd5268063524604fab3cd2ce2acb960b60e0c0ea6160b73962e5e2dd6ca81d4318d683e765cc557340954f033409d338b80c1834aad2a8333cd8786abd723891daf40e05bb695d6f4086ac40c9527cc25d54533460eb905864b47abf54217b776cc87444a88d40d1d58f1f2172c9a1826cbcd2a04052a9e914719231afab68f55d0c16d6cc8445b5d8b99e5d1536a99f5b02075fc8ca81a04d2b62aa88d4c538326e6e93b5eb55325b76138002248d5ce5b94a90dac324b3d5b47aa19c2cfba6623f2c3b5e9ad31700e000892357b96f10524877e526d066a993c88a743a58d89478822cfb4c1b4677835c9930c9ad14900135539dc45ae201b92e86862826c50d99f681423982d356a5af6dd157c6c52b7126e1830c8f20df
  have e1:ae ad 7 8 8 512 c1 ah=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x39984c0105e2ee7337d84c0209e2e66f9d9dcc260106f17337d72ee61300ec423ede2e77337db6d57730980b93b1cafb72b7db71e7cbe1dcde6ab0980b9431d88b
  let c2:ℕ:=0x13421b8d38e47b1b98ebb54be3984e47e89438f6e4f4e775c7ade3218d526860dabad4743c9f1d917f05a1dfaf3db3ae260ca380b16b8f1bfd9250ea95f6b77f28f15ec3e37f0a6988f22ebc2b9bcff1a24e45d96a93236c7429f1a5a36e0ffc71aa480ca65a0a3a1ff2fa3ae18af556697e6cfc28895e950d5f0a223ad2037e516775b728ec24fc1ffcbb3777379f104c93147441e0610802f6eb38154c357db73c68bc49a5b222a990f9b5f86df855f9566f3ec82e4ca7a00b33c4dddfbc6013d22c4cfdf5f0f52dfa7913cc170627de3dbe3c9f54b39fd25fff294ee25dafb59ff5341d52af7b4711f698c663df0dca3fd67fd107fe56652f7f97fecca7971f8c978f359fff97e9304084b31846c4f263ba05881354fcb4c4f989056f3e216f29127753eaeec015ab9f66560f4ad0d47bf5d129717ad8f9717ad4f8f3415edbc566ff123cde7cdfbe6dbcabeebdd3f6dcfe66252041459176f198655aea5d12efafffa96eb3d07ea20fcab2e897e9bc44994b459f7c8fca505857b1ca34cecf50c9ccc2557ece33e61ea1ea002324f661b40c3f10da06225465ebf7154e959b6a8c29815cb32f76b92daf0defb1accd6ab195269f96d7d2b54d999fbbc1e9a7e70afbb1e9458e3510aef66c5e97b50ac00182baef68d4e5e6b0547e2831107f1b3f599d2a7ed0532b0f55d8b92dca3479d7c87db92b95e7ca8451187ff6f1e0379d76f7faf0fb00f79d7844bffc79554b1e75f903d4b71da92c8e04315113ccf2269fa3b98791e07f74bce1e9115b9826a8caf5fc508b0827b92e441eec58e8f90fdef3ca4140219fe0e24a275d5fe0c71803aabb46a6c2010e02b69f3e571908658f336eac20e5c95353f808d756bc0d249a3a2e363a9f109e2dfa46d442302c09542942708f47171146cb79e2e763bde62c7db895b91be286646982cdde9ac31c4bc8ef21d1431d5c0bd54146147bced22f9ae5120b11c2
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x1ccc260082f177399bec260104f17337cecee613008378b95beb95aac1dcd569b098076319e2e56fad53a9977355a6c2602c0ec63bc5cadf5fad53aee6ab4d84c058264ec643c5beb54ebb9aad3613017eb04c9d889
  let c3:ℕ:=0x1eda475d6348d8631a156cdbb7068f3f0b5f88fef8dcd7cb3da948d5e330efd7760095d446f32aedf0f27c7747be24ce15fa2f1c763ad0f7dedae8e4645d996a22ed8c9f2986c1655eccef7db9b9a262f58fd117759ac70dd11c8f0ac131771d4c9c5e77bfacc02417ee3ba98d509e17db934857297c5297b5059e72912788fe04d2d80bad65d8108b7aa0b05faedf4c7794ce9298d92dccc2f2aea0c685d43bf25a75165bbf474f483e8ac3de86e68d976948ebd6459e40c461f2ca64941c5a1c28e33dd599562bb711d5d1a9f6655497b2ed60bdd91aaf036c91c531fe755a30f91ba6428d5eaa997e1ecbb1aaf2378eed2b0de1ed9386c325cc58571bfe14c6b4db7a7ca38e47b25311d62cd223c87938cc7a1efd1efd762bd87f2e1b7cb7fd09c16d4e8d80bbe795f23eb5ff6f98d4c6345e885fcca19fcabb9e7c5614d294c6a58b224c723dc1d1b78691d56325eaf3e1e4f6087bfec88df5d0cca3ad68da30f80b1c8f636e6bffd78462bdb4ff99be9aeb618315fbfde62bb2068531e6a5cf394db2dcc308b21db27946fc5b7b0caa7dd315d9b246bf99f68c3e371e9cce8cc217994323cf1ba36391f6cb8d394b8658dbe9a855fb56beec94c7f99f68c3f0c1eb89e650c8f22ed2282fd3513086171c17b81308f213d4cbd65a155224e0a9b9aa5647d365c89203e37b7dd4f2e4a002e689cb6a87684bcb005728343fedb252dc01c150647863b9bb3c0110faf6e338b34a7948a61bc6fd97beee60f01035b246f0a184424718e8514b3cf26aa230e7066b827679c3631100ac393e150f905d5a00d24b40d6a6a932b24b59175dd17baca1c36fc2dfcd9f9bcf9bf78b2f8e5dd4b0a6375edeeb5ca4498fb80e43b8d759236e0ffe6882fd8e36481a6417fe644e6edc9e06ee0fca30a7c6d05f166189707eefbb05f946dc9e5bbe85df89bfc6e0ffe6c3e68bfa289106a5f1b1b7b9fffa9f373b278da0a3cdf1a4531ea
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xe83d79449426fab6dbaea10b529c5190d12d49d2a33a28862a388ac6e2cc74981cc2348cb7e215f23350dc859981896988cd3400a7cdb9ea104c7f8a670aec5be8eb53d0a8b98a408a9ddce89895048ec49ea1f539325a1a25bf39a711325ad5567984b58730c0fcbffcc90d61dc85d1cd39cdc7508da54bd9423b14489c111bccb4d05efcdbcb36c14d6902550f46b54ab3b5630c88d89cae8adb29425aefdf5581b1048288f55a188fcc9087112adad844e5016fb45326c859d2a76a5aea55f5abea00a920084436e3c6fe52c0136c84edb331c8fb8b36a254b0a282d11d9d0e5d86f57e64d8302b180423aa9a8ce2993105099cb96552c4a64b0212310ed9868ca5803a86f6edd10f1780ae560388d4924066445b3441616c6dca64db88e7bae9e6d8ced9f7b8dfa08cbd7f89a0d4125097b468bd1d8875214816faf8936e6f0f52b32bb2879963fc1334480a1185b804092ff6952244bff95bdbc2749e9ee223cf714232fffe9626a79144a14efafb63c64fa2185298c723dbddfbc4de262dfe8a6f7db354cb45c8b11d20b7fee329ee22e83c940531e4b721869571006f7a80b0ea9d27b87fb857963421e942ecf00532012685756f478e47027b18e8831451970a1dc518a17ba9577080a0381926677104650cda32ff44c1185204d0a523dd6f711ca16db7b8783d375084c8a1736c1bad9b5ac773a52bcb406ed2530086a23354748d8c9f8554734730ebc7ea5200a026472d35f0a61479e7b1ea4ffa44afede2e8f3f8f3d7382498379ed865332812b9eafe2255cf3ceb288057255c22e223f5dc39132492d5b69cdb1ad07a65fad4c348cfd41401018506fa4213bdf5b58dbca66d98ed658db6661507aeb1a355e857ca6ea1a53a3dfe4e272100
  have e4:ae ad 7 8 8 512 c4 s3=am:=by decide +kernel
  have h4:P am:=aa P af e4 h3
  exact h4
def as:List ab:=
  ac ag 5 0x733098020be9e2ee74399bec2601851e7d3c9e2ee7337dd0c2601c7047d3e1e4f177399bec88f3a184c049208fa78bb9d2e66fd1275278f3edd0c86130172ad53050ed
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dn (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P am):P as:=by
  let s1:List ab:=ac ag 8 0x733098020bc5dce66fb0980413c5ccdf5aa64ecee61300c378b99cadf69ad4ecee6130132723c5cadf6aad4ecee69b098099315e2e56fb6d6a7677355a6c260264c67dbc5bec35a9d9dcdb6ab4da4c2602fd6099329e2c35aa74ecfb7736daad36930980bf582994499369b0af
  let c1:ℕ:=0xb65ba14bd4dd7230edfcb34a6192365ecf88df4147211abf856394a9e0dc1a7deb852f46ac421a13fce63b0cf91e7d4c41fea646abe0ebe95fe32ac5059f0428c0ae605b1753172511bd67fd5d094dd9c29b757147fb8727aa8c9c2717f7b748e38dab1b0faaa16dc58048c872b99212a335a66c43297985a1e385f80e33e385cd85a1f8dd32949fb5aaa855059f66424109b2661f468e97944b8e366ef42419766e6a10906a6471ee3e3fce7245d1a4e2b5bbf2fbf8e74750d004babc94f5388261dbd3240c1e8010623048aa48bb2c4feead22c5e6ab0cdf5748dfe1c41277beb0912489a0eb1a66d370a3fadaac717d4c92468594ae8f5a8d1b792836ab661b5f1b0f9affc467686745f696abb2bf61ae99ee91c8105a67f5a1df925b8d578606b38e32c746197da41e8d42b89df0a3e38989feeb6f4ffd636e147c607cea0dd2bf2eebb2567fda9943aa4712041531fe2374cbd33376d87bfac7118af46441f72432cb6d9fa30df474f05df88bfd6c3d1a6f4f684a67ec1ba648dc26fb72aed9328e158530f5311d6608b31ad0d94a46c1b2f43135fdbd3e01437251aee9dfb7d445d54cd7a43d8d6b0f0bd6f73ff2bf5aab849f83ff08900746c94e03d7a624315f2466bd3ad535fce13c1f929d849f4a701e6b4de9e01a6f850c2360db13ce6945f5d016481a11b969d8e70af06c313d78053f61192623fa3a7aa2f63538e492ad6aa9687dcdfda1c20a8192f2424fbea700f06c9d9e71a87c99caf42294011adfaeca4a329a3a61c03dfa9d9f097980c2809aba8cb92749f1ad4281b9ca1ebab2892016e9b931ac45817e0a96bde0daf87b1c8e14c6b2a194b479a461b020ba5805a9f4e519e42ac04d125ee71dfb92aaa46c586512ead05ee6fac374b009ca337640d0ab1641e8a3be086aa417ad942732240ecc33b2a904f82cea930ae521c94b66775849fc4
  have e1:ae ad 7 8 8 512 c1 am=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 4 0xe6613004178bb9ccdf613008278b99beb54c9d87cee61b0980723c5ccdf5aa6510863b3b986c2600f905
  let c2:ℕ:=0xb8812dafae4b04b6b16384a14b1639134208d0f7e09b3325c0eca0b44e3a018cc1a95a266123f7c85f5856c47f36e158b2eca0d3f01b252c9546b16483f9edc3087259620862f6020dde3b67312deb650951c6c20bea8d80cfd06ba6a0c41517468127679927ab9296f5bbc6fad7332209787a8351794ba3c83261ae91ca4fe5592a8c6c9d9e64f035b04175054c4941df5c074ed1b94a320beed1587b3342a25a340985327fdb3e8cd0cd7c52d0f72b72de75915534683af7076cfe1a953e4ba6c6d7fbdaa5e138a7d0a3c70261eea3bdd04272552a7a41f4a5c867dd8c27e7245d0201eddb2a5d85a84a7ab65f075e01fcf88e1f886b27ac82e1ec41e922b97d09e8037092237be1ec6a8e9e907dd841d25d87bca36d850123bd4a9ebebe931d296bbc6f7e0ebc3d806e2cbbc6e06190dbbd1b9c7bf638cfb2cd72388d8e274455024e6eb2207a1efd72bb478e38c28f8db6c65c7e2c9012b90d1871415f10f571bcc23ff97842071a87030bc73476fde0bd4a9cb10b651eb2e573dfef30efb8ae6d6902cfff7be2f15edb0a6883e2f9e309fb4ff2dfbeb65eb95f08c297c1d7b2dfb778bd87a4b73575f19f75ccc888458e3a4ef3e37faae379fa6c60905736b48c1f123d71bd182d805738352a725795547699217bff9539dcf9b98dbcba6fd9183872beea28c438590a30a278e0fee05e1cae325f06f123d72be11826cc94f6f8b7065bfe5dbe8edf0a3ffac23bef15cdb1c4810566ef2e3f1046d81b361ec8f88b294d73f1640049135cdf11c7f95caf5c6ff176cc76fd75ff123f495f704a9538edfc8a38ed7a13329f04ac36488352f8ffceb1180615efb1c70184dfce6098656cbc3d7c7396e55483a2b9ad97ee7237f53fea663a51cb35e2365edba09a3c76808101c6c68d879deff1269b0cf31c723f898546821ac264c684304d24718d482b82189a218495c4b1a01fc00ba4b3aa68d8e360f39
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x733098020be9e2ee7337d84c0289e2ee7337dacfa61300a378bb9cee66fbe9acc260148f177399bed569ad5f4e973b6dacc2601cef177399bed569c11f4e973b6dacc2602d4c9
  let c3:ℕ:=0x87d237bf7c58840f079eb3d2351273ab74c5f2c26960285001a758e76b40d38bcf570081c526581d459f9d6a026c737d183a9008768d09ba64b4f54b8d397285b7d2c91e36e3f5f494c4d0385dec608c2b32496e2092d3b331d92a3382a4c7327945df7b3c99372e4ee64b06d0551792a83667f84009d9613920837109aff7edcefe037b6728794e4a5a0174de55ee5d1d3b727bcabbda5e1e20a83517cccb1e8c996535a8fc7b30f99b94c32f86ef6b33bfdf1299a58e8cfd2e68234b3bb763cbd537d2b69fb933c9747ac67ee34245db93d2976663b5541951777ad7177893e82ef07e001b893f62f1dff0025af4eb5d37fcc012f509ec64b4e2cc222ef55fd6f4e1b7e16fe09b80bbe8e571d86d628e9e895c589d1ae4a5b091ef4fac6a7ee671ff953fc42731ca599e6b99fbc17708c333c943fd75ae5224d9d62660b6d1be0f23082f725b26113e115c4b619fe3987a3a718af79577a686eb5fd62ca5378d6d895199b3f7c8f104bc3d45a83a4764708094f25c86414c96b73def86e5d893ecc3ea5ae8f7e84e24fbe331c79e3ca56ff7e52c6ac364c64ea6e1a398d409e5975e61c49fdc5167ad975ded9c8141ff00373e26d98e204a578723d8d517ecf39b9645e84163541807f434f2411c9486a2eb3258b8a8b5079489330a37384de576caf43b4c8ba9488276e8becd458d0f262b2c70fcc3bf2912788de2d0901119af497b3ced64c2bad640668bb00f04a5337292da34b08a61334758f33c972143204c21e4e52e18c9c04c87a242f7cc5e0798f6547877089c3d2ccefaf979787b59778d1d3cc6780a5eac67a12115ad2300f04794b770c3bdbd87b59658f2912f107444aaef8330c34016211a22b0d46845457cce9bb255de67c1294cd7b72879c461588b0c186f876f4e432045794b737a622c87b00cc9c9669fc1f72588790c32630a5001bbd
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x61d5bad07eab70cb93d8134611609cd53a735897903dff72db984ca34c76f0930610ceca6f403409aaf8da8fb081a678eea0535773e3919ef1609da11d4e96108c5ac78a6a3af3a66aeeb72e0015d534b6633a10bd3c5d365604a68c7b7a356e594c0c4e87a42b67c0d5a81a283c8c0255a519da4b7caf6945c2db556efd21840fb814d5c8908a0f771f9c91d6746a9364313824bd9827af834e7d085c04446fbc7115e9d2e48eb85664d7afc1eac5e0d4b263374623d2fa229b2db3ffaacd5a250ac8684bee633a24d219d2be982b261347b3e840eb1984b3af109513eafa386ce8c7b1ca35c5ab461e38b5e957e182faac980835b8eb114691fe0eae2f513e473b628c3b087a4ed87612cefa2db2a4d146088494ac586146d81dcdadcad41c78e2b523ab6d39662d62aac1d60260032072388e1af9d655f04965474bf72950378adab31bf486e6f13bcd8d3b298a81b6951dbf9db7619426d1b936243970f45b7589a210acd4390784dac39bd2697313f746f559d00e670728ffb4760c9be766362b12273995783c81b7c9a0f1e0f126c1ea368f9dfc407c0e6f531895c6ad8f01c476f795946bed4d5bbf745f1da090d34c599f8353a87c8a0ec784636358acaa7d3a2883477a018d4f43cdd8ebf8b1e1d0d30919b99181cb2b66945bafba8756d592db7e4505bd887b593054e2d29d2a006e3330106c5ea80e422f95ea997ecb1e0ff96bed4083dde478b618e5106bc6fe2ea835a82b2f71913b7658705620cd262f6ee58e7348738b4bd4e6cc0482dc636b7375a5198dfb4a58fcb0744196ff5848f9ef3530b638f761b694c6ff582da56cae8921e2be21778dfc49cdd63ddfb26e661c43c1fbc588bb0cee2d77acb459fff4b1
  have e4:ae ad 7 8 8 512 c4 s3=as:=by decide +kernel
  have h4:P as:=aa P af e4 h3
  exact h4
def ar:List ab:=
  ac ag 6 0x1ccc8613006173331849a431f190c0309ccc24d218f80e663218061b9984a64d218f8cc64300ee0e315ccc24d218f8763a33190c0531dc1c733990c7631159a8cc643014c883b9d0c23e18038ac
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dm (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P as):P ar:=by
  let s1:List ab:=ac ag 7 0xe661300417d3c5dce873395bec2601c51e863e9e2ee74399bed68c39584c0492451e863e9e4f1773a1ccdf8c395acc26028b1e863e9f0ee7337e451872b5984c039a3d0c823e9dce66f990b5228c3e1cad661301278f399be743248a30f872b5984c04ca1900762d0f0ad
  let c1:ℕ:=0x365d2e2f13c12ad375562a3b945d470a1255ba304196b8b79736beb05d4f267a241c5508d74f4bcd4307151a84ac1a8760b288cba5ad42f7c3724ebbe4ee8d946a0760bfae850e1b2f338392a83074abbe9b71a206ca80c7277ff2383cf812814f71a84cd914463604d104636533733998dfb74eb9b7f6f13c07752c541b3dd18c8097c9e87be28278dc124750a82f952cc183f37c6e569084d12d5e8b65fd01940afb71edcb75c3c61daff6c7d96a4cdcbe0706280930604212a2e1210f2838fa24e12ceec5e09bb0214500b48e36d6790e4249835eba72df3b8126029684d1f45b745dc50b49e30c0d7dc544cdf1e5221e0256359b00d07261e32782b372a65fddacd09517218278235a1df41bb975d40135b762f010f1b4a04e02ccdb97a228ad6690fd18c59986b35403218478026ba98306ab22bc538a1998e3d7409ec4ab2945789225184f90e4cf8db9b60954094c3c4e5d58068103a319b21babd9932475298b90827197049182282b9fff2d7df4131cb855fd37ac86272e157c74bfe97a6919e24d4cbe8b71847f23a5e1080d1295798282a6215d10abf3ed7a451d9f7e79865a9e12cef227ae10b9cc649b46aaf451364736331313f315399e4513de9d23dcece659cb7a7dd442c8c331a2b5634dcc1485ee4c1ae11e2a27d9c13ff29cfa6a160efa5d66003b95f2278ba0838346d98a024f8ebefbb10986878f33a8a69065583115762f13190c3f19d0d64c6a9d6928810d6bf49325ce74d1d132991590e02b6842840483346e0b9e8b5b3ba2d6ce3ff183c3a5b278f5c2536c5e17274b61eb78a658a81ae268480e8c13012321d1e601f88b6b9c8ba81681087e235b7539
  have e1:ae ad 7 8 8 512 c1 as=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0xe6643098030b99847c6430062863e9ccc264300f841c31ccd4611d0a1447d321807c0a18d187330a89207d3a198c860298f876280506c
  let c2:ℕ:=0x181902c7f4c0a414d7f4aac778a78804027968f4134c5cb28d31c20cb90c3dfb9696375665137b0693c40d287216808eab13f8b438601135cb300ceada17212c581ead8e70535956b7e8adaa6255b20e02424fea00cc90ca8d452d8b0b649d9f1dce1078c8241f2c0a02d83c20d05bc1bf347738d2c0b648671e2f3deae80242d27bcf709d834b0300b7bf502ddb90504e238f1008a3c665b238b9bf286c8cf1627f1e8058124e14309a40a1bc0f9e2013287243c9fccbe29e24cc6f35fa80785ff3c1be32aed16931da2a3262ac1791ba16948d1b63f0b37278e4f0a57498f1ce8168bf9e7bfbdb933ed5d24dbc7dc5fdc97b9e74197606d6d0b6edc170d6e5a6946bd9eb504169ecc5b43673282f913d8037159cfe4d9c0bb8e52ef00535ba41590ab4b9616ceb8ace7e00b8bfadf0d2089818360f4a1886d61814adcc3f867aaff5fae4b52d7b37b800c136879ef4f634803867d028d11a41164004f9feb432ad735a50c5e6eec67c8226a345ae2da86a52470808bd135dbac16570a345a86904402d240e98e57adc74dc33d6741193852272670c69009107a6670c0dceffa5f3866b30dba1080118f77c56fa1e5616e1defd1bb35fd7bdc7e787005ca1a92312d8c3af4de6836f4d571724c0543fc56555b5327124d2f028e380b3bd82a55970b96c065cdd6b04b96e72d16bc1d3c05a56c826c0668dc165078cce0bc368f8cc4ffa0dabcbc6f7d5a75de3716a64e3b5fac9e8deffe215aaaabb3ceb65e53bdf18b4b5531d1a378480bfcde11a177e97b7fd6b6884940e155d94930ef8d0850fc1d6330967471766f0cd26d094d4478685adf9cd677352bc41e4c59010ead5b426978a11e778648dbd4a70c48eb98b6a1505f169247c0d64e6c01394
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 10 0x1ccc861300617330934863e321805139984ac4d1f190c0431471e77399849a3e32180ac43188ee73309449a3e47990c056218c573359849a8f32180ac51218867e399849a8f35990c0562890c43b9984b94d479f8d66430158a243200897330934468f3f1acc8602e558a2432008a7324a3cfc6b32180b9562891086401184c
  let c3:ℕ:=0x1127ad7d9c62c67fc05300868cc7c89a5d49b4fcd7770089a4464b808ad14fb55dc8208cea42331f042af50ad2061ae9aa1e24cc4a869a5620b027ac9a03f0a64f1e822991c8b63397d15316b51531c78b25100511330ab1391408b43566b2dd57bed6feda3443c0ce685a8b61621d94ee6fec383ecddcf39bb3cc336648feb6b8dc931de3ede8f9cc578ff384fb55718e7a916878dff606dc091f6e34c4455e12b4304506df73ff79beb17d145c18068ebee857ddb9418db21b0235ea831b7052186b67735b22f85303af410c1da1eac2b5b0569b336019b62f0b04f29b0b128d30b43c6ffd72f568ce8229530d71b903b64fffa3475568744ce86b6768a28118c00deccb94623d797028b382ecd8d824115328f1941af55a328ce27b68604d4568a10bd8406d20822db3f23389a3eea65b0bee90a8382d0b6228678d22fb20814840352e2d6f4ad9347b56d30d356d37605b0d6d401e9884156d3481e3208c02324820434c265ad84df4eaa4bcb5b185891bbe250245a1c861791b42c21f5aeaa4ba862d676316c488383ffdd910308b6fd1ad142e2b46957731f0a184476e6102ead5a0090f404444acd3ab690812100045a6e124e7e6bba1964aadadff77e80a70f89a475789a4dc07054e1325e911995a5292b48abac08b93abbc4c027804a85a987795ad8a52d002e42bc2863aa8c975248205c2861115a2834c031d56f0ba4755200348338522f668ad45d1384d2228568d3d6864780b1caeeadcf69000d887323f66ebee82b7094d28a83bbc1bf8a56ead82657ae836e57af04f901523401fb023a5e841d0e0cacc31a3f6dce8ead7ae46377f68e5b1f2b77d568d073621a924c061c20b8e9fe6b44f190484f79ee10f1
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2ade5b82c628c289836153e7c15027e707fd9b6fa743bc2794b8cf4a398b60819eb381281663abf0dd1665ac58e8012dca0d0bee6fee8ac19d4ade9520cb883a43c439fa6a0e003776cdd227960e850ad2551951435bb98c12114437e8c0d19ad19eaa582a652d11d7e8c061d72d0c55c71e2accf91dfd146a302d631913325baa6690ac7d45b312c30d0e938de6933785f143a6628fb3d57219cf4a3c3939a60189fcc82d5dd7316ecb7464ce68357d0ddcb7148a68abfeda568c333a96580e06782f10d316fa8b5c10cdf6d5f030cf0de39990505b8325daf762d7318d7b6ec14ddab3187d6b3457c0b353605ba8c3596a15062da96e85bea2d0e661e0513d6758670cbf8c2cdd1cb9060a15aa4803a8d0c08bb7ec9abadc50d7895664add55b8a5487b748a1005a534c5bd1efc018a70cdd1cbfaa8f72a8d8bba4994d4f2feb5dc3103dcd7290873157cd8b4cf16db1cb75cb4f9feb52d0c7382ccae7b515f69145ea962e4d6faf51517aba96e41b716426f408c3b89e171165e41b7860793cae7e1f3b5904e9696c5be59d64692414351978022e1378d5036904294179ac1b8f7ad75688d78ea1567ade8f91d8d9b3e4f919e3062f51563886d51877752c77fccf9a340412810b4aa1cea831e324a2f0045cbcd33d7540d9904619d8b6601275f37ad123e40a39f8156445e832f580486ef21d14c41f0f128fab8d6343f8204851478236698c3048cfa0d640a8b20bc348411ba61292c276f187f1542ac479c61fc4f7da86b201070f0a33a1ade5fd21bf68ab9040ab239a6de64118f8baeaa4316399eac78ce5d1946925919fb45825068c4278163060c7ad8dc822cc231aa13062ae39aca4
  have e4:ae ad 7 8 8 512 c4 s3=ar:=by decide +kernel
  have h4:P ar:=aa P af e4 h3
  exact h4
def aq:List ab:=
  ac ag 8 0x1f0e66a32184c0285ccd4643090cf860144e66a34990c27c3010c51b99acd464309f0d260218a47332184b97c359a4c04310af27332184f86b34980b94310d187332184f879359a4c05ca18879948a30f879359a4c05cac14c9a431902d
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dl (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ar):P aq:=by
  let s1:List ab:=ac ag 6 0x399a8c861300817d39990c26a3008273321849a7d3518041b2184bf4da49f4d460268a46f35990c24da49f4d4602fd3462bc9913a95451f4de6a32d80bf4d1884b
  let c1:ℕ:=0x1a507401e47c3685c84b4079cf4919c15589f39870d1e8c7e6c5cf59306f98f3148d022f49c98c9149df86ed4abd505a5ac42325a0202dfc2974893d86d4e11e72e75e8a39c5c315d155fbfd1673ff862975601460ea6ad2a72ebf08a3b69897463291265cd38479ebd145f5e26f0cfb4cd17e837b6377636921d55524498da37793124a4415047b6e186332419820c4f9a0a5d27a5c548618c6994a88d07d2c36d78bd03f4c9ee18c4829d19c519fd0a89af338628e613975146d4f8b236bb6f8513e913bde1bb661b3a7d1b3968085b6a64815d1c54c01da560bdeb2b14e875c5cd5ade6941371609d799f30a4228387f0c50c4637b7b0fe2dae809050af39f2d304cafe96899717d4b45d27e5ed671075c121a5756c17554b6984e6099c147cf89d65c5f19bba06771a089b037daa43f03ee561d9a5e2316a281d8a6635d754cb836df37f7407b0c4344d026d2e268857af028e7338ad2aa2899d1440e635caedfea052bb7aeb77162b3d5a5d6293e3f72cc41ab0ad89c232f92bd3d75b9a2d0cd3f8ef32015e493600755bb0052acab0c3f994257541bb1934f5976a6de55d3a1e17de4dd652922d26cb38f59d72096667439671621a84f725f4962a6589d65cdb14dafb942c34f09ad0efe5d8822ca6f5985f73061820b10b253b0e08c31c65612e5bf6874e0126f7e765b168b395d1d32c720afb30c28c6667b0626787acebd45590258d19b97128a27afc240923ba4f9d5596336843089923c812f0f8954c9f99a1796ec929780c3272048d7dff6c2baa0d951534bc1032c15684d8b1e39107ce98e0f63652a31ab8e0f3c7e8d201a74391b70af37f7cb7ece3870b1a9996a795758cffa1d7bfdee0fd1787e5ba674162ca14455e5ab075a5f900e11969c
  have e1:ae ad 7 8 8 512 c1 ar=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x7335190c260102fa7332184d460104e66b32184b84d3e9a8c030dccd66129934927d35180b8311e4e66b3093492313e9a8c05c298e579399acc24d248e8fa6a30170a6311cd1479399acc2493e9a8c05c298e86231de4d66124a28fa6a30170a63a18888
  let c2:ℕ:=0xde06055abbd40024befd23bf61bb5a862cdd003674d596a4c451565b6ded02597314c80112e93fd19bd8198bc4c2b32dbd3ccdb336075cd99c2b94f25a6182f57ed4a06facdaad2cd6df41454ce5c04a48ad26dbf58c0e7ad4c902b16d060e713f27e7214f82a106713b9c79c5e7bf69627a792dd465d41dfe5c5f6715b63087448f99c77b699c457c3316ff4616a739c58b19b4a74aabeb4286ebed8550754d71532a1f2432b9735c389c2a4eef296653e7d225d4d70fe691f4520498d7070add2700af928c70aa38aa73fa0ea4ac08a284aab4157b2618ab8beafc2d028995b51a0aa6b950edb29201c2c68db8036555a1d9ad796b1ba4c6dd43056e019e99c778d315c96feaa20e893c976ccfbfb8d1a2a8dae2c3a3c4812c6daf173a4f1b7b87155b257aa8c32b8abd69c38a10ce1f44789088e154e568daf541a05d99c27c48b20da6edff0f06f3542441a5d34917e1af1720f61b5b5df7eb5e2ffabd5f8633485f7f84e5d1b13aff6ca6d0cda70e8f7de9228e6cb7e6cf893da9b24bb18c9d545514375246697144ebde93e5061d62b698046afa7960e9727c7411353ad41ca694124199192e4900db4876d1c5ed68db706dad8d696bdb05f6494abe38a9bace26fc37ff1bf8f2988b236a72eb228e18d414e6258aba2600e9a3030a127341d4c771a5fa1877791faa4a56cf8a5cb4c9410c525146b49e8794538402236cc8917540580f43fb5047d128b68a4fb941d906a45e2593dc31db7d686b7b2213e131769cecce18c0a32a581d98db18d4c84d220f9064dfa7c8940e5a72ba56192d07c46ae189f413d24740504629494f859641b6c0f908ed2b7361e6ecfb4cc6fba2aae0e4d8f2f9caaa8e31f9f58fd1a73327e97c789b06052f4790c9d6479000549141
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0xe66a32184c0205f4e66932184d4601450c7d3b9ccc861351a4c030e3d0c7d39990c2441d1dcd469301048f3e9ccc861299107c3b3b9a8d2601d1258f3e9ccc8612210c7c3b3b9a8d260298e89339990c25c220f8767737da8d2602990c743a1ccc2441f0ec5a7737da8d2602e14c863a192e661220f8767737da8d2602e14c863a168aa
  let c3:ℕ:=0x2d6d4325007a7fb200c4fb82bab59c0b03ffb1540de04af41f769e986375754e3ecd5fdf52653a9c0fbdc9111a3fa33284f15065ee69ded1f7b934da0e060c4f8c5e5b8df8eaca5be436f4f92101401e1a4028dbd8704018f01f036b0b3aecd69d9c3cb47d2a381b7699a4b820bd101edb2cd06472b6bf88a2568d228b4a99d6c88238c3345d2a6eb0b13ae8982ca244b376b9d21b25dc30caf96aa2a845e196c3003a9a0bc64a6a933174c2fbda0434f7e95d969a30766f1e3b802193a93afeaa2a8642878ee64992e2866ecdf2af8803142b581303275b34fdf6b87c00ac01b00a1a6f25035931a6bbd8a58c6193af82265acd944848ea5c83b4310df462376fb0691940021a44bda352213ab268b54d36934f7a28b51a02af510d3b1d55f7b1dce54e33e844c0e90530359b0b540ac5b5d8348ca844db4840fbfb766a0276f6100b4fb6e02278b5a66d189f8dd7981fd83c4ec384a4b89204cc4901d62d2de13b26eceb1bb4a93ed8631b5131a38ccd1c38a1b7ed8835e7b0747d227fb0936d310627c341ab243ab9d8348ca7cb4faaa892b41d27a9ae872e5452a69ca92fd43a7472a9afefaa4ea61da72a957803442722468a62a25a240a4048aa452189f7f3b0d4d6541dfa547c13db63f1610edec4ddfab67a47247e15427595ba629b9e774c967aae4ebfa9876ee443fcab3f08a62b2ba14e5d630181d22cc7e480a847c769a5db2659122053b4881d381b6d2453d17ae660edd29492e11231f842fbfc274fd743d6f05fb6c0e8f0da4974da03b6ca0f17d1952afbbb9153e7deafce5f4b5696ee64233a0dd7c8a7aaf6cfe83b92f121acfc87cd83d241a01c56aded4a195fb5ca5a
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xe4809d7026c9d2f2169d2028c2ee126a78c9fc08b8951810e02b69bb0c40a42a06eeec9b742ef2d1be088fe8a1a0cbcd5fd748964ea206b18c42d3eda18d50c5ae093ac1c0feaca6ed1aeeb400265b6fb23095c00bb88024ef2bed5e2fb8993c80acc2d06b8d7c0093aa4a42fee5aa88f1258b6ebbac2e281138d193acedc7def9b1719e5fa272a41454f330a520f27737d11e4093a60cd5f4a24f228ec9fea4e0be1d274cb5176468137cd8b16ed37ad4849f0a95a76952bd7749c953b2c098c66980400595118059fdb02740979551fa677bafe8822c45dcf7a06bfa5571093f94db32354bda09995cbbd1348795ce2424f717eeebe816e31bb2e8a570fa0b294c10d8adfa90bfa5ede5347e48000624dacf632cad9338832d79bf220ca01228e23cee6da5043a49565617ec9862ae0a9b5ece977585c5226516b50c6797891eca96f470070679256261d4ca963d6a0c7a0ab8004a648c7d8abe51d9c2d860f0ae9799a3ff8a43d435a7f2fe2c1c65f84e825b785c57f91ad3b0fe35aeed96dcb04f5a4912d743587926a94d155678eeb4da0fa48e299a310447d4e3e5d4e955861b53b1e3999122a4c33702f8c68ec32a253238804ed05aa53fd06cc312754d5255380f95df83a0e3fcf58a5a9384b20dbc48e22af83a2aa94f5991c9057a1250c469891f45030710f686c23a391250a044f95d9131673a8dbc885ee140aed0a236fea4af822642aa70349c30e173278ff2ecf1442649b83214d4741226cdbcc7ba653a24ad1432d0401f197a5442b401bcf4b6003494113e14401b624a089f070fabad57a2a3f7441163b48b11543e6453975607e6476bbd40203e5452491644537939755c4bb3f75f4dd571
  have e4:ae ad 7 8 8 512 c4 s3=aq:=by decide +kernel
  have h4:P aq:=aa P af e4 h3
  exact h4
def ap:List ab:=
  ac ag 5 0x823e1ccd4643098060be1e4e66a32184b02b411d2c049208f879399acd464309610474b012456415f0f27335198c8581b208e96b30124802b20ef879399a8cc642c208e96b301248036158e8
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dk (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P aq):P ap:=by
  let s1:List ab:=ac ag 6 0xf87335190c260142e66a32184867c300a277399bcd66a34990c27c3318086411ccde6b351a4c861289f0ee663010c82b99acd469308e8f87733180a24318cdf6b3094c642847e3cf87733180a245218ec7439968cd
  let c1:ℕ:=0x1b6dea9cca0572a6b0a6393f590856544680cb0dcb45fed546b466d92f45e32fe262f16ea9efafe7bfc502cbc9626691a655170ec9f43794b1f04c0086a1411813c3b852f45f08c2116446b294543bbe04eb816f0795325d063424187adda610adb8099b269f14e46912f5090909e6a288d2144140669c983c40b0bae97d27accf1ab13b7895bf53204280f70229c88981aeb30671893b7b150b0c10e02b694a6448ebb08cdedea0e15d71942148af42abdbb992e384754408225dace11b11e15e3994d5f2b1107ae36e32aa44d664ca7264bb605d22d4abeba5ca0a504421817e0c2c6187314b2a77a3a68930bc64c49dd4223e9588fce98edd48b172dc531c16343ee4a5852ea3013c0789384b1985e9ab2911d38c9d218cb29e2426134f842b6e0260ac9dee8b09197a0058bba81a04ed2617dfff3497f04e9a7404e78e8097a3a026eb05a300352b5df4cdc9bb91fd26472f5d9174d1a22675dde8d48a3883c51b044de8e04fbb81063c64fe04ee51ab9c2447ace3d47673a0a5758eb9646fdd9847ae228acf7883a0ed3bb546464ae69e29a7133f0cd9c79b96a4404bc3075ff0e4a1987556d25a88d916a4e8cb100914984b5c28a6baa713256d3b46781f2216a3e746e477000c185b40ca685af8c9f1d1991ee7c3b1cc33c7793632ffec9537c4b53226519389a7c5daafe29df8e68d30cd94e39664884cb23849c0034490ca84af85739088d51eb22a88b39634f2b6f1cb31cf469866c9e1232073caab2a3749c6c92a784893b44619ac9ca892b5c85b8c9d3ea37027974e158beea7322051caf28c75c0d72c478904d3e04c1a9cbedf1aa2a4812ac2c1880a3003f20dbc52d51563a4e6a40999650e11eb6281a0db4d2c51
  have e1:ae ad 7 8 8 512 c1 aq=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x3e1ccd4643098050b99acd46430934867c300e27335190c25826924867c3598081b99a8c8612e5609a433e1acc049208e66a3318486403e1acc05cae1247410190867c359a4cc602e570923a1688c3e1a0802e
  let c2:ℕ:=0x50e241a7840a5200d029e387c9cb8873414809b4b38adab528de8e60c595f0a1028357d618e4e6e33836fa1686305784c128b9b474adbb108f09031c4b6f13d24ddec7ca5bf988e1f2c04aaa239745c85b1825a640686adb0883764572785f4aadbed781c64eea92d0ee23a4ddcc71050c2f93c432d61e041fdb19622e22c3719d8865b163c44d2800090340830b55331500fa245bbb185a89b9a95a862395dad6f352b00636080884277be08f5513d30b1cc6e29ed45a7c36c2f5a72aa847695b79630b51323ba2b42c417e58602c3b32c9a0e6402d63476458e5c95b0161c8c5b95f14ba52c2c87122e7420e8ea9df905ef0c6c8223aab0cb0451d4173cea8f2291279dc033442284208f50c38161349ebf8d12d4c154549ff5f6fd084256d0bf28881fc25cc55e85ca450859038a12330395c89ba1d409d430b2f624ac99a6d63cc14c6fed6ab67ab904b7603d51cac316c6a82255aed6b79a5800d301a88e5e05b19b9684939b9ba6eb0b4bf8b443922934f93bba5d1724891471e13f44e1fc20e8eb75e83ad0b6677d04158a617f0e5993920322934f93b8fcfac6155905ef70d102ab8dc9ed0e041ac09a6c2e279f13ac5c61d444cdaa739c58614f008bcc4a8828006011b4481ac6b39ad1498db7e219bfba0b6ae2675c2de03d62e5004457772079c82dc16d1c295c16d1ce6183e419ec7314a38b9a4095f6e599ca8c81962da01c4e9b32598835fa7964ed11a42894810b0b9166490e43865b611dd3519856f015b421334ba11d20aab2c31411350842d8ce560d4d3332476709fe6fd0b45cd1924686825ab96a910f1ca2dbd17f9b335390911309999a1093bb9cf
  have e2:ae ad 7 8 8 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x1047c399a8c861300c17c3c9ccd465b218504601c4f87335196c8612e208f2601c6f87335196c25cc11e4c05c188f87335196c23a411e4c05cae0c57c399a8d265b0841047930172b83a140e7
  let c3:ℕ:=0x1a1ea30a51a3d9b459a93b1cb500864afc48d1d809d16570e5c03569aa7e9dc88a1cf45f3a8b11191c2b909ffa5fa14916339b7cddfa3ec61f40022ee461793f22b8246670cc3a18888d1d1bbac19177222adb4d580f07b51ede3837f6d3252179531c32cfb4529b5ccc28b5d0196c98f2d4309313232c7456a3220661eee71c11724507918539f8411876b59a161afddb7c1b2833e8d24994e6a8f4bd1048be560027b9aa241876a5d1c4a5dc6cb1ef44f601a39f4ea59a800610e529175c19aea544cfca50f8243f2943e0c2a237a90f80158441ba499432b929f3f0142c30334e2640bc3e528675860c777e5797185009bd34ca0874d06c66e8e84663c4551589400641859cffc1132228394a566f720a1395d28f9d015c6117c86c2161c94740159b90da3b5492a4321db73befaa337131ae8830fd6422450b93df3e03c1b4282230a4ac9a086a343ad30b1447e1a0e90dd13e89b51956c2713288045440e5a8b4f3cca5817486f7aef286875c316633b5b6e0812659228dd094299a50181132ea81b6132861fe05ca1d6ed342326460e1e22d6ea328ec7a98cb34ca0963fe2b0f0a405c1a056a74d07f48b4e30b5137108a40e10ea44b888e2b518c2d44cc4c9b50956fa5e2d6941ba70f63d188f4a54448ecbe2b14a96d6acdaf091d659700159719f387478ec6f7dba4ecfde4e1e11d3eed6c2650ae30264bbe48b07036d22345a7d47e470d2053db39d3c5287af69e0e12354809ca4e6e33cd2f0c6585217befb478e38eea7211b1cd63336b43c5682c38f3029247828f1c0d02005a06235c82a703909e922ad0d377b1f29663670f92f378387ca50fdcf3f33af296d2447c414b6dbe10434def
  have e3:ae ad 7 8 8 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x96ec5c1905070435d25e1236504d245d7ab6c135d72bedf06120142033428108b04e01106e9c2c8db8305a6dc45a18f629d0c01705dd5273e80250c3232e0334ec859551da58158940e4034d707ea2d8272c6160c144f59d59180349ae50ad3bb1ee4d14274f5042c4012e340024e5551f0154010cae461c5652577bf0bea8cf7331ae8830ba41142028e26482bf800e30245b28de9cb02ba7d4c6ba328830c13a121626497b8256a51796c6046694814e56f40911f5915d090cafde01df5b03220f7d7a69b1fb67071b7a2c8b7ddefe1b24b18dc8b104616859cae99008a212b7c00ba3ae4c5c121bf0b3412dcc2d710260686fc234e8d54455ba6274d05585048a0d4689b3d254e387c865117a1b83da64ede290c4ccaa745d8d2032cd830598069a1067e6cea198dddee911339b7128f5c323c99cdbb2d50f0dbbc4f152dc6d9be37296e2300140225033d8c35ad187650669588e522cf163756ac2f327605048b5f2c4b0c22293b362804489ca4247b2336276e1a691b5c728b0c8c2170106a8f7d1d3646c3563653a9e58c0107f6c65b5ade8ff8089fb765625848f9d36454636281afe0d4f0a994c630185c9f9e21e322e413afc58c57ec32e4b2d608a1133be162b4654756003939e7db042058106958e1197c8f19b71b111567c4ea89e31cc77f8d1e8426f3920d13b0b4c8a5eca11fc1c94c8dc8f108b566bd1f52a43d776c6cf18f6059e581a1e0d6a9703949539223d7964d84e6d7e959037e6e536e36137b77fe7dabd26736973523a4f307ca72e70ae134a4781149f9e1297519248b3c641869a55d9e0a79f5197ff686722b630e305ae5dcae61a5004dc79b68666bcb21461
  have e4:ae ad 7 8 8 512 c4 s3=ap:=by decide +kernel
  have h4:P ap:=aa P af e4 h3
  exact h4
def ao:List ab:=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dc (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ap):P ao:=by
  let s1:List ab:=ac ag 5 0x411f0f27335190c2601c3047c399a8cc64309607479301228c411f0e66a33190c2583f1e4c03a249047c399acc8612c230fc79300e872c11f0e66430973187e3c9acc03a158c7
  let c1:ℕ:=0x90761a10246eed46504141fc0878200c247cab34234d3409e03503094079531f6d1ea8f49a7dc24cbfd7df1aa3ffce8ba6efb550770a2b453b05a793e7c2d9f45a7ac8e0c580a38bd22e82604f74adc5a85a80823e0ed9eb216ad77edb457acedbc2616d2260bdb22a8e38baf486a4806e7d58670e1c1b8485ac8c980de9280c046f2e0847ebb41c703e404f01a85a776cd3508890a7e06107c526e92a17a2aa7070b4492386c532e913ece9ece0e532e907f749c2290e4ed425dcde57c95fa09e30ba68c232f60d270f92856b6b472c9051c3e620b67d0c4fbe5f3bc69cb67df51ff6a7848728428b41c3233c175e904ceac5a3a55b7e8d6cfb8e17a4d740541defdad6470f483eeca1bd16596b4bf281b156338c4de3ec1de9283b85b48d011e540609ae2e69d01db73ee27f8f778a03997fa02a38e2e8706a11d8328d2c8c05f62ecfa4a3c764748c61a899adbe1d405323ec261d8aac8c9dc8a20d1831f6fe165014565e5f84dc90f7a05efb2d77cbb58c75987ec64fd2f69206a3cb90ea4a18f0a191ea5314ece247de6b6d6809335283b93bce682c80615c97c16a8e3c3b0a6462ee90461327704823ad80168225d04a3a86cc77f3070ba3c481a9e0c330344d988fa58e3d7964d087d48ec098920ddb4f70840189f0324a188d4c0830e0fcd4219449925c4847f79a8424c7d28b1662dadd5d03076aec3b5db9bdffb4233984caed1960455245b6699603b50e064d220e2ab0248c2d8521321792507c928d43a90c886e50e5c86f625c8633f36f472c3743403c9bd1c89961bf0b0d65241c137749784804d94f63deafe907da162c79b54a558839458b82de8cb1c2f7486dc487fb8a06905a18a46232b7b12c959dc9a194724ecff270799373ee0f18274df29a8a
  have e1:ae ad 7 8 8 512 c1 ap=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let c2:ℕ:=0x5a8768c256c314da2016a041db910eae6aa9f3e9c5fecced184c955cb40b50614ac80210886196f54144207552c7a821144d9e8e4e8c6e2030c7a4d88188fb1e930876b189347bb08dad40184873d2c4051e8c349009d0ed519c068786e608556f6a26cc80a76081e2e3b6631ebcb26505b47525a794e808660d822f5fa39ae6501d7116d9ed59a41a7c641ddeb0f5f9ef334f2da21aa8551f05b50a189303c098ccd1b08452233c6418f49a3b998ca86d6041c328687d8348cbccc91567d2f79ca054ebccc910b56d9c7aedd62841d8ea69b43ac752b0d749a80061a6421a1da7608450eb18ec19469140c20a08c528613c431759048010313e4a7202830f6053369c3e42cf92a8e30e1464478a23
  have e2:ae ad 7 8 8 231 c2 s1=ao:=by decide +kernel
  have h2:P ao:=aa P af e2 h1
  exact h2
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem bu (P:List ab->Prop) (root:P (bf ag an))
    (af:∀ n code stack,P stack->P (run n code stack)):P []:=by
  have p1:P al:=cu P af root
  have p2:P ak:=ct P af p1
  have p3:P ai:=cs P af p2
  have p4:P ah:=cr P af p3
  have p5:P am:=cq P af p4
  have p6:P as:=dn P af p5
  have p7:P ar:=dm P af p6
  have p8:P aq:=dl P af p7
  have p9:P ap:=dk P af p8
  have p10:P ao:=dc P af p9
  exact p10
theorem closed {w:ℕ->Bool}
    (first:w 0=true) (last:w 348=true)
    (support:∀ x:ℕ,0<x->x<348->w x=true->
      (25662:ℕ).testBit (x%19)=true)
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (color0:w 192=true):False:=
  aw no3 hit19 first last 25662 ag support (by decide +kernel)
    an (by
      intro t ht
      simp only [an,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl
      · exact ⟨by decide,color0⟩) bu
end Board25662
end Green14W319R3H3
theorem cy:OMA.R_Green14_W_3_19_R3_H3_R1.H2:=by
  intro w hw color192
  rcases hw with ⟨first,last,support,no3,hit19⟩
  exact Green14W319R3H3.Board25662.closed first last support no3 hit19 color192
end OMACombCase2
namespace OMACombCase3
namespace Green14W319R3H3
open OMA.R_Green14_W_3_19_R3 (single_bit packed_ban packed_row_hit)
open scoped Classical
abbrev bd:=ℕ × ℕ × ℕ × ℕ
abbrev ab:=(bd × ℕ) × ℕ
def bit (x:ℕ):ℕ:=Nat.shiftLeft 1 x
def dv:ℕ:=(1 <<< 349)-1
def ba (v:bd) (i:ℕ):bd:=
  (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
   if i%2=0 then v.2.2.1 ||| bit (i / 2) else v.2.2.1,
   if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i / 2))
def bk (v:bd) (i:ℕ):ℕ:=
  let raw:=(((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
    ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1) / 2))
  raw ^^^ (raw &&& bit i)
def ca (s:ab) (x:ℕ):ab:=
  ((ba s.1.1 x,s.1.2 ||| bit x),(s.2 ||| bk s.1.1 x) &&& dv)
def bw (s:ab) (x:ℕ):ab:=
  (s.1,s.2 ||| bit x)
def bl (b:ℕ):ab:=
  ((ba (ba (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)
def bx (b:ℕ):List ab:=[bl b]
def bb (s:ab) (decision:ℕ × Bool):ab:=
  match decision.2 with
  | false=>bw s decision.1
  | true=>ca s decision.1
def bf (b:ℕ) (an:List (ℕ × Bool)):List ab:=
  [an.foldl bb (bl b)]
def bi (s:ab) (tail:List ab) (a d:ℕ):List ab:=
  if 0<d/\a+18*d<349 then
    let row:=(((1 <<< (19*d))-1) / ((1 <<< d)-1)) <<< a
    let cn:=row ^^^ (row &&& s.2)
    if cn=0 then tail
    else if cn=bit (Nat.log2 cn) then ca s (Nat.log2 cn) :: tail
    else s :: tail
  else s :: tail
def cb (stack:List ab) (token:ℕ):List ab:=
  match stack with
  | []=>[]
  | s :: tail=>
    if token<7000 then bi s tail (token%349) (token / 349)
    else ca s (token-7000) :: bw s (token-7000) :: tail
def run (n code:ℕ) (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab->List ab)
    (fun _ s=>s) (fun _ bo c s=>bo (c >>> 13) (cb s (c%8192))) n code stack
def dj (rs:List ℕ) (b:ℕ):ab:=
  ((rs.foldl ba (0,0,0,0),rs.foldl (fun v i=>v ||| bit i) 0),b)
theorem aw {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (an:List (ℕ × Bool))
    (correct:∀ t ∈ an,t.1<349/\w t.1=t.2)
    (bu:∀ P:List ab->Prop,P (bf b0 an)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=by
  let red (x:ℕ):=x<349/\w x=true
  have eg:∀ x d:ℕ,0<d->¬(red x/\red (x+d)/\red (x+2*d)):=by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩
  let bt (b:ℕ):=∀ j:ℕ,b.testBit j=true->¬red j
  let bq (v:ℕ × ℕ × ℕ × ℕ):=
    (∀ t:ℕ,v.1.testBit t=true->t≤348/\red (348-t))/\
    (∀ t:ℕ,v.2.1.testBit t=true->∃ k,t=2*k/\red k)/\
    (∀ t:ℕ,v.2.2.1.testBit t=true->red (2*t))/\
    (∀ t:ℕ,v.2.2.2.testBit t=true->red (2*t+1))
  let cf (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=bq s.1.1/\bt s.2
  let bn (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))):=∃ s ∈ stack,cf s
  have co {x y:ℕ} (hx:bt x) (hy:bt y):bt (x ||| y):=by
    intro j hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    exact hj.elim (hx j) (hy j)
  have cv (v k j:ℕ):(v ||| bit k).testBit j=true ↔ v.testBit j=true\/k=j:=by
    change (v ||| ((1:ℕ) <<< k)).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  have cc (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bq (ba v i):=by
    have cg:=hi.1
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.1 _ h
      · exact ⟨by omega,by rwa [show 348-(348-i)=i by omega]⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.2.1 _ h
      · exact ⟨i,rfl,hi⟩
    · intro t ht
      by_cases ev:i%2=0
      · change (if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1).testBit t=true at ht
        rw [if_pos ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.1 _ present
        · rwa [show 2*(i/2)=i by omega]
      · exact hv.2.2.1 t (by simpa only [ba,if_neg ev] using ht)
    · intro t ht
      by_cases ev:i%2=0
      · exact hv.2.2.2 t (by simpa only [ba,if_pos ev] using ht)
      · change (if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2)).testBit t=true at ht
        rw [if_neg ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.2 _ present
        · rwa [show 2*(i/2)+1=i by omega]
  have de (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bt (bk v i):=by
    intro j hj
    simp only [bk,Nat.testBit_xor,Nat.testBit_and,bit] at hj
    change _=_ at hj
    rw [show (Nat.shiftLeft 1 i).testBit j=decide (i=j) from single_bit i j] at hj
    by_cases eq:i=j
    · simp [eq] at hj
    · simp only [decide_eq_false eq,Bool.and_false,Bool.xor_false] at hj
      exact packed_ban eg 348 _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hi (Ne.symm eq) hj
  have ce (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:red x):cf (ca s x):=by
    refine ⟨cc s.1.1 ok.1 x hr,?_⟩
    intro j hj
    change ((s.2 ||| bk s.1.1 x) &&& dv).testBit j=true at hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact co ok.2 (de s.1.1 ok.1 x hr) j hj.1
  have cd (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:¬red x):cf (bw s x):=by
    refine ⟨ok.1,co ok.2 ?_⟩
    intro j hj
    change ((1:ℕ) <<< x).testBit j=true at hj
    rw [single_bit,decide_eq_true_eq] at hj
    exact hj ▸ hr
  have hit (a d:ℕ) (hd:0<d) (cg:a+18*d<349):∃ t:Fin 19,red (a+t.val*d):=by
    obtain ⟨t,ht⟩:=hit19 a d hd cg
    have le:=Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have dq (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d:ℕ) (live:bn (s::tail)) :
      bn (bi s tail a d):=by
    unfold bi
    split <;> rename_i cg
    · dsimp only
      rcases live with ⟨t,mem,ok⟩
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        obtain ⟨j,hj,hr⟩:=packed_row_hit hit ok.2 cg.1 cg.2
        split <;> rename_i shape
        · rw [shape] at hj
          simp at hj
        · split <;> rename_i sing
          · rw [sing] at hj
            change ((1:ℕ) <<< _).testBit j=true at hj
            rw [single_bit,decide_eq_true_eq] at hj
            exact ⟨_,List.mem_cons_self,ce s _ ok (hj.symm ▸ hr)⟩
          · exact ⟨s,List.mem_cons_self,ok⟩
      · split
        · exact ⟨t,mem,ok⟩
        · split <;> exact ⟨t,List.mem_cons_of_mem _ mem,ok⟩
    · exact live
  have da (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (c:ℕ) (live:bn s):bn (cb s c):=by
    cases s with
    | nil=>exact live
    | cons h tail=>
      by_cases row:c<7000
      · simpa only [cb,if_pos row] using dq h tail (c%349) (c/349) live
      · simp only [cb,if_neg row]
        obtain ⟨v,hv,ok⟩:=live
        rcases List.mem_cons.mp hv with eq|inTail
        · subst v
          by_cases pr:red (c-7000)
          · exact ⟨_,List.mem_cons_self,ce h _ ok pr⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,cd h _ ok pr⟩
        · exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail),ok⟩
  have af (n code:ℕ) (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (h:bn s):bn (run n code s):=by
    induction n generalizing code s with
    | zero=>exact h
    | succ n ih=>
      exact ih _ _ (da _ _ h)
  have cp:cf (bl b0):=by
    refine ⟨?_,?_⟩
    · change bq (ba (ba (0,0,0,0) 0) 348)
      apply cc _ _ 348 ⟨by decide,last⟩
      apply cc _ _ 0 ⟨by decide,first⟩
      simp [bq]
    · change bt b0
      intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have br (ds:List (ℕ × Bool))
      (valid:∀ t ∈ ds,t.1<349/\w t.1=t.2) (s:ab)
      (holds:cf s):cf (ds.foldl bb s):=by
    induction ds generalizing s with
    | nil=>exact holds
    | cons decision rest ih=>
      have h:=valid decision (List.mem_cons_self)
      have ef:∀ t ∈ rest,t.1<349/\w t.1=t.2:=
        fun t ht=>valid t (List.mem_cons_of_mem decision ht)
      change cf (rest.foldl bb (bb s decision))
      apply ih ef
      cases color:decision.2 with
      | false=>
        have dy:w decision.1=false:=h.2.trans color
        have dz:¬ red decision.1:=fun hr=>
          Bool.noConfusion (dy.symm.trans hr.2)
        simpa only [bb,color] using cd s decision.1 holds dz
      | true=>
        have ee:red decision.1:=⟨h.1,h.2.trans color⟩
        simpa only [bb,color] using ce s decision.1 holds ee
  have dw:bn (bf b0 an):=
    ⟨_,List.mem_cons_self,br an correct _ cp⟩
  have ed:=bu bn dw af
  simp [bn] at ed
theorem bz {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (bu:∀ P:List ab->Prop,P (bx b0)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=
  aw no3 hit19 first last m b0 support shape [] (by simp) bu
end Green14W319R3H3
namespace Green14W319R3H3
def bm (ad:Array Nat)
    (firstBits secondBits thirdBits code:Nat):Nat × Nat:=
  let ch (index:Nat):Nat:=
    ((ad.getD (index / 48) 0) >>> (13*(index%48)))%8192
  if code%2=0 then
    (ch ((code >>> 1)%(1 <<< firstBits)),1+firstBits)
  else if code%4=1 then
    (ch ((1 <<< firstBits)+(code >>> 2)%(1 <<< secondBits)),2+secondBits)
  else if code%8=3 then
    (ch ((1 <<< firstBits)+(1 <<< secondBits)+(code >>> 3)%(1 <<< thirdBits)),
      3+thirdBits)
  else ((code >>> 3)%8192,16)
def ae (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>Nat->List ab->List ab)
    (fun _ s=>s)
    (fun _ bo code s=>
      let (token,used):=bm ad firstBits secondBits thirdBits code
      bo (code >>> used) (cb s (token%8192)))
    actions packed stack
theorem be (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab) (holds:P stack) :
    P (ae ad firstBits secondBits thirdBits actions packed stack):=by
  induction actions generalizing packed stack with
  | zero=>exact holds
  | succ n ih=>
    let bo:=bm ad firstBits secondBits thirdBits packed
    change P (ae ad firstBits secondBits thirdBits n
      (packed >>> bo.2) (cb stack (bo.1%8192)))
    have dg:P (cb stack (bo.1%8192)):=af 1 bo.1 stack holds
    exact ih (packed >>> bo.2) (cb stack (bo.1%8192)) dg
theorem aa (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    {ad:Array Nat} {firstBits secondBits thirdBits actions packed:Nat}
    {before after:List ab}
    (checked:ae ad firstBits secondBits thirdBits actions packed before=after)
    (holds:P before):P after:=
  Eq.mp (congrArg P checked)
    (be P af ad firstBits secondBits thirdBits actions packed before holds)
def bp (count code:ℕ):List ℕ:=
  Nat.rec (motive:=fun _=>ℕ->List ℕ)
    (fun _=>[]) (fun _ rest n=>n%512 :: rest (n >>> 9)) count code
def bv (b ay redCode az blueCode:ℕ):ab:=
  let red:=0 :: 348 :: bp ay redCode
  let dd:=red.foldl ca (((0,0,0,0),0),b)
  (bp az blueCode).foldl bw dd
def ac (ag entries packed:ℕ):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab)
    (fun _=>[])
    (fun _ bo code=>
      let ay:=code%32
      let az:=(code >>> 5)%32
      let red:=(code >>> 10)%(1 <<< (9*ay))
      let dy:=(code >>> (10+9*ay))%(1 <<< (9*az))
      bv ag ay red az dy ::
        bo (code >>> (10+9*(ay+az))))
    entries packed
namespace Board25662
def ad:Array Nat:=#[
  0xe1f31acc61bc49aa2d1944b358df03d653ff4a9631a7ac979bbc503cd79e31487de6472f822c7e59b1878c35896e296f7a3c7bd85836f391adbb2380cd138a1bfee1731d6e9731c7840800e3a778,
  0x99770df7e7320389efc61a89c2af7706565ca37e1b19c37d573f6782ea26349bb7be913775d8948f870924264bf19470aaba8b925ae0cc9e8ea4be0bf15388c842e166fd3125c6c786a75567d064,
  0x3420dd389474d383710145e9cf4341234755c41a3c6e5b7c3bcb26eeee2bbd4b598c6238bb936250d8dfb8b974399146f77745d80e5f192bd4a054dcb6ea190f640d6d2b55e89ece336e7b81bba8,
  0x18b0b9b7d70764832170e4bbe2af24c9a110f17515a19cf041dea3d2d916588e43cc8e4a93334c67096b03ab60a8edb3056a89fe10e885c42789e790ae5b78b5f46d31dbc6603201657012100aec,
  0x99223b10a86282df4daa4030a68484180eac7421ed0c7380ee026f92d993e46740d5f0437290667a8add8409c769b038605d823d667327783748f99919109b3c3ddfa9c70dc0243c4d483214838e,
  0x1db0747866e3225171c3847bfdc46520a69d1be781b35d648a093b88d2c5ec1a5df3bd35e88c5058ca7391b47bb32616a08d0245e3c6f51bb8b783b2912863db92c48470217c6db12387778f5c08,
  0x39b17187bc3aee16c1a9e62cc564520d88fa2fa0f3dd06bb8f354e81cc0dee263105c87dea0f3d57920fb8a3bcddc421c8e92234e24f0ae15cf937c81640b042f0dd337519b0c9c57522f0f1c738,
  0x7913919b80cbb658325547c9b33b00e8a130f635b7a9454689e14e69d749fe4411cd06e38b372f85c27cd31e4f924388a8443c3faf057626789c544b2128f1e73a24892407718988e24709740900,
  0x1e40c4842c203df95cca394f6e23e119c4d22390d73c3d8eca063c29d30af04ed2308c306062dce2eeec6e631e783f3cd11ec67c2348e9034308970732bd23477b2d113d496a1dae4b6f5ebb5068,
  0x106874c36e1b44caa0d0af834f126075030fc8ade0dceac113288e4b889916a53523a1b90606fe1e541c9ee6e0c703329d6809fb3a19cfcb8a4e526e126872030adefd28e8f90ca5ce26a519c4a9,
  0x26511808ba3ee184f2338cbbcf901c2720d8f2a78f3799b6089737699989a63d01196eee8faf6071036d94348e942f1c98cbc5861da0e5c6042c610f8793835ba7b0048823e2b1148518005a8244,
  0x3ca9d78c2a4562220f705a423c0e506466e2f577a43c9de0acf35a4ac814429084452210f427973c59c40dd4660308979498048e22b8b9051e2311186e977192098e3c33195cc814ec20c8e585a1,
  0x23d91a86f635599c47bdeb4f2b66b33298b699646321e8c024b72398f003a41ace416e021b8f0270fb7f13be99f3d41c24ba25b52678f9871026d127dcde38b07d7bbbc2d8c8c4c5c62891338848,
  0x5b3abb94aaa0e5041cbce486d8369972094047e23d0fc04be1c1e495d5244d1f97c4bd15e3edef666b26d3d084c32514948e82ff17c08a441c1e80e3f19eea74bca41c706144c915a82638e244e6,
  0x79d3c25c76ceb6259f3cf5674a32b16d8b685b22cc934894637d1b6070a672f7f7873c29c58c944fa26f13648aa39c9938c285e127812d088a2bc123079437dc53afc4c763a8f817b6bdad8a2c49,
  0x82f33a5764a5d52128e13749a748e2234f5876832198b4a104f82561108312188c5052026e922a8fd3915b9ace05b6278915687b41c1e88af45022770d5c57c272119dcc292f4778ef46ee3750de,
  0xa4b51ee8eb2286f4abc15d29123851bb0c745f72f6976ca363841ba8ca437f4aba42cc85e02da76522e0d6e0b3f59ba99d1668a73c19dc0eb85031bf8d144fa1e60cdf2838dfbb9dcfc7723871bc,
  0x31b9874bd8576277936c9324431360942e734bfa464809bf4df96f4377d912b23470234510685b3d89e60e2863b2df9638a5051326492588763d41b40d6468633b18f8b004d6226110066772b738,
  0x5842bc53989aa4c922a51506d6309982cbd630b0d2067030dc77dcdee0ae775db90b426e0eaf7678231e18b0c475a8a90532e7a9]
def ag:ℕ:=0x7cde0f9bc1f3783e6f07cde0f9bc1f3783e6f07cde4f9bc1f3783e6f07cde0f9bc1f3783e6f07cde0f9bc0
def an:List (ℕ × Bool):=[(192,false),(162,true)]
def bc:List ab:=bf ag an
def al:List ab:=
  ac ag 7 0xc86028841602b0e8c8510c4c03a18190ac510c6e66a1d190ac511806473348e8d4642b14460195cca63a351a4c856288c033439f4f2731d9d0d46932158a651180a8
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cu (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bc):P al:=by
  let s1:List ab:=ac ag 9 0x190c051082c03a321442130050c8511d0434d1d990a23a0a0444d15990a23b1d05022a688e4364288ec742b0a0664d10c7ac8511d8e856238a0675c2991043863e198c8511dcec74399588e3d140388e5c220870c7c33190a6511dcec74399588e3d140386f
  let c1:ℕ:=0x42e19d1a33a75539e4e66c5dd40cc570dcf3e1bb455410ea0c7cf567491e4e9cc835f5d8bbe804963f8b2abc47f0aff36cf043e42c7d76c217c36cf5db085f29ce0c7f86cb6f11fc124d39401b4dbcfdb37f735a762f06e38ddb5fee0e6cda9cdb3e598e37a730cbc47f2db5dbecbeeb99b67750f4c2c3f6f3ed8caacf91fb0c75200dd50af7793727492a7937c0157504084335af5de400306123e10bf5d00724f57c89b8e375e301440b000890abfe2cc810a57575d78be1b934c97930aff6f6555eb39410c8a5d2848f842fd76e12b304583d43538569597dee4870f9a4c70878bb0ec4aacbd8c490c094fb2e32f42aec19d7fb086257514f90b1f2a927d4634ccbd852f4ca7067d464cbec21aa780709306208c740f05674b0a832da0cfef05bd59d8422c1664e5ccbd6743a480900531bd8b9d45b83e59d92d33b85d32a2db0cb0b0f36cf2ab6763102473e4e5ace0c0ed458c60d3e0bbdbadf5a94793cc64f71e220e720cf2fb4831e06aa2046bb8683675451c1806b42ef683803b82a964aacf91222438ed4c9acfeef51d314b803b800c16592ab3e4490d1cbc674e890d1ad88ed4ef53fbdeb6eb8e37793623b53e24e92f7ba5b68387490de9ec4d4cb8c6d1aa37e2ca6f3965bf6c30121bfca4199da9492ef8aae19d8c31edb3751571aa2637c736eb7d698f1ec80390dfe39abb852fa135a732f9f52f307b2cafa1bc5520f703c04eb321dd637f2abfe3e5b85695d54aad94cd9f4b7807b8aa2026fe71ccb0b9116e7dd69c559d307d43af018b0ab7eec1c83c7b0e97b05bcd365326b534c5631df2e90f88f58ff8e3ef88cc97ebdac3ac80ab77690efaa9f5ea4a0586acbd2c6fb8217f3fb07bcf5f8a60d7c5af5dbcf29bbc443025314e384b3533fbbd741b5342af114aad3cf899db533fbbd53ce30f52cc31eec1c82c4c7a93fb0b75555793f92c386f0094e921834315b6d336e107
  have e1:ae ad 7 8 9 512 c1 bc=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0xc86028841601d190a2109802864288e821a68ec5a2b32144883a0a0854d218ec561f32144883a168782829d34762b13c7cc8512210c742d0f050541587cc8512210c742d13c9a3c140384b
  let c2:ℕ:=0xa9630cd0c914509b233367513dff5c77d6e40b0c75da3beb6594868c1864f990666e6b4d6695a4b242f7d14bd1b2ab0c721badbd5a6a6f4d1935e66513307d4b34d1932410d41fb5130874d193365d90846d202404086a6f46c64c4045193166f65559569300e0246026d61d7540e10bc865c52eeaf5df599604210bc1108865c3038aaca045420c05b17468ef5584b261f735db3e7507efa93a0c3fbb76f54fb66b73c43766622efe2cbd34358249c6cadd5b7588c1391d5c23957c020b984b4fbe4183abd4fee8dda32e308df7add74600011d52e5633528b22e57969595551635b3a737e33a80b94e2b73754bb3c90e8da73b094d8b7a6c250c302f0d9b5611834399b40bd438079c6dcc90de2efd0b7150865090f08edd302c224342da26dcd94f10f4dbc3b42fb0b561269c46d8bb3e793a730484bd13bc3a6318ef04f55dd3d53eed02dbe5559d39b3b739d3c43343743424c412ed2f7f4d3580e1824b3648e98e37d265ad895fa108534d82fea58c5da9492e29ae60b78b793193e13585b6310c47ef50acde4d88ef2c11698a46d94bd659dd35093d0abf591eb005e65d31bc64ef97560b79308666cf167668f80bc8031d41fb3a04395327d6906b7324c03dc5f8406bdc59dd496b396e1045a706c636cdd4594b1eb5649ac54d8f3c915d6290ebe60b78b793371fb632abdb87882abd35329c90c64d62315b4099a30c5faedd16ef243675e9b635b32cff6d1f2bbf1fb8fb7a0b2147c03dc5f596dcc7ef50317566d6c399ba737937cb77599a359b754419d7e3d768d7553910e330dbb69cedd58bf67490f978077a3736a7371f9969ccaeffe2db0cb3fcb1fcaefc013969cd16e931c851f00cf9dc5f5a762fe4c90dd53a257bae66d02f519d7a6d8d6ce38690a82f4946371f372720cfe472638dfe2f6ebddae0b6dd56f658c00113b5165b736627755f3599a31a32c
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x190c051082c03a3214421300ec3c1432144883a05885601d8e661218a190a2441d07a3c0b18ec03b1849a431432144883a1cc7a3c0b190d63b18486286f32144883a1cc9a3d1e058aa
  let c3:ℕ:=0x340f2212e6d42b02c30e4d30065ad8f3f5acb031755a155438007a8926b63cfb750afacb9557d8d9dc6f51fb62392f0e02f0e46b3cb0c47ef52fd422c3763b4956899b4d2e5cda115b006f50c7d985163fb426f6550c244a2cbad225e2e569a6f7b0c47ef539ada127b3c5d52a4b24aab983059552227b5e15b042a1ae600c03f154142da3756cbad225e2e69969c23596d9da50acb19cb2d72d157c4934c6f593dd4316676eca924e81152bdfa0744a6d6920aa6dacf930b45524ed8caad0add1aa4319835e612d1bc2e8d2e3fa34834c870bdf32708d327ce1c020f7213f49345b80311b205a1f6dc6d6ff942bc234576c5d157476ddf717c09db87ff37b65002ce96db84571151484fc63bcbb3da2f71947a7a93269ed6cfd2d6ddda9602daac31dcc296f6ddc63014aea8cbad24d6cd15cebb5f16cc2ebcc10bd5177d8d96f7a9a54c0b6e80b57c2e9c2ebc019b36ab5b39863062f92d365f3a92ebc0a750ae36e6db5be62a4472b3c4bb3d797e3163f61132ecf5e38650bad6cdc2e90dc72dfad01484b0bae514ad784266f5102f11942e35b30b1f8e376f79a98f9110ed36e36c36f40142e15a2521435c0fd144dc2f7136442714932645463bdcad1124c3b62c90b8ebafd5774c2a5ea4bad45224935b392942e302630d2d3acd63bf483ce11be87e1e40411b3840084fd34d321e581812a538311ba0a7762c4d5b588e3159396b4c6ff8686e42f4963cf96b2bdf7807c3b0436cfe863110d8b20f73493be224227b166eabfad6843655baaf28808e61b1ad03cbb24421d5324b22e84216f7adda368a69a76ddd991fbd45a3049c7d092d16e5acbd5a402f9e69b5a1049c5d124c6821a2400b9d032e5d50867195564dbda6856710c5d36ddd39651c5db7a545c45bdca63cc92c7a89233c066d0e4fbdc53ed1058b95a65acda5d319de29de01cbd233
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x158c310f5cdc61cbb25267d523834694452158eb0d91a09605b524c1653bf6e5ce42388d117c97960c72b155a6828881a2f6eb6d1190afac353272767d5b4aba0f835630f7709a54e18690846dd33250ede5ca0c68835adb1cb5ebdd3f430631231cb434417c936eec29ac1cb93749320c4d8c5dd27284d89b93676d1c3c18953d5e96534b0f60d1cbac6b6e2a4dbb4298c1c10846e0f548cddc63096e8c6a7dcc60df65493cb2829a791ed425524f209d114c7ec31d48f3a231ea4b3dff32b07bb672560bb8f641cf8cca2b92d266a4e4533c62521e8c5b83cb1b3cd4a1e56263ce88c7883f89acb6d2d5acfcf4b6dd1e88ac7006f732bf9f2e988283cf06826288c7b6cd1ad8f3dd1ce45dec34b6233d46b07b18a76d917719135ad2e30b07bdb87c42058ba54910571b0f76382efe4b8d36b5a8b879e2d3914ba0986b44081b0d2ff9b86b660bb2318d96d189afa4c52dad2ebb4bec1a02e3d9324c6203ad3284d2e6b708e92c9ce72f2ae33ac7ae220df6c092e625adec32db21370c64b2e31026e79e10bc8ad8cbc4dcac01c2cb0ebca1378b7056da17bf04903b09b5545adad9ac3ad72ea918b6332209b26bbb555be48b711a1fb1746ed4ac393ee3826d8ad1517cf0abad3dfb062fb220abb53485a0e1df5602e0501440b8d093c32c5f3d44d0a959650d8e370ab32398534e2ad4532338073d3aca5b8e37746c266d02f502ebe9dd330b30065ac64ce51eb372745b0cba57ced2eddddc4655b545aa7d68cf03711eb99b46bd440ba77deeab9b717756d2251799a93a733cb973bc7eb8e222187923c431dc88b1557d70308ecd1b74cd50790d09b26bd330470afbe564f4cee998ebad55531bc89bd4b45831a2c07edd06ec001155a20e4fb2e30cb3807da32e3a4c7d030170ef4cc187ed9964ec37155431a209b
  have e4:ae ad 7 8 9 512 c4 s3=al:=by decide +kernel
  have h4:P al:=aa P af e4 h3
  exact h4
def ak:List ab:=
  ac ag 7 0x190c051082c0561d190a2189807436188c0c856288a360218e8623032158a236149146a30138743132158a2431b0c56a2e138743145190ac51218d8533513874311407d14642e158a2431b0c7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ct (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P al):P ak:=by
  let s1:List ab:=ac ag 9 0x32180a210580ac3a3214431300e860642b14431c51ccd43a32158a230108e66b351a4748a32158a23014ae66ab51a4748a35990ac51180a673348e8628a359aac856288c043b99a492441d8e9146b35590ac51188c064399a4923b451acd5642b144883118089
  let c1:ℕ:=0x4e3a8773d60bb8ca1c60bb651147e77ab8cad4a2e2cb43878d1f9d013e4843bd272831cf4317c105c1255204cc313339db6c0d579622717986a3c0c4c1f07cca5a51f9da10c68507343b4e334bca50970c52ac78de94c9c1cd12da6e06f56dbe7c78d21eb014db176609cc311a521943263c431481e3c687b40626cc13a519add4456c698608d4554c7ec69f6bb4d2e4d9db255f154c4d1a729f0d2cf51c4dba01a5206cd0ef2831a20d440411336d61ac9ca6b739ca1e883cebbb4bec41ca5d68edde8cfece81b2298cfb69475650075338d221d3956060e5875919f530d0b313582ee0bec41cadb871c2089bdd30687746f52acc4dd2728c98921d764b46441d247289425f50b2f232b233d306e04d7c8e5e57b67a0d268b5165e27a314a96131e362575323d344cdc1b5484f47bf509731601c256f3d11482c352575177af4a90478c7c8250dab21a1cf47ef53faf49ca5a688beccad84da12a5b009c97c15097c8d4e2c60e846888cc6c92a3cf70737025430a8e96e4a9c6b24b0e97660dd41c52269552d6b46908cabe0c62688312a2cca5b53c634c411fb106fb5110f196a6a6e32969626f841d48a1ca2b244cd896b431755bb8d36a4a9cac9588df51654735d45df9b5cbd44734d36b56110c3350416b46520b2666f2902f522870090e3cf7073e47b5c652d073183791ed7317f4a90730688fe6828614d2f10f3dcf6c68a0690c4a8b2c13e5d57ac3059881ad4523cc60d28cc5fdae280f7732a303868f6c48d4ae5de5988c4bd4b1eded0ec82a41cd4b3d62f23b644dca9e618208042d150d49eae1f04dca1c34be28343da0960ebfeb015fd99b40b0c5d996a00a3ba30eb105c15a57962da6e32944d00f84f48f90d329e61a05856365b07381b
  have e1:ae ad 7 8 9 512 c1 al=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x32180a210580ac3a3214431300e8623032158a220d809c3a18190ac511888453218ec6c1e37990ac51270c44629d4c861837990ac51270d862230d10c5c219bcc8612b1449c361888c301a9710c6f32184ac51270d862230c02b
  let c2:ℕ:=0x370313760969b3563a38db5b0c58deb7f9b815b5b5e5596a8b98cbc31b017679795dd2d3aeb017431a7bb0942d315b20106093760831254eae5831513843c89e5388dd6bb6444eedb00c48162bbe8f2ce0ee3f90c738cc5693bb7a2c0d2de55944038c897c3e648ad143f1ee127de9a5b5db20ef29b1139ab6177ecee5c2137b7f846d197fb9f7bb62ecdedf9910ac2610609517699c55d42fa2c8d5eac14cdedf21dec218d60c7c44de9a5b5dbec4a6e35c1b19499e177bec4b19d72e0aa8cde7d6dde393828bb3437a6c1ddb371163a4ef9d4e8aed9a130e39c369306a2b37b7c80a565242db2ab8fe79a8ad6d82471b38a34e61e2c86b50c81f31624a630f0c81d2968554f3d223b6b3a4e2cb6208833e2d46c924b2cb34bca5a608ddfe659fce204d8c554c41796e0a083f91fbcb4a8b3288acf3df4adfce20d2f40d111e3fe2a5a13c7f8a9a01e36a34b66b73063a5981b120cf29d44f3dc4122b6f474dbd16430cf3df2bea2da0c64d2c35b2484c9c5f507ec320cc35166d91fb06b8ca1fb1e3646722c732133e41ea33ca3a4aaf532564b423e4b829bc43fb625919cdc7ee336c73dad9d45844399688b2c4dd4134b2d1f9cf3dc3534b28c7b164a2d9d45cb22b3a5a72b717c4c322b1ab203ad4bb65eae35289659978a20a229a94c4fef9241599f14b2cbd48d377b3d63178589a336b75052c7830fed3160b2db78728a2b8a91e8d3d4a1b06135eae056db189b261b52b8c6ed90eb6a4d2ca160608b1c415cc5a9ba632a5329e018a83368664dd3e91e31375095b864677a89b1ebb8283cf043aec9d46c13360b683b806200130d58ce56e013c280ccac65b564b4c6f956e79c093336c0b31cdeb2cb3af0d4b88e9fbf628211cf504d1e8838e9f063a004c1cab8281886bb6c18e9ff028ca3a
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x643014420b0158746428862601d0c460642b14441b01389244200e860642b14ca23111ce66027124883a180a0c85629944803111ce7613017eb84e24910609d32158a651200c45023a12c05c27124880a4e990bf56299448640188c250238a8cd
  let c3:ℕ:=0x36cf98d6ce2ed8cbf6d9c31f6b75b168781456ec06a3963bf4147ed78c3071dbf9834c81c6905b2ec4d8c21a169a01a769fabb718c1b0353307e870d2f0082d8095d5c671d4502f2a09be1a374f8cd42b063ac6ae8edc54f494d4a91030a91cbc7683498468d4abbd03c6b41684c38e70e0ae8ee286c6d8c630f4958bfb880622f9315b4731d52822c7f2bdfab36233d3be60b2db7841934c3891658b340bd464b0c78b8d70efface01f78d0cf3e1575f8d671e3641450f2c6155d9c44398d88e2ed6d8d4388091dece958a2003f56c0f2794839e534ce6fc2fe19417502c7a02f15181b30c343430a0e6ca6fd371afb3863209ca06bdc634d02f5292f98246b26bb2274dec74fad3a006e79d155cb5a6d9e437a6d4ed8d10a2a976ca6e34d02f5176de9c83450f217fa5b3008512a83d9f75ddf5b0d9b237b4d47464c4061696d3515329f4ddebc82abdf74d46dc5f0860972d16d6df4365dd1860acd3a8a00b0f60d08ec56d4833962918080c433b15b42168df572ec9dd13bb02367de5b0e3cc8371a920002c5ee7b50c68cb2f8fade64a8c3ddc8cb35bb11b8fe196b40b0c3b64b2f216ece901cc3760a2ed6cfdb50b3791368d6ed8efe98e96990b424c6fb6b1fb7b320ef442ab88984206ac68ceb5211a031fe83549f6731ecd11311233bdc77d176d8d1261ed42af88b6bd496b6e3e85a6804118b0e66e6ac21448375380bc21e55693d481b9b4e9dae2c2824340baa0c7796ed88f796ece01cd0c8d8d493220a29f86f2c5d38b085692eaa5b46c3c5d2432cec430a6d6ef795d303fe6389454d6d39404c44c42d23dbfe6c1ac44c2e5c2d9d20e312435bb3966ad5fbc33b129baee25392c9ab22a7d333956eca389fa357af57ef4437b318c1b4d5e1584eb09e5e5942d31060977bec4b19d72f96fd29061
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x88b9f7983c0612d2dec6ddf0353e643065b602aa576f3b1128886951078e8111e732c390b69592f9ae6178a75044935d037b77dda34228a64e024302301b602c05a5a360cbdfc38c6c3f9143623313cf7f6439ed96a00a5480cc2ae21a331492c3a7a3113042181c996554b73ac1a9203e8153a3b0739f51898d4ea4d85e563163173936bb0a3513c6b8e430c99b0f32198f7e3b035db7a62d6a682d15db579f8862992e61dbffc23579faa531bf54d631f90e80c2a4cf5c0548fd99f5495e18b6029cb2c882377d6a6a9a4700db236296de8cebcb1b795df6a9a0d04688d9f46ac28cc6e0d2371acd184534ec46e6339d364b8bb24b8041ce56c92d92d8cc298a22af375ff3b42403203c1b723bace5b7111a7770131baeb6622554b4b19dfce20ceeb5ae1a72dc6b9c5bd4424bc95e88abc92e2edc212dc8ddefd94e024f92a5631d2ddbc729b2fb0e44c05c1696d36818e658ce98deed5d529550dda52d693b011b7cb82c6b20df9c7916e7d9f858ce594b56cef9c6d8a2c966149b08f13952342368f40e0a719a701b09160de7c7ace907b62377239834fbfa3a4f2dcd4bfafd2dba7e6ae60deccd0db804f22c2218e7a002d88dd313a480fa1c8e21784f1103ec0cd4f95deb0c771938b4e90b97e63e5621785bb08e1a0bda7d37b473586f8c4652f3dc193dc588de1ce7937bdf5631d72c5d1fb396791ebb0be6c0c9320c7724f23cc618e1cd20d10ecd3436e3a4e18b309384364bc55e2e057638e4326074f8ad02d3175b8b4e9986e0a6db0d9b1582be60b565b4b6de1b0176b2ee3a0b6c54d1d824d4cc15cb1687f8b64bf17e83002db4dd6d72fb15b502c093e8f827a502cc97756db34e95aef843ad3174c8d197a490fa0f8ad76c30a6ec23cd6d595e18b6fd7b6718e4fa3ec9dd825b4e9385631cc69f143031843b678beeed0b07
  have e4:ae ad 7 8 9 512 c4 s3=ak:=by decide +kernel
  have h4:P ak:=aa P af e4 h3
  exact h4
def ai:List ab:=
  ac ag 11 0x643014420b01587436321444130170ac3a321446c20e28d4561d190b8511b0848a2b110763a35190b8511b0a58a2b0ec74180a1a8c85c289106c31a290c561d8e8306a32170a2441b05063d1a75143b1d061588635190b851220d8283268d14531d8e830ac4ea18d4642e14488360a0caa345100763a0c2b13a8635190b853289106c14197144d8c2b13a90c31f8e96a32170a651221006c1405870
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cs (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ak):P ai:=by
  let s1:List ab:=ac ag 9 0x190c051082c0561d190a2189807436188c0c856288a36630980b8431d0c460642b1446c411a8c2602e10c743118198c856288d882b0970863b9d0c4606a33190ac511b0e6612e10c7431180b4506a33190ac511dcd883b0970a6431d0c05023039a8cc642b14477361683094b097074301408cd46933190ac53288ee6c2d060cb
  let c1:ℕ:=0x25510a73022eb2719aa7105d3a41ec091b0da632ea630e234ed9f4ab018371a93add430f5a9dc4edb3718bb4cccf1b67c02c04436e8caa7119e44cdc148ec808f1b68286763eb69ed2d02827c1cc0553d262a096d963cec4729b6ce40ba2296d82cec4739836822965b82bcb375c8c782cf196a3c5a1596f5bb9836f52d474c021448a6a8e102461388169ce71106b1ab6931862363cf02e36a92ed085ec5da05749ac421892c5d0ed8b46b2f3e34952c678c3ce46ce688c801eeaa18780a1b39100135744cdbd8f3aac4538d0ed9e5b18446c0b3b39b244cd80c612c67175a4c0a8fde9cde8dcc8d16c7ad0a0bbe589daa4a6da938e52018c47c02cec45b54eaa73b1118495c0a21c34ba636f6717bb7abc4439def8d3a409e2d08d13d97ab3e2860b98684ad08fa298c4aea4d5d1a9a48ce7df482c42a6149ad95659ad2d66bed6bbd310d2d38a2c92d1a46e8c4641574f2d2d9c769c0198f7e35db7a62de832078a467758511bc4103c7a446dbdc45c8e29e9b07671030c176de9e82370118a09066138bed4f7bdd951370743532c1ac8bb9ef983765c2c9ddd6bf23be61d77b0e3696b172d34f01c8cf5b6021a4b444dc092eaac44c8d445137640966bef3765457230e4e709844c440805825a46177b3a40a5ac8a9f11fd950b1f36bf9ab2858bcd334342c473ab59c5fcca32d78a7b7310bda37534228a6f4be4b62b10bcd3312f2827531423f0b5bb7650b707d1d0e185bb586fd25ecd0a12f1af952338bb5bb0e5eaa708d38300a62717f35056ee5ad62f9880c8b1dbabc70fed4f1eca0c0ef1d8dafcdffc817bb105722b63bf10b4ef1b5acf2ab6602014c4bc92eed2fb54b28b5706c3a22bb69c4446d76cdfffc2f113d328cb6613c8bb883e84bc0740dedc0768ca299a4c21c319
  have e1:ae ad 7 8 9 512 c1 ak=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x643014420b0158746428862601d0d8623016990ac51186c2602e134863b1b0c4602832158a24016878a33093492431d8d8623014190b856289005a1e24f1461218c4602832170ac51249005a1e190c243188c0508a32170ac5124900752d0f0aa
  let c2:ℕ:=0x111a2896984b983d6b6a274e5028d36237ea76907b2751cfd2d1961bc66d09a96757cc2e8d34536aea47938d2daaffcc1ee20d3ece9ff3426331eb96b4fb4230ff321d7323883e4b423014d0e30de29d06da2e5ad3ec2cd3ba9b97788064b792f01423e4b0cb9ef22bc0b47609d161afb96b3a506bd1ce12fe6ef2c6d69337ff0e3c80aff0b173fbbc093b841b07b62377ebb882ef41bc6b906d4cfeeedb842341af022ab8ad6818ac3bbd7bbdc1f48404f06c66c1cfd0c81e08aefcdd7c8abdfcdb0e0bfe42e70c835cf5c641b06d8cef2c30bc1be2c6ad1cd9b210a2106f707cdd7c5cfd06d0906bd1cea8f01f4b007703c2cda13b12697f34ca80906bd1cc8a9cb6f1ad06bd1cc8a9ef2f34e71380770af1b4fe634d3575e8ddf6de4cd0d39e16e9f379f4fb4737937db8c321bf625741bc1b88c050a12caa14bc24e218500762ca6c91aba906b21bf69344e628719c1bbeb80215b82426f69b66b2c5d77b7abaeb70246baa43409eacdd7ef96331b620fa90ebca7238c370afe4b9a5fcd3633616eabf68c1ecdafd8cbc2ebdd9013596b909f6e9cc0529b4fbe544177bc23262478700fd028b3f5400c613c4b444c6140bceb848c4eca8262cc089d4146a09d221790730c5425e10f061d41fb0c4f1425f213f8bb37b717cfec309388e83c43e63888db086edba0a376534c30f18ce8edce01dd93d62392cde7f1acf27101493c2c36fb5cd7ea74ca1bd20ec3f63f0b8963b5d0934d2d6f700301cdea10d2da13afefb0f51b56e9fb07012db3807683fad1b6330db42b47b0ca8bedc028d34c91b1651c18d41fb0c4c4bda5a0f252d302fb1e8d3c46a91ba1dece902444b58830d294b666c3a093a9d073cce6f42e8202c43c18524c30f196a3e6792a955bd024e92831b37b52955bd576beddeaddcf784211e1bfb028a739773c417666d1b3910576f454c92f95aa68b11ced04a16246aa6d6ed7634642affeb
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x643014420b01587436321444130170ac3a321446c20e28ac3a32170a2360c8ac3b1d0b514642e1446c21558a6441d8e914642e1446c2d14cde6b34958a63b1d228c85c289108636168e86f3594c763a451a4c85c289108636168a9
  let c3:ℕ:=0x8454427e040c2f2ab593b66795931b77893c8caac30bed95bb0bff756935c80c2edcda9e935dd93d612e20eb88e500482d8ca22166de29ce935484435d511ecc01a1883c484e0bffbcdf8a94f369558e935e206d744475ae00017ce2141122482ff835f7e1ab88046d19843a2af5d295c2e1df65810a368c861c4dd35916a70b84f16a864812211faa9706993801a124bb244cdbefade8572ebef7d282c6d33e44ee21d6bc8667eba39679e2c66c984bc898336359b213d7719b262d78a7b453544386954e92cb90007e053695916e7ad1665a824029521c3f5057ac3108b2655c3c87661d353fc640e93e46aee1525411ab6e4493a11b83146f22c8933509216c366d2630f4d96b5b33a74cf9cf194c733111d9e3a9b59b4842885e18677d3e718f31c8c8db9772cb903a754db0d9b1959464f7aa6edcc2c5cbdd36becd0ce907bd351cf92d31c46464bd2f22ff12f754f68d214888885e1985d0904061c9745f1a10ebb25157476edfb252a8ac4aa4b2e81329f5864db4e31c47a37daa5e196b13464f39652470b775cf10dbedabe97246d7fcedc8fbcc44dfb58c8592943cf5cf28f02e12ee10f398cf993f206d22ae12ed8dfb493333212766dd30be54d4ea90eb70490a9a89eedd213fa5f386ef2db0e2addb732a48b440cdf4a299e1086dd22b95b1675ce2b62c9005924642af5cbcf4f8aadd30b0c0eb48b02a6632f0c2f5930eb135f841f3039522a7a9b460f384bb60065efb5ffb48be57bcc297c7e134d2c71a169582d38b3823ec64146e54dffeda9dca11b2eb936fec300ada71d4431e88cca823db38143398315968bd5ca50502b6b362ccdd0c650dd0c72a9d16874ec230d31c30c666f53becfef9ae0cd4b68d11a13c4dd0227469890537512bda9dedc0bdbabd21ab193e394011e62
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x23ba228225b39bab2201087b98370ce6b173b3033c5a8c0cccc5ee58096a793dc3ddc6d3153465e9de73b5b73b11e54851d16c7ace51ea044d62470c6508c25a8355a45c6c8b221dd30574b23aaadaacc03a3114cb812c917b574b1c16a77009187a5158d790cc15dfb3774f573b51799c8f93d37093946d9e545887e8c21394791165bea96ec2cc82d350decddd832f32604d65bd6ece5d69e709ba566d24e2106b196d0b1457b3985351817bad4ba29bcb2c38e610e79b42f519a5b7a661105b4de7f26c7ad6ef5539709de9e465b277566d20f2110c63138872c68dabe8b11028e3a7e30cbd83579716a4bd69659a9115012ca2ba35d10673e20f772b2e58c2ae30ec090dd1464bd2e3c47a468dd55444d54c0d413e213b4795d6de4b7ccd6ccbd213f5865aacd319c44de142041132f5ddc4194636cdf60ee10848a3dbde94c8717bf0cba4c76230b37774cc8935db7792b353b3d805f1b90a3806c97096d75abe92130a35f36e60124924e0481b7c553d7731bd3e45d8e39203864ca5828dd9241a4952136fb5537665ae84311ceacb32695be48964f5a2a21c45c0acddcdbeee966ed359ddacb633493884e52b3bab456d2e3454837f5cc0b01e90143adc11c6e045762afdfc641f81925333631b9e7b606b32e890f0744e9e648ace9fbc24313393061bc2ea964b5dbd67233a7cad92d76fa2a93a7ee8ec6a94b4e9fc5ed5c390353ef35c33d6fd7d36e194904072d4953583af40cb3c11f9c9c5e018a7e888076bc339a3402f6ae79fa218c59b04eb6fff89350e04df7b1aa58efc1368edd5943108a2993bb15dbd6863a494fcac6dda002c5db2cbeb539b0204d780704171fbcb3807dc0fa3a7177fcf6e1e73debcb4d3257cac19253d60ebd032a505cee5901ad52159
  have e4:ae ad 7 8 9 512 c4 s3=ai:=by decide +kernel
  have h4:P ai:=aa P af e4 h3
  exact h4
def ah:List ab:=
  ac ag 6 0x32180a210580ac3a1b190a220984c05c2b110763a321446c38d98c2602e158863b1d190a2441b1046130170ac52a24ec753a1b4d2cc6428910773610d676130170ac52a24e86d34b3190a2441dcea6c2d10d29
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ai):P ah:=by
  let s1:List ab:=ac ag 5 0x190c051082c0561d0d8c851104c05c2b0e8c8511b0837e2b14c883a4d198c85c288d80429df8fa742b114749a4863cde6632170a651218da6c15010ce
  let c1:ℕ:=0x2248a3a70f74f9ce2aedae5847795af2edd89800c2c200ded4a5b33f126900a75bf1967076428e824002617c1a3c268240017ae0131b2bcbbb6a6384435d645c69c108cf7991405e14a7d944c43b67996cf3179385152cb2a5457786c05645f0cbd233435117cd752a5463dbd12bcaad75441a35f3040e6d312004e7e2239659370067f190253254bcd313a4e95a64be2596787caff10cb723866933cb4859bc81ebb872ee1ad001454b2e8ed0d966d3f233a404c41b9404b064ec92cb04d6b65d5b25d9723193702f490e999cec31de78f59d546b70c85bbe2475b4c3814ce52387d376a2bc8de1deb8488c6fd156bb877899793a01d550d31bcf682ceadd9b25c2d8c31de2a250a33ab213d662b5dfa489f0eaeabd1231b0f8dba0b2036fbd73d83768e2247649511ccf522c88f01d208dd7b570e2a214b55dbac8f2bfc4b0e390a31eb80511906f4a6f22fd9e3887a6c9ece4c44e92c9e2e39874c964b87790e61a7bc03b4c24010c1a4b4310a14d92fa1d174089029b20968a08745aafc8ee16a31343ac32f958669324bce0a3d82e3963329092b3510d2dd338bb86f234543afa1e20e0133a494e1d873323153b08abf720199e495c8e3428ee1dea024b618f2bfc64311415f32a543e5f36e430115d265257ad98a41039718343ddc0ebaa756cef9d7cd113354954af420b072cc6e01445d568552fedd56bd0ee479cc89cee0131bbc4c0c4af553037d3265257a0d73b506b19f5b92c0339f54821a573b88b220c04b6b333fb4bd985f4cc6dd0384971df48afc1b0da59671a723b8096545a96a98c49ff8c87c573330bbb84894b5e005ec68d4b5c75bc10f8fe78cd463331d3dab59b8ace38b412c82edc5b2f0735b6f899ce01625f3284f9c69e392c359bb86c9873
  have e1:ae ad 7 8 9 512 c1 ai=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0xc86028841602b0e86c64288826130170ac3b1d190a236186d66630980b8582b138746428910763624ad66a30980b8582b0e8566632144883b1b1266b35184c05c2c0e8cc64289107636158e7
  let c2:ℕ:=0x92fa588e60da980d1854d94e02c92c02666c5d63cf0a32f68904854bd5544091ba328d6a213fa6c9b73822f6d6c617e73b04b9e3743bb66d74f6241630e2f271fb0c7525aeed45957b2e710cc7177fbb75858f590e765996766d514bd96855a92a1639b54595440290a39c4e98ce6d1b6a4dc2bef9476ed1630e4e246c593d66a60399bd4174837d017ad7354329628b8ff0d183c50b7a8571ad28d1126304660144639005b892a946c456ccc060f0319c50915f64930edbc7665c11c7e2f27713fc50ad9946b63cf9b52d0446b17588dcedaa894b55001aa30b0a934b4918596ac606c72f4ac0289855eace2f4ae6d52185fb4ad85b045688e3ce807812c1cda83d5266d0492b9e6b0f2c3d5255185ea9284544297e185492d549552d4c3c03513c8e83c7b176e91ed2a4f894a3545688e3cec1a991dfb4071d16542c8e1e796a8d3bcb49284109552da9352242644bb6515ce6d580d455b30c34936fb575793cb52b32634d319dd1007e96a7864980db53cee3213ffa649f9654b470106d407d1a93372358405d16870eb7e4732a5f979f40a795d6d2bd74695e5e01cc617e5e0013b75b3965951b8108e1c4ccc2ce50ef7bdb87aa5a96033c174b8c2ad1982bd272212efd645492387deb420df00f4d748e1c5dc0301589bfe9525cd28ac630c91e176927e594ed780734a608849ef952ed791668555966b9b7e14674d474ed0026fa1ab23c0a7a8bd4a377555d6041a74ae155073d9fe173be0ba4ac4ed26615b85dff39b5481289224c87f0b464863e793947af5889dd1956dce2277520cb8e30fe1fa6fd575552e3466e6bc831ed134e49f9dd22394c9f84636f3da92eb27d18ce29f43979504b21ab195e01e30cc8de8dc851d16ce5603f7b842e3b476cdecdc44e34bcf488d22e2afad
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0xc86028841602b0e86c64288826130170ac441d8e8c8511b0e36130170ac431d8e8c851220d87235998c2602e158763a3214488431b1057d1da3d1882395bccc642bd4ca244218ea733615850
  let c3:ℕ:=0x2c3513184b0890e34e4f215a2792d558240400f39544549555bb5942dc0c2af1ef22a4ce8bd4fbd67eb6f9f5f330bf4ccf13bdf0c61303445dafdf44abc19bbf81474bed7ccc0db9852fb23382404b14982d567d374beee182524f2695eae49b55561a4b0bee30c1ce094ae0aed4eb189378525d8f355b5b5744aeb5f4b5b4fb743575e1703e6ba354481786173b44577d058d490732c9f691b8298c37b234f889fb3531ba3f72a79cf3573bf822734a976ea9b5a986401d9a344198e8300058d3ccbdb6545c453ecb0f5b986155db77a2579f4c61930e935050a193d79858d52d08df90a1930e02fda95b543806ca935df9cd045b6e74ed4d8efeed5553ee5acb57ce0c0058e19764dedd6ed6cf88d0ccad9743465e9cea3631d6163633188bb44738dfa0941379f8679cf56fd351867c381ea7eb4d3c426477db90d5e7dd97a6d8d6cd5d7d5e7c58e19bb7c8f5cf1efe2d089dc948add9d9596dcd6ed5e7c58d558653ef62cbdafb9b5bd831f555993efa100e62c35559801b73db7782f65f98cc13aa6da34e99a8d36cfa9b8eb5320df41af473a36c2fdd4b2cff172fde579fc1b466d3123efd1b458e8dbc82b177f18195d9d368d963b5320c7cf35bbdebf5b73d91c88e9f443a35e01e58ed1db2f34347712498efd66f1ed3170afbe4eb58006dbcbb5556c08396528e015c37753530d60c38075bb0c770a32f470fe210abdd4c80ea4e63fe6cf955bbbca0c23b66daea4e2ee8d96316878362152e72d492a6012036dbdb87def23bf7ccfa223dcfccdddb37126155458ca92c33cb5152db658cc21b24a310aa71149993ed5cd526db705b838913a4149385542f581155854bd614f0319c45d2cb2580cf089e0ceac84e28b1a955163404b1e152c255e744bd24382b82122418425404bee70d88cbd75689163cbb7456cc88bd7555510ea
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x466d157ef44efc49fa5660f70c301155873423c49fe02f74398bf5d11e04746355544288f529bd6e4340bb057b87555a22c54184f0ccffad06bea8c5d45b11347346b6ab0153555ab92d02c6142dc0d5e7d5ef13be10df8c8a0d7e29853435e3a5f3c88ee6163a29b6ed64bbf6c164c02d9556884155163b651af21a858efdc447502c3a6130087117e90dd5102d66e6d0e46b01666da92ace6c96872930bd44f9b6ba277150b2cf6460eb6302468d9aa930bb677ef20b2790e08df5b4f71a25c0d88c2c7821b0e6d2ab0c0243881bb7d0caa6f2ea8b8f101833987b3c89e700ed259b841e1e2a266d29411550446140599bda2489112c6f49884fe9c8a266dbb4116e7544ef48d19a0376a4ff6531a38e9f8e37b63664c4cd8f6f80542d30d516c31a36e1cb27ba246116542cb09868d94de1c82cdfbf6b4c30e1a36c36604555d0caac68d1d2cdfb89468d94de14d78a491afd6fb8e9f2abfb59949ac41ce896fbde7e39b6fd44357444c99e13c824a48061b7490fdafe9213338f85aff6bce62d8a31b8022e8bb4a15f346153e832046e12852750e7d38461b97bd9a26d9f866d26aa458d71186a9554428902c658c446413c376eaf2c76f4b962f5414062992f1adc8f08e1950b9b5118977ef2270cbd616157238ad6852f50b9b61abed4d3158b98bf6e3786ba3d1c7f38f0fa1abd9fbef214bd85b769cebeeeed12bd9e9e80b21950b9b78f3d59736b1bbbae373469f8b020da9a6546b31ac0ec02d329ebed9add36795c4bf7c152574b1e1a086542e6d2cc8575657cf0057c3a934c79566f4bf6c03c837ebecf7fda99e32c9690272a015e1ae3b0424f58b3230bff2c866409da5b00f19656d7ce409ca805545ceef026ebedbe7dcdf4c4564aa58f299b6d85565cdac6eeeb8dcd0737e2c28895d4c20da9a6546b1210a671a93
  have e4:ae ad 7 8 9 512 c4 s3=ah:=by decide +kernel
  have h4:P ah:=aa P af e4 h3
  exact h4
def am:List ab:=
  ac ag 8 0x190c260288616430110c2510c4d26430184a2440c6c860265a4c2512206464300d85a1e0a9a4c251265106331998c8601b0b43c6930944994418c5463b21806c2d0c1a4cc612893288318a8a864168ac466933184a24ca20c650180a88a
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cq (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ah):P am:=by
  let s1:List ab:=ac ag 7 0x190c051082c056270e86c64288a2602b0e86c3014190a24e186ac3b1d0d8501d321449c30188ac3a1b0783a6428938763014ae85c268e8626428938863b1807853b59709a314e9d0c8512710c76300f089
  let c1:ℕ:=0x9c5cafb2fd0b6e3147458de01eed0e0a75351b27e960bbeb815bbe6a468a9bee4322564c93e14b727e9b25bcc8a4d43490404a10dd72413fa208e1e55fa6e22ac91338b582cb6c6d242a042a736ca52a6e22d843e727e9b250dd0360b2db0a5d92410685a670c9526b25740c0142b4266a9491493e8411990a789651c4733807633703d61137db883ef588dd12536a194b952409dc8e12dd5e6b4732cb374bed9d27b7130e99bd40c4dde6b0006b6b63165bcbb635d1e84dd14b9215b42b000834b10627e6fb0d919dd162364b113793f3b044c67173f0cc7005e431e850aee5dc1ae6cded9db5a4331c355e4c164b7441ac0359d9025d53c6152c675b8010b325560bc11b563bf5e4ccf519d42b724103cd69b82db92004454195615675bb59d9c1b1c0c5c4c9ecb0dd15b2cb42b797edac5e4d88cb2dd1aa543743100e84413a92d012cb0c50ad15744017937579691ce2105989c1231d4706d589bf903cc8e1f52e0b6fe992627193c582efae15022084d63bf006a5e4ed4006a42b34b2042b0c44d664aba163cf255e55a78965787f2c340c9acbd3f5e5da44166458c41045659ad5011e8dc6df4a2608618674cdc0c62ff99c46d0434b685e0033659313fc8dfb9650b9f5d6edd173493543952d173786f194dd53c77ecb1315250b635ad626f258d2d504841855b9d6f992d362350bde4c8755520d42c2acdedc01b094b3441173a64ec06c0c47ef5242716932f2755680849ed9cc3a80b627b7e2f27aa586e55901a776a97239a759b1e1667cafa4ea4d62e0281f0ff13a643a1906288aca2e52fb127c358c7cc58c7e86edd6b24b087eac82a3b80637a8a2036ac8bc9df914e69664650e67491992f278c713d41fb0c4c92431eb68bc89b686cc8d16ec96d6a9f8f92d02c78c242d1d46b0b3
  have e1:ae ad 7 8 9 512 c1 ah=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 4 0x190c051082c056270e86c64288a26130158763a188c0506428938802d0f106602b0c050643095aa24e22100692d0f08a
  let c2:ℕ:=0xea4110acd2cfd173b840b6467a2bfa671bb6e19da2b1639b58ce20b0b3fd0ed92de4d9a98b8e8d197f5130f32f628a59c5e14e2436b6331632f6710067560e92c6ac831eedb80a3c6b9c5d963bfb8e64ebb458c3829d424ba2bec3beb815bf64a93e1b421fa4028ad69181c909c5c4c31136fae056d9942ba2be2825c4c412fbdd59df4b4fb595f194dd0dbda4e91b0f58df2f5e65dc01ef7b1169bd4598900676e2ed9c6433ad999c76c5f50293a5c4e34decda920df94b3af4217fb6bdeb8d3fa48d5049003d2dae636ffcc2e81c0ea8e60fef99faf73104f9793163883986a402714b62ef0edbd61bf648b12ed5543b52891b41000d2d656a4314c4fee90df3acb168d488b5234fe4dbd187d922c4b773ac9155bb438094e243465c0c62d592a5467769006b4caf56cbec6981b75b768630a4419d66458dd6c883861e6b58b4732fb0610572d99632f1350ac7b25675b4ee11af517341ac7858d39652e6b413f918b1b458c38019d21bff937eb883ceb887db595f8645a1d8efcb6f6ddee1fac1ecb6db4ca6cfed318898595f5cbd334d40ec650a49199555fad853aafb2c45ef4c5b4e20cde6572d24c414f321877545a1d0147e72a5550eb859474c1052e8d555f6c90eb1135486a38bda6bed1cdf6e19ceb6ac44c578fee49a056c8031e4556eabcaac32f20dfbcf9da6d937b7de9c37950ade50c6637b20b3309199713e34e931fc5e5905a7caff9803a664612c15b0a4aae62dacc2d534ad1cc091053b138bd19bf8eed664411b51dfa7e8c2de4fe6dc092fea28b6d9dfa648416d330be2b6b008a4ebd058d9910762cf9b6340b1050ad9d455d1764415a4a92af4664410a628954c6f8c582e71be106e0aad0ad9d105990a6c966764dc7ed8c415a76e1d083d0e3fe9b2402c381cb13ae8091631b671006750e3f92d5d7932db
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x6430980a218590c044309443134990c0612891031b21809969309448819190c01e34984a24ca2065903e190c039c1202d2612e14499440f0a97c300e73a9041202d2612e14499440f06b
  let c3:ℕ:=0x6737f401b15acc3be761975311961778c4df88546d3744e6ccd1a5393313be478b903b58588cc4c709acd18506bbc3e42e459190540365ab53761de3f662db049fedbcdb522ee31392280f343b6c90538b3f3535f9e812f1d073feb313ac687a735a822cc4dfd0a5c1b50db7a07308b5a98b7e126a2014b3f67998b2157003d2793137e5892ee31e002f65106b7fb3136ebc3b2f5d8e6cdbac03dece99a48d9d974b6ebccbe4173a232eb586ffdb4835a642cafab39b3b4651ea55078c582b5c0b4a59e5dcd2a00c72e86518c000565b4844e34b04576c22afd2ea03268bf1067cae41c4c94e39e669ed62ff1c7595153bb38f3ab3e847ee30c54e399bbb02401378b0b978a26b803c0396fc6c02105900c708f0178ff18a676e81cf4d9db80c75bd839029b3a7f19c6810ac54db0f00d190637ff6e35a64031d41fb42b675b6e050c47ed0aee19d9029bc417308da6e243f1981341ae3ce88ce9469a6f9c431edbf752826189bd432313790cc9387caff11359942bd4013c4db17fc10564a95171285799d0f7995199dcb848b02b4b4146b44c20c1666310cbedd5d19d42b64bb64c1085a431a05cc4056d99d4675e2f68108ed69d2bbb31b7f6f982cb6d9942bd48db3941169cf4087ad20d30c1288309dce5b40a01d1b48040c579fc42b9b393631461084beb88dbac62a9ec119dd4428632a3e28410b8e16bfe91c3c551a9ee2841696650ad593cf7993b33657aacf3dd51043cf7d2b1a606e104169662734b120045ed59cf44d48b0489b814304dd21042b89b814304dd20466429c01ce02d5609f191341ac86fda4f63a9e628719c1bbeb8713973cebea644d08f9aca6eed163542e006a284615ed416318be6286befd1a978403f9001b458c389891391cd68c6d00
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x23554a25f564179a6230ab176a8f0ed4af62c2ac010c9752bfc34a343927d42d77356ebb1734a92c4b3633dce520d5a14167d42d0e4a3777d54245efa9febeef5328ff3b415ee1317b83fa18b80735365cbb851c1fc76c24fadcd422e50c49263fa7d4d9437b85015e4f70bb7f7c9635f13e8f47bf5c5faf3854a29dcefaec20d6c7c5dac735dcd1499ab476e11636690bbe0bf53599fba60af48c8d3f7d4db3a980ba2424c892bbf047840e50cc5af3707f47af3c3914f44b405cdba428bbc1724847ae949b08b103af3707f5ab49bac943e94f4dfdc6803a1b6449ba5b0b3586f113344260aee926420c3d1777345f87c4fa3f0ce8905b41b83e73c723158d9a465e0bd43b563262c5104d685a62fe81048c5264b31d2928c51f16e115a06092ef96045b7b3c3b6083e7d64a3438f3a95458f31e6d471e18d7d021614a3fc3745a5a3561f452bdb67ec430c84fc02cb904585ddb36bafd985528a0e6a25c036531761540499b17c5b822d79140a76f1de1724791b047ab313eb4f2e74dd15327894b8fe74d89bd0151f334a37454ac3d3b780e91c7dc8edf1c64028ff66144059a15c6f53188cf7334afb103ba7d8ef952b3cbd433b6b9667c28c11a361cc39334d50234ebeee952b3cbba0cc7d69b308f7bfc37464ce254d07f532caf2f4331f4950511d8b3d579541038552381180072d92a1bdbba5b375fec5e9fa3dbb46520d9010d8d19cc3086a3eab46402dd6f6d9cb19efccfa3d29b1d14d0dce9284b82ca3fd321d0bbc0d5c464b2bc86fcc0d94db198cfd4b4d3896e9fdb3465dc5f5b7384d96321bfcc3f3b5c437fdc0f483f9b22af39589bd93e8d16f52f3cc4ecb77f79319ef9d4bf53285f599fd3780d8dfc8d68ba97e0404c4cd71808d702419534ef9133fa36445ba1b4830cb00509c1b1820df2f4c2c128d4cb3a667e313be5194766a4b1160fd1e414299ce714c9cc0d20bae014133d3
  have e4:ae ad 7 8 9 512 c4 s3=am:=by decide +kernel
  have h4:P am:=aa P af e4 h3
  exact h4
def as:List ab:=
  ac ag 7 0x190c260288616430110c2510c51487379a4c86027184a2441c71487411a4c84e37984a24418914873b9acd264411bcc251220e863451acd2324c608ee6f30982a2441d0898a359a531823b9bcc260a8910863a1906b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dn (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P am):P as:=by
  let s1:List ab:=ac ag 8 0x32184c0510c2c86022184a2189a4c860309448818d90c16026512d261289105232132893ab4984c151220856426512596930982a2441d4866426524896930982a2441d4b243b21328739b4984c15ca8924883a96489
  let c1:ℕ:=0x36194b2c38e46ecb984c10b0e392eea41b192832d76ce4b70f0801a20b3b46b2633f14dc2d60be7ce610993347520de8d62fc13e1c0bf9b194c9403643063a8b2caf347768edf15832f86bc5370b582f93347520db0d95626f04f845effe6c65dbcf40332506e61096dcf6543ce00daeef9663ab995c2e9ac3cded323d6d58e714cc49e62e1ad08d19be498dcee5c76c10b0d17bcdb5d4ce8ef915a3586bb3ab0f3455f998eae655698c0b747013ab0348286c32f26fe9654cb08013d484f00fb8dfecbacb8d5e7c84d330d6b502c26280cc4fd95c870b6dcf48bcfd3c3786cc4d985d95c829350974fb7599f4850970340182fff63483d6f381655b87d9170b4d6bcf42e91fc9803fd399463b876d4d5a3fa70da6b7b7b9f94dc96f1c2d06c64c9ed6cbdb83d1b3d9f60f06e663eb22d1c616d178bd8730e39b0d8519cc3c536b5b18e786734574f69589262eb0b15327d2f92c12b4cb0d0efe25613ac8fb9e5b5554b0fd2d68c02818e873733a397bb06931e96df02c723fa5329f7a3a04e2f90470810dcc723eb1d91552b6c5f16eaf3002244a663f81461f9a2fa4c7c24e2f9ab32eb2e348398fcc0462bc1168cb47d8adb554f877b02e96dc1189be79f7b92196b4dbabe5cfd2d5576b09e75cc84d89bdcac2db3b24c23d3babc3d639c53312798b423466f90cb613042c39032e372b2f7e938ea7e9c254cc32e00cb8c023a1ec03c2cd8ed63ab08013d6d1cb405547abe48d49941b9f3683c4ec4b4e08d588bb98dff80f78eb556224554ae96cd23137b74a637fc49a32e0bc6048356834c49777d5057b84c5ee0f80ce0c34cdaef18441508beee2aeb7793ba48a3fc2ecd5f052a355b519a5b375f393c08839e422e5d2e5c1e0600434d514ad2a899a173927454ae8d383364a213fa3784df1e4a2378526f61224ac440c68cb34e6fd57731e08b4aa255248e6ce4c2ae687a88faef714a03b24
  have e1:ae ad 7 8 9 512 c1 am=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x32184c0510c2c86022184a2189a4c860309448818d90c1602e53a9944b4984a244164e574b2182c05ca65128778b4984a24ea20b283ba590c35ca6d332278b95a4c25127510872c994c85ca6d332278b95a4c3612893a88439648b
  let c2:ℕ:=0x1354f418415f74ee97af23409eec022cfcd55ae774e7cf424cd35cb46ed5efd511792c106d55dd3d86a558b466620cbe42ec818d850451d876a1983e4cec455648cd0100313596c8e4da2de9dcbf7595b2b474129afdd7b5858c1034a000491b7e2e569a2e1932770c656297ba41003a8c4c38d95a355b2d45f4185295a9e7a654e2c1cc22ccad3d7a2e1db0734530a48239dc33934c5cc67258f3182e7a5c1cb4c1c966fb5ceb699f1e0390bd00736559e9e06f71e9796a5c960f3720a5b8493252bb9af883393063403af2faeaf57452e4cf4ec2ec6ee0cbe4ce7cc113d1d3d840302cf0f8df16e8830e07e9beabb9af58bacb47ada2f2044e68be3bbe10f4ed00d90c18c415f9cebcbe0cbe69bc11daf95130cd72387437f80336af36d76bbbe48e1d89bd62fd68c9216beea46db2c88c4eea5d854d33232eb313226cb0f52eceae255a3533993f2ddf577fc2674d68c015812832f8d5fed327ebae48ced78ef546568cd198fcc49fdbcf0b3c2403c804113513323c4df1d3803c2832f1bbb5448e81103ec0cb0e3a1e16bc335c5f3fe6f4edaed41b0b2c3d84c9d735a3197ffeb3d38fb1057505a9dcddae934f02fa5b04f323e449ed416bbb0b2c3be4fda2702ffafcd10575a32298bd73de5a312555dae8c97b304933f3b5131bb0b3042139d3843049d3d3be94c95ab9ebff33d332cb4652e3dc3d2651379f9ab3962d0cb45b4fb173199f533c0b476c262dd78671c8c6909c1258663c6286e1ae39dc386b3931def8857054fad94480013d534cf4ffccc8dd0da8bfff48f72c2dd77a934c83d62ad7cd28c415f612c3b9af303ffd38e4c97cf9d92b5b2f61722c3d9045c4a31c8b53d347a0335ebae88da9e9c41d3d7769589262c0b0e390073b4772011f0df2cef93134236bb886f919770c2dd75d0d1dc2463f3137e35b2f614616cbe397e3bc37e304198f5b2f048b71071d9d0f70f98ff4d26e398b489dc78f2e52cf5
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x6430980a218590c0443094431439a4c860309448820df0d469331910e61289105236da8d266321390e7c3094488315a8d266321386c30439f0db612891073379a8d2663213860873e1b6c251220d873b51a4cc642721cf86f36d84a2441b0a8
  let c3:ℕ:=0x29960853137e00fc9d419498262f4cda94a4136b3f4eb7836ec9525812766f85ec6e54986c56d823d173ec4ac098bc473834d0956de319b4a3e2420d33a8833448342635ce0d3d9322af6d4fd181134e7b2b52267972e219535126b96c120f52b32c20efad2b9d9a4e6ff50c284ad363d8833933caab4af666b00653f5302773889aad30c0215a4176a802b1dcfd61d3247acb861f06d16dce9ac47a6508a919ae55413c5791f59a7f58d434f58325f32e29b1620fd8019aee8d296f64ec0ec508b4c87375f0d34a8f6b2eb3cf3d9c76d321e29321970332e3862e89ccb223c0d35600729a4ade356646c3c1f66b4613c12710f4e753018b35f136b4a35499fd5f167308bbeb048f528c5483f879d18434c49c07c54cc2d9a555025208ff0eabe4c5bf54a4e3e259ae3dac0098062e6b449fc78e7499de32244938dc91f890db08b06bebbc2e8f6e941b001066b5167e418b4eb143ba5ca68012b912e906e9125799d5c61b2308ececd7dfe18d28343ac4d2bb954b2c309d689c7c6559ac1615e47b56fb62591f5b695ad53324530c0513b4c3e2703f5d4efad91244e4896b6c92eaa41b8f5bae3ce88db56036a6b703104030fd16ac54cf12be35ce245ecd099d5c6162fac9040e90e1bc725f49d5452d2f15ca46c5dac772959bb5f6fac91b0471fe9541b0db27479ecd610861483aad64740f55ffa90f8ce1c3492130c8db15abf831aace092f2114535230783fe266512b482ad3358d6dce9a58fd6756149849bb1aa50664be5a2ebaea5a05911e603175894a92bb35031e4ac240dd76f94433846557bdc368b3255eeeb46f30f61be55db0b34d0ba474f418c40e9adedf763a1ed56154adab15dbbd0326e818e52c40f223a1ed5dd3e463174d07
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xaa40263ee72536c9058f4c4dfd0eeaa6fee74f16a257f3a0fe1abf944bf886dbbb909fe8e473127eab7907f7b8c7e6cc4cde7ce55a5a432dbcfcaecc55a62be946cff8b31d1cd9948d3f96859659448affabed602cd31bc5be6c1ac0010c4cc4be486ac650e274a104c8ac58788336e8ce74db93de41ce5cdb11b1c6f52d8664ba9114d0ecfb0c4e6d06b0c314fd5b9939d3544d62e7afef4b48ac78816b49d021b6e127f01000c4cc4be00fe4fb81adfcff9acfe5103c0481ab325f1db2b7daee99fb1fccd53132d41982e95a4cec3ab8c86e48c8ae727899bad519406d0a7948d1634b95b446c34ce6ff5c456d5812569cdaa402e3d18b3c313ea63462cad5acf103ff56efd459c9a79b89d282a416c10c4d68a0df19c6e91749d02b568491165d1db16ec6c5692dda76460c4c595026dbd954b9202d5bd4b508c78fd6f52d33bce4b5bd773727663b5c46f0070491259406f2d0c688eef2cc79841b3f6b9b5237f886d63b10bf854fe53f6d90eba74de5397b1efaae205e1a5a4a4b8d5824991223668bcdec3dd6b3f79d1870230c500160d37c7b9292832e66b1498b83e7e7529054b8c49ec96a62b1a2eca33f47acee5ffbe5ece0661f2fe11b6f910574e6e9f473099cafeefecf23e59c34e5e10b32412125805bb06969e95f1e756986fba62d285cd4d14da19b67bce0d3bc09bad5acc49602b662e3d5f4384a62d4deaa61687b64588a3d1421bd040ce7dee1a75bba5488deefe68267c5b9b09dd2066cec2a785d2beb4135e006c56bb10de17fac90b485daa3c3134e7b059f8c4ccedf8d083f90a450036f5485965cb439a2952740edf52e4bac5cfd54148ecb9e7b4b711fd5ddced9b72bb01b401fa4b12892f6c1d4ec8c4df801014a893c19bb2
  have e4:ae ad 7 8 9 512 c4 s3=as:=by decide +kernel
  have h4:P as:=aa P af e4 h3
  exact h4
def ar:List ab:=
  ac ag 7 0x190c2602886164301708861288826ab21808834b0970a228daac861b0110c25c288d252541f8d56430172a54e229113e61b0970a2499a547a83e590b952a767d177e30d84b85124cd264d41f2c85ca967d177e30d84b8562893a93361a4ac
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dm (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P as):P ar:=by
  let s1:List ab:=ac ag 7 0x6430980a218590c05c22184a2209aac86022184b851106c86022510d5612e14442321808831159aac25c2891252b2180882b11878d5612e144893118cbf95b99aac25c28912873e188c04d1e0a82e
  let c1:ℕ:=0x8c9b38364178c56d92588dc89de46ce0d905e315b6e91e127d94da8d905e5d034010b3765954d5a7a7b19754da2b1237ff60028a42261a8df3597bb061cae2e86974092e8a7b0514dc34bd981b73d9143a3ed51fc1442142bc3ec03cbfff20c48eb9373f9b20314521e8120610c4e23c3627f0e303570fb4fb57c390d2bec1cba3a78e44625043f8480d7d12a648539f34bdff48f14e2576ed4c0e2520314b3a9a65eff0dd1203e43a917c80359de1f303441627f915989e39611dc40ef089504d6901447b1eec10c97ec1f446beb490308004a92dbcd4d2d4697848d459d114c04f163ed4ef88c116e51676537bb6083b3aae4121b7d6ac2c7db0c2d7f6ceb2f09609b754135a445193004001aec516752beb1aec906451466d64f59a4517d74b91465418412bcdd3bf5965cbcc84e3b08e1351c0d5e452fa9aef61b15795430e0b3b452d7b595e452d985c111d4d663ed6eb6dcfd133aaf6fa8d65911438ec45ff0b47510e3ed351d965e2d986bd920172d5a461bc4d9ee1a5e34ad9ad74c22fb91e356b31400b9c53c72f6aef446d00145ed04ba38aee59bf7b8a0c15140c94a87f511b03b6b3103c0f44d9aa301836463187d13c2e306b31274acc2abda890014e44ba8145a4ae3c12578a8c52d6118be41454aa7d6a194147c4300043f6f153267a519643093f554aa39b2d30f65518ba359ae6903b94b3440d28f2939daab6b38f3a33aa17b3f36b34c1cdc1241543646e3dbe3d88b0335e34758e6e59249eacc001b1a18b142e4dec86e9289143c0c0b6a862c510066e69056a961146cb3136b30fbd95acc61aa177b90508b2b569058a4fd74330a5631acc86dc54d5bd71a7ad4e2fe5b83f81e09b14ee1e18750c49cd6c90501b0bb5457b72a862e89db37c4d9aadc5182d
  have e1:ae ad 7 8 9 512 c1 as=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x32184c0510c2c8602e110c251104d56430110c25c2888364301248944201aac25c288c46a321809244a21aac25c2890062b9590c1602d5248944435aad4612e1448041d90c1602e56a9244a221ae56ab5184b85120108
  let c2:ℕ:=0xc0ff229548c24c921c852d9758d41446b258f6be92e2ace074e46eb5a3bfae4541a13a85167d9511ac54642d98108eb6708cc19b6583c442318c632c26e2026b43bf06df3fc40010192840c24c7cd5dac83b50418107cfbd0e0137632c3cc3be46b4831201ae99c374ec29b1f331400b9103ec0c1bfd80446f59e3510c6efbd1ae0864196b3d5efcdec047b9583fea6c0ec13cc8e1d067802d0641d20a8b904bb0b384dcb00fb303552c2eecd500da1bb17cdaeffb03996d001c2ff74bf8e28d0efd0e3feae10f72c192740219582f275d0bd4bb7e5965cd1002f47048fd2f20d84e39983903ea484ea2da2fc5fb397bb045908ca6f72f0822c76d6949413f41dd54c3a101a5122e0c49b84310b4e4541c046bfd721c1240150589235ecc1d46b9172a39dcb14452ddd466ab1a1e4629b9ab696d100fecf903b16deb68b1c114dbb1c365a5748314cd08c00c45d61e3d64ad68a9d731c7e404e39dcb3def1531ab92b6ab1aeca54a6da576641d73f3748c48c08c52e127e96dc1274f44c7b91040c92b013767e56d2eb92b69612d0653249b34578cb8cc9877f200e0c3c32e02e26d26cdffdc0fd0b672ebea541625d0d5ee19533743e53c13047f0f50b3ff3424f4d47b9ef1abea4c95e34d3b0bf3774c0ec5aa564323763d36bbd86c544640b54a64064d51da2160756ec3aedd936198059000efe96244ccb2dc02892f51660dee35c160a3a4dad08986a320c4d3516cecd88f84edd3750effe9ff4a4e127cbd24c41c8c531b1b166b42261a8cc2c4d2f5b50c2fb6bdbc7e1306ec36d5e11c343ce9a064e181a4e3536bf36b03b706a3e09c316624585140027f024c1a397bb53314504df5948231c36b03b706a3b6b0c3706d5e11c0ab258009fc44330b706a37fbe377a5d3860025602cc55976353b3a87bf7
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 5 0x190c2602886164301708861288826ab218088612e14441b2180934923d12883b965aac25fae570a24311c3a94b21809247a20ee5973b55a4c25fae570a249a18ea470e834ee
  let c3:ℕ:=0x7436831b58a5cf5437fb03e74d5d662cc0bb010ee94e579ccdc15a2940941ab7c5eb5c02d295ccefae01294ad544e1fd6e47af3c386df85bf0b4a5bca5b7e00b4325c5c7f805aa1fc3c1b2640938de40d2b62f5830c58d804fa82cd40e39796409c519e47aa855362f3fc478c89c8849f2bb961dbbcb8bed4016bc8d5225d269e74d55a86df06413a8cafc8d1c659b8989028caec76c288904ea326aa075a0e18551d0f2bb1c48d965ad683bb6f933b3742410da47855a94e0f5ae02c0a6cedb19d933e5a8c4d0eb0db16024a6c910004fb1f00bc888df28d134eec30f590459430bcda14bd329e10df10d10062b337ef1e3b8b137b530b7c7732b3dc582b3af4722d5c885cd6054cc76cbfff72e8ac4829806bb2409f593a0a2e772ef1cd5167a5b71b458998a5cdb218ab3579d5a2a7b28197b806baa016e5d41326ea446016e76d75cd226bb213b97a43804dac1089ed4e2ca96cb3036a386263f968ec5517b7c4c1c0e12dc60ca3b3ae5245526767bbea37c1575904904b8550e5ac8690c50c6bb92563925641c88a5f0726176126bde9bb007b9838e4b0fb533b5b5cdb2721763b404ae62d0e35c37e7c3a8043ec48539dd3763b0bf9440c68b9d2ee6c5acbc90485ee410d4152214686c3ec2df055765e0e807487b90ed5e6a24119ba8043e4255a3d9257590274a602325629e0b54387189cd497c154483abd70510ec0d4dadfa316d809f8452e7692e6c82132f32d22a0e5d6790b90c31c365ae40e3916692848e06d01ec12d73b322b894a01feab912c50e70d3930793e1310e34a5349254c09312e823d5f95e902d522e40b5607080a9822c76ed820ad89570c48e02af28e01e353d8ab60488da932b8c1e4280780480d3124105e0e74e4541a13c851670431b0f
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x66447522c10886780b5063b3074204d363166ad0348ac86f6e1d71f2488d81fcd7886dfcd904dc058b55d030f3d7ab049837bb6569ac782830cddb2adba43166ccf496804d25e507bca2538286604d8d62d91e9ab37619165f9b2088642abadc55adb253166ccc3886dace16c59b331c68c2b4320cbeb1db85b35785155c985b2b6709316db859b33a6b088aba1306552bade84f210a243265690e84d7214cf6c438507ba3f7afeffab58bf833f5cbb346bec8536a3017f920ff8cd38dd995f63065ead499816d705588522c82080422dae411984a0c521b1a12b798359efcd3e966cfff84d64f7b93f4b4e30454a9dfcd6b3d9548734e6cfd90eccdde7b13405744827505d5334374451a02ec062d728e1d9da4d969acc86d6b3f46f04ff899a3f886dbb91bc31c9ca9755023b34bf88000d72cb2c3ac1b85167c296c2c1eda8f69cc06e1472ccc59201d3bb3036c4c1165754cfd161547ab809965da8c801b851c8b565137c94885b63411509fee33707f8ab204c1f3521481c7b2aaed80b852031b4e53a167fec3ac13db6e2197305c8f7aff30add3856fdf97b16579484c172684dba7dc8d0e3c812448e0595946ba8320c08c2d965e28ffbe880ce57bb60e14d2d8c2c597b6b91c203cf5ed60e1716d1daa5c8e30f2bfa0c3e30e514030b01322471aa769627f0278a73f51cf120c7d0e3d083dacc71f0098b76e1e61e547227b20d48a544da4fe1ab2d25a19b11486c680bb0452e568eedb89dc65f7f92160c9d1aea7f4e1e17feffa28e935c9adf6c04c4dba6a6f21905acd0908e17b3f97db3304006237b07f8600d380e0042208fb066f8515b5a486a62108c0327b60160004221a386e97f3ea6c4d4a6f52de92caf6835a595fa9b1b522e6c3e68bcd4c3040a6f8ad657dd0f44f72ed12e30cb78079d3
  have e4:ae ad 7 8 9 512 c4 s3=ar:=by decide +kernel
  have h4:P ar:=aa P af e4 h3
  exact h4
def aq:List ab:=
  ac ag 7 0xc8613014430b2180b844309444135590c3602951069612e14471b2180b552a751288369a5cac3612e15ea24ca4ec8602d54a9d47a25106972b0d84b857a89326d4a1a6c8602953a9344a20d2e561b0970af512651e6d4a628c8602c14a9344a20d2f872b4d86c25c2bd4499479b52b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dl (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ar):P aq:=by
  let s1:List ab:=ac ag 9 0xc8613014430b2180b844309444135590c052a20d2c25c288c36ab4d90c3601a584b852a88c478b55a6c8601a586c25c2954462b55a6c860229126978b0d84b852a88e66ab4d9089369a5e2c3612e14aa24518ed569b21726978b0d84b852a89146d2a1a6c84e541e2c3612e570a551228da6c180746d
  let c1:ℕ:=0x136c82d9f49bad6978cb9bad78d524b856c32194e17c3956d42432d16d83fd9f343bf849f855f583f6e1f8fb6ebc8365978b4013d3016bd4d4663f44e4cc89dc32e86d20cf5437fb03543503ad426c4cc88c3855c896224e950c90dcdf236ca3fc693a9437b41bc8e9e8ded0722d5c88654c81034c8cc12040def6d074d103ec0e6c3c48e36ec13f221d32331cfdbb9bba47bcee557572bebd461f85af848f896b556d24e5d2d7a58a4dca17c0d067e034cd6e0e046d22d851fb2bea6518e87ab3c26b07adf8d9a9d763d93dcb8fec03c11d4bfa345bc26ba3e6ee51d4b3d3b03fafbfa7bd4bd13196ba3fe8cc63d985d6aebdb331646eed10dfe0eeb57b47af22c1aae433d48b96083bb853f8fc55ad8211507b82195e8dd7842d030ed81ccb9148fae334ea8ef48597b770722d3220fa345b397a0ee4e16bcc63e6efa0c75bcc865b33165ede833734ab9a2f5c35abb56b2ea36c0d89540c74eecd4810eced70fdd467fc9bb4bad82060ffeacd70a4fead3dca3c9bf74663f86df0de6efa0e3adf0dc0906bd89fe3a1c1ef6ee3bbd70fdd0663a1f127df0dc11004f54c8f16cf94b0241af627f8e8707bdbbd13e31f76b33167dd479f373476f3738db44bac1bb32217cb80bd144b556206597067f1b33165edb06b73d5c4f55d4e4adec00721d811483f5c30e396c8ac126ccc597b7591a4cdae397bac1c8b42cc32d753c743d19fcdccf0c0d0cb3956aebdb33165ed06227b150baf1d54144e823f00d38ce5688107b78b5e04405ae66160522c0800c45d9766c94c192d7c800c3ec80ee54002e843efa0e4de639033234114db48c80f8ce6021096cae50a2076ee8e90f853b3385cc13ae6b4d46dc2fbb5900ae8f1d1f2d6e4e6cfe81c130441a6cfc86cd8d6081d8c21ab346f41886ff9187ee8eecf16e9aeecf56fa2c1bd8d767ddb42adbcb551db2d8c13b9320734e6cfd905f3c8b1eb4dc2d46f639ef08ecc055acfcd39b3f1c3f
  have e1:ae ad 7 8 9 512 c1 ar=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x190c2602886164301708861288826ab2180a5441a584b851186e76db55a8d36430d80d2612e14aa2415f6f173b55a8d36430db6d2612e14aa2419f6e76ab51a6c861ad4ecf16db4984b852a89277db9daad461afcecf16db4984b85aa9544743edced56a30cec3e78b6da4c25fae16aa5510c0ea
  let c2:ℕ:=0x8161561950bcde5aabd41d363840976c214bb64153072bd353f76caecb1da47355a605e55ad7578db066d71bc5815e374a6b4b2c76911ebf2363bf47197662c6de3fd1cfcf36b2cb1da465978c66ceefc5a46ca6bf69ee90c6c3c4ac89a43ac5bffe73c24b9e5322763bb12bdabff6bd1c8b650e75cfb76b12b4c455eb315a06489863ae82e44866ceb8118d5941f945748d4fddb2bbf5f0dd9cdd2e52d1b3aa752eb416c6d73214f56ac6c66c83eccd5e772cd2150c82c6df96940c552e448bd7e3595f86b25b627fab3a1b68362973d7635d7a37c874bc17c80221335b22dea76ace0766c209ad22ceee80e90fa3c868550888a47e3c0cdfbbf0f8fc4cda0376b5443206e3feecf6e2321d752ed2ac2291f8f056b5675505876511505604d2b2d61d94450268a6c2b2b657ddc876bcfb6f337bed4fa3cded28fc1cb20cc14caf4eed0e3cbcce8f20cc63c36f5cca55c484595c97b047625dd95a512a4024c306bd54675b4e05ba9adedf7425297d0ee4f16f60e8fbccd8ff6c32deed17bd72123e10bdeee76d143c81ba4841b52dd945b855f39540f26c013a3e53c9bca3450f1a0285b0db0136035652ef0e5de770171b8d2ed20c32c05484c859ef3e5374bcc8fb5d4f3a3849f86c261af8f3cc63ee4f0832c743f28f3d5c9bb8ab45efcf5853ae1521b3312b4a8a3bd8b67b37a74b654ca84d1c7ce8ec095227f1065143e5a4acf0dc04dd2fcd9db0645556b7bbd861521f056a861b5fbc64db92b2e5410506873605d06ae055a4f6a120629b8f3f85924e13da133a3471f656cac814f670d518801b44bba8b065ca13a6a43305c96952ed95a8bc8b10e3cf6e04553e5ad6c21d7b420e5965ac94e5e83f8562e1af853ac835abe1720f811944ad0953046aa2c7af6efe8da0d09dab5a8a63ee1d034e08981
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0xc8613014430b2180b844309444135590c3602951069612e14471b5590c052a75128834b0d84b851208f16ab2180b952a25106961b0970a24ea4af16430158a544a20da6961b0972b8512752678b7d90c052a651288369a586c25cae158a24ea8ef16fb2180a549225106d34b0d84b95c2b1449d4ca0149
  let c3:ℕ:=0x5c94b7436abf3728e52d26f94e2da2b49eb93349b533727675ab3be7c054edaad34ef049f056803ae8fa3a79d349b9eb2caf933ff33260cbd90f80f3cfe0c63f16f94d4cdc9d9eba3e8e9ef2d16ae6ed34c65324ca435c48bd09e5b21d765eb1d34c2b36406a22b3c0b02d0876ea6ed6ae7accabd47419c1abfd1e8d6a15cb0a8c56d9440d020a14b6006027c895341e6a5d60580b30274919b8e9dfc3454e0f84c1d21870ae13408c6a9b8fbd70926b4d46dc2e42c7bbd2070809a8c191d075890a63cf6417026a2c180d0042cd88c29905c62bdbae7ad5001327f6d4ec11bac2c1cf4c94c19ff5e2d502988d905e516a346b0cb05bb5329378bb02db4bb19762cbafa2f02e515400456e4a516e30cb45b20c758b5e35b4b8c30bf32cb2be00e31831f218734468dde7b7b6b90c2f4d3fc1947165468030cb58bd291540e18c546dc2e4ad16d2ef8de1b06849fdec642af2e8ffd4c6f0a2e069f3606c47582f2830bc4d45b1c4d36e3575f14b76351b70bd879790c2fdf04d0abed20545ef86ffe4c533d34e37c2060b3214b50ab6a358cf5d8d46dc2c10c965bcbadfa8dad3cf6d1a1b0cb205b87ecad2edb0ea2f081904c03e1b5bbde4667affd9e4013251178fab04de9e4f4d1d461b394f2c1729797935e358bf259600f599a60136b2ddd606cd581c92c4015351b8ffbba0350416ca91582d40981c75d31d5a6c53b5fbf57ccfb4e8200e63214f52ac24ec4c381eebddfc5bbf8fb47af855f1db33636e157d1ebd7b94c8ba23a1d2ae157ce8d1ebe8ec76cdcd70e6109ed397b12b02388558c16042080298e5490e7f04ab260478ffffd9c1db25b373e3cfc276e9b4e5eeefd85bf3362def3471f1b5f25b1dbf4337345eff773ceba3ec0ceec74d10e1d0cb81790ebc3ec03fe8c0504709850bbc75329141568b50248b74a6336fd4cf338fb542d409855608b9505c75055a2d4098174a656
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2d4b9e4967055ae76e10e76f8afa50c4668ae7801970f58b465ad351bd1b5e540cbacaf91d32230481b133458b066468ba2be08ab66074db4a81db30b5f36358197615ef70e1d03484c74dbed3db03bb35e522123da0c48c84d2874d3d0b3b0b3140d103743541d304510ed001c259ef596fdbb7a9abcd3903e8334f564dab3013fa3683693eb75d3074933f8e7cd26c5162484f1914b443a246b1653d18af0e07ea7494f401f34f50b3c268b5c3544cc71947a9773a246358b9abcd30f3023773144958b562e516abdcb30a7b466d686c7a4ace5cf42ffc7009887830fa994ba23d404fded05ea7d502386d164596f59efd77f8e28d0e3cd0454693404d16da0ebaea50c3937ead190abfcda8b4cb340b3c268b7e38a33446343a0748cc59d7652df93d6d136def270d730f36932eb1342e7d90c2884c83dddcb6dcf5c103c856bbf8addb5d4a4d07577f1ab803153209d32e3fe1ba43ba304a3a7c8b0135aef5b2fdb30b9f36341bfe1ba8bf841519a295ba5b0d0c6aebaea5a8b815093f86c2be000d1854dabc828599414b7e6e5f8b36d1d4b418f994f1bb9d76f1f0934c2e7cd8eb2dd998df6c360b93640c835c2d1c2c7cb1bfc8c837d26c831daae40ca4c8e1d70dbf0f52c2bfd32f6dbf6f1cf4cd8e02ee0d216bbf3cd8a5f8afa0ff0e3545754c00d81776cda5b013dbffb42f3e8003a438e41118737f60d7ee39f035abe3639a3a748b7665edaad0548b710faf781b356bbd6cbfc2f2589b832f8e590e9ee10e76f3d7678afa5b4b6e379df3b153b44129aded8e454c95843a7b013b96d041218b4653258bfaa7b4eb3be7e73a438ab5cf43166e4c8870fe7cf252206fdbbcb031d35eb76626f9e06a4648129901a895ef859bb5c00e53b00faf0fbc34d0768315b3be7bc0445b0cbf351b26c68e4f16dd8d17140d16da0c6efdd9ebfdbbc306386b1eb5c50345b34b45ab6ab4d3bcc264a6b7b7dd34115a4c59
  have e4:ae ad 7 8 9 512 c4 s3=aq:=by decide +kernel
  have h4:P aq:=aa P af e4 h3
  exact h4
def ap:List ab:=
  ac ag 4 0x32184c0510c2e864301708861288a26430170b0443a184a228e28fc643017088a83a184b0511b0c6
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dk (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P aq):P ap:=by
  let s1:List ab:=ac ag 7 0xc8613014430b2180b8443094441379b6d56430d80a5441a584b851246de6ab2186c052a210e3c6db0970a2491bcd56430d80a54421cc0db612e1443c495aac861a952488439d87cdb612e144601e24cd56430d10873b0f874db612e14492300f107
  let c1:ℕ:=0x286cb1bc875d323e31464c9fe37f1218fc65a9c02ce88e79624517938a349b843065a88249892d688f01e1a28c6f516641707769e07944de35624ad2ed19cd7111cda2cd14abc132f300571164002766c88dd0cd863d0c3743ed85a5f71aae045ebfaf2d2063403643e01a4b5b45fdbeccb324c8e1dd2c0135621073f16553346b395a0e3100678edbf66360195a57b0930644a8b48aed81c201505eb50400524512455fdf33c15434a9d1ad2bec5678020a0dc8ba64e3a7dc0203a42f7ae10e1d51368b70b09359ef991f4bb4c8fd8373c20148bfd9847590c18ca304f25a23ca9141a61f99eb7b531028eded14abbd7dd875c2cb9a926eb263c851ca0241a9adedf7662452e933ac32b576fffccd42451c34573a10e14db8d028f3ed80b39086272a455434ab4cce5a8e16c202ffe0dbcc2c1b751c7e4182242d03f35532b4af291642d8a42e52d79892ebca6374ac597b4cad307afe111bce24401268a9d820d32d5ace2cdb8f3b1d6b5d9ce58be04310365e02d433f1e89ec200b81acc18200bc83ed67be5ec19993d9b6ab32a2403879ef492d54070d33fd763b0b4ab0931e50064b80a42bc51b60c10e35a8cd213a232ae6b165741bb9d522d8125390acb1c66a0870b57e70409050fb493074b95a462962ac74c0dd84d4e74df8d00c20c10a3cbd13b4acb2f7f3204bd5614208975856e003db3afb78b08d5307532d60d002c26f9ed05421146ecd866eb52063d903e9386c86413878d233066b519b15b3242d9bdd3d857ad46c12fd0856145e5d235257b949252e6bf19acb60425630bcceb5f006565845a6ca6f030ab1db06460264bb30cb9db36596f06732d40f32ef0c1d0668a8e9d52c2eb920763e5303a43c857051624a3c37ba3a2ea37bba7b843b99fe2be96f0da53bb
  have e1:ae ad 7 8 9 512 c1 aq=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x32184c0510c2c8602e110c251104de6db5590c3602951069612e14491b79aad26430d4a88270f21cdb612e14492bf1bcd26430d4a6c1e439b6c25c2889c833e1a4c336180a03c9f439f8db612e14464270d0ea
  let c2:ℕ:=0x23dec0846fcdd5154abd9b0957efb2bd92bc0b4bd84e9398f52b3a05605851738f7b0211a45fc1274282cb4544d0ebc04658a7659643063062e50916723bbc72d41f9d21b3de9e6604d601c58455c9cdb2b32076144da2c4da3b71eb832f786757bab3dbb542e4c006c808dbace4db36f3d1dc0b5500c55533bf6614cc51163812b4a14ba2345529196a916fb25501246cf10ba6b4b0082883acb2cd8efd1566160850614b4ccabe2cbf2640c3134aac4d14b37531e1c01cb4528f0550d264306340391541154c8f06654198ab245064c8fccb7867127011ad14aba4491da346663d84c48c52ecacf0d895181e84663ecaccbcdf08e4cf7585c2403ce36a04b7941a45029894b62b2ba2067e4f50f742d31eb3872d8145541793466af0000ce13f317b12f8b4b55d1c262a92cb45471080eb375f292d936c0ce98465a8d154cb4658a7612c6d7d6731ab2082d494d8102e8a2bb956fff28fc318c20f75506bbb0c35f3684bfec08e2146e85876101c34a58b2eb6a4af2ce40a274a471da5f719b063643325a2c4ef91467aaf58ed17d6e5c6052b35c56b32387500da2c4c5cd19cd6af11aa33393ce0b0f4bbc6aac97382c3d2edd15af4ee10f91712732b302372af531ded84a17f3cd9bc2ccb8d8a3843549449500402f68704ad0f4c22d7decd9b9457d646ab6e393b1601a01db14361446f256456b1b5fad351bd1b1964ad2efb270e28f8dff428ea2e5bb00112baa5f7d8257b54ebab3cc440fc39137b12a419bd53df300673083415cd2bb5078ba2b127f7aa12d1e0783a091da6b5f93939752ed1cf09d9b6151b66d685869b261a8c202ad190db8c5c00ec5af5627fda41d8a3d878d4ae45c74900fec0ec72f25be505f7b5465aa40b5461b3ccd24012c420
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 5 0xc8613014430b2180b84430944413e5bcdb6ab2186c052a21a4c25c289248fc51bcdb643012687a3c15f8f96930970a24c98c9c85c51bcdb643012687a3c7e0afc7dbe5f0d2612e1449931938ee
  let c3:ℕ:=0x78b9bf83f8b24668865ff53c77f4daeef94db3c3a0356bc136bb313f486e6c6e3eecf56f2cdaef01be7259887481238704c133231ebacab6e944ea2d5ef090a5c5f1b8f616f280cc4fcc944cb0dc2d84d89bdf8e0a4fecedf9c525b20762147e15fc96dd8c97ccb0ab97246cc94cacc81d851368bcfba03885aeeadba9a2f3231eb8777a79981b3b2832f0b3bc47650f1d1c3f4dba0308bdab7b58138b0538eb935608dd313f7809521b2d83aa0325306568e2c1325f8db59ef69b9ab6540b08e029ae4f6ef96bbaebfafbf04ea7439cd3ddd3583f093bb3c2884e32cd8ef0176be4e2491b8fc24e12801d985e3ff7e5aab6eaf059cfbf3496ebefd0efecd187c76c6908b96296214455908b20943e3ffc13485a29d3d780e70a905b5a6f369570199a4892f37ab0661b69489e0301312b276b4e38cb066938ab724d8d6081d851368b4039dbcf56c7e397bb0464f256cbf49bad1b2c38e6b184db87d950f38766586bdc335362725103f4924204d8c24f63497b67c0595323d70ad1426acd18454a3cd5918d3430496f123c2b8afa0e78bd20408f26e76cc15a25b7646202b30a3362db4416d6938c584b093d59ce7169e8293e3ba4acf684b93dc65596d1a3811b8fb034cd863528e1d5eb093763115c2deb04dd8eb15af610eee5af46e3d1d4841b3ecc4fe80da6c76ec116550fca64ec112ae701a1b65584da2c4590bd2e047a4cc5830d341c7336e786cd28e42f4af220fecd38e9ac36ddcc5af336c6cd3961b56410b8e14a36c321bbb550b8d07b4e4916b5f945519393c051bad32076146406a3980814478583366ce3b23d38515285f492ff1509154019ec8f43102c5d9bdf3006cec2a541a849c4393d87b302895095602f3625e183811cd192445709ec3932e54007024ae28fb2c50c4002528c70e45504574a739205fc3f2ce
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xb2d2353c8ba478755ed950f3c35341d177f631501736e786cc4506392b4033261d42549073024a3b61a509860811bb60251b867e92195359eb4587a642934db7c861c54d3e325b3a76b0e215f849183070cfd0211530e339b86a17451d0061cfc216208aec4c22cf034c0845286730761fce2195953c35ea13f1f94c34fb7fe28672b6d57f3883e325b3a76b4db7e7a424c1ba67ec7ccf0db761a6390e1dfc0138458985c4e41d6d0a5cd498615b82b66780f1fb8d0749562618f0781ed8a2008a3a9021b3877f079ea108049cdb981b3463f57b87528dea201ccf29b61f93d5a1eb8508b9022b035a929c4e40b512a814534ad8b308b6a023207d8fcc8138b87b5e3c30484257ba46755434c3ae338b42da1f36ae9320551e174adeac26ff502a6f87f338e1552c98f0dc817aa3bbe5aab8d79f0f3152c12c8138b08bdc84201275eef12b4e3ed097551db7f3d7b882b6a94e3d7b1db8746ccc97dea11a022d997030834a713543e03cea6db7470429bf4d8c4d473764bd1566032d16e1dff3cfbbe42d9fa6cf2f491c3fab6a2ff13cb760b318f73cdb1ab48a8b998f707f656f98fbc21c7fbe5c33ef38ce1d9a5f4c8f4bb016bc3ffcf04eb1213d34ab643463f45dfa44c8c24e1d1ab40364368b06348a8b57b54b06408f40667ebdd1b8769afdd7b44edc038ccc63ee51e3fb435b2f293e961bbd4cdd2276f3d5b1f5a9f768e772facca4d699331bec946592ba5b7d65d9644a12bae46fbc8e770f014f65eddacf5044ca663cb0e39e07c5434bbc05c1fe5ed7b60c8d38cb9e3312dcbc2acb456822d46d989d6cbc22c76d6b09d831725306f11d6fe835435a273bc67ba5af70aeaf8cdd8e2afecccabc3ccbbee5b4300356b836f763b0348b437f8856c7c76d26e8a40ccaf1f55e92eeea697dd8e2afeccc0fccab3a548522d381de378325fde3
  have e4:ae ad 7 8 9 512 c4 s3=ap:=by decide +kernel
  have h4:P ap:=aa P af e4 h3
  exact h4
def ao:List ab:=
  ac ag 6 0x6430980a2185f0e86430170b04430944713a190c05c2c110807c3094471c61d0c8602e160887c3094480391d0c8602e160a64e24911187c30958a24024cfc74379acc8602e160a64e22230f87330958a24920168
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dc (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ap):P ao:=by
  let s1:List ab:=ac ag 8 0x190c260288617432180b85822184a230a90e8643017088612c14461be1d0c8602e11148612c144623a190c05c2b111487c30960a231628e86632180b84e22290f8612c158a241a18df6027291187c33184b056288c844b0291187c37db6cc612c158a2431dcc8632c8e830
  let c1:ℕ:=0x9f39414491ce30bc3ca43f317b9ed040cfe17941b4e4ad0fb627cb7c5bbf5cff4c3abb4e44d5cadbc66b31440a8f7230a3f52c67d53954bcdf3c13495483f5dbc70c861687f0b7c257c1c0ec0c40003686374dce19ba4ed4fcfc942684e641ad4babdfa9054ae90aedb2362066c38daf11ce38b3f3edb4888182edc04379451942d386f86916078ba637b4d7cbf846d4e58ac91356c1244b0cdc198080c3282b579636630d6a4818ea418459cc6f10a453145ecf488d81ce51479131ef8a0c5288bf1cbe9c46cd22ce1b9d3c2733e3fea42b616beb6fa90d37737261ba934a7b1c846e57330739980d30c28f81e35f6e51742512d7f85e1ab3573fc25f8489ec9704f1d466867dfb961082d80861254f22cde8d592b58d0cbc646d5d2b795aa3f845d9439b147e111ba7683e5463386692a340e755ce72c12d8d08b50825a9f578cf6afad18cada3b463d5624f3222d516a88bd5518c5dc05e74127454aca33a35d55eac8cc61c0515611e7ab0a784d25118581e4a31a422c12c6ae9d7a280036820a23579d0731db08b993385e4f6beb5de36a223fa38b54b1eaecc0a9cb287f37ab285f0730e54b01b0ebc345d1abfe38bdca75a2edf341cec8d18bb72c4c8104b635ab3d4633daf9cb63430e808ccd8e4de545d6a3984cb1e5cb22b54bf34187006f33cd0a453c24741cc8cc78bb308dc4543707f00bf41eb67df953ce328636a50c3b5bf73cf406f7336cb91af0c9515e08a23ce4e2e4dd2b54b1c0c289366012ce2c22e4d980d6e5841020345ab3d177097962a07b67d87c0736aa2cc6e52051afcd96c98e06d58e4d981c435dc102b58d3dff924e2e545362d0262b439bbf0499f5bcd2ac255e45ef736ae78ed095c97ad87cb8fb66409d9ea78edaf5511a
  have e1:ae ad 7 8 9 512 c1 ap=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0xc8613014430ba190c05c2c110c251185487c3a190c05c22184b0511c7487432180b84d221f0c258288e4a43a1a4c8602e15888323e184b05126925a43a190c05c270e8647c30960ac5126906
  let c2:ℕ:=0x7a3254accc8f71b14d9f07d945a8480da093f434fb9b15e537ffaa4e46d62b0e322434f91ed562a8bbded356c1240024cf0cd14ca45c1c65dd3b257157d6519af380541b842fce0211bb6141bb9a7d5f13923304d1a458300c45efdd3deee451b14957d6aa1828dedf789ec0d0078ad8ac91356c4091780fd627c1b024fd0d829994e356462f49911d86c38a4c00f0c24ce2cd3157d45051ccc6c14517d5b110d012cfd0d36c24d9ef7eec11c8f5fb8e0933e3046663ee6c0248e750ed08614d02f3f436009ebccd551418e4c7a32223b06bf6b48334e8d9ede8df8f0eb803d0daf248da21ecd07ccaff5ecbccf0d5140e945d909ef8ffe1d57b50448e397ec89fb5eed0ef6d41b063ad73fed0e64ef0e35ec116832479b509372014a8f721056c494ad15fd4159e095a88a119aa53c49f2442812efad12f1822edd3e8fa866b1c67a38526a3a79b6fa901402bc0ca514405161ec56a9ed433c9a1429476fb2d6144c71e0a1db15b0036729e813622e05449716fb796c424fb90a06aa3c18b63400c3f51b7830578372b1b5b0f0cc4bebce13a526433033f8f454ec897ef8cfb6d39e17b2aed897948e336254abbb5611a371992e433b90d0a4e408308986fab2245008921ac3eea818881afb024cd80118b62548e53b5fb223c37aac5400df83139ee54006c68dc74beeb1619e0cc00cc5efbbc0fb9ac1a9ed0500ec13ec53aecc69d4004edcf7bebce10990268d0cc957c1c7052e48ee3acb4855987e3c3bdb68345305d7cae770004096c0d38ee429c4f05433b14697edc4ecbb1deb986b61801c4df94ad15fd5daee79c6e3d18fd0b01363be6c5cb754d985d183668dc6643939ec77691fea3cfb15ddcb6c86a93d5340fb04341b0e34e4890436a7caf6b5
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 5 0x32184c0510c2e86430170b0443094461521f0e8643017088612c14471d2230e86b32180b85626910767c30960a6512cb486b30170ac4d220ed187c30960a65119107
  let c3:ℕ:=0x6666944c7b6174dae097950911b022e6931773a1841601eda4d096b304302620759addccfdf6ec10aa3007f51541d361e2f33414455113b6ce6937fb414b82cc30c19ae41427d332b5a6201750105076051abaeb71eafb7b9446f3180e1a797262bb004302c4ecd9bda3ab0ce45536b2e028a78d385aa89785d195cad103f28c1810cc105853ecc37d9854e438c892b486c26d8aeb5069a43ed6f3cfcee9316e2cdefb54fb3f642c5a32df6d001ab59a714ec2d8af8dc347131440813042da4247cf0d3642dc37d0806ed1d5457af38936b3c66b380b4fd1b4f301d4fb90666ba440ecbf7a098e90d27b41e1578989049f00fb6350ce4199007130c398157058770d865fc741916f53003b4460cd22145d256192cdf9614cc2d4b3177b2c196c405f6ca91c746a23d500342b2416753c0430fba64c3893524146a605d36b2cc707bba4624152c44dac333930ee97268043cb4490e1237c21be850cd990014c15994b352b1a7f5175f370359a30c8b3ea370b2934e4fcec4d06c199acadec0c668257d3c57b934710345d40a60fbaaba549ade0fc99ed046aa9114f05da626b255f045684e7da2cde0f41a5468f0c290a4c6a5d7c8d54ac095ef32de91c3c4ce2065911311bc08c9d6f17aaac18c1a927a4dd0469fcda2add0f4579e14693c7f4984941bf4c1430851152cdfbb128881a0c4c7e7c4b384580fb4b3175ddf56cd0e1c4c479e5b9e7c87d1e0ba9766a453b3200aec66b18bee41aa8f1cbb9c143801433b230224e7b10ac50e2882b860c68d04c8a7f56248a19f5a33fd5c92caf3c3730182f3364e7b1fa45fd48011ee27bf4fd5e5ee6c5fa22973542e4d5b371993011b2561bc18b319b5f43dfd4610c20b602
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x4e5d3b1eac26c285d4e5bdda1ca67b480e4162b36b6a7fb07b827698a3cc3040061e07b4238827419ab10603a89b8e70c70cb31c3139416cdecda470f6ab833b1d8730ebb69e9416cd7fb40cee8827693a7c3c55dd98beb56fab6787883846c34c9ac45417b30040411e8241eee5de98ed6d06e09ec00434f6903b36424d4d8d6b3565f7b270c52e4167be164132b4e6b907b5ee26c98b9a48049595e542d2dfee3ecb31e4d98fc43b665791a42261523ad425f1aaeda3b101426546d9a3e849acb5e15395d328b4b3032e3cef6c4e22fa4f1ec24e2038d4aff57c3ae18ba4bc7b7bf72e3f7abb3b3dff7c3045213cbeb303f8a44a33538b847d6cc0c06f711d7e57838deac70da808b31ee3f5f4363c18ba6e08b306797952e60377313b09341b0629681f622bef530de8dddcc4ef03b121f0580c4efd86edf9dc506fc1ecf6363c726c400612e3ce09a0a1db3c05775184d11e4cf8fd412d8d08b624a52e62714f2aad2c34cba350d3b4b05542350d3e24986d246c4cb12476c22cd90aaa7242def4e1f460ae29f44064b69074881562bd80b40ec7988d9f6a75f98cbdc4d90b7db6910097408822cd9f60ae440668d99921c3646305476d18f7350d43e11aa98816d4cf7af0c2d2d3068d45bf2a96144c76246cea76d9b8e3506e272942d3413405131e489cd38dfe03015f80c9edc08b3def0cb74714c229aea1c01bbe18beb5011e362ce49d9d2ecc0a54c023174b876ddce8bb90549022fb93f3f0a8149a8e9e4636dbea720b6a8c24decc44d06cd01844e7b410545139146c4c7cf18582d3031570d92127367a790506fe5033001139e3b6faf30c7cf1b717b0102324ec6900123ec8d383bf2b07b081545dc2666405d15401012cf68912158d00
  have e4:ae ad 7 8 9 512 c4 s3=ao:=by decide +kernel
  have h4:P ao:=aa P af e4 h3
  exact h4
def av:List ab:=
  ac ag 10 0x32184c05c288817332184c05c288829043190c26039970a228e3d0c7d32184c09039970a2312750c7d32184c090479ccb85118b0c7d32184c05ccea411e732e14463431f4f864309813a90479ccb95c288c77d32184c043cea411e7c39972b8511510580be990c2601d275208f3e1ccdb5cae144873aa0afa61300e93a9047a02f87336d72b85121cab
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem du (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ao):P av:=by
  let s1:List ab:=ac ag 3 0x6430980a2185f0e86430170b04430944713c990b0442021d017d3e198c251271348631180ac
  let c1:ℕ:=0x1391614453f514bbd6a82aa05890d9131c019ec9ad52a92cd131c3598b4336eeeb20b4332fc785791ed769184087830cb19e34cb31da17d21b4b5a83290a17d78c6f96c86cadd9628e34d5d88bbc690788da63317c56b41ef33c9d83ae430c1093532f12b7d83f1661685e5c426c8d30713c59a6f32ff203b0426b1ae4a73fdd5caf4c6eabf3295ce426f3c50e532fccf569509b02cc11b41b425b2d6c4ade41316908cc0988780848c39d30cc48fb0c510e3ffc6546bd12486f652b641da0209b44c7ad40850e61587808618d15b540f45d41509a47fa412fc7ec1098b2fc7565fb12b7b6027fba20f50575bb0623b111431a01bb10a3ce695fee255c3745f695da408d079dd00327634c09096936954188c05b31060490ec676befbf134e63a68e62c8ec4ebcf8cf69efacc592312b71d395650d51a42751655716f8fc4c30f2edbdaebb13f8f8c8ec61a4741f6b526a6551a1147beab8b9ad1e482e18c615b7153af3563712ebcf12efcf0ad4cbc9ad39021d334304e9a54c30e01bed33a37c8f74b8a302526a65527739e8fc56b5092746341f15a056ef21ed51f83373f3758ce9a54c33e3fe3ce13aff15f23e25293713af3a323be31f87b4e5d0495e98b2fc71e0254dab3bb42b9a38c84dc9ed04688ee9262d0ccbf1dfcffb690c3e430e4934655596f8d459fc526370ce33ece0446de8d9efb1459db32d125a0a03f411a923b5b71f752f762f15a502b5bd6365bf904c510b241409499ad8a338fff194bf8c5f15a312d41ebb9f4723d4bfb8cfb38168ab7438c7d8ac6d72b207eaede35e12e1ae33ece144149b12cd14dc91d593bbd63f4648d51ec66b484fbab48aefe5fbae277f866c2ec390cdfd2690bda39bda4f909b0c3180031155eceec5dafb762b143043f4ec4e578ebd3f5177a93042514603bd5b3409fcd05
  have e1:ae ad 7 8 9 512 c1 ao=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x32184c05c288817332184c05c288828632184c0732e14441ce990c28639970a21924520643097eb94dcea571e8639970a239e4520643097e9b44cea571e8639972b8511d122903ed90c25fa6cc53a95c7a18e65cae1448942644fb78b2184bf4dcea571e863e1ccb95c289268943988ed
  let c2:ℕ:=0xcadd2e56de0e7916cc97d2ac98c682ecedaf7882ae4339833f943014ca49375cd95b3ab783159a183c02c8881d6365bf90c3439321241791321ccf2cc12e3f04540d0597402cf2fed8a28ff314cbbcc0e50da8df6c7cc110172d280f12b71a263f954c9ea196f913ced3150974bc4bc6af4a11d3d77e2d80941d1414f2c3d36d03b532ca01d744ee80f2ec839a160b6d74046713859a8295c9d74f2f6d6b4056c7e5dafed9910ead11cd98cf31512c02c8881a3589bda5895e0ed33efb20e468f80ce258c73406cf79d98dd00b78fb54efcdb03f2633de7f96e7bebfbeacf6cde8dccc3f181174c4bc63f3566d28dd95b735e220ccae2532efa4430a10e45398f2cfa258c123e0331a734ed44be3ff32923a148bbd2631aeb312b79e8c3b712ebdba23b003e5a7ce35e8a165b735ea955ca10d6cb49b86a78ed24bb859930fd86295f955b7e6b480dd0f740393a3cb955b0c5abeeeadd10f56a8d003e1284369c7c56b735bb1aa3859086804f7bd7efb4c8ac9707c59b3060ee4500b2d482b9ce30e76d373f03126f4cf8743eb1fb4c0ca1db618cc3c98d1971a73030e480ddd633034a6e29374843debb4e59181307ed869053452a14bdd1947bf1d2f330f1e539665f353b3e284bba5c64e8eb1337642b9db7ed860e5ad00b20bd3374f83d12551747156b752db255f0a558902d5e5375414d7e0e618dd5832b5a3a3cb36e63e173a880596d4196eb8c158863cb1015b14536a20100e24a2b16a45039bf371a7c2556ca1663ebfbac54d847cbf8b8bb4f32f561284d9cd8043ba54e8e5add4dd2db90736a0c00514da8805d13ab97f6786b41db4c0ea218dd0e4a0d4d4a29376536edab9c7417b00794393bb50ae90c630428c93ae7871a700ae716a139fd2687bdc5e5a4c49f2ade6e49
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x190c2602e14440b9990c2602e1444143190c26039970a220e752290321850c732e144524fa75207e32185469ac8a18e65c288c79f4ea40de6a29a8d3591431f8e6662e1443432a7d3a6f5428d3591431f8e6662e158a6510d06d
  let c3:ℕ:=0xf4504039303fb474e18d763d81daba35b1f76da6374a0ea1f07d86e060b4c22135778a7599f30884cf8356b200d671b9d3358137c074aede879c7568f80196c406acb4800f868911576da65a6c9e14536a2b5e1409adaa02bdb4b819f6f3d7f9060c39cf5f58373fa7c8ff961cf6afc0d21600f4436afe8dcc3d6a2e70449022ee479488fea18b9603ddab14b2e8e923205510d4dd283536a1f23a1b83a8eb183ba13329f10596fe48e3bebe0c81c2200d671b9d006d892d4ccd17bc60ccfbe3960dd9c4eb0f5689d2937ebb4eb5caf31cf1731f4394e42efaee85e45fe0bcd7aec7cfd4ed6879330f487fa6b7eda69568391f43907439245d91c99531d9074795a840bb3e287127eba3fc0c737d21fccc3c92f190e400aec2ec4006f951e19a956d89376713ac3d8c84719c5275e0cd5d3acf91c6b7cee79c8122339f7ac713f7724c8cd5f91bd420174e82cf55d213afd1142f84478f94da81e6aba6b8f83996e44eba3835148f4ebd7548689d65bc74c4feaae8584485aee71a7ae2e25307b90fbbcfbfb479b2d39f15cf7bc39c69e9b6d0065b108ce4afe41fcd682ccafc501e11fb4dd7c4ef6dae1aa86a383e9b734d88bbd806b8a65eb9e41f27468b808ca56cb6c4ebaa2bb73453bbbeca528413a8dcd2bb0e29971f47cfa8d19cee58ee81ab88b6dbd3a81d2feb33bb3e1527f46a1cd0f3ba7bbe957efacf59304c21aee0ebdba4764e9b85bfa847afafef94616fc52b21ac2eccb93bf91bf93ddc57f5adce517bfd0d33399438ec94393cbef6c4eb9bb3b8471b0b45ef443a0b46d231ac437e30782ced86b3d4a13e31596cc110b2d28a5cedeb1e38e78ed53278e374b9cd6e943dc68ce0b7a780e608c1e6909c9a144e6efb47930402e0a43cd695e382e04e58de4c64bfcec79e46f0ab4e94374c86552437442ae8d64f7fe307ba3f73e
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xe96551f5d11f7c4eeabd03aac02cdbc97db8a3ee64657314aa3f8c732b80cacb53cbac0bb1bb123287b5446ac6f94d31ea39e3ba5ecc9d027c34476b3ab71f76448d7e5f4df0d112920280a66efcb359b5d5105186cb38472cea6f0ae78f19fa66d64259a612f4a4f8d14c7646453d4d1c04df4ed16077b82524a483951c0051e12912bbc60ecdcc115de3b12c7b96bcd5d12c7b94a25e65e46fe3618515d722d495d046573255e3b373ba07654a53efcf91bf0894c04df4c4fdfd1294fcc3acd456c48350c970c599f663b3161647b88f904b6cb8934534a73224c58a2a0007892ea1aea84c5a8ebcf892636618b8678e48f916a8008a4e87ce55a34e6c33354002769b641d36397532d18eccc2d72c55fc31f3e84640a77951c48da30a01dc69eb8d5535e2b183b12b56b9e3e14399a54d715d02a4935b143781af46c8f24c50de1c33eeac4acce5dc91ea002bd500c32883bbc4e8e70d757d30ae2450f92836005290be333970e128cea267f7c5521ab838467025ac43d286729b0aef84efd13742574b23c4b6046a78a2dfb4fc50948174f43923df32063ac4f851ad286b642d78025748e47521e41f8028f729cf70cfaf31d2f1cdf73b863e96aafe2e0d1ebfb4e18cdcebfbc250bb9d7913f8eefcdf94d04b5a7e8e3e0d6cb488116b095eb6d975e52ebe5aa26c9e294b8aedcdc2425464e4e734b2dc63ef853b6a90af53412fed0943574e41f8423b9e5afb54d04b096a1059e3e00eae3bbf33f38471a0074bfed78342b23926429c7d35b6cb783f038ca5ef845d84edf12e46c5ae84e816f9f0e649c63845dbe5ee2807326f31402786b408acd5740e280f1a314253030e79d2233034cf030e425704dd74c5b4f5717cf69df23cdd3bba6ace3ff269a58d3f76d16df4d8553a54b290520d43d05e586142e1357ae3737060
  have e4:ae ad 7 8 9 512 c4 s3=av:=by decide +kernel
  have h4:P av:=aa P af e4 h3
  exact h4
def au:List ab:=
  ac ag 8 0x6430980b851102e66430980b851105349046218c861301ccb8511c7349043208fc7732181187333170a241669208641202fc60461dce6662e144734d2410c823f1807431c6202ee7339598b8512113e9a48a410c82300c71880bb9cce5662e144744267d3490300c7329146202ee7339598b8511d0ab
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dt (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P av):P au:=by
  let s1:List ab:=ac ag 9 0x32184c05c288817332184c05c288829043190c26039970a228e3d0c7d3b990c260481ccb8511c91e863e984c04da491274903b9ccb95c289268f431f4c260249127431481dce65cae1449b49e451e863e996c2602491274903b9ccb95c289366252218fc7d33196c049224e92290461dce65cae1449b312550c7e3e996c049224e92290461dce6662e570a24d9890b
  let c1:ℕ:=0x230dec91ba414dd1c5db6bc3d918265e2ba5d36070ce24436c4cc7d022454ddb5822bc888dbb88051603b1aaae243491a07c89350445742800a2a138cd5cdeebefec0fd7294ca17fc8c1ac64e94ca17fa6dfcf89277099b33410384e3ffbac618368e13370587b8c5b68d8d0dccd5c9924756e6ac527fa8e81e0f2de1644401459235105c0711a8124410d86b83c9d0f88500e0f200244d841436baae22cc09d1a3e0540051a94d133d34d5da600e7404008cb16da70eeea4e2a324458215d52914294d57e4292b6839b1b06100db13370609a61bb1b27788f893e0540230dee0ecd59446491ba414dd38815001e16244d9c5a272b33a5b7e23da0aa80aac0330050054a3df28ea143e02bedc931317787480df320488d0fcfa5d40a71dc7fcf91cfa5deb1d42c8cccccbfc4fdc0ac5aca192350224e3704a5b72048963907fa5e4ef0d53ad74f31db556c910233077ce3881e140a196fc50c68395cff329f5bbf83b5257d6789d637d38c284f8b9f44b6ca026d81a6649531f5950f335360916b0911012808e725f0d985f24de04fdc783c1584408ec6f7ce3815e41faf54162c4ee0c7fc92e1e73724de3b6c2852a1bad143ee9cc0af2438158471abd00f276851d13a1114c667c7ce1af42c0cc681526366a75acc5e20eef188b2462bd8f95605d9fe8ba1e9f2897d0b2063991390e7bda2e41f7d3120d73161b293f86b44b04bb23bc415b2373bc2b88bcc586ec8e1ad12f913e24c527d6b3105724c12de1d14012f24c1514870a00a828537a93b0cca8fbd8e65b0a604a5e0a5906ecc6a256f24de1d1402859f260186bcf3c930a65531cca8e204403d978a8805d13b9bd1001a48bb762bc91d0f740e7c932efac622cb9a6894cbbc4b5ea0747cf79e49a812b700318f1d0fea44b62970333e3de78a
  have e1:ae ad 7 8 9 512 c1 av=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 11 0xc86130170a2205ccc86130170a220a69208632184c0732e14461c8230c8613013934732e1446248202de6430139348c39998b85118d3e99481bcc860272691880b9998b8511cf3e90379a4c86027269328c405cccc5c288e89f481cade6430139349946202e66933170a23a67d207737990c04e4d2651880b99cad2662e144754fa40c1602712534994621f0177399cad2662e144664fa4134994621f0177399cad2662e14492479384f
  let c2:ℕ:=0x6cc3ce8ae9143576beec0aeb1c921842a314284152446d809e13e75c6f7ac714e7a5390e7914f66efa6b057e5033e23131753b5fbe089499e0a224539055f4ed5484a8c2806fa50a0537cf648da8280fe63263156115249a9aca692435c9bb53bba48d05ba5305554ed2de02a0ad2f68dbd9c65a4a7c50638af243ceded107d314391a163f589db5e5053e2106293e41d368c3ebfb9aff66ad302b18385af3e455db5d81ecded0dbd3000e4c8436add1f42d644a4c210a31c6e42a69053f2576e08c95156bda628ffe142dccbc5919f611e16e1f947915469e9aea046cdf5ccd06d0a03c0ac2aa08d9f78c7e3391bc984a38f93a4411a9c6f3163e53ce6928ddd1b30d4ed8e3e668280006e69a354a006cd1001750a4343900109cc6ea6c4530aa830061b2e458a11b6b8520335a83149714303388b906ba025d7c9040cee13a0a26798a2d5ae2a30e003e0a38b805d3a83a634376a14434004233d97330af276a24d8186ec6c357c3165addadb4ddad6b814c3914223aea83bc3357cd438e46cdd535ccc14ea0f31a88b6888d18cad56ded37442b838a8dd092f1965681e014f752149100af6baa0ccd5faaeecd6e56d2ab8e2ee535b95b4aae38b7876b1b223604a56bd9364a56bd9707b56e7316e50146a537d9140e5e003a9b9a8335402cf8a3a4de201f66b838e2c0029b9f671939295acc5bbd97170cc918931c5e310f24cd0dd297144eccfbcce3efd863144f244a25fd1282755d64276653e42f534a574ccd72be219838406393bd4d7812cf50f2628ccccd5f91be2d285f0e575053de434919a572215d3144f3357b25bedb5af0fb00f77735724770354d0dd4de37c8a0fd5353a6232c2898cdec911a1c702a324c8450ff260860044144ea6b0f333579a60b1b61bda0214
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x32184c05c288817332184c05c288829a48218c861301ccb851187208f4621cc8613013934732e14482482310e823f1f0c86130139348f39970a2516a12087411f0c861302691e7e39970a241a2f0e7c3c9acc861302a1348f3f1ccb85628908
  let c3:ℕ:=0x2b17057580393ec2b28352f78472cc4f9ca19de149096ad20549e4611ab4819e348478fef10e4fa0ef0adc50d4a19ca01eccd13d1e95e1c1490958025804803b951dd375a0b50f814d29ceab2f546a70e41d63304a3ff41e03656c14bc98963899e01041288f95d52f75c5f96560fc9c212cf280f284431498f10e54e8126728527c32882eca8e3008f8392356f3fed326fa859165539c648d3f5c0396a99602d51014608a320785873604394e435967680aec03ebc3d30cbbf6bbda0b640ce64563bbcfaadc532e3f9bb7c9710328ae44fe648b448ae97c90e74bc7c932ef284ccc6839045f3ba3285cee0ed4a3810ccdeb1c547c0cd5d3e47084a1b00fba3577f2e9f4cfa2cf8044c4b3cc51426616bcccc70da5234501174108c0a08548fa5e0eed922fe1d15dac69b0ac49511d0f1d2f65bf330f5c6fac4cbbc791defe454cdd91207c532ef31cf9d601e4668eae1178524116e5214ed6ae85330f663f161172c20536056b708043a0d9c2063afec74f0930860fa20a3697e9087d56f549213ccc3c30d127bdab568f3eaadd00502bb2f56da58d81ded81740e4c814ebcd483984741f021583bdb2769abdac47d52f2485895989cf92d31549a520521ffe94c80e0ab59102b2474c26750e12b7f24390ab9b20474bfc9314409d3074598e4f09b74919d66531bdf799c110b9d2ba3f15aa01d03944280a8c3e009ab24458fd6272908911f30670d2405c7c705828003d6b314009136107212c6844cd3e24c28158e3e53c86445ac7cc25d3694ebdf641560183db60b283091434d84842e4d5ad11910a3266efab694f4098c500845e175120ae0b803b6439c549c9ddb724c527fd17c605109914354c0f41e1c10f37e6e8a3195335f3c3723894964680708d3e54302b7852415785f30f35cc0b90b78
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x3b5c5efb0a2767cb3e276a22c289d9d35056a14c295495c2815924116cbe31f01b36234f81558381333cf646c278dd0a01b1484694c6d0aa9b1436f9f783d0450bf42f46f4da9b0f388bb058308742eb0a8eeb0afb6d60cf8153b7907cd5644a51487a53b233e278b5117535591295f95836342b18f4fa57219b1b436c1de044aadece5bed892ee05aba8f4490a4cf82814dc0fd2f32e04b14e16ad26b4549e764546dae0163f589a2be0914a09980da4e60053e20e54d05386e660583e0a3f414e9848d6dd2c39053a4b9cb4ce3494d812d79a8bd18ada0e4f8285cc14e9848818d645e0a5e7672c288ac7853694d0e3ad4d6df0dc392652692e72cf89d4d1e7a0e7893932e04b8acf3192f344bae85044e339d72e27e4ddba47206392a46c38c14cd6df0dc3926a4b9cbe75a91181e62840afb956fb88ab59a04202930a60698a02850390c3efc053cc3d84fccfa018dd1b2c38a2236076874f6d446aef68adef32faadab9b8d244c8fa815a3ef58314c430aad2752108c091ba2a30e12407471f7148a4c7cb0492450ddafbef8913e7ba046027b4a009ce84ea1b02802e91d90cac16ea1e8fcc3914d05365d2f58152f753f371f780546add00e74634f89de9e2a1836dac9cb20e70949ed28504edf414d01bd2b4b463a827385b6c4db0533e120e4125dda273ba6a110551e163e5b8c92e5ddaffb24b9826463b3468e2818a76b0005230a8faa69de8eefda64439a9ba5ef14b8bed44ae7d6f302989e901a095e05009486a7a633902095e0b80a94c8dc63cb6304983731cc82727edbe953022478097110a4c48d644393542a65fb4e8d1c7f3011cb45209ddf84c7ed54b3543a70dcd91cc873094747dc8c39234caf1f97ed025d650fe5bc411
  have e4:ae ad 7 8 9 512 c4 s3=au:=by decide +kernel
  have h4:P au:=aa P af e4 h3
  exact h4
def ax:List ab:=
  ac ag 10 0xc86130170a2205ccc86130124b851144e66a33190c2602e1449230de4e66a32180cc5c2892452399a8c860275e4cc5c2892452b99a8c861b01e4cc5c2893a92299ccd46430172f26630d70a24ea48a77336dacd464301e4cc61ae570a24ea48c873359a8c8601408cf26db3186b95c2893a923a5ccd66a32180507936d98c35cae1449d49118ca
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P au):P ax:=by
  let s1:List ab:=ac ag 8 0x6430980b851102e66430980b851105489a482310c6430980e65c28903914823d188632184c0a439970a241265208c431f89ca447a08e6662e14463cae41187e27291328f411cccc5c288a890461f8f24e522652b8f411cccc5c288a9903f2913295c7a1f047939998c15c2893a922310c50
  let c1:ℕ:=0xd6ef616ffa6d958e0d7907ca8f4a382aa09cc6a78ed0e5d2c9cc8850be11273b23e44fc62554d6a692e82812a36ca464573795da0be22b042f77b0871975300553603ca818a4ca0a27809724d8d0aee354407197554c4cfb8d5700e4b8a5e77028b2d273a13ef6439e453c2839bc521b7b4c4251daf0a82bc6a20a16ffa6d284df36d9310e31278c7cca92e72c80390a277c9301def1dbf7c57b9ef22e4581330fbf3a53f83bc5d2e012939695316452828d954e591608cb860f02bc249d200a3bc5749960e60c00bda3d439994a8c8bb9811f4dd0e4057d3127454691c5c33fa236ad443e144950e33750d16b867b4919048dd06baf4f32650e16b7b731f0c9840c50002bf945af39b7455f95d828a4df0c50e439e453eb27b415fbf1bab62ab9f240cc94e410bba8cc293fa23449647818cc94c8d90e7f448d1445540ac2a35d4f850bdbe7f80c0cf4188540d739a25e02443cfe880e8939675752f70abc88b033c430f313b7d365dae8b6410bb2a31b328445836342b1921e9778ce2e020ab5fb45219c5db68ce0002ccad1863325dd750d00b4f309b714d814c50bc8dd0b1561898fe5aa7b61ce525958313f141f30745855cc36927913c982102144a0cfd09b1556116362930abca6273467f16bab63bbe9ad9116b2ed0b405412c79c0bb4196f93ddb2e81cdba5efe3b236ad443eaa60918cc9bc14d9d5e04ebda53848f06a334c16b0148d4376b418033bdf50d374a8d6f3f409a65101231401657de0dbe7c50bc50e22fb6dda78ed7044ea33e27783ba59178388bea3953300bbace74155830ae6831f0244efb583f27d1fc4e78a22fb6c6cc3cd9d5cc3d8d60fd144db619817cc926eee8dd9842ec48a8ee9c9304be7560d8d0ac64f31e113afbf4606980c3a765d287836cb461b3a2634d092c1d161e
  have e1:ae ad 7 8 9 512 c1 au=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0x190c2602e14440b9990c26024970a2289ccd46430980b851248a3873e9ccc861301a8b851248c47d399a4c861439a8b851248a5a33e9ccc861439a8d25c28924533e9d0e66430a8d0e6a34970a24914f207d3e191468a439d0d4692e1449230114f86451a4114873a1a8d25c2bd4492319804d
  let c2:ℕ:=0x1218edfd11542453ef2120a793de131820fe29278ed663e3bc9312b6f39f5420dbf30332a3f6fcde03314c2ed512a346e8163f72a0da4c6d28f779eb1c8fabb3dba1520fec6916bc460c44763d8b7bd338c3cb344419ca71d8e109336914291b9c3cb6c132116dec5ace0f6d2ae85f1bbe5ed9c6ad90d18fd2ad21feb2385b63b289cb54bb3d08ca85b0eedec0d4fb5378b2dfc3d5a2add02e9014a3cf6f9ff89c9f54ec0ce7d9bb2a966959f598e1315325717e197edeebcfe53db4d58ecb0a890e6ad8819ca59837b94198de20d9f7e0e1275b4418b030f6ff4e9529b3b42ec3d23b9ca4380a383514f1b4b1dfd3865f1e7d4c459c85ba1602f154d51833d8ec17f2ce68bfc5b14e265d2704f1d9ccb3a450bb6d20f55fc51e72d06f63036aed3511730d20f6e854abfe42338f63289cb5788eaec794c45a65cb7f100f568045177f41a55e0d98e7dbe3b554b4ab99150946cead5ace2f94016d11d56f6d58ec8cf8ccd90a725b704532867abbd55c171e95c8caadd056b38bed54a9436016c692a71511ae6e6e4dbc6b1ea3fc7b93ae8f56cf0dee6d1efd4ed592a543259166c28d9319db3b47cd2c1a50eef6fc50d44128bce15fe93fea6ef6d712432bf72c2d805b1a54196fcb0aab90467355774e339c2ded50c1bfece38bc94dbc530b151295025564352050dd7feccecf0d78f1d467a0c644a46cdb3dbfd354d0ac2068003d54a0c53b9293b6af5517bab7b912bd55b6d437551bd8b0432add04268914109991b4e0ec3374266ea20835c47dfcc5d067d7285fb236e4a73e94ec261216f3c88db9ae3a487b66323b6f39cb6a42a393aced000a9e01b74440df0de3898c4f9ca3df41e00cef18449cc0cc4c5c2a92e72c83913de00cef1ab694f43e0efcfbd1f3a08e0c3502802bdf65d4cb148e3
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 11 0x32184c05c288817332184c0492e14451399a8c86130170a2491470e823e9ccc861301a8b851248e4873e9dce66430981046a2e144923961cfa73308e862823b9a8b851248c67d39986c13a411dcd45c289246229df4e661ae4e9047735182b851248c4543e9ccdb619d208ee6a30572b851248c454bf1f4e6619d0c1047736da8cc60ae570a249188cb7d399867486411dcdb6a33182b95c28924623013c8e
  let c3:ℕ:=0x34420ff34a91620834c749d4cab2e81d053db9c283537bab0c8985b3ef2e03dbc8bdf304bd33733dbd0f75f4df90d5c7dc68c19316e6ed439c20d30681143c9fd9d4381935e29ea64ed0f74820c893e3fb3ba0719390e8458f8d82d307305689cdf43ad8889d67b942a1a678d629f048f5667ec106ba53593695181a282963ce44d7ac5ac24cf6e85af3a09351e7f8efaac537d5d5d3479f50e46fbd39d4537f14e6cc18e3ac527d18d9cd12ccaa94079487b8a52b35abffb50469b3c45fec5978ffed610638367346396deba856106acbac69de4f7fc1ab46357674e935c60f5ac847f4d9cba8d12e5b4fd440a242a42a672a3d8c3ed65290b48e1504b019ca3d109ce7bb147d48422c2a31cfe4638deb1dbf7c19ca1bbd2135e547a549d36b345c1a908370e06a5fde7b5f421ce0c1f63d5d79106c1575e464854c2503419a9083ea4d50275643063e83836aed39c8eb4cb54d194b066131cb733b9a7053cebcc318efd60a490c981761cc346686cb2be6cd26faad33cd656e69d51893962d4233d4bafd56e402ee15072db6c190001344b41c5cc70e50badd1ceb94bb8b103a3b7cdb4619519fc24b44667c663d1564ba4230f36e1fb2b166deeecf3cf44d91d870db8d6d34361cbdd459695924ad150bbfd34646c40d28932d961731c3037c6cbcc4ccca903d33fd5462046eedb9294f4a86680926546730c2bfc19c663ddedec5ad6ad26f14fdd8cb5eb663bebd7fdcb5d80d0b0fa4ffff45cfa2fb51c336b7221272432004053d3a053b89b48423c07cdabbb9b9235a3ea7d4ef1a5b46473472c4cf19621248cd0d585885aa534c0440d863094c8cbd8bdb9c29c748b43a15e1fd1cb6e470e50d162701339141b6836dc3c889b816509c707e49019196116da094898eb4ebd2384d9c8f89e32d8d3dffa0b8
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x31152a93330bac29592ab99f86bab5439ee2d063c32cbae0594f24e413f1f4ebc3cd252a5ab499c893027526780d560193076a14f3a941d18360e324d51d0d63086f652b606d591a451625c04cd103c5ad6efc0d33418e2f1f7714f2b1532693febc3d92d19827fd8167158cfcee6c150035634ae0462d051797c8a0c6eeb6d28f6ea2cd125b8ebb44cb8988bae503ac4ce5a09940f3107f38930d11cf250d54decaed4dee69b1b3b8b0d518e122855b390e07333db86529fed5e7ef5daabbe24638016714d9669bacb5638c5aeb4f601a194a7a04d85a3c14136158fc965ac46485a092a12f33838f33950d226a1344e0e3cdf9aa1662370cbafb3806465869d003b843470def112d3383344e53a63cc60cef7d905633f369b3cba758932fb69153447370d9c9d0da6d82c3cf9ae0d14c625e6813889b817fd3452ae183e8538d2725937acd095e3a15d918c9413190c18e26e05d84f0c0d42632ccbacd96ccd3edef3aee69fcd74b4411343a01e6eadef4e8165b103dc389badb80bb448743ac18105461206d591a4a0c72cb3b9dd36b90e7bda00ba13641f500d11a28fbb3db1654cdffd504cb7b89b43b1e6deed0cf0ef4d3504610355e791b931a8f7c940a0a8b09151fe1a529673ec5aca91e459e05a971f71f7b5285f31b28509ced5b6e64cf6bde0a104d50e72fcf41ced8dbc420f9baaca10932ccc48f282df2bc01b1200bf2e6eab50287f551740eca16264a0f82f562144d1f24a280a243e285aac301a3d3d48986451c152bca104101c2f4e44d84ef4e44fddc276b1e7b87d50e776b09316beeee499e046944004303f2fffa6bf752b2d50e7ba6d1d992a1eef204014ca30a0cf6eaec20e053734c9d6defb9277bee80ca0e714dcb7ecfe18d8eef5865271e5
  have e4:ae ad 7 8 9 512 c4 s3=ax:=by decide +kernel
  have h4:P ax:=aa P af e4 h3
  exact h4
def bh:List ab:=
  ac ag 7 0x6430980b851102e66430980925c288a2823f1ccd46933190c26035970a249249047c399a8d26632184c07e35970a24924b0e82399a8d26632184c07e3e1acb8512492682399a8d2663218464873f1f0d65c2892483c11ccdb6a3321cfc7c35986b853289369349190ac
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ec (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ax):P bh:=by
  let s1:List ab:=ac ag 9 0x32184c05c288817332184c0492e14451399a8cc6430980b851248c379399a8c86033170a249148e66b35190c04ebc998b851248c591411f0e66a321809d7935998b8512490691411f4e66a321809d7c3c9accc5c2892483c8a41047335190c04ebe9f0f26b33170a2492112282399729d9045df4f8793b9accc5c289369243184ae
  let c1:ℕ:=0x297bc4ac1ab8e23bbcdcec13397123033905f532bae28a7d0b46306742d177e14efcc7804d74dc82ecc9fd261226451fac835d4fb8d06478fd30e9b07494cecd2dcc5216441ecd5c92937ba440013d80231e4a5f97177532b1654beb51df3d64cd04ae1e3050d82533b304d47cafab8501c1896ee2d9cdc94029eef22cf8303af9b355248413fed92e9949d7e3bd0a5327123e6288f7c949210eb283ee6603873572007084820d0004fa83b616bbb14139ae97be5aad0463bfa4ff96723f0463d613f7595b2bc216b86df50e76133c306332605a03acbacfb4dbe26e32a998e3baaf0f68301aacaa599642748f80c0cd09393047633584d5189792b3023ff47281f76caef1814e4ed1ccc96c930a1275efba03456409d19b45d7f50e796675f3515023785b1fbe135712be0496ccd60427e3cd04d458381d9775be94a03f341d1e69b354135160eae061151965323f396d2669950fd330a546229c2b0e320f491da5f7898f765063403903a3c9b855f36d76bbaecf844c8c2c7e76db5fe112caf32b9a7786790b033a3c9b855f87726d92157c32e0a819d3194cb703ed16136bbd86e142b2f51c0816507bfda4ff25b844f4c96e1150e0b865f18284d5d56f169bd55f4c96ccd37bd0356f1cc551384cad21174e11ab496d592a5478ab7cd33536f896bbd86c5f1b9027ba86df060b6f5074e0d61fc77a057bbfc454ce8ed186df28975d8f31cf373ab6e6bdf4f10ca75627290273a38a7cd94b9b5d7f3a312be06ceccd25b94a56409e3eecedeee1b7e29c2b0e26995103cab2bc99166c0502b9007486fdd2a763c30406cd3a4fff766d7feaf26f28fd8ec17fdda5ba9734ea96199df58651349db0bb99404cacffd62048b536f89253355816d8c41da84da99243457752b3ff589792a5873a518142980a4ff091033a05267c8bccd560
  have e1:ae ad 7 8 9 512 c1 ax=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0xc86130170a2205ccc86130124b851144e66a33190c2602e1449230de4ee7335190c0662e1449231208f879399a8ee662e1449229608f273350e864283e1dccc5c2892473411e462280827d177c3b998b95c2c14492320f8ac
  let c2:ℕ:=0x9e634fce0174dfd3870e63445144068f41ac5144988d3140043898050f8e23d069e4bcc7be0e5133623e4b4f8981739b8f898e41065ff78cee76cc9a57c804c60213fb0ab7db14fc2432dbc7401072a50b4c1ba29d0d36b3068f454fb9062650e7f94ba5389e8325c500c1667ea5b1765e24fd181446e8163f5894c1454cce6c017524e85c5011effddaca1cc6c0068f6020dbef5b14189b9ac5aaac18233e0747ae5dfd1d6b8a4c2c0eea14f3a946100e14c43561a74c8c500aa5a3d341021161b4781906a953cc0ec1dbd458918961a7789383e4c2f02816ce0072f5ee165858ad8c40e46d0d1c163a4f8f95a30e0484e94d849894c609a283bd42d4414499284fa0051fc00600eedb28b045879893cfbb68e53e7fdf731c0400363eb49589812a68a0c03894db10302b629eb5ab9bbedb246a13d5803b5104160b68cec5d6bab3b72cc5af61b171946823ba065ab9eb8f7776be04c0c8659a707a5047a9c81a3d45441fc386bf7489d64ad40ff7754cdf3d64ada65b188dce702b31c8bb2bf74ad944e709cce38d439d7dd94ad5239ce85f71a6ef9504448b3f2a07dd40d6414f09ccfa9212432513d1b04a487302bd8c2ee4182d16074e0d610663bbcbb3e7cdaac34e5178374bba0608e3594e2784d56432ecf448b306465fda2ca19e71e302ed1df37e710c9889b892ad8e8b0648cd5954c8b0403bf25d41d0670989c96bbd67bcd8de9db3b3546c1351ac373eb39cb4b50e78e3c2dd5439d9359564f8487138c8ee715aeb5e8b5655118c20e0efa8dccc1142cec54d1281d47a96107419d8c26272733d453150d1ef2b515c6653633753373751c48610b4f552b650e375501e37bf260fa04d64f8ad0f44ebc5ee7d34aeb60
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x190c2602e14440b9990c26024970a2289ccd46933190c2602e1449238e08f87335198c861301a4b851249047c3a5ccd46632184c08234970a24920af87335198c861300e90474b4970a24920cf87335198c86130208e9692e144923a038e8
  let c3:ℕ:=0xd44d811ea25b78070652acfac1d1e575144f950fdb8559ad413eac1907419fabe135a304404a03b7061b4db853074352e7237609c2a0d9128728ace18038e1214d8f8daa0a2e705076a55869d043e5d7feef5063eb06479075890d1cae335771f70ec14b9d2076f52f30656de433e4e0d00cc91ebc450d02471b0e10bffbd7e2d46f9019aeedef9af15ff6050bdf3fb346d134383347f214ccb052e6511b3903a5334b700040d8e1b981b12331b0e06383945ac18a46325a3f2607206719fe4b97c8353e1a6f4c38d5131123a83bc6e646fe8ccc48f1d31b0e0834af29930a5457744cd812bc9c8e12d5d04a11b962728e1b940003e81b63b1730a5d5288cd51590026404b25208e7d161b7f078d25faae2c4a971b2b486f65743ef40d8f6cafdd322030f3809938f51051245c55f480c9906675780ae381660307163d189a400fa64e12417d4c17de60363d403e02b8f4517d44318d1ce7a7b106a564118123504c500447d6eabdbd827b194144580ce2813f1e0e41524b758586d8230c7d5bd82650c06021b34e33013ea7dae38665fa045d60926494ce1213fb6c9d9f5a46c2eccd12332b4613a526126f305b0496780ced307a4a1e141c7deb9fd2a525144a1246022a5904783fa269054a78ed17b0335ab5041989371f7ae7f5753e04fa386104800339880d90c6c4149581d3a838fde6286a4ad2ce03e99338905d39aa41a49a11c6c294a415e079499948232e061338aa85d8c0d1e32ecd681c2415300e1334a4a46d440f437f24187e40ed286d2e9c1e310c082337ed4aa5ef133d0de0862aa1ee490154a5012571b2c4dd10728505b79dec1de079568e2962396813e28240406604e4cb264a4c2113380
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xc3990802f6b1d9d4e1031849d0d8f59d2705a94103069800acfac30e0c13516083349530cad90b52158003f94b40a349312d801a287f7692de7bbd419b0d84af0d78d25e40c642d48560927635bea0e524c0ee28b54a4631331e32e4c1c12525405c6d68b1d250b4ba179120e0d51b3463e5200d833b83546cffd622172a81d45f938424f05bc4af7a356c8d36cca9d3d4457a161e8d51128c6ccd56c685af2d46739d35424f8acc91eb874c8e093806a471d1ab5e31a63edc0d4bbf141935b4833d47154034651b56b816d3919330f61b4bf35aec0104e4ac2d6488232e20c34d8846cc2f5cc71c191210ed36d59161e7abc823dff56561df37bb7290392bd878ba071dc951d624cb194b5484dba337abc82a04e55abcd469b9532d8a09311ec710ec49705d035cbb045eb84bfd36e1f0ab07c8856e55954606ccbb8336436e1f297dd6491381761b13b4707091ed6154f2d45800ce16e918eb84781167dd6429441253e07a215022d70639595f9b38530adf742c12767bd393411225332f05a84c95e3a3b734beb44e0c1165509d5fd5aef32584d78c79046cd44d8c925656cad84cca7e914658361855fc94e8f81b44db0a32ff5440306362545b30033c349b0a24b4589502ad2f079cbb54d851b8333c3b13bb35cff3c37ad38b4180ad21489f14b5ab1def1e4f85b05bd2387917e3dde42bcc9354a89b94e49d3d460cc85607359549b9ebe4c56812e3f7fb36b701e5e33838d70ec79dac61eb8ad085413706c704790e64ad561565532ee0cd816ad26cb0d019a58b3d5aef6162d806725326056145ae3ddeb8d5954064d5c10148521bf8e4c90460d47918150b5216f5acb565512ed81b24ab06ce725984cc98141352d82cb6e0534613bd518c9fc9db0010833
  have e4:ae ad 7 8 9 512 c4 s3=bh:=by decide +kernel
  have h4:P bh:=aa P af e4 h3
  exact h4
def bg:List ab:=
  ac ag 9 0xc86130170a2205ccd46430980925c288c287411ccd26430980926a2e14481cd208fc7334990c249439a8b851208fc7d3c9ccd26430925348735170a24163cfc7d399a4c86124a690e7935170a2419f8fa7334990c249202691e873c9a8b85120efc7d399cad26430925348f439e4d45c28900843f1f4e66932184929a47a1cf272b5170af51200ea
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem eb (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bh):P bg:=by
  let s1:List ab:=ac ag 8 0x6430980b851102e66a32184c0492e14461399a4c86130124d45c288c37332184c049219a8d25c288c4904521ce66430980926a34970a24320b20873e590c26024a28d4692e1448639a1cee6430980928a3e5a8d25c2890c63b0982c04da268b218a3e5e4ee6fb51a4bf5c28934863b074b0
  let c1:ℕ:=0xa08f7725badb7b679c94463be38e81a6e50eb0e16eb0f12c4b1fc5cb3ab5a6eb2215c3e5c368f8cfce72aee38d19ead0c7948616db6c20056959157638c79c13427c54230db58b733c48f19638ead193ac385b7669bba47c13f16ad26e93d26b10896e3ffba72b55a3ad805a6db9ed469832f1e6e512b5cd0b63b73348a16f3c6ddae2df29c24d2029ccda6df4ea301c2429a6c98e5d1c58eeb158cd5e59b0de1c071cc5406ac21710efb8793be7d8fbb43b2bb0db63b193a4d7943ac853baa14f55fa4ee2d8ee5d1c52112da1b6dc9fd5d33e333b0a9c0836735636db517a9b97742386701562a31cbeb5cdbbb9e3a1521712687b1c65ded511eb472db94afd38645ad5eedd06980163ab8d3ae3ae56c26eeef8f3c2916bfc4eae49a15202b019cf0b5571262014973437c63a1521b996884f8919cb56b0d98da5423d6244895c9c6e6c13df15f58e1495c39c4f6582243c092d2271a5423d618ba26f8334376e5fd6637d52a0d3fb1e519c8e8548689a9c6db453c253acf8e42b5bbb6e4258348923ba0daf02237332278a1719e0294f8ccce72d588573198fb727bb9690eb6caec117acf6e3acc971bdda5889229178219e56e2f5a19193e3cf074b67da4f19193ab319562acd0d19336c2ba181e5e198c64c8b695805729c9a4a9056b663a535c47928a7846e6d2ee49e3cfa4d7a16b6e3ac2ad8a19d49c0420f8e72d56826e4f7c624846e2c4ad5af54b919bd2143034e10b1d04ef51135ba6c1a5f40d0421418c5f16c10c283242fe06521b4c5b0665ee47da65911185034e1d944074d12e485bdb316c13ee31f274454412430cb2d681250274ad0fb32b36b44915dd00340fa2638355c6c0ae1d8233b27601836b983ece10b1d7b451da4d454da8fae0051baaf0d57d322b60b98fd36b2d419f5
  have e1:ae ad 7 8 9 512 c1 bh=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x190c2602e14440b99a8c86130124b851184e66932184c04935170a230dccc86130124863b159a8d25c289047332184c049218c4566a34970a23b20ae66f32184c049218acd4692e144763120ce661218b43c6f351a4b8511f0ec63310c0aa
  let c2:ℕ:=0x824e6e535d1644edf2d8084efad1d37ac43641d3eb44eed32938f93618086e00a63feaaeda9ec60fa1105969b887088104db87c1cb4e284fac923488930593bb7f4e1bbb6e6e130d1015795414a853472e06da542355b4c7e349bd231ab344cc3d26ee972be4011c27b4db91cbbbb4c55b95b7564029c6724c11a420d1bbb906e4a596b84c90dc1a691725f30dc569130481513430d589e8b3892460d3d13579e37565d1c4693db847fbf37c9755b653869a62600dd165308a152aeca5b4918363d6eb40984094d89fc8b318350191810856136305c964253d64eec4edbecace51ed4896e55823552690f0dc20b95f8fb5d74a5dc479f78adb489e3f0b9411d8d76e190128f6f69b59b26390af510c40e174416c26cf2e46d114a142835c6452648841fb668f9586bacd868f713a5879f03bbcc5f3ad9e35cc86c2c9ece05ac60f9cfcd5c3a134f5cd1e5d9bcc27ad1a3a8e834536bd3220a3beb791504d0eedf156f61fc49efbcc74dd920f83f7317c57be45c10d7b4ce51cdf815eee39fc5f8f09bdb5c35049a8efadf0a4c5b58498d14dcd7596e640acc959236e4e0591d36627d857acf0ec13e1dfc6618b48035af5d912d71d550db845ceb15641581b82f66a0dca4eb8551814bdb4700e8f3ef2c18cbdb455ac3e1e19d6020e52e3945ab9ebd67c9652f605acb55bb87e1e19d607005a692f88131c54324de07cffe2e5dd21fe16ed9050bbab3c2656e3a1166301b6f312b083d54a53eb0c6ad90d18fe9169bb8bf1bcd3e051bb879293d4bc5465fd093d6108d1b3ceae5918c0fc6ac2258eac60cf5fbb7b67183643469c463f4aba4665aca1420723d1c7e21b8bae3149f56385bac3eea81c8f5c2bb506b26238db93e369bac30d5f4c213d264844b563c6352416cf6e14cf8c23c08206d591a712fc71
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x190c2602e14440b99a8c86130124b851185047334990c260249a8b8511c7147334990c26024a08d45c288e474b55a4c8613014a922d4fa29046a30d70a249a50e96fb55a4c8613014a929f45208d461ae144932d252e96ab4990c2602fd4a92abcfa29046fb5186b85124d0c5a4b1aad252d5e7d1487411bed461afd70b55127526863096871
  let c3:ℕ:=0x1efdc18ead7addaadd0bc186285bfe8e32a5138cb103065c2c1004433c3f8fbfd6f4b2a216ff9c8430553316ba0713af80e7b3e9c74082c2a4b570aeda116887a4e38ff9c956f9141388459d059b04aae81f8859c5b2a2018986214d8eb33b1c4b858723ded9c33b91031c5c887b99e480c08014ab2d2868ea5e315619a14f606ccd1a4c1204f5a181b1a7c0e1ff420d177688d056d7293c6054c337e86956c8531c913b8e4c304830d1dbf03390af016d815ca3f96a235815313951e208c766a7869f04c457112f3f01a5fd7961ae51c3814e060c4d5d5af1dce470ee932451c300350304697f482da51394e9814e4e8cc46ed14c3a47ac458773b1178b94a3340c237f4d809343183a1472f215c10316729d7540d4d686aef20e5a3aea394f81166eb39472e5954f29686f22d761cb6eb72464ca59655368729ba1862927ad563da565ceb5c514afb73c40a0d55311b6d7298e4bb3c18e05863c83e53b46c3995fb6597b83d83aab817e079318f3812b7e03e06d2b1b83c3651416f9c95ab9eb304815b0b88235d96b27c0defe1e586226b460c0d38f88ece470ee8800933593c8e95365a184ed71111665104498d10f29c8593e1e58602462da02eb6c60e712850a0d3deb558d597196dc51272b48c60e05016054aadb9c14283763c5384278c68f16f21ca63cc23c27dc468ce51d1ec56de2e8627f3a721155a165b5c627f3a4dec557146009aeb736a632430c3ac0931b555313544cd1a439db13544cd1045eba4ff96434a5673cd512de65f40c9d8d8f1ca470ec945721b0b6443502d8084dce364c345bed0db25b9b803470c82d80b6cd6dce3611bdb3b6c0a60240915945d72513515fc4c34498c4ec72fe9793e729f140dc86098c08c4ee35
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x10d2120544351e3f1e0f421f7e0eeae11489c83460f414ac538845d52a02ca5a17867697430552902a524e9287b55b1737ac7081834f4a94b3d83b5137d6b4ee55210003c146ae197da5bab08c2846e890489914d712766ba2fb55f58127669d555bdc2c80788d1efd4ecb11126bdbd8c64aa11903283b421f56f3ef6ccbbcc73c6ceb178022ae95f4d71c4b13afed4a29d12c3513af7c686c9293f25777d3ab3886430865f955d47d916615c4c891c0201de377972fc8201d0137837bdb20561087e5888b4d7730c134700af0cd8c8d1f558d2954e693b01ca705ce095c6698148baa00348275a0abe94c6951b3d19be8d38043c2675685417543a1cc0de4410d7d1055b134210d22370f27033b96646013970f8c4ebe01580531b7c397b8662af10f212063df2864c128a84164571489851efc2acd4e8d245719d6e828da5604323d16bdab7535a0b173604217d3201551241274c64c183d0589ca28d0699369cd20830f7397ac7623e8e9e4cf8d058ede07158333b084555a953258ec63b8a0c52cd2c5033b0802622a0d4a8c6a04d50ca73fb51c76ac4ac692c2a962952a11663065531c5c9f4dbcd54fb8a0c712a1454b00b1c33b30b65d0405ba018e60e604339ecb0ceca2f1d08e50d08138e144e0971d9763d228e124a330681907da4672de1c57d72bc521e09307912ca001b4d4cacd10545d30cd8150288e8f48918c88c0aa15918c6841b51e1a2836ae2cf21a3bb0253ae3ad9cda9c650f8123a458128be32c31bf28eb4eb1a3bbcd428d60d8822a0a8cc6ca0d848c9fdc4b913b935eb48fe1c3f9239c2ab935ebc042a1932e07c022b8ed54cfebe31c3fb0644e8158b65736d20e8e44ed09ed7af40a985b9c3e6432e07fae4c2b21ab3bd3
  have e4:ae ad 7 8 9 512 c4 s3=bg:=by decide +kernel
  have h4:P bg:=aa P af e4 h3
  exact h4
def bs:List ab:=
  ac ag 9 0x32184c05c2888179399a8c86130124b8511c4e66b351a4cc643098092792e14491b99acd46632184c049201e4d25c2892473379acd46632184c053249e4d25c28900a2c79ccde6b35190c260249e4d25c2994480499ccde6b35196c861301251e7934970a6512012773359a8c8613017e9b4947a1b0c7934996b8532890e804adccd66430980bf9047a1b0c7934996b8532893a9b43a00ce
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ea (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bg):P bs:=by
  let s1:List ab:=ac ag 8 0xc86130170a2205ccd46430980925c288c287411f4e66932184c04935170a248e3d0e82399a4c86130124fa6a2e144924d21d047e379a4c861301251e8a3e9a8b85128d34873f1dcd26447a28fa6f35170a231e690e7e349871e8a3e9dcde6a2e144544d21cfc6947a28fa77379a8c35c28889
  let c1:ℕ:=0x13572a6a41afe2a2c6fb13ba0bce405d062a06504f9c98e35426597a560218ec527f4108022639e03301b1a085c2777d115dbf9a091cae0ed94981836c17d228542289c115a29914c8186b957108a4623629ee3ec48ccd3d352c2af15288cd56d9159b924a51c5499c05ba8df3203ac65911fb54cdc743ec2ef6f614cdccd3e82ec4fc59c3dafaf550c355c5f1e68528bc7cdc63085a1ee52f7c63f142b91befce499cc2b047088298a73c92d71d0b86ac48ac7d283eea85c51e7ef6c511eb1e3b1f7a1ce71de3b9c286724a16f1ab509219948ac8108785c5880a3035d5b72742b19086ac72745449bc569408abace56c592a55b080a3d2a46944929d52c43b9a90ca66196e44111f5480d5f4e07d615a9956fccf8e02453e224914e758333ba42a368558d31c9628e388fea4243e35d31edf3db8e388583a42a30d65d1c729a49627560d598dd0913765dce95424c6268623f845160ca1718d7121cb44b1c2334c1885fd1a2285480bb13af294f88adb5c3dba00a88bac0420f8ed5a42401b294f808eb4eb7f793dee2d5adf360f10436d554e8cca07dbfb044f31ee133c5ecc58217c39711aa2b3385a50253536715cbf820a80b38c4ade2ac40f15052b911f64248d4d48b13828da5c25e0cb149f0199ac14f180a345ae82c917d4b585014c6fad553684f1809c5c5f5c0e160e70aee0c7c8d04327650c25809c70328cb5606a058318708012bad263b435715891a08cb6455180836453f68160d70220272aee852354cde207d484aec9d80e54768c02472424094cde2091fc553b8b7336e522d810227bda0e3043f5400c38fc5c4b353585f4c841092749152f7207583020a864f78d8fc9c95d987211357d204302005fc55bb031cf53376f4f0fd0c10f910e32a
  have e1:ae ad 7 8 9 512 c1 bg=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0x190c2602e14440b99a8c86130124b8511850e823e9ccd26430980926a2e14491c521d047e399a4cc643098092863e9a8b8512cb0e823f1dce6693218092863e9a8cc5c2892687411f8e669301245a863e9dcd4662e14483c3a08fc73349809b49431f4ee6a33170a22d2113287411f8e669301250c7d3b9a8cc5c289365a4261d047e349809299431f4ee6a33170a24d968ca
  let c2:ℕ:=0x2a3ba18728c9f53acf8e11a16429d4a1ece09d484f540c555271445fe285c524f4743d6a7c96c0d845459d21d87d1150a200af6c5a218eef5c0a622ac6385badb9c56344bc07292c103dbb04cee703bfb16d71c33e855c524f512d2312ca29c216a570d413e874f7c5047c4c45cf5fa9b994f5c85af6fdfa9bbdb8857112dcb0ac3171493d33bdf716e85bab487611661a64d4452cbe31c8ff1697bccef405045563245c16885cb2d01b08df49d5c1c5adf02cfe148f286752161577da16429d4880e09d484f4555271445a628143e30a304d4e58327223fb491834f68570cfba9e485239460d3d5ebd766cfdda730ac310950d4b16f88dc9213d3815549c59e11661a6114b3c4ccef7dd0035705a2172d05c162c9972d01b025a0692a2c064b4ce6d7112bd564500317338e865359416da29aade8f2444f6bd52d49af53d38df6ddba0e081a4a8b1719412bd569848e91a662870d33550eb37c1e05ed3d2e2a5c488ca0dc545df30a550a51394190213bb3bf23f65139419203362d5c5f025c4870cfae6207d2e2a5c488ca0fe880d6c7de3550e8c9865dd0b6222b2a4a627086ac3dbdf74d55b38b04389d4830b9e759b653034e285482c2837940816ca83559bd352104cc18a384b5048080c594f4384cc36c8af16d7221723266ef50740a0eeaf42cb8a8a0f7dd3556f552197bcbae20b043b0aeea614d4627198c5ef55563adbac3425ebb64a3864084d49d0c33bdf5d556388481f44ebe1ed11203898649889165acec7d420a55b85b3e3d0b50428fa1f12eeae1ec2135ba68c3374085034eb846b6d58e49242cfee23fbb5435252672ca19169570fc5f947d42bf31154ab04bc4e80e70511fecca55c5f1f50ed91f43286fdf0cac685085c08886a6d91487644b
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0x32184c05c2888179399a8c86130124b8511c4e66b35198c86130124f25c289037335198c86130160927935970a2411ccde6a34998c861249e4d65c2c14482b99bccc643097e9279359a4b858288e682399bccc6430924f26b3497eb858288e77333190c25ca4a08f26b3497eb858288c87333190923e411e4d6692fd72b858288a9
  let c3:ℕ:=0xc3729953a04e8c2d50a4505727d50a02087244568b47e4cba9da1080c851f4d6d0b611b30a46cf037c9f331545acb98419b5aa67043bc816d80a97321e2614f26fc8a98005a0b0eb5cb60f22abadb72b51542aa0b20cf488d814a6933029592a92795085c4dbe242929f092414e70c2275726238ca608caf29ce441ea86363d13e003441e0eafc641def8d077bd163ae35009142cecc14a76528953087e4383ddd4418231b7c4364dbe0eb401c024c5592a54253745312a5490c4e0827c37b58ed5b35955ed894193a87b31b2af13895514a69100d13a54e40a4424104291051e04cbea9270672f8d55c2a0a074991644d602b06570e10834012609f494cfd076912908310673ab036d37bd94a11451099e242249053075e5104585137b4364d1c40fc4a69079e582dc16441459280a889221c47041be0f7a9c16c4a5b95648cca95065ff999b35c0a4a78962724e347ba5676d177f6546cc1c6f12b535a4b0529449b35d654c19ea3a0753cc587941f90e03450ce9611c7f066953a0ea4076919b64c78d056d293a60ccd3f2f729820ea21e35189ac2116154d0b4d8f3dbdbcb2a233e340d064199838801d083f8b4b0a4a6493bb224d0e6ca85b99193bd4a829291b4e1546ab759133bb2abd5524856c093e4953b3fcb4a4eb75aa680af7e42cecdb99547140b6b2cb30b3e4b2cecc215d69969b924e174c50cdfbff2f2128083a657517b43699387a9b4c0912a43941924ceee5282c71cc67229544aad72cc2f0070da303521bd94adb2414685efc0e7b50ef8cc2992a30a64b043c4d04f355217b813d045efc0e7806fe0f951c96e79b24ecc5efc158cef7dd0a557221503135770cfd43553d05895dc07993c729
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x132c4ee8c143bb96d978c52ccacb5d45680d943c76c6cc158769955110aa3a7c315cd421114700adf8b95a20725663816b47b02b641664cc24c0d83367f76b5aee44c0d38ca55998b5037884ad80922d81cbbe4102d411812530649ec0d3866107a2e32536059fdc2158118164184756249d9d29882125534183867580aef904c28f0dd9a5f2faa3a78ab0a02be0810865092ae48c24eb20cf603cc1236c70ff94e22d088f3d1aba670a321fac20a02ae561a500810327e4d528b99f06e83e2b853e832b6a2b02f27fb0a3418302b6c1260080a42fe1aa97a9342e6100ac60c86c1da64452e4c96a0cd1058a06b51953441833bba4540e16430630aceb74451608108433bc1458202bf3a8dbf2f492eb0c00306d4420d17c371c314bb946bd5853f8b94cad41d2cdb602665a4227b114d8c90802632f24b66d45604527b2d56ac2fd04033ab48b0a3ede41619a4860c0adad027e6f41074edd7e8403568e122d81025669b7e203cbb6c391454f1914bd44197d5666d4562d9588a61f8b5669299440211142018d06168dae940cac6941d0eec8852d20e8ca2236074d6cbccd51b5cafef347bfb04859862d488491331b287327336fc90c7b620a12168ea76201a8821761e89ed3dd292303721647e5a483835cd87a21593a9c5b4343b4f4892248ce32145df0864f1b7a5a7152ae91cc522b0da6de968f0d223bd5115c97cc84cba8e0f615a81481821591e969c5e0735f43d866440fb251b5cef5996bd0d46ecb4932bab5512c7902a04e07894fa6db5b3b02204f901a6de96a9138154f8e055087e10122d5ea48d7afbce810c358b08c37ea916bbd86e119ebeb81c2913344616c14857c
  have e4:ae ad 7 8 9 512 c4 s3=bs:=by decide +kernel
  have h4:P bs:=aa P af e4 h3
  exact h4
def cm:List ab:=
  ac ag 7 0x32184c05c2888179399a8cb6430980b0493e170a243248f27335190c2602c136927c32d70a24324af273359a8d26430980927c32d70a24da192679399a8d36932184927c35996b85126d0c83bc9ccdf6a34990927c359a6cc65ae1449b431d2e66a34990927c37dacd36632d70a24da18aa
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem em (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bs):P cm:=by
  let s1:List ab:=ac ag 8 0xc86130170a2205e4e66a32184c0492e14471399acd46933190c260249e4b851246e66b35198c8612490c803b3c9a4b8582894573359a8cc65b2184bf492250c807934970b0511d98673359a8cc65b21849244a190074793497eb858288ecc3b99acd46632d90c247a291286403c9a4bf5c2c144763a310cc643091e8943c31f0f2692fd70b05126514773b1d0cd
  let c1:ℕ:=0x199f2b35033e7486ed0d294e1ff33231eb6735ae0326bb44931c7a090e5d3e5b4d0d8b4d9d9f0d24d64255c96fb7ad6e07a1946ed91b510608e1a15209d9d38cf95b4d3fd9d590ef0d754e3b2582f886d5934da6581408b8e497a5797b7fd937f11ec792178009f0fa0ba1f960a57e418dfbc30bcc2d154930ebd27c5aff7053e5b4cd9d8521d67bd2391794e3b434c994051cfcb1e58a5cd5c8538c81a0953020800b56430f9d357a6c4502c35c11cb1b5a2e7258eb2737a3835569d902b3a649853076493ee9538c210d9db48a169986cfbc026e14d0d226e1905608c84191802b26453126c9350da4d778a158ed05815102a52e5ac5a91f01a4210d1c10c1485893296f95ae2e24ca5be56487d37338e50d2cf799a05598cb0a02b408ac4cd54354b1a4cd46525799536dccf012931170d42464f63c929565bc1c687e48820ef82d03b60b349c295451c733434a14f34db7a165947133b98e9b0a1b3fc0830a469565581369515712285765646099b3aab507609598b36063948463f47bf466fb45662cd22da00888cfb9d6e55906d473db9638c88c8a38e54cfa40c62bda0cbb3d637e40c36c8865386215c29358dff0015c172fc69ba557354696e7b557b7fb56f260515c10df0705c841ccd22850a4e3cf522c0a81d470888d4023c980428548785c783c2756bbfd3564fd020a8ebf0b564970499d091595e7293ee476743294cd870bca4a1b4ae51ed21546e4852e7c574b54bcc2241dc96b52d460c0aca29fc99cb76223bc743daf833733a83ad51ee8121589b61f924c6569002b47b43bca6e58e62946de9f5661a461ce0ee5946d3556081171521793294e3b4b0e3bbb6e6f09071d8691d6fa464ce183d1ec599330379360c10459fdf2effd14c7e41d332b
  have e1:ae ad 7 8 9 512 c1 bs=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0xc86130170a2205e4e66a32184c05824970a240a08f27335190c2492e160a238de4e66b35190c24941170b0511c9208a3c9d0e66a321849c4941202d65c2c144a33c9ccd46933190c24e24a410480b5970b0510c128
  let c2:ℕ:=0xf89bb1c601250c97d6308f49d99408a9284c242be995632b339778494c0628102264caf9578ae8248322d25cc336f8da967340268c28e67bee3be0a150497805940a1a4519c02d9a5f06673b9be2f8a05f9994a990af32ba444acce5de140981999c0bd4d1cf0c850acc12b5d4ce5cf84970f7be24c68d43353deff2619495c58e2a5c33eead11f2d3d12b3397785026e0611fd3ebe8f4713b6388b754964903347b1544899b05931cc993c8758307108d6cf8a12a45ac454f681a8b7ac17ea91bab48347b672168016ed576083a0a5d53d0641d217050262099a00128f0188104589ec887121638c16e83a4ddac790835b49433b96442a06d99210230d020cf247265d272759250b49ec716c7e4290eea704f0c2142616bd46d70d1ec4edce970dd2c316ad78c54e2cd056e33627471cc6b33836c1bb32b33165ed48b20355b9131cdf3c351b06203b03f1d6f1d0f70b486931c0bc6c18c743c81c247bec5f055ec43056d6bc919b29619d3f2d4cbd8cc21945e9490ce8b5a19b0f31d1f318f853b963ede9513b752572938e62a42c0818c12ea75e944890caf07d5296644f995aef1cdf5c3d8c242ee5227e6ec7b7d9fdcf0e6104347b543965099ce19e5543295f98219bb4342a1418d6bbc737d70d67bd6bbe68be6159baf512da3f2ca4cfd0a4279121b6e7a008b9633085b2690e32f572e12e4996890cab3850e550b96b217e1019b36308e43403c76254033af8a674827961878098a35c95c9be82b95905913bd3b92b9445986642e69ee932ce16d5c98241702d82041f954586badc69de32e56858552f3c1471ea0810367a6fbfe3104acddcd624df55dd82b35725b295a593e44431e51ed690d3e214413e7c642556192d9e859953295f929441823856d3e445953724d3f8ee1
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x32184c05c2888179399a8c86130160925c28902823e1e4e66a32184925c2c14481c11e4e66932184927c2e160a239208f979399acc8612fd3689873e1d2d25c2c14aa252208e66b3217e899d43a16f874b4970b053295449b44200ce
  let c3:ℕ:=0x2b5896e190756e8fae5d3a904c7c8ee1895ed6e4195420e49a78524e6b9071a175678f4284c48db93c5c576103925d556f07ead6685cd31b84e229002021253e4065a15492730900987b214419a1234c434d87005a856489714a2d60bc186d4d14ebb66ef1236e4f16a75691712249318210d2261b56489541e3e53cc719bbcfac68f70f801b976b37baa16b586692e7c10da6364e36a5c90e7f05366928b57e00363e68b5691074f801f8b9b9b66b04cd3a6085538bc5d4f801953a45728f22f20ccd8b73ec5acfad5998553494e464347553166ef756f198c97c7846558236eafa2438ee7d3837b12b34aeb6a75595e65ed6687bc6b83e3b6c35030f333496c2059d56abc7c9a4f4dda9a32a9963e4ca4f855385c3257291545acf9c56c0e84121a30662497890006d64aa00614349452615c885258e34783703b8d5100034df6d3ec189ac23f005249a88540f896858865ff44ef5081b458f94f3936310eb1b4091ca8281c41b89a749000d8392c106453e3f531e47b4f1103eb4940189e454687a109bcce022561bc306a05c722404452695954535011c53d22c768504de9015ab9eb006256b8b48a16909d905c0af0c098857092a1c818b521504d94de90192e4f749606ea049654a56579407b8505cf82451058b09be16b06404f8011058512142940ad521580eeacd45c25251cca5f9c69a66406dd0d356ca551108517392088830a173624b528458854002565017aec40ea0c48d51b95650126b780a06510015858925eea8684f10c3dd440d255848924c67200368456a5ef5fb3b3f03f36f3fa940856715f2c50d4efe1519e3b7802d494719c2a4a02202253e2844b1b48850235b1a
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xbc42ae4381d066192233eb0558dcc89e012b2d619bc0098864381d828af83c0df9298162e50a44000dd60e02237e14826452662ed817e505816000389bd4cee5c11101da96bad7566103b4538c56c210d9d3764730800da12ea6545d745a7b74cda667d56fa5aae2a501ad33a335e973cd4a3c652cbac1a69592890395ad03a3c6791e313b2ecf9831e3700b40ac0ec1e966af5be14556ee4154a609acebad94e590802564ab630a56aed292284184cb1949172215600bd3bc833018fb72279021e2e1e33c6e80ec058c72494b16b3e2636c893f3e67e5002668468c0dbfb0885af2e71540d72219a03b0d33151101582190f0dc53804356ccfac70f178330e24c5f0a66496860009015accc556946b31ce24f1ba0e4b13dca3e73383a5cae30222726f20ebd74b3801479e1468eece9964728c899254edacd71d5043bc802b76982927e5b14e13d80bd3b460814a8a03cfb87374b3c449ba2616bb1489763f34218734d570e0a20970c9b974b754f1bac68c3eb33484f6526366ef8050669043b84552e4987d35b52f4455a4263f97650f322601d508fb559c56b30fb142fe64956861855f949a693c5a10c9ae4e65954c5a914410c5ce6ab0f592c68c9e66ae17c35289481316f66b9071d568484e78d4a256e4f1717e54d5da987d7e884fadf2317d2443ef6597619758945ac7d0433a5f798c1080d0431f5f8e908c1aaca0d6d4a613218c6567e1a88562e69a415235b1f55a49f0fbb895485516b38bc3eb59b7555a78fc14a41e659176b563c450ce068c0972154e9825220768c3078342ff4e868c50e490c38083af0976592660a99337f1cc3a6a655bca4f040a46cd9d665260ec2438d3d385c49b
  have e4:ae ad 7 8 9 512 c4 s3=cm:=by decide +kernel
  have h4:P cm:=aa P af e4 h3
  exact h4
def cl:List ab:=
  ac ag 7 0x32184c05c2694450b2184c05c2c158a24d184d26430980b8561d160a24d1c6d66430980b8561d1a4b051268e46430980bf561d1acd2582893462be1ccc861301d0d6692fd60a24d14f3e7c321853a863c9d0e66b3497eb0512688b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem el (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P cm):P cl:=by
  let s1:List ab:=ac ag 7 0x190c2602e134a228590c2602e158a24d144c8613017074562893451be1a8c8612e158a24d1d0a46a33190c25c3e158a24d1d0a56430970801f3e198b056289347429d90b8323e198c35fac158a651268e8621f0086d
  let c1:ℕ:=0x1a1f06c5f68a43250accd1bac59f50b4d071244002482f6903b30b80be131c517e1ce8c7e1c01439439bfaba43aa2a3018086290248230490bf916f6400f31de72aca2c86f652b769f133bba426ddb20b126e3612456d100a253140854f02945d5823895c2a0e79cf2189722c40df8fcd8fbc21e785a4e889595053224c3a12b219514389661266048974bc84995674bc85829101b18ef64c213d34584da329b2102ad558fbc1b90e3c840ab53e4c572e510a3b0a6e12767c042052a1cee925958207963b4e327672e6f028da518c64f49abcdc1fd36e854dba032256cc325d26e3edef2d596e23053a038ebe1b4a197f7439339eb49b984ef9f052e526c79e06f112d5971ca13493a46c14852e479604eb48cd23efcd5f353b47630380acfadb981b2ca2b3f51068c1f510214f850e30398173213a90ccbe380694ad5f60269993ccc0600ea95c27193d9f50b3d5f330feda5a366c21b4321944401a30b60010714b1f8858675800fa64e06d3d26b6b75194ac2718652e4c6e64d3d368420c3431f6cb508215317cb08fe38cf2b681b2c606c664655ae5a1439c36da455f568d81603ac1373053b6eea652153b8c474325f09e258ce49ce32a0e541fab2270953613022b7d1a0808602553bbc17f0c5a64b1415db11b2d1f78370c334308437c0fce02491c409723601460cc3583ef013012738dc2002af2b38c1b6f1d4ee9576420324d675718801030c082636e240899a679910026a0023f0f80050e132353b12bf853da228f44358c4b1cc55608269d4392cd5b3be73b97953f2b60285329374336ef5983122010bf94ecc122010bf8018130eab45dfa56317d803167591b0bb47709f2ebbfcc97ceb983ee3dd05177e9578326
  have e1:ae ad 7 8 9 512 c1 cm=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0xc861301709a51142c86130170ac51268a26430980b8582710074302b14ca24d11d257e34998c86130170803a18160ac532893447519f8d46430980b840181d0d2582b14ca24d11d08
  let c2:ℕ:=0x6c64d413faae587ab2eb39f49cf4526fe5ba124ef792b45ee193048c53c1866ae18c119bcd3c3a2752c6e0fe17a904b1c4afcc5255a186f8aecf50cf47b241e323573b9862c4113f338bf97e07523b86de6934163506d7ae18e94e50b4c952807a6b800456006e69765ee31f40de41528b6e8ced36fb23b4c2cfd4619fba2b6d610f1d1c156663046866cc07d9fb837311a0c686eddbcab31277a1c3ca531adb2eb3312736b7fb6b6fed61d17a1082d80b794a72aca2cb8f1055252c42815801e773f5b8639e2604b63618e78ed7157882e696c43dd479ad5cc3ee7ee517a43baa1d611c1d7b38347a6d6aa7ed5ccc8b17a5dd464daf76c6136b6b4bef251d460f38c286376da15cc791f4289cd48e4d213574bb73f99fb4d5c15e0a4e97d4a30fb1f776e7ec82e293f49918618c36d80c951476d20b573a3b75db2d394e24ad38181431c779f52879953344715c124408c122fb7acabddb42fe702cb82b3292cf7fc9cd792b5792a266db87bd150bf9073c3370693f91a71cf3121b7f5b9b0bb71b060821b1494f145a72c4caf15ca776c66ce0c49cb8e32ae339af51db49cd793c1c47528b43b6c49cc71034757a40fe67eccd13bd01c4e1b10e4a77928b8c7043537519b219ba0bc94752fb65b6b42b38cc8c49f76d82cb8dd0f48ef2ae336d1f479fe4b808c84e18d3208b9adf5be204412f454a60294e7b0ce318d6c529de7451f67ed5d2eac49cc71b22ec94830879840a61ed29de745986b618e78ed9a5b1822efe74574715c15efccab312779b4a77928bc4629087758c6a1868f809270012d8d2c6a103b3b525716696c5252c7dbf928b74704ea59a64751a30fb3a42181f776e7ec18751ea941acc19945a86a53006a9764c79b36903ba9629f630e131cc03a
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x6430980b84d288a16430980b8582b1449a30990c2602e15874582893461b51a4cc6430970ac582893474391ccd46932184b85633160a24d1d0e56a34990c25c2b0a03e7333160a24d1d1066a34990c25c2b0a0e6662c1449a3a0f8e7
  let c3:ℕ:=0x90acc1e0b7d964fd24bd18a459f50b463bc3384e8d1c40e84d00043017a30e0ea103b1e515c0f29f04d9f672b8bb2f42d674335f0eea54cb1e06ba95451c6c404e388f1ee4ce30d94fa9566f3d062db11e514806215fe5016c4f9ea70ecbd0ab4fb8c3b359d493c77a0dc7ec1e2db124368b32500cdc7dd19342292150018b9a6e1945dd2eba5b747f90f6e1405b1596cd004335d321d78cfee50c91c593c0aeb78674fb6c490c2c3d64dd1b53d3b6832eb36cf22776d30070eeaefe9d6d414075afd391780198dc7f153264de4a7354f6334285e2d10224d006d035f7b0c974c872277b8564ef5c0f734cb92675998c711fdb963a5b2c5d5777b1deb93791d5fc43374490d94f45503fb666c56592483582f90372bf850ccb4ff6dbad321d78f6ece4f71bd5bac58c91cfcc07d42d16dbbbd6512272b433662f3387f6c6132c099ea36d2ebacd00145a94e0ca12a4d13cda0cb1593a35f54cbaeb92f64a12c7b1be16dbbc564d1cdebfcb4b0245be1d93f93f73e9638255016be28b4a7790d5b10b5f516a35d6cd14ca33c7354168718003d2c16b9315155967b23b4b3024f953d372308202cd24d257150028400c00a1f56cd80b34b41c124084d9486cad06b5142d703ee7fb856112ce4eca2f45fa06a941ad45a841aea5be7fb1a18b347fb1605b6530e3fe71cd0b89a1658373116ce884acde90c8c738d215204330250b1db805b653348550ce4b79b2ee1a4f3526a16f308a64e6cb4c0906bee1a513bcd18eced1883559f2e50b4c5efb8ecd30d168468cb29563b303c469ee843b4637230d8c1afeab2e48f93b3003684ec336e3670596cada41c76dddb5532b690f376c9082d5cfacf96f7928beb32b5490c1a0a67eff96d5c9861d418c66cc3b99f73119b3032241f43845f57c13c
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x1cd9cb635957a4036430634abc76eadc33caedcd7ae41fd2214aee44dc33cccf3ade9b32d04ba4b90e79e914f0ab5406d79b10540aa1a335b3b84139239b944139f3c5602c60d0b41ef801130eea1e569d6d5f94cb1bb5d78036ca2c61be4675b4139f36d45100538dd7589bceb46501c4cbfc92b40334227a30db483227762b6a4a6382cf2d58649ede323b2bb787f5a12c403756b5b5ca5188bad0a7367a04de1fd2c49aa5d9356f623436dc890b1f677966564f717592e8b029e77b837550027a597b0212b28b4a77993bdc0d4658ce0625609e259f3147153a025d451025d4706eee6bd7506e56409e7ce7918ef89b025d46ec71ab6ae39e65d10ef193302150599f514679c5598cad751bb2019500855d4956d59051c4528e52096488346448ce04100575fc206c1e22af6b4f1bfb6d432da0f02d00e1b9ae1e698a37d4cc97e6646081753255ee799837b7c8e875ae8db46410925812760e841f31f4b935b3aa66590fb308f4e90862656c67ed9d664aaa998c13975c3bd93e862930664cb47b21d7f650a941ad457e6996ebd8598d08a593a32ce942d38c6a1ec6c59668d3a2c2a3a0d648a80259f9306bf73160b6a998d4c1ad451c2a023d83a0343eec50e301840684f18bba94e0dcaf64c2d1b4d97d42d1603b940ce131c40242c92f663532a8a92ce4ec35c030f6e86fef64e296ca941ad45a861ae29ae45ef7ebad3c4ef8e763ac596f854002a3b2d663a82b1d591804338a462dd1a37b8fd23b70f9284f8950a5a9f0c823256f5fd560f53e659e40a5a9f301826302430c24398fd4f51f300104764965bdc2e49220ab192f707f983683586f8e596f76663a4b350805d3636aad0cff5cfb9e4c365475f8ee085d9008ecbcef50c8c4e6e59809a406d1d
  have e4:ae ad 7 8 9 512 c4 s3=cl:=by decide +kernel
  have h4:P cl:=aa P af e4 h3
  exact h4
def ck:List ab:=
  ac ag 11 0x6430980b84d1f14460b3184c05c269447c28a30e861301709a66288f861ba1ccc2602e1351866288f8623a184c05c2c134748c39998a23e1cad66130170ac4d1d230e6662c1447c39a8d346b30980b84d1d230e6662c158a23e20f346b30980b84d1d0c5468c39998b056288f8844d1acc2602e134741a51a30e6662c158a23e189099a3a5acc2602e13474a3461cccc582b1447c310d10a9a35984c05c268e9468c3a5cccc582b1447c310d0eb
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ek (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P cl):P ck:=by
  let s1:List ab:=ac ag 7 0xc861301709a51142c86130170b056289346134990c2602e15874582893471b5990c2602e158893a34960a24d208f97936daccc6430970ac3a439a4b05126912a3431e4e6663097074ac4621cfc6db4960a24d2246875c3198c25c5627d18873f1ccdb692c1449a448d08d
  let c1:ℕ:=0x18d5e187f95c586e4521551d52c6397993dfd0cb15fb4c7e50b8b7719edb1857e966350b95b64f7c27cb220a7f9ea9d7b881c9442e5cd218527b2286ff2965ccc862e78e3ddcb945dca4c2ab91e6d0f159ebc46f97358b6c6935c7944bc73b431e470c0a91f57ccce8d2ae38f0ee4e32c4afdd328db913f76b15efc40364306334593867ad84e4e0586c94e4f613d3021c3a47d5f331bbb458bab4c9bd47fef4c737e5cfa53a38e3c18b18520d86eb9cb5dae0c74bce8ee4f6042c88859e5911ff6ff90db7a3476f296d0e3ede9b144b484ca5ce8d2d408797f60b5fc2261631c9462cf3d0b518b9218586eb94d6750d7aed4c9de8c2a915372c83daefa9737a6c74510b2e4fb7c9b50bb43c7b50971d6e6cc9045854db2c6d0d38eb9c95e87943b1656bbd46d36e5cccceb167efe02f653cb5da4ce26d6a7c297804c29914857a33e91485109a1268fe6d54052912b0f5012c5d59e3b5257166914ee48351764c0ec89945a4d5a492c498f126b02225a10258900544c59ed0192000e3234750a26b67baa8edc5ec69ade64ed9ec62eab82925d34652a90180dccc9036f408a79dfb4b393bc072be0974550de44ae912cfaec3ddab23bdc12260d6300522af22c7483803216487922c722afb04b1936d4d433c0248faccd2933def5efa64dc85a9f863284cd8b779603700db4b343393779d086dc920d631902df67a2c5b17e335cd6c4f12d52231a9599610ef49ba673a75b215e9011ba879b83f8aab8db334acc36da102ca714cc140344963ee3b479051e02f7ffa4c1e02f92fa6600b95425cbdfdd6d59433e491bb24c2735b50a284f0dd19973863476f90272fff00c25a9f464154a7daca4eb946fc5e8c19475096c83d23bf6bae348197fcf30db864f4da168c95e8cd756945cb544685512c7296d79947ff1d33636de8354bb413c8b7a
  have e1:ae ad 7 8 9 512 c1 cl=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x190c2602e134a228590c2602e160ac51268c26b34990c2602e15874582893481b99a4c861301589c3a35960a24d208e66932182c0561d1acb057a89389a39990c0479d1acc1582bd449c4d10ec8602fd5a746b30560af51271348f2a190746b3057eb057a89389a4ca3c4a
  let c2:ℕ:=0x144dd86d2b3ea38dbe02f8b6b3b96c35bb1b1a737d92840259593de2642178378d5f97a46ee30c032c6cd6c68dae96cdd7e352640bbd41340be3defd6aeba87ebd988379977d71296d3aaae50e6c75d87580242bcf8ffe259d6ee3c3bd93a5b798fd6356c3de981f36469302725935b06e316a3de1f39817cfec75a4b10a6d6375582700d6f3bfd7bdde586f763401f313b8600d63286350971d6f8949d0096631347d03afbd107805851004cb1bbd04a2382919009e01bc2fc8c6c5f8d6c7d42683d415144fccdec28a4ca18eef5c2d95847bee29475117514326847bd0963829f91d47d6c5e0e5e59ef1cdb193b486156f9f97343b96b43ae36243bc5bf430ac7352408cd4df0dde9215ec20a49ec89e987566f5eed0d3d43b67ef67bd1512c99b128b3c347b856c2d3edfbd47b41b413ef6c4c1811a4960a6b91d53cce0e99fbcb5a35e8f499967b102259bb138435761dae71cec83d50b7a4db7e9cb0a5327b9bcb59eeb8d797a7a3bc2c357b4e30ab43c3ae5a2d57650b9736261844d7964be02b31c6fb5936d610f4ed64e1ab99edb1e0de64ede8e5cd61994333864910d6bbf8af21de5b128b4b3b43643433128560acbdfc79ac31c721273565b6c292432fe5dccd90db9e37e92a4d743b7a401e47598ff7a92b2261b5255036f25487a43bc96e19eb8f7753276fb5cffac30bb5e686c50a3dea0ae18ff6f252048744d71cd48f3161b17b5e48a78edb2ca5dcd31f8e4de2c501c89b31a4ef796c5fddc876633a4ed0cc8ed324ef727ae4ccb8cb50253bcd50ec18d18799235fb18b3c876b906376fc18669749d7961d7110b16bd5b5be28bc664ed2cf7edbed9ee4ef7379be7809691bcc49ccc257818b6fbbede55167b86d0de7730ce31912a4ad45dd2ee5cca4c2ecfae7ae4cc111e725d24b16c665c73488eb757c0e11
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0xc861301709a51142c86130170b0562893461439e4d66a34990c2602e15874662c1449a102cb3e7935990c25c2b138893a98e1cdb6630560a24d1b460205aa7cf26b32184b856271127c3ac39b6cc60ac1449a3698c60205ae7cf26b309589c449d61cdb6630560a24d1f0da63180810c
  let c3:ℕ:=0x7e4f4da0d92e10bcc8d19b449d2800a65598b7958f090b0611f3f8807c375e01bf5ba40aaa2a823a4a66c4a684f1a331f3e842a998d6a4f38f18cec5083e8533647c062d8ad35c00049364cd02aa8c06050cf8009ad392c920171a6a08f12928b93b4b3fa8e8674b294f2e23b92712fc4d66f88d90f89647d38ef45459eca98aa83de258d304c0f530d91b071cbe85ee38aa1ab24ef7380f032f929de61b4238a862e7b412a02a626d02b58a9130dc84b0cc359fbd94ad21b2bb02befe615de4a2fd6c28aef45ee2c144e0c2732afe46829ea1abe3417c4ff90602b8de66bb8b050a808358c834537917bd0dc1a4f6c9cef8ff9c734268d14b35ec9ccfa1ef8ff9c73421a0a49829287dee1453735ac615d14a2d2ce4eedbacff902856f831bce0dd0c4bc73426826de70cff97a30cf6b5744ebf1cc687d0a4355e6e6c4b11ab1b7e72499967d8d9f85e9009649992186995f478ca92c79b4ee31c54e84a594c903b064b2c4a97a42ac211200e44b302d94351bb408c6868d4f53259de67dd95b8c030690ce08c205ccb5e0265609e3261d6c21f902a3436e61d6c21639ed7d28b0fb35b1f7796ed1ee253a4943edb5861d7617ef5890a2388baa323dec3c1442e591f7a164be6730faca92f79597b0db72fa54ee18a2f650d70a3190a9a3b4b3f47db75bd97c2b0c903b9d1b967312cd29a41f722c48c0379e04cde655af56e591abc3477159d6d05422178099582710b1c5e0b150d17312cfd3b912f0408c024983ef652c5b17e97310b35b214a23dea42183d599676f9117997a657d783edbf63b0463d14cb8a525894283ec8900751f5928d5f599724f135b20493bde7b0fb9933349ed50d1ed3d265ce8592c36d75
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x114cbe2e4f70543cfd1d531b408f90b8667ce1820a1e8a682c4c15a538939433c45312518e18d496441504b89336b3c4536afb56b3d30cf3c19673ec151d48d39b94ef5c9023dc40e231403bd0a3c7c31640b3358289cf3ce287cc08fbd30595fd60548d32ba74d8a2802ecbac3000b9b539c90180da9b5de3805d3ba66d13b4fb7807ed3b5c58467806f8b73a50e70784d45d6be841a9d6cb1af7f679b9b317bfa365dce74d8cb0b4a57b30ab023a05b8ea1e4503c433018e2f6ef42d1e50a848cd610b40ef01b1c1365e9a40cf41094be9c152b45318caed48d40be9dfdc63543d2fa7e7453006bdceaeded96fb6c98e06d79563054ad25b4eb786735837361ec3dc6326fa0b1057ba3ab4b3400cca8c0bb18de0ed0bb9f548c99c6c5ef559ed430543ac0826ef861355d03df96e0de02ef8eebcef1cc520a366d5055457b31f30a097d208d974453544b2c0826efa46c613543dc63ce76695ebe1ed479dcf574d79626e69b2b43d9e3b57b315e4ab9d5232e4f6f162d002a0dc5e0eda29f4a8b8f1e1fd4532609ba0ad6f8d50f6117825b4eb5d34fb7553603b4b622a87b7f71835124298c7e40082c8a9060d80753576d5730a4be9c75946c5e875d5543d65b7c780bc51f16dbdb556f58fd008fb66bb45098fd175e908ed713a4e4dd9a79d222807b931835bcf1c65d0014265e5237c63b78752214a0b6f3126e24167d42df040098fd175ff2ea194d9945183340002b0c823166eb192f4f3387a17d5badb2ecdf6095b2ce2d66ee122120092765e06b22aeb944f908842f183a816e02f024cef7dd54ada45c4e088753736c3b64d2a09b72cd167d42da80f701f16e364e1af71b1730964d9055252c2c400f18bd6c280093b8b3a8514ac02357a605cf3e2bdef85e0de3102
  have e4:ae ad 7 8 9 512 c4 s3=ck:=by decide +kernel
  have h4:P ck:=aa P af e4 h3
  exact h4
def cj:List ab:=
  ac ag 11 0x6430980b84d218f8a238590c2602e1589a3e2890c7133190c2602e1347c562890c71c621cc861301709a3e33158a243209208c3e990c25c4d21cf8662b1448631e411f8c32184b89a439f4f8662b1448632275208c32184b89a47e1cfa7c33158a2431932064309706d9d4d23f0e7d3e198ac51218aa9032184c15c4ea691f873e9f0cc562890c6d2ae40c8612e1013a9a47e1cfa7c33182ac51218da5648190c25c4ea691f873e9f0cc60ab14486401b48d
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ej (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ck):P cj:=by
  let s1:List ab:=ac ag 7 0xc861301709a3e288c16630980b84d288f85148230e861301709a66288f871c61d0c2602e1348890331447c39230e87330980b85826a40cc51220f882c61d2e661301709a9033160a2441f0e68c39984b84d24a410474b3160a2441f0c8
  let c1:ℕ:=0x1a38dc2d9439ba8748d6a7d6c7c86fd80f95a427ba189aa22c411707d9615c1473ba26b1a942aa08cc5289c28933437a036442d290a78165a9ae7366dba4a521380ac72dc000e1af76cbe752973615097a800fcc8825354500ac88256cbf63674105e4e7f60cc6bddc6d175d11a9b6210b00dc5c9f6364213141c956d0442d880130e0140d11a64e40dd5b12567f76205bc862b3647800384ed40cd900203197fb00fa667f756a517a42705bcc8e473647851895be14080ccafe13aa4e391cf2103ba5ba04468cf13f38063574de0a9e8b7039b74dc3760ed2fc9723b401b6c31965cd003c9b76289ce7806cd90b5619a4587dd5b1253ab5fb149fc43096e69c5203b95448a3b00c42f632cdc0d161d5a7567f7857fba4770310310ba517293fb0314475c36665094980ee6bd13ce8b142a7030210b0e40563204491e0de35500b763950cd3b9b38d6a13d4f16036dc180c18325d60fea5d8348d4f00078f0d35bbef48c8d3ab8d4f07b75508238e37be94b341b1065e9789259aa22c416e7aa1f656ae1d70d847ed364ead113056a74a940478d8850cdc8be643bc113bdc5c93c7d8d90b4b9b02d9a054d9247cb6757148f3333b62878c015b419b409b50672b1e133a262e670d027033ab8eb456673586cec15a23b67bc98a01b24e9501c83204d09228e2445015673b8416fd2cefed445c0fba6d021e0231434fb714d8ee334a2721e30938133ab305614ea263642d9a055b29925715c17335a3236815339adb4f39d354255a35148980006bdc53a9e6ee94a14304b2e00f64f061002edc9a1405604d18e78c0e2898d493ca4b2e4c8a72b5406c12fd6d96c29becd12ef5bde380dc6a21339b94be72408e09c9940234fb7f04592e0236cfb53152408fc12e72f5b
  have e1:ae ad 7 8 9 512 c1 ck=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 3 0x6430980b84d1f14460b3184c05c269447c28a411861301709a4452198b0511f0e5
  let c2:ℕ:=0x3e8f4474084c02cecf55cb198c8ec112a5a8f167df4445eca95632c6429f40b0a9335258a564c3258ecc3da04d257e3143db6138136e18727178a78ed28ac641e4cfb84e0bf8bab847197a0d6e3064c3a8450b278ed2c788d52872f60fbac1ca6852c0b1956e3ce3b3a8598d60de2a360c6963b3daf9cbd83a8726f35e18362a329659c0dd4e8900c64c350b4961514a663416e04f41f630364edf684516a1acb20ffa5b06942d30c77783720cfc030baf465cacc8d8e58d61916dce34464de9ec4dac2cfd8ed36590c06313d8ed3b370009e3b4d9f62a459524c3721c5bb88b41d72fb52a52523b12b2a5b6d4baed6efc591d4d0ed456e6bc8d7a37684b34829d0eea4e7c74593bde4a2e4104ca50b7eac002e6008d323f7ac02faaf71f6a2a841af70f7189b3095318a05c96402942d38d418781af7180bb68f33630183def49699ae082846fcb4e23ce5bae627f9a06ecb9096296b1cc486ca2c497238771623702364e548919161ca2c4ec0abedd8938de58c08f71a2f69630230240195c29dbef2bc65161dc3314a643b2d161d287929022d070646b3b0c320e64e2168f30cd8a94e13e420d8a2f6e1d41b4f2ae0cc6bddc6d175f2913bf6008a1e3621a4cd2a7ed2130e4a4537c0d1e362f636609d0b19b442f71815e19cd1009b55ab8a9407995667b4c511a64a9b5c7fc4eec13ac68d59c8d0c2330510150b7c8f308047bd0eaee6bca79d1d30782644401e8c4aca9af4eacaec026d13be6760dc83860f11d4bdfc4af3319782a5091a6bb35a83abcc31ba64466bbaa07ce6dd130ec3760e0174fe2aad58f5365c893a925093dc440ee69d93b8d0051d68f3e3a3d222bb63b783c5c0e89364a980734a9503336126de665eef8dcd2a70838c801e8ef140468cf17826
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 4 0x190c2602e1347c51182d66630980b84d288f86139998c2602e1609a74359a4ac51200f873b5598c25cae1350c74399acd261ad558a2401f0cb
  let c3:ℕ:=0x152d73ffbd5bbf3a302bf83fafb72d2fb1d4e2fed54b07300b707f38b7c8fce304bdc7a04bce3c6325e354c49f76c6c5c84c7d25b28b5093bd146a22013accdeb76528bd140822a5fc6cec00d4816f54ff10031c38cb4c372429f7656627ed54105beb9b75322b9564109a379b2f550800da13bab0ce99b1906454c9e98f916a7e813a37367cf3ccd4d913a37361958b9f761584fbeddacedc76c9056b55b75d2a27a4eb1a325bc69d6e0ef1c759576b7a9431e4d6d25e6464bc8949903f6b2d295b75388d810b36701c3442c723c70fd433fc90a8875310b3652042c81d6e1011b4688640ec42f60fcc96e03e9d4dcd0b681b6d1d6c3c678ed977dacb4a3d640c429b58ac08d9353027a0820648468e2994b10f60158c6a21baeadc910c22bd943ec223d1e4f337994f3864a1d4f0ae6e7af8d4922bc2bf2680a38f3faa20687d367dbc1336c8d433ced9ef4401d479ae7a376b563476b02184a3c75a6ee6e16df15fe984ef4d47fc45f5408ed913613f4ca5b51e785fedb3a5cb775a6361ba3b7e646cddada0ccd84feb0bf1d9ea10a18dd9410cd6e206ab0352883bfb4723cd6e22c87d0a096c8aedcdbab4804b2807a4b5a9fb55a3257a463f13b7ac34ab76b6571d48e3b9e0ab2bab70cf51ff3a3e937c33c0aab4f4fbeed568cb404c79845e0a5c10e0232efa5b570f76815f76514874c276b204ca06ceaaf63ed2e0237271b8aa5a56a11e368342d144c3a0604f7edfaf1a1240f6bccd50b364a949604db6f09813d0a553373a943e92e41306a237017b0fb9e384c8a9e717bdd83440d72650b4c1a359533808724c5f6b2e46023f068bf281382455808e9d4778aa1368367b6024ead9064028d669989f9502a77c11d598c22adfc4763930dc0d161e6ac58d4f008c39c28ba806efb79
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x20ac1961efe0c9971d1598d9f7fe1f1a4c335fb23357b28e6187e00a915cd710a6c8de14cdfe010fc6c2ed0963b2bbe6094e3e10971a7ed5a98dbc342ed8527560cb18202824f2995f77920b2c80020a4f00b6952f4026a42a98e1cf812a20c0063673aabc55a981471227e2db7920b02450f3834b59cc10f7bf6dbd7a635e215394535a258409d4a1a92a5d31d51ecaa24d14de0a126482c98fd175c82d5cdb841b1fdc6f84dfffa3e54635d3f948de8263f3ebe4f7e740882d5cc42fd6ecec2d30d8e8a742102f8cd478c4111494152c408212443ee0232ec5f3604f41d4366a733363735c5605aabd0be875338e0418d433c06c98fadf6cb47c2af7814f6810ed82df0de7b39441a89f2fb9263880f0f5b1c6808d153143085f2e7cedcea4cdffdaae50e6f788d34580b3a232044495afa1433cc111c075316599d6ad5241504b2d3067dbde1c5433cc315346ab325aae397cb1bb0c67df0534630633d58d53394de8a67df06301b1c6c2294cec22b0da3cf0aba765971675125e704f012cb144ec48d8012e55c354dc0159f33870124480b949f3704137d54cc12cb1bc349bda7012e5470f4ecd573264aae7bc7cf7a2ab54137d5f6c58b4dc94cc82cfd7cb3eb7dbaa3e5640c6d41b234892c52571be8b15f2cfac4b7a597a74d5e261978b0059f50b41dc47e1ce5b6a1c84e140607082cd9b2698c1249376c6c5f96e154587414fa1d52dd4e5505b1ab68d14990a2396e15a4b6a416e56d487da5733652a99429cb67ec79a3b00b52642b5a4bbbb1c734b1d5598eb0da026eb8c42db6e15523f04b1523d15b9e04ac9ccb110b461e561d25851e0f3eb1e744f0d58b995f25d1ae510683ab7c571a53d50cf46cf1e74544b26847071acea5e71d83a368b03442e3edebd2fbfa263fd447571b1c7f3e30958d04b3ab
  have e4:ae ad 7 8 9 512 c4 s3=cj:=by decide +kernel
  have h4:P cj:=aa P af e4 h3
  exact h4
def ci:List ab:=
  ac ag 6 0x33190c2602e134863e289016430980b84d218f86d0c331447748d90c2602e14c9a431f0dacc511dc309232184c05c2c13492431f0dacc53288ee18515f0c86130170b056218f86d6629944923b861467c32184b858218f86d90439a8cc5629944923b8610a
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ei (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P cj):P ci:=by
  let s1:List ab:=ac ag 5 0x32184c05c2690c7c511c2c86130170b056268f8a243204c86130170ac4d220f8b051219036a32184c05c2b1347c582891086411f8d66632180b856268f93a6a2c14488431b127
  let c1:ℕ:=0x9c550dd4c6ac90a21a03b05e63f428f8a1442bb2a5d4d713ca73d11a53663266f3303297b91109b230b6a08909295d4cc0dd951837458cd15d1b939c12c3dff2ad96b8c7d5e88e5bd16209b1ad48c6bf81cd48b34545328b2b5fd9c67eca1026c4915f43ef65343a3a46db6c45f7c11d5b1b6609b65f7c11d4b10a548e20a2dbb1b456c7d5117311b3d433ef221099e9ee0d4136be8a4466e75366210866ee585310b401d44899b11b436da90a475424d010c3edb07d0eddbd9486cad1cdfd8033b602573149fc9372bf940cc3cd910bb2cdc538d971b2a2083644c42fe51d6965e48eb350ee54274128ff967a098fd6e98cd4e5299573ac0d58ec82ca9f2c527d852a3280f129f5c6f45745c4f39d2acab71b78444f1c6ca2dc5ac7eae22fc1061c498fb93847b263fe341d3c086b13eb9614c729c7d63bc4bffe22c98cfac3cdbd1c548f082cab42ef1844527e15fc82f0af3546320b3c453720d70ba33ed911c42d5ccf1483918fd157397482f00aa58f0fad8532cc4b48cce90282c43655cfe51d442da9956b3354099449fd265c4f3b5d167dd5412c09f16cbf055cd4562b0a39ab82a020a43767dfbc44a9171316a6cd9e4414ef188b4402443a68b2bd1d63822333e3a710c28c70d8d9b93312ff1b02bbb3bab7ef3b5418755dbb9a7280f053326c7d3d15e32a093a624c0ad9f4e64e366ad44326f0330d3965e02eebcf316e0a514d515e5b428c667ed6f3038d62fe1cc663ec56757873babb428da5bce44c6c893f4ced9180feb20bf0434c14c99da8028560c6cd09893186c72060262b20b2aaf3b5be3b2aa93f36d6cd4fc1263fbcb9a744bf456f3cf69c4198d4ee24e11f852f7525c32a2c74b31cf67be05d4e1cd21b9548b138d1095c35267b67ef48df28a73e8f388735831d42ed211b4fd267c120b7a699029463b2a
  have e1:ae ad 7 8 9 512 c1 cj=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x32184c05c2690c7c511c2c86130170b056268f8a243204e86430980b856269107c582890c91b5990c2602e1589a441f1d0b051219246932184c05c2b134883e3a1acb051219256430980bf5c269107c74359a4b0512190664309809d4e220f90474359a4bf5828924863b1b0eb
  let c2:ℕ:=0x193ade354b3edc5c4d1d7e214e81962b6677561b3a06459c4d5ecfbc6c9110b2c4a1b41c686cdaf690665f8b51076840e0a76addd5b2859842d096c4e909190c4247cd122068b59851d35b2e67ec5088bded32c4e4898568950bca367b2c3eb2c453b9251f3184bd2c4a6db26287e1d35100378c33ac54a14055252c489140cc37c3e0512550b9b509f0b0bf5d4d8c5e25668e4753311b4aa07c3000018c52f308113d7a80050e96de5d06380aba247b1412004f1ca69bd34e84b038ce814e15a25bd34192fe1bc346df4233885110959fdd9a9966ee3a3578d9107426160b640fc2c18d29d365c8d87cd7ee41f40af850900e672b824996d37ac71b69996372b46659300cd624330343a36b1510a4e40f9899e6b6609209842ccd2ced9a6da410b62b442879b6802cc0ffe4c6198d010ec5303ff9337b2d380b663472b32a6ac402c478d2956b1d410df2c7556b67f776deba0766e84d3a899b1400403a32a2159c53da3bc84790ec15b1216a1b1856b0d98d8aeeed24f30d12840299c7e349a44fcdb1e050990382b563a42440751e4f8c96cf98afdb3041b1760e582e7d9a27c17228798fa092653d2c758d34dee3243fa10b2c501335fae6db760ac48d9456092435666827108065264400224526899582759356817159f3b44042758d3b5273f660154b782c4254449838e893eb92451419944aa51d59ed319248ed7ec25cc2c59edd825a631d76110bbc047b8c52a5da5632715de80bd36d060d9721969a30692c6a3b911d1615e64af4aefae8733192840b50a67185489a2469525e17ecb144498d9bc74544689208c74849ae84539a1567a77a164c0dd158bb9ef340ab04691b2c6b1e47d48649444526526
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 3 0x6430980b84d218f8a2385a8c86130170b04e268e86c323314ca244218acb33e1a8c861301609a3a19198a6512210c6c2b08128
  let c3:ℕ:=0x20f9d411d402d323dd11402ba6490e0ad804960f015145237c6dece060cad694fd6f314ba61cda50f35547531bb87faeb020f1ae849bb56cef9dd0c8d02b0972ef599851175e65e76157dbd605302b263f14848f842f035d0c750ab8fb3400ac66bb580384820dbcc20ea2e4c75545f16e4030352489bd66d37b8c9a0ae8d45d7800aba668ec75b760ac48d9167d42d71b83345d706e8b6c326b8cb4e440dd0f80bcbee511d5988934ac12a750020dbcf715acf97428e998cb69655dc475015517c5b8dbbad0cc0082c01f11428383e7609a9482300163f66860e0d0836ec60b5f5160e4ed6221c4d5a4186f514228ea46e264296c1af71b17b21e46d7460acb9f0705380fb47b1d5b1b1447d125907d952b464022b98d78915046d7460ac4b831574490ca3fe98c75d3b2eb52ba7322771bba651030915eb765eec1f4501d4c060d8f07509798cb11d4e049b231c4e68d9d433ac3a82e5b19fb42e865585305b003c6b417796e4b385671d6e87a2c19ca68251c60d500036bede6da4922a49a1400124b3593ba07de141e3142c411de30431d6931d1ed18ce05048019a3697213fb76e075f0b769ec4ae81fa136009a63268d1ec3ece0752e442fc0911d479244858842903d2247c27535bacea6c6f891494b104b2475b98d798d244fae5d12d641930c06a2f4d72bf8513999859caff3b2e40c58eb99850080b9472b66cb3b23801432c5250abb166ecfac49e142754e9804f0df07cbe863dbe88811d763a1ee4cd8b40042312cc390245c16c2e7ee6adb395aa372b904aa7ede1ecbd65131d64e6cead3667ef59999164042711a884eb807533a35b7e2170efb975371310b04386419713614751f7b9d66a4e44da93a35bd7b753ac6c95b7530835231a886e3f325b3a7e1e4851d759
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x735236cb124f082d631fbac4a899d43354b1e340550f4549451d134944999a404258e2c525574a5855edaa322ac5e367f538f2a201405f00370616d7d8d8f13c12796eb855795424ef456e704436e1e66db579b3c6cb46cc495aa2f35055379b7862aa05548d89b25f14e6e28e6254513c7c20b58c71271b7c72ae8cd76ce6ea9389f73ba396ceeed8edac0846e4169551a74327da64e9955bd2b7e8aa9070c0b10e11e5db36b6c12201af7022e867ab2578d074bce898902bfbe8f48228b20074d9c4d4ad15fd629f86a9c48234a17358689aa5b492e299ac4387b12cc7267e1ce560eccb41c996d3a7790daffe2e29bd53ccb31d1af2da166367d9252c7924b456e4cb267d293fd8bdb999910b9e13c14544a9af4a27ada630ce6f40e9282bd15b960613a4d393257593c7c50448c8ed9d9a3dd480f39202e89ee3bc3324f16021444e460cd64f1f095d1468f40b1494f180fd26a4aa9e6267db9110d9793aa98232d0758279a3dd7f082616f60044e78eda86859bdad8a2e68c353c593aeb6f66a68e48e19a336b823674acfc6e1d5d4758a4863e8dbfb2b3433d66882ce68ea1c6492c49fc6c1c705d6fbade6da1125631c558e9e48958d609d48ce156df14efcbf6bd7b2f3795e6d48df14e71beeb7c72efa882cf1631fbac4a89e52f275230945379f14e55bdb4d583e75237c5b8bc9da849a2bfbeebda49ac30cf9001034c4aad551d460c002576226cbeebf67c4e96e024d801e6c82c617c0a701792852d922aa599582718524cecdf36938b2c48bdaa9b67f54e0c3e4f6ec4e92ab4f36d3364f37977593bd15b9c11040b1963051010026758510100016155d322263fe7571140a5bcc2545d72283e7354381e52e0aeed601226439609d4909489175cd5
  have e4:ae ad 7 8 9 512 c4 s3=ci:=by decide +kernel
  have h4:P ci:=aa P af e4 h3
  exact h4
def di:List ab:=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem eh (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ci):P di:=by
  let s1:List ab:=ac ag 7 0xcc6430980b84d218f8a240590c2602e160a64d218f81866288ee0e51190c2602e14c9a431f0ec18662c144770728ad66430980b8532690c7c0c33160a23b9d81ca332180b856a690c7c6b33160a23b9d81c73b4990c04e2690c7c6b33160ad511dcec0e3a190c04e2690c7c6b34998b056a8900773b038ca
  let c1:ℕ:=0x1f21041666092dbd7b603403338a5175ecdafb5ecb1f4388a4cb7eb6ce02f0e1c70565bc60ff2f6da437bf4d17c6e2fbbb5e6df1863db556d0cc03bade6c82d905d1ad55f630b05550332ff2cd2997d651bf4b290df3903555a67b90e7c5b87cd12bec1d134b76513434e36b14b0d6d8a6e37867344d58a79b5734c8a5f7a054d38d0e6155689d90114001e3405fae28b0484979451de5b930d12a401019f5112a4b1b8c5807e57eb27741303236e1ac8a5e2cb85905070fc1124c58a12ae599433de7c1126c219e5dc7a26a10bc99173b04e34a73ce5f5e666ac21902b4dfaff5944990ab39b34408aa2a6b0aa377bf2b15423b1ccba737d5e9b35d1a84d251b04e404b1ed7c38bb857aa8cd12d3948437eba7b94b1a626c7ac325cc9e63d34b0a6df8dd8d0c70d9c11040bc7b541464f49a4c9f49792a8fd08ccda899a31af77835fbce519dee28caad894734ed0ad588bbad45a7cab553023c5c1ad5ead1ba1dee28d1ad388cebadd631d8f3d1af6ddea96d020d3ce6c96d5e29cb41c800863109a9afef293e4325c1aea16e371b364f179b087d9789ae9d603d15f12c775084e6ed8b41db8ea9b6b26b3e4d848820f9f2adc6cdae9958c75f4485ef55df7fda835e02430bed6cc2e22e7d0ce5bcab3c18571273d46a0d0d6f5104888d01e1c01ca43711b0d36b6c96d42ae2990b2d072002182eaaaeb73c408d39ac1ec1d8a334ee40dbcb40afb7aeb7a2624c755ce5a91a28ddee516d549627457c4813978d1e6c30c26c1d23336a77b0ce6edaa94a441dd7f1c8d80d1b4efb0c86fea1bfbca460c2cdb7d153ffbaa4090bffb5b30bdebe82233c185e1c01c343125e52f2752309451f14edb556d0cc03bade6c82ccec25ba6a089b2ff2df16e4e366cb355c6c8d5a3a07da0f9f2efa948df16e557baee528
  have e1:ae ad 7 8 9 512 c1 ci=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0xcc6430980b84d218f8a240590c2602fd70b0532690c7c0c33158a23b839656a32184c05c2c14c9a43200f8763a06198bf56288ee0e71990c25c2c14c8843200f8763a18830d4662fd58a2491dc1cd432184b8582990c803e1d8e8620c35198bf5628924883b83989
  let c2:ℕ:=0x13954c317d2b5e6d5cfd17b5f1a5454f714e2a2b7c4e193f9994482e98b952c5ecc370ccdf18635ee26e165738a6a879e6c82c8cc26c1d156953b34e0ea74d83d09b1435c7d198cf852f6630acc0f4291132e2a8a6090d3b63a41ee0922af62358444c2140aaa2cd498fd17c690614e0bffa1b623f876958426ea8da992d106fb2a09495f15f62ac2fdec3599ff3be4b7a32237e38340d446ac8476951846b06b4430a647a8960211efd699a5460e936d635c646cc6d2dcc3bb8b6da60de8fcee8850f2ad0971f76132b43d0a5003880ad79b71bd7b9935732b57d8dbe834498ad79b5730d4c086fe12e36c60c8a948d52cc36d553aef3b71a730184a8e8310c80cce29e6fd9b2df1573f64412365e1c761af738341470364b07033f4d251016688cec209703649ac4a25131de514650b4c08b4e5034ec20d18609184e2e1e7ab09be8b343cd14d0489abedebadf713a835bb117f993c40b118895145eccccc44ea8c26eb577b5c4d1a8553c9a740997a9d125965c789514455c8c54e9a9e6067b2dc4f79be942d3b67eb8abe390609693181e344b6da9d12124839912bcf1341e26609d0e63c7e158c49b6092651acd321607cf2369ede64d910d05cd10d20918646a46b1f3367ebbc477d944790d13e442879a3810f993e4e6cd28a9ab13838a9ed5e5ed0aa85e9aa2668d10a2d018ade5f0a2c355e4a911f3c1255b180ccccf9a84324d4436c8660cccce1113d0a83e4623aa3599f4cf473ae2980d439f98ea8fd9443ce5b04b4438b23bdca83486b901578490c7eb4c7c32b983a3b77eb8a6cbe5014370b7ebe4ecb32b120c34495935f1617544825609da9907d1012dbe7c34648db9b7d39899824d125907406eca16d34e66331b123ecb83b00be
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let c3:ℕ:=0xc47ef517ccbeeed26375f3cf4c0c0fd2de8a2aeb77abaa233104b6c54f4044feef303de8996e8d7cd3054e8098de90df8186baeefa43777b3ecf6b5ae588b83d263e65f155320bdb609b6c80ab8253a8fdf38c829b103d95b1cb3b9771b2637a833b97e75e6c352a5e552db2df11c3f076df63620b213113442012cc498dd36ea0cee5c4d60f4e6aa3a83ae4295e1c701e25541f0d579b573f6367c11ef4b5b7c67dba321b52126e4e71b7c72aca25171b1ecf6fad9f44e0a5e19de9ec5babee8d7ccadd957d8a38244e628470cebcefd13857a9518ae4488038ca2a511ea64613c2655ccd5db4a878954b541e6d5cf01a67654b589
  have e3:ae ad 7 8 9 190 c3 s2=di:=by decide +kernel
  have h3:P di:=aa P af e3 h2
  exact h3
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem bu (P:List ab->Prop) (root:P (bf ag an))
    (af:∀ n code stack,P stack->P (run n code stack)):P []:=by
  have p1:P al:=cu P af root
  have p2:P ak:=ct P af p1
  have p3:P ai:=cs P af p2
  have p4:P ah:=cr P af p3
  have p5:P am:=cq P af p4
  have p6:P as:=dn P af p5
  have p7:P ar:=dm P af p6
  have p8:P aq:=dl P af p7
  have p9:P ap:=dk P af p8
  have p10:P ao:=dc P af p9
  have p11:P av:=du P af p10
  have p12:P au:=dt P af p11
  have p13:P ax:=dr P af p12
  have p14:P bh:=ec P af p13
  have p15:P bg:=eb P af p14
  have p16:P bs:=ea P af p15
  have p17:P cm:=em P af p16
  have p18:P cl:=el P af p17
  have p19:P ck:=ek P af p18
  have p20:P cj:=ej P af p19
  have p21:P ci:=ei P af p20
  have p22:P di:=eh P af p21
  exact p22
theorem closed {w:ℕ->Bool}
    (first:w 0=true) (last:w 348=true)
    (support:∀ x:ℕ,0<x->x<348->w x=true->
      (25662:ℕ).testBit (x%19)=true)
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (color0:w 192=false)
    (color1:w 162=true):False:=
  aw no3 hit19 first last 25662 ag support (by decide +kernel)
    an (by
      intro t ht
      simp only [an,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨by decide,color0⟩
      · exact ⟨by decide,color1⟩) bu
end Board25662
end Green14W319R3H3
theorem cx:OMA.R_Green14_W_3_19_R3_H3_R1.H3:=by
  intro w hw color192 color162
  rcases hw with ⟨first,last,support,no3,hit19⟩
  exact Green14W319R3H3.Board25662.closed first last support no3 hit19 color192 color162
end OMACombCase3
namespace OMACombCase4
namespace Green14W319R3H3
open OMA.R_Green14_W_3_19_R3 (single_bit packed_ban packed_row_hit)
open scoped Classical
abbrev bd:=ℕ × ℕ × ℕ × ℕ
abbrev ab:=(bd × ℕ) × ℕ
def bit (x:ℕ):ℕ:=Nat.shiftLeft 1 x
def dv:ℕ:=(1 <<< 349)-1
def ba (v:bd) (i:ℕ):bd:=
  (v.1 ||| bit (348-i),v.2.1 ||| bit (2*i),
   if i%2=0 then v.2.2.1 ||| bit (i / 2) else v.2.2.1,
   if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i / 2))
def bk (v:bd) (i:ℕ):ℕ:=
  let raw:=(((v.1 <<< (2*i)) >>> 348) ||| (v.2.1 >>> i)) |||
    ((if i%2=0 then v.2.2.1 else v.2.2.2) <<< ((i+1) / 2))
  raw ^^^ (raw &&& bit i)
def ca (s:ab) (x:ℕ):ab:=
  ((ba s.1.1 x,s.1.2 ||| bit x),(s.2 ||| bk s.1.1 x) &&& dv)
def bw (s:ab) (x:ℕ):ab:=
  (s.1,s.2 ||| bit x)
def bl (b:ℕ):ab:=
  ((ba (ba (0,0,0,0) 0) 348,bit 0 ||| bit 348),b)
def bx (b:ℕ):List ab:=[bl b]
def bb (s:ab) (decision:ℕ × Bool):ab:=
  match decision.2 with
  | false=>bw s decision.1
  | true=>ca s decision.1
def bf (b:ℕ) (an:List (ℕ × Bool)):List ab:=
  [an.foldl bb (bl b)]
def bi (s:ab) (tail:List ab) (a d:ℕ):List ab:=
  if 0<d/\a+18*d<349 then
    let row:=(((1 <<< (19*d))-1) / ((1 <<< d)-1)) <<< a
    let cn:=row ^^^ (row &&& s.2)
    if cn=0 then tail
    else if cn=bit (Nat.log2 cn) then ca s (Nat.log2 cn) :: tail
    else s :: tail
  else s :: tail
def cb (stack:List ab) (token:ℕ):List ab:=
  match stack with
  | []=>[]
  | s :: tail=>
    if token<7000 then bi s tail (token%349) (token / 349)
    else ca s (token-7000) :: bw s (token-7000) :: tail
def run (n code:ℕ) (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab->List ab)
    (fun _ s=>s) (fun _ bo c s=>bo (c >>> 13) (cb s (c%8192))) n code stack
def dj (rs:List ℕ) (b:ℕ):ab:=
  ((rs.foldl ba (0,0,0,0),rs.foldl (fun v i=>v ||| bit i) 0),b)
theorem aw {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (an:List (ℕ × Bool))
    (correct:∀ t ∈ an,t.1<349/\w t.1=t.2)
    (bu:∀ P:List ab->Prop,P (bf b0 an)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=by
  let red (x:ℕ):=x<349/\w x=true
  have eg:∀ x d:ℕ,0<d->¬(red x/\red (x+d)/\red (x+2*d)):=by
    intro x d dp h
    exact no3 x d dp h.2.2.1 ⟨h.1.2,h.2.1.2,h.2.2.2⟩
  let bt (b:ℕ):=∀ j:ℕ,b.testBit j=true->¬red j
  let bq (v:ℕ × ℕ × ℕ × ℕ):=
    (∀ t:ℕ,v.1.testBit t=true->t≤348/\red (348-t))/\
    (∀ t:ℕ,v.2.1.testBit t=true->∃ k,t=2*k/\red k)/\
    (∀ t:ℕ,v.2.2.1.testBit t=true->red (2*t))/\
    (∀ t:ℕ,v.2.2.2.testBit t=true->red (2*t+1))
  let cf (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)):=bq s.1.1/\bt s.2
  let bn (stack:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))):=∃ s ∈ stack,cf s
  have co {x y:ℕ} (hx:bt x) (hy:bt y):bt (x ||| y):=by
    intro j hj
    rw [Nat.testBit_or,Bool.or_eq_true] at hj
    exact hj.elim (hx j) (hy j)
  have cv (v k j:ℕ):(v ||| bit k).testBit j=true ↔ v.testBit j=true\/k=j:=by
    change (v ||| ((1:ℕ) <<< k)).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,single_bit,decide_eq_true_eq]
  have cc (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bq (ba v i):=by
    have cg:=hi.1
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.1 _ h
      · exact ⟨by omega,by rwa [show 348-(348-i)=i by omega]⟩
    · intro t ht
      rcases (cv _ _ _).mp ht with h|rfl
      · exact hv.2.1 _ h
      · exact ⟨i,rfl,hi⟩
    · intro t ht
      by_cases ev:i%2=0
      · change (if i%2=0 then v.2.2.1 ||| bit (i/2) else v.2.2.1).testBit t=true at ht
        rw [if_pos ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.1 _ present
        · rwa [show 2*(i/2)=i by omega]
      · exact hv.2.2.1 t (by simpa only [ba,if_neg ev] using ht)
    · intro t ht
      by_cases ev:i%2=0
      · exact hv.2.2.2 t (by simpa only [ba,if_pos ev] using ht)
      · change (if i%2=0 then v.2.2.2 else v.2.2.2 ||| bit (i/2)).testBit t=true at ht
        rw [if_neg ev] at ht
        rcases (cv _ _ _).mp ht with present|rfl
        · exact hv.2.2.2 _ present
        · rwa [show 2*(i/2)+1=i by omega]
  have de (v:ℕ × ℕ × ℕ × ℕ) (hv:bq v) (i:ℕ) (hi:red i):bt (bk v i):=by
    intro j hj
    simp only [bk,Nat.testBit_xor,Nat.testBit_and,bit] at hj
    change _=_ at hj
    rw [show (Nat.shiftLeft 1 i).testBit j=decide (i=j) from single_bit i j] at hj
    by_cases eq:i=j
    · simp [eq] at hj
    · simp only [decide_eq_false eq,Bool.and_false,Bool.xor_false] at hj
      exact packed_ban eg 348 _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hi (Ne.symm eq) hj
  have ce (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:red x):cf (ca s x):=by
    refine ⟨cc s.1.1 ok.1 x hr,?_⟩
    intro j hj
    change ((s.2 ||| bk s.1.1 x) &&& dv).testBit j=true at hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact co ok.2 (de s.1.1 ok.1 x hr) j hj.1
  have cd (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (x:ℕ) (ok:cf s) (hr:¬red x):cf (bw s x):=by
    refine ⟨ok.1,co ok.2 ?_⟩
    intro j hj
    change ((1:ℕ) <<< x).testBit j=true at hj
    rw [single_bit,decide_eq_true_eq] at hj
    exact hj ▸ hr
  have hit (a d:ℕ) (hd:0<d) (cg:a+18*d<349):∃ t:Fin 19,red (a+t.val*d):=by
    obtain ⟨t,ht⟩:=hit19 a d hd cg
    have le:=Nat.mul_le_mul_right d (show t.val≤18 by omega)
    exact ⟨t,by exact ⟨by omega,ht⟩⟩
  have dq (s:(((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ)) (tail:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (a d:ℕ) (live:bn (s::tail)) :
      bn (bi s tail a d):=by
    unfold bi
    split <;> rename_i cg
    · dsimp only
      rcases live with ⟨t,mem,ok⟩
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        obtain ⟨j,hj,hr⟩:=packed_row_hit hit ok.2 cg.1 cg.2
        split <;> rename_i shape
        · rw [shape] at hj
          simp at hj
        · split <;> rename_i sing
          · rw [sing] at hj
            change ((1:ℕ) <<< _).testBit j=true at hj
            rw [single_bit,decide_eq_true_eq] at hj
            exact ⟨_,List.mem_cons_self,ce s _ ok (hj.symm ▸ hr)⟩
          · exact ⟨s,List.mem_cons_self,ok⟩
      · split
        · exact ⟨t,mem,ok⟩
        · split <;> exact ⟨t,List.mem_cons_of_mem _ mem,ok⟩
    · exact live
  have da (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (c:ℕ) (live:bn s):bn (cb s c):=by
    cases s with
    | nil=>exact live
    | cons h tail=>
      by_cases row:c<7000
      · simpa only [cb,if_pos row] using dq h tail (c%349) (c/349) live
      · simp only [cb,if_neg row]
        obtain ⟨v,hv,ok⟩:=live
        rcases List.mem_cons.mp hv with eq|inTail
        · subst v
          by_cases pr:red (c-7000)
          · exact ⟨_,List.mem_cons_self,ce h _ ok pr⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,cd h _ ok pr⟩
        · exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail),ok⟩
  have af (n code:ℕ) (s:(List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ))) (h:bn s):bn (run n code s):=by
    induction n generalizing code s with
    | zero=>exact h
    | succ n ih=>
      exact ih _ _ (da _ _ h)
  have cp:cf (bl b0):=by
    refine ⟨?_,?_⟩
    · change bq (ba (ba (0,0,0,0) 0) 348)
      apply cc _ _ 348 ⟨by decide,last⟩
      apply cc _ _ 0 ⟨by decide,first⟩
      simp [bq]
    · change bt b0
      intro j hb hj
      rcases shape ⟨j,hj.1⟩ hb with mid|⟨aj,bj,off⟩
      · change j=174 at mid
        subst j
        exact no3 0 174 (by decide) (by decide) ⟨first,hj.2,last⟩
      · exact Bool.noConfusion ((support j aj bj hj.2).symm.trans off)
  have br (ds:List (ℕ × Bool))
      (valid:∀ t ∈ ds,t.1<349/\w t.1=t.2) (s:ab)
      (holds:cf s):cf (ds.foldl bb s):=by
    induction ds generalizing s with
    | nil=>exact holds
    | cons decision rest ih=>
      have h:=valid decision (List.mem_cons_self)
      have ef:∀ t ∈ rest,t.1<349/\w t.1=t.2:=
        fun t ht=>valid t (List.mem_cons_of_mem decision ht)
      change cf (rest.foldl bb (bb s decision))
      apply ih ef
      cases color:decision.2 with
      | false=>
        have dy:w decision.1=false:=h.2.trans color
        have dz:¬ red decision.1:=fun hr=>
          Bool.noConfusion (dy.symm.trans hr.2)
        simpa only [bb,color] using cd s decision.1 holds dz
      | true=>
        have ee:red decision.1:=⟨h.1,h.2.trans color⟩
        simpa only [bb,color] using ce s decision.1 holds ee
  have dw:bn (bf b0 an):=
    ⟨_,List.mem_cons_self,br an correct _ cp⟩
  have ed:=bu bn dw af
  simp [bn] at ed
theorem bz {w:ℕ->Bool}
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (first:w 0=true) (last:w 348=true) (m b0:ℕ)
    (support:∀ x:ℕ,0<x->x<348->w x=true->m.testBit (x%19)=true)
    (shape:∀ k:Fin 349,b0.testBit k.val=true->
      k.val=174\/(0<k.val/\k.val<348/\m.testBit (k.val%19)=false))
    (bu:∀ P:List ab->Prop,P (bx b0)->
      (∀ n code stack,P stack->P (run n code stack))->P []):False:=
  aw no3 hit19 first last m b0 support shape [] (by simp) bu
end Green14W319R3H3
namespace Green14W319R3H3
def bm (ad:Array Nat)
    (firstBits secondBits thirdBits code:Nat):Nat × Nat:=
  let ch (index:Nat):Nat:=
    ((ad.getD (index / 48) 0) >>> (13*(index%48)))%8192
  if code%2=0 then
    (ch ((code >>> 1)%(1 <<< firstBits)),1+firstBits)
  else if code%4=1 then
    (ch ((1 <<< firstBits)+(code >>> 2)%(1 <<< secondBits)),2+secondBits)
  else if code%8=3 then
    (ch ((1 <<< firstBits)+(1 <<< secondBits)+(code >>> 3)%(1 <<< thirdBits)),
      3+thirdBits)
  else ((code >>> 3)%8192,16)
def ae (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab):List ab:=
  Nat.rec (motive:=fun _=>Nat->List ab->List ab)
    (fun _ s=>s)
    (fun _ bo code s=>
      let (token,used):=bm ad firstBits secondBits thirdBits code
      bo (code >>> used) (cb s (token%8192)))
    actions packed stack
theorem be (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    (ad:Array Nat) (firstBits secondBits thirdBits actions packed:Nat)
    (stack:List ab) (holds:P stack) :
    P (ae ad firstBits secondBits thirdBits actions packed stack):=by
  induction actions generalizing packed stack with
  | zero=>exact holds
  | succ n ih=>
    let bo:=bm ad firstBits secondBits thirdBits packed
    change P (ae ad firstBits secondBits thirdBits n
      (packed >>> bo.2) (cb stack (bo.1%8192)))
    have dg:P (cb stack (bo.1%8192)):=af 1 bo.1 stack holds
    exact ih (packed >>> bo.2) (cb stack (bo.1%8192)) dg
theorem aa (P:List ab->Prop)
    (af:∀ n code stack,P stack->P (run n code stack))
    {ad:Array Nat} {firstBits secondBits thirdBits actions packed:Nat}
    {before after:List ab}
    (checked:ae ad firstBits secondBits thirdBits actions packed before=after)
    (holds:P before):P after:=
  Eq.mp (congrArg P checked)
    (be P af ad firstBits secondBits thirdBits actions packed before holds)
def bp (count code:ℕ):List ℕ:=
  Nat.rec (motive:=fun _=>ℕ->List ℕ)
    (fun _=>[]) (fun _ rest n=>n%512 :: rest (n >>> 9)) count code
def bv (b ay redCode az blueCode:ℕ):ab:=
  let red:=0 :: 348 :: bp ay redCode
  let dd:=red.foldl ca (((0,0,0,0),0),b)
  (bp az blueCode).foldl bw dd
def ac (ag entries packed:ℕ):List ab:=
  Nat.rec (motive:=fun _=>ℕ->List ab)
    (fun _=>[])
    (fun _ bo code=>
      let ay:=code%32
      let az:=(code >>> 5)%32
      let red:=(code >>> 10)%(1 <<< (9*ay))
      let dy:=(code >>> (10+9*ay))%(1 <<< (9*az))
      bv ag ay red az dy ::
        bo (code >>> (10+9*(ay+az))))
    entries packed
namespace Board25662
def ad:Array Nat:=#[
  0x6d31d48e9672778438a0bfca21df957d167dbe0dea711b7bcb829ac4c61b8573658d4cf13c3c2cde64c9abc84a159b0eab7fc882799bd1e6bd32e326714b8a088e98e6f137d44ad19c70438415d4,
  0xc49184b8c9354831084f8a90600f6f02379d374322176b7c531a90ba7fcbdc204e202d48d0824ce176eeb128a4b17b123f750dcc6d8246a63cdaeaec1d34e023b658328bf86cba0e1f70937b03b8,
  0x1e0627267471d3303d35e307301da574942260a2520db20ec5a8dfeefaf76547f8e5ae596542175976ef23c6cc14681d7243e9bb3cc98c075c1f9e153d6f8e1227a43893f8d98969a22d2b8cdc4a,
  0xe5d7896806701b4074f7e94ad63f21c0e381f15b37171948c8a3a1990377189a906b7590b82fa17371e2e873201e50c0b8f50907839878b20e325d41e08eaa6e0e0dee78e73c76e0d23f0e6e4b6,
  0x7b1bc856b2243e20f08e14c5ce28f8c705d988e5a4abe938a7732df07ee9591db6dd27091b462d0eaabd11c83289b14249eee884272efc6bbd3388523cc5456269e1bf03771932270c278c9fe26b,
  0x37b877b82f5e09b93d656f07aa33a16809dc26ddefe262e5f0c2786b27d6b8aec51695e0640263e32f0f780fbe7dcb480e3cd1bf8353cd53b23c8186717782360086a41916f4b202d6140f867731,
  0x79f326d90278bdebc831c1ca254251d24dd467c25f8dc442c1d2b9e471e388ce1631adb117c84241f1e789b35ee79eb3299768483bd9c18c504f923388a83a3bf5df9c705c8ccc3644ae28ed273a,
  0x86442d9b48c9d5b22c6140a9f547b23390647832350d105a9b88a3ec271bc0cae5c62d1948e8c642a123471c31e84db39d40c9d544b1d089c4316110eebb13d34c86e2c1137a8c3437171b1210be,
  0xba9d28e91932884433cd89eb7050c2824f0a7653929998c0446912f89137c34757bebd91e2e9e84d9a0d8f2a72636d96609ea39a10686bf857c05de6b881938c6b41a1dc0ebe4c71ea0b738334b5,
  0xaeb51ea8f11ef85c3819be4ddc6282d4146ea1b4f9a7613989b94832380f2e71224188384161bfe1fef2f74db92b9fc261ea0de65ce2dd94489a932197709cc4c025992a48f84741cb8e40664250,
  0xa54cc923e0f7f706329d8ec9cf3ab1720a264ed269123874437519808c8371c63e29dcde91f2158e146fa0bcf3463aacb13788ec459a1c8e465b42be132874831217c091f915c51de2e232e775f8,
  0x1198898383c8ce24f0b6e97732a55d1f24031dd7a8b87d9aac775b7a9693fc9084801c4cdfc6072f616c869e272dc058223e31de787b3156feb634f5a2c115072f3088bc03ee1e40ed0750369b82,
  0x19e06fb74b741aed526a1990cb8343c15c7ce3b65d2d4d39c88a4341ea0eba71032b17d0b0c4d325a91cc7a02c612c07e835bc67baa5829e54f2778f32bd6f2af051f28e13c073f37b163099e37b,
  0x7ad33f99d4cd8658a955484a1a45d22a8f1e771385182cbb049123e8f707b43841aa8b485941dde2cd7aa9651e783f41b1f26f737a238b19f6b51599abb91d28c739b19a8c9c5a229294208f63ee,
  0x3c71e18e484701ef0df86ac30a13507c0357c96dbc57da6c10d18653c19bf8da7675b1e18deb2b4689f1cede74a38c984cbb658e26d928c9204611b10d5c5c823d11e7273905b94a4cd20a400f92,
  0x4e6a2810f47a239c1978ca663b31b9794b0450225012587363921b48d1863e2bc122887436fc92e44f1df77372ea3bc215eecf606fd2e7d706b244fb27c93d8997489233d17889842620e0f7e7ab,
  0x5c4ac6d4ca9af4d3a67111a8303a617b4bb25b62bd13b096e44d1c38d6461a2be12b89183ce1c7de7eea6e914bf9994c763811bd849c19a0c6f897b5bcadc56e226e036d99aec47504281d3f69e2,
  0xd28638312187e37eec6e6b36a8ddc289f0cf817abb2c18c8c4958cac414949d045a1eb0f427683761b4c9f04dc25a12b08ae37f1be8dd06b026c11a08c0415b9fb9ecdc66972167a2bc0d99aca8,
  0x85bc2d60e4f917b6bd21e08f006ea32518a2c4e625ad054249df470a25cf767a93849928c626142f214e4a184c925112645a01c2]
def ag:ℕ:=0x7cde0f9bc1f3783e6f07cde0f9bc1f3783e6f07cde4f9bc1f3783e6f07cde0f9bc1f3783e6f07cde0f9bc0
def an:List (ℕ × Bool):=[(192,false),(162,false)]
def bc:List ab:=bf ag an
def al:List ab:=
  ac ag 6 0x602b144303014486560c2c05127114ac431050e6f301448a562710c51c3980a245189bcac4e218a48bc39808a18415bcac532710c6c31184a24f230d0ad
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cu (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bc):P al:=by
  let s1:List ab:=ac ag 9 0x30158a218180a2432b0616028914ac430c4f860289588a430c734903f180a27c2b11486292411e873f180a29a3e1588a4318b3290439f8c0514d23cf8562290c63481f8c05c29944769a4ca3cf877331588a43118ea903f180a6511da69328f3e1dcd6662e1588a43118cc
  let c1:ℕ:=0x1104385beed94021b2c73575396aa0512cf884b1006922e632b145dd4b6e5044a1220fd17a0f0500c6b9c32e3d465306b223106ba3d03a35ac82ca16fb8fbf8e8f6bdb7401114862254cde3a0ec5d6e6bdc144104784cbac5d3d7b1eddcf9fe3efa35345106451c69e875766c82c5d223970978fa392e5076a91f87153a5b5f30db7233b07123adb4738fb873bc3bc418f310fbbc37cb7a6979dad465a9ecf981d40a3408d70c1d13b796f0f80e3900f93e2e5076a9e82c44b3d7b1a9b9346e5d96f1ce745d5074aae1294d8d9529750c4eef17e4b80a38e16a6e5213bc41d1fb10bbc1a2cbaf6d305bc58ec50baf381d2a1d7a2c5ec1d1a4527e96ea16f4b80992f008de17d50ce57e51d5152cca13855889e6368b5a408e5cd92cb2f39190c166d319c173bb19ec9510706e3903b073312f909f68b2637d09bb37b3b9740d00747ec92d00ad312f30ef253cf3b7bdab44b52b1e7f98ef405d6b5911dcc5f2d8ed61d02ebcede13be8c2b037991d744b2f6534696ef07ec518ef40ed33b05319bdab037508ae513b9db7461968d9239e53b5911f6ac239962f0f59db64476463bd0824676ffdc5cc618d5841d16e5e63b469bd5834484c11a87ec69bd580c4527c14e68eb9b9e6b6f77a8902303500de59a3ec6e442cf07cdbd9a371568f79b0dbd23b2ebaaf6e6d9066f0e5de2d3d9b17b6d6d0d4ea906545dc1ec5edb51a022264854994857bc416f208c3ec516f62ac78006961d5433009eb040450160f58ab12b975d1653b466ec0342160ed123385ed0043310b76468a802bb450b38f554dd91a2cb3b4094b358386e8c4d1a6645430edc1558bad6afa294e5dceaf44acedf0584236dbc0b3b4f50a8ab797b154d616ec68a80008f52c026d218ef0780908eb1273fc508e95d2622efeb212a242e027
  have e1:ae ad 7 8 9 512 c1 bc=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x180ac510c0c0512195830b01448a56218628c3f1f0e860289588a43186fc7c3a190b051461f4cc562290c633a171449a461f4cc642b114861d0104b
  let c2:ℕ:=0xa80068b0195834bc12442c14e49586a64b38a334f469ce488108918925bd0e6f339aa7e8e70cf9fd3000333f8cc11645b978bf178cc19222e6682394084910bbc1aaa4110e5a9b9394494f6b94df954000688ab090b9d23e3e493982d3e4f884c883f45b9433084158bce5c02ddace4b091f34991b042cf34022e54b40d58b72411640b5c3393e5c910b7cd2240b411dae6c0b95f02dc25d396734b0d1c6456c6290ca1866e562d00068193c29b06649006eb042216431b928460b0b96218635dec3d585e83583453dcfb30af4d9759370afc6450cf56f4111e0204411e5913581433d5912c022ea840131ed0c4d1e83ac82034218db478b5874508fc8f8980a808c868b0719c3863f449138591e33044911e1436e6979c48d8259635ceb8a12248888d300219ed5831273b5156229b92462b8aad4f3958046041411646b8a122244693000b2d5556d4da19842d0bfcb8ebd50785f0c44dae4d4fd2850ccc868b08933b025882915ac6f73dbc047e5e8b6546078c49d15a85b92227579f07328618c89222c2e14331273d44afa196b5315b5804ecfeb26f4314332a535616d7a069bc786718ec2705ee317bd445dc23384a510b3e5a8b86a316e77173556c395645ef149f148f226f0117a3149f825a36f5b964ba37a19506638692232b2e396bd035581186b583d5d171bca4befee010cd1046390a25408db0c791b3bc7643955b6a413b07ecf1113e871ba03e8534717a441abb0e799dd1135346839abb64b6d5611a411e81a11cfb847e1c89a34b0b9e1a4422d02386a58cad91c0c8e15162110b0f478550ad9d4b43955babb7752d285bedc113b27873b0706b1043939798e12c6e56042f36e7ac110ac3964a23047aed31bd756e4f2d940
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0x602b144303014486560c2c05127114ac431050e6028914ac4e2188351228ea6c315361cde562710c6318150a2451d4d84da6c39bcac4e218c66218152a2451d4d94d8737972ac4e218c662268c08b
  let c3:ℕ:=0x159dae3239d1b57977b489a8ad5d966ffa0b2d94dcdc7b60b43b80bda3c6b8e4700b14120042d7444186961e8eb29bc771ae3100408419238c05b82b17369bb8bf4bac545a7b5f3033517b6eb15161d6b6bcbf9ae32da6d9ecb91fb33355770b1db61bd93cfc8ed4430bb134591201b5269b8cb8257cdfcdb133367b5e33e302ca8663ae80e173d48ed025b2e60da370b1223d086f63e419f23b5a0098cac505d46e42ec6d13459473287cb26d05627c85961b2e31c49ce5ef420a300a3ade910432d98dde26e52f0e186dbda53de618c4d114f6c502cb9dcd1738e258e50f76fccdb99037ebe6bcfb6612a253d403b5f33ed8ddd004a5a38ed406447c4e4300f3f4697cfcf9cff93e9f79133134c09bbfe29ed7156702f1527b05fdbbe539017e54f83ef5b347b26ef58394bcbdb863134453f10f92cb9dc1a5b9a256edc8e2ddc5009e1d5971f9bbd5f9cfb6a4f8c7ec4a89c4065c8e5a38ed4dbc4e47b6772365bdbb134c0c8e90be3af60f12fd02995175acf31f016cd1ee80e3afb6e0cbc9bbc4ed911c115f3118f3d6b1bc06ba64453f91f9c4bf6a77ce52f294e18c4d114f8ebac3c9bce502f7136ced06658ed4dbc41a505137a6c69414ed4e128e864c8f450cfcc3468fe6ff0ef341710d2752d089b6e5f9c48e6a760e0bfe2078333ea0fa0ac72c82f66ea9d877ed10e894760ec482cd11e8a621500cfcf1251228edf777f783e0ac72f60f717d13bce0ef9d71bd6bbebebe1ad4a3cf17c0b64cf75a36a0587e1d78d19a6888645ce0af60c72c5df87c126a058fa1acf11eb99304578c82c4994ef8cf1a621711205cc72e0aeeef096037e6a95622afbc7e51d516a9065b5785f85472c9982b1cbdc5f454f543516a28951411aa7022361bc62df56e8b6f545724722313640c488ec16c54d93eb08e5ce2cb5135150588da16a63d7a1dcb5bb07bce790cf69ef8ef5ce5eb1d1932
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xbb2cff785fac352dc3220f613e003bd53185c4d2c91005cdf065334b2cb3727524c6fc7b5c451158e6b0e8ad5d7ca6d69218f42efebb59ff76b5a346672c415a50d3f6992e35a600eb0e26f8ef2ec5d0c8e2f525a78ee26ee128e8acfd76b105cd645d15226b34b46467777fc186026e09102ec9e84a3027798e67af689001b90332e62d6cb946422024231450dfe3998bf5a38e2faf31f4eda369d8b4410e621153d13be0ad9244f02c653f1ad49b95690b89b2203b8e43cf218b490fd06c586d8036c49aee7dcb9dc5bbfc33000b37ff19b8b510c48305d14826cb222f4ca797b9eb6cb52198f629737ffa2b14ae9fb2508e7ac1ac410d27173f2cff2d1f8147ae00c952b63ac099c322a75a4d55c38033a362df222f4ca73a3042336e600fc14a58edeabc7b62dfa7688d68f70d4baef5ce8acdaff3d9cb3fd4a0a155d38e5905cd8c41fb3da7643b1c80368db67ac63800802d1b805b3d8a5c41ebb417f65b36bf4ca76cb233dddf923a460ad13be36e396e7a1c9458f5526e63112f6864c6f785f2db0b490b2e530552734f11482b0e448594c24168c4010205b913a42f104ccfa1058e47dbb14197f5689b417f6e55986c3ae8ede36e3985cff9b832f0ba7857fdbb90803218f3f68aeb0c4ae381691607ac32e3b2b86c7699de588df296a7a108d94d10f6ec52b0ddb7058b9024682de0f0c174fd52764d52e318ef61b89bcbb433ff9b442fef34a3ca3b538e2f525a568cfdc7bdbbe829ba2b233ac35a465fc8a2d38076e409860ade0f8e7eccb7fcc4fc8cce8e999017efb86e4dbbc0e8be46a63af13fcee5d49483ec9b9c77c10ff3338e2f5267b57312965a32d5fc6b29b5a4ed2e390171a2f4a39c3c1b8441089c5a5f705b5d3edb8c6a353023af50e3c4dca730fd8fdf25631b7b4b0c80db8c2ee60ded28588f90654bd889aa2dba816384f3e812ca4ece1988d097ff2d96d58c6c4189b61bebb5286104b8d67fc9ac2ef1afa0db93b62d2282
  have e4:ae ad 7 8 9 512 c4 s3=al:=by decide +kernel
  have h4:P al:=aa P af e4 h3
  exact h4
def ak:List ab:=
  ac ag 5 0x30158a218180a2432b06166301449c452b10c514f9f0a55154264cc5624d0c6c271113e57a954550a44c9f0cc5624d0c6c270148b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ct (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P al):P ak:=by
  let s1:List ab:=ac ag 10 0x602b144303014486560c2cc60289388a56218a260289388a2d331588628ea0c05127114cc562950c5a29664c0512711550662b14a862d14d227c301449c4554264cc562950c5a31e451e8c301449c4554264f8662b14a862d1d1348c3f190c0512711550994823cf8662b14a862d215348c3f180a24e228e950994823cf86632158a5431690b
  let c1:ℕ:=0x1bd3da75178cf32df928afe45fe338237e4db1dbd83b2e023c6f8cf79cf69d48032913e7e4ef51732c86de2cb1450a5e340d4de2a43b823cfb583404760ee21b214710a94a528d4e1a74408f3bb34848d6ca86b5db546b32cf89cf6bd494566ef6c54099ac24a61cb2abc005f96a700743cdc4cedd3c4511a9937fbab3c49452a36f13810d4c08e64cf1af41ad4512b857b049e2e387c0191524365d416e11ace4b1a90ab8d367d77934051121bc203a5e76c6a2ef148a86b5dec44b41a52447a04b4a02e30eb9de4b1a9384b171ae51d0f35c630f3ee21ac58851b2214caf951ca3e99145bbb56a35717d9ad38d1d94527b676a454fe6e11fd153e0add0c71fdba7c90cfac1ddfb5c4337fe0ebb3ff2e1931bb46b93eb1c7f5c6b947451c4cf1cb45df24b85b8ed17043b785fdfba643cbdf9c03f9411794fada91445ce3ae0aea9c2550df95143ef5cd647f3ec1947615264c8e4d5d42d1670c6b89bc4a3709aa780d4945125f199b11d2474730f712c3b44196e3c4565c6f6f7173528c3cbeb92e6a5104b485ce0af6892f2a97e6e18e380744b09a36a9e0352543a345edb11d141538eb264f8c2d1670a371092d12c33a35c44b4b60d751535d390549e63e419f21030b3644768b105b9073134a1224f15282b5a44d8db5a333b0e63978456dd9786712e744f90654a819e3b86e38e6b50b30c5a7804d33bcc3520bba2b68b2c3ae5cb30ed56c3067ccfa30292dd31fea8091054833781965366ed3836b3b0f9066c9423b6660c5236e39f5b0ccfa9b727b64d025a0b17a30cc0f231389b7b4b0c398577203cc372e0446e3805b97b58ba37ae01d415898a3de3c7680ab1144304d025cbdb78f59ebc7409e8eb5fc779050251cc9cc09c00ec80c2ee36fda3942ff222703b3f64d6e33d5ed5f3473024410cd22230a820e57
  have e1:ae ad 7 8 9 512 c1 al=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0x180ac510c0c0512195830b3180a24e229588628980a551228b4cc56218d852301448a2d13998ac52a18d852cfa1ca22d4c998ac52a18d84e21e310e514fa64cc562950c6c270d10e51269253e9946198ac52a18d862309388b
  let c2:ℕ:=0xe0f2e824e33613254506904428190e3d428e3a14ed2a23fe4f10b5c8fcb0cc7513495165e38bb0e2cf240256909ec8c690442895e85e14ed2c8c222bfe20583941a075752412b1a48670d647ebd3ca3789211eb43b5834088683a76c9e0d4d1d767c537dc121cc4e19bbd433c3ed28f8ab6f0950bc3aa6e17346975127a748529944500012d331d74c644029949f92a12bc148e87ae5852b5b0450bfc116e774fd8168c2998b2e6d455d440c1d40243c42d4ca7903af1fa6b04578dc050c1a9da35847af823c136835d5453c76af0111470521a2aaa7e145266d9bcccb600459b42d050dd188885807809623acb0241103c7560014331a322cda3e30aee26ca654811e29c50d6061891bb0e9ad852c886e69e76c9cc40d50df9244534188b8594532afb389d5bde8b009a7762c44825b6a15340046a220f8fadf8df91e566e61f90c01736a9ac20b12aa51120ba621571a6b133c44825bd05c528c7d0d27d00ce75537e5950c770e39a9847f82ff0c003d86f10efa2a913482f096d4115c5012222b945aa689ae046a9c08748ee4125b6ae4ffc87362ad30f1975c3410148581bcfc885f32d28dcd514b195feb620a14578ca01d4941b0c97d4a96c06c4a991ad279bda1a66b88a83ea2594d28d48c8510cc9ce76df95658b50481d2737e676d21141ace77573653114810856f59ac6b11209925b3ebbbb2e4f123f03836fb2b4036037e3d5bc4a370947652d12dc9a97e59ae2aebd763dc480fe0db8dc8f9fe9a216eeba05763125148ae019646aa8c6dd8e9af32e211a52ae8461579b9364116da6dbb5b41401941a44b677982c9f049d2880065069b6ed9de075c33f94ef8ca25dbd5178f3d211a5155cef06b652addb353f8ec1cb8eedb14607ebde4a3295592a
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0x602b144303014486560c2cc60289388a56218a28737980a55122998ac49a18d862cfa1cc051229bccc5624d0c6c29a30c05122a7cde662b126863610ec05124914629f461bccc5624d0c6c2a1cccb51249153e8f461bccc5624d0c6c31154e651249153e8f461bccc65ab12686361888b
  let c3:ℕ:=0x6a6e0f52ccab5226b7c43689945a495909fa455cc50499a308a9cfdfa400c9711a2c347d9bad5543490833e18fd805c1c67d8fdcc73da0393448f5ec0ad2a236a143c64ecdd1c64d1ac68b52286185a982ed61b952a3dfde69a58ca2c496968bb6073f27fb6d4b8ca6d6916555d94f312b846652da308ae1745616943df443a62ebc64e1eddc18c316e6dbdd50707190e322ac221fa4070732c2e4e1671efa0d86f196e431585269b38075c4c73ccc3c00f6af41365d54c66d3d56b0ab6cda36d45ec4a53c95540bf97192db35378317b124ecb3226e42ecb0d8b960d1ec35a5d8ad2565d12134c868db1d86ea2fa17640557489576bbab85cfa0390b2560db66238a3f621271e4830a8252444a186bc0e3f268b166f0114d97257420800e8f3e28d48a1860c658fbefc9a2c59212748e71e0c5b53d71922256d2498e37c6569db77d08223bb65d3bc720f116045e8c861fc86886e992232286322e3cc41cfc859b6162c7847de0be02e362bc067c813c960c1136c784bf0b172f784f20c78a4849d20c958222b7c386efa038a3522861814de17cf9223defc1bca4887fc859cab6c94f2528a3556f02dd94f9623664e3c4584d3d7d8782a0adb814af0110a613046387f31046387fd10b67525570e86de10e94c33643613a61a09bc67b170c95a1bac20c7f2e3336c784bf0b0b45869f34a29483256088acc8e88f08a2bd55337ff286182d7442cc8abcf1a61e32e4a3f2161a28b41478c1ccb8da2c4d1646800791e9404528c837f83bcde8e3dbd39054231e1360949b61a7a2f0f12565ce51a8edd440febb0744d854c75d603a523891614af1b0694f5b058c038191a2544888536911b65614af05302990ed89254f170362a521ad266c8da360b4590ed89254f11270424f36d7eeb52
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x5c325783a01dcdbac43ed71145483b511a17b22e336c30e4ebc43a50190fb5c791be1512c81a414002ad0168485c18011520c562f138d4d01b04b3c883edb1482dda16384b1a230db0115243bf337c3cb063796c8f8c3989254f116874510454a29254f52c6c7c25438125383cad1c8d711a2c705556eb3f588ce01d98693d7b02888f2d5e85550643879da3bc0a38124ed2a23fe549de73d4141d6043b579775b1b62369f01d9ed483ec547cf91c531e91abb3c70583330af43bcf5e50fbb2121441d793b662ac995c4fd673cf50251f1551eb582f389eb6c312ba24493b49c3e2d71cfbcc6f17c32b42ae1ae29a2121a735c6f31cfe2b12a45c6cf6bd4ae2e203ed712c0b61d86efa03cc42aca63c4edcf89c7c7e1bbda6e80ee2e80d715261680e4ed1ce999db0a52ef83b68370123c84f2fb0f29c674ed10f6fb6d1ffc66e6ed9a9e30d1d5d2fcc43ee202adf0496088683b27154b40a37d6cbda6c3eca37d6cbe8e9d4d783a45c21bbef1264c73cf8e208ec5244e80ef185cfa650cc4904add003ec4a99bab4b35a568c66dc1402c220d774b3627b4da993b59ff443a60fb700745a9b683159ff14c73c7941c4851c0a3cf003da2488f4b12b712cf320bb5aefaeaf9833f41d4430fb866aeed9dea65b0d0349e0d6bbc3ec509983b1223b71b844fe46f963784f8e47379f221ff207319bff36d42ad5adad86ef357f0ee85d8b9d629dbc68ae3218d158521e300a658522625c2e0006a99f2582231a322c21879834cb722a7223620a8205b17721e4e453cd1003974fa3fd8c6d0ab4052132b7060a44d82d2416151f7cb66a70038336b7310fb1b630db004db2d8a5d490ed496106fd13cb063796c90ef4ed08ed9406a65d0fb3c608dbed484b3c3ec6140b677b8ac521d32c754b5ad003eec978c48513e419f20fbde6453cb078d713d56329b0bda3003ac2c
  have e4:ae ad 7 8 9 512 c4 s3=ak:=by decide +kernel
  have h4:P ak:=aa P af e4 h3
  exact h4
def ai:List ab:=
  ac ag 7 0x30158a2181a4c0512195840b0980a2692b062903a180b05134984ac28e40fc7430144d2612c158524c5d0c057a891f3e7e34984b05611cc798c61d0c057a8a7cfc6930960ac4791cc8
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cs (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ak):P ai:=by
  let s1:List ab:=ac ag 7 0x180ac510c0c0512195830cfa6acc60289388a32189bcdb61ab12686360c1289f4d598c051271146428119bcdb61ab126863618860a4cfa6acc60289388a321409ede6db0d5893431b0c446182953e9ab3180a24ea71146d321409ade6db0d5893431b0c44f230c18b9f331809c3f9b4c8de6db0d589d49a3d0c7c36188a24f230c0ef
  let c1:ℕ:=0x192f0e57ceb576f5a72d4cb7a854ad0bbcfde3bfc321bf31b2f0f192f2e3dab4cb7f5b0c5daf74fc594f3f77650c5b9345636ae643fd6d854374cd5af2cdb5dcbbb34f328b32b9b440f52bd44ef9d321daee9d0400b221a32103c74090a828ca540944302418c31525876024ed0d773f77ae1f26bb4f3bb3de5b59d41089d8093b42bb2f1de2d3902440ba54ed0e30c4107ef7a8940077790513bd3bde585ac451136b1416643e50d4871d232d3bec30c6501085120749ced9793002d32cac6d9151fb0baeafa455ad08eb1661447197b8034732e54860f70ef9fe2ceda5466fa04adc310412d2c0de55490d2e953b77a894055328bca77831f8b5b3990fc8b7a790cd1021344a59a0093b41ef4cd617e3e44676acd1e436f4f6f9fe400b28b3229440f6ad49880866d60f519a2f69b6b7436ad54c31db5fedb558352a671120105391bf210ef4ee00f84e08d8dfcb5cb6d4c2bcc03e92dcd12d35a386ef75385cf6c5e18b57cdd4e405de97e3465c8cd12f0fa41f300fdeac4eedcccf4e2d03314705f3465ad84505ac56160b1ac452683b76dc9b774485299606dbba3a66405ed9125b6ee8e194354b136d14ca96063125622d24b312f6d5f8e80f68de544b63bde3b790b00b4cdb5226a549b059dd706890344ed0265ed5ce9928b32c45297bfc4395cfd61b645f2945326c280b51c876d901794c452046876024ed9157e3ba676d8b70af78113b2802fd1723585f2d55283beab94c4db5adc63803249033300b9017a649ac694b75b557cd4d12649a55ad2e5f32ac3ce9566864093b512e2dda3e4b522c026a54840d12cb8c68eda562da6751487f69b8fb6b5dd9452c4a25b0f6d4e0412d2a232808bf31016da222f5234486f7982c9f049d2883daf3f6d5a63d46ab1416f01114a66221779d6d80f14431a44736e715c7a33122d2
  have e1:ae ad 7 8 9 512 c1 ak=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 6 0x180ac510c0d2602890cac20584c05134958313a180a2693095831b01449a4922910e8693095862331808a30141f8e869309589a401fcd85a2891cac
  let c2:ℕ:=0x3290c41cc8abf9d59bf75c6c35dcb2bd3cd39843f354ce3a9c1cd618a08415ed0eeb2f06c21eee792824b560dba73635eede5fc174b51c4c2a2db0b49309f341cd6eee8e160c0dce29263356189913b7128b2a4c6210ee203ea8f35718625621ee0c3345adf51c10cabb4adee62b1c10854a2157ffedd4cad62b1c6e2624a83e16b4a241a40521806a830ad64fe28101c8ed434470cd18482bef34fb12b58ac703222adb04eec2070cd103e6e2fb0c62be4c2a105646835ddf4d8ac70332849f7412c86c28ef9267f326b34b664e94fbf3511f19a0bf19d62b1c3c3573886f34a2b772d143e6916b46472a0cd4a3f6c1ab7153ebb5994934fbf360bd3b11c2810c03ec4715ae205afbdec472150c1448acee09882808101c8e7cba0aa824da6f3dfb0362148449d2b2d49a52b74deed16d612d5eb264a3c34eb036b812ecceb1bcc5ae694eba84a7c0aba6c6a36e56e01abf97e369583adeed16d60a1187bac1ab5cacbfffbbe57c24144f930abdd7c820aa8da247c60b2db399cf4aec6eab21da22031c088fb78828ab6c1e75dcd9afe8e90ba3cd128073364ced84d3ed96f56db8fac41ba9033e93962be42bd54fad9d4c00f74492488264a040d9723f93e017358ba42f08824abdd12499282d60810e49eadf1f75cac99d4b345f0928821c6c0d6750af354e500d2ec98dcfce55b234f3883174a2cc82048e36e9210cdc8336690421be29031397d499f0d2d916ea2628c489613758d158627c868c840f1d803760251828a107376024ed22af9633f5b5bb30bb82160704f2b2b21472bb2d5f0cdfe0b6cb86346bfbdc8e80db9fc31a615b528bd45b5c7b6b41088d5379f5a50ec9af6d0e5700b2d5f8e4721bf629f5a72ee9da2bd2b2f0f0955fbd69
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x602b1443034980a2432b0816130144d2560c5207430144d2612b0837dbc9d0e76028a40d2612b0c48fba1cedf6028a8f2085bc9a4c257ab0c8
  let c3:ℕ:=0xbcbaf34eb255bce64cfbd0a4dc74be09ec5feff11dbe04a2b5bccf8d1ebf93bde4c4fdfb18847af14e95bce097c0746cf484f1c7fec6097937a5d0c76e101ceec31ec4c0c74bdc5e45f494723c66e4eec0fc74bfd120fec94a6b5f2f18deccf9bccad82636cee5f9ac4b5de4ec91dba731d2f827d8d9eca4dffede9bab3b32ef0c5e870152b45081deea159b0a21ee395d58432a158645db33e2b824b9cc6e2c4fdfcac74bc60c15dc5608281002825dec80e91b8e583bca4770098c8b9882b7892aa0c09240cceb1414150616b2b6a29b68dccacc15dcca448f42cc9be5afba483ff84b33441deea860cb9dcd2c072690492e69a20491c824f0d284977bc5073397336abcacce5cd0deccfd1a5e782469054a29fcaed0f7328508ec14dded0541bf40f472b37ca79bbb86b3e2445bbf57b3293b7cb5fbdc533f148f71520fdc8c48de98d48cf82498cbf8f95293764866c94eb4141585776c464d58c8713390f28c1a91301ad40f8b72d4ae64d7ec02d138ffe11893dd3d74dee5ef79e21a728c9166c15dccab5bb261923bfc6dee16c2145b6b3063a5994fb03420cac14335c33f524fbd0c4e42bcd204a5ab06616ed087e1617e150db3293e2b24936880da87a26396052e083d25dec15d25dec21dcac0816bad6c8c212b4a09c047621a3b3e88533ffb382795dcca142b6d6c1af81512609e5464c82b819def9528b1c62b0afe88f758c5cc8f0acf68cac8c86c0842ad057e086c10cd4a3f347bf710fc4b20b70415f36b5bf6c1ed3b5bf941bf08a1d057956c53ef12bfcd6317323cb86ade7770758407634152e044421615533f21b1a69849f75acfcd91bfdb2e7e132043a46e263828e75325f8211623c38c286922573e224dcaa84485083b8595327a88533ff779514483db26448de75c734928bb535bd39e749204e751dec1afa9cfdd
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x63b1f624defdebec5d3a30843ce54f3cccb8913f1b2449f3366eff3684efb88d3d9a58ef5ec3ce9cd143fd129e7323fc59bd10f3e553aefd3e7f1447634c910a79cf6c85d284642cad4c9754462d5aff19bb41b3448135e05a6e0359ed2e69c558daa67b1dbe07c621687cfc58d3db866ed209a664edecbffd2996c809b496b3254317ee05035a95db5bbf57b16b8a402486d7c0f3e56d13e8f68ffb41b8ea7733f4825a08d06b16b6cb4406f4b00206c3e32f88cbfee6ecc81ad13f1b2774c76d256c1486f73e8f8273ce66ebadef5ac6c3ff9255fb03664d195db4eb953321db1eb3e2750cf6352b88f6d7ef95405143da0b0c89cce0d0595306b7b440c410b1d4f88d3d8d312749a9623cd1bc341b450f893726945c9a979ef4c3cefd06bfc42166e3ff846ced8331b27d0cdba6c5628773634432a4edb1c48f773636f2ebce6ac3cfd166736c1c4af4fb637cdd46fda73ab43acc8f1114062ee10c6d2ddeeb8eed286d184980198b563529594042f2cc97d14d4018f6c310c4e41306c0dfe35238d350b77311cfe5482fd56497cd77340789a030c8f001294a04440c57acc9218d33a33ebe03e21b433d16a5dbe54f128e8d7ad58401870c8f29349bee5589a3f1f76901033097b54020992b53091b5f506aa25f749644f0b9ad856cab168f90c76cadcc41512505acfc65ef956c4ccec16317fc4f068c8033815044f64114fd143c5ec7acee5cf31df2d3ad1ebc723d3affee58d40d24e1547bfc61946476db0acf7114debe13d684c90e9d75b8c9212b88cacd58c92a990ee5c84de0d17bd14c49dc12788d299092b11dcc6fd2db4ae2023c240645b344c97cf06ac8c87b45514e8cab8ab52e498e506b83b444ebe43e236617884f5b1ec4154a7247e1cce5f95ec622ccdad14f96b958423ede20e020e8decdbcec98661d
  have e4:ae ad 7 8 9 512 c4 s3=ai:=by decide +kernel
  have h4:P ai:=aa P af e4 h3
  exact h4
def ah:List ab:=
  ac ag 7 0x180ac510c0d2602890cac205ccd46130144d256145207330944d4692b08398b0945206a34958323a184a298c81a8d2560cac251248ed4698c820af274351a4ac532688b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ai):P ah:=by
  let s1:List ab:=ac ag 6 0xc0562886069301448656102c260289a4ac18a40e86430160a26933184ac3124118873f1d0c058289a4cc643095882c82310e7430160a27e34998c8612b0e6
  let c1:ℕ:=0xb2006f8a868b130a8f2e8c801181d57adddc420c92c4926cce224b7c2466828a4a9ca2935b8c1a492c98b53974b141d61b8992bacea4e4880917734a1669130a9388acca4858c224f95bd404c80f91347d324bee2a4c807f1f0b2e2b55ec5aa05939401613004c1a690c859ba90993000ca48c08ae923080a6d28d46353d1a4491733674938709497895e3e5502d054857a4c76a0f10dfcf51dec62e0956080e4813a9348ce592bc02e4491a5b1e56e0d4c9e09af30e48279d241833d0cd084a562ebcc413ac6c3c9dff351c827896f3ec6091c7a6cce32ce8e9023898251d8ec0d2318a42677533e301f8b764d277fbf78884ca118a426394024cd12c8f5ec60c697c0f357b1b5fb7b47632e9cf18e0ed62c22c9dff894c001c0869099dd2307d146075455f41323073a632d010737c4698460a4cc25804d5c54f191ca2e7a5988d3e8f3fb5ed2693293af5ae32c695618a408499dd4c5a57ecad4ae55b1b838eacb9934eb64b18310321b085ad66ca3e357ba409484c01dd6669128c89928d10884aea45e87b4a448f9ec2bfa32e9069104e58b2a15c2badc84f7481f2a0cbbaa0e540b24261a124529afd3c358b924c1a449f7562d8d1a53d4a2179508be2517bd157df001a03cf8899f348696749ede9668ea7c56a2909929e6d9d50b9ab335f140460f15edda0160b77bc0333596e15146ab01f28128bbea44a267c763222c2ba643a3f357862cb9917c98dd82f1ed917db81ce69aa68c5664ededdefa2ead06c5489a928106ebfb56b176193c2c60b2336f33b070877b6a431453045bbf57be552bbdea34ebf77393de3ff001b5a382fc5fc79508540d105ac03bdf549cc00b1e5528473d7eee88cca1293d1db3352b95495c51402
  have e1:ae ad 7 8 9 512 c1 ai=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x30158a2181a4c0512195840b9984c05134958413f184c051399a4ac20dd0c2602c144873a3f1ccd266321589240050e9
  let c2:ℕ:=0x16003b89d84186291d47911f0591103ee29552d95260f33af7b6316546cb8c8f0b1be50400aadd6562061644f0b85afbd0c4014184b1efeb9a3c2e8564d995b19997594c6d15bdf65987b54b9a06504d06184093bb5b828e082959847f0e3a454b065043000a80a5d1b5eec2ce90d3941c0188b6caae81130a8f0bb5dd29b418cb7d5049914d16c9914c21291cca9a26e936c97345ba27bb583dafa83e93e6b3be7d45bbcd301b142fba3d4bd37268fdc71fcf516ed53317400041b324d7eab4a6117da7770d42eccdad5f4a154d5adf2f4c82cf6c886cc026a48e1d2572fbaadbf3cd94b384356316d22486260885507221505cfdaca020432d601ad08826cd3647f32a4c2db447c262c5457b2604887a4d8223e2cd5be101c54ca5e30a965c74540f39dbac508c9cc7a68024ae9a191b8997d84356a0fd16744210c4fc9ae834ed0f6bf34d1df8b5cb100c421ba39dbee266b7e938c95171d18388b1273c566a06cb051644f0024ae9a2f8314337b6d2683146001a2c5eba43f49ac10f37c3cbad264aedf3eb7db674a0d9105f658c31f01c004cbe68640c4c00b4253667726681ecf5e5a20852ba739633c64b1a2628b4002603688b54e937917ca426653403208e1f8826a446c17c1d8d1efd9d1020546e1eab6763033790e37057af9da4065453a6cfd0efc32e375c381ddcee61c82387c98c6c2a11c93ee9ab263d234a5885d0004acb2662c15b2b3d76650f37bf7493733c3a13334f132aa91a3be264ad2cfadcae017c5012b4f0bd7c20dcaf5548647141cf2156750accd3c5bbfe235b084caddf06fd0834750132b2a933166c0f3423334f16efd01273bc31a484b130a8f2e8cbbd336f9316003f134335912e62b33
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x30158a2181a4c0512195840b9984c0513495841431f8c260289ccd25614744873f198c2514320ae6692b0c5913f184a2a84d6190573379a4cc561688a
  let c3:ℕ:=0x3fb1a31b35bbca696c8579b0e6aec9ed93897cdc333a5b1f37f00f39b5f29592909adcfc7c26d686ca55f25b951e88fdad1ecc9716d5042281c83be5708d523a7b47b9277460d60d7d74ca714cce484fbfaad48e9ed1ed76d896ee6d1839b9f1b0f5ca48ea7174f0e02d66de05e6ac9931ddf026aec939a5ddf8ff668677cec1f3d5d71c8ca51e6e7e11f8263945dbb7e33d5e10f8e6afe79313fbe573291947ba7b2018b54b9ad25d3709860e02d92ef9ea37eb18390dcf04663ed39c52f56d7766a43c23ab140c8ccd7d26a4d24eaf9dbd5f0cf0d42333069222357dd2425e531464992d0f08750931b4a850f5d1607f8b74581fe07b40ed2c59f16e71fbae291e483a8347c9a37e294f062e68103354e907572b9c468f00e5cc69eee3611591f583821eb7612fc5ba17dcb8fb4c37ef8644c816eddf04fee91f9e2e88916543cd40f410abfe20d51b17485674a03cd9a9bf17bbe875235f2f8e2111f06695d78b180875add8cf63dcadb89860e50a063275bcc7c1a48b08a80a6d0e076ef8333b45bbe2b6cb49a3db58d135c330f357495471562d6de2b18337ff5535bb7a48860c4384d3501b57b56b3de75b3f5d3d0c03ea3144f857ccc517c0a2db444895b4d8c01102f56d740c2a029663bd0887c59d280f484fd136ee20f3d6be37e1e923794dda90d5142f7eb71761c21b500f883cdc5cc67422df34b05f0f8264b4a1263ee4a4c4df1c19b3d13fe367651235e9a7b2359df63d0507eb717003371c1bfbd008b7eb23481d8994344c22c501d434034fe19d7a4851b45ef4034fe19d08b7cd2641749a90f16d5e181d468dc818f098e582342746146c0009d1517066df2c0ceacef9d95aad48e19cc183c9399cff82683b4ead7c0bd745b4436102caac933ba342732024591147bd4c
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x3495bb545c2f558a0201080f870bd54b0c0a183ccab6c1504bde13086336882cd07cce7e09563873293767d708bf43c3f46338262384d50c537fd15afb1875e9b43ba3db4a545c2f46354d32bcdcc30133cc72a30563775044071e54e1557ac1506a192aa5acec9930da0b45b94db389713220008333e7f7ca5ef889936cd13a0709e2e35d0f8a236cfe05d7a6199a01be6b45301be6b91b2eeed6b7c4e1a46c3ceacca6818a51e20f9ff8b5dcce6b2c545dfba1af8a0edf21d3e340b242e621f29d529142b24cc7ccdb7c543656372d292db484f70623aaef0cc97ea2dc1bcb716b172fc0a8093a0ef087ee21f29e9142b0fb774915178d30a8b6df091925b48bd745b4a1eed8442117ac2cd998c552c9d847277318ef8f542f50d88b8b54ead5534958bac582c0cc9ccc102d41dc42e17668a56b554f0449b571d15279d4384a17d0d9a7c8e23d73655d896c1f038e87b9f7eab7c265f6a0dfcec2e794535237c92b62b49e3327d60939291c7c34bb415bf03cb4d4d2ea0f92c4b3f36e0afd19a92b15b17553aae13494366972d0d6da3f7d47bb5061ac685cc40281ec204094fc2957b57d26ccafef28b0c4409a0ec0cdf166c98c8febe6ec110289533dafa83c43d9399cf063aa176b13b2d5c745400b96ca79b45b2db925236ab3b971c269a27ba56c2ebcf056bb15b86b3b975b471300a38517c58325c5b4701811414b3ba170e7c131f19277669f05c5b7490e56ee696ec1ec713b298ad0e6d741892a549b15189a8e27b4c774bd745b441117e326b9f78a420b50e53b28398a66801dd04f0745c687679b56b1c80b960e40ce4bfd8a4a111ca260e732b50e535d931cbe602e5a194ea551128269acc22777fd17b096680098e527b04176b2790531437c
  have e4:ae ad 7 8 9 512 c4 s3=ah:=by decide +kernel
  have h4:P ah:=aa P af e4 h3
  exact h4
def am:List ab:=
  ac ag 4 0x180ac510c0d2602890cac205ccd46430980b051201e4d256206e66a33190c2602e160a27934996ac4008126
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cq (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ah):P am:=by
  let s1:List ab:=ac ag 10 0x602b1443034980a2432b0817335184c05134958514821d0c7330944d4692b0c39043a0ae66128a18d4692b0c490439ccde61299450c82b51a4ac3964114873a1cccc514320ad4692c158a639e410e74399447f8a4320ad4692c158a6322410e74399449a44182290c82b51a4b056298fe6c42a1ce87328a290c82b51a4b056299107f361888c
  let c1:ℕ:=0x1522695f4054e10060e280856a42f06fc2d72dca9b6bcca2bfcae0986b563339f523633f2b2f570709edfd7a37b33826f2e43b1523851f523ec4f6e1d6f3945c9907778ffed0e5b6ce6150cc03651955759861df4406ea5f79633cc1449ed9089fda8783d058563d95c69e9305db3cc5bb22216650065928783abb029b5a9e9ba545c74687f418059a41b564a8408100a0cb2604341bf092ff45a88126d9216644f3e7418a2f6528b880aff6482d745c5406d24ad568408100a04ca4ad957269920b571d150057f41a68add5324428132aaa5b0951d1714cc83313aa01b3191295171d04019d163b10015bcd39a8f9f5cc9a06017e920087a0548936558eeca0b54a6b02820c15280810d8544f64c158fb7395bccf99302ab415170bd88da102f450cbed70c5adfd3739a362e69529dcec8ceec2040281329e815563d4eec63067bf754cc0833834149cca17de4c20401951ecca17d44ec91834e442f66972d4c9c40cd183bcbf4bac56efc523defdd501882e6871726967fcd870bd716b1b433db147036aadb866a6ed1c7fc8d06d58ef950a6c2172d0de4c7ad0586594f0ab2a2401a6ab1414b1ad35abb06ade24451390263e040ada640e7620f42f695033e75fdb880b1c2638c0ea7b8255904f12ccdf4ec41587412bce96c50de0d621ce84c28cd97b6472b840834528bd5cec48a96fd02040158577123e9591aa19083d133f398529d4c155b3033a7be25133e6952a61702fe269730897eebcd58e1cf80cdce96c1b3284c28856a64cc78ac60d1b3e97bd454acc5c5f7a476d701940d4546cf293751574cf6e19a43224d53e20765132b3783208733ed97ba0916b3d8f51ffb0bffb1653ac6296c98d985460f30850471512e9ed7f541
  have e1:ae ad 7 8 9 512 c1 ah=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 4 0xc0562886069301448656102e66a30980b0513495861489ccd46130144d2582b0c3
  let c2:ℕ:=0x1300170c84210e2904e2bd776c052e2e7729892adb040584e3402b6cd93a47acd1322d5ba92312805043060cbbd547fdc117b0a35371b5163ccc8054c021a53d22ba640834c0072a44aae276291d6abc52746146c9863455b7c12e2e7d14d6795e7f462e68bd745b5296342043918c4102839994a28081000631655b8e58253b2b7185ae79d29b495fda47684e34d94e625186e0a4aa664c0545c74453dd47805f4590e11cf4405046c36c7954c002c5b0cf00532ab79d0cbbe45ede0c10d5ee3034d3d26061c01669aa6c300020444745c54f47d24ec71fd069a4eb1c63498a02040280d307c0028810f090f454a1810f008285ff45335f4a17c708ad28d4c40a2a85d82539300144e84db8bec315e4953ad21f46c98865d14690594a64c0b2216b06120d027b9a4a326fa4562c22db3b1f97522104b43b5857148f2b851f5d37a4882d16da705c74546c792e979f24cf4c70f2d3ad5ee32dad9fb69420c10c0506444eb20b7f7501b02696156ee281c08100a04957b820c41d9a269445513bb2e015fd10045f48933440093a6dc2bd40430c6c11c9a9a4a1b0550e53352951d17041a520d9718e957f3c04e9fb573697401828c0510d9bf828f3551061008560afc7f354749697facec107171d153515bb957501958a0204340281002c8a5b29629284d2860f49523694eaee0f0e6d294acd410159060c8517b9c6953c30a22a4789cf39530d39a37f4059a5ddff49ed119a9a695ca33529a010e551930d39a5fadf1ccf4946f2c9ee32dbcf30516b5ddff446f38618e432e690e0e62974023674573123c0441fd06fa5f55d104e1cf8844d7d2795f4195171d21971d8ef5fa
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x180ac510c0d2602890cac205ccd46430980b0513495871399a8c2602e560a2693215871b99a8c2602c144746932172ac391ccd46630980b05134990b9561d01c73399acd461301609c6f34998c85cab0e846071d2e66a30980b06f34998c85cab1387423038aa
  let c3:ℕ:=0xe52fb4a0ea46ef14d6edda9309698c8a56e51bb23a4d57141f90e9820f92d3de9b11cff45b1b2321268ce1166fdcad39a603b246902511b0c84b041663bb8c78fbad9cc90b0d0e51269a981c86dc134ee311b17b0eb1a53d12776d70fccc14e68e68f0c828d0c8f0cd9a9a382c0baaa64924b9e502263733c54a1a439db60ef684cbed297298b91e8efa1aee7b4d0b9a63953002bad14c7936c915b48910d4b455f8f6f5b53d1a6f816c91b83e56312d59920a438c6a8bd5b5d03329a56e4d6d1123125eaca58c440d2deac98c615471d867d3fc795655229030716d005e9933fb254494f66a7ec25ae87bb63b6b99b9a564e5cec0ec9d8a46118ba31555c74544db86cd480323f4ad8d4a486f64ca0b59ad938a4d146f70b900a24af0002e669ab499e7d01880a2099e7d1fd06fe8f3dc00d17e0c1aea8a2d421b7336355820801b722925438028bf34088104f9df2d64e78e455cd4c712b7209d6b288cb10a5544d994a2810953545fd0c04f0dc7c6518cb084b6a0d043fd3234005f5994a28ca082d7d1334a124679c8334ee394093003c0c4f36d0af89f35a933500eb6d24d2557bb4324934948eea0f09292d209a74030208a5a1d4e9af96d022912eb109a9157827894e7c07370958f749283fb9a344c5b4bd57b535fef499a0410085eb6ec7720c7269912daf78ff9d38f5951c2534e3972a09d9b4d4915e009e63cc197d9a1cfe028ea892e2dd34c5136f3403945015d5f1bc3e24eba8277f2657ecd1a2693537eb716ceccd28bce7651334320244612680011a0d0f8e5c24ac14f0ca03db292d0d0f8c0dda693001d828323a993000b0f0b8c9914c27360b4a3462513af30c7654a0004b264c0
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x1b36ad1286050d93d035dcce8ee79b4eec20429da4da344a1864040239258ba19b52882101520b2292795545c744a963c545c015c16e013275c109356014596415525b13596fc034e3941ec92d413ab0168cd580d84336e1274d3f25921df1e3f155804e082959b83695419243000a8157aa44a084ad29616c156656ce49255ea9d229b55d18b505514f5c1bfd6ca592480a1eed8a31e45590a96ca1d486c613bb35b9b5e8933ccfacd1a51269a2935b84ba408468cd9274609d0e18b9a0c51b18668fba69a5db87ba64924b8126dc763d3418369aca29431417f5f50565942df263427400b5ab67d726644001ee4a4dd76e8ee7b3eb2fb4a7a966cae90cb9a634275592a0074284a7e564158eca2d589dcc78c9a7d7d3726660972a08290c02312d66daa9b7e1013b75faf8a57a3326e465e656ad5c9b6a8302930a9faeac78c20eec41593a524c351c394a8123249467394c2a504054a6e5b5e1001a2c32a6396adb0571d0cd181c5332fb0c34ba6644912733433bd54beeed22bf543002caf988b932742fb4a649260828a56e187bb00a6d2b1eb48155f96d545c34b2e4d92fb334d2e6a9990d94cafa46e64498fd54c7c2c594caf2200b2463200584c39a42682925529800e58c601e33bb0e347d37a3ab180e84964d09829b991599250abe9967bc381e8fdd29ba68057bb24867d751e9590e2e6a888d1d2b0e0734490c16e595666d180adb3700045e356440bd5b5d0dcf4984b5c325649bb66810326d7a2f5d16d57462d415453d8fb553846958a6a3126564281290e31505994a514d5924542da5629253a5b28bd745b4eec7508f1518311fbadd4c75184d6c126d7a71a7b9a7a43af79a369491
  have e4:ae ad 7 8 9 512 c4 s3=am:=by decide +kernel
  have h4:P am:=aa P af e4 h3
  exact h4
def as:List ab:=
  ac ag 7 0x180ac510c0d261301449a432b0c16933180a24e2691486612b1026933186c0512713486612b11481c81a4cc60289389a4337986c256229057434998c0512690d206f30d84ac451cccc602890d34903e1d0de61b095892452008b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dn (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P am):P as:=by
  let s1:List ab:=ac ag 11 0x602b1443034980a24d2195850b99a4c051219589a289bcd2512290ce656268a369289388a431b1ccde56268c47c349448a431d8d86273379589c4d20af8512290c803b1b1ccde562713462399f0a245218ec6c34b99bcac4e269006239df0d35aa8914863b1b1ccde56271348034989087c34d449345218ec6c733796aac4e269006931213147c34d98a2431b1ccde5aac1589c4d24d006931118ec
  let c1:ℕ:=0xe73329f50a46193bbf119a83f441af783d8a3009764cafa830b4f97c64679273160077142f4a18353ebaaf168664c0aa8fb7a273a265aa6cf186b0e448e51b459da5d3c6b141409ca1286b88db5c102748e6cdd28a56893e54cf715102765434255455d128c6e0333c643b04090330b33abd6b3e6f15cb625f63ee00c091b7736d38301bd28a6998fb121676308c167f0356e7c5827958097a4c51544f9024ddba3e93db43158135765db8090a961bbf60a5cae60dba10d26d5d6707847d88a195e7d24e26c316e414d5d4f3229e45939b374a3657457d575d10532c5750d38689235f2413c9adda4aeb0db1e3d904f58ecba8566f298431463219b960b6c6d9278675c502d5d00df4f9704f563b623bab983a242b4a0bf191a1db72b16449cc091fb120d42cd5102658e50c6a9f49d343731850b3e6a156c393ab386fd064f090a85a297a3f1701596fbf73191cbb3c2aba93358003c053b2822b32434fbd57b860291436255b0e4f130f524d7d55b8294c5824d7d55b814fb18848357c499d1df40ec04c018518e440941263e5c91c2d45b235a6c2d5833e6c2c935e5ce8172566d60fa4cf952ef06314530a8edd2626a326b95b2c96edeed16d604d96bf542f0ce290e489c3b0c4fb8e2fd638e3f8820a499854d6ecdc6e36cc94cceacf993469680e731c0c08956f98391a1fb3c4b9da34b9336a00024b91fb963e74295f31049ae5bac26232632bf49a4d8e3035c4cd5095edc03ee26fc0a4f391e63bfbe74f188c30d5034cb9d3e64d2260065910a499e51bbb2aca2664e15bdc9b6494a15ba6642b39a4c8d9f34cd4a7432073cd691567cd023d4042292456e5856d53734932f5d545cf95f2cd12eb8fb75db07b4d6d239f87ef392907bb44e3127
  have e1:ae ad 7 8 9 512 c1 am=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x180ac510c0d260289348656142f87334990c051219589a389ccc86028914867c2b13461b99a8c86130160a2431d1f0ac4d22924
  let c2:ℕ:=0x8ab2d3de075d163b1b350415587014309eb267a0a47ecf5ec5813694ee5ce7a0d7e12d30744fbef18ece9144cb3d4f17c796ce126755eede2670a373b556ede8e62642e0979d7350cf9182db47ecb2d89306ec7ee94d24ce04acb4e7ac05694250e3c0a405493f68214642eaca212e450ccd8c3110a4318d5326360b03323384befb5c3246d88926bc4538e10491e6fa10ca006d9eae57b52add21358200a7e1395ed50b1058fa6a5820aa82624c2a0934b6482dbc6a4fbd516788b6740d2a15aa4ef1ef7d085c8da264c11879bc863114f4534f63b0db6e644a72a2d526c9a79d536561096ef268d5ec78e10ce6d856ed55959e49b55164dd0a589398a46149b6367f1129d49b6e6d14befd36c9a7965429574b0d956968d5fb076fd5d6418348990623ac25560d4b0e8d05441863e6ca72c77ba0be95df8510d95c7582d32bc5985324489ee5f609a8e59f79a52cd061215ce1656e5d160d7d5e835f84793a5a57007448ce0253a631923d22425ac12213b95e879c04056959208294c6f99b49322620e76c98eac935d8b557d486fce078f777ef1d638f4f025acd5361365461f9614f191c0498e54c9fe33d560101478edddddff0b1e326804eade8d20e0bb4e88b80b9afce4152429009e532bf7cc98353b689114f26ef96c36dafcc9880cd95335f750d2cee134364ead2cec10caab64c2ad6349b55345542c98f0bb20dd10318269e526d12bd13bdeddef6e62c3adf02d528fe6b9b31cb44ef847e2792f7f01b94542d153e1105b82b17376181dbaa48de533c6485ae20f9d862a92142d933907cee3e86b12d24e4e5153fa64c220316b50ba83e4334c50b12374d9106e5f79cf91247e103be460b5dc9429180d428fb8d2c417d5459c98dd143dba7998b244092e42d
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x30158a2181a4c260289348656182d266301449c4d21984ac389a4c053289389a4333184ac38da4c05127134862d33184ac531c8d260289389a4333184ac53168c5
  let c3:ℕ:=0x3e8899291eb0de6d23ee6e094891fb0e4b9267a246012a9eb133240e4999029263d435eca4c36d9eb98982859382c365bbd70db67a0d79ad949bd404e41a87d3182b33fb203f35f4d78dcc21194f99bccbd5f4ce8c3ac691630a9666d13bf2ee3123e99088e513694f9af19eb1bbdc6ade4abcbc52af2fce46db9bd1ea2f706edfd545d9932081aae5dc1bb2cba2717da1af3b8e5c2b97736d10765976f144d90535dbf3de44a7ce31279b68dde8f42ccc0f3a3d0b30274afcd129c6eeb37009e6b96597d762cbbc5bb237a28e119ee3d7f73944c512944f7a38d0cd14392609918bdd4f75d4aa53a67651314337644efad5e874ab58e2177a2acb4dc0406d1bb9b5a39969cf39a2fbf6613a4790d3bca8535aa49a02d64143058e5b9b76d02779a8db6f6d7f695d2ac39bc8de7f57d983575f5c75b2d2cc257d4b2eb0df55460b0ac598c376116141544b0f52e7d5b95d0a7a3b560887c250bbac6e62fcf046eefcc414ce197d7f459b652551575b94cc1cd414434c3d42b4ece0a260eaa1b79fd5f4e1696155d54425582cb4dd71ede38648518a30596a4c875c32177780fd3bf16c1544ecc359d5d2fb96368b5748990eedc3bfa53110d5d2560828e184cbed5d5d910e4c563224b7af0bec29888ac823dbd1199b4dbc507b4511005b816d2914d42f7bbbd9a95d9e6f2bd744e1fdbc657b961883ac4ae2ad51744bffd12df999bc507586214934ddfa64526d8354cb7457dd23574343e180ec3989590e4dde5f748d5dc22cb574054b314ac3b4098e70ac054b32cb626aa3776f199e5950a4013b5d11cb0a441444badbaeb2f1eb3835c3798984da534cb7448be8297d55d4435f49bba94f98357a4cb3d5908a08e52d3581fba3796f7d
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x1a0c47edb25899b945da2004c3c71a7580a420d30f1ed3ce7615dfebf6dc69c14f08c68f09cc1ddc79d7b4f34ab020e76c011ec53648f17754e3a7e76c012d323309364601823c147b4d7850f553d563b293b89a06facd90c93e0ce938ba6bdcb2446442b684cdd202fb4a243f5759950f6325b2db4c1a28b61518a9318afa41fe606e29853202445980450cdd10320c7448f0b8dd20bb4a3b19a909069d12d37477bb04ac01c7424c08bee84d84c017b4004ac31582733c05307324676e012d33cde8ab3d7b0512e16529300156791da35b2a3c81b7bb45b582db2a7b7bd2db4c28b6174af82890914c00616c13c2c4557acf2c11831bc03ac46c50780591189a4663c1d0e47890fc40c4a06cf0bb38d16d91569218143d7446fcd3d5d13c4395e11b81b85776212ec66a222b334b049208532c6675b288049068a2adb04b57cb47fcd8233448d58908182f99888edbf9804a1debab75b1a07581b6ead07328113ba223206a77bde764acdd128690d62c122414cf1950a41d2ce3b345853c72bba6f4608acb8750a7c5373da3435b2d40b7b5d4c2a45bf140930e01647141d30a8b6d310cc4916c88f2ee08ca8ce010a4f0b290d5b0cc00a10cab6c1004c37270a58d5a31aa33324fbed382223aca2ac4f15e336f1655712c44853b67783efe3a4cf1660746b4890ddb6f3429e23cf83ed3b677a38c894c35e12748cd373b84a10e556d9a8979f1aae8ddb61448aa248a400d15880f3d5ef430c75e7ac6892f8b19883dddeaf4a3b3f906524d9860eb60653392ce330b49ba6b055d20682a61426d7b38cacfb0b50622bc85f54cc1a1a32d883c1c23c5e907e0ce93a398b49b3eab46938bf360be0e1146a5e731d7133aa72ec18dd
  have e4:ae ad 7 8 9 512 c4 s3=as:=by decide +kernel
  have h4:P as:=aa P af e4 h3
  exact h4
def ar:List ab:=
  ac ag 5 0xc056288606f34984c053289348a432b1249134984c053289348a43059bccc56295245a2724ed2613014ca24d2291087404c5bccc56295245a27059496930980a24d229108798b7998ac52a49005a270590a
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dm (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P as):P ar:=by
  let s1:List ab:=ac ag 4 0x180ac510c0d261301449a452195870b59a4c260289348656228e26930980a243200e8626b2b1248a3b88106
  let c1:ℕ:=0xab6c1e74f960015d5c9b064d2fb0ee0c7803a1b24021b0abfcb37bd553560b45b815140abe5336e1bb7d6e5bfbde004d191353ab16578606edfd4733ab22bc0627ae640754b2df5213e6c0f84419b4eadfdd55954b35a33cb6706d04c2934620ed90534e4eac19ce3e2b3181338e30a489155fad94084b11bd439c4e9b440ec50104846d58290932f5f198f3eb4c3f07558e32252028596f4b1c328f06cd19a37f6d9014553c3ebaaf3ab065988ad90b9d16173902657e3b59aead954b3b95d57a9236e3b73b0dce6e5d1408157a0d708c690e385300927030ce400a478d85560e0a614e491800a1be8701344e1bd0a68d38755cbb40b444cf013ebaafb6429c03c33340b677a65927c5981d92ce6f5f1c85c050c374fdc36b5d3a73b55747b26ac790214dd5ce5f14d755644506024d7b5500448295e4c314338413b18990a8c916f6ad958b95d5345587b19246cb945d403ee44557e70afb66e540120a96165d13b73b686cccb81d13b59860f8e1c8425155f96d05425b65d511b0933a638c3960d6f91ce22054501048398dbf80d3e5b192f11bc049509559a61e321bf0035b460292d97217030055d54822b8c8ea29637a374b4fb0c1a90ddd237aee6e328439b0732851cdf533bdeecaaac5052fbfab9b7208ac286ec42fcdbbaccf56f58ad61bde82e6b084d2db944af4556f85e8357d6e215dd0556e75ced04d2544b27a0f1ed65b423147b89b56d5b450d3b244adcef4500028fd7fc4f00012aab0294c2a4537ab3370d58384016db363182a4c826a12b6e267d4935ef95ad6196fdb1f16026be4331137cd28459a584ac35ecb21bb2e5e9f091b25800ddd4b450c14f707edd16f473b371a76f448156f7a07ecb9ac6db6fb
  have e1:ae ad 7 8 9 512 c1 as=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0xc056288606930980a24d2290cac385acd2613014ca24d219588a409e4d66933180a24d21958a645207227d359a4c0582893486662b14c8a49244f86b351a4c05828934867d33158a64528b226b35190c05828934867d3e198ac532292691359a8b8582890c749a3e9f0cc642b14c8a42244d66a2890c749a3e9f0cc642e158a645010ca
  let c2:ℕ:=0x44c3a701095a501b1e455dcb5e3c2c503c055879a3469040a3a425064f198b808498ece8e61e130d3927c7217030141e6a9504a8b3a1ce77d1a2b378b32be5040068b0690e3f444cdf6ea94439409985879aa4b3a1a6ce4992478b0e33c2ae27881ed62f8aca01dc4c3cc4cd56de9d7739cabfdb2eb40648b4e6565b91bdfb3f38c95501ccfdb786480a96c54ebd9868ef433099c84c2ebe97e1550ada6d4d004cbc0bc847911bd55a2eaef51ff341356c05410154d097a271737010e8e356bc31a68d4cb0db4fa78e3e3469bd7e17eda9fa2bb413e45b2d58e90eb8cf1540f01565bad58291013714bb42360b1ae2556ee8691e4393cc84a53c133e24e1d25044ccf326d1cc28e10e4c03c1edfb21a341231ab2ec48f0dcde2dfb8966cabe946182b33c00d746923391e6ad3732a2c15b6a512bd9ecf1304ac7967bd064b6607b1a155f995a4ff094dcc01002aaf4104ac8851e00af53d241e49331a000f2fac99901d54c00893aa4c97ec052e1e6d58f3dd578eacc962cfa3d5cc00f3156d9869244c006812b4c1a0002384b3035858f3dd4053c2eaf40012c8795fb01751986552d3cc243055be26d0c98ec552d34c094053c2e1a2d300094052e0412215a0d4c69b4513003c32aa5a54c555c6c00f7521479508f3ea386ef1cb55b1a5419a7569405b13614c8f13034c69121a694055638f6e4719000954a7f19b553d556ba3cea90e02468c1e559bac0028136569739a034e4b21703014ac645c5474023ae4cb86388383dec86e5309b4151fb2e6c9da1630b9443fcb2f7cc02cab398dcee59604c022be2c4d592beead1cef5533b946edf5ce9f478ef5be64664590a4d13ece54041b44c2f903713e6ee6c096
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 7 0xc056288606930980a651269148656202d26630980a24d2290cac53204d261301449c4d2491486662b14c91b4984c051269148632180b4cc56299246c515a4c2512690c7c3016998b056299246c3220ed26128934863016998b056299247c36190e8
  let c3:ℕ:=0x463d7b081852accaf5f102db2149b4e86f191350955c970688db67b08b98469164f490f8c26f39d04f6ca1dfe721597e2ae86499a5baed54f5550002ac72739a24858c288eedce495fe5f85592720b339e8560fd323d5ae187b8e638bcd6cbad858c3024baf438d5500021a6e15654b4c8f49b61632b11bf879566a086d9ed94d81f1b0f89d5ac956537e1550d217f9c87c4024aa592e9167b2c723fe45069166655b2509bd77b2caed9aba5ef4c8f6377002a2c16febb4581ed8df9b072f3176ff9baa236622b2d71dfa625afb4c309372dc52241c87e905d985b553de855540083dcbddb40ab69965b44af47924b0d3681430905b058906b20088d133904f16be995a1306800f5d75306920cb4902fa5b219918ddfa0a7e86c05fece9a960932e8dce6418ebe27dbaa5497477d3a77d3f52160c0ee193391c943900df609a9982d1657448f21155f848c25310e564225c54747137b5a1f1c9b4c6233d5ed794581df91cefb4baccbef1cc6ba1762eb96424c91083561e48026f5a2df855143747b284f71005bedc069d134c56aec21bfb6f48546745f162356eceb365bbfb81b1459b6ddfb9611d8509ba432851cd30df985bab72b9246888cc91a0b5d4c3747b2a99042c11545c74c8796c79054357a6940510ff00054791bbe6573d01bb1fbce4158a5cec036d7030ac75721e5bb5305435b53002e7757752d0944891c0c2b0856a8cb946ec2812ad2a2cce6bd4f49079d746a652b3be2cb5b602c2a35b1e6b7300999d540a6124a9a51a6a4e49ee34f6f1560a1e4b3a1ce77d1a2b3725b25b5d4c2a725f6c4b3c9aea96ca5ef506413d56f68e99c95d35e3064d0f0b80999baf3ad18ece115579411a2307386a5d5559
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x622b44ce06c7a0d7ead61559110120ad7b77a8a13243f1e5e244850c89376ddfba25735923c8fdc0115589ba38dd20105c54749b72218093b5b96df046ec586826f68f15e643ec6ea960d786bebff2d375dfbb8556ece4bec2ad8392dc214caa6592baeb316f14a560b81b1448ad8850d0d78677c6157ca2cd16f428c091cfaccbec95c7363cf6f490ff1d63cf4c8fec67b7e438f43bf36af583f9138a7c51e1f5323de19ee75cf5680bff2d9f07302f145d46db77eef0b2c72b347cd2230733d6aa08e6f2167bd107e1326c7d6f47aa1ee3b34dd7155f9b806e2100f5925e19c9aed55cb76ac983867eaaf059030a17e33bd237a867eee8c395aa69731252db9afcced1f4bd865c5f5107ca50351bb573a6469a8e51e106c45c54749b428e6f217150ed5b6ace9cff2f123de75ce29e16e54fd6c16c4cf02e16e54fd6d2cee71e3edf12dc1bf2ce3edc15a848ec1a79a642509b99b18426f0cf2d7a9448f2376117ce6adfef6da65ea53101bf013c110540db5f3db4a2bfca50353945d2243510fe6a1e34cffb6ce4a8037d1232bb4b3e08e48d16d443bf94e4c080250e5254d924cfe599852c3c3b3b6df5306888cca44c78c38da8f2038955270cdc16bb043c14a8e6e1170f98e44f79c17195830977dc3363bace2a645d254252a02fc6a049fbf884ae3c42d255b51671b5e371bd954992ba16926afc7092fe5c186c8531c21ab28b1692fe41139300c197fde43cdd0b7ccbe20d7eb8c1fa40fe1f4ef55c641bf41096da24859f8a2cc868e0dbd5b099041139377e81a53108bbd70d5d586f525fb01286181cead1d70ef9cc26de1c81a560cf3f9161e7201cc46d7a7130fa546c8ac68a8b1f93000b1853c4c1a2233249b4682f668b86155790d55644df4ed835dfcd85322b49bf676
  have e4:ae ad 7 8 9 512 c4 s3=ar:=by decide +kernel
  have h4:P ar:=aa P af e4 h3
  exact h4
def aq:List ab:=
  ac ag 7 0x180ac51270807435180ac51270a16a32180b856289d0a64e186d46630170ac51269d0c853270e46630172b85aab144992d3a5d0c85fa99389a49d98c05cae16aa231180b4e9743217ea64e269329433180b95c2d544602d3a5d0c85fa99389a4c98909
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dl (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ar):P aq:=by
  let s1:List ab:=ac ag 6 0xc056289384035180ac51270816130160ac5135138513b9d0d6602b144d458270f8623a1acd2602b144ee6a2c1387c3161ee8602b14492431fddcd4692c15e9c4d1f108
  let c1:ℕ:=0x26929b1470288d7c700cd2ef3db16907f28d087ad177f66c917668e15153d00c907ad74c0894fc8da0c94fc8f2dd0bd644b6c379880f26e29a841f1326b1618343ebeaf7685915645270da180a4414e8eee70db60479951d17141df907144b42363334216931c4ed0b7b57d13403e45c903338331c551c54a6fac7061c57f5b0340b5c2f52f910db4a838a545c5239cfd64aefac80e393c68cf2e45fd5099c1f3ea761fd4093b2b2d8575a5ab2e0d65ea98b162913685bc5e7662c5c450dc8565b83e68e4679cf81310ec950d59526fd51ab0f5ca41b931844e01ec556f35f4e297d2698cb51208c9143ee7e266c41e6f73cd5e9a136bf86b2f1ec70edaf358b691cd4a4df9627091d42d698e6c844edb17ab83163c3e2540c739b25b8372dc5992f31ea94fd916311ec3d5ee0cd4410c2839061ba96e6e46ca4d718472d17510c99977a315e16b31d78eb90549e64843dc64d75ae131b672dc59965b38107e3a3e0413f3148cab3a02834f3fd4415c7453bba1b5e0cfac21246579ea7d96645835193f35f4d7d26664dcf2559472e409aa544995f5d5630c906348134c0e5e84ed95514df101eb0db6e6bf3d8536d11863655d6e1884344d6d00abf9f01dcacacc96dbae1001a3cac32921630666e17239b040a588ebdecc82d6d949f83895c9b8f02c62ad3e11b6a63aca304ed1155f98d49b2b3763e1872b44667ef896d2119b959184db155fa0dfe23f722efad3153d5536d30df8a1b8324123f7644016e15579caf611f877c5542d8868303e683c13376215b91b20ddbeaf4acd5b1950a604203183e00625454fc2472f611239454f0be99011bec9beb3c732fb103a13c83574e94fbeb3b0601f6964751ac80246f62949181b9a77
  have e1:ae ad 7 8 9 512 c1 ar=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 10 0xc05628938403a1a8c0562893850b5180b056289d09c289acd4602b144e858270a36a30158a24d3a1acb04e148d46930158a274359609c4d14ac05fab144e86b349609c4d10cc0511b0c0e86b3497eb04e268876aa890e6c74359a4bf5827134602214487363a1acd5692fd609c4d18069
  let c2:ℕ:=0x174f18efef06c72b4e4d2d610e98e033b06d251f781fcb35421c6369343df935987111cd67cc9d66371b442fe06007155a4b71ebcee0442fb9f70e3eb4d5b348dbebaa050eee99c72b4e4d66454b5a834c55501619a83275d64e8eac96545c74ea98785b313bc37922165da16520f26bf2c85350f759651062b0dd45319850d4d61c79110c920419c494bcd44198b6e41779bf5004e1343363ae9ffd68edde2d28efefd4c3b90d2111c4b5b029535f149d3446d68ab6c9be41079950f5188e448e70748dc43e448e74d4dac32b5aaa5ba9015b3704d56ccc2e7d94bcd70871e436c4ba3385239d65889464091d4e4224f0871e44494c8470cd52e35a4bce15e43d3733bbbc8624c70f21c341ad694031c2e338072f385471864523121088116e63e419757103d70e6f2c08e8e5b2f81ed0e4c458d081213f60bc6b8e586fe17b5239b71343204ced4cc0524d798da7e172f55e14d43d421672f54780cfe95949946964018fcf343363781c3492396d64e95b07bc95311678fa460d3d13170c9565908a2416e0a9b29b6e30e4c6a1f4e63e8c944822b3ee4f92c3595424261996b35067ede2fdd563176d1341507d16c74150776d61d7b64b07bc2549743406bae21bbb5064b6d7b6e758651101c25459f25a95995c5010f65cdb1091092dad149945b71c4bdba9620e5ce303dc45cdb1b389ee8ea9491592db538c458789f945255ad14c2c8479123596a56648512482345cedb11c1d53c5cd0b73158743a8e2781d755cd3e26659937ad483c9ac2972644d1a215fe516c7941f585889e6825b1d6a55d9a32bd94d36139645beee2842c1116da2464576dabc6939167cfd52440829a5641a39b293aa6f40dc36be9216b31c0c97a41f7249b2e
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 4 0x180ac51270807435180ac51270a16a30160ac513a13851359a8c05628934e858270c3
  let c3:ℕ:=0x65cc380df31079af3c2cda55518960090c3916b9c0cb9f758b454f5eb80357098b61033cd3f47dccc1f08dd791598c80c5d4a6007318da4c212535ebc83354c6c80e703215cb519a4c211968ba9442ff733f529937e3c298d341c65809c4269503390be0f8beeb60342e7d894863d89bcb2be0fbe673f70efa01341fe1a4c33ade1b665a4e883acd199024426f0ad3a47a501becb4a67109b08c4d2c2311202196a870d59e38067155a04d07637e129f0424650ccf804337f46e3f3e38bcbaf42fc3e16906b983dc30ebc03a2431f342520cc13eb4db447615c3ad335490c65283f03230770b24305b2d60deb56cc9d1f3425c2e03158c67d1f3e9509195c2c40fc0dc8d0df9d02330eb834c942d65f598c8933beb4e9f9cc389658c898367024c01363b03492322409a939b93dba7fbcd0aff0c7202c3a2c63ad917d12d9f5cb554e825603c2640ccc1acc1e96a14a471cab92c32bb73134d50d09645e832bb73134d50d915bed41ded1cd6d2fac59fc3a8432fae018ba5591fcd58d196ab2dca01b113237ada407ae7056fbcfb1c8f543085f8c1ac65aacac131236529ac36db9ad0bdc131ca4b75552930bbe66b480b0b4d5b1560dc29145cf35ae5c88d7fcae2af9247e911d839f3895c8b5203c5b2ebcf672ed1b45b629fcd8b18d8db4b196a8f87039894bdc1562f61c16fb62c7ae51ce30b4651132bc13125d3d6d0311756ed055862848deb5259cb6db7f3b5479553eb6b185a4f3d9cb4a470319cca5b42f4491369406a0aa244ac8902e6105582cec0d072c23112253b44dbd8511224019cb3434dbb0d87e8d8c2cc7ac90ce8d07afa8d251c55465b4b22b77db5cb70cf203fa2431c305991546306d5ca7dccc1b5729116814e5291c1162512ec72313356173e814c639808dba42ff733f472e99fc0e81424fd8323d7
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x2320398b54e63f3efb41e77ad98184d50b9a01995ebdc79a0dfa07bdc4b0c0ced8c2d6cc8962583eb68d5a7e490da934093eb4ea023070c534973eb7697d73334f9870d082d990e569f932b584e1e0366774d76f9801123adddf46600cdce31b0e47ad22c76a30063d8fcf50b5a62787d75090c018c4739a00b8c45107ad78225a801b7631d48035a4834279539c81927602a591479065d5a260d005c8192760024d1930a9900b7af9b7cf18f65313806abd6c4317330548d4a4af7d8bb3415bdf3754381cd8da4c6cdaee5af0ad79a0bd42279765313e670af04eb4eb92c372ecb063bc6c35ad4222abf0c63636a023c8bae704d4ada520040c90f58d8c8b31815094e6a793df7d40df3e6ad389465cea25e465ce896b92c3b60bb445e12c3ae5c8998733437c168b71cc3c15c8b542a40f11b10ff673eb631aa0630a1276502f2039a8efe4df58c7910f6008dd6363342a33340bc80e64947cd35b4631e7610d515e7910a1460210ca1545eacd90865d84d8d28e316e30f2fd492490dc2cdcc86e1117323d75e4286572e45e2e934d0c0eb2d60dd6d04dccdbca1826ceacd54632713636aca0204861c4094010b04551719527584df94c5092833a164d3ad4d07cefebf4606d5533380247253a164ea7342dd6f9071444a470d536554912c3e83b473536e41c6a1febb85077c731c5132dca42aa3a055603e335173c026ea4fa25a4802343d34eb51ec4981b435892c39055634d11291cb81f35a3e96e07cd68d1d6abe644ab9c73cefebcb7290b99d362ba9197ade674d80194c9a20496401186c1a4c3281686563681361ccd39c62735c2673e41c5503d7b676ab8067336444916549d368364ae6a91c93d03235fcd46138b67323d71732d42812a1aad6
  have e4:ae ad 7 8 9 512 c4 s3=aq:=by decide +kernel
  have h4:P aq:=aa P af e4 h3
  exact h4
def ap:List ab:=
  ac ag 8 0x198c056289385030158a6512719850b7980ac5127198a628980b85628938de66298a39139980ac51271bccc5c298c47332180ac51271145a1f489bccc5c298609335190c056289385a1f4aa44de662e14c8a18081096430158a22d0fa913a9548a1ade6a33182b853265148818080d0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dk (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P aq):P ap:=by
  let s1:List ab:=ac ag 5 0xc05628938403c9d0d4602b1449c305d0de6a33180ac513c9387135198c05c2b144f26f270c38a33180ac514d1e4de5c270a5
  let c1:ℕ:=0xeb7ba9365fbb2c66aa8357cb443c176dce02335310ff5a105250eb8e8d49d3364775895f02c6e36db34a1c2bf683495175e54154de05b3f6e30e779b2d89693105b8c88cad0edb7db08511350b70a29e931d06ded0e4857537253a107c8a5d34324ee5ec9acdbc8a147518eaa2d0d4e209c97bb4d27510c0118426c3118eaab00b2835ba046a9649d7a3013f6534ea6dedf55b0e2291209a0a9a674b8e573a67d3d40af91813a96259f4f5ecaa3143101f4d32a604c0bbb7adc911666c055d236eee576b90a4b0eb99f758c0f91b0d355d2c33a625aa3ec1a338b203a49f4c0ca946da524f81b0154a9683eb65246ad75235bdbc92bcbe9651d632b12456a80ae90553a625b04e2a7f2b2e949b6aa411bc81b1b6258e57ea67d6669ac0ce98aa646446ed441bdd38d3a6b250b5a2880e9056e7d6ea6d3638a952429aa54a157d917f619ebc6fb72895c9088d2c4d2ab613a599e842d35f12c4d2aa8b59ecdf1345274d8e8340ad215f16cb11858b5262572234b118aab6c2d84a9fc9c445369f4a109b735c1e8fa0f1a6eed3608d03932e6a991808fa225a9bf6703c69bb1a8119302d330e7d313726bb103c68c2a765cd15bdf656dd0bd5b6fb4154e7600055cb43461c79044c3d6dbeb71db075bfdb36e4ba338638d2ef4db6f2a0cc25886248d83309589ca3a80c2427555171d25900618d2c0899230f43cdca3dd66f90a2bfb2c71da4ea0025368f699ce79865ec39242cc8933be0b091439868c6a1c535f4e6107c9483ff8c70d25360f759681ec70c66d1dbf75c1b00ba427d26ae4933483421480e65b4bd7438b5d471194dac0a54254197e9e74e038a8b5274d2011b5b0398eece623922b734343224f2e8da2470e01f5
  have e1:ae ad 7 8 9 512 c1 aq=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0x30158a24e100f27435180b856289bc9c389e4e86130158a26f2e13861c31f0f2602b144de612e13862451e4c056288c9347c37984b84e18d147937dacc05628915347c37984b84e218c884451e4c05628a68f86fb7984b95c2753886320f4ac
  let c2:ℕ:=0x9e17b0bb47650c4cf31e663a90bd7ee3997643835a2eceb55d544355f69105b876683998b6bd627f15e5a4d1dde45d57b6e62d02144390553798db8d6af214173979693043440c7e6b9722c310721ac59cd890c4e60d42ca120d6e84d04607d0c0ac092062cc65693ad326ef86304114fc374d0442902bb671799d16d15481deb813f43b03634d8d99b03f935d722dc8b8fec919137ea32c7b015f8498cdb61294b14204225700536e74c7b6144524ce2fdce68557738c764cdfbdc881b06223d7d9372f73dddf8c494c7304e4d4e54b36294812c508b53a6dd89690b1c75084dac02ba4b7156d1eccb1ad5d2c813a625b0156eb7ae2572a4283367242d3625724ed841199c774d134b14937231730e57966b7e3593e7b323c8b4932e2fee3936903cdfbdf8d5d9acbb023c5b0e4d8b142063d877aea9d0fec81813f4372894fef7d363784390d461373883cd7e4c18d60e10cd8a860c52c611266a8d8a52c508108bf358a99ef43db70dfc7d0c1ae94f7cf9abcfa35366ecd1eb11cfdd3e8816e2cd81bae67d76433ad446fb0c97b82c338eb5391d6fb8e83b13b057d0e255b66bc2b4f04e3edce22ced33578ff536b904f0894bd9a442ff735d53a75063b8833815bee92815934f3ce5464d535aadece81664e136b35b700ad156eb56f67b809535092c5e8fb88d7d5d5d09286a806f5a2cd78bdb4fbbd34a12061ac06f3b48ccec4af3d536d16d1042990f99da59ccd4d796aabb239d2eb5f435b4bd74813204352e42934a87b6283804e46e1b10da4fe9965f559678c5fa77ae48ea8e8c5fa5796f471a4c75ac9649d8618923deb88104f4c39311f47a0920cc946025a107cae1c3a0db5895023f029470958971bf66cb8b76db35aec5d584778778d4ddb799767c1d344d9c4a500022e435
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 5 0x180ac5127080793a1a8c8602e158a26f2993881bc9d0d46630170ac51269bcc853271247435180b856289348a3137998c853271257435180b856289348a6f33190a64e18906
  let c3:ℕ:=0x8c14b7e2040178455114d0ec340c52c0ede270cf4cc51e48346820e689901cde8c38cddbc7d3ab07b489663013a9b093a6b348d8e631007c1cca26456cb349233a00604e0d8c4e02deb083b5b4d361b101f3a8131e5e4e01c35a96387ff132631004d0eaafb0c3204c18fd0d42d79734017b42999683b2a006d765d7d12063eef66aac407e04cf599718b6d96ce27228f1848d0fe8cfda963179484464134711e3a8a2449d909fe45caa2e6b5245da2a98f4cd0a6c391e3aa4ae56a8ae28115d2554d0faa99134e2cefedb8d494da4235f10588e3933b3af68942990f9974bbeb52a43686a9bf60aad698e9311e0246529a36ad4b91d56a5920555ad5cd2f5784ad3eed1528619d2fd990d6bb02aaa3951d9409e8eb68319d2fb9e17c23d6954df659809c655bb94df644da07f650ee1bae184112b5d97e956a72f40ce8f58898363b4ab564680f103bf670cc2922584c343c780efda18f1c6f65d2dd9f325b37d9ced955d12643d2167b1a1d2fd9e8cb0fd845a2a0d282649f47d3a7b4298c34204093ab1c8a0d6a3efa2e1eddea18b68fdce17162443fd4d5ae83e30236c38bb4cb26b36107256c420cb962379c4d803ad004d0ea6d796db97b3832c7c8da3836d1dbecd0eb894314ca128b435002a8a67d0e9c4b9900842d49bef99095899c34300eb66888dc29ba0da684500a2537ad2e68002e0da6ae044c9039a264d2b8e67a070da6b2b5b25a6cc125556cbea70558e1eda0c69f5c838b9b0f1d8a4898c409a55a57718758c40a30493ab0b9c9502ce8fecb10d66908cda691d3839423406ef4d71a253819384e800aaecd1412df4a9c9e10e620d18ea6cb835ba660832e77215dd4d6f799d344cdb8f79fc7a331
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x1b6c552b2a350b830c6163a235651a1ea546cda961ae289e0e959020e0234cb2940ed59a932a84b1d4883da6eaed4d5a00f07aae85c45ae0c2fee370403f3dedc6c000d0a39135933fb9d4e32cc3008c5c531ab537f4f218467194364feda1453535c0d413431d67a71eac8620dc2bcd5037f4f02e38c00fa88cfc1a0736301d70534ba88c20daedd63cdaecd4dcd1206705e6d40456a3c8bd4fd8f63cf02c6acc096fc148943771255c6784baebd00424fa8099d00315379b163c6af4aae2ed681d2d3302e00424c08998e34e35437dbaf7aa7a55dd5717e64d50f091d6fe2400f515a29616e3d484fb2bb043d4bab3993f79d72ddf8de74fba75e9174513e9f02e799bbebb05af7099e02036acfa9c43d451769d23b6237db133ae2431d458d0cf00d40f8a9d463fd3cbbe46fa2dd41b51ba1708468c45ae6b538d9bbfdef75ae3e338f7b702fe53737338dbe6740d3239ea77a8d4e50ed55a06bd6fa2147554b68418dbc8e1e15d6e451d446f5d0e3a74fec58e50d546b009e3a6c43518d0d6c79973a0041b702a67bef33da7c8a4c7914f00b6830641bbf580f88f2f98edeff4d06dc5784814028c0e3a05f4c4c38cb9388312c457dbb345d46b9e0863dc4b505a06b283745ad597371858f13211aecdcccd346b2807cc5046b6b734d6a7a1d05bd646603be39413306c4c5bbd56a7b5960dca20d28c96e9d4e2efefa66046a2264c432db8bb3f639735d9653c4408f1a084b7d3d656cdbcbd10f320502cb936f297b60b8ceb481128b4355c54742f31c35f394f2e460b1ce836d6204c5756a4c41a427dd62888f81310e0f4f9594cedb1e4b90dd5e19c512a9190bc9a1364c48101489b8d07693e68a38c996401687c8daa53f63903b3a317bcea5663ac34838c401813c94c59147d093a9b46
  have e4:ae ad 7 8 9 512 c4 s3=ap:=by decide +kernel
  have h4:P ap:=aa P af e4 h3
  exact h4
def ao:List ab:=
  ac ag 9 0x198c056289385030158a6512719850ba1bcc05628938cc53184de602b1449c443a198a630df4e66f30980ac51271d0cc532210487399bcc2602b1449c363e9d0cc642991093439ccde6a30980ac51159f4e8663214c883624f0e73379a8c2602fd44fa7433190a6441b0ac84439f0e66f35184c0513e9d0cc642fd4c883615909
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dc (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ap):P ao:=by
  let s1:List ab:=ac ag 7 0x6630158a24e140c056299449c66142de602b1449c66298a2602e160ac51271bccc53186c05c2b144646f33160a629186c05c2b14aa236379a4cc5829932642d1d0c05c2b14aa236379a4cc61ac14c9932168c9
  let c1:ℕ:=0x5d2837463d8197111720f25afb25379b2ab906c5568168ebd96b1a86ed521719a058c111217861d8f85955cea64f48517b1ebd645f632521c136bb4adb1225b76183e17b38b420b129350bf8809af68e439cc2c91c31b21c191719574b1cc901e7053cf19376199566349ba75d8511bdbc19ca00e12b3130665228cd4e413cf89e9153612aede0f2244d7a18e97a0d5a53688f1150a64bbbb325374b12783c8265bac52453ae05da114da0584e455547b4a92de50ea55e124bb61309551915d2c18ed35a3833b2b008d32f7120a0c606710f94f3c17dbd53670d05a59d758bb3971c163ec0538353e0771003818bc401706eecd24f1862d713811b3acc311b3b3456183ea5c618b76b8cb13c040538c6a29d69dac55419c43e5404536ce1658705383137070312063ec6163075828b41696f8e786ccd86d606c9ece2650b586dc6163ce8c30314024858c259564e28d0e365c6e6c62fa980e8b08db6dd59e546a5d45a5ab584d94153419294953a59ef08ca53a428cfc1476b31400a80dc93905736967ec0d76328342593087a91af416940d846342ac1d36fc420867a517269dcb375741697f4f791ab609fb8c06b9b16de624f80f8918d3960c4be35008610d983590958db181f1a214300c9038755c9cc07444c4ba9e338fd51d63dbf41284311c9d9f56169421034a4cfa3cc5003cc1130744970cdbf2710c364a52763146d20f5a7b38e12ea4cf91d54d3e7419f4a5a2b2227220f9fbba172967d03b366def092897726710ccb351b0e39ba931d5f6e12909d69c89d3a0f378e9fbb53e9ca58f56950ca25dc93fbbf60d7dca71876a18345a713051bfa142e02687fccd4ee329b57da81d93a1b3c6680bac19a130366d58f390
  have e1:ae ad 7 8 9 512 c1 ap=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 7 0xcc602b1449c28180ac5328938cc285bcc05628938cc53144c05c2c158a24e37998a630d80b856288f86c320d1bccc582991082b0170ac511f0c83e1a0a840de662c14c88360c147602fd70ac4d8f840de6632160a64ea20d869180a8eb
  let c2:ℕ:=0x8588fbce7ceb0e129d7057a1ac1283f571178861d7b107d165852e9d520d30d79c2bc216232f340c442834752457975e09b0c8f65404d01d5836dd5a51cea5f2c5522ca1184bc3d7b314d97ebb0cdf5e31ba4c72c4bcca109bc3bde0f36b868e3709bc3bc567cca0fda8488e86c3081abb88602c743db1dd5b519b47ffc46a47d28071e6c507231233b07127751f54afe52066b47592db5b3494d3dd44e35ed39585654231eb4c2650c50c3bcc8ce9e75c7d0f3d45b1a731d0fbb3b8ba894bc8a08e31168ae71de9382cdd53dc64e6cf9a2479be7e9cce6e16d3116909f1f638ef19d5bacf4c5a2bf85351116e2e16c5d304400b87552d1cff8e6aca01c9ae986902f754bb1e1d4c0cd182c5064052ec7885d4565954935179b9b360189565d1614300033db5db7db4c41b2ac753a5ac81d6f12d769bfc72698f6c6a5d88458c1b252f52d8c5c30f40e7d013e00c7c385cf8f30367559308638d9d0343a945c02bacaee4d1d4f4e59fe1abb6a119bc3d169643d43494c0d466f4c7f03010d8c5f3160160aaeb977a50f712bd8c5dc5308747d1e7b4b340cd9b34aec52d5ebe7ccb21862bcba3d5ebe62ff15184c6e7cc04f690c5a3a003725403d436b1463706c50435633848b0365b85b44874c05d6b51965321aa02ce06236eb035a2d385427fcd18e5db35b54f436c531da0c8dcdfe597234cfd969205e8e157db0cd88cda8059200c3283367d9cdfe6f3fea6c585a030cdb10b90b69b4e0628f1859cd6830ee733853748052f1891428944cf8c0f1890c8d4c68b0aae4101b1554f718a29f5eed0e131ca53d8eb5485a650c85959b6948681624a6e064165f6a0c60f6896c47ff6c6d5504150d6d4c3bc94e4002e2910858e327941d19153b3a624508f44a814bb585c4c71fc76dc9a9e2b2a3676ed936d385
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x198c056289385030158a6512719850b7980ac5127198a628980b8582b1449c4437998a638d80b8582b1449c451b1bccc5322104602e16ab056289268a18481bcd26629932883609d29
  let c3:ℕ:=0x2bb27430c6cdfa49115fd4cbbe3707f66413905850a75a04219e35a0ab13848f9a2fceb76b36ba7519bb4a01eeacd6cbe61b24220d310e1d4009de8428c5d7456ff54c02b35aee79b385b5b325982c7dd6f3de171ad33db8b8e6bbc04fd844f7e9d430df8084919fcc8784bd7e62d0f7f1998b9b8c3413b13f2ebb84615a6670e1c2bd66d6a1507b2e3f3823306383e77fbb13df5d94bb76bf2941169d37421a0678c6cdfb7d8f4b10845a768108678d6829788d994c16ae3d114217e02982354355003710f36b5aceb1b3ff3ca47db13cb615d68407bab3f2bb39d56cbe620ccbcf18a0fc8a17e86705a2e58d7bf5e07bec6ce3282e2e99b43278171e32e632f283785e5f6d33d76b16565c69c8bb15b83e7cf6d026cdaddd912362e235033db438994c1fb692c383159557574c660c354b2f3b8c448dbc43de26d714d19bdad40145f059b24acc1f8091942470e50e1a14c37e8a3b4383f4a13f45ec26cdaddd915bda7c8f2d0d8c42a2670e13818ff3c10c20dfd6620c6aea4c90a8492ce847dd05ace30c7d214e220cb132cc9315614cb2ca34e3e8e6398e60281ec557e76b12d76f4e7b5d2abe14e1d74c8c19149e2abd7485df5fb5d402bb7983cc60a17b8c3a5ef213f3d3c538767a20cf0e930099892e515636c9299581f166b70db98155fb1a6544af28b7343003ae4c31c3ea24b9878424e717e4c6a2db17078659b27859649e1ba46464088530a2480c47ebb3d327424e517b10dd27531ddc1b1b1f746fd5ae6f58f578b0aedc4de05db17b2530167588089156d8cb19e780f65d146811568837c24c46c0ec889c38259f546da1e039506d436c995a5651557bc12c22455b632c7019e0f581e039146830fca2d66991e91b28b595850831e594653cdac79138ef693a7870af
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x3d079155f84a75da479de5b5d4b676414e422ff9905b53e370300cc64c3a9692df81c65995ea4b70eb80df408db55a4557ed64aa0008c5945a6fdeca25c8d3c42d30c214a25025d60df6027830e0cdf844c56f1890ef9f9aecb6f0a021ac92402dc230980ad6c4e93067e1ad197591a4c80725b02d7030c6146637549386731a284c1eba17e7bf9342b08b185f9a2f5a7a4e07d4e452035567422f4ec2d6c2470e249ee4ae8c35b184d4896aebd456cbdc4ca01e7a55003063db50989f378f14e80ec883cd901360312cf30b89347303b9c31f47a6af1ac2ffc52c02cd174c5a8b4c50d16595e0f419e92ba30223a1bd44c5b13c3ab6ce9bf9741da419213f66321876c3d3c23364e6c1888e30787d483467e96d353b9e3a0421e16d2b6c30e66dd8c68e45293674c08ce68bce2c7d1e11468e9dd6399b437fb13848fc5bb356176b47bf676ed9366161ea743710f5a36b1ab0c3fb3504bbdfbc4b5db860fcb4fae451f78d1a30eb854a0dd023a35853f701473203116458c663984640945e508f5e6c54c92e6080d1cce196dcacac78cfdc051312715ea95cd2e370666ed030eb6c54f16e391f94e752668ec45c2430ed24ed80f16e753238c4645054e55bd5c136b9171252152f5f97307b0638de73e662ce8e754e00328b747bf74398dfb13b6b114a51fa938e673e123ffcf0998df74376bcb6f5c93675e0783ade91a3d625b3817b1b3adb0230c338a4275a6c46b8bbc4505a380a315c1fec0ffab117b20ebec2999f84a75cc90ea1e96771ce3a93722c3ae546cba6586ba6bc4b944e1fa5cc6cd85903dc50848c016e20dfa65703df6e81fa55a1ab9e96409623d80f09569c4dace8d80d40e62a1c894c4f0b7f6fd2f31b3db350389b36b588f9d620f3ac7d29389ba7758b859fae85e7172115682a4dfe209e4bbb13b9c75a98
  have e4:ae ad 7 8 9 512 c4 s3=ao:=by decide +kernel
  have h4:P ao:=aa P af e4 h3
  exact h4
def av:List ab:=
  ac ag 8 0xcc602b1449c28180ac5328938cc285d0de6a30158a24e3314c713e1d0de6930158a24e229a8cc53246fa7c3b9d0de602b1449c45351a4cc53288fa7c3a1bcc0562893899451b0c0ee6a34998a62d30d057dbe9f0f17439dcade602b1449c451b24eee6fb51a4cc53264b4f4c15f8fb7d3e1cee56f30158a24e228d92786bc5dcdf6a34998a64c969cb
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem du (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ao):P av:=by
  let s1:List ab:=ac ag 8 0x6630158a24e140c056299449c66142e86f35180ac5127198a6389f0e86f30158a24e35198a638dd0de602e158a24e3e1a8cc531c8e86f34980ac513e1a8cc5c298c5873a1bcc0513e1a8d2662e14c5337d45589d48a1d0c7c351a4cc5c2984b
  let c1:ℕ:=0x8d32364ba18ce116ad9adf78f62de4e81383a38e4c9bd9cefa5d32320846839e703360cbb987840a66b205ab4e78f3ce0fa8a51da1726642ba8c8d92ba47482cd9511d3586512e4f36b586ba108d19bb8be3cf943684db44dd8e08cf15ab985ad14c2d604123060be03490693102e6ce135d047998124b0c5725b3d59149d2a3e61d661434bf46c434aa284d80988a31d74058b27b92dfb7c35021b783cc26491c90b6430b5b312807f9422dc9d4bd47a5c02d1430fa4d131f94c598f6330bf53b0b724e1317e514733e5be4f4c51194f478837c927b315ae3a9cf4c5198cd3c44c22c4924f96f93d350148a3db19422d3d3149049bc6a2cd2e627b31c2bc211466a8402027aa1d5c8d0087ab327b5a4892402d9406c28a43714e5cf1019c02d1430826d3f3b3ec94798a40060b71856e28d0f918fe5384c570c9628902d2db06c6922a02ba82d688b2a76458dd576458d953a19400e9297d4cc229419fb0648486cd6ca8a57ab8a9e00075810809d92a213f116b945236416ad3948e7a09e360630c2d63a7668058dc002015067ec189d543d45a4cff35b20cf86c23b87c10e3003a2a3c608c2d36c470525b314ee6f105130339719580f98350a28085030127019af7590238a34c51275912b383c6a5c924d6778c28940cea95fa123cfdcf5aedcdce427ab98e8719951e71b003c2c1138460be2412769314557e0c3427abd644a0249f10749ef899224cc144c009c9900b4c538b36a57e98df5aef157ed6600a80969987eab3ca5f98d330b7e986b48d3012c2d6e353d194db41124b0c5806d62978c96ed674a08024c1ed102d7030d6545194956d7392c317417e2a000c307b725b1614f4a2de1d124c5
  have e1:ae ad 7 8 9 512 c1 ao=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 13 0x6630158a24e140c056299449c66142e86f35180ac5127198a6389f0e86f30158a24e229a8cc53207207c3a1bcc05628938d46629914823e1dce86f35980ac5127240d4662991492c89f0e86f35980ac5127240ee6a3314c8a499f0de602e160ac5127245207735198a64520ef16f30170ac5148a40ee6a33160a645190de642e158a291481e2ee6a33160a645152de5c2b0f922903c5dcd46632160a645114de5c2b13522903c5dcd46632160a6451f08b5648a40f177351a6cc642c14c9a451f02d
  let c2:ℕ:=0x27939180976eb28ee611532d3cc241d3e4558e9b151b4240c9a0741218a3a0c6189eb20421512614edd504b44fa3899a215578c4c19cec60647a4808e13a51406d034d7beed4bbd459c797ab524555e8e6604ebce17598434f78fccecf1832caacc9b76fdd6408f8d3913b6df10f5a198157d17b59c6b6f41e7d4eb97e37481325f08f16f017e24ba2f7bab3ba07cf7fcc46c5563775698614e3014e479fea9047d58608c7d8655cd4a7c7d2eb38ea323b339d6edae579f9cab9bab38c053892dad442e200cb942568edc3f9b6cf5f5168efa4dc241374e1fbea3885907f975bb67e199f0f37403898575407e4c6f382abaf6b94e3e53707f381753949b22880b5e75b9440c60e204e527f0bcf792abd63199f0f3738289857508b1432b145a1981e650e6358557e5c4e384ed1d0c7bf51532371120565c11ebd4b140e26d640f8dd13985ad140c0207be132c6c6c8da437e84000b4284665c8d9283ab3b9b0e68711c334c32c428327dae56ae10ddfae8ae56ad1aca51e104adf111456528a79cba972947de384f63235213c72ef19cc3bc86d9c53c4511480b5eba137094ece9bd5411ab7894bf7a9d56b3505c312eec0d5d556c9dfd7ee305159c6907f97c689785c8aaf781927409003dc89857508b1d64834c3d3e31432b25bbf5a8e4139bc8b62d3af4aaca53a612e714802a2214b8dd2039bb640256d8532083f31308795d422e6128b63fb584f8df10f4ddb6c4c240bc3ae90710ddb621639acc6ae61bf55cc1d5fb50611230778ff5fb9e07628b1604256718aed04e7d564843d8a2c54a7d212b43a1bbe6cf52fee61486cec99077a95a51a47890c972876336b5d4325c21ae3a30a98416e054049ede9ba2ef530d392a46517c43d1454436f7137bb0b97b
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 9 0x33180ac51270a0602b14ca24e330a174379a8c05628938cc531c4f87437980ac5127114d46629903914823f0c60289392a8235198a6451cd229043618c051272551f8235198a6451cf489148218c051272551f86c11a8cc53228e89148170b051272912a8fc3608d466299143032a45207d2c145489547e1b046a33170a6450c0ab
  let c3:ℕ:=0x3131d3d7be9b6c45011e1280f9b355bac643ccccaeb3941e1db330f582c0fd4255f7b98691762eb386964886c0a553c3403db563b2945019945aee0ca6e393c1940293f3c37eb13af72422d759854255f7b80b5013af923db3e3516714edb7c5faf39c97ebce6cb331b5b16827b08b6c64809eae4ad4c9e6146372649a1f166ba1931e6d2e2e659a422c72c6d99434f180d186d7e1450255b7a6419d1f3755b9b35734850167556de6d62c7c7e93ffa53803661f8280fc67846d997fce123ec13c5ec72c36e91c4ffa33ea8e3035e9ed3023e332b6835db70e249ee659a682fd02280f71bf8986c0e65b035e78648094255f7b500369117b6b436cf8d0132bba44e249edc1986d163684d6d19b3d08a4420479193593496ad8a72ac6afa9101063a964d78b149599ea154b1786b341301698ead35b0a46c451d1931535731ab565f925e23f3c447914975992101487cefe998975051e5ace3dbd5804e7cfb8d585935b0ebc6f551b965592bbc05fa61e07830dd9adc94d66efdc5b9ec05e311bf6190632e18a631ab013853ab6118ab0b1578f4e427d41e25d1e4898a631abacbcf3bd671853ab61104a63ab478e52ea59c614c6ae3179190c44edb187b579e50330f954f7bfd8e5550b0bf44fb79b7a50192ba02b2216f4e79d5b46a3f56d3be50463fd3b5bcc21565f4a3b0db484697cf0e899b390249861dd098813303a83e0db243de7860fd0b6436d21245e46b493c65e46be240020dbbab3b113a3b48740c96c763036d37552efbd85b52b9f3f162bfa608178387321b40ba028d3f9504c9086e112bb9e75738121d0c8a9efa67a2804e0892e61b4d4ee6124906236eb9e76b167b62ec0600acbe55003bbc509f6a014b15461d944f91295e062c081e21539866cec54874332c52467aca28907af1
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x11efe7a6cec84c5d76d40fad38d4a9d47fde9c5b46b954a4d38d7538b163743817501b32155738859d4846cfa3b88540c8da986476d38e619e88716e781b0986643319dde3381690e2c223be2675f1084a4c7d50de3168746dc23e46b3f3743e238e3cf3db4e480901858c6d680f64058d018a4eba1ec8d4c64291d454ad52fa83acbf35948022450903ea8062667901565639024163681b6fdc465d18342475b59b35552eecd4ac8ce12635948022a32abcca09b352b4842ae36e1ec9102895c958b8f8990a2d5d8c0db4e417861a02abe14933baa8ecaaf1ae9a26548848f1e786b341318afeeb287dbaee01e08751704fdf2328bea1779d9c4752e8441852c78e2c26fbd15470e614ec9db7701a9579190a624de7ec6fa9e0c2ef50e571e483e8204b17e49df57bd9eae1d4d8591c39813173def503e27e3854911ad42426002d1908083a0cfe213e958c5b33a9b0933b65483a016786b3413015e2e17c583aafd8c8441958ee19e1660b16d8c323fd578274b12b440fa2018a164994202040c4498434e4901945f10f5fae6992e2558fd180f0e918478ff3f3f41b651407113e7fe25e6d21f6bc44caecccc992b954588019a591b26bc4480a06ad758859d204e7256a5b1c4320a8063491b060c0174191b483f36c413c2640f501b52e183cd230f31c2521f0d1b3ff2194432434e40d9d5d661d41608b886c9ad1465116725b02ac5a1d1b708535b12c743fa59fb675b5985b034cecf856867a77abf4bf47daecf7c3a46fd1f6bb3c0d985c0bde3ff76c5d7a5100976d01945e6faa800d9a665c44f63deaca03d1b3c523eeec0d7a768c811ebe96c1784f98157414751009216c9fb980ab2c5f0c72e6cd1efd38e79d0e405d67454de9193c446d985e53b9975efa6deadd5
  have e4:ae ad 7 8 9 512 c4 s3=av:=by decide +kernel
  have h4:P av:=aa P af e4 h3
  exact h4
def au:List ab:=
  ac ag 8 0x198c056289385030160ac532893892662e0e2602c158a64e24d98b856a48c4602c158a64e22998b856a4d2462b0160ac5327598b856a4d248a299a4c05629998b856a7526924510ed6602b14c866933170ad4ea4d248a2a1acc05334998b856a7526924521869
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dt (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P av):P au:=by
  let s1:List ab:=ac ag 8 0xcc602b1449c28180ac5328938cc285d0de6a30158a24e3314c71439f4f874399bcd2602e158a24e229a8cc5334732873e9d0de6930170ac5127114e66a3314cc243a08fa77379a4c05c28915327e399a8cc5324947873e9a4a2451f264fc77399a8cc53295245a231970e7d349448a993f1dce66a3314ca5491f0ea5a230c0ae
  let c1:ℕ:=0xc825b4616b524a102f9d6df1b24aedbf11091b4e6516332650cad9a83193e6d394c8303681e365789dd64b5376daf153be00e4c7211864e534ef88b77cb8fc64bd94c54e30f52e8f7c79b59d48cd652c47dfd49db7638810c8f0db1eb686c85ebad6585782eb61e1d5e120b67840c456539b98b1511b0d1c89d19398484832d72118280b0a41fe446f8381de5e03c32ed3fb298a71a730ce86dd8814964b515fac5975986e9b1c101c60d364b76214a3e8cae656870603e272e31d5c85addae7c1477253748359907f915578b8e413c557e7111d281cb1e4583d6d5c12f3835f6b5794928f16ddc5385cf7c32550d0f4c8e6146fc826c2adbf2c8cac8dde36d42ae551535c35636ccc5ad16c20c206fac1f14801946de05872ebebde0fcdf0c79324a08228d6efdfd43946f2072c7916fefe54929b064d6de0911e4585cc796043660a6ebb127cc04e60291030a32241fa725b1e2d931f638745b23091b217984de1205264bf9b7492d7b214bbc4ebe512815392907ea488d725b30ae80850e6e406dc836503cad94916903defc820f2fe7cb805b3858c6d343e1631b47952b3569ad329ef6f783d590248280a20601694f20ee00c32b6c7c31ab1cbccb2ab066862af6c80290d0f4aadc99213afba400e204efe576c8af80eeeeba4194c4413ae41991708ceace019a747990538ddfa048ea7a0518d02ecd46b503331d2f88630d5ed6541518eeacad6cfb10caaf1902d6587306cc9e766d3a8327899e766d3a827bcc7a6e976c6d6040b414e0d653231938430676183ed4516b9b01a0a96d409ede1ae50984cac5a71b63aebe4e2cc9173a6b4887b9667b59163be3702f20cf543ae866791adf8dad4ec28ba4d28a73b8b0abcdbd13
  have e1:ae ad 7 8 9 512 c1 av=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 4 0x198c056289385030160ac5328938cc30580ac53289388a662c0c2602994aa24e26998b04da28c4
  let c2:ℕ:=0x12aca902ba17f51e24544e9852ff591b413dd788f4941abc4d34e2cded381e36bf56aae59d671842c111171cd79cd15775413b54fac9143c6d1aaace1fd400052fb1a00659a05a1261ce98aaed0f89157c6d780eecbf36914a15803dea6aafe09ee594c6a544b2e681557913c6cc35920aed04ce9c068298f712bb1ab8cd372d713b9338c73114def56d50d40f2daeeae3566ca4e210dba7439192b996fbe7bca3c73b9346421f3a16831804c45780e96631025a0ee6452e29c168450e48c732e6ae674d0e185a62c7b9319580f92cec96e37bacbca319621976c9daa86a0eda72d3e601f300c83a6ea4519ab4651b00311e5ac9dd03f54450002baa10b04fee83c0425d64a902ba16a1014933a50cf86d18cdbcc676709450168e1b0a602f68fbbd433f64c0ddae899977d9b364bbd44967590266300e0765342771433737592cc77d96ea038341425605a0014431ee70031910a425697d9eeee602e3d70074f1094f9a614411694d1133e4492cd22e6ad84ea2ac60685ed54ed26c18d1b4d025590549949972548b5b7abb8319320cf651b4cb8c197917487c32a312b8a375b707092c55994204c03df0d4d38673300f954a53d9ec955eb65193237b571e069420063025a54ec1a5004f0ee99e0204ede163fbb3f3bdba6b022065bdea0fbb1c34fb14bb14818a2bb77e530ec4f143d8ccfccc6e6026d200830285d2850906d3996614ec19fa6026e512081380976c9082294edb4de120929952351986559075b4094acbafefe5496d399779bdb35b9490407eae496f594e53b173246ba60309096eb892fbd983272118099ac455d545149f95722c58ab076710f40454e66d4079a122ca52b0a241fa44fe641b4581b165bdb60ee5fab9198f
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 6 0x33180ac51270a0602c158a6512719860b0158a651271348a662c0e26930158a651271268a662c1349941180ac532893a9c451b1a4cc58269325a41a6ac056288d83090431a4cc65ac13a9a4ca1d00642d09cce
  let c3:ℕ:=0x24e21e3681d07819b3fdab1a323b72bb5114a60491237d64e6cfdd0d75dac0607617b312147fe961cfdac53c1677e0a0d7560476f8de46f147f144fe978d1db886074068fa523bc24e32dff2f7f181fe04fad8181430eb6cc6f8d1a37432b581adb0c3607b5c48f325f3a3b9d76a7439d7777fb5604313a3c2b6a131788536ca9e04b6bebb7da0e4d06ba8480c0dd9113340aeed6e380c42edfd644ba92fc82d72c2ee64bfd5b0f63b31172cdab6164e8140332aedfb05f5d4d5591f495c52fbfe34d55d6756430c4c975386a5e5545f1ee4c0c315d64d2a7b5f65b0eb6dc4ca3dca37c63bd25e95a9325fb252598b0a3716811daf0bbb6b04340bf6673dd66ef884ead7d9c3c42bb4c99d4ecc3ae155cb4f3bcb495fd01519bca37fd900fa5496d0bdfc2831adb2fbf644dd42336a1f3c9344671012a3303766677c937c87446f2f691123b04c030a843358a0e0ce9e8ca5e0510c6809538594e7838b911cf6f3796eb0156929b647294250ef798733c568df0f856a4463d4a3f7ee453df0e3a1c02d19974a37f8514470fbf7580d19bd10ddb02ced71becd413554f187599dd492143939b81f4eccf4c00ca37deddd99dc48f3d7c2ee80e9b97da7549663a7ac7c3bf6e04ecc04f18aedd29ba7244fb5013da4325cc6c285360a9ed4c0dd91126ea549306636cb7a3f6e3bb37d92236e865cb68b0bbefbd630a42ec86fc887c75f14e29945780dfbd7d0a4f2fc10bbdc3cb3663780bb82165a993dde13ceada0b8c192a50a387c31e04c43ba9e54e28004fd90a22b06320a1581ed6d9ca3935429348f58b598a46d7618d87fbe06c0e25b033cb8f4e92e0cb8a7ecdd2c3dd5308b146e75d72d084bb0a9c02d7f13b4de66faca919685f13beb4d33a59950496e4d1ba94a04044c042dcd4c3aab9c10b14bebd379910b046a008b35a1957842c11f134d38b37c460cd8840d04d630aad8
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x10ba5342a622fa1ed5158ed6a868bf1790aa4b60685ed4114fb8a84d8b1eb3037620e3566d754948ed392a7b5d0bf134d38b34035031db20281940298f05fc42673612aeed729a7f81538e7109208418348088b593a07b081099cfc18342a63102a84107cccd68bbb1f344bea5e00aaace2f1573512d7936d1342f8d675c4e10836013b548d6c81e8ab5149376d43e1457014289054986364f9d8ddfad87206d446c359c946052cd0d918452ce6f627cc9d0cb6c846028816b614c260526c79b9b644cd35b93e64bdfc7918c4cd35b16faea12890549344d9e64a902bb0d64a9c5461d3622cc0dd88f5d75184d9e249535593e37eb8184366913e76fe05b46456a1d6c08e4abd3762a8d0cc7de34e2ce134c68c7daa32b4c8e068c60fa38e2c68c7d4823ba84a0dda63ae71cdca1162df3daf40b935a117c6d8b7c455a20309318623e4d3e67d8455ed657b7111515afb5a7f3464846492d5c676a84331a36f496d50ee75ef56f416d22bd7dbbd5eddc68c96ce3dbb33d1ee3531e060019647dc83861496dbd3e2e3fbdbafbd5b1a384521cd455db18faa8e82f54825b38f6ec14a87f882a54c3116802ed2ae5af62a8ddb1b19f66f73cd34e9ac17c7b8d0c38e5932f7fa066ae673ffaf56d82eaad34ce2d10dc4e62e2cd1342c61c569876d38c61c55c58e1e5f494bdffe2c00cecc1ade5d684c3bd36aaf3dd34e800610a36f4616e4d38a48b1f4eb151870ed1549b1ad2d35e2387c26c7df570ef1548a7555c69c764d3aa39c48f6ec14fca8431abc9b6c65815267ccfd61b6ef68611419a00c4a25c1d52ef663c668045cb3165a82920374e6e21ea4e3dae1bf6514ef0ed1ea602e7d44bb49aeb61a802beeac538d69d2c8d89634c44c06cd0df4aa1ab63a9
  have e4:ae ad 7 8 9 512 c4 s3=au:=by decide +kernel
  have h4:P au:=aa P af e4 h3
  exact h4
def ax:List ab:=
  ac ag 10 0x34998c056289386035198c05628938d230598c0582b14ca24e269a8d240998c2602c158a24e269a8d253206cc602e158a24e26910606a34984a63624ac05628934883011da8d2612e14c6c39980ac51269108630351a4c25c298d84739e290e60289348830351a4c25c2990c6c239d10b7d28934608a435d0d46930970a6431b08e55c2d449a304521afa7cba1a8d2612e14c863611c8d
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem dr (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P au):P ax:=by
  let s1:List ab:=ac ag 5 0x6630158a24e140c0582b14ca24e248e8cc5c2690379399bcb056299449c4934998b84d1d1258f379a8b0562893892993c9a4cc5c268e883c79bcb056289248a993c9dcd469331709a3a168ea
  let c1:ℕ:=0x1450ccf7e4e9a21f30e300530e843723a7a9d84a9371fc8bd6384b34836a851c0bc9736297d82a40ac25fab844037c8746b5b3faf39e577ecda0e68ea160414f61c139054914661a33642ef46c3b650bb483ce9ede163c5c3b8528d94b7f4a13660deef149d0e284d983485fc339dc8ddbcaedcc4f22fe909e56635e52ccd9ee313fa66f6c762927652c29924d9a930a4d146c14fb8f9488340819696d8c78c8938c0a3569c69cd903bc14e171303760667f1acad98b9e634ce1a74fafeee6e62cb7fc667d23f968459e6d9a2451fe1ae1cc14d28e10cacfa10663dc4c96f01722dff443bb6117134e61cd459f016968922a1fab6322729a35c69cd903bfcc8a26713a313e157938063ca414c290343979620c165a8badccdd2039b60c14656eb8a32f5f98b767b50a40aed10cbd436e9f6e17872b8abc0b606e7c450c1e50468b137d0a3e11fcbd7f05a0428c32ca4e62c74e99a95d581bcbd03a81d32a7b5b2201dbe35329c56fd8ad98b23b4e3fa7946536bbe3ffb7cb6035d4ad0d386476c74ccd49481c54267032d28b8c12598b1db0a3a052554357b234738b2334ab200ebd603720a91d3b6bc047c0e36f7ed80f74e907c7ae663dc5b9a70cb90b1d3344cd06b05ba0428ec96052909b6b3888b81526d62fe7d3f642fe8f05844c6d52cb77c08c381fe8e706d0080567006d924a9604ba0a9da8567a9fa334432f40ad0cc7b17a190b1eb897a94a9a6113c473e85ea41ae88c8cc617c613f4d3465ae4dd63a46d60429c8c66d9491487606919a59cf31148760422e696730ab9d4d5d64ab8e2088bd365ac7cccde0552f90ee4d111811d43563e3496b2243da1501221a0074cd008ca91d3e8685454d0c0ed822acc3698e4abd43fd628e2ad0203b50ab14913fbb047a1be1eb9c16334245091ebc01d379174a2e337a1ed5251d348731ecbb25812e1f3
  have e1:ae ad 7 8 9 512 c1 au=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 8 0xd26630158a24e180d46630158a24e348c16630160ac51271a8d230998c056289389a43351a4b038df4cc60289389a6a349608631198a55127534997d351a4b053218c68a43998a55127534fa6a34960a64ca18e787295449d4d54228fa6a34960a64ca18e86c2d164ad
  let c2:ℕ:=0xe2503361ca40740341b62540e6ebe901d06ee32ad89714c1184f379f70b59ef37b4bb62506d40d1ee9eef913efb05f323e40eb8625c54645dcb443282ac5a5d9e3a0428cd585476cd54631b4f6c432b0939d852338541291cf2512dd883b974b0b43da8bf436ca8a9668c6b75e0333cecd99dc895fe6ec6d159d3681c09b0e22b2048e420629e05c712230d435ec7d7e375387709253b473330b04baf1f11674c4351e58648871b23fd3ec5f8d0dcec95ccc5bfdcab505870adcb65ceca44de6b838dabac12cc17cb41b624fcef937b1cb05fbe5894776ec5d104e7c9c4738fbc063fd723880ab1697580328813f9647fc9e20810ec6bacdae0208029c5ec5a91c6a11442e7b033d3342670a02328d10f42e70a8d10c31d830511da742e60d4cd22de070d0922c04e47346d69e033b4d5325fe8a8eddb4761694d4a8de0598408303763543b8580746da8fe9e1117c2a3f62a3ca535ce316520c1021cd6f9d637d30cdfb74614447ced14d46d6a164a8d21392e104ad8f80856cc0cdd4c28d21d0dab847bef771b847bef4e92ef4e1b9016bb46a19ae884d2dd8cd421b468885c0c147b0339a7c2e90ad01da3038845aed1f0ba2a326421923f604fbf6982ed133b817a9341ed1da7819c116dd78f44d4f4fdba8452257e1745781744af05b454b8885d0caebbbb4e3405c118e1b34304b7bf099cf1176246e38bc28e7571422ca893ab0c358fd38072a7c5766f37d1d36a378564d3a9bc5e567fe7172caa00a95e51af00c58d72d598359989eed16dc05cddb6ed67179374d96a8bb0e09b5e4800d5e673e86d30163c660685ed65cf715e5b0e2ecc4d415e68d2a62065ab095902481f333652eeac3814fba7d72b749d843075611e71454383361053aa446069aa3a132f74c38a94a384
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 10 0x6933180ac51270c06a33180ac51271a460b3180b05628938d469184cc602e158a24e2690cd4692c103662b1449a45219a8d25c2c0c46f33158a65126910863b351a4b858229256f33158a24d2210c7636351a4b858299149337998ac5126910863b1849f056a34970b053228d80e525bccc562893488431d89e3e95415a8d25c2c14c8a3f9b0c20e531bccc562890c7627caa0ad4692e160a6451fcd8611f038ed
  let c3:ℕ:=0x8362ac5b2b8ea7be7bd852f37bf41932c5e3c2dee19d8bb1518f31dd16b80ef41937817ae8cbe21b51338ec91af78ca17de4e3edf50c10ce916b2b62aebd03864ff12b679fdc2265194c87782e2f36bae46b6839542ac5a5d60f46c5e75cf4d18fb16b48dba9445374fc308ae100cdec20ec9e8da16f0f44e134318e46b8cded14fee3c1ed0ed88f6f6e181b580e64ebad38e5d48582badf6d1ed21183e2651dfa4655390b4066cd806ad90ce0cad8a1ab643ac7bdd092b2652ae21003d80abc2080cb26a1b682b8dcec84c64f01babcd6f9d1bd97c5d14385a8101eafd74565405e3b8f6fbeda475020c48d2b1145ae5521305bd8a3303690f9d4abea8273b8c484d95e34614ab8876ac9017a02d96c24ab18745ba8a4325adcec452e4e6aa88118da33d808893acbf041b606c43cd02ebecda01aea247606ff8e0d654176125e2082531c31c7c8ca2b2cdee6ef892508893864aecd83afc9d837b08100a3eef5143c22e224ff92537ba204b27a33be52ab9e66b7e779a6bccbe46333bb66b90e7d2b08282532047ad2b871e4633ae56c258d543293ae794aec13fa11c232d5f2c47140c43893936f24a1c84070298cfccc2af114052152ba33eaae14bfeee512e8ceba05046830f580f4e01ae3076b60f912d61f4bd47e34fb42652c52fb99e3e76304f9605fc2288266891d4408d810f2641c9a0b43718c44e0cd48cd2fd4dfcf02d0c3d221ce4c54711008e976141dffac8071e4c1318af36b64b1eb444b1c6194a7fbc9a8338642202d23471cf4d8220cd9ce55cab4a68271c990fa6abca4422c2c452ddac4484c2dc244bd80b5408d0f48a8a59e0422b91f21e183d616350d04366bd2b3f3a7b8c350b032b67010eea5d9af4ac76c0a1d6b74ce8cc23117743d60116f9
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x4b1413b12d7293d4aef53f44f363590fa5b238dd7acb0800bfc3e3cab16e0398934378b4bcde3eb090b70c10222dcd5341ec4ca4fe0a230ce14a9f4ede15f14dc152be7b2bb9c84699fc1752042c0e720cfd96cba3ceee3b9d8d08289bbf230dbacbb1464fd10d38780188d435e0d064d26fd0d25829b4d4ef1ed89e0184fcebe0bc7b8d3c49f47b5337dd3ffa81418122d2f334193813563be73353d258bf1f818919fe2d44d22088b735185325fd4e65e16705da4b95b2fc770173967589e610cdb1f8ed22e01429c1c9e611c0fbd055f2429113b148050a82c02e802cee1d02b5e1c0d510e5f535f49e7696231356b0857578235ab9157635e4c215ad28c12f7928794f8d0acef008a8121c01df54bce2d2c44ec20e0d35165e0aae0158479c43915ca7a2e0410205e80173b213fa48d1c6063bc90f412d8292395ba4b7e605d15793a47cc3814dc05ce0cf9803be13431d34d7d0057f7d3003ae1c0cc10813b88f0075810831c01d7a183a7d1f53e84074b4c92e2260ae30d6101dcecc94804a24e545c74d80810f25f6fd138f5cca6dc50f2f28ae6a3b76edf0115e2d15b147366e375de75cadefb91498c61a407f041beccb5396841a5dd1566c05be2837638e4fbe6f5185e0723075a0bd5a8ecd563d04c8c20c62bfd904c46d1039ddcc16661d4b92041917f694d0f2faee068418a0713547b56182e8f814f0f25323bdbd33894201bf0b522b933a728c2360aed21a0d1b78ca32e2faea40fd1b78e7b6830efe8ad372dea52a903dcecfad0e3c40d7affd4b509c166918b290b2b48cd8b1c52d2d18e4746e050cb45490f455ebbe5090cb24628fb40adff52d502eba01b462ca88c8cf2d0e383f4193453f37b4979144341831b4b7fdcce2d0900e3e264b922ec55a53ede8de42e01497d6d4cc26f1d11b
  have e4:ae ad 7 8 9 512 c4 s3=ax:=by decide +kernel
  have h4:P ax:=aa P af e4 h3
  exact h4
def bh:List ab:=
  ac ag 7 0x34998c056289386035198c0582b1449c691c2d46630158a551271328a30349606c50da8cc602b14aa24ea7114d258264d89235198c056295449c3a349609d4c9b1056a33180ac52a89389a692c13a993a1b106660d1bcd2582753499441d0d846150504c
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ec (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P ax):P bh:=by
  let s1:List ab:=ac ag 12 0x34998c056289386035198c05628938d230598c0582b14ca24e269a8d240998c2602e160ac5127134d469299237433184c0582b1449a43351a4b853248fa773a198c2602c1449a6a34970a64324b20823e9d0df6630980b05149ddcd4692e14c863e2910f823edd0df6630980b05149e40ee6a34970a6431f14987c11d0df6630980b0511fe4f207dbb9a8d25c2990c7c52a1f0474395becc6130160a293c81f6ee6a34970a6431fcf8a5c3e08e86fb5598c260b0160a293c81f6ee72b51a4b85324d0c7f3e2db0f823a1bed5663094527903eddce56a34982b85324d0c7f3e1810f
  let c1:ℕ:=0x4b00bd9bd8bba075d38672d3db2b5a0c99b8fdb3f31004b3ede33f3cfbfdb080e3f329bfe2d623850db9bb9023b326c9e848b34310314b2f338a7ec7d2cc73ea1d438b293a33ae13bd476b8144eeb950eeadf5356e46ee69fe5d09c5f94fb63385b4d979cb087530dbfe86611fcd8b66277936331daf7244ef899acfa3cf7beb9d8f65313486e69d091d3b80e38bb9879531832bb0ab794323cb1aac236f039f5cec2029c5e3cfb2b781b310086134ac214cdde4c599ae519758148c36d7166bca36fe8b7c0eb8c6dc4440c9484751234c66ddd93b2830819b29b0dbb80e3616955d8d9afebfa5197580a4e40eb8a10df46c4206cdf21d118d7e343df5a6913652b562e8f0a7b67814206cf3a2bdae5552bce876c56c548e4aecac02c3880203aff32a2dc462140420c14b442103b53256c691816bb9c4bd222dcabb9c6d44c44b5324510a15fe439fa6f36d5cda6c410af8934b954a5c6a44caf417035048d0610321278dd7fd4b93ca5c8b82388b9e0b50d464236685a6cc14b5dda262c290b2b750d8cf92d1084368db81439e088bae334068157acccf250605be0085b8e10f8202918b56b370350418daf55f9b48bcb4a4da10a38e4f6854c9f50a4e9d6280562d69e63b158b1c2cd8cca0cb8bedafe4d29181fe0b438f183701830b70ae69d8af74fc16c40cc14c8f3f78d194f574f578f93575f836bbe58f3ce2d22da162b69b3540daf1ffd722e0d4205b31b46722ff5ae82322efe048bfd782d1b3ad52ca57831bcb770c32cee29623c61ea287b31136abaecffc08363184b44114cd0ddc0d410611334b36da78d7308498fbd48e7c2823420c4e6aa58104ed05f85291c4c650fe1085fb00b2f34043d04b304722a5ac5f0b48b213f1c01306e73aa7a06013d15e32db02fc790b0a3055a106805f57d30eb6328055a1066376cc00c2ac1d60487d1ecf36ebad4d
  have e1:ae ad 7 8 9 512 c1 ax=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 5 0x34998c056289386035198c0582b1449c691c2d46630158a24e229a4b0389a8cc602b1449c3a349608a38dbcd46630158a24e3c9a4b0451d0e5
  let c2:ℕ:=0x285545c74ee62cc8127491f54bce2a05c7314b5aad51546428b350a5b7e8362df4ab1348122591d85a22488b13ae9046a2ea2ac62b63610436179089a52a2d4b4eeed2d8ad1ec84c12c995e441391a77b73545c74f40f6518b47120651a4371c390307b8b650d21651c75936282018715361c367a7ba3d8b8848d6735ab0a384186c554b36fee3cff4ef336286830c98852f471fba3d8bda0f6c6cf2ce16838565b93f53618566c0a58a364a2ab53cec811008ead9b4c5d4e22a3fd34d4661e65dd4d435378ded5e2d16975816cfe91e08484f75321b7b57fe26574c311b82f52f3975809d08ff7591091479c58554b655c15ab781e16421ccde1956a31cc241ee40c8ad329c3a72eb9891158886ff83120718650a56c32f814d713d5b06fa87bccbae287739e390b806e81c201b84c2271c0f186dc47fd5640923f043d064ce0d05c4412ebb9c74c12d2dc452d04b933ec51ec7cdf62d210830641e4cad6833e2651912113dd8e955c20612130cb24740ad263923903eff6e812d21c47fd04b4052d93314a2f8415947415b311419a1288a24532bddcc201821c0d6cefae1ae310be703b86710c48fc08ff68a6d8b4354152104b4b44311ff5597030611cf8ee7567a377730a28080db50419a1feca2d4c92c62891243f62438e432cb55b38a14b45749067a0cd02b62bbdb4b213485e19c8aded2c84d66cc17a3eba20088e5e45d66cf9216843ac0e9aca20fbec0e9aca016d8cc20282166f54ea8b506685e8329ec19a1ea1d6f816393cf841ebb120b7942219b3b2669d6c420c64ec90897b40b636bee1020325e056372ac3cd02ebecd8a1b10831936f360a8c0a2dc3474e0d0552bbb3281637b081604337b0db29bfe8b4a8f89259bb90b84adc6b245989ec5994fafafb9876339bb1b0fcf329b08
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x6933180ac51270c06a33180b05628938d2385a8cc602b1449c45181a4b0409a8cc56295449c45349606038da8cc5628938924534960a5301c8f86a33158a24e229a4b052a48c072b31449c451b1f0d258295246029998a24e228c8f8692c14a9236180a7
  let c3:ℕ:=0x25af99a0604d4cfd36b96bf05b70235ec0c120afe2d7b9a57d9196739d268f52ac3af6046ebbe05eec6c6596b02bd37fa8168250f7b9744248ac271d361d3f92235a16c2027115d146530670bdb000041dbea7fb003d84256a71156a6763ecc100b06a4abd80eb0800b002ba17a2efac61c54250f48b92d2c1d2ba72e051965aefac4d6fba0ba0ce000496feb23932a40ae85ff52d7060d3d3ec613d4cd0ad66fbdbe6e9004c49b61310ecd48909087a35334c4c11e27b8a452f80b5da7f8c90c80253503c3f75fad9d3fc6d923c7cfa9d97dd04a0a0bc46d5d0471a7b47be4b43d16830a759eea512fc6e8282d78e71151942133512f86ca8d2af6034e7ba944bf1333b7b4381283fa82f63bdd94f0f417f5fad2ac333e055042b57414b64a79fd944f0dada00a55553a9501ac00dc14b5dd5cbb4bbb08ea9e033e4725f1911c70ddcf6028cf63c1ad41c59d59b0990d98d7386c38123cec1ba6c1d85c946f9a54c9777fdba786ee4ef9d17e12d933c0800eb96d89c4b682eb55a1c330b781e508829c75a3330c303344ea3a1e876101d2d42bfe377621e1694254d2ec751e42b035e169e51c33bb1d5d4f91711987760300ae95c016951e966700062a2d2ee54d90c38c3950d576b847f61342568ead390712c8f31e5aa1b0c4251508d82273d00a004a3cf9d39cb321a2cf7646c10f89ea2c6d685e3c6a0321a3cf134d3e352cd7aff0eb9b968003104763e5a3a226188b03717dced08d22ee15393c16bddf1baab682aba0bb4bb567aaafc6fa93d9e2292bfccf4796cd21e45c1c45282f88ed2ed5f76a2b130ef50ea337b93bb8590ea1e5f05ac00004923feb26a462f481b042b0863ecc108d8e64ad103817edaee73a6cac8810a902b
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0xb0ce378f54a9d43221f616095d511e37b5da4d55f5fd5d741f0593ed4c1ee6012eb0e041348cd154e2ea8539fb6c189362a41a850d37339d3ca47b3d5c684198d307815ac3d8a624db1d4d7bce28e82ccb20130b7334d4f2d3d30efb0b636439e432ad0f7d296b6945ef90430f4711eba600091369fa4296195aac712c6b5b0fb4a9d0d73b818bfb635dcd93b1b6abecb9d3ad7d8c94558168418d84904bb6bffb66f2b4a47180d00ec03f7548b30736d623e40da93fd74f2d8d50d04b1c47819507530b427339d3aa18b36b730b1c7339d3f6454c9961c790d95272f3d2bb8fd70b336beed410c1b2a87c95c7454cd3a0feb7f3423b27b5633507744c54618d47114e4dd4e18dbe5698b7f7535336ba16f9854718650aa8fb5135f01edad98d1191672d819d38e4a471cce72ec6e5ae2cea8e74cecc52de2d6aaac6ec0ecee81fc23574607b08936c61e4ed5d121814463530638482bf842f9d83b56f9a42f8f77661c4a4f2efab8e35a56831848d1d89ca160081b08f5c96a9fb2a8f60bd54625723fb2e74b817eccfd88b72626cad088a85834a020a4d8950b06ae1940af6cfb1d2720c1b32c3cbfed50b1232f581e068592c48d5090fd0d848c1320ea818e2fc2b2ca6ce18aa036d73816ab72e9fb4da0553498ec966ba0791581e4b38bd4963275cdc8a9e081483fcdb1ee70c71b2bb20f4717e581a42f9c37131c7b5b2364750a11a8685607b5297ed624a9c03a8d6c0b3e4f823de7b6b629e2d1588b9107acb14b29b808a4351a58d981ec06fcf27992a68502bf8b1162148d12dfcf2b91725ac90fc04f15ae322747165871aa3ed44db57beef82d9dca0360e1ec5ccc4fcc2f151eb80663ad330b603313f125556a51991431818e4a470e4d6a9c48fe4dd1798b1c52d30de2f4d18715aab0
  have e4:ae ad 7 8 9 512 c4 s3=bh:=by decide +kernel
  have h4:P bh:=aa P af e4 h3
  exact h4
def bg:List ab:=
  ac ag 7 0x34998c056289388a381f8d26630158a24e228e16933184b056289f8a545186d26630958a6513f160a545188d2662e158a27e2c14ca54514af26933158a27e2e160a652a28a6692b144fc792e160a652a2867
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem eb (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bh):P bg:=by
  let s1:List ab:=ac ag 10 0x6933180ac51270c06a33180b05628938d2385a8cc602b14aa24e2651460692c0d8a1b5198c056ab14aa24ea4d14d258299326c515e4d4663015aac52a893a8a692c14c99499b1466a3016aad56295449d4da29e4d25829932933628ed4602b558a551275368a323c9a4b558299329336290f86a3015aac52a893af2692d560a64ca4cd86442580ad52a893a86823e1e4d25aac14c99499b0c865b015aa55127608f8793496ab053265268636190ac
  let c1:ℕ:=0x428d44bb119c752906a7703f3616b994a52afc9dc184bd7fb68462ff10e094d940cf2dc2e5908655a3a6a5803b3be471294606c77b9a150d963c086f52307e0b28337ffee31d4f2e901cc6e4ddcad7b382fb9085c2c8fdcf2c490bf088a902ba1729e05099148abcccd72cc1f7635da67200c6c6508788fe2f94a45ffcd5f7431645d0fe32dbd3446358f4e1923c06c284a003ae58cec61b36080031424eac3810c56a7115ee425644bbedc432c733f033b0e3558ac2b57f31cbb4c2d68f2deceb1bd35a648f01b74b873264e0511d12ec325a93818e790b33a8d6c364c28c1852d18a4c7afadad21c2f81f348b1d0a3d097fa549b606e61ccaf924e42e45cf6faa5855325fb4edaf2cfd898e81184f18ef8fcf293593494bdfeed3079df26a51f429aa15e36b5e97c923b2330eb4a4728ac61b0bb522c1a98ead684611f4617e3121c2f81b0605892f4c18d602b5b08d4e9a8c6d090a3cebf8307e2fd2dc4f72b50a371476bf290a3ceb7a5aa81684188cf2cfc9b4715cd4d5626f218f186e0d5844875d321c7d2caf8248b603403aeb4e350cfcd7c0f31f88ec2c21c030675aedf06bdcad4c97d93de93fd25466f01b6ab2a34948ee59a9fa4ecb5aac44d81f083301b04bd0306e1ece3b0111f2410cd5e22f4f09e1fa148decc44c94c98fc0d9433ca0fc9a059cde95b485475aac44e59a8e13d8f4966c3e4519b2532f4f1614744edddd01b6abe24ce5c9904ba5450ecf81b0fab73304becb30561466fcf47b810e57ecb74b7a6b1113966aee5795da07c934377b3604854e5d313635e42636fbb1b833aaf24bd0847ac066f6cdc2ef844ce8127006dece0cf008806d36f3d646831a7031e0724ce8a9b0593f0355d0daafb94db0c7812293515c04eb212914607da14c318bee6c38b9030cd52f7b548bb5a118b607ed04f270ac7d1e
  have e1:ae ad 7 8 9 512 c1 bh=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 9 0x6933180ac51270c06a33180b8582b1449c69202de6a33180b05628938d25c204d46630160ac5328938de692e1036a33180b056289386c6f34970a6411a8cc602c158a24e265bcd25c298d882be1ccd46430160ac51275bcd25cae14c993f9b1287c3a1ccd4582b1449d3e379a4c85cae14c993f9b129732c158a24e9f2b2fc74379a4c85cae14c99401fcd8621d028d0
  let c2:ℕ:=0x8d5512962a451d6ae5a49e343ae92a007846025add6979c1b41d4a4271244eea13166d8b5ebed8d7eaff5274d8a12960d1d671765b6e4ec4562095eb58c356863d3735a5ab475aac44c4eea1b21233b68781fe3c4b5aa03544eea1766451d0db3401e278a80ae958305458cd5fe3c4b115a1a777d424aa6d7c255e8bae999390c226a0401b54685b0805b3425a8ec1e2dde1685454bb4acbd3fb8158942a160154d623c30eb5e15d4d7030c080cd1efede8804fece810eae81d54cb205e1779715a8c6f4cf6295f6671325c313a80345d1d6e78f42b59c228d6c1558d5112a3a1785d6335511ea4b3fc7ccf2fa2d08d19ca14c8d154a6f99c80460632808ac582eb5e167195381e3a5402a56e9b88f6c1d0ebede172a909c38ce967bc3898c46cea73ed2f7eaed59ca63ab670e6ae3198d181a453c3b293a9c7fbf05a1623aceb9d39c39038f752d8db0d0920bca638e885424647d7db847ffd781574fbd4d8613ce8c6c16f3372e9fb4d810cbd9c1d6c07d26318446dc2f6cc0010e80ac974ddac256846118bfb4bdc763dd93e48fd720b8531d50dfe75bb64d3642834b9dcfb75098ceb1d186c3eacd801093a46ee509456cbb94272920b3ad458681b0b37b0eb83cb36061a2c4e7967532700655a2e773ed504363ceb52539534bb745e2f6f4d5d584fd2c4eb4ad570ce5ddd1a1e027530c3e45ce145d464c91d421546c0eaddc74b1740e002634a4711a86e70b6bc212307b1bfb3742c2eb2a1412d611ce2600711a1e2637333f71d7490ba475bd291c463a80174a0ce82106049cca7811ecf554ca0c2106048e96864f7a371c3fcb1dbf9e306b1e4bb85b043062b564c28ca0d54d51fb4fecbac1103d0f7c18711a4ddcad4b6bc35dea52a55d5ece34f39e3b4
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let s3:List ab:=ac ag 8 0x6933180ac51270c06a33180b8582b1449c69202f274379a8cc602c158a24e34970a13a1bcd46630160ac51270e86c1a3c9a4b81f308de6a33180b056289386c1e0d1e4d25c1d07cb2c11bcd4602c1449c360d1e4d25c1d07c3c499a8c05828938601a411e4d25c1d07c3c39da8b051271268a1a411e4d25c294e8601f0f0e9
  let c3:ℕ:=0x84379f728e57908a4690bc5cca5575ca395e420ad63cff255e5c91b2bfe267f360c463c63fd8e688b532648cb862edd7afb6352a7a083040062c2078f22e0100305894276465b2b730c2a50eeb2eb4ca116ce59fa9c061edea7de63ca387b5cbdc425d4ba68f82797a45b0b33938e579f5e898bbe12dff84e05cb365ca05e0053a2aee75aa7fb622ee02cd16ec90919b7384433f5e40d49432e495e4a4d759c3ea412cc1b213b104e42abb9c3bfd173ecbd2781e45ebb9c394d6257ad990a1efe1e00cbe062490d28d390816c992820285f293763330740c5ca7d884d2d035093154d8e7dade5f8ff4b5dc03438c1b2a83831d33935aa71030343be1f0d420b422e12a223435b805669fb771e8350e0cb056e2516c9e46b66766c830880ad15c042dfd44c1af1f034e82ccf2dd945722e08ef80d2eb0e573a0e3a05c3764615c3544a53a028a8c195d93afc8d4e4ca87500204cffe00e434b6dd9ba402e032ec8c656220ba739a88bba2f053504bba5d910084341bea0056f2506e010a88bba2924a00d0b35a7833ad32dc32d22d8ad5e7d09ba3b8424e46576431158a360631420822ecd1d9000c80aa46b732dba08d4c4ce9d91d38d56a9ce59d61c05ca2720179d8088c6807cd16ce4fa950b64f7453f6bae3cc473a96b5eec51fe2d68226ef838c6539322b2624e5e67074d2aeb8d5b61094a3ea84673b0821310a96018ad8d848e43ad5b617917372610a0e2a02b8c8820b50a96b8579107a016e15e4410a35587afb4badccf8497a3152dba456e2ec60a808c5ce1d3d0e5bf039312b2107a8d4a132f96daefedf8635282963d627ed057f0e808c562462ceb856bb9e3a022866ba5e8a1e5087677132e2efeaca168b7fb5ab37b924eedfee322d13bf5b7fb
  have e3:ae ad 7 8 9 512 c3 s2=s3:=by decide +kernel
  have h3:P s3:=aa P af e3 h2
  let c4:ℕ:=0x300108ab294c74e18f0d674f967bb45b7017b73a4bec694ec9c3543e50a7c4d34e2ce22e00000ae852cb2eb12baf401a812a2784ac441f99a0a0b7c50b031d7c34fac52dcec60e4da80a5ab04d1bbb2a22f5d16d813204e8dac002352343d535b350c9a22956db08d44d3939653b741f7d50e3f84a91078393742f56d91782c2078861edd48b663e48ed71c6ab9038c30ee23d164b315b819588a9805b362586ce822e0885cd522174a438f9030fe939fb7f6cb02536114d584626a421f4c108606004d0c481f37885400ba53130b88fa4c54c6a2421d326101d2d54d0405964a862c840323d0cfdf8cc570b9bbf4b3bb7a794a1500d5a5c98b35e8eefaa52cc5325e1fa551720bf1f56cb33b2c218761b263e73ba7d50048b4c634ee69cc2fa6c885fe8c9da652d0830ea00c15c0c324b0847d0654d730a342cd4c179790d89d38bcd64d10fab5eb967154f50ad9dcd43028c7839433cc524b233a203481e11eba55d7c91e73306fac930a98af24f75d0651dd43de950a40f507d1d4c11eec5eafa52d792e28d18cc463d10f63d8cc3d3052d541451d9d52d541e776e8c94cb7eeb54a3cf04b1c306e99fa50f479505123b4b640e98f503d774b5ba592bd5350c1be0f6c978ff8651c3147b9cea12d5c54060c1e824c2aba610cb07be942b08315b12dff76ee282129dd4c5e249ed01dbb8a3150ade19332367eea2f10e60b0c5c20c874c9fc2a52d34080e4c7a6cf17018c2fa6cb1082043e87d1e5c541034263d73545a315e108fa432a9a920d1a92cc01d81a17b5d808217f7d700c7cc08fc9fe02b5aa71d310393ff415d85e461e8610c3729461e946c3922088407aee748b20b75ebede6414c8adcd060eedf52c5cad22d8afd088492d10213f247e163cf87b02b
  have e4:ae ad 7 8 9 512 c4 s3=bg:=by decide +kernel
  have h4:P bg:=aa P af e4 h3
  exact h4
def bs:List ab:=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem ea (P:List ab->Prop)
    (af:∀ n code s,P s->P (run n code s))
    (root:P bg):P bs:=by
  let s1:List ab:=ac ag 4 0x34998c056289388a381f8d2602b14aa236481bc8a1e1c8fc692c158a2903794a8a1e14afc6a34958a29037960a5450f0a6
  let c1:ℕ:=0x10cd658ada30acfe2134b4a8f3adcd79a4b133f3b205d0715535f3ba79173e99870b6f4f00b1c551c5460564efb0cbd53b9844fd4e8a5133f3b93b2e43a29b1133fa5188abdd565714f5548a1b8e95b0d77396c357af84a80ae919b7cb16c84f9700d77b21b25d5075eba910993004222cb303bc7a108f685ae91c554d7cf62c17009033025d3b977695943746c6400944a2409b2565ee7024cdc5ea2a3f67604d326b000c42c09fb7d9d8a4b7630302656eb923bf12d655a1aba79081301c5b55875efa94efe979642236ae95db8e0222b7366ef5e761e8c5ba46cc157a075d512b7f4bea3e8b876329d77a6f1c23022047748ec6ec32e50d6d4eb8da558bcb73a4b3131b77d0d5c0c3b02dbd1ebd3e26b1b4351431535b45d51e5e9e562b5395b545c402a6d10d531eeb1e7d5ea62c50ac34c0603500274f92a5d57d500a90a923488e5b604c81d64617cf0d0edd4e4ca8f93a0e3094f9a160d2e73b0d4c1213ac0007940194e4fcec81e0579f277e0ec8c194019600a986eebe04158051311c338448d8b1ec50a98c344ebc798a3c3b238b63dbd8174cc0611908a8a918393f44d6d96db0d4e0c858a1888b5670d0d4603918c2d1f4054a9e835c3618e85002a70d383b65d5153c343b50e1ae345f058050c1080019960c040222545c741173d50b934d38b36e4f902590842c11545c743e76680258070f0d59471c3450a9182060065184096024253596fe69b5310ffc34795540180c0f96a756d4ed500a14d0c89496e03901893e96f918fea551e5ceec5c230e9f599954aedacc339da08536a309318a0ba1b8930e1ab8c4430217d3913433e9a4b2c3196fd4db53df380ba8bf486302c37d126b3e3933433634865d2cb3e18466a
  have e1:ae ad 7 8 9 512 c1 bg=s1:=by decide +kernel
  have h1:P s1:=aa P af e1 root
  let s2:List ab:=ac ag 3 0x1a4cc602b14ca24e228613e6f30d266c495acd26630160ac5127114309f37986a6499b146662b1448a184f9bcd361b0570b05326d266c310f8ad
  let c2:ℕ:=0x312cdd476d025da439f3241d8c91b4c385f23b0e41a1c4fec757816c84e875db770494c40cdf91500bcec1d0711ae45c43518280ab1e18e2239bc8de94c6594a8da1d80995b1a77d8f26c3cef5092e3f3d69e3cb2d3761189008165586de25310a18fcf843756868c8b14adc2c70e6186f52e16e00f4ce0d2a8d75ef14e391cbcc885ce0e8c9da7f186e08cbcd00c02920896d02f24a8fd9d8a4b137f5632f9c5e763c9983deb3635b8668beb0e350b3623e7c81526b043ba07a0b1639c8d6d570914f19b0d4c25238359ab909f05419514bb85b62ac9e46ccbadd9425c2ce9614637cb3019b5ac48fb3410f5100b42c037b85b9e6455a8d4ea5302ec519b9bbcb5f15d18cc008258d618dc9e8acecce9196a9d8c37612353a76466d617d415703425f2e7161a056bfd3ab300b1b39c586754230f2c47a9454714d61b9bb35e0e90a30092ee54f4ccaecf4f80d7cd199c2bb3d38d410f510600b94c4db5acecd4f39c4ef23a3832c632d6151676043453e530545614f3063af246c0acfc2204f046ec42fce2036c51fc81393315426020ea0b97aa8333884734c485325e1e546efbfa3747862bf54d0e881422ebc6c1d0813e5d120e8e4de9f5ba53130b88fa6a3aa421d324e91a95a8545940cc81348e30e46f95ba4b88f6442cb0e4f60f9204e8e4d43a968e9180922ba5bd1ee00cfb9594c2b0a37fa979d8f55e9e0ab70c5ba6c9da7aea2cb183cc3e20bea4931d3485707448c088106eda53eb73a4b34813204e4e6170d1e0ea89a83454595698b1c639ce6131222f4732e57cd71192155172897d52286d18f9205d1e18acd1e0e881422e95b3e125e8c5ba4b4c157a3e074c010895171d2931d40bcce8814202542e4d34f99136e9
  have e2:ae ad 7 8 9 512 c2 s1=s2:=by decide +kernel
  have h2:P s2:=aa P af e2 h1
  let c3:ℕ:=0x2a3f2579a4baab2f52afc976ee409f64a8dd809b0c04ed8aca08ee76bb1b3e1656d426391ddf3b13b19b3a049406c4542e4e94ec2809e126b
  have e3:ae ad 7 8 9 46 c3 s2=bs:=by decide +kernel
  have h3:P bs:=aa P af e3 h2
  exact h3
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem bu (P:List ab->Prop) (root:P (bf ag an))
    (af:∀ n code stack,P stack->P (run n code stack)):P []:=by
  have p1:P al:=cu P af root
  have p2:P ak:=ct P af p1
  have p3:P ai:=cs P af p2
  have p4:P ah:=cr P af p3
  have p5:P am:=cq P af p4
  have p6:P as:=dn P af p5
  have p7:P ar:=dm P af p6
  have p8:P aq:=dl P af p7
  have p9:P ap:=dk P af p8
  have p10:P ao:=dc P af p9
  have p11:P av:=du P af p10
  have p12:P au:=dt P af p11
  have p13:P ax:=dr P af p12
  have p14:P bh:=ec P af p13
  have p15:P bg:=eb P af p14
  have p16:P bs:=ea P af p15
  exact p16
theorem closed {w:ℕ->Bool}
    (first:w 0=true) (last:w 348=true)
    (support:∀ x:ℕ,0<x->x<348->w x=true->
      (25662:ℕ).testBit (x%19)=true)
    (no3:∀ a d:ℕ,0<d->a+2*d<349->
      ¬ (w a=true/\w (a+d)=true/\w (a+2*d)=true))
    (hit19:∀ a d:ℕ,0<d->a+18*d<349->
      ∃ t:Fin 19,w (a+t.val*d)=true)
    (color0:w 192=false)
    (color1:w 162=false):False:=
  aw no3 hit19 first last 25662 ag support (by decide +kernel)
    an (by
      intro t ht
      simp only [an,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨by decide,color0⟩
      · exact ⟨by decide,color1⟩) bu
end Board25662
end Green14W319R3H3
theorem cw:OMA.R_Green14_W_3_19_R3_H3_R1.H4:=by
  intro w hw color192 color162
  rcases hw with ⟨first,last,support,no3,hit19⟩
  exact Green14W319R3H3.Board25662.closed first last support no3 hit19 color192 color162
end OMACombCase4
theorem OMA.solution:OMA.R_Green14_W_3_19_R3.H3:=
  OMA.R_Green14_W_3_19_R3_H3_R1.main OMACombCase1.cz OMACombCase2.cy OMACombCase3.cx OMACombCase4.cw
