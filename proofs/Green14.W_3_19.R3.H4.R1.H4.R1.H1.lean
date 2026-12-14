import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H4_R1
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
namespace OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1
def H1:Prop:=
  ∀ w:ℕ->Bool,w 0=true->w 348=true->
    (∀ x:ℕ,0 < x->x < 348->w x=true->(52286:ℕ).testBit (x%19)=true)->
    w 154=false->w 194=false->w 134=false->w 214=false->
    w 144=true->
    w 182=true->
    ∃ (b:Bool) (a d:ℕ),0 < d/\a+(if b then 2 else 18)*d < 349/\
      ∀ t:Fin 19,t.val ≤ (if b then 2 else 18)->w (a+t.val*d)=b
def H2:Prop:=
  ∀ w:ℕ->Bool,w 0=true->w 348=true->
    (∀ x:ℕ,0 < x->x < 348->w x=true->(52286:ℕ).testBit (x%19)=true)->
    w 154=false->w 194=false->w 134=false->w 214=false->
    w 144=true->
    w 182=false->
    w 166=true->
    ∃ (b:Bool) (a d:ℕ),0 < d/\a+(if b then 2 else 18)*d < 349/\
      ∀ t:Fin 19,t.val ≤ (if b then 2 else 18)->w (a+t.val*d)=b
def H3:Prop:=
  ∀ w:ℕ->Bool,w 0=true->w 348=true->
    (∀ x:ℕ,0 < x->x < 348->w x=true->(52286:ℕ).testBit (x%19)=true)->
    w 154=false->w 194=false->w 134=false->w 214=false->
    w 144=true->
    w 182=false->
    w 166=false->
    ∃ (b:Bool) (a d:ℕ),0 < d/\a+(if b then 2 else 18)*d < 349/\
      ∀ t:Fin 19,t.val ≤ (if b then 2 else 18)->w (a+t.val*d)=b
theorem main:H1->H2->H3->OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1.H1:=by
  intro h1 h2 h3 w first last support blue154 blue194 blue134 blue214 red144
  cases h182:w 182 with
  | true=>exact h1 w first last support blue154 blue194 blue134 blue214 red144 h182
  | false=>
    cases h166:w 166 with
    | true=>exact h2 w first last support blue154 blue194 blue134 blue214 red144 h182 h166
    | false=>exact h3 w first last support blue154 blue194 blue134 blue214 red144 h182 h166
end OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1
namespace OMACombCase1
namespace OMA.Green14Packed52286
def pt (c:Nat->Bool):=
  ∃ (b:Bool) (a d:Nat),0 < d/\a+(if b then 2 else 18)*d < 349/\
    ∀ t:Fin 19,t.val ≤ (if b then 2 else 18)->c (a+t.val*d)=b
def Bit (m i:Nat):=m.testBit i=true
@[simp] private lemma bit_or {a b i}:Bit (a ||| b) i ↔ Bit a i\/Bit b i:=by
  simp [Bit]
@[simp] private lemma bit_and {a b i}:Bit (a &&& b) i ↔ Bit a i/\Bit b i:=by
  simp [Bit]
@[simp] private lemma bit_down {a k i}:Bit (a >>> k) i ↔ Bit a (i+k):=by
  simp [Bit,Nat.add_comm]
lemma pr {a k i}:Bit (a <<< k) i ↔ k ≤ i/\Bit a (i-k):=by
  simp [Bit]
def low (n:Nat):=(1 <<< n)-1
@[simp] private lemma bit_low {n i}:Bit (low n) i ↔ i < n:=by
  simp [Bit,low,Nat.shiftLeft_eq]
def ap (k a b:Nat):=(a &&& low k) ||| (b <<< k)
lemma tv {k a b i} (hi:i < k):Bit (ap k a b) i ↔ Bit a i:=by
  simp [ap,pr,hi,Nat.not_le_of_gt hi]
lemma tw {k a b i} (hi:k ≤ i):Bit (ap k a b) i ↔ Bit b (i-k):=by
  simp [ap,pr,hi,Nat.not_lt_of_ge hi]
def af:Nat->Nat->Nat
  | 0,m=>m
  | n+1,m=>
    let v:=af n m
    v ||| (v <<< (512*2^n))
lemma pu (n:Nat) {m:Nat} (hm:m < 2^512):af n m < 2^(512*2^n):=by
  induction n with
  | zero=>simpa [af] using hm
  | succ n ih=>
    rw [af]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq,Nat.pow_succ,show 512*(2^n*2)=512*2^n+512*2^n by omega,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma bj (n:Nat) {m j x:Nat} (hm:m < 2^512) (hj:j < 2^n) (hx:x < 512) :
    Bit (af n m) (512*j+x) ↔ Bit m x:=by
  induction n generalizing j with
  | zero=>
    have:j=0:=by simpa using hj
    simp [af,this]
  | succ n ih=>
    rw [af,bit_or,pr]
    by_cases h:j < 2^n
    · have hlt:512*j+x < 512*2^n:=by omega
      simp [Nat.not_le_of_gt hlt,ih h]
    · have hh:j-2^n < 2^n:=by rw [Nat.pow_succ] at hj; omega
      have hle:512*2^n ≤ 512*j+x:=by omega
      have uq:¬ Bit (af n m) (512*j+x):=by
        have pc:=lt_of_lt_of_le (pu n hm) (Nat.pow_le_pow_right (by decide:0 < 2) hle)
        simp [Bit,Nat.testBit_lt_two_pow pc]
      simp only [uq,false_or,hle,true_and]
      rw [show 512*j+x-512*2^n=512*(j-2^n)+x by omega]
      exact ih hh
def ai (j m x:Nat):=Bit m (512*j+x)
def am (c:Nat->Bool) (b:Bool) (j m:Nat):=
  ∀ x,x < 349->ai j m x->c x=b
lemma bh {c b j a d} (fa:am c b j a) (fd:am c b j d) :
    am c b j (a ||| d):=
  fun x hx h=>(bit_or.mp h).elim (fa x hx) (fd x hx)
lemma an {c b j a d} (fa:am c b j a):am c b j (a &&& d):=
  fun x hx h=>fa x hx (bit_and.mp h).1
def ae (g m:Nat):=∀ j x,j < 2^g->349 ≤ x->x < 512->¬ ai j m x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pw (g:Nat):ae g (af g (low 349)):=by
  intro j x hj hlo hhi h
  have:=bit_low.mp ((bj g (by decide:low 349 < 2^512) hj hhi).mp h)
  omega
lemma ag {g m:Nat}:ae g (m &&& af g (low 349)):=
  fun j x hj hlo hhi h=>pw g j x hj hlo hhi (bit_and.mp h).2
lemma ad {g a b:Nat} (ha:ae g a):ae g (a &&& b):=
  fun j x hj hlo hhi h=>ha j x hj hlo hhi (bit_and.mp h).1
lemma bd {g a b:Nat} (ha:ae g a) (hb:ae g b):ae g (a ||| b):=
  fun j x hj hlo hhi h=>(bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def ah (M k m:Nat):Nat:=(m >>> k) &&& M
def au (M k m:Nat):Nat:=(m <<< k) &&& M
def shR (M k m:Nat):Nat:=
  if k ≤ 163 then ah M k m else ah M (k-163) (ah M 163 m)
def shL (M k m:Nat):Nat:=
  if k ≤ 163 then au M k m else au M (k-163) (au M 163 m)
lemma ar {g k m:Nat}:ae g (ah (af g (low 349)) k m):=ag
lemma ao {g k m:Nat}:ae g (au (af g (low 349)) k m):=ag
lemma bl {g k m:Nat}:ae g (shR (af g (low 349)) k m):=by
  unfold shR; split_ifs <;> exact ag
lemma bm {g k m:Nat}:ae g (shL (af g (low 349)) k m):=by
  unfold shL; split_ifs <;> exact ag
lemma aj {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 163)
    (hm:ae g m) (h:ai j (ah (af g (low 349)) k m) x) :
    x+k < 349/\ai j m (x+k):=by
  have h1:Bit m (512*j+(x+k)):=by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt:x+k < 349
  · exact ⟨hlt,h1⟩
  · exact False.elim (hm j (x+k) hj (by omega) (by omega) h1)
lemma bc {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 163)
    (hm:ae g m) (h:ai j (au (af g (low 349)) k m) x) :
    k ≤ x/\ai j m (x-k):=by
  obtain ⟨hle,hb⟩:=pr.mp (bit_and.mp h).1
  by_cases hkx:k ≤ x
  · refine ⟨hkx,?_⟩
    simpa [ai,show 512*j+x-k=512*j+(x-k) by omega] using hb
  · cases j with
    | zero=>omega
    | succ j'=>
      have us:512*(j'+1)+x-k=512*j'+(512+x-k):=by omega
      rw [us] at hb
      exact False.elim (hm j' (512+x-k) (by omega) (by omega) (by omega) hb)
lemma be {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 326)
    (hm:ae g m) (h:ai j (shR (af g (low 349)) k m) x) :
    x+k < 349/\ai j m (x+k):=by
  unfold shR at h
  split_ifs at h with h74
  · exact aj hj hx h74 hm h
  · obtain ⟨h1,hb1⟩:=aj hj hx (by omega) ar h
    obtain ⟨h2,hb2⟩:=aj hj h1 (by decide) hm hb1
    exact ⟨by omega,by simpa [ai,show x+(k-163)+163=x+k by omega] using hb2⟩
lemma pb {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 326)
    (hm:ae g m) (h:ai j (shL (af g (low 349)) k m) x) :
    k ≤ x/\ai j m (x-k):=by
  unfold shL at h
  split_ifs at h with h74
  · exact bc hj hx h74 hm h
  · obtain ⟨h1,hb1⟩:=bc hj hx (by omega) ao h
    obtain ⟨h2,hb2⟩:=bc hj (by omega) (by decide) hm hb1
    exact ⟨by omega,by simpa [ai,show x-(k-163)-163=x-k by omega] using hb2⟩
def pe (M d r:Nat):Nat:=
  let r1:=shR M d r
  let r2:=shR M d r1
  (r1 &&& r2) ||| shL M d (r &&& r2) ||| shL M d (shL M d (r &&& r1))
lemma pd {c:Nat->Bool} {j g d r:Nat}
    (hj:j < 2^g) (hn:¬ pt c) (hd:0 < d) (hd':d ≤ 174)
    (hm:ae g r) (fr:am c true j r) :
    am c false j (pe (af g (low 349)) d r):=by
  intro x hx hh
  unfold pe at hh
  have no3 (a:Nat) (hb:a+2*d < 349) (h0:c a=true) (h1:c (a+d)=true) (h2:c (a+2*d)=true):False:=by
    apply hn
    refine ⟨true,a,d,hd,hb,?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    have hv:t.val=0\/t.val=1\/t.val=2:=by omega
    rcases hv with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1,h2⟩:=bit_and.mp h
      obtain ⟨hx1,br1⟩:=be hj hx (by omega) hm h1
      obtain ⟨hx1',br1'⟩:=be hj hx (by omega) bl h2
      obtain ⟨hx2,br2⟩:=be hj hx1' (by omega) hm br1'
      have c1:=fr _ hx1 br1
      have c2:=fr _ hx2 br2
      cases hc:c x with
      | false=>rfl
      | true=>exact False.elim (no3 x (by omega) hc c1 (by simpa [show x+d+d=x+2*d by omega] using c2))
    · obtain ⟨hdx,h'⟩:=pb hj hx (by omega) (ad hm) h
      obtain ⟨b0,b2⟩:=bit_and.mp h'
      obtain ⟨hx1,br1⟩:=be hj (by omega) (by omega) bl b2
      obtain ⟨hx2,br2⟩:=be hj hx1 (by omega) hm br1
      have c0:=fr _ (by omega) b0
      have c2:=fr _ hx2 br2
      cases hc:c x with
      | false=>rfl
      | true=>
        exact False.elim (no3 (x-d) (by omega) c0
          (by simpa [show x-d+d=x by omega] using hc)
          (by simpa [show x-d+2*d=x-d+d+d by omega] using c2))
  · obtain ⟨hdx1,h1⟩:=pb hj hx (by omega) bm h
    obtain ⟨hdx2,h2⟩:=pb hj (by omega) (by omega) (ad hm) h1
    obtain ⟨b0,b1⟩:=bit_and.mp h2
    obtain ⟨hx1,br1⟩:=be hj (by omega) (by omega) hm b1
    have c0:=fr _ (by omega) b0
    have c1:=fr _ hx1 br1
    cases hc:c x with
    | false=>rfl
    | true=>
      exact False.elim (no3 (x-d-d) (by omega) c0 c1
        (by simpa [show x-d-d+2*d=x by omega] using hc))
def ak (c:Nat->Bool) (j d n m:Nat):=
  ∀ a,a < 349->ai j m a->a+(n-1)*d < 349/\∃ t < n,c (a+t*d)=true
def Run (c:Nat->Bool) (j d n m:Nat):=
  ∀ a,a < 349->ai j m a->a+(n-1)*d < 349/\∀ t < n,c (a+t*d)=false
lemma tu {c j d b} (fb:am c false j b):Run c j d 1 b:=by
  intro a ha h
  refine ⟨by simp; omega,?_⟩
  intro t ht
  have ht0:t=0:=by omega
  subst ht0
  simpa using fb a ha h
lemma av {c j g d p q m1 m2}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 163) (hm2:ae g m2)
    (h1:Run c j d p m1) (h2:Run c j d q m2) :
    Run c j d (p+q) (m1 &&& ah (af g (low 349)) (p*d) m2):=by
  intro a ha h
  obtain ⟨b1,b2⟩:=bit_and.mp h
  obtain ⟨ha2,bm2⟩:=aj hj ha hpd hm2 b2
  obtain ⟨hb1,hf1⟩:=h1 a ha b1
  obtain ⟨hb2,hf2⟩:=h2 (a+p*d) ha2 bm2
  have ud:(p+q-1)*d=p*d+(q-1)*d:=by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [ud]; omega,?_⟩
  intro t ht
  by_cases htp:t < p
  · exact hf1 t htp
  · have hq':=hf2 (t-p) (by omega)
    have heq:a+p*d+(t-p)*d=a+t*d:=by
      rw [Nat.sub_mul]
      have:=Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'
lemma qe {c j g d} (hj:j < 2^g) (hn:¬ pt c) (hd:0 < d) (hd':d ≤ 19) :
    ak c j d 19
      (ah (af g (low 349)) (6*d)
        (ah (af g (low 349)) (6*d)
          (ah (af g (low 349)) (6*d) (af g (low 349))))):=by
  intro a ha h
  obtain ⟨h1,b1⟩:=aj hj ha (by omega) ar h
  obtain ⟨h2,b2⟩:=aj hj h1 (by omega) ar b1
  obtain ⟨h3,_⟩:=aj hj h2 (by omega) (pw g) b2
  have pc:a+18*d < 349:=by omega
  refine ⟨pc,?_⟩
  by_contra! hall
  apply hn
  refine ⟨false,a,d,hd,pc,?_⟩
  intro t _
  have hne:=hall t.val t.isLt
  cases hc:c (a+t.val*d) with
  | false=>rfl
  | true=>exact False.elim (hne hc)
lemma bg {c j d n m1 m2} (h1:ak c j d n m1) (h2:ak c j d n m2) :
    ak c j d n (m1 ||| m2):=
  fun a ha h=>(bit_or.mp h).elim (h1 a ha) (h2 a ha)
lemma oy {c j g d p q st r}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 326) (hmr:ae g r)
    (hs:ak c j d (p+q) st) (hr:Run c j d q r) :
    ak c j d p (st &&& shR (af g (low 349)) (p*d) r):=by
  intro a ha h
  obtain ⟨b1,b2⟩:=bit_and.mp h
  obtain ⟨hb,t,ht,hct⟩:=hs a ha b1
  obtain ⟨ha2,br⟩:=be hj ha hpd hmr b2
  obtain ⟨_,hfr⟩:=hr (a+p*d) ha2 br
  have hle:(p-1)*d ≤ (p+q-1)*d:=Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega,?_⟩
  by_cases htp:t < p
  · exact ⟨t,htp,hct⟩
  · have hf:=hfr (t-p) (by omega)
    have heq:a+p*d+(t-p)*d=a+t*d:=by
      rw [Nat.sub_mul]
      have:=Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq,hct] at hf
    exact Bool.noConfusion hf
lemma bk {c j g d p q st r}
    (hj:j < 2^g) (_hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 326) (hmst:ae g st)
    (hs:ak c j d (p+q) st) (hr:Run c j d p r) :
    ak c j d q (shL (af g (low 349)) (p*d) (st &&& r)):=by
  intro a ha h
  obtain ⟨hpa,hsr⟩:=pb hj ha hpd (ad hmst) h
  obtain ⟨bst,br⟩:=bit_and.mp hsr
  obtain ⟨hb,t,ht,hct⟩:=hs (a-p*d) (by omega) bst
  obtain ⟨_,hfr⟩:=hr (a-p*d) (by omega) br
  have ud:(p+q-1)*d=p*d+(q-1)*d:=by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [ud] at hb; omega,?_⟩
  by_cases htp:t < p
  · have hf:=hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t-p,by omega,?_⟩
    have heq:a+(t-p)*d=a-p*d+t*d:=by
      rw [Nat.sub_mul]
      have:=Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]
lemma ba {c j g d p q st r}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 163) (hmr:ae g r)
    (hs:ak c j d (p+q) st) (hr:Run c j d q r) :
    ak c j d p (st &&& ah (af g (low 349)) (p*d) r):=by
  have h:=oy hj hp hq (by omega) hmr hs hr
  simpa [shR,hpd] using h
lemma aq {c j g d p q st r}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 163) (hmst:ae g st)
    (hs:ak c j d (p+q) st) (hr:Run c j d p r) :
    ak c j d q (au (af g (low 349)) (p*d) (st &&& r)):=by
  have h:=bk hj hp hq (by omega) hmst hs hr
  simpa [shL,hpd] using h
lemma qf {c j g d st b}
    (hj:j < 2^g) (hd:d ≤ 163) (hmst:ae g st) (hmb:ae g b)
    (hs:ak c j d 2 st) (fb:am c false j b) :
    am c true j
      ((st &&& ah (af g (low 349)) d b) ||| au (af g (low 349)) d (st &&& b)):=by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst,br⟩:=bit_and.mp h1
    obtain ⟨_,t,ht,hct⟩:=hs x hx bst
    obtain ⟨hx1,bb⟩:=aj hj hx hd hmb br
    have hf1:=fb _ hx1 bb
    have hv:t=0\/t=1:=by omega
    rcases hv with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx,hsb⟩:=bc hj hx hd (ad hmst) h2
    obtain ⟨bst,bb⟩:=bit_and.mp hsb
    obtain ⟨_,t,ht,hct⟩:=hs (x-d) (by omega) bst
    have hf0:=fb _ (by omega) bb
    have hv:t=0\/t=1:=by omega
    rcases hv with rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul,show x-d+d=x by omega] at hct; exact hct
lemma bo {c j g d st b}
    (hj:j < 2^g) (hd:2*d ≤ 163) (hmst:ae g st) (hmb:ae g b)
    (hs:ak c j d 3 st) (fb:am c false j b) :
    am c true j
      (((st &&& ah (af g (low 349)) d b &&& ah (af g (low 349)) (2*d) b) |||
        au (af g (low 349)) d (st &&& b &&& ah (af g (low 349)) (2*d) b)) |||
       au (af g (low 349)) (2*d) (st &&& b &&& ah (af g (low 349)) d b)):=by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a,br2⟩:=bit_and.mp h1
      obtain ⟨bst,br1⟩:=bit_and.mp h1a
      obtain ⟨_,t,ht,hct⟩:=hs x hx bst
      obtain ⟨hx1,bb1⟩:=aj hj hx (by omega) hmb br1
      obtain ⟨hx2,bb2⟩:=aj hj hx hd hmb br2
      have hf1:=fb _ hx1 bb1
      have hf2:=fb _ hx2 bb2
      have hv:t=0\/t=1\/t=2:=by omega
      rcases hv with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx,h'⟩:=bc hj hx (by omega) (ad (ad hmst)) h2
      obtain ⟨h2a,br2⟩:=bit_and.mp h'
      obtain ⟨bst,bb0⟩:=bit_and.mp h2a
      obtain ⟨_,t,ht,hct⟩:=hs (x-d) (by omega) bst
      obtain ⟨hx2,bb2⟩:=aj hj (by omega) hd hmb br2
      have hf0:=fb _ (by omega) bb0
      have hf2:=fb _ hx2 bb2
      have hv:t=0\/t=1\/t=2:=by omega
      rcases hv with rfl | rfl | rfl
      · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul,show x-d+d=x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx,h'⟩:=bc hj hx hd (ad (ad hmst)) h3
    obtain ⟨h3a,br1⟩:=bit_and.mp h'
    obtain ⟨bst,bb0⟩:=bit_and.mp h3a
    obtain ⟨_,t,ht,hct⟩:=hs (x-2*d) (by omega) bst
    obtain ⟨hx1,bb1⟩:=aj hj (by omega) (by omega) hmb br1
    have hf0:=fb _ (by omega) bb0
    have hf1:=fb _ hx1 bb1
    have hv:t=0\/t=1\/t=2:=by omega
    rcases hv with rfl | rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x-2*d+2*d=x by omega] using hct
def pf (M d b:Nat):Nat:=
  let b1:=b
  let b2:=b1 &&& ah M (1*d) b1
  let b3:=b2 &&& ah M (2*d) b1
  let b4:=b2 &&& ah M (2*d) b2
  let b5:=b3 &&& ah M (3*d) b2
  let b9:=b5 &&& ah M (5*d) b4
  let b10:=b5 &&& ah M (5*d) b5
  let qa:=ah M (6*d) (ah M (6*d) (ah M (6*d) M))
  let l19:=qa &&& shR M (10*d) b9
  let r19:=shL M (10*d) (qa &&& b10)
  let qb:=l19
  let l10:=qb &&& ah M (5*d) b5
  let r10:=au M (5*d) (qb &&& b5)
  let st9:=r19
  let l9:=st9 &&& ah M (5*d) b4
  let r9:=au M (5*d) (st9 &&& b5)
  let st5:=l10 ||| r10 ||| l9
  let l5:=st5 &&& ah M (3*d) b2
  let r5:=au M (3*d) (st5 &&& b3)
  let st4:=r9
  let l4:=st4 &&& ah M (2*d) b2
  let r4:=au M (2*d) (st4 &&& b2)
  let st2:=r5 ||| l4 ||| r4
  let st3:=l5
  let f2:=(st2 &&& ah M d b) ||| au M d (st2 &&& b)
  let f3:=(st3 &&& ah M d b &&& ah M (2*d) b) |||
            au M d (st3 &&& b &&& ah M (2*d) b) |||
            au M (2*d) (st3 &&& b &&& ah M d b)
  f2 ||| f3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma lf {c:Nat->Bool} {j g d b:Nat}
    (hj:j < 2^g) (hn:¬ pt c) (hd:0 < d) (hd':d ≤ 19)
    (hmb:ae g b) (fb:am c false j b) :
    am c true j (pf (af g (low 349)) d b):=by
  let M:=af g (low 349)
  let b1:=b
  have hr1:Run c j d 1 b1:=tu fb
  have hm1:ae g b1:=hmb
  let b2:=b1 &&& ah M (1*d) b1
  have hr2:Run c j d 2 b2:=av (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr1 hr1
  have hm2:ae g b2:=ad hm1
  let b3:=b2 &&& ah M (2*d) b1
  have hr3:Run c j d 3 b3:=av (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr2 hr1
  have hm3:ae g b3:=ad hm2
  let b4:=b2 &&& ah M (2*d) b2
  have hr4:Run c j d 4 b4:=av (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr2 hr2
  have hm4:ae g b4:=ad hm2
  let b5:=b3 &&& ah M (3*d) b2
  have hr5:Run c j d 5 b5:=av (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr3 hr2
  have hm5:ae g b5:=ad hm3
  let b9:=b5 &&& ah M (5*d) b4
  have hr9:Run c j d 9 b9:=av (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 hr5 hr4
  have hm9:ae g b9:=ad hm5
  let b10:=b5 &&& ah M (5*d) b5
  have ue:Run c j d 10 b10:=av (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 hr5 hr5
  have uw:ae g b10:=ad hm5
  let qa:=ah M (6*d) (ah M (6*d) (ah M (6*d) M))
  have h19:ak c j d 19 qa:=qe hj hn hd hd'
  have un:ae g qa:=ar
  let l19:=qa &&& shR M (10*d) b9
  have ut:ak c j d 10 l19:=oy (p:=10) (q:=9) hj (by decide) (by decide) (by omega) hm9 h19 hr9
  let r19:=shL M (10*d) (qa &&& b10)
  have ur:ak c j d 9 r19:=bk (p:=10) (q:=9) hj (by decide) (by decide) (by omega) un h19 ue
  let qb:=l19
  have h10:ak c j d 10 qb:=ut
  have uo:ae g qb:=(ad un)
  let l10:=qb &&& ah M (5*d) b5
  have uu:ak c j d 5 l10:=ba (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 h10 hr5
  let r10:=au M (5*d) (qb &&& b5)
  have ue:ak c j d 5 r10:=aq (p:=5) (q:=5) hj (by decide) (by decide) (by omega) uo h10 hr5
  let st9:=r19
  have h9:ak c j d 9 st9:=ur
  have ms9:ae g st9:=bm
  let l9:=st9 &&& ah M (5*d) b4
  have hl9:ak c j d 5 l9:=ba (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 h9 hr4
  let r9:=au M (5*d) (st9 &&& b5)
  have hr9:ak c j d 4 r9:=aq (p:=5) (q:=4) hj (by decide) (by decide) (by omega) ms9 h9 hr5
  let st5:=l10 ||| r10 ||| l9
  have h5:ak c j d 5 st5:=bg (bg uu ue) hl9
  have ms5:ae g st5:=bd (bd (ad uo) ao) (ad ms9)
  let l5:=st5 &&& ah M (3*d) b2
  have hl5:ak c j d 3 l5:=ba (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 h5 hr2
  let r5:=au M (3*d) (st5 &&& b3)
  have hr5:ak c j d 2 r5:=aq (p:=3) (q:=2) hj (by decide) (by decide) (by omega) ms5 h5 hr3
  let st4:=r9
  have h4:ak c j d 4 st4:=hr9
  have ms4:ae g st4:=ao
  let l4:=st4 &&& ah M (2*d) b2
  have hl4:ak c j d 2 l4:=ba (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 h4 hr2
  let r4:=au M (2*d) (st4 &&& b2)
  have hr4:ak c j d 2 r4:=aq (p:=2) (q:=2) hj (by decide) (by decide) (by omega) ms4 h4 hr2
  let st2:=r5 ||| l4 ||| r4
  have h2:ak c j d 2 st2:=(bg (bg hr5 hl4) hr4)
  have ms2:ae g st2:=(bd (bd ao (ad ms4)) ao)
  let st3:=l5
  have h3:ak c j d 3 st3:=hl5
  have ms3:ae g st3:=(ad ms5)
  exact bh (qf hj (by omega) ms2 hmb h2 fb) (bo hj (by omega) ms3 hmb h3 fb)
def bf (f:Nat->Nat):Nat->Nat
  | 0=>0
  | n+1=>bf f n ||| f (n+1)
lemma pa {c b j n f} (h:∀ d,0 < d->d ≤ n->am c b j (f d)) :
    am c b j (bf f n):=by
  induction n with
  | zero=>intro x _ hh; simp [bf,ai,Bit] at hh
  | succ n ih=>
    exact bh (ih (fun d hd hb=>h d hd (by omega))) (h (n+1) (by omega) (by omega))
def aw:=Nat × Nat
def le (c:Nat->Bool) (j:Nat) (s:aw):=
  am c true j s.1/\am c false j s.2
def ld (c:Nat->Bool) (g j:Nat) (s:aw):=
  le c j s/\ae g s.1/\ae g s.2
def uc (M:Nat) (s:aw):aw:=
  let b:=(s.2 ||| bf (fun d=>pe M d s.1) 174) &&& M
  ((s.1 ||| bf (fun d=>pf M d b) 19) &&& M,b)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pz {c j g s} (hj:j < 2^g) (hn:¬ pt c) (hs:ld c g j s) :
    ld c g j (uc (af g (low 349)) s):=by
  unfold uc
  let b:=(s.2 ||| bf (fun d=>pe (af g (low 349)) d s.1) 174) &&& af g (low 349)
  have fb:am c false j b:=
    an (bh hs.1.2 (pa (n:=174) fun d hd hb=>pd hj hn hd hb hs.2.1 hs.1.1))
  have fr:am c true j ((s.1 ||| bf (fun d=>pf (af g (low 349)) d b) 19) &&& af g (low 349)):=
    an (bh hs.1.1 (pa (n:=19) fun d hd hb=>lf hj hn hd hb ag fb))
  exact ⟨⟨fr,fb⟩,ag,ag⟩
def ps (M:Nat):Nat->aw->aw
  | 0,s=>s
  | n+1,s=>ps M n (uc M s)
lemma ox {c j g} (hj:j < 2^g) (hn:¬ pt c) (n:Nat) (s:aw)
    (hs:ld c g j s):ld c g j (ps (af g (low 349)) n s):=by
  induction n generalizing s with
  | zero=>exact hs
  | succ n ih=>exact ih _ (pz hj hn hs)
def bi:Nat->Nat->Nat
  | 0,m=>m
  | n+1,m=>
    let v:=bi n m
    v ||| (v >>> (2^n))
lemma px (n m i) (h:Bit (bi n m) i):∃ x < 2^n,Bit m (i+x):=by
  induction n generalizing i with
  | zero=>exact ⟨0,by decide,by simpa [bi] using h⟩
  | succ n ih=>
    rcases bit_or.mp h with h | h
    · obtain ⟨x,hx,hb⟩:=ih _ h
      exact ⟨x,by rw [Nat.pow_succ]; omega,hb⟩
    · obtain ⟨x,hx,hb⟩:=ih _ (bit_down.mp h)
      exact ⟨2^n+x,by rw [Nat.pow_succ]; omega,by simpa [Nat.add_assoc] using hb⟩
def qh (g size M:Nat) (s:aw):Bool:=
  let ty:=s.1 &&& s.2 &&& M
  let ua:=af g 1 &&& low (512*size)
  (bi 9 ty &&& ua) == ua
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pg {c j g n s} (hj:j < 2^g) (hj':j < n) (hs:le c j s) :
    qh g n (af g (low 349)) s ≠ true:=by
  intro h
  have hh:=beq_iff_eq.mp h
  have ub:Bit (af g 1 &&& low (512*n)) (512*j):=by
    apply bit_and.mpr
    refine ⟨?_,bit_low.mpr (by omega)⟩
    exact (bj g (m:=1) (x:=0) (by decide) hj (by decide)).mpr (by rfl)
  rw [← hh] at ub
  obtain ⟨x,hx,hc⟩:=px 9 _ _ (bit_and.mp ub).1
  obtain ⟨colors,mask⟩:=bit_and.mp hc
  have hx':=bit_low.mp ((bj g (by decide:low 349 < 2^512) hj hx).mp mask)
  obtain ⟨hr,hb⟩:=bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))
structure Block where
  size:Nat
  red:Nat
  blue:Nat
  tailCode:Nat
def up (s:aw) (next:Nat):Block:=⟨1,s.1,s.2,next⟩
def as:Nat->Nat->aw->Block
  | 0,code,s=>up s code
  | h+1,code,s=>
    if code%2=0 then up s (code >>> 1) else
    let p:=(code >>> 1)%512
    let bit:=1 <<< p
    let l:=as h (code >>> 10) (s.1 ||| bit,s.2)
    let r:=as h l.tailCode (s.1,s.2 ||| bit)
    ⟨l.size+r.size,ap (512*l.size) l.red r.red,
      ap (512*l.size) l.blue r.blue,r.tailCode⟩
lemma al {c b p m} (h:am c b 0 m) (hp:c p=b) :
    am c b 0 (m ||| (1 <<< p)):=by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e:p=x:=by simpa [ai,Bit,Nat.shiftLeft_eq,Nat.testBit_two_pow] using h2
    exact e ▸ hp
lemma oz {c b j n a d} (hj:j < n) (h:am c b j a) :
    am c b j (ap (512*n) a d):=
  fun x hx hb=>h x hx ((tv (by omega:512*j+x < 512*n)).mp hb)
lemma bn {c b j n a d} (h:am c b j d) :
    am c b (n+j) (ap (512*n) a d):=by
  intro x hx hb
  have he:=(tw (by omega:512*n ≤ 512*(n+j)+x)).mp hb
  exact h x hx (by simpa [ai,show 512*(n+j)+x-512*n=512*j+x by omega] using he)
lemma lg {c} (h code s) (hs:le c 0 s) :
    let z:=as h code s
    ∃ j < z.size,le c j (z.red,z.blue):=by
  induction h generalizing code s with
  | zero=>exact ⟨0,Nat.zero_lt_succ _,hs⟩
  | succ h ih=>
    simp only [as]
    split
    · exact ⟨0,Nat.zero_lt_succ _,hs⟩
    · let p:=(code >>> 1)%512
      let l:=as h (code >>> 10) (s.1 ||| (1 <<< p),s.2)
      cases hp:c p with
      | true=>
        obtain ⟨j,hj,hv⟩:=ih (code >>> 10) (s.1 ||| (1 <<< p),s.2) ⟨al hs.1 hp,hs.2⟩
        exact ⟨j,lt_of_lt_of_le hj (Nat.le_add_right ..),oz hj hv.1,oz hj hv.2⟩
      | false=>
        obtain ⟨j,hj,hv⟩:=ih l.tailCode (s.1,s.2 ||| (1 <<< p)) ⟨hs.1,al hs.2 hp⟩
        exact ⟨l.size+j,Nat.add_lt_add_left hj l.size,bn hv.1,bn hv.2⟩
def qc (g rounds height code:Nat) (s:aw):Bool:=
  let z:=as (height+1) code s
  let M:=af g (low 349)
  decide (z.size ≤ 2^g) && qh g z.size M (ps M rounds (z.red &&& M,z.blue &&& M))
def aa (s:aw):=∀ c,¬ pt c->le c 0 s->False
lemma qg {g rounds height code:Nat} {s} (h:qc g rounds height code s=true) :
    aa s:=by
  intro c hn hs
  obtain ⟨j,hj,hv⟩:=lg (height+1) code s hs
  simp only [qc,Bool.and_eq_true,decide_eq_true_eq] at h
  have hj':=lt_of_lt_of_le hj h.1
  have hvm:ld c g j ( (as (height+1) code s).red &&& af g (low 349),
                            (as (height+1) code s).blue &&& af g (low 349) ):=
    ⟨⟨an hv.1,an hv.2⟩,ag,ag⟩
  exact pg hj' hj (ox hj' hn rounds _ hvm).1 h.2
lemma ac (p:Nat) {r b:Nat}
    (hl:aa (r ||| (1 <<< p),b)) (hr:aa (r,b ||| (1 <<< p))) :
    aa (r,b):=by
  intro c hn hs
  cases hp:c p with
  | true=>exact hl c hn ⟨al hs.1 hp,hs.2⟩
  | false=>exact hr c hn ⟨hs.1,al hs.2 hp⟩
def tz (m:Nat):=∀ x,x < 349->Bit m x->Bit m (348-x)
lemma tx {c:Nat->Bool} (h:pt (fun x=>c (348-x))):pt c:=by
  obtain ⟨b,a,d,hd,hb,hm⟩:=h
  let L:Nat:=if b then 2 else 18
  change a+L*d < 349 at hb
  refine ⟨b,348-(a+L*d),d,hd,by change 348-(a+L*d)+L*d < 349; omega,?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL:L ≤ 18:=by cases b <;> decide
  have ht':L-t.val < 19:=by omega
  have hmul:=Nat.mul_le_mul_right d ht
  have uv:=hm ⟨L-t.val,ht'⟩ (by change L-t.val ≤ L; omega)
  have heq:348-(a+(L-t.val)*d)=348-(a+L*d)+t.val*d:=by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using uv
lemma sym_branch (u:Nat) {r b:Nat}
    (hr:tz r) (hb:tz b)
    (h1:aa (r ||| (1 <<< u),b))
    (h2:aa (r,b ||| (1 <<< u) ||| (1 <<< (348-u)))) :
    aa (r,b):=by
  intro c hn hs
  cases hu1:c u with
  | true=>exact h1 c hn ⟨al hs.1 hu1,hs.2⟩
  | false=>
    cases hu2:c (348-u) with
    | false=>exact h2 c hn ⟨hs.1,al (al hs.2 hu1) hu2⟩
    | true=>
      let c':=fun x=>c (348-x)
      have hn':¬ pt c':=fun hg=>hn (tx hg)
      have hr':am c' true 0 r:=fun x hx hbit=>by
        simpa [c'] using hs.1 (348-x) (by omega) (by simpa [ai] using hr x hx (by simpa [ai] using hbit))
      have hb':am c' false 0 b:=fun x hx hbit=>by
        simpa [c'] using hs.2 (348-x) (by omega) (by simpa [ai] using hb x hx (by simpa [ai] using hbit))
      exact h1 c' hn' ⟨al hr' (by simpa [c'] using hu2),hb'⟩
lemma sym_of_decide {m:Nat}
    (h:∀ x:Fin 349,m.testBit x.val=true->m.testBit (348-x.val)=true) :
    tz m:=fun x hx hb=>h ⟨x,hx⟩ hb
theorem ab (g rounds height code:ℕ) {s:aw}
    (ok:qc g rounds height code s=true):aa s:=qg ok
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem ul:aa (0x1000000000000000000000000000000000000000004010000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=
  ac 210
    (ac 98
    (ac 136
    (ab 6 7 10 0x15e7d42bc9f0c715e30827c27d4d16b13660cf931c19b53c9b89db0e2764cc53c99936af98efa8e88ed0ed266fa95e3821d366cc19032bc744744e5c0a0dd53c396b5a3e39629ecd8e9ad657bead48fb30475 (by decide +kernel))
    (ac 115
    (ab 9 7 15 0xa117329e23e44c6ad731e71ab77d836a43a29c84e5d113b0c32be998d593b64c4e58377da901e98630e60c768f635664c66d033064db825a9122721da3ce73df515f39e6a43ac638fab9ea7a9a949611a92c23b5b71ab0c71033a6a685093715f6a5752c2cd844c7e503276c383d98e3ada70744a696174d4f1c113327644c50ba2af8835c13f2d393764c53ce98c91d11c118efaa72c1bbe30e14f60de716126e3369489c89c94f4a58373c3b5b71d311313947c9b8e9a9ecd8e98f39068ed6ad5f26ec9831c4e4e7b82a7875a3e4dd8377c9b1e429e12915f7d453d4d795736ac53c5358714f2d6356af8a79734edf574c6ac61c4e59b79c66c57dab7d5a91d335635674c6ad7326e2e61d6e9a9e1134e4a793718774c61cb09a979c7966c3ac9d89dbce2e627640d4f13b44c9bb56d3bbe29e30e79dc11ab19b79da91d13ea12929b06b823a2336f3b52e782024e4b08a6b824785cd4d3825847966c41acd9f56a5df4cc3ea272a7b8214f705cf1ab42e252f389cb6ed48e08d48a78fba666a53926efabbec195e3821da27666d4f2d63ac2a942224202d5844dab3a69d8e9ad610377ce9876880bce74d731133a6a7b363ecaf08927c44c8196b20d15f8143a681bbe1da3ede766c5ccd58afa511d353d9b2d6fab5214222412983461df574c7d5e77041d3835c173c6ace983b5ab1011d37060d1d37e5a70d59da4dc7d4915d353d9b77c74c74c74ddf12979e0d0e99e753c53c89abe945f56a43564493ec983b45acc394f7d461c74d4f13929ee78e99cf64e0d704326fa89d8af18729e8184e54f3ac44c53d031d64dd93835df1d11ab25185e0d0898eb4a2fac0a40a7d5e711323edb88988994f40c29e9d95e0af53ceb77da960cc1 (by decide +kernel))
    (ab 9 9 18 0x1290ed6ac3e5c10f906acf9704ed815998c41da1da94b821f24ec112252e09dad38768f972dcd8644b21e4751922e64ec73d6b0ef61c2d461c7d98eaf87d863abe0c73756b1a961d1f26e7c81e4c198e1467786398327c2d4648fb1030c727c4db3611e31c186ad9ab2762e680cd4ad65189b61cc1a3e0c31363ca6e768648c38c3b567c8c39a90e0ae62064cd8726eef84a40ea818eb69d731f6352c387ca6ed58ef928b52c19da57ba21271274ec1da9d98331c2d66e91f0d49c179cdb9cf53d295cc3061c13753b31c3b4778dd4a58707695e2d45cc3c83b4b50f2ef98e1ba1da3ca52102b8294942af84a4c19429bbea30e10177c79c8fb52af8af9a90a330e80ae641a7dc69ce79872beb98af9873eed49f61f63065ccd48b99a93ed5f0d4a76c39f21ab61c53cef8b5356b981e5a93eced0778649df3a643274da947d870ef064b9a35672c64bbe3ead4a3e432814faa26af8508a795f6a4fb66444c3a20a127c80b826a55f40c40450880abe1920c71d42a942352c39deb987343a250a9ee5831d730af0ed2854f70457da93ec0c3a02e89422be1cf3ee63ae60aa1e4fb70430e3ecafc1a3ce61cfbc322e67ddf56a51f4a54d0818ef08f8aa64a9a23e53c9b8e5b0e25213740dd357df50a30a347c9b89d89dae6276d593326e579dab0813653d017442be5cda98343ce36e79dc11b76a55f0ef23e4ec4ed7361c9b8142af9870450fab9a02a7bea0b98d5b0f0e880c0ae8881844d5f6a4cd8a799b09f18eafa030685acc193b61c29e8193b12744d5f11f060ce998e8090353c60c9db0eb98cd8e0b069bbea14266c4f866c4fc1ad49f63a85089c95e142439a90891421de4385ccc1b8218353c66528ae6fa961352578ea30e23ecd89b1731731d466cc19876a4af14f1de5093709b3527dba23521a949c3ec3ec899376ac3ed832bca127ced07dba22be3eda93e4c1 (by decide +kernel))))
    (ac 96
    (ac 58
    (ab 9 7 16 0x444768202e09ba05abced49f6794226584a78ef61c44493ae624e53cb084fb527d8f2a6e768808d4864cfb30eb084ecef1a947cf29275cc9b9db28c3a0b53a62c218779d1f17353c9b9df3b5d10b984dd733b437eb98c19d32e6a6a3e0fb14276ac21d353466d61375c10b51830ef24ecd9ba9149bbbf029229f918709b9da37573815e58c40cd86e96b29a49cfbabe80cb28c5d13f22026665108f9270ed66c2d6fb9d361c2266eabe22222676a6e3a615f49e1b0a6a4e61c9b95f7dcfb9642766e8c389da4e7d8899373b6516a416a3a67d9370ed0a11122d4b58fba9a8fcfa1371f676911173536058c47e6450cc8a126e76ca23521db34857dbf29acc8c9a6e37e57c9b8dfb331892281d69b9736fe314a42263ec9db0e3a6cd875934a313ed83173534888c18fb1869bc0a1998c4945a90ccc626a6055acdd7060d073cfb8eb29ab983bc75ba69d87051f1c13756b8143b4a794d0dd5ae69053c53c8fad6d49ba888a79730b9a9a16aba8fb9d30ed79d6b47c2bec1874d5f64c64d9b0e9b7eb98e98ccb6e79d6b3746fcd59871ab18779d4f0af94f3eed585d5296fd733a6f2c6223e45476ac213b454888a787593b5cced0ed586510eb0619d70283a66fd733acd5c62444226d49611d1307348584b9b7e60cd58898c4ed161161286514ddf5 (by decide +kernel))
    (ac 68
    (ab 9 7 17 0x2313ea1ba325151d11297048148ab521de6496a1735ac5ac535d3306a791f11f2025a918830e89b562d653cc3ba637e74d937444ecb598321d64da93828a9ce047cc392726edfb3279430640cb529a3cec981cec98cdae66e8b56643ea6e88f96ab0b83188206a79131e7127226d59dec3844c9d9de16a93ae627218644dab3065ac44d3b13b2d6d489d8dd66c1b631c9396ab9a3e14f2e620644cb9a9acd830eb9b7e39e29edb9876ac834c3a3e2e63828fbce38279c61c705e747c53c619136acb9a9ab588999b23118e6fd731731731bf44c6361c30e47cc316b3bc61d136ad3b16b1c11c15cdbf20d1e58c5ab20d106c16df9069e56ad3b3f2c98a7844e0d47c1c14ed1311379c3823cf01c1a8fad60f2c626191f16b2767784f85a8c689b5641a24e3cb2c89d89398636e052d5731c1089c1a7e53b2e63ca835e7118bcad5b26d38e0b06878a791f0cd8c3a766a5136ac44c44da95ac2063adbf118a72535ab5cc70583077a316acd48584ef7046ac3bdbf5cc1c14ec93b7e60c21b18c9389f462f2b566a51364ce70af20541a2765acc998313f349136a537744ed (by decide +kernel))
    (ab 9 8 16 0x6a43ce43d371f513b24e0af3ec8f93b39c27c79ce598335657a6ee8b5276831c509da0ed284e7404b510113920211f29e808c92847056109d9de47c9bb522c25ce053b4404202f29df352769151111a75ce051d114d4043b4949df3a6b0bf31e8fc9e509b9da26e585bf66423e6fced12979460cb9880a9b02b831889484e5994546650109da2ad483064da7229ad490109b09b2bc6a54d4a41e494a2ae0c1a30657c4ed151a92e660c53cb9a767683b5ab19b462352b5a3e1a95acd5a9acc8508e09ab6a5370df90164c6dd6b1156a416b1896b705291151dab0bea6e8e0857ba24045ace99933561e53a67e5938c4b0918b82879a91a97d447a9488aa026d86e99216a1873745347d9c160c404202e8880beaef96114f6a4405c11d338243ad49f6c9a521f574c2e65ac8fac2db8e896177ce0829e47c7db065ac8759374453c9d96b7d5a9454e71189421396fd0689b96b7d5c11372022766484dc9b08c4b9ad660d0f19213b5cce726e19239cc19f657a72e88fc9f52023243ed395847d43bc1878156b30687861d6b47c7d860d4f2d673937745a93b47d (by decide +kernel))))
    (ac 90
    (ab 9 9 18 0x36c74cf28fab821f5704e8bbe7384627cc1a41a32640ac1c62ef8639870ef97331d0110139c0c756dc10879df835011ced3b3221e462462e09f63ca6a48c5df05cd337d5c139d293748350c95f3066a411f19957cc71a92bc77ce73064786fc66464ddf57cc198e35673c3566fd93306ef9ce4da0208786ace7986af93729e46277a0646218640d293068f841a1b70cb4e1b6e58e79e75accda0630e252f3918b560ef61cf38938ef6ace7ab6618c3a661bac195e3564a42e6f38b9918986d583be73dab8349bb26d398339dc1047a4e34e60c4ec6acf398660c8f43c21e5ccc391e4ecef26e33661c18636d8772c36c8c461d2723124e61dab0f29cd8643ceb5a1b1e53bed5c6287986d393b3068f84ec53da743c1bad582b66191e77b0e0479dee5823cef69c9d8779b61de4ec3bdcb1b70cae610356c6a5ab4dcc195e08f5cc5cc9d9de1b660c99a3e4dce7744893b413b3741de8181b641674436e1972d8728d1f11e1031e743dc1077b0edf83bd8774411319b40d8726e30e4dd338c41de36c99ae613926722b0e4de1972caf0745737944e5c139c891871ce1df39d3b284ed12915f3968a89d9dafaac21da1832e62c26491e778734d49da1f4fb1f73ea1f63bdd3094961352252b99da1f460cc9973225c106aced6a4226c1844e0d64c745730a14cdc177ce70c19a947c43c76ae65846ac61c74c6ada939d330c38f9a1e0f9a1e44b36e69d31332266ada947d990d49da1dab08fa934c1ae08878e71da5842b6d398320566dc18c5df01738650f704d48d49ce8985cdc11136a51f1cd35243248b06843df78c5c13ed293754d (by decide +kernel))
    (ab 9 10 16 0xe68d59831ceef8758e715ee09a908f1ce734d4873a3177d9922213b1d430e7d49b8ea57ac2050ca26a4e89da13b1ce284a303bd1fb9634e0fa61ca7b96e6c321871d5d13ea57ac2648b09371371d4139115150aa1e53820d5c6287bbe6a4333189f54e5291291297d53709da1e276e89f91bf276faac23a94629a4040aa88a2a382664665f50999189f54a5c112ca1d744fab5221d40ae88745ab40b18bbe6654d0efc0a7d56120d0d4b065cccc8e0b0e09f4cddf8146a42c26a414c57ccd936ef93e99bea888ea6385094d1995d46646654d0555d4a30154a3744faac2648508d3c626a44548c529704e88e8894b82462705df352fa8e99990fba52e083b460ccda66e08745830e0b0699c62ef89650eba225943ae8c324b2945f56a54d0a68808ed744551d126efa874c9b94f2e630e5ccc193777e1d1df3cb1885ccccbca0aae09a9864fc8cc9377d4755d48c43b4a6861d5b1c179c61dd318777e1d7443eee988a9d333279dcd0ed706193f23363cedf89491574df558422a2a8b09a904fa66ef89d96b33635230e66ddf4cdf51d5112bcdd (by decide +kernel)))))
    (ac 98
    (ac 212
    (ab 9 8 15 0x2191b71a753c4e42d68fa2258587774f884a5e7060d033564f8c92523565845fcc39b73ce949da0c22751186474c9399b0c961c192c3bbe79c35660ced2be43239624e4328fb36f3b3211f60c47ddf39e0c744c758fb0ed1b73be61a3ef3b4e0c77444ea220ef61c3ed7f2be3be7cc3b4618eb6dd1f3ce94b9a0c91daaf89996b66c325871cf3ce2d661c8fb6e739df7c60d5d43b48a83a8f91cb0dd744ed4e427c3a88a8c22751115f30e66c66c3749f07d13627cfb4447c866dd13b4ee82844f9da4463d30407961ddd0e88f2769110af8f3b4e66c79c44c5784f8af4cc75bbec1c1a36f1e827c57b0eee98273c0a0b0b068f8d593b306276cc88899316b22218e4463d6dd2953c2520ed4e5b760c864445f13ce22302b96bf89d96b099b3247a4a5ab0c725277c889cb85d4f66c7c43bdd30a6861a724451f77456ca7887ddf47c49c77ba60c34452966c4a447c77ac223e26677bbec189c911040d117052914f23ecc8639149f747ddf4ed870939b64a447c3e5ab047c7793e768396db9da89be2cc8baa050793a677e2958440c29e3ce8a53331c6ace9b0e808f91da60826cc718707914263a02252618ee828d1f3066ae053e418ef89da9c86089d11f34c47caf1872c2778818f39b747c6ace99de63834d1f1de36e1ab21cef31dcb4455f15f2fe3563a6c3a170bfb5664c2c2a7894afec1bcee08cd8d589ca7635674c3049c84ea22585335ad871751ab4e5830c3a26336f3841a9cbcec1afe2fe44c6091106096127233688cb2a25e74521ab57cb598315f16b2be7788993e99c2ec9bbe35674c61c276c39820f230d3960c0f213e6089d222afa6611377c3bcafba62be5fc9c877ac2c186089d3a60f22264f89d77d335adb739df5 (by decide +kernel))
    (ac 204
    (ac 115
    (ab 6 7 12 0x3ba29ea69112843b4819871923ba74466dd33ca3a60ef26e3db56fa93316a11f2661dd5cc9d95f6adf53b422a4a4998768cd97f26e4ec26c3dabefab565a87a9c9120faa024e87d1ab224c1 (by decide +kernel))
    (ac 211
    (ab 8 8 18 0x3241d410e2bcb53e40f63250310327c5a80dd1ed1f33681866d1f26e7585aa7607b40c4dceb276d595b2bced224794e6815e3da9eee84ddab0ab02929129454a1075192137224509dab0827c7c93b22436c57c948af8aa4f8ed2847c43b59b1d4734b089d9037c4c95344047c8448a13b44a25d60d0a1774404b982d57319b2e6509da1422bc4f9f63e6051d4c103087d07754f1f6814552849f0579da093ae70299b3747544445440c40cef0c910357c9b98747c34c3750326e4f906a052d427656c7c43763116ad59da41a3e2f28ea579120f947c9b86ea5241a8c42b6ee9298743acc395b814752843e43a84dc8914276ac235674c73cefab6089734f8a3e53c43a22702bbe3cee687d9137c55f0c961d4d0774e6a054e4a1444c3 (by decide +kernel))
    (ab 9 8 16 0x9f64d370e793e1f6bfa4e206142ba9116dd7330e5343b4888769114dc3b4445371111115cc81a9edbbba0ea4e40ef705f50ea888f898707db56bf8c386e8c96dd1f0f919235630e3bdd30d59da23e3a8c97c5f553d4d66c4a464815e7796132464cb514f2c2509da3267d423e3bcc91429c88fa9ac38cd89496161c0a131c94a9ec981f54f06398727c753042d6305028ea0c140a3aa52bf9f61f12242242fe3a94260a6e0551393ea439423364dc47cbf857a6efa8cd97330e5fe051d51172c10e127814755fc29e47c29e509da23e3bcb0992dbae61829b87d90108aa2253436d3928447ca69922d5874ec3241da40a7c8818db40a5a912e08f29cd40a3ce815f51291f2ee94213b23eee8ee8751dafaac21924a428464a3e36e3ba79d031034a5c11e71dd7047051f77d4d0b9a023e4224509da1e583483522bea142ee81f23b4a16dcbfc0a3a982219734e89dd3ea4e43a81848348a860bea3ba23e4cdf531c3d10cbea8145527c704e6a7250a220b514276901081a9a648750a6831c9b912284ed22299bbef880f979d750f3aea2ea53488b970cb9a0f99e77360d0751924061d7442847360d26e26e2ea8fb6eee823d4d07544428c28c3a86393727c893b5f10a116a13b1429c87c982534404184a13b428511734f88938648a13ac778c70a14dc22a7796aef81d4c11dabfc0a0ea22a648939373e4112f89da0ed1f2eeac202256b9643e60543a2023e63d744c179414f5fd4d1270f91da9b85fcdba3e3bc9b9429c84dc38281a9e39e769420c753cef4440638ef5ac750c726e4f9da1de88be21420ea284c1405f56ad5f (by decide +kernel))))
    (ab 7 9 11 0x768f90ed2729d822276a9e4ec3b4888769114ed87099ae63e43ec77a764455f0a79f230e18eaf9dab085086093e03049f3b461bea88a6ec98ee9f527614d6ac3e25842853760df5060a6e53c5849bbbeeeb267390e8c3c0a5845cc47ddd3e453c9d85086093e9b89d86189f4dd613b44e43a3028ea8886aced0ed86461cf3bba0f3c3aee876c327e59339da7 (by decide +kernel))))
    (ac 90
    (ab 9 9 17 0x9c86eac226e6acb98808e5afe818225870579bab0a72d38d58875ab3ea9b9730bf8eea1e448a13eab0b267685ccfa88fbba6e8b99ab534f90ed3ea1834e447c87bba535a70d59de44c39e44dab4dc43ae89f13f27d876a663ea80b26738744f8b0e3ea2517442e66ac7c8b99b648a73bba7d56161e0509c88f9ab27693937137875d13e2704835cb1cd1da4a54d0ed0ed8f528820664d613b453460c77d33202c99cee0bea47a43a29b0cb8218760c4cd5f0ed4dc6fd6122927626ed59f177df5375756a415f1128f83baa78eea0557c23ce79a91ab794734b9ba69d9428a9f211509d9bf4543ca9db26878f29a92fe2fe6a5934dca13b447c70451899993139266b99031a735618734e21ed5a72f29861d16ad3b23c1331376ade564ca13b45cc6aca1064df137e6ad5f06191ec38608d391eb98a13b461cdb454ef03b5ab57cd397f2d61ab3b43ca6a4ed4cd9319b1a72e615ecd85ccc757cc3821e36c23dab39eafae661ddd3e423e4dc77869cc39ab5cc99c0a26e61c998fb0af6ac9b1a48143364cdf11f16ade5224ed4e435223e448c3861cad9732bda708957c8f4e51514d057c1a284f285cc5ccfb2bc8f9da9ca526e815b057b56a7b366ec1a72c1870c9bf173814734865e540ad5abe30e326af8b998720516b1cd6ac5ccd5ab657b4e0f2a0639ad58e098e186f891eafa7276829e356afbcac9876a72948f28ed1bf1dac3a7680899877c3edf166d4d031cdb1466e933252099899b56afbea808d589b099866cbf93b2befab56f291276a7216b61c3367d5bf356af8fa8fab9e16b775d35cc73cdf9d34ec7d47d5cf19b0ef6fd874cd1509b1372841de15f3bd39794891e5139374382f29f6948af87d9d34ec5343ed3b7e515085df537eaf86ad5f2ea948f2a7680857c57c9f0f2abe30c7954f66cdd0d5bca5349d9de089bea356f2abe3ca9da0220d5d40c18359b794fb4cd9339d99 (by decide +kernel))
    (ac 138
    (ab 9 10 19 0x1611ab336585990d398343c7389f09f1ce7d5616a469cc1844c3eae791f3be9db7e1cd3bea69616ac23c9f66447cfab52618445871bf3ba7d44cce75840ed7353b69c774fa81864ea22073ae6ee9f5586051d119b30e60cb0beabab522220c33a60e9beacd863abe99a2218631c73826666caf1b73a63a6cd9bf31c74ce78c5294e4a1664dd0c3b4e3564cd5f08fb6e57cc392928405573411e768e71f6f8942a687d5f16a4c918708c5d35cc91561774585f50dd0af9a7444774f90dd324774585ab1a72ff029da508768c92243ea9da02e691e835614328c1a8f5cd74453cbf95f7d5e507d0f94043e41994edbf35660ccd9a70755fc4f840cb9b7e34ec18949616ac1d59b3bc1d44fa3e769421bf3265fc745069dd61c49c879cf0ed28436caf69c7d3ec3a2af8fab0637e6dc4458711164cc1a662452fedfa5230e9d81f63b506ab657906a1d15f814c30fb1da9db4e1da40a998faa52cd9ba37e83453df515f13961c7dbba41a30e47c7dbba3561bacd8cca76faba673b8221f61c8752287d9f73a72cc1a0738666513759b0778e72843e839c9dca2964dd61c18760c9d8a194466cc3cb276ba3028c99a730e21e39c69cfb1131f22d6738738af057ac224e2bc7527c7dce79367db0f02bba3a274c5cc745878742eacd89db0e14f66cc3a2233623e3bd875acb085ad83396bfc0a33633627644d7f814142898c19ab3bd870e99cb81561945f56a4c1 (by decide +kernel))
    (ab 9 9 16 0x1613523e84a4791a91cd664b08fa6086a4e098244860ca68eb1830d5a9a1936fcd5beacc8faac2a7a1e27c4a43e26ad0f664b08ea4dc7ccc19f520227c10da3e3edd13ead485ad18b6e6accd973664352c399b1b77d56126e3a95e3321ab30639d03584c90d5bca11e53cb09924043f2d389bbea33280b821d181453c9b9617d5a9069e59173945e517f0d5a055cdf570440a2068fba27d5a90fab826a447cf288fca20c65789f0d598353c7949f7d45fcef9e58c5d14dc36eee8ee9f54dd611d4c12843527c93314d40477c4edb72053266a5733363269b9da20238276ac20c31465acf914d4cc2243a2d3b52324ed050bea80b321271271831275cced7445cc60d0f77424e1037350f60e1969c8742e660dcd86460df56a414d8c42e664bba7d55b0faa6eb589d90283b53b7350f21922b7d5a960db7049ced266e88f2933382ee81a930d5f56cc18f899935277d6b29e352998e09833529bbeac98e68815bf7c4d493b0c1bea9b8a68816193ead4a663ca29a8fb6ecd93a1613befa849caf93730f0e8c39371872be4dcb08b09371832e64eb4f0c89b9278c60521d11f26e21e938b0b0f02bba37e4cc4e4bfc0a40aaf88153b272c38608769118153704ed8327276888a66b0beae080f9774e8abe3a2cd82d72cabefabca0bfa4edf8b5b6e6ac26e0c918293ad61f21377050f3a6d388895f11153c4446d8f947c28488ad6dbbbab982b6db87c5376ad5f1ab36eb5bea118be2a69f51e56dd9b815991d4dd (by decide +kernel)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem uk:aa (0x1000000000000000000000000000000000000000004000000001010000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e5f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=
  ac 78
    (ac 250
    (ac 116
    (ab 9 7 15 0xa291574c0c966487ac2192ef8325613be9bab613756d4f0514ad192c087594d2b618e26e514ad0d327d3b64429e29e75abe0eb53c1dea6ba639a64ad63223255b15b16b39e18ec9a1e53c4f85ac31e1b43c34d3774c1154ddd33253b665bf1873be22adb8af8afab61f33a630261ddd4545cc699dd5156b17f21f5cc31d874edbf6a422628a69a3e4ec4ecf38dfa6e15e4ec79d6b47d91199352e98648c89c113730ed495e24e4ec704ef9a92bc9b93ead8348c89372bc648e74cc3a69d933199352648898c395f74c37e4a5cd1271ce61c94b5264a8aa7b363220d2142af98e21c37e21d910d3326d4a6e1a63529b8875142e666d4f14f73426e66d4f6a4c90b0a4e5143bd3b1b7352ad89d94547c22a36e8f94f73453da93244545ada916b34c34d934dc9f0454c0a9ecd8e09373be09b66d4f64cc8840d4f2d629e5ad936a4999cee58b08b994f034b7e9d98e3746485ac9d9a610f336e68eeb5274cdb1923e54506db7e29a332644b09a913734d6b29ee981925186489f34dbf19339e34ca7ba69da2a1cd08fad6d488799b0aea79920c088a3c86444eda947c3254f17308fb5287a8a3093e758515a90a295a1156dc454185df396322dbc0ad493e11514f5d46dcef91561c5d4e58c3b6e456056a4c956da7 (by decide +kernel))
    (ab 9 8 14 0xf91ba26e3759b07794f66cc90dd0dd66dc16042b464829ae994f5ac56c9994f57c4dc704f8a6629ae994f66cdd0618eb1de3ba9b8e99dd2e63ba9bb6eb58b998726e3bd3b11f10f1de3adbf0f91b73acc757c0c9454eb1373b430cdd0c33bc45474d9326673b3650b3219b07793766c8a48a55b26edb95a14f66cdb9ba9488a8dd15a7cb2217330e9d861dd30b98e726ec08455df11586c39c3acef74d876fc4ccad8778569f2375d36dc3be6fd370c9915a1743adb9baa78c9877cc961d1f7756b09f16b47c284e993b3bcbf8778534fba3e3bdd361c514508585d32ea6ea6e1e730e5151f26e1873ce77d1f4cce70ef19330e8f8779271d361c74c4cce764ca11d327647cdd53d9b0ad0ed3266dc7c8cc9b71031034ed87094a9ec985ccc9a9e7593331ca10dd19b514c157c37eb98a7afe2fe53d9b0ed26647c14542edba053b463942af8508c919b5d46dd6b11f5fc3bc8f93364d370819332ea6dc3ce47d0ba9e5ac99b26509cee5b5213b6fc22adf8ba8c999b664dd53c284648e09a93046ea261ba1d60dd3acef455d317329e17303b95a3759b53ceb17533215a324e7b024543744550f1d6a7a7615a15a74c5093b6643a6c38ef9cb64c375f36a421764cc3861cb99d6f9b52648322704f919314f7cda9375755ad1f0325150c911f30cf92b4129056a3e7c5991456a4c13b439c5acc32768a942276192ba9ba9b8d4866d4526e27cad0cc9a92b40f2ba9ba15a2296a47c9429b9861de58423e53c5d4ef5cc36e8f845515a3eef8db9dec38779cb1f177d376a4c956da7 (by decide +kernel)))
    (ac 162
    (ab 8 7 17 0x74ce93e23a670605030cd3ae6c88898939a630c18693ba6cd8df827d931cf5ccad11513b47c455f111521d4528fb5264822a9d86389f09f3259304f98e325736fc79c39e8aba630e09f64ddf19304fb26898d3ae6e78c997379c39e325736dd1f66c74c6dcfca0547dcb19119177ce5b0674b9b0c81911e4ad0f88f8b4e878ccc0a509dae886499b19b0e791f43da773422a56d9b704c887359b12911f66dc13225683ada711539660c60ca784fa3ecdb02644734c889f39613ed38e986d89f1ce8f95b66dc13a60d01cf18c60b4e30e3a6e688fae664b3229e43ac38ed08150f454f910f305a928432443c4f88ab4ee6887b8205cd1f73502a1d325a93a5dd (by decide +kernel))
    (ac 138
    (ab 9 8 16 0x1f10c943ae88704cc8e79991751d3664e79d20dfb3274992fcc8a192f8c320324d38e96fdcd064864b4ee6be2cc8744cd9421735346fc9bb9660ccd9a70c9745cd6a41d2cc9297060d0dd1b73366a447c9b8db9cf0c1a1ed3986768e728418627cdd1ce3527052930429ed48c09834dcc888f8c0a6e3c8d38af98e47ca78cc9a94dc739427c853e4511f0eb53dcd01f6d3b9e9b89b8c1b6e69d1f19b2d623ed3869d9b2846e8e753da93241a913b6653736c2b64dcaf1a747ca7b361427c874da739e3363a6d389db7e6d9750a7b36031d93915bf64453c1b6cc9cf69dcd7e50f1ce23e19b1a54f1b734e66c4dda956c18474cdbb9a14f73da94ec9f09154f1731b739ea78e7b4ee6b3215b2e6e788f9732b6d3833634eb9b9efca9ed499274bba0c30a21863a4dd7042b474874a6e2523ba74b9e1830eb5cc9d9d2252e8b6ec88e08748dd1420dd1d2ad91f0c326647cb5a9e1cee9b6eee81ba29e39ca166d330b58c96dcc3ab617f66c66d3b74dd109b9f239a648648e7285cb15b0e94dc999d30649d211f4cc9d88fa4e2661d5372b41ce638ef28434c2849bab64ec1d65687394214f324e94cc7766c7341b61f63749f66d335fc4ed876fd991d139630e30ee8b0618739e9db3613b0a119237473a9ecd8a78efa6ec089b94f306db9cf16b39ec3bbad488f8324eb0a1192a6ba60fb1d63a677cc32843be86d0f73464830c649d6a7b0639e3526e81dd324a166443da947c21e7c8eb0eb03254d664e7986508c09bae9a7638273c28464860cfb0c18a21e4c31427cbba9b82b479049d4d1994edd309dba675866db739e3ad8373436c36d3b1f2137306438c19730d48d29d98e39d0f0610cc9a91a53b27ddd13b39a1873ada9324e904f95a12736c6984ecd49ba4f98211f2764dd990ad6a4c30d312730e61847c6306330ceb0fb30e3ba1df61ce7ba275b52648191775a927c6a4c93a55b69e05 (by decide +kernel))
    (ab 7 7 12 0x21ecc9a90e6b326a4352cda0519b4ecc1ba2774f91a93a2205664949a91d4c12847742764dd9b306e68d493e74873619064466cadb32a6866d9935299c0ae8819313b3e51f43da701868f9f2c882b6938adb4f02b32cd866cccab60e69f166d9947c6646191f53db7774dd (by decide +kernel)))))
    (ac 86
    (ac 162
    (ab 8 8 16 0x14d0e99bf82c61c34dab874e79831a9324664e0c1a19186472cd39cf706050dbb9a69c27d9b0d3986df8d48d4b4e2e613e75b7e64bf237ef88f89a9745151f90e986439b0c843c698c76ac34c77c9d97331dbf834226af9731cf64447c23e73cd349d9b815c11cd6a418edf8797c434c69c34d9b27240ad49821de4dc8f8f2e89da0e97340c90ed23e69c3ae8b5221e31c8c4e898234c1b73ec73c61d1f34e0566dc118321e050a2b0298e1cd1cf40acd8f21d4d3645291a926e356064a9ee99d28a834c3c9da0cd9da69857c61c9bad657869b4ed49d2ad83a66a4d361c1d26a4db5cc5cc43c7cd373b434e74b0e9d86983ac9f3b55f0e90609421e469c3c9a676b368f86ac8991f31c3a4e888f94f30e11361caf6a4c90e99de22647da9304704c89a934e1c173c644e79d2cd83b59b47cd34a5f5 (by decide +kernel))
    (ac 210
    (ab 8 8 13 0x3364328f8fb1c1432df8df98774cf8869ccd93b53caf93737e74cf8bea1d337469ce995f0df9833b46489d9cb306d4a9e2fe7dd333ec1f260c769360c91843c9d633629a7d4e5ad633661d836a51f0a10ed6a53774486449df93e234ee987c4c76fc6a5d109bb7e0a157c4ddcb4cdf55844e44f8758f233660c9b9da11f2764dc7d8791a960ced3e43a2d4874cdfa9a7d4b0be264823c898d4913744ed1d1076ba2d484edbf3a61dae8be27d829efaad60db3b5d109dba201a54d6650eba27d56b7c42d68143e274cafad70e8eb7442be74ce5ad6fab528f83b5f11151da1da47df56a53730475 (by decide +kernel))
    (ac 258
    (ab 9 7 16 0x26e7d5613a21d218613e1d59b4a429e618619d2d3b820e9856db71d361cfb26e7cba23a218e1f624e7794f66c53cadb4e1863bd87132c32e7b823a626656c4dce9a7666df50ed745b74a5911cd1c161c73c39e69b4e32218e69ce7b3661d4f77434ead8ad9defa866cc1a6e13b30630677a9e3ac09f69c61ab6186c193b1d630b0ee889b853c6161ce88cd9a70db1d634c99b0efaac2d4828c30b9a4dcb98fa9cb5fcc38e68e6ba217374c4dcadb9a07493e9bbbe2b6a7bba2661df7cd5b0a79d629e4dd611f23963e4ef74cf8beadb84cc8fa9a1d230e7d8ef4a45fd3b66c7d4e089b9c10e68c109393e4ec9b9a6ad8154a12769991f6dddd0bf9d23e426e4f83adab31ca10db98747cf899219213e0aa6394299b9615b5ac9d8bfa6e6445fcfb9cb0c93ad337455f1d30e993353c9d84f87723e93b3624e31d5f05189f1f54ec56cc31853707d93e36c57c9393712726e9d9a6bf830475061a6e0e90e927c61ab674d270c74ec6164413734c75074ab64dc0a2ad9dec886d8ef74c6443bc75ba630b0edf84ed3713b0c753c5853723eb99f111f0c31d6a787c8ef10f10e75bea1b63ac47cd31dea68638d34edd303ac61beab986089b8e934d5b1272764dc534ef74d91077cf8a9a8f8648e99f632223eb9986a78518d31869b874cfb17330e7d51f4edf369d99 (by decide +kernel))
    (ab 9 8 16 0x39ac88fcb5270436e69cdfbf20a7b4e6ddf9775610f8819274dbf073dd33a5a7185f986415e4ed5b1b737e31d5f04789f7ccfca4e36e276cd873d5b69c1f2dbabe1863e67c4e9a76dfa6e36e8f8308949373e6618f91f33247ccdd061093b7e69ccd9863e40c2e78eb23e6481d59b375f953ddd02d6db9a756c69caf99b4dc3a43acc90fcb366ea9e15f0c94ed4f2d666d1f77443c9b91f29e1f353dcd0d3b9a3e60eacda9efc9c16fc69cb5be306b3215e34e698c39a716b0b5bba7c4e9b0e8fa9a30e69c73469cb999b30edba3e16b6dcef9cd3a63a6df9a70dfba6e7a6e9d84ec9bab63221d2e09f14cc26ec8b7eaf86fc5ac1853b1d65098e3042b66fc8f9d30eb206eead66e88641d4eb6a4c953c56ca786e866d1f3b53b1f14ddd10e88db9a76a4c8a6e2b6778d58c31dea7a5235214f26ee78d49377ce1911f2664dcc88b5899b36a78adb4e1b75ac4dc73d9b53dd31913a6186a79376fdf915b1913f2df834d6b30ee99371914cc6fce989b9862d674cdd53d99585f5 (by decide +kernel)))))
    (ab 9 9 18 0xcc81d6b5b32fa8ccbba382665331d45ac4ec3256b74429accb362760b995f31d995ac3326a54f66df50553827d4864e09f526c3bc1f553c9b39ca321938235628df52bc07389f2be638a79332bdd16a4e09d694b4a13e30c1d61f13ba5cce9b36cc8ea4e41542762a98e4f81f56dccdba6949832763326a49d922a524f874cc89a938294a72619ba35214f0aaee830d5b4a409bb3706ba20aaeeabecc9928a84ecc1937454a284ecc1a2a5149bb4e15b26efa89496128a4dd911d45fc2c23a94566c5d43a27d5a74dda927c584d488abbe5cc5853b28a14534af39b71293526dca2bba28a129644d4a2a6944a43cb262526a5736fc4a59b53c3ba66caf0f29b89d86a54512908fad6b0a2a3e819b814fab5257a6e1e5a70a788a94540ad388abbed48d48af4dd831371a92bc3c93e619da5081291291e5d11293321333a647d9b53df51993226a5dd454dd13925251437e37e74da773469ddd106b827c47043759914533273bba15f276e0991745390949ce43ae883ec5151f39ddd13b11f5adf56a5151f44a41133eae78ef66c0d387502ba2336fa8a2bba47a09dbe2e8c3a7d4eeb9eb9b321136948f8ef1133baa28815d13ea9484f8e795e9bb520519f553d990cd98334e578e89f553da909c9a915f17313756da71d1089b7e69df53ba2e6774455f56dd6b11322a56c6a51f3a62269b8d4a66cdb3302aea2721d626ed58e9a9a0ed3a6a7b3632211f5341cf53d9b83487475beaf8ad6cc8cd96b09d9373ec3ad6b22a22653ced7444ecaf89b8e9a9ecd88a91f5adf56a414f3a675b5220d4627d96b70529694dd0e89dd3749482e673bba1defa83bdf50a34e5d10fab5248a8c4375f5705294547446a46a51f774455f55147d1d4c1 (by decide +kernel)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem uj:aa (0x1000000000000000000000000000010000000000004000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e5f33dde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=
  ac 166
    (ac 212
    (ab 9 8 17 0x6acf3c1a4b21e75d6190c51733366acf9a8b14b9a09393b10db368f8cd98339c94bce6285fc40d1f66cc397311f22637e27ca797f3ecc3877ae686c69cc39278a460c36ea797f6ad0dca2f9a8a0db90db4e509f61f63bd87454f8c3a1ab834516290f888fbce29e47dab66c79c79c4cddf64cdb83154f114c365ad1f6ac79d7f39c3ce3cebfb262fe7c5b712cbce42ebf83154f133c368fb6ed5ae63bec3c3afa866cc19131e7306bf8fb0df98385e5119b2e660c5cc878b990f4a4c510f19b49d131f72cc1a0a791f37e63ae62d6c3861de73ed28c3a23e53cb9a1b0cdc370685ad7f25186df313b2e63361f35ad0f19b0f9a1e63a760f996a3e68798eb9b7efbc3224e3ea33661c7dc3a5783ed6b31df12171831df79c66c60db712772c3265ccc1bcf0d85fd1377e5983486c17f8ad13965f50f3afe0c1a9e41abfbcf0d8cd9871c160c6fc315835fddf8742d460a170b51b711f944c117f30664ddf875f139da5 (by decide +kernel))
    (ac 204
    (ac 191
    (ab 7 7 12 0xfb7cc4ce0543a1ce3564cd9b7d42264edbf06d96b0b58af36c4fa4e16b73ce744dab266ef824e8183752744dbf1f53ce22b6fdf347c23eb5a6611f10f1f62d4c76fd3b11f0ad04f9822d46903152727c06118a4fa4ef99427d8fa9df0b5c62945f343dab7347d49d86eb360dd40acd9f61753ea3759b44c11e608dd39df1 (by decide +kernel))
    (ac 195
    (ab 6 6 13 0x7d8eb2b60d31f743edb919c328f820b47d9369cfb10c9e766cef11f6fc66c79d029158b5865f70dfc6705a1e23e41623ef98c543d3b7344562b66e82064f8b593b43d5b315270f9a1956cdf9deef9f1 (by decide +kernel))
    (ab 9 9 15 0x40a834d593b64429ed396b27647dcd3e27d873df70df9ba2b66ac8f77c2052846290356c3153b09d9f12b434a47a4dbbe454a16fcef0d31ce31444811263a336fc327198c9c36d3857bbe10e27cd388f7c445449cd59e769cf89df5acad47c39e3bca10f9374182184fb2666286987c88739e7d81ba93a260f995e938c73edbf2661f63e61bf834ee90dc3ac99b739ee0a3e0dd0dd304374e79a69381a4fb31dab07d98e9d95aa7b3637e79ce79069a520d0ad18a20b2bc891822d60539ecdbee20d25986dc17d439c31c608b566cfabe23ba6947599b0faa0547d6b276102b2223efaad619b86c79e2b41623e3ce82ca119120b28593073b265ac32898b58ef21944d3b6fc20b8c49d99b106c62814faad68f84788fad62d69d98a3363e23f221d913eab582b466c39e0b47a4db263368f43370da3d69d1591e6d88ccb5a3d22b73c8f4ed136ac30410e8f95a1824788198a1362bc21d03224964f88a28b5864fa85ac0a50821d029ba2056ad911b77d56b06d94212723c6398a33677a760fca0549d910ef0ef31d3b34a23d4ec4ecc77d5bf56ddf02b4629e78ac7c61b6dc2bc629030ad0d220687c8947c82d0da0520b40a8f86dd1f865df21b23ef3b3611f6dc66c86d9323e3270cbbe9d88f90da3353c49c1b72b462a9e63be629e22647d6b11f4ec47c47c5d4a116a315930c524e89c32efb562d615a11f5ac8931c1471586116b1ab814a10cda2b4368991293847c77a4e0693e42d48f464e193bc8931d3b6fc82cf38eea332331d71599b08a8b58ac82e335ad1f19b47a32715be2093b7e3363f2b5a3e3ad9386c47b0d90dbce2591df0d91377d3b07d15a0dbbce8f9423ce448c51e7056a3182d931e71b6898c586c13b8c43ad6b47c864c50568b595e21b5ac79e2b23c2b4579b6938eb44ddf6ada77350f (by decide +kernel))))
    (ac 148
    (ab 9 9 16 0x1736dc8349395a2d63acdb82d48354586416abac5223e0f28087d6291a72d70ca1e62b5622964cd5914b365ac6fcad9ab1ab5ac47d9b28428447cd58ea1a76ac7d56b43cc515a93bbe11f6ac3bc6acdf98343c43c698fb53c6fd9109f47db707db7e37e6ac40cc89f687914a9e40a5d41e4c53bc03c93edbc528fb3634a17547da70396d3c1a7e57534adf86dc6dd7547c2b460877cdfab66388f84dbbebaa1e10e27c10e3c8a153c1e50f315ab40466c19b79cdba3eba821e93b566de0514f0ef5cc8f8c5396d2c32e68f39bf0e710cad6878e79bf6dd9114f19343c73b4a114a061dedf830c4f90c9bf3bca1081ab6628ad77d270628ad8646fc18ac8b6f148dfad68f86952cc321bf266c09b78a54f66c73472c56b3649c878568df89b15a5ad1f1ce08a8ad18ac8ad687bbe1cb34a8088a8ad1a73146fcd3b9a432d2a1e0ad82cf99cb66c73a9ed582b487b4e1912b5bf0879b75d453c40c40d811e739e604baa1ed398a0ba94687840d0f315a5864304628ad11f1a777d0f0698e71d428c4f98a2b54f6ad7379453c7ccfb8d29cb15b3565cc87b4f028a796b33629ed28d2ae732c3221e39a56c40d731a72e63227354f6acb586ace68df9cf0dfb9a8195a938f98e6b2673cb98df90d9f3734b98e695a81a3e20211f64cd59cf2846048f880b5673cc52052b54f66d458a5c10b58bab5660dcd1bf1156ac4f9753ec694dd0a7b4a60810eb598343c24ed598353c6ac15ed598349c49d0369c30440ca127cc51130fb23ee581ab26702b36e69f5029ef9c32879029f6d2834aa793331d73704b517307d4b518a0fb0c144c62b5673da553dc139d7f (by decide +kernel))
    (ab 9 8 16 0x3be27647df35fc47c77b0e15a9388f849c8fb3660c9f14210f23ecd98322a5685690f05527c8f983315b70a104498e568a28c518e80b5618e452452df9ab432b59a70dbc52815830f2a053eac08628eb17539ca2b6e0b518aa7b56b987392739e3e66ace79a61ce356939ba14247d150a79cf0938e713e73d132fe5cca7b56a298a3e67e443c738ef9cd49e053ea5ab36e0823eef8c1be6d3828456a2a3be432f988f8ef66d756fc26566c7050f865cf064c79d029cf77d5b10ca0547ce7a9ecd98301decdbbe4483e69d9de2061f6cda9e0af27640d9b77cad6fd270fb062a3e56e1961c86447c8797310115aa7b8223e43c1cf66cc510f2b54f2265cde5026d1f31cc3840c8798a2b52777dab0f291f14f23e62c320a10c729e56a2a2b65cc6fc698dd53c628cda3ebaa06dbb221f661c2b418aad9128786de3147c37ef9afe1bf23d60d0f09b39c47d872feef8314569b747c16a8fb56356bf98758415e15a638b547cc387953b5fc10f47c276df9f75fdc1057a1e08f532a1edf98e5688f8e71873568798af2ae633636eb9872d1f1de1deb9b0e33661c6ad9305791231c628b55cd0f22b5fdcd865a5 (by decide +kernel)))))
    (ac 157
    (ac 176
    (ab 9 8 16 0x1830d4bea15e3ac60b4ab586945cc794fa9a63ad811a5101794e085ac3216a7db26df839aba8c0c0a7db063825fc79416af2a26efb5617f1f6c18a797f6acc569c05a8c136d9343c75a3e0c13022ea305ab0c11f52759343c698322735ab306878fab528186acc18c19335ccc115e0d29f664a0634db70c9864b565a8d3206cd9de32223ecd8644d29f629ecd9f234e1e71f56fcd59f240d9b1730ad1827db4abf9029f50569f6d2b5240a66c3cac99ab21f37e815b7644306db82d5810b564dbf05d4f92b46287d11f18a3bc896ac3ceba877877bbed584a57535615a3142d4779130c877d757e59369dcd0a79916dc0bab82c19ded388a4fcb2616ac0b7efa8206cd8f8b263823145691e912d5bf215a0a35ccc991ebe644c32d290282d619694fab528785a88fb6e23e3be878a36ac7d5a90c98a31a9432b9a3e16a15a1f5a73eda5324c70fa97f64ccd88161d3ead4873dcb1936a472dab11f6dd9108096a0fb1baba8e59df6acc919b2d611ebf2dfb2637e8157f0b597f7e4815a96acc1694e7 (by decide +kernel))
    (ab 9 9 17 0xe08226efb5617331d1f0eb044a3e63bcecc8e6823eefb0e38279c1de47cc710eefb9ad58f39cf6943743adcd0734ef9c131dab1cd79d4f1c147da786460c9383bd2720543c7cc43ceb47ce7b4e3ea77c3ea638638eb77d1f61da90dd1f221ee69a923f4367dcd4a2677c2b615e31cc19bf5cc891ba3e4ef0fb07cb826a5bf07cb826a5ab06a5153ec6a5731ba43a9edb85d5910d399b08f8e0b7e7d8e711309b3ec8fb0e6dd6b7e5a5043a3e43e6fcef11f081b3677b4e41a0fb1de3163d6ac3bc698fb192dba9e062b4a18e73c6291f1e540a735df0c9b5677b4e8783bc63b4eb984043bda553c4cd7339c77d8710f3e2192814f89335cc39e89880ae6ef8f99f13be3e24cd733bc3247591510dbe67c4f3b4a356fa8325a53ecb9a9edbad6cc869ca78a7cb30e840ad3ca234e53c89cb30687c4efa1e53e3d07794f23f0e873d0f2261ce7d87d8ef9a739e878e747e0d0d5bea3eed28628c89de3227d9a58163d0faa8b14ad6d4818740c758dd69d750b98fb69c3ace76947d5455fcc1 (by decide +kernel)))
    (ab 9 10 20 0x2190af1d63e673c2851534dbf1130ad45462bba1c139657a6639e4cce70c10c128469cad219352d28608c915a22a3bca10a11de62901899b96314e7795ab19303a9a626cc534a8fac2a78865b71f33ca454698e0beadf864bba3221f6d2bce19331472c86de7406d2850a2ad58fa8fab266951f10f1a615e31c698638d3455ab1811ab39e1f531d9366d1f2b4284d48d59f564c6a515083518bca878c99f67047d5a91ab10179c7dda95cc8fb4a608875cf0fb6fc22669dcd43c15e39a81b6e34e61cb9b7e34e5ccc3b56779a90db29e3bc3bca79f65fc0fb1d6db9cb0eb69cee9f111321d21d1d4fb1d60d3a02ef81f63a942f2b365fde76647c4eeb529383ac699871cd3ec27c0eaccbbe34ae7a261df39eccae693822ad3b3269434e405995cc41a7e475b26694fa8c99f61014a27c4e7b32b9b6e1277059b53c2ea2eacca1e49c36c27d136dc69cdb893a02c39de24ebf91e9cb3ba7c514b52d582c2d5942314d48b99a536e5fcd4b9673982a2ad61a91a96ac382b0b020fb66cd59c13528a9a54a434ab587c5028775733e30ead68a5a951583 (by decide +kernel)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem ui:aa (0x1000000000000000000000000000400000000000004000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33d1e67d3ccf4799e5f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=
  ac 204
    (ac 157
    (ac 223
    (ab 8 8 13 0xb590f31c66d370c719b2514624a30cc366dd1f0ba95a18e2053ea5690f86ce94ddcd0fb2053ea879370879122ea454a10a11b75d4ad47dc10dba3e43df112708650599331d9143c64d372261933a40b561d3982c30c6988cce726c50b3622b28464b6e1f38147c66515f30e4de0b031da78c59b047a2b99431c9baeadb95a8fbbe021b73cdb93a7caea509288e907388799b31c894e4b50639371cf286513e264818ebac620db43c3e4c726f28873d371151153ec3ecf931d9110f069cdb84db267d9f2454c7704ad53c4dc816190879f647d9103ecc71ce1ce13663a3f0583ecc70c747c73b36436336efb6e18e43c43c63a6ea2c6210f0e718ecd9b726f18a3d7d561 (by decide +kernel))
    (ab 9 8 17 0x53ce7ab608a95a11e5a89498a39a314f8b9ea79f61cd3ea4a2734c93a41925198a2ea39b028c39cf454fa95a08f2e6c385688f3ecb547c43610dca306b9a8fa1e1ce1cd226efa1e034ca118a73c4c647c62bbee6b4e3e631ce7bea87818a9c912284e79cea78878fb1913821823147351896a7d53915a39a0c77350ec1673cf947c4e4794e78ad454087b9a73c890e69d234eef9cf23cb50e791e628a10e7a1e40c734e08e69c140cc72b4f90e9272faa9eaf9376ac61c56c44ddf0b9942585370fb0ad3ac69834c479d20f6628705f32b4c747da71ab13377c69cc3a3e34e61dc1099bbe5cdcf39c1d6ef91f0a108fb4e568d383da3e4ccc570443c628d30e59d231418ae5c2e7393708a826cb564c25923cb569ce918a08711f1f65a81f6439d23e68fa2ad395a63b560e9964fa8b08ad18b32906b56e7a9ecd83ec23156c8a9f6af845456cd59f27da9e25156c8fd28b569b81d2d3a6e8f95a09b88f03eb4e8fb9b2891e89b91f8c453c8f9e5945611df0c553c8fbe2648e78e6a1e21e73c99ae61a735635673a26ef8e09df3e258477dab4dc39d0f83eae0ae67c4455df17322ae6b4e8f8ef9cf3ca47c3e44dc4ddab325751753154f285b7 (by decide +kernel)))
    (ac 181
    (ac 115
    (ab 6 7 8 0x1df1617048748ad1fbea3564ccc97c4324fb191044b220c5325f16ac875c153c77c47efabe213343af8b9e72c64c508890f8b264d8c57051f (by decide +kernel))
    (ab 9 8 16 0x1ba284f88508dd1033e277c7c5cf23d9b04cdb737e6e93e39e77cdf9ab3e264a260bab6e81821b735e766ca11156ac432e69ab73c455bf0c937ef89f61f608f0c721cfb2b43ec9f192192304a139eb9a4e1069f11df8144330d9f17d42d4865df1c140cf8a8adf81b657bbe73c2bcfa8ef9f5305456ad131611c10ba8cd889b5702b8318bbe36e705f11453e222b86d0b9bf8c42eb18c1a46686c38318bbe25738318b7e4a237e58463c62d5c0a11228a508ba88983444e05865cd231432814f8beaad873d911df12bc0ad38f395b6de310fa98a2658644e5f5515c15cd0f10f1d621e31450c620a1645ab062a72e0a6e22a324fa822a508c96fcfb015b188c9735bf132a3d6dc2319961b6fdf543c7cc5143ac618949a68a8f8bea509058314a16dc3edf370428c698879d218e3ac284d3704284142e0a8a7d830c7d4d3192748944e92654a256a2a93b7ecd8734cd84559b186448b09f13241126198a1d218662bea87839a22adfc62878448c504dc9f10e8a95acd8f8a337d40e95148a9276fc79501b363e2fa9928982eadb8578a31b734d1586431466d459643e6cd8e92ea16134c28c69b6e8ac6223d86c86df71f18cdf50cd91e2ea2b48a8c911566caf49c2d469a6e50b561cf0e59cf454a16443240c32bc698c76acdb95a1ab36e8a94214262c6243221f47e879397d5c15cc314734e90dd644508e6a1e3827c4704f88f8a1743dcd322df90c8c8b562c2e086ebe2fa8284dfb9a2c2fa87d8c57c4c940d4f08ac0a37e2ea29a456057361904cb0cc36df8c8a316ac4dc9952ca3f865c13e2fa83ed7522a18e5a818a2eaf3a05225cd39e87858499c0adf8b086498a8c4f8bea9c918828506c6643715b4e1f369cc389389c94d1d687bbee08224c326631c31c2746395a938648c7455bf0578c73148a8578a10ad14213e64a2a9387d47d64318e6291573d4f66d1f (by decide +kernel)))
    (ac 166
    (ac 167
    (ab 9 8 16 0x436e0a3e142758436e690db828f8e73ec251734c89c18342063ecc97c55b015a938e08e0c3682cc30ef8fac367c4e0a0663abe20d704f88e69f131d0f0f8992284eb10eb823f2835910c97c4fb1059423227c4fb39d936fc3828183ad1f0c540cc90db28440cc99f61f643681b0e1f64cce772c2d46284f9bf34c73c05a9b689a1b8adcd2333e286df508914222686dcd3eadfa1e11216a509ce11218e7c87d91f4544a2585cd3e264830d150f9a8a26702ca242ef8902882d152ea57c623e2fa86dd151ce5194208ad0dc1a7e5933e6e69f121b3827c5f5047a0639a7c4fb1c13e2224e74e4b50e710f1ce3ac6d84f8e740c8f3e27d4c557dab0e918a1b782d0b8638eb1453ea698568a118a7dbe6e087e48660b39e898eb1f3142382a29f611e9cf7e4e949dbf0a118a998644ad021c4d88f7dce79f13ec8996a26611223ce7a26628456310f98db2d4995289f334cfa9cf51441a579cf49ca16ac1427dce7b2216a7d40ea15e34d156dc2d5ab286312510c5645f90ad18a23f7d44ce0507cc0a69df32d47cc0b536c758d38650eb2618b05942e0862be21cd382568898d322418c4394213a224944a10c98892d462869942e0a8b06a3e08907528506b2218af88c989d11226620d82d0bb2650889933315c139d9b (by decide +kernel))
    (ab 9 9 17 0x186ef87d4c898714566d0349c12715e3ea81b8232240dbf77d0f1c104fc62f9a0520d40a87887ac224e33687be27d815acdb4e73c815bf21e1c183466c64915a1efb8db9a739f0d96107050356c86481b7e1b61f71a78163166c436ad847bee6fc99a0673d2777c142ad8c97c4105b8241a86d936fc99bbe1924cdf139d5f44c69c1f17d41f6df9ce43206d91226ce0c1a3f29961b8ac8ac4666d912382ef8705bf1370d8648df912f8c3a4867c5f56dd931f540a20543715a193eadbb9620521e2eadb82242245091edb9189f527c30cb586dcd0e6902b22836590ad0eb0e882c8adb721e618db89f21e3247d1b728499c62ef8995bf3eaf8b56af84570d9bf2052191336de1b72dcd105ab643e82dbf13372ddf0adbeaf8b0e10291213650918918c368fc6fcdbc6706b9a0ea7e42847e5278140c349c43cd309b39d918348146460d1150ea508af8a16ae3177c3be26e0b07cd0ec7efab6e0d316af986acf9b4e6fc275b78ac6fcdb9df4ce0515f1bf7cc4a315a3f466db848682c36e48693ab6f9c624ce0577e0d70439c5a91fa1d7d5f166d1f (by decide +kernel)))
    (ab 9 9 15 0x206c88f28965e540ce939f06874881a6e50840a2844fa4e4dc8350369dc10794e98343a58107d95a3be748ba9ba0a32242eb0691e62a062063045ccfaa6e5083760d1372843367d4a126543b06a06e0b6e20640a7d856ce90e93be705035142b464ccd9d24a208908923cb54e4569c140d4f26edf8112619610af27db70e6840d9b49c23d150fa99b40dc10efb6e454648db28c1467051531cad12722a1d4c108f0a626c5198a2052b44789b034889136c98578224c331d730890d281b822e639ca32d53947c49c3045a840a56a4e9c9f643e39c30d0f8c117328e0518a1ce5aa3e0e73a41c13ca9c93620634e36d0f1ce448618fb039c894e50323cb50af13e19b1865786196a0ea8191e6284b2cd96a5087946ddf540c374e7a4e3141128196a56a9e08f2d416a7491220662864993231584a10c99f636c0c6578a13acad0478a1835cf4ddab0d5b360cda2ac887954f605a701d2cda4e1d269d0f26e056a4ecd89bb6e8fc62645750c999b07dabeb9c620fa061c939f6dfc0aad869cfb19b3563ec7396a3154f2050df9cb864b547c1b640c40d5b11f1ce4dc81b566284f8ad861a3e39c818819371ced59125ac1ac883e84cc81abe0873367da9e56827d0f07b39c8187d3144cc9b8449ce18639c2b66acc3136318226311a446302b368f8cd93311246219315a7c9f6348e70891f21f38c59b47d4f2d5c14e529 (by decide +kernel)))))
    (ac 200
    (ab 9 8 16 0x5841ce21e60460456e1973c19b7e593073b36bab7e0c726e5683ca8991f604756ad3b039ce5a3e30239c3151f26ed591237e40a39dab4ed39584f908a85a90bac273c62885d4f04544fad6898c51e518a79ce78b5c0ad3bbe56b021cebac320f639c4f89b0a7b56382738c99f339e6ad1f3740db5cc6ac6ad6b7050f20626e4ecd59ce2ea8143026d93b7cc28c5cc7b1a621e618e76ace78b59930e76adc10e772d1f22453c79cad87db560f96ac1f6d3a2aa7b825685cd1f10356c0f68f93720623e4dc8193e13e72ce76ac1b61ed1f2b610e4ddab1e4c54e460430244a591152c250b56302e78448a10fb79c7dcefa1b73ce7057c72cf9a9f0cb02302e798a142087ab642e1bad39f64cc73b823ce8f8ad91f39e34e79ce78f262a73028509370a147c0a147c9bbce0fb9f6e79370fb26ef3b9673aea06d90e6fd2711369c44c5ad5f15b2264eda76ac8649990db4e64c1a68990ea7d69d32b5635664e1753cad66d29 (by decide +kernel))
    (ab 9 9 18 0x949611d22528f9df1292d61f2b08c39271df42ee59d2a78a28748a791f584f903251357c44c9f1613ec13e4667dad6a78a299b47d296dc5d43a5450a793b584584a7ad69487484edbf585df43c9c82b62e632644a3e1ce2e61ba20636c8957c5cce747dab2d46287394f23e3159b4e43a457c9dac21cd4ec2e63a5450e92c29d83ecb518a2b474a9ec0b4e2c2c18568e7081a3ec0847cfb2b61129db0e60c39c39d5f08918a1129db0e1811738a5031f63154f20505795a3140d2224b518a8fb0e1ba224629ce05795a3154f0f98b9c0a15f0f96a3151f1cf1493b5849bb569c8b98b99874ec0d3aea81a8a20634e9dac20c540c3be9dac2d5abe4dc0a157c3153b5851f0a118113e284c5018ec9863b56af987584ad53c27687423e9dc52b093760db71029f30d3ae639c62a7237e40a206efab6748a6818669df318a578d59f330e85c225a718a698e73a54f5144ec8f87dd5b27615a7cd4f2053e68fc32b082d5610dfa4e61c5cda71ce1ab0fb7cd4d03c889142d58578c70af56df33a42843c8f9ab662a9ea2c52cd9f236e66cc3847cdfae627616adf8e5a660f92d51f66e0516115a05aac2df9871bf30e6dd1f0b553e170a696166c356b0b4e1f661c8f831573062ae647e3305a8c569e0343d6b81619057d3951418a9c91f08996a3154f36eb580c54e57351461cb5a3e272a7b4e07dcf99f2a796a08914211f3a45082849f315f353d450a797323e1397dc44ddf11f0a127df356cb51732260f28f9331f330ead98b02829a939a78143e6939a736e8f869cb553cad66e294a5c1 (by decide +kernel)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem uh:aa (0x1000000000000000000000000000000000000000004000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf4799e5f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=
  ac 268
    (ac 229
    (ab 9 9 15 0x34a734d4839e4dda51e539c6966b914462bf90ea454e457cdf8f9a174e5a5995c10b528a1ab57c739f36940578d29363a87b1e4c51bf0ef97331c4fabe1ab3ed4f26e1369151f2d41e415f795ab3ce5a9ce9c80c757da55ac27c739e70795ab3e6101225e757c4f86acf39127396a9c86fcf389381f6a7a4e4fb56af9b726e56cca3be47edf9870df9e71e705093ed3893bbed58b99130c74ec23c4f8ad98e3bd036dde557c315371e71ab77ce75d5910db847d732bed58a2b0e36e15f515ab30efc8d48ccbce7c4314a7bf2bab9a028462a3e39e1423154f40c11f142efa02d5abe14553c29e47da73157364469c29e63b564d634f32a5973d0b828a6aca153d2766c24edf91f36e0a145457ca78c50d33a450a8ad598706fce95142b65cdb74a4416af86286ad5f405a72fee0aeae6bca1f683444c284fb0e9142a7886d4f6a461c3ecc3a9eb085a87c86a6631d6c99f6103514758c75ccc389da570fb1d65ce3f66d1f734964325290c9abe61c26c6483adab284326afc2e94b9a18a3363aca1192136325295cc07cabe638d215e50851992b0bcad285cc24e39e9996acd89496105aa52b9b4ae08bf96106aca13ac30e9d8db9429988f97f94599736050814e790eb56b9816ad59cf05abbe73d338159b10bb7e6acb58514a11ab3154f050b561397ddcf42eb990ec1ac8b826a42c25ce052590d5b264cd290c5192b0864863844dab1614ccaf31573795a539d4d (by decide +kernel))
    (ac 211
    (ac 173
    (ab 9 8 20 0x4a461c75ac23e2584b986dd73814644cd9f10d31d645281457b36b99617944162725866569469605080c9f3a457c8a532a9e56885d734069c914856a2940c9bb6e2728150bb4a579991a90eb0c736e3ae055cde74a5c102848f85093e62831d5f106abe45466caf13e6991e9de56a5225234c454a118a325613520578db18a818eb0af34cd495a3525087c9a927c24e4528fa06cd8b51a9584454b088a95a0f3c6680caf0af30e0a34e4568f28f91498719b1ec4fa066288096a94b821152b440c6498a020647986af98e27cb50c515a8c5750568c540c758a116a0eb28633066d1f5d45d4c913b31440c5188f8ef66c759422d61b11347a23e15e4f94218e5a853c77aea2d4c97c54d6642d42bc4f98a2b537734644cc919905ae62454a60d704664834cdb82161122c3eb9bca48afcb2248a83502b530d8b09a938223d8fd9923d064b3332c36f8b9e1911ab3145099b145132a06ba866cef284206a297514262ae63330686ad5f14518e0c54e48a8b56641f2d58b5265665275ccc385688f89f37421c11e5cd2727ca13ac27656844c4e51f2766291537434c8998714d49cb506654d49c7582524f9d225277a2a50b361d69bc0ae084f8758d391440c8a85189f3145a87784f9a611349caf2763368195a12940c9d81a6c9a3e4ecb509d9031e4c54e473c2d473c2bd1f1d650aea13e2725a88a8b528416a454a12b6053e591115103192628206af98e27cb505aa02ba8818cd8d347c9d8c911f17540c9d8c931444c9d96a21b11f27719b3608f27ceb28447c648c516a4ec66c27ceb2862b5359911518a2d49d86288a942f285cd4516a1872d4664a14562b5842b44fa6ee68704b089dc6680c30e8a8cda0615a2844f9d715839ec8961914406bac7b0d937734f8a056a5df (by decide +kernel))
    (ac 230
    (ac 213
    (ab 9 7 17 0x2e643cc313e5a87598a9cb8208914216a694628f953c3be5aa768083e93e20627c1e43e89f31539018c40c8713e5aabe3ce4ed4515f5d49b95ac886993b2061034a462a3e0a31a694a263ca5144547594528410fc363ac8f39e8791f3157314527647c1a68a94232447c648a1315611270c52c28f8758a28ba9f6638a297511f27cd30ba9a63aca10c710e28c4f8a13145aa9e02d4db43d135fc795158d30d35d45a8f296114f73cc50a316a28a16acda0615e43c43c790af2845a9b63151f1293ac2b51594f14f31423ea28c54047598eb9b8211f6444ed611911b73363f2b5a3e1c15d45d462bf2878698508b523c47c6488f8c891e3150f31c40c34d1f27c47c18a2d51f27c2d4a136d272763ad9302ea3d98a34d1f1e518a3ca315c143c18a2851f1c143cb09b620227ce08db1a623e638c89610d317546261c1687c563ad730454a28b51453159143c3360d31d6cd91e15a2d6579069f940a3ac8f43c3365688f1d64fb2293a26ef866c053cc7224b564c206cd9426d8cd9a68f8818cd9a632413e32503314336818579b650a4e2055ac1ac42e508dd1928183e83e9426da9e5fd0f2761921926290d942758648a127619231432462942758a78a30610a313b31c691922d48f0648fa29e1f4938d24f8cd82d50f7dc28c6d8b523c34c9393e3aca164cfb102a1e34c5786988f834a9e568326569a64493e2fe77c629462760d364ce7a9e15e9391e10e08f2849f3ad136654d (by decide +kernel))
    (ab 9 11 17 0x30e73c645e714d14d34c77c779019a69d9033cecd866440db7514534b0b4a0db1995acf95d46a59b1913820d30f391f8ad036dc3e30db9ea685341a65ac9bb22f3aea46213b13b34d916de0530eefb7eb984067d91320347d6b26e14d514534b0b4a142ba814247d291c123ef3aea192d29872031297045347053986dcf26edfae6758cc9450eb33686ce0b4a1376dd7507d8cc9453a40c75cd015d45d4a295ac88f29a548ae08454c322b5cc66d031d64ec1a6cd96b07c4fcaea73d6b3368190b831d7542f15ae624e2ea878ba9a631d3b1d6e088ad1f0878c91d68f875a26f88f3a76cc813a31d7516b149cf1c182c2eae09d627682c32423c4f94275b3210353c47d270ba8c89619154f0e095a939f606995acd8878d34046492296a8983c8c93ac2c322a76fcc362d623e0b5a3f22bf30d8c89615cc10e27d0349c51447ce0aea0ba9e54367e50f6441a68f9149f986c9f49c47d0db328985d5c11017e4cc8f2ac29d847cad14223eb083259944ceb77d4d6fd93 (by decide +kernel)))
    (ac 231
    (ab 7 7 13 0x11310db22436cda9e1d22d45aca798a43abaae635647ca797305ce33874ad2c233661c3145691357c9b9610c0be6436c9a9e22a3acf98dfbca79d7391529704815a90c89995cc5cd610b0ae629a31416aa685a9d23154f2c22e6586654a5c11731738fc9961b7c5a5 (by decide +kernel))
    (ab 9 8 17 0x644644f88d59f3322322948eb5cd4d0e918e146648518b998e9d8648a13ad611012455cc914c523148a74840ab59ab57c6ad18a455cc4365cc8c50f2d443ad5821d57dab2d5933e44ed1553cad0cd93b7cd0d9f12c21a664c284eb094a063ac694baa1e25228a5d50f34c63be6b9864432266cd32654a4a10f91424ca9498aa78628698c52be50ac229e8fd736ad4d0585e50b539cfb16118a758274818eb57d0d83aca10e92750d9ce436d2a9e10e8eb2842847398a1290a118a739f6d2836c2d50d9ced2a26a7b5618e21e0a164ce753d3b0508c521e57df343634a645e53e20a79f613b31c6291995e3ad0f23e18a64ce7695615ac050a523a51f11f0e953c3aca16ac31c4a453dab2bc75b4a23e1427387ca9e21d48ab5a526288991f21d0c59144e9d2babca04789d43ca79f234a21e62a522ea25262a3e0d307b1b634d0f514d284eaea748638d2a1e5ac0ab9bcee0816a3a57326e1396ad9130e1456ad0e84e5ab6443153730eb590ea4564c26e9ca2a23e1bf10147d6b1ce3ad9316b6ac15a314eb106a9e3ca89b561a613a73a761e710f6ade50b51421d66285a8ba8f2b264e8c543c13ac99ce8fad6c8844c75889a0634c285157cc47c29e69915284874c511515a06993e2bcad11e9390e98a89b5623e24e3bd3b1b73022d46052744c47c9d88a8ad0879ba39cc516a0db0dd1d64395a15a3142b4dd27c27c8f16a93a26d5c0acd8f38f3a3e0818d351434e456fc9149651f22ac0be623e44c39ca122a87447ca784f9ce2850e98ad589d887862a3e44dab0a13ad750df91f16ac0922aea1a61b63150f11f3ac514ba8878e731436cb544dab81573535c12056a5df (by decide +kernel)))))
    (ac 223
    (ab 9 9 17 0x1cd35228a45485da516b2b445443a4cad28695274056b2d5397045d442e86d9379413e31c31d5f40479418f32a023829cb4a40a3bef39e55d56b6442e622643e79d0bae63368f903735913521cd13298eb98e70c3285e516a2e635235253c85d7331c7396ad2b823220c739ec8ae63561d273c63ae6e69f11cd6a464cb58f99cf66c64cef29e39a15f7cc53d936943ac9db2235673cd494f10335242ea79a6cda4e39e3ca734f8b2639a6956b1cf35247c6a50366c6946a59b3229d8a78cd8eb11f20266c75b2673e170d2be66453b5ccc7074b221a5336a786dc40de739eb9b22508b539dc15142fe7c5a5191115915ae6d28d2b266398773464439c43eb9b0e2e63e43e53b31da50f8b4a64bcab082c25fda581418e34ccd8e76ac835a98741f32845a91998e4ca64832513875a57c42d719857a4e4565d4c723f4a306a1b21b0c921b49d137c5cd6643365cc10fa4e28a3565a9ce8993366c3e53b02d5ab39c3ac9993b31d731135ad9181466c43c6993b1291a6818cd96b06ac9643ac4eccb0d986c996b57d270f931c6ac4b2994fcc36c99cec8bca0dbaea2060ad34c7590f2261a63ac8993e93834cad1031d6af881881abe8090f31dab6443acaf92712744d02a0d13b8f5990eb202c381d6404c3119a3e86c8098eaf8b509d88f91528a11f27c9d49c1d68fb0e3327e44ed0d93a35647ca29993f289a1e618749011de33621eb5a3e1f243d3b31c40c9d82849f44c778915f947cb56443f28f93b3cab0b260baa1e2ea584d30babce3270b88f8eb1e742e878a2a02d598e61c43edb86987588aa1e63b5621e3ad87815915cdcd77d4d (by decide +kernel))
    (ab 7 10 12 0x15e2be8184ea3edbb221ce53c5fdcd39e17312734c758508c539d4f0c71ce4ec15a26c5089f6dd0347c15a0ad87caf11e1f24fa4e18a2d4e744ddf063862a3edb94f15f73409f374c716b1f72d68188196b7ccaf0b5b0239ac988f8c50e92854f34c40c89887be664cb577c81532b9eadb820c54cad286e88a9422264ccb514f73dc114f1cf44c7055b0f3a268f919913456d288985084498aad919a3ebaa0573599 (by decide +kernel)))))
    (ab 9 11 17 0x5d4c39de49c9d91f66c5d57f04cda539cbf885da57e42bebf8af97f23ecd8b997f29e73b56f28336748a12fe2be45650b56cc85cc4055f6ac66460c266b99838ada539c49c2e6d5b4e089b5660c2853385ddf66cbfb83028ccbe2023d5f21e5fcef928a3e3066dd4f66c3a43364ea02df9f13221df0dd6dce78e6873d9b8a5ab02d6517e429e1d293b3714b7e7cb82a28db99b093b2223e37456ca2df856b56128a3ecd887987128a3ecda770292886ac99ca24a29dc0a648d388fb3646647c7dcbfb9669e0508fabe11f119a1b20595d1f31c8966c24e43e0569dab8c437e352314c3b9634a142ba8c566cc97c40e769437450ca2df843c22b28a4edf89d96b6dcefc0a1f7049d5f7dd5b1271d623e4edf315b12744dab77e058c5c166449c8798722b5fc3a48ab6e1ab57c29f1eb6e3565d46fd875fdcb0db9870b51f661d4f2fee5847db7115a3f79d7f34e0a2b6eb5847db75d415461c9b96a9c815e6e88198e47d6b5fc75b7f18b326a41756dde740a1752b5bf1b78a5910e5afe40a6ac2d47db4a26660ce753405a90f1cedfa9ad2c8a0569377ccc184e4eb56c61c56c9b8c098747da72fee5c0a2d632649c8193b29ebf8808fb1ba3265ac3a8c98b59a640c8157330e56a8a4542038144dad626649cc19f611f61c2bc4da1e49d5b0d321e24e69cfb53c26d372051a50d32b702abe8096a9cb7f1885fdab0c99cf5acb995b3565fdbf073a9e5cc9d85cca7be6b595b1811cd29adf8c395a37e734c8847cb50752bc56b0e9c8f98eb2337357f6ad458a5c14a60d (by decide +kernel))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem ug:aa (0x1000000000000000000000000000000000000000004000000001000010000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479be5f33c5e6797ccf4799f0f33c1e6783ccf0799e0f33c0):=
  ac 166
    (ac 90
    (ac 195
    (ab 7 7 12 0x26cc560ce98568e956c062b56c8a9e4ed73106c323065844e4b98ad745ab1d169460ceeb5210e27c3b8e69d122943245215b0eba2d4a4e2c2744d4936cda3e34e66cc19de1f626cee8d49dd66c3be86cf9c3223ed3ab674c56d3b66453cbf8e699b3a639abf9f63bc112c88e68f9bba1dee98e9c0acc8745068b0bf2cd849dcd865a547dcb (by decide +kernel))
    (ab 9 9 17 0x3be3a664ce79a947c73cd482845695e3bddf040de71f941ae78d595e3ea3f2d597520d3f2d2a4ee6815a74dcd49e0547d9b56c85c5d5e709f18ed5906866e334370c9f573d0293b1ab2bc87ae639e302695d3043da71f373dc11c16957304a44e8ad912c98d29a939eb9a3e0d2bf221f0285d5d304a5ab5d4d2ae657a3e326326cc840d1f27c79c5cc86d14b26ef8c9ba687a26d387d50db2673c66df31132c234e3f213ae7b368fba639ec18c9827dab34a815a772c09f15a4559374c73c0ee26e1f6ac79c8a5d320d43a139706293f26a5dd21d2eb0cb268f8d499b0d4a3e694d5ba60eea728f914a3d86c47cfa9f987c3a27e4d4a3f0cb26adbbe93b9a16143c738735a71cd40c27c7350f1cec9864ce7b4ab0a3e3967cc2bc2ea7d51f43c64ce77043a6815d10af3a6fc8f39cf3e70cb4ab9983073dd31cf47d9b11f72c34a452c99cb47da70f9a2939ee0b0618174c604d28ee9d31a73a64e8e7c32c9a3e302adbbe1f334ac9ac2938e7849ce7c327751f306d4beeaf835306b4a12708774cf3b3612774cf3b4e1276ac6adf3049caf13694bcee586acf3b967cd837357f08f9123ea5fcc517f72c3eae08fab52c18d48e98e0b5660c705737d460c704c0ae702b4e18e60ce58c99cf21e2c24a5ab396c89a90fb15b34c3148fa061f639e7351f43c1a956c31c879a947d930f99cf4a44e481a3ed5abecc86650315f6ac57c356d3863c2e79cfb1ab34e878638d496169d031ab1f67383e6d3887921921c363ef05abeef843da733234e0c757ddf8a5e75d51f64cb98f98b0b56c1b82ee830634e87bba7d4382ef9d35cc74ce764c352432e0ae660c60441ae09cee9b9e18a35230260cb982b4870750c24fa266298e3521f543a50b823ea60477473df54e4c539dab10f0fbb82e787dcc76ad1f0e78f99cf56d8111335221d644d4922b8294b56015e74bbaf99ab39ee09a95152766d4f (by decide +kernel)))
    (ac 167
    (ab 8 10 16 0x10c9ab644cd9a936e35269ce99ab0d59b77751f04eab613ae9b36cc8c19b71ab36ec89a90d59b7775992b40e69c13bad5a061d16acd49c160ca10a10cd8ee83a9a96ad5f30e5cca10e09a9285830d39ab57cb998733619b30efb96160cd323c61060c3db566dd9119136ecd9a91e43ec604d48af973306ba8cdb3250826c3d8af99b1c160c8731c792b4206e09a93321e4664d49031d4c10819a956c64cd4ae623e43a61da974c04f90f40ddd47c2068fae61d6081c3a7d5a9302af8569011d6c38879031d6b9ba6081b226a60d0afb6e6a5f507d95aee8fa9dd20d3ba7d5a95cc3ead487e4fab523ad73332332c3ba6adb4e10e17331c27d033ec5fce99a939dcb0770775cc382c0843c4fa4e1dddd47c6046058709f0ad13e1dd1f49dd366c2ea1a766d8170430261df56a583274c5 (by decide +kernel))
    (ac 195
    (ab 8 9 15 0x745a91a97743ba62b9639622a14662bbed58b08e5ba26a486ddf60c4546284e9cb09d0c572d1f49c19149c9d77c2b4205604d28d29e56ad273156109498ad4ba61a7396f281f643cc5694ccba621e1f574cef1150e7c364361f969e2b74cc31368f8f988a88ac330d9d366405198662a3ee5b9a13a18a6e90d8e898182c664c0b3633609f28cc517522a568604cc814c794165795a4eba693bbe09b47c695f93e61d166c3ada722b0690dbead4ab621e3a28f97f09b09d56ddf15b66439ead8fb9df60da94ec744fa9a90645b7352454af1d6d3862b9634a644e884544551f775a94ed73 (by decide +kernel))
    (ac 125
    (ab 9 11 16 0x6445155f0adb22322d5bca39e34e578315cb6ac43a57ba6d283ba60d5f87443a864c1abed2b5219335673c7057515f352a2bba22970447cafc1a3366a54574464462810e629cf56cf3b36040cc547de70af8af6dd5b69c56c8fb9634ed5bca33674473c4d98a11f744ad2313f218ae889b30466ce88e895a57b4ab98c886adf71a774d990e5ab6336e9b4a0d339ea2857dab39e74c6ace9a1ed38d586388a95ed39cf1150c713b28cc51d1274744c16dd910d39cf31c744e58b09d173cd395e15a1d4c16957381408756c8fb2628a18e62ae615e2b45149d22a31415a454206568772750db2693ba60bf98e80849d152b449c5ccc70c710ebf98ad581dd374454ad18aad85089d15e0aa4f89b47db7013e4e9828f84e8ad09f3155b1cf74d270f9a4e3f2e99e75fd9b08a502b6e6adf7094863abe629452fef39cf145020534a56a4eafbee5fdd17cd8307483c95a0f262a3e24e36e6a4cc89391f64c9d05511f21c6398aaf849dd30c71d349cad07b1ab30679c9b1ab3064398abfb960d4ae660d29043cbfb826a54540415e43c93906b9e8a95a15b1a960c86506a2974c3a660d2779d75106ab641a28b0cae660dcf02b64fa4eaf874c8a4eea1941adbaea8f90684d722ba64530dc32e784edd304f88747e0b1f91458a4e7c36878e991f72d9313b32674c22a462e9a052b55b6649d028c5528430c2e647d5b21c3b93a07730c356af91f2fe43c871e4c569dcd (by decide +kernel))
    (ab 8 10 11 0x6286289f3759b56c64c5d5cf0c56ac74ccdb4a18e275b75cc18e8f863a0219b35260cc722a5688f8c71d330627c69c1e5d313e8fa4e4e83ad1f09d0ad94623e4e93e9398aaf83baf9862862bbac9a3e0ad18ac08ef17513a04e8f23059b49d1f74c7748a8c56ac18ad5879ce798ecd8315e70865cf47dd308ac56315ab69d730d2c328143f28a5b720b2457e502b4e2eb0c914b524e8639270fcaea814d2b4e56828a478c21b739e93914b522ea24f029cf69c9d09d98121c5cc73d1f3be13b23efca0586da71e4c560d0f (by decide +kernel))))))
    (ac 238
    (ac 167
    (ab 7 9 14 0x6a46a4356664a10f9b366ac894e5290cdb221a72d42b64e84a48fb265ab36cc9a9064ce7a5234e1edab0e79ab47d9b64447c4ddab336cc86dd9b515392c230664c2e68fb326dd7537410e4e4d4abe382c18c191f04e86127da71830c747c34e664c382847b6acb50f294a722b660c13e39d390ead591f5859b31466cc888f84dd396ac47d9b6642e6cc9b75d4ad (by decide +kernel))
    (ab 9 9 16 0x16a1ba9b86660536e8f81b72b42b45ab328a8cc98ab08b98e798722417339e2e673dab47d91173326432814736292e6d5b82948ad9733563e63cecd83a88964ce79ab102ae63ce73d9b10db9a73dab2bcc3a3ecc83e674c606032e6e096a40a6dc518c70f3c065ccb56657520533231c73d3711f18e4dc1d49b8db98726e3c95e7d873d3709b95a7d8c0902b8238230e44ba28f8ad81d4ad3ec3ed7305ce052b473c9b8af2251f664b54541420ee5a87947c1840f2dbb029b84dc610f22c26a4753ec1e41843c9f616a1e43aa3ec398a9cabe102b4ec89a90e7851b56af9870d49914a464451a3e5aa723320892d5a70e798769da90628892d53907db6e73c23e73cfb26ed383edb703edbf604e787d9376ad910605ab0db8f2c99f6e0abe0df9cd10db9ae7abe36e69cdfb265ccfb1730fb23e39a77dab57c4dc4dcef91f57dbf2d59902d43c8754e59103c8753ec8fb8220569da91a70e69f6e7873cfb6fc326d3a3e1e569c73c77d936fc4a2df9a947cb5665872b5150ef9d357cdb856ddf0c50fb30e56a5216a43e7ddab47d910c50d39f656857c5cd87314dd0e6a1d1a78a5d347dc11a70ad8fb23eaf98a3a66dd730e69b73ecad665751a739e6dc2b62b657dab314315b75d5614ec3a427294889066cd588a89d64c56d8757dc1087a761132b65cd0f1154e55f664d49d25a85cd993522e66a40dbb266a4fb57cb998715b15b3eed58adb6e40a6643ee57b6eb9b369ca526e8b999b13b61c6a58309b8ee13a1371dcb56644dc1ec9b9429c89b8309f6b087d8ea6a55f31545 (by decide +kernel)))
    (ab 9 9 17 0x16a051b561469d983584c518213b6941f6af83edab3069b87da768a95a1014546a428cb996a0c72b5010610f213616a31c51b0209b31c4f83754f30e47a061123026ace78f29bab618e28d1f3141f65684496a8aa721ba272628ad060a8a8082fe809a93046a4b51a53524dc704d4b0e56a2a9d832663abe3a2704d498a10ea455ccdd3525a8f29a5229704d49821a9454ad05697316acc9a95d434a6dcd5abe61c1f62e628d1f57cb56452983406ae057451f22a0771e41e5733066288089cb06274604d589c9a960cc55155f08f873d9340447d156fc1de47dcd0ef0c095a2c24ea3ed38c086089d64c604c9b525850174c17537469c3c98a8fb56063b2673dd30808c522ae9b4e202202b0880a8a455bf5cc4546acc50879a96fd1361c5145cc39ed3a1e62b069d8c18ba8c757c0cca7293a8acd82528f91557c4543ad7311561d3b2b461c11f87d8760c2c29385189c94511f5847961d5f13b13b10327d270eb47da73141d340ad3a764eab60eb0ad13a879cf18a9d8a2856a2a1611734e514b6e73c66d813155f1cf1872becd8c388a95a15a276c398a275a756c302f390fa3f6dcc38c38a28c569df360d3711f26e06e86acdd77ce7a7230e878d39cf30e8fab630e3ce6acc3b4e23f48ab9b9e9bb363826a460873d612fe9b88a8c511547c22947c8a4c57455b047d2979ce78c726e1374a48ab7eb98c39f743a914d49d160d3957c6fc3bead91f2fec398304e51f3a6c88e911f585a73529d96a13913966d9109cb56356cdb3227660d75101199352199284b50df9ab23166c2e6462d5b365ab321812e6cdb826a4e918294a8a0e09a974c6a431c818eb69d5b2050b53521e42d53915a3052926ed5abe0772053e661d5f2e6ad89398739e39e9c9b747c0ad2d43c85aa72305296ad9b0c09d16acd49c160cc553df5 (by decide +kernel)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem uf:aa (0x1000000000000000000000000000000000000000004000000011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e5f33c5e6797cdf4799f0f33c1e6783ccf0799e0f33c0):=
  ac 181
    (ac 110
    (ac 219
    (ab 8 8 16 0x1830d5a1e6193910f3ea568a7939316591152028648f50e8e6c322658659b7945cc226d58afafe5cc304304c553d01432fa828456c1a2722722b54f0e90c315ac0a1e5344e44554f0e943e0d814436d59bf17374c6ac5cce943df58c59910f41a10f5361906093974453445687bcf0c8f381d4a13ac4e4af0e928c744c1219535e5199432faae63ca0eb068f283ac1af3934a31181865f553cb0b4a40a39a6961904b2608fb8c3ba6a6ba2d2c1a2190fb9654577487418ad5c7a865f56a48647d4994fa99909983aab6c0b370289d80c18150f534faae63eab0b4a2195343ca57a72327068ccbea29a0c343c7d8eb4e4fa829a61a1e3ac7d5995cc49c6ac628c343c3ea878fab7eb9b37028fa93b1938347d502ae6608d58e9c1a0af44c8150f7d421f029995cc35620543d737d59b2b5458c5c107539a1271de43ceeb9a202a787566c10f1e5017d629 (by decide +kernel))
    (ac 224
    (ab 9 8 20 0x8650e90e818aaf932a1f0c99b77599231302272272604c58645349cc3afa8cc89150f24547c915ab0d3b3306849c87c1b188d39f51f579c10f7d4f38ea8f922a3110f03ac519b68fabe5fc9b89f087b4e77bead59cf10161cc54e410f352584586657d61909959b56c3ea879011ab66c21ed5973272bf89d8fa8c313e87b4e62c62c0c0a1f734e584b9c0a87479cfb847d2739e2e657b4f0c90e8f390f534d490ea05432b0bea3ea34e1d6e79873145a8e91188ea608d58fb9733eae7864c4cb0cb9e43d7369d4d835a50af8c09a543c8152715f2e640a8799b3ba9c8d48f2a1d34ab986a464d735349ca4f7d66514d1a92e62be61cbf9731defacca56c3217315a1015cc5ccad1f529a3a45ccad43e0569c41a7d42b4d3c0a878778fa8fab4e878ad5cd991d33ce6fc31c7585a9f70c906a1943c3eed5887ba66fc7d5e75cda50c0be617349dd31f32e6df8fb9a71f582c3be6fd27875ab1271d30faa722b5bf21ec087d5bf10115a5cd5f1f70b9bee3caefa0369d0f6ae0566c49cdf9731f52e6d58d2875b323ead597379d7f8c54510f027cc0a1ed385342d5396ae0d6441cd2e643e1969c39ad38b583439a87bbac997f19339e69c43c77cfb89f49dab0f9b7e69c16a5cc61c0aefbbacd8e6849c87b9b068df83ac865e75cc618df875986e6a1eee830d0f0dfa4e3ee3a661a1ee6849dbf30e40a1d17ddcd0c377d0f7759b51629 (by decide +kernel))
    (ab 9 9 16 0x58475902a0d1872fefaa020d5862a1e47cfaa0314b360202e8b56a6bca093bce43d9314d272d5c1a1010b54e62943243218724e8650f5345688c6054528f43ae4311516a4fa72d5bea43218a454568c320d3020c58651f69e057741e51d649c77c0ad580ad79ce7ccb0cb02030d276ad4d10288fe6579d8112715b43c8989c83c9393154f1393bdab7d6290638eb6ac8746ae05102a1d4e514bcefa816b0c8c3815dd47d9b644d483bc6a5376ac61c9ba1710179d730e69916acbf8305a540ad490101a780d5f486f28ad6447746948a9d6d489c821e9c9276ac272d5abef283ca3a982d2877dab2fea2a032cc1a1d323f14580ce9a1b3eda90315732be49c2d462a3f06a030e8814fa9de16a8f820539eb9abe47ca7bba7d4a1039eafbcb068e6bea8088a9f529e0579bf53c8f9a50b527dcd834e91a70d3b22604336a7885ce7b56afb267d88f90f302808775913a24caa7a2a3eaa295a35674c322fabbe302694fab520c549cbf8d2a053ea878d2a3ee6a9b0c8695028d2a0543d06b4e2fe53c9b8eb1de3a6142d588ade743687b4efa8fa877dab3a64e456b22e884e4608ad26ed583eb0db9a77c4364ddcd074e056ac9bbbed3a1e074a1e1b631418a7d9429c8ad6ace9a9e47ddd13913729e326605cd3a420d4e474b9a7d8734e9bea7783ed5f24e3bc21eeea0d0e91defaa9ec887d54f47dbf8c599 (by decide +kernel))))
    (ac 98
    (ab 8 9 16 0x8191f21e1de47ca784dc87dcf1376acf3ae647d0f7d443c81887a9e29e5cc56a3eee853c8191f7d453c8fbbad481b717315b2e681b82878fa0fa23f06b522893e09d14447c1140a3604d597534a61dd147c871e46ac3ac6954f744a105cd1f11f53cfb21e2be47cd2b530684e86054f34c3aca110321e1ab15f21e47dc121c451e5f5404322704d48a353431c7906a57330ee88e086ad02abe61da97d440a6a5d13ea40a6a60d694c11d415afa84cce9b6e73c1dc0ee759428f84e8fc9f52ea39a7d5ab1f5604356fab6e3ca1e2e66a4e990f0d5bea146e59a947d875341f6d38fab0e17564db70e095a448a69f51912b4791a730e34c27cb51dd1a536e61df52bc83443322a3d775cf18747c48afa8eea0d73c2b4ef1dd1a736e61df52bc61d1f1e5a93a4c3 (by decide +kernel))
    (ab 9 10 16 0x8c4f2a0d15f26eee8c89069dd10f7d5a927422ac88694c893ee5873ce589cbba6fd5f17f2e618756cb99cd43d4510f23e21e21966d1f7354d069df5044b025cddd43c1cf69d0f1dd0fab9a87b26a6a9ecc843c8197330e0d5a29432c9a9ecdbba0c097353c6acef97356d0f7d41f76ace79a743c21e73da517377464cd59cf087b4e43e90dcf5cdf566d4d70483474c5147cd0bb26ef8a2b8272df5145775a920d3ea29e40ad3bba60453c53c53c8f93773631664206ee8835cf23ea69f570426e2317351f0c70df918b4eeeb2673d4f6647d41f964ce7a9e39e8f8d29f540a7e49ad329f573d27535c166c22a4fb52618352ad8cc981352a7bea8096a1f911f8c5cd352077866cd349c9bb5674c734f29bf2d59932219b77464cc39b77d5a90a78cd9b73a6e69e5664c88a789b98736efa8965dd73da930d150e920d1b729efa9e5202cc9a90638b50d596a0b9b3673ce956d0f15b0b9ab6cd843da714f79ce7987404d31f32be73cd59731271ab43c865cf36ead8749130f9b9a39aada1e5fcb9bce81bea10121efa90ca1d1e58c420287bead590c9d30f2c627d5ab66c21ec9841a8c4fabee63b5641a7d5cf20d0e7b56fab6e4327d5e75cc73c864796313ea24f0eb5639a22643cbfbea3ea8657379d03535c1514ad0e6b323ea79dc13520834faa1e4ecb995a2e62765ce0d405990f2c625cc9a522bea1931736dd0116b069dd452e08fab52a282d43e843c9bb9a5cddd3a6cc9a9454c1 (by decide +kernel))))
    (ac 166
    (ac 90
    (ab 9 10 14 0x3360a7c2ecd9dd644e8829eeea0d43c1d287b9ad38fcb4a29e43228c66cad47c774fa9d11dd3ea7455f1ce898738878e8a1947d8715b69c744eeabf06b5223e39a41ad4b4e5fc0fb64c64d132b610f47c7ccfb2fed5b9a34e39b0c87d906a3eee9d11dd266fb9136a55f027dab1f31cd34ae98749a539ac99f6d38998748e774c39f0c873e1f74ceea3e1cd3ec7cd1342e074a1f18beed5b36a7b322fe39e5fd7334a6a43e63eed28bf94f3eed5beac182fee68ad983814fb10f53c91514ae61738146a4c99f553df369c64c27c73913043c4fb9a7d59347c40c3ecd4a3ead88790e90cbce7cd148c0c0a8fae635264c452c9914ae687a9ed3bba43a21e1ce49ca310f23e49cad81434a34b0bb9a21e15a93c0b228f9a1718121942ed28bf873abe3e68751f6645fdab7dc43ad58604d3be6ee9f51f504db56d2c2ea7877d270fb69c53cef843d4f7ddab1f71df3a6a79ce3e621e1f6568adbeed5a3e1f76ac99aff02c623a614f6ae191f335634ead9738141f757c206fb9a747df31f353ddd8a59b70453c6647d4fca057051f09b1429c8e0a192bc2be93885c5cda7734644e697361d1f0a10faa793e2c25cc8f94f1611335cc8f86959353dc139c41a4f8e75fc53cbf90babe2bc47c9f03e93e5fce76a5cb (by decide +kernel))
    (ac 98
    (ab 9 8 17 0x890ef0ad47c79008a3cb220c710e3cb8280a9e03c89d0fa9d16ac745a521966c57ccdb6ea798747d013740ee1f4c10519862be34aa791f13a23e5690e30623ecd9cb26c793ec1f44d870501274e71ab3a669c735832e60ad1e42e62893e0f25cc9b3ec08a3c8cc93a05513a2893e0c1694305990d2ba60c127dab0c113a69573306e09cea7853c23c518f3b82146d5abe2062b440ca369c73429efab82c18f261a1e3ea15b2be5cc7cd87774734c3beb228ad87d8999ce34a87b061f53025d5a75cc1837dd751d33563a61751e50eb5734beaaf8b988a90356c774d59d357c40c7d8faba67458361e0d6a443c5cc1d68f87730c694d59a930e4d8274871a526d4f40421c1dc9f1030871de27cd49f6d3849c818c7734d48304d49f6d5abe1de3ac878438a33ec99ae63564624cafab026a41d628e19694cca9e2a9420a798774461da93ac5687e5a50a7b36cc906b52608998cc91f15f60473d1ea453026a57353c6a42b8eb61c3ec3ed832be352c399b49ca30744e59c12854f2e61f6d48af8cda1e3ec6a5870a798766c7058339c7926c2c2d29a903c9a938273a661f56a58740c75 (by decide +kernel))
    (ab 9 9 17 0x3ba61da927434cad834e699d26a51f21e24e31c19974c3a5ab69c6ace69d366cc1a1e1cd1cd6ac6a55b0c0a02e9b4e60c1f56ac49dd37059b34d4f0e6a026a5870d39b73528f90f0c703a5a71f53a6cdb826a50f021f0c9a93a6d387d5ab3a6cdb8269a9e3226a5875cc39641a43da764441ac9b321933a60a16ac47d9373474d7369c39ad597321964dcb21919321e2197352774d9b704865a93ec6a40fb31db70db9e73a66a431cd4ae661b4e35234ed59d31730665e78c50ca3edbb363226a583735031993528a95a0c3a02d58dbb0636ecd81ab2b621ec1c327d4cdb9a23e3bc878638e995e7d9875cca78d59732b5b7644087b56c9b9a30e0a13ec87b9a2b5d308906ae19734356e690cba6a794214f6ac8f8c38d3a9ee995acdb321f63ba3ecad849c8a50f0d31827d8e764dd31148568c164cfb6ad5f0c0ba656c21e43e326568c149dd32fe7db36034dab1d70c97f21e3022bc7590f74da711f1de43c432638c1056da7864af3ba7db6e39e43c21e7dcbfb5673c74ceeb267d8ee8ad8618af47e196dd9b5cdc110ca694b2915f56a453c3270c9ab57c29f0cb365ccfa8794efb566a428cc3ba62b621eb98809463ada71d3099ae6e092c9873ead4b0643a7941ab24f02bbe79c3830299974e3166c750fab321f666c834fa99b5cdc13521c1834382584fb0fb666311d4c1694dd (by decide +kernel))))
    (ac 238
    (ab 8 9 14 0x39e69c66cd3b02039cfb64c43d73073b2648ab9b569c839d9366dc119b0e78d39cf2451d1964e7b563a239d933ed5f4e59906046a54f43da71a7028d733ed5f29e29e0fb21d5f1e53914f2e6336adac2628e09a90eb18e1f6d387d94f66ccc8cc9a919b2e644832621e7ddab53c6a46a4fb1d15cd5f6641a91a9136c99f6af832687d14a3eafae6e09ba5a8c54e404db267dabe5cc915a9305451a73226a4645750cdb5221e1c13327489b912af96a2be62a723263523524f8c89a94dda702b6d3899b6e6fe31664c8848a30e5ce0518e7da72e0abe56856c815c102b50cab66e8c5102b82b99336dc30f029376ad5f0c080d256c0ab9c623026a6451737e5bf58515 (by decide +kernel))
    (ac 262
    (ab 8 9 15 0x69c0fb29ed3a72c886ad7f0d595b43d39664322a795b3522596a58307514f6a4c110135232270461da916ad38e09a960d3931429f188c8b7e6a40eb1f6adc62915c10e99331f661ca30eb18728c1f6af8e726c793145a8e91990b5704d484059917f17f3267db522b660c7d8b570475305a50c516a0b513961c3154f70416ae58644628b557cc390f69c64583734e90808756644ec3ab8260861c87b6e10c93b734b994f10cb9adfa02cc81cb6fd990d3bea5fdab0c71f97347d8875f553c40c7d96a8a59357c87514ae62b63743a5a761dc10a7ab60fb0af6dc63abe15f6dd8337e53d011ab3064ec6ad4f375912b5451cd056c9b96a2b656861d331f63ac754e5c11f537e0e977d87074b0e4dda76a515 (by decide +kernel))
    (ab 9 9 20 0xefb4ab09ba2c26286e9152b4584cc9733526089d9bf1d33569144ee1977cb983ac63861c49dab3331895aa28cc89db56628b57345162913318a332226e096abf8c89811458a5a70d598318344d876a434e5fc80b3235674da93042d42d5a91bf35260856a2a18740461da931575060a3e3bc604c89a90fba4535280ba660c2bc63ae64dc999ba1bf35656a2a322462cc8b9a45704d48b99ba4dcb5051ae61e40750f2619cb47c77b0e1422e680a6662a721ab19b79ce7914b6e8f92730e4dc4046959b4cc5a8998b51b70ef26e99987396352c185ab4e508c1849ce79860c7404778f6af880b0e1011dec3b4e3c98a36e72cdf8cd97316a21977cb9b0e30e26622ac395a3145aa72e09229bf6a4704d4b4e74ab61821bf23166d9918321969c432e6b36c89b70bfb36d48cc8b9834dab66cc1b226a53918206ad9b17369d0f3a431c608c99ab19366cd3a1e3266ac32669ce966cd3704ad5145fce787e4f9a2939ecd98364c5cc8a4734e0c62c9b4e5a873ce589d90f69cdbb22694e09811832fed48bf9c13041913a26a4dd16a304750dd08a3ca7262a9e0c1b0ee084dc9994f4ec404d3ab626e4ed8313726653d9b6dc74c4ecb995b69c4ec2d5736fc8c50c89bae639e2bd3366da509159b396336e790cb6e61c61da756c86469cd4cb2e98778d49f93a47e5736fd15585f5 (by decide +kernel)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
theorem um:aa (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 ||| (1 <<< 144) ||| (1 <<< 182),0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=
  (ac 172
    (ul)
    (ac 136
    (ac 98
    (ac 58
    (ab 9 8 15 0x1a62bc2bcdd27c0ed26c579ba1ba2bc40c9b7d52909b0d29a93eca30ef1033063e27db4a0d2ba230efa9ded495e6481dae88e88a2c32c1b4a33273cc38cda6e26ed38d4b5628a4dc63844d1f0d399158461cd39b76a55b2bc72caf87055b4dc3249ba3e4dad61c119b6a5ab19b2bd4f7d404fa261914dcfb2bc28c2268f98e4db360af136e8b063227044e5a92c2514d381428a6a55f30647c284c8a6e23e4dcfb028ad5936cd8d49c160c28a28ae7b363527058320657a9eee9f226653c5accd866cfaafee58cd87b15f2fe3825fcefa6e53c9b10197f6dce79f669419b53c9cb52644d2b96c1873cef9cb3eaaf99b1cb39e77d834ccaf39c744ee8e8b524a4644d49dd5143229d93719b53ca28a7a7206e9cb1cb39d6b47c374738af9d366d4f11f515a9066d730fa53dc111f2fe11f5ac9db0e53caf8e71e71d353d9b6a529057c9b94f7052911f19b5fca783750357da9139089abed494f19b15f29ed495e73a66fa87d86e8a794511314f60caf39c7db522053eae081f5374af66c81840caf39c39cfb6a529694c1 (by decide +kernel))
    (ab 9 8 18 0x5cc87856dcf4dc7d84f8e74cca7860c192a689cb066189f1dc1874ec7d55f2c2698af9831f54e44f95e3d843c4553769caf857a9e1a73eca7b5226e31ca2a7221e18ea788797326e61ca7a7626e44d5f19b13b61c43d8311357c31d4f6a4f97740d349c638ee8ef4ec15e34c778c75345844dc578c7665dd3eaaf8f634e027dab6655f34e39615b27d5f15b69da97d429ecc9a915b1924dc8798627ddd144ad184774fa8ee9f56a42e6d382e68ac0a29e4cdf56a4c91423e205732469cc313f0c8454c1c32746051910c915c64456c99b524f856c9f186d3864a8b0682b8c316b30e21e61d4f6a46a55b266fa84cd4f08713e43da714f09f3eda90d48f613729e69cd4ab64f9d213e0438c32bc4fab6d39831832be43c27d4f6a4f9774610c91c1814192e6c3221925269da907cc0ae0c1a23e73453c29e57c47d6b61c9f206d48c195f21e47c64537035b4e60c31c87b3664431cc390f11530681b527054f3e429e4cda939ddd08f95b3e4738e095b43c1335ac3bd3b15b69d9932447c2e661cef1a730e30eb5a3e11f5ad0f30c1873bc819923a666d0f53c1de8a46dd6b0cd97336e61c0ad395f11f2063bd870649de19281a9e1b75ad0f56c99832640dcb53c999ced4bea2893a26e23e23ec3b5260c22a4cda9306738d49451b730e13ec9b9a4dc73b9621e83411f1ced493e43ddd1150454fb2bc60c30e9d98347cd36a5cd69c1b7382288e743c27c6dd0f04ea1ea791f1ced48c897f17f2bed48e772c4dc6188f96111527d3b1995fc53c3bd3b027d3b34d1f1ce0af1a64fab6d48b9832270447da91449f5ac40ae099935239e30a7687b4efa83bd390af39cc109b90f30e39c73473b962b610f7354d69d9910f7442b706873b96774e8b52081ac27c5990f8b32d585cd4f040d5b43c77b6e39673877857a3ec3b5208f90361c6a57353466440d871996ad3b1610a7a060ef40d876a55b69df53247d (by decide +kernel)))
    (uk))
    (ac 118
    (ac 232
    (ac 155
    (ac 157
    (ab 8 8 15 0x5d59b2293f2c99a51bf32673cef8db9df5adab0694f93f25091495ed383a8629121f55ac3cb1e879502b565ce5169ca166422a1ab79575284c91a5332bf836e40ae78b5be6ad869df360c53d14889b9ed58899125790e83c87d9451e8c9c524d88351eb4a17f466f391e8a7ca2d5a297d421e0ea75b4a45605285a900a12bc69b6e36e66dbf19b6ad7522a30e694db8b09cf6acf964436eb597f101869c3666c3ee0b0d323c3edcf1e740a66cef56c49c734d31d68fb4e06986d86344caf1131a63e6778db39e47b4ed581a63265aa3e11536c47cbf9a689aeadfb321f31a631c7592722b028b08c19ab8f5a56a4ad (by decide +kernel))
    (ab 9 10 17 0x1e73ca2e63531e8bfc0a161285e53040a1665e52b43525683be8197335236e79cc32bc759421d630cc55d42b4285758a423c23cd4a3e13627dab0d595e1b6266578c31d68f9121f413e4486187b1e40af30c758e59368f875b567c98a34a3e4224628948c91d65093349c738cc873d9912918ac9975704e5827d931d6d383ce73d9330c69ceb6951f0f2a520870873aca10ef45218caf69c2245cc7794264836c8f9361123ac9995e9c8998d31c10d32843a9f61122663a98a11e2243c8318ea8993ed58d581e786cef8c544dab1270db0c657be618a21c15e278ea18ceb1a6d3862b96bf90ea291cf26641a44c7db56578e70af1d68a51f14520d1ab3e30ea2a22a4cc8f88f5cb6adf51ab396d2942d49823321b7284c50c539e6a57506d850b6e695e737e3acf91611a61a6898c88629a52267c9a92bc6447c8f887cbca7d43bcfaa2a69477ce79a5644af1a60ea759a9285ab1bf1bf1b6608d395e326618eb0af13630c75b4a15e3ada947cad5ac8a4694baa523e28349446963d8147cc8fa513e30ea296a46a426c1a68f90327c7d518a0d2bdc1114b52568618fa452452835c120d452d49f13ec7041a64387048f10327cc310f2063827c4fb2bc21c40c304fb27c206479860f930c304fb2bdf369c5d43e6051c17d5ab1f1694c54e583 (by decide +kernel)))
    (ac 156
    (ac 98
    (ac 193
    (ab 8 7 13 0x14f1035cc47da930c53cb9881ab62247cda905ad7347ca797f080d1f7cda91f63d95e0af73c3ed7f17f16b77c815068fb73d0f0b52fe77c1e45ab9e0c2c39cb47c87030a021ba3244a4d347c2bc225028610fa8fa1e192304fb27c13b43c7d84d83e4fb3be3c86120573ce5a3e43840d4f09393b5cd7f0d31a736e41a28b14b9eb9919a0361d1f14f20d114b83029f173c814f8afe7d8f606129e818e78b51a61851f07d14f1b739ead95e878309f64f98e1821823e872ce0a9e3826a51f2fe3c872c4fa3e44818e3ad1f2243967054f23e5fc7926ce7 (by decide +kernel))
    (ac 157
    (ab 8 7 15 0xef1ec30e30dab0699a53325cc40d8720b6ac2e677c0a30e5cdcf30d5b23c05ab4e0f27d83adcf5ccc3a3e6d830cd59332bc6dc998c89f56acd3069b365a9de4381848711f0c109b1e4fb1030f2778f66383be146a78cd9ded3ab621e66c69dcf0a311ec389b09390f69cbf887928ae6e786d89b1f335251b0eb5a3e2d653c26ca78cdafe7d82d4698a31368f94f61c66cef6ac571330bf9ded581f6bf877a9ed58c3a665780f2d4a3e11f22447cbf94f1e5ab26ce7 (by decide +kernel))
    (ab 9 8 17 0x39e27d4f14f19173c336818eb77caf08f29e19b19b32269a9e2e615cef1f6578eb6ac3ec324452e78ae618639d68f826d731f661c1d6b98fb30ed58648fb30e8fb962020f2d29a903a8d327d0f0699cf43cd4b0e0e69f534a87b6ef393304fb4a734694e7b0e7743ecc397f79d0323139e694fa821caf08927d270fb2fe3bd876ac79c36c4fb565fc1f56ac57352c3a3e13e40c15e40c698aa069b826dc558a51f1f540a0dba3ee0c523a8578ef0af47c1ded5a9e10f0fb53c779cf56c9986d8eb0bf98799477629704d4a3e438f2cd853c1d61d68781f49f10e7dbceb5a3e09f3ec77828d73119bea47cd30af0c127cfb1d6a7b561b628c698699863ac11f1e4c31d61821863c9f60f23eda92bc30c1e4d495e1123523c9de1121f49f40d5b69d2904d83093e1de3363cac39cf23c4f8cd83a8793ecaf19b6a52709b0792bc01f503734695736dc182dbbbe6a4af27c40cd48d29a9336b9b9e87ab604f8873ec75ae61a53526189f16aad8618571dd3e2452f39871ec4f8704c32296a464cc39cf09f34d4f06d8fb2fe79c36c7db9e43ae65a83a8618d32243c936cd85ccc9b3615e3ac3ad0f0610f239a3e9f6d397f0f89f63825fd14ae6e7849ddf0f29f13edcb61c775a95ad1f1033529983ed6b10f1cf3ec75a3e2d61b672d1f1df08199b2d6ef869b968f8aec385a8224c32bc1120d4b36818f22065a881b0e0eb53d0f30c8f0609ba0c25a8609f64fa4ed5a9a1e729a1f6e589b2d68f81b6b99cb0890f272c9b53c29e224af13e35213675b96b588f9a90eb18740d4f08f93622440c7585aa3e47ae6a6b56079112a796b4cce7 (by decide +kernel))))
    (ac 90
    (ac 128
    (ab 9 9 16 0x4fb5639ead8e79bf19979cd58df9e73564fa9e29e6a4814cc914bce6adcd30e0c21e49f0df9f330e73d028e6bce639128f86acf3a9e224e70322a7961352f99f60d669877ae63ce664c388a6031731a70db9e1a65cce798777d5b08f0a791e73b5617339e61d5b19b6ac6ace7224af1733562e661d0317f3567d8b998747c6ac449cee587d87d8cc9ab53cd30939a661c7d8c39cf37e1992b5e747d030c9b7e79c998cd9ab0af15b20547ca7a2966dbf49c3261f6d5a9e20d1cd8647d4e0c528f8569f6b9879cd5a3e356579148b9c0a0892bc72c66ddf23dab49ce7ab6d39188e0c52c39861f32e62e6e5866d2734e61ce7ab61cb2fe93b564ccfb0ad87db7e6ac66dcf30e5fc73d7349d031a53265cc694c399b3566e8d347c9f0fa9cb4cce74a434b06899bea0f3b527c5271bf39e3e2c3a3e1f11f13eda511f24e3e27db9e3e2c395e3824cce7875830d30d31cb1367d95e0efb9a698bf9df39e93847dcb1f137eccb0e478438d49cf077dcd69dab17f6fc56d9923cef1993561cb19977c64cc1b9e61c8f0e5b5664ccc9872253339d3b (by decide +kernel))
    (ab 9 10 19 0x66cb595b0d3bca3527c5cf4ecc185786fc644d49dd5ad03073d5b69ce599b1f3336694d4b7eb9a9e336998874d2b52c18df86fd9934aa78f8afe6a53b31c7947c5a508c4c99ab4a4e7b8239ed49f293847821cc7030caf56c99899ae647a9a0f921c4cc5fdbf1276ac8f4ecef1a506d9a531d733061f661c136639f2b58fa9cd1cd6ac5ad8734ab0827728c0a1bf0db69ceeae62762e67756b13b61e518744ee296a42d679c187704d49f23a8694e78b5b0ee0914b523c98e3826a4a68e09a91a91e4f927647818c790d33064a28a5a90f25787d8d2afe0f2e09a920545260cd48815c14526a4753e49b1292296a52727c452e09a907d961352638b09a93bd3b2d613e93ec0b18a1d1cd8a5c13529490ecda3e1ab39e77ca7ab612727c61ce7a293225794f3528f826c61c5ccc3b3657ab64cc1bf34e579cf704d4a4e39c4628a5c135238227d70469c62173406e0c52cda3e9488a4cdbbe7c42fed5b5234e39e3bc738d29a91ce8fad65fc0e79868f8ef69c73ae60739036fc5fdab49c9988c4f947d9b7054d05fc6a51f96518b82c18d59a54ecdd1033362667393b1cf1b622973d9b0db43c45243c631a61f72b44ecaf1366db0e073d9134a6a4c188a4d495acd856b0e6d9f29383226945cdc1996191931861f3705038c464456ce79dd706290a7b365fc29ecdb2661c0e0b366fd9330ead9864cc15e66cbf9b6b9a9a3828a42ea73cd28f9866d9179c8a5cf30c34a73514bce73d9343c3ce7cda739e774e5ae693ad61c1965188d4c52c18cc8df9a621e186b98cdb4a336dfa4e9d89b31c4ec999ce8f8ad91f0e724e3e6578a36ac47dcb0ada1e2061b68fb36229352b599b61c4cce70af13651423e61cc31ce47ae6a68df9ab0d5b225cda70579cf356b0840da713313332673dbf0ad9a639dab5848f66d3b3bc89 (by decide +kernel)))
    (ac 100
    (ab 6 7 11 0x1a511526d1f11507d11e18e4db4a7d83ecad15b3264d97528a0878e764c99b4a66c69c998dbb7eb991e77be22d62ea6ad3b11f0754a447c2bcfb03049b47c3e23a8c13ecc70a30af0af6ac9b39d3b69561 (by decide +kernel))
    (ac 96
    (ab 9 9 17 0x81837eb598340c9da4e37e5cc40c514baad61e55ad276ac69440c795ab16b33661caf5355b0faa8a9d98343c25260caf0b9b0e9d8b9847a76938c18a2ad628a9dafe37e37ed5815e93b562fe6ac819275cd6b15b0af24ed5b364ed4f37422acd89399b40c30e73c3ec0a17534a3eb7e14f24edfa062e6998794645cb49c5cc66c73df5322698e09bad38f294561c61c7d6ad6b034adbab61a55fc5d44b3069f1694fab26df8815a52ea794fa9029752337d439a7d57f795a76ad0f1272662ea23dbf5cc2666fcd58dd5d59b4ecef259452452fa869c3a66c34e5fe592e660ccdb4a3061125fd9b19b6ac34c6ad873368a9a58c46a4c199b07d6952907909d92934c5149d914a523cb3617f27d8326c33270461c3bda7416d58ccc0a79e3119139a8a83eb4a18736c75902901bce7c4b990eb37188df82e680e0543da735679ccdaea454dd5ad1f053c8fad660c7584543bcf8b4a1a9332df8ef205306462f8b4a3498e9d8f88809451a47c42e660c51c0a7c4696952723c8c4834e797f1a739e5fd9b30e9d98320d4a466d151271873366acc19a90d59dd3e260da95148a8f20b99dec88ea32261c7d5ac4ec1f479c755ac3cad58cdafe0fb069029e76a479118a76462b5be241a7c583694af053c7917f23e8a52966c1bacd80fadf98e8a86fd0db36d2a7624e27615e794f89cb6ac276ba9a579d4f11534abf8454c711898ed28638f22ea6a4d28fa8fad611531c8c4834d49f131da560c9b19b1152eab59830a791f24ea6983694454352a286a529306d28aa3c86e8b0906a056a4f89836947527cfb14f1732c21614ed7f1bf3564ecc1a9e1a91dea294f0ef11e53cb08eab59ba3223223070eaea1872fe9d98369432277851b4ab58fa29e3bcb5866cb59de47d150b0afe27660d4f0b99ab3bc28d1f5ada5224e7 (by decide +kernel))
    (ab 9 9 18 0x13e30e60caf2e62d666d4f19b276778b59830a2a06cd9872528f83ca26dab127023caf49c0f92bc8f0d6d3b560f224e1acaf79d6b252a783748aa9e2e66acef4ec34b0d9bf2e62e666d292762310c26e8d4a5230e8a905a4320586c86df330e79c579276956b47c53c2296a5f534a8fb06878d28c1a2a2529389391f352454758f22d61e4352949450f9694514514e7c3a6958349caf3ec81434e80a521de47c2fe9d8ad88fb7ecd8cd87906b224d4ad660caf01e52966c11e6a4795acc193ea29a61de61c3226986454f39e7d98769c3ec3eccda9edf8cd9872fe3ed33086da764c64c7db4a2b66fc26c7db96c386a4790610f318b368f8e78759dd39eba90cb4a43c998ee8eb1df5143ada51a51b75d4e7b368f83c9a540adfae61a72fe61d030dfb26352c3a3e3526fd730ef2661dedf9451cd39e17312780de56fcee8e79bf2fea29153ec6fcd49dd1c15151f66d290d32e61915cc3826a4c8a0669a9e37e115115644d29f53ba81880ae61c17d4d297579d4f1cf06eaea6949b11521c26ca28f21c11755cc4f8c228a3c9a9173694af56d0f1872e61b739e878878f24386990b8f8be669445469b2266cc3a0621e2026a54514f5d5736fc61c4057310e999de2ea69445449da53e41deb98c8a9e5142e67cb4a3c9f60af5ccc39a907c9cb3e26a4793ec8783c8fb1ba03ad7330ee08f21a51e5e73e5750d49f63751547d6b0dd1f522a6950f102b52694fb114b526951f60c694df88a9a5191352306d28f27d83ec7d50f1d6e099935245461c7d80a244be673d0f6941e49b47c43c7c82d60fadfa1e5cc7caea1f6d28f266cef4ecc7 (by decide +kernel))))))
    (uj)))
    (ac 238
    (ac 212
    (ab 8 8 14 0x1f12723e31e869c87ab620536e27d1357c4e51f14d2d64e54f4a443c40d4f13b43a8a51f58418736f029f369ce7894a7218739e94a9a23e1f639d4f26e13730e94c0a23e4dc2d68f9371cee790cb0e26ed5c3ab0a2a3be1cf0b90b88fbe6fa872e457e411f2865117330ef8c3a0b9be679dc18a440a2bf14b8223e44853cf9315390c398312cb824d96a187706291ab0c3c5233237ec38b5b570e8c39ab815c10a6b7e60c61d6b18319b3065cd1f69df303c98a27657cb586adf55ccc19422d660c47c739922e660c9f275b715b33657dcf944e9229102ab660c276c398334e3266ad5f39e6dc6dcaf9834dca118b289f130545 (by decide +kernel))
    (ui))
    (ac 250
    (ac 248
    (ab 6 8 10 0x6ad0b8698c7875456a466c3ce6dd1f90ec66466e79428990b921a2732843d32b7e72c5d48a8c566c43a8f8b58e599b53cc519b44dab32599 (by decide +kernel))
    (ac 212
    (ab 8 8 13 0xafb563563ac949615cd4d27648a12926e75ae625948ab99374ec61d5b69c4a43ac9dac24dd8315f2768fc56c9bc5647e4dd831732be6ac8fd19a4526e9d894843d3b5849bb06e08af8758b988193957d5b057cef21ec9a76d391eb361c169cb0b070d8f388cd148cd97f2295ce3f535bf0bfa8a43611f86c5fe3f452dbac24664b31fa6ec1be6e689d95f306322b59374b21617e42d687cd39155849cc0b22a3d4522592d6b0922a59122b5643a73b82336229915916fd4d096522b0e2fe486fbbcecd8f3a1d64c28a2d50ea9a3149bb56af879d9b0ef29e22947d6b26ef999309d92ca06c39b726e4b2875148698eb13e9bb26adb4f0cbbe4b20c89ce1759a55f26e3266dd617e502c8a8f45865114f23f69c8ad1fa172c2af8e726e25940ab0c8a2c239e51865cb (by decide +kernel))
    (ac 224
    (ab 9 10 18 0x1cf1df39e69c32c9885ce7c328157369c7cce7877db739f02b362b61b739e81b3619b40c6990f5cc5cd3b1ce2b64ec39c9d8eb5cd3910321e66cef80b531d5f0f9ad669a0639c39d9b53c40a18f0b9f343c60ae67cb7e08fae61011df39ecda06af8af91f19b53cd308995e1b6b9a1e39e19057e1977cbf9733e426548a87887cb2ef97f0ad98634c57ccd95a39a27cdf99b40d1f06d8eb2068f8e75cd396ad451ab20d6fc1ab66cdbad63563ac36eb5be6adc0a7349654f132c364cacd87388cdf343ccdad61d65ac47e3e719a3ecd93b19b073ad715b568991599b4cc57ccd8644f989d9f331dbf43d5b132c368fd4f39b0c857c73442e7cddf8159b07ce0577d0f56c53ce687345ace6abe66d1f0af90f7357f8cc2fe738a791343ccdbeed5c62cc8ad9a52191a743322bf210cb3643d5b37eccac217f11fb366dd1f08f95a3145aa7211f27656bce29a2b45fcc994d15aa79617e43366fd3b19b4dc66d4f0cda9ebf8a29b70c54dc3ce73d931cf694db8d59cf4dc79ce79a693d4f5ac6fcd58bf921a3343c226d5c5647d6b2b61e736e35679d933e70da9e0e7bef218d3c6634e29e56c8fb6e79e2b15f17f8ce175cd4d1cb26e19b5ccdd0c32e62e681a022e656c18eaf8cda1e21e79cdfae65fc57cb99de9d94f1731a710bc0642e61e336ad5f36e40a6dd9b47cad07789f29e4ddab08f94f1547b05508a3c98a9c820529e61d5b31461d0b96ac0ac30ccca061c9b9b75ac694c9afedf9831a737e60d4d1451832665a856820680abe39cc39372d61d2032e634ead9cb30702a7306cd215f30e4ce69dcf5cc61d610af9bf5cc79ce59df4e4a796185c73c39ecd8b58ef97f7cc3145aae6d3b0258473c23e2fe9dbe6d3a73029f991529 (by decide +kernel))
    (ab 8 9 16 0x2523e65cda73965861906fc23ea2b5618343c6ad87315015344ec39660cc553c72c79c186afa3e3bec18cda9edba8a748815b7585cd60458439f029e714518a5d49c8ad6ac9b89d866c759e7356af95b0ef2b66ad3b23e18a9baeadba522c247ed3885d5f1ce4dd28b964525d447e4dd15b360eb2b64ed9330efc8c3c0a203456adb9ed381428ac0a1d2a29396ac584a29296dce5b9b0cb2230216b2771f88fc3643687d9b1a75fc2e64ee3f15b69e050e92725fd1f89c829e4dc8fad65fdf38fe0d436df8748a696b2fe3364e428487a9afbc0ad5c621619661902be272a785fe335adcb9961979599 (by decide +kernel)))))
    (uh))))
    (ac 100
    (ac 166
    (ac 204
    (ab 9 7 18 0x5ac99a3eef873cc53f2a7c8a105a1f916197d5a903a42bd4f16a949158f5cd08fc8a11f15b26662c8afa834a5ac8ae6ac239666c9983a493b7e8a886dd32661ab08f8ef2063ac2a94213b3bc7591e1f55b69c1f4ad98772cc51f94561911f1f3454e988a8ad91518aaf8fc89dab6878998db85790369cc51f94554f02d6748c569df940a07493a2d60d5151f7343e68f91511f74d877765115f02750f3148a827640d613148aa9e4cc66d1f6dc11540a4ec3ec6e8b098a3bd0356c14253d154cc4551f66c19b53c7da6618a3bc7dab630e6dd1f2fee584553307789da1e62ab63ee48b0fa3efa811516a63b36a788f9cb5fc938454184c514f1d244b36878375750fb044bba8fa2a0f947cb507c8c31b62fe81a4e62abe7d5ab0835dd47c8348aa1940a5855b04545aa3e25245447ca798a818eb57c11ec987d08fa2a146206578eb0aa629427d856929094a053a4b508911f3be3aca14543a44488f93b1b643677ceb23cb084f8fa62a1ed5b4ee68c388788fb0e7d47d42fe87d1f454c3b3624540a7d48aa3ed387786988a9d643da71f50c31f68aa4e9db9a3ba21e21ed2899b0e34a61d27814faac2e9c6230e3a639ccd90c9f55ac10f30e75bea6fc7d5035151f0fb09d206cd843a4ebeab598a33613a738c384e9ce62a6623e0d3b9ab594239c15caf8fab0e39cc51dd0e6a0569cc3ba640a61dcb09f3a6df84e8c39a540a3a8d2a0529e27c551ce50853cafbba24ee5813e2a8f639a73c53dd31dda708fba6c38e7314fb455f1 (by decide +kernel))
    (ab 8 10 15 0x1d337e1155ce190dfa190c572d734a48c5df3e20dbbea30e306a79f50ad18a0e91f69393a2768f94f6dd9b3960ef1f63accd8e92742b4274e94543364e93b4527d418e3be173971e987405bf7e433660c66cc1a1e23f60c8fd9b6ddf524547ae591fa450ad22a0ef85dcb8f5bf4a5cd0629f1695611290b99031d6a29151cf1873acba91569cef8315a52eae5c322520dfc8afca2943a61c7343f2b9b7e61d1f515dd066e173e6c08a2b5630245456c6ad6b5158734a21e4cc3ace9b0e24edf88a973040cc522ac3ab6d38999ce1d35cc43c53d031d6d5915087877ae6b08b09ce62ad6dbbea7c5a9 (by decide +kernel)))
    (ab 9 9 17 0x40434ab093913b34e4057537434a2b672c9d86dcc3b52c1beab087d5613069c98a14214239a7d89395f74c6654f5d49c87d98729ed4a2a1d223e30647c1f323f14c3ed598ab0853c5aac20a7ae6d39d240a35640cc09d211eb098a27234e74874874a6e77ca7b7e0a13ec1d2e6a6e044b9e748c50c31d618e8195aa7b561d21d21d2e6b56f2a2a40a3145a90c8b9987814356618750f60f64a30fa1d30e5198a462224b54e4b0a3e074b9a34ee989b9df0e7a6e1df3a52774dbf251251795870478d3839afcca2e793a748db8e6b4e61c1cd945f973c61ceb2b54f45426ed38e69df20569c3ec9bb56af8f29cf1a73a5871a73a61cf23dab53cc50e9ae639e13987db70e969dcd0e9ca2df86382bc758c50eb275a73a434e74b6ea787965161d1f04798ab0a76cc853c53cfaa1d40ad3a2a26e36e315872be60d450e907d90f30647ca7a7662ac2d4bba272202ba8454455cb8f472c8f5b718318766c5adb7396a7bea748b59a71a753d0c860ba2d282d4bac7a8640eaa29069f520d734b9aeae8864dbf23d69c23eb5902b4e1936fcd3a9e5cdd38c59907483a434e6dd7330e779037d4ad14f0b5beaa29ba3163d018b1ea45515f51a7835756a46a47d5a558529 (by decide +kernel)))
    (ac 124
    (ac 181
    (ac 86
    (ac 110
    (ab 8 8 15 0x3026ad5f6441878155f064cc757c604b9a0521940ad5a4e94b8208947c9955b0d5a02af8578d3a6e34e26e43df50d598635657b36a78865931e770431c745376ad5f4a5990cd8faabe61cc198e6a45cc7dd9b332a688f9992c280b4a08092299979dcd864865e5069d0f1de302356d2a3e49c604c19ab33661c6acc399b49ddf1016ddd10d29cd0c724e18e3a213b18a4eefb368fb33028a68274cca4e127664d395e2be69cc390cb9e6dd0319943d5b12710ca0549c8650298343d5b77c7793b069cc3ba2e087cda721d40aefb520d3c0a734d4849c13a93bbf02b36a6b328f847c6a5a7202cc8665016dd4f7d575 (by decide +kernel))
    (ac 155
    (ab 6 9 10 0x694c89a919135275ba20c1b561d4db0e8b4e694c081dcb98c3a3edfb361426942b674e05432c0b6e1df34e30261c87b7ef99b76a4c30753adf5 (by decide +kernel))
    (ac 148
    (ab 9 9 15 0x8fbcebac623f233273c47de73f2bac320db9ab1bf1ab3a6d3a3ee6b321ab8646add1644e0c0a205357189c10f39a743c29e57cc76ac74d028f39d38640db14f37e89942cd8af6ad2721d0d5abf0c9bf3ce35693a06c8bca1991810878af57ca79276acccb22f28ccc0b1e836c9d83826a4b536d1357c15f27c13ed5a4e3563826a55f1ab3826a55b2bc604b99364ecdb2053ce4ecd5880ae661a1e10c97f21ee6b32332875c10af186875a947c61c4edb718e3064ecd5a1e77836df33526641e747c9d98ec98938ef6ac20b70474da9181352455ab31c93ae630237e17374cdfa4ec9849d7373cd586fcd598e1f339e74cd59b693a3ecd8664c09ab36c8a8cc98130d0f08a8c343c604d5b36dba9efa836c638ef57c7d90f30e051315b70df9b7202e69e566443ae891e9d17d5a90790a22d46660570437e352d598e37e6ac3bed5b4e878878df9f693869d0f29e21e3ed2779c3ed8708795f6acdf843c49d5f6ade51e579d036460d (by decide +kernel))
    (ab 9 8 14 0x66449d9b0eb0eb35647c47cd48eb60d5f05cc7db062a93e16a81436d0f1df15f6a41446a44d8ea4f87d8f66383d85aabe39a74cd4b0e8fb32057c7790f56c66c3ada73a68fc32d28618eb7d40eb74cc1a4f02ac26283966fde50eb74da50fab026fc6dc3add337ed2bf23ead4828434a1e1d643d5b23e7d50287e4c33eadf90c9f50db1d6c3ba6cc82bcc39f63061f6af8145cd0892d4814fab528f98e0fb6acc18e699b21d6a51f49c15ec38af8835a93ecc74ec22449cc38f20af942638ea75ba28a8fc9873ce34f188fc849dd330639e7e466de747d758640e7b7e61d913030cbca11512761d911b730e8c464619604186ad9d30d3a1e61d3b0e69e766c74d8747d998144540758c3454adb9aa6b321d630d0c90c877e19875d140ad49c11e56460d022a57866dc147dd33066d8eb1bf6643a68fb5224e57c36e6a55b30608096acc86fdd13bed4a3ec3a7632237e37ee9b320c36fce9b521913a68a86fc455d3665b711519930f0ca056a53b01271d6cc9cf4edd345473518918ba68641d6bab821d3865a947c43674d3b815a71c136e30e6dda960d0f7d49d (by decide +kernel)))))
    (ac 110
    (ac 250
    (ab 9 8 16 0x1a934e3530c86a55f0899d3432e69a95351f1e511f7343a6c39a76a48652281f324f0fa176acdf90da3f79dcd8c59b4a439a9c8df8f2b5674dd140474c49d9b11f43243287428c9cc0a03a93947e055d4b0b3620d745016644d279d390dfbce6ad9b43229a4e61d18739e272d5c0a1810d5c62cdc0a865756448a49961904ed877cc4e5ab30302b52ef87dce79872ea665010915392c26a528b4e2729bbe63ca14d306d39377cc584efa0373e190b9860d737ce1996429a4e46a4ef95b86447c9b9a539e272c3ba706849d4d0af987405452694a2d49376ae1d21d080abe39c879cd1011ceb98d29995fc6651f86466477e1943a94894ac2f38b995f30e2726a4d298343c43c34a9db0ead82e6af8b9a0348ad3922a5161d392694a2d4a3e09d34ed488f9834e537030d7347c22634dbf49c17357dab39c13e93813eb9a4e69831dab1467387cda914d1462749da513e607b16a27451a3f15ae687b4e1ab2b65cd4509d06131456cb99a628d3b61d011271276942e693b9e2be1cf44d456ac272d5b0e302694c38d2b4ead8ada6e12715e9c843cc30ad986578618c71812bd7334aa6a3ecdc0ae08d49610af98713a31d4577cbf821ea2a76b98cc85fc1865788793eef9a944cb9a8ad58af94d0b99a52bc69a76e98d499953c66453429e81abe2be61cb99a93be53cc35146a4cc8cc9c13530293a0cca9e39a7055f66c33666619352d398aad8815c12056a4584d49cd8658311f98a35674c3a57323143627d1307b3150c90cbcacc844dab1462bda52196a486441b02a1d9a5c14a5b7 (by decide +kernel))
    (ab 9 9 14 0x6a48088faea08182aa4f0eb3236e21e1ab36ea791f31c73c745b72bd011913323826651f79d75864534b088fa026a4644e0bce1732fee09a947a21e49c638745012bc3a285d0f0ba987744af1b72e6cd8cda3ef3b9b0cb4a1bf40435680a31093a52db85ce192191e71462bd734a5a52192196fc4a5ab64466d0ea3103151f5cc47c21ed3b5634acdb9b0cb82a6bca0c56ac584d494f6dc644644d4aeaef8d5844c61c8798618644ca36044328c59b49d9134a10f24f0c8c89cd10cab6ef8ad866d4f74c56ddf6add11912311ab30e79e1973443c09d0c293ba20e8a26d5c62cdbbe28d1f66437e77d2719134a87877d270efb4e664d2a1e8f88f82aa1e18e302d39bf6443eeb99a76950115b0fb98ed58d3b4a10f56db71ce09f6ac6fdd3231432ad8df91888f13ed5816a30d8186482c27df30c36ae3156ddf49c6947cce99bf49ce78d59cf34ab9844dab089b5693bbe8fb36e0a9b02853501118abe46302813eadc0aa6b821a71cd6ddc14a41ab53619056da75365913934e6ac6fcd5c0a61dc118114d272d59028a688c6054e5ab7052964411e4ca4dd5b132b8226ed5abe5a86ddc132294b32202272db84e8432e6a9acd929202cc8629b7086413a4fbbe9385cc49ddf39f02a1e6dd4d66c1ab37e69d0f1cea6a02043ddf57dab3a6356bf8d3ae61ab31c6ace995e5cdb74a5c1514173405d10af15b3ce2bc61ca35cd291291731462bd0115b19b47d4d664744df94d6442193ee74d4d745a9132c324a44d2ad922b0f028995cf3e61a77cc21e2bd730b515ecdbeed58739271461274a4af74c66c878e79a75ce05535c16960d (by decide +kernel)))
    (ac 98
    (ab 9 8 16 0x14f0a157c738518e71429c8288a10579ab1a639d9b2241462a8511dc4e46127c5849b87b0c39ab3bc4f91f21e21e27c8fa6e39c890ad85ab5660c9d9de2b63bd5f1ab30679c57c5cda773cdb8d5b36a791f1ce1873ce142e7a723a6db9834dc7713a61bea1a92be4f8c19ce1a661c5186985527c771992c214534b0c8afbead48f616a1916a444c44d0366cd321e0c747ce722418614618e73c7b0eec888f8758ee39dc140422449c610e70e71ec5127c04fa4e9487452961e0d07584fa4e1011d68fb0e21e6dc7e58760dcd86434e8791488795f1ce4fa4e6dc12730c75a3ec38f99b730e21ee98f98af8cca1e3f23ad8774c57c73b968fc32fab524ea9a1e512979cd59a5187356185c1834356704d496a185f51c11d366c356e08fa9e572c705e76440e723ecdb820c9b82127875ab2846acb508991f57cc3946c8bbe1ce1845a8808939833bca358443a2be61e0d3f23066acfc9ced2836ee988fb56af847dd361c36e43abfa2647ce77d5a95343ca74d99102c1a7d5c1322584834514afbea815a930475 (by decide +kernel))
    (ab 9 8 15 0x7361918704fc3a93ba679c61ce0c0a7d54d087c3243293a050e7860b7e9389f2befa8d4918b82356faa9e6984d832270447d9934a79dcd8647060510f1df2e673d271a947c9b8d59cf53df566ce91cd09b664d48a145464436d5f0c1a4e352664c198e1e9370c38af93730e6add1454ef0ea1e56648359138234ad4a1e14611534caf8e91de618704d4a4e3a26a4e098e36c43c604d49c149c6fc878e7a4ea79d23326a4e0863863a4e2bc4d9b68f836d1f3bd4d09c81edbf5351539d9b22414549c49c3eacc9a6a787b0ea5087d4e91dc0c38fa8cc9a91f57055b57c8f34cc71de061df56a457c77b323eae09a63b91211273a0201de47d2766d910ef9cd43c3ce47dcd5fc61c61cef1cee9b32087b262b6819cf24e39d9b70423f0c8df86052730ee98f99295d60d0c1c3222ae987795b23e74ca17d5a953424ee9a051e51a936e3a6cc8e784fa3e79cb509f72dcd864202199404202ccb9666d81734405c11d32ead499183449c74db708c61973599040502b4e0cca4ea793766c6fcf38c39cf24564ddf26e72e19735910b98d32069495b202e08326ef9b739674c6de6586474e5118130e14f09f49c9b8e7276e99cb64cb518322974d456a5f53a424e40d9b3522026447d47460d6a5153049d (by decide +kernel)))))
    (ug))
    (ac 148
    (uf)
    (ab 8 9 17 0x3320db9cb7d5a92744cc8f8cc9a539e72da909d266e096a077cf3a3e18e80aea584a2b8236e515a90352cda26638a31d63366a533664dd0791832663ca8191262869ccd8610809122be5fc79ce7a3e3ecc3be2d288a54534a454c11f119b15f4cd732d43ac8193b0eb5cc1363ca0262ba20a33143745a9122ea2ea4561d17521d16b266bf8a2b5618ac3a02455f51f50c531c2bf2c8d5c7a057db75acc3be30e81e786cc757ccd987864dd15f080c331e879cc3be63369443066398af8c3a7d88f93318729e5ace991f22a608b50c191211e3c87d8939ab44c1f5031d66098a73b4ae8b521a574474caf99b30e1c1774f89d3352b595b1d13826a5337d474c382b58af8509c166cd398756c99bbe7c6050af98708f66d0306a5d11757755f0dba0674d870bf9f739e79e0d0bf9a931c7c50f7d4704d4bba814739875ac8159b47c39cc39029a957c8159b4cc89664db (by decide +kernel))))))))
theorem checked:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H1:=by
  intro w first last support blue154 blue194 blue134 blue214 color1 color2
  change pt w
  by_contra avoid
  have hv:le w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    constructor
    · intro x hx h
      have pv:∀ i:Fin 349,(0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001:ℕ).testBit i.val=true->i.val=0\/i.val=348:=by decide +kernel
      rcases pv ⟨x,hx⟩ (by simpa [ai,Bit] using h) with eq | eq
      · simpa [show x=0 from eq] using first
      · simpa [show x=348 from eq] using last
    · intro x hx h
      have pv:∀ i:Fin 349,(0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val=true->i.val=174\/(0 < i.val/\i.val < 348/\(52286:ℕ).testBit (i.val%19)=false)\/i.val=154\/i.val=194\/i.val=134\/i.val=214:=by decide +kernel
      rcases pv ⟨x,hx⟩ (by simpa [ai,Bit] using h) with mid | ⟨pos,lt,off⟩ | eq | eq | eq | eq
      · change x=174 at mid
        subst x
        cases hm:w 174 with
        | false=>rfl
        | true=>
          apply False.elim (avoid ?_)
          refine ⟨true,0,174,by decide,by decide,?_⟩
          intro t ht
          have ct:t.val=0\/t.val=1\/t.val=2:=by change t.val ≤ 2 at ht; omega
          rcases ct with et | et | et
          · simpa [et] using first
          · simpa [et] using hm
          · simpa [et] using last
      · cases h':w x with
        | false=>rfl
        | true=>exact Bool.noConfusion ((support x pos lt h').symm.trans off)
      · simpa [show x=154 from eq] using blue154
      · simpa [show x=194 from eq] using blue194
      · simpa [show x=134 from eq] using blue134
      · simpa [show x=214 from eq] using blue214
  have hv1:le w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 ||| (1 <<< 144),0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=⟨al hv.1 color1,hv.2⟩
  have hv2:le w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 ||| (1 <<< 144) ||| (1 <<< 182),0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=⟨al hv1.1 color2,hv1.2⟩
  exact um w avoid hv2
end OMA.Green14Packed52286
theorem az:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H1:=OMA.Green14Packed52286.checked
end OMACombCase1
namespace OMACombCase2
namespace OMA.Green14Board52286CaseH2
def pt (c:Nat->Bool):=
  ∃ (b:Bool) (a d:Nat),0 < d/\a+(if b then 2 else 18)*d < 349/\
    ∀ t:Fin 19,t.val ≤ (if b then 2 else 18)->c (a+t.val*d)=b
def Bit (m i:Nat):=m.testBit i=true
@[simp] private lemma bit_or {a b i}:Bit (a ||| b) i ↔ Bit a i\/Bit b i:=by
  simp [Bit]
@[simp] private lemma bit_and {a b i}:Bit (a &&& b) i ↔ Bit a i/\Bit b i:=by
  simp [Bit]
@[simp] private lemma bit_down {a k i}:Bit (a >>> k) i ↔ Bit a (i+k):=by
  simp [Bit,Nat.add_comm]
lemma pr {a k i}:Bit (a <<< k) i ↔ k ≤ i/\Bit a (i-k):=by
  simp [Bit]
def low (n:Nat):=(1 <<< n)-1
@[simp] private lemma bit_low {n i}:Bit (low n) i ↔ i < n:=by
  simp [Bit,low,Nat.shiftLeft_eq]
def ap (k a b:Nat):=(a &&& low k) ||| (b <<< k)
lemma tv {k a b i} (hi:i < k):Bit (ap k a b) i ↔ Bit a i:=by
  simp [ap,pr,hi,Nat.not_le_of_gt hi]
lemma tw {k a b i} (hi:k ≤ i):Bit (ap k a b) i ↔ Bit b (i-k):=by
  simp [ap,pr,hi,Nat.not_lt_of_ge hi]
def af:Nat->Nat->Nat
  | 0,m=>m
  | n+1,m=>
    let v:=af n m
    v ||| (v <<< (512*2^n))
lemma pu (n:Nat) {m:Nat} (hm:m < 2^512):af n m < 2^(512*2^n):=by
  induction n with
  | zero=>simpa [af] using hm
  | succ n ih=>
    rw [af]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq,Nat.pow_succ,show 512*(2^n*2)=512*2^n+512*2^n by omega,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma bj (n:Nat) {m j x:Nat} (hm:m < 2^512) (hj:j < 2^n) (hx:x < 512) :
    Bit (af n m) (512*j+x) ↔ Bit m x:=by
  induction n generalizing j with
  | zero=>
    have:j=0:=by simpa using hj
    simp [af,this]
  | succ n ih=>
    rw [af,bit_or,pr]
    by_cases h:j < 2^n
    · have hlt:512*j+x < 512*2^n:=by omega
      simp [Nat.not_le_of_gt hlt,ih h]
    · have hh:j-2^n < 2^n:=by rw [Nat.pow_succ] at hj; omega
      have hle:512*2^n ≤ 512*j+x:=by omega
      have uq:¬ Bit (af n m) (512*j+x):=by
        have pc:=lt_of_lt_of_le (pu n hm) (Nat.pow_le_pow_right (by decide:0 < 2) hle)
        simp [Bit,Nat.testBit_lt_two_pow pc]
      simp only [uq,false_or,hle,true_and]
      rw [show 512*j+x-512*2^n=512*(j-2^n)+x by omega]
      exact ih hh
def ai (j m x:Nat):=Bit m (512*j+x)
def am (c:Nat->Bool) (b:Bool) (j m:Nat):=
  ∀ x,x < 349->ai j m x->c x=b
lemma bh {c b j a d} (fa:am c b j a) (fd:am c b j d) :
    am c b j (a ||| d):=
  fun x hx h=>(bit_or.mp h).elim (fa x hx) (fd x hx)
lemma an {c b j a d} (fa:am c b j a):am c b j (a &&& d):=
  fun x hx h=>fa x hx (bit_and.mp h).1
def ae (g m:Nat):=∀ j x,j < 2^g->349 ≤ x->x < 512->¬ ai j m x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pw (g:Nat):ae g (af g (low 349)):=by
  intro j x hj hlo hhi h
  have:=bit_low.mp ((bj g (by decide +kernel:low 349 < 2^512) hj hhi).mp h)
  omega
lemma ag {g m:Nat}:ae g (m &&& af g (low 349)):=
  fun j x hj hlo hhi h=>pw g j x hj hlo hhi (bit_and.mp h).2
lemma ad {g a b:Nat} (ha:ae g a):ae g (a &&& b):=
  fun j x hj hlo hhi h=>ha j x hj hlo hhi (bit_and.mp h).1
lemma bd {g a b:Nat} (ha:ae g a) (hb:ae g b):ae g (a ||| b):=
  fun j x hj hlo hhi h=>(bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def ah (M k m:Nat):Nat:=(m >>> k) &&& M
def au (M k m:Nat):Nat:=(m <<< k) &&& M
def shR (M k m:Nat):Nat:=
  if k ≤ 163 then ah M k m else ah M (k-163) (ah M 163 m)
def shL (M k m:Nat):Nat:=
  if k ≤ 163 then au M k m else au M (k-163) (au M 163 m)
lemma ar {g k m:Nat}:ae g (ah (af g (low 349)) k m):=ag
lemma ao {g k m:Nat}:ae g (au (af g (low 349)) k m):=ag
lemma bl {g k m:Nat}:ae g (shR (af g (low 349)) k m):=by
  unfold shR; split_ifs <;> exact ag
lemma bm {g k m:Nat}:ae g (shL (af g (low 349)) k m):=by
  unfold shL; split_ifs <;> exact ag
lemma aj {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 163)
    (hm:ae g m) (h:ai j (ah (af g (low 349)) k m) x) :
    x+k < 349/\ai j m (x+k):=by
  have h1:Bit m (512*j+(x+k)):=by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt:x+k < 349
  · exact ⟨hlt,h1⟩
  · exact False.elim (hm j (x+k) hj (by omega) (by omega) h1)
lemma bc {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 163)
    (hm:ae g m) (h:ai j (au (af g (low 349)) k m) x) :
    k ≤ x/\ai j m (x-k):=by
  obtain ⟨hle,hb⟩:=pr.mp (bit_and.mp h).1
  by_cases hkx:k ≤ x
  · refine ⟨hkx,?_⟩
    simpa [ai,show 512*j+x-k=512*j+(x-k) by omega] using hb
  · cases j with
    | zero=>omega
    | succ j'=>
      have us:512*(j'+1)+x-k=512*j'+(512+x-k):=by omega
      rw [us] at hb
      exact False.elim (hm j' (512+x-k) (by omega) (by omega) (by omega) hb)
lemma be {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 326)
    (hm:ae g m) (h:ai j (shR (af g (low 349)) k m) x) :
    x+k < 349/\ai j m (x+k):=by
  unfold shR at h
  split_ifs at h with h74
  · exact aj hj hx h74 hm h
  · obtain ⟨h1,hb1⟩:=aj hj hx (by omega) ar h
    obtain ⟨h2,hb2⟩:=aj hj h1 (by decide) hm hb1
    exact ⟨by omega,by simpa [ai,show x+(k-163)+163=x+k by omega] using hb2⟩
lemma pb {g k m j x:Nat} (hj:j < 2^g) (hx:x < 349) (hk:k ≤ 326)
    (hm:ae g m) (h:ai j (shL (af g (low 349)) k m) x) :
    k ≤ x/\ai j m (x-k):=by
  unfold shL at h
  split_ifs at h with h74
  · exact bc hj hx h74 hm h
  · obtain ⟨h1,hb1⟩:=bc hj hx (by omega) ao h
    obtain ⟨h2,hb2⟩:=bc hj (by omega) (by decide) hm hb1
    exact ⟨by omega,by simpa [ai,show x-(k-163)-163=x-k by omega] using hb2⟩
def pe (M d r:Nat):Nat:=
  let r1:=shR M d r
  let r2:=shR M d r1
  (r1 &&& r2) ||| shL M d (r &&& r2) ||| shL M d (shL M d (r &&& r1))
lemma pd {c:Nat->Bool} {j g d r:Nat}
    (hj:j < 2^g) (hn:¬ pt c) (hd:0 < d) (hd':d ≤ 174)
    (hm:ae g r) (fr:am c true j r) :
    am c false j (pe (af g (low 349)) d r):=by
  intro x hx hh
  unfold pe at hh
  have no3 (a:Nat) (hb:a+2*d < 349) (h0:c a=true) (h1:c (a+d)=true) (h2:c (a+2*d)=true):False:=by
    apply hn
    refine ⟨true,a,d,hd,hb,?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    have hv:t.val=0\/t.val=1\/t.val=2:=by omega
    rcases hv with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1,h2⟩:=bit_and.mp h
      obtain ⟨hx1,br1⟩:=be hj hx (by omega) hm h1
      obtain ⟨hx1',br1'⟩:=be hj hx (by omega) bl h2
      obtain ⟨hx2,br2⟩:=be hj hx1' (by omega) hm br1'
      have c1:=fr _ hx1 br1
      have c2:=fr _ hx2 br2
      cases hc:c x with
      | false=>rfl
      | true=>exact False.elim (no3 x (by omega) hc c1 (by simpa [show x+d+d=x+2*d by omega] using c2))
    · obtain ⟨hdx,h'⟩:=pb hj hx (by omega) (ad hm) h
      obtain ⟨b0,b2⟩:=bit_and.mp h'
      obtain ⟨hx1,br1⟩:=be hj (by omega) (by omega) bl b2
      obtain ⟨hx2,br2⟩:=be hj hx1 (by omega) hm br1
      have c0:=fr _ (by omega) b0
      have c2:=fr _ hx2 br2
      cases hc:c x with
      | false=>rfl
      | true=>
        exact False.elim (no3 (x-d) (by omega) c0
          (by simpa [show x-d+d=x by omega] using hc)
          (by simpa [show x-d+2*d=x-d+d+d by omega] using c2))
  · obtain ⟨hdx1,h1⟩:=pb hj hx (by omega) bm h
    obtain ⟨hdx2,h2⟩:=pb hj (by omega) (by omega) (ad hm) h1
    obtain ⟨b0,b1⟩:=bit_and.mp h2
    obtain ⟨hx1,br1⟩:=be hj (by omega) (by omega) hm b1
    have c0:=fr _ (by omega) b0
    have c1:=fr _ hx1 br1
    cases hc:c x with
    | false=>rfl
    | true=>
      exact False.elim (no3 (x-d-d) (by omega) c0 c1
        (by simpa [show x-d-d+2*d=x by omega] using hc))
def ak (c:Nat->Bool) (j d n m:Nat):=
  ∀ a,a < 349->ai j m a->a+(n-1)*d < 349/\∃ t < n,c (a+t*d)=true
def Run (c:Nat->Bool) (j d n m:Nat):=
  ∀ a,a < 349->ai j m a->a+(n-1)*d < 349/\∀ t < n,c (a+t*d)=false
lemma tu {c j d b} (fb:am c false j b):Run c j d 1 b:=by
  intro a ha h
  refine ⟨by simp; omega,?_⟩
  intro t ht
  have ht0:t=0:=by omega
  subst ht0
  simpa using fb a ha h
lemma av {c j g d p q m1 m2}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 163) (hm2:ae g m2)
    (h1:Run c j d p m1) (h2:Run c j d q m2) :
    Run c j d (p+q) (m1 &&& ah (af g (low 349)) (p*d) m2):=by
  intro a ha h
  obtain ⟨b1,b2⟩:=bit_and.mp h
  obtain ⟨ha2,bm2⟩:=aj hj ha hpd hm2 b2
  obtain ⟨hb1,hf1⟩:=h1 a ha b1
  obtain ⟨hb2,hf2⟩:=h2 (a+p*d) ha2 bm2
  have ud:(p+q-1)*d=p*d+(q-1)*d:=by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [ud]; omega,?_⟩
  intro t ht
  by_cases htp:t < p
  · exact hf1 t htp
  · have hq':=hf2 (t-p) (by omega)
    have heq:a+p*d+(t-p)*d=a+t*d:=by
      rw [Nat.sub_mul]
      have:=Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'
lemma qe {c j g d} (hj:j < 2^g) (hn:¬ pt c) (hd:0 < d) (hd':d ≤ 19) :
    ak c j d 19
      (ah (af g (low 349)) (6*d)
        (ah (af g (low 349)) (6*d)
          (ah (af g (low 349)) (6*d) (af g (low 349))))):=by
  intro a ha h
  obtain ⟨h1,b1⟩:=aj hj ha (by omega) ar h
  obtain ⟨h2,b2⟩:=aj hj h1 (by omega) ar b1
  obtain ⟨h3,_⟩:=aj hj h2 (by omega) (pw g) b2
  have pc:a+18*d < 349:=by omega
  refine ⟨pc,?_⟩
  by_contra! hall
  apply hn
  refine ⟨false,a,d,hd,pc,?_⟩
  intro t _
  have hne:=hall t.val t.isLt
  cases hc:c (a+t.val*d) with
  | false=>rfl
  | true=>exact False.elim (hne hc)
lemma bg {c j d n m1 m2} (h1:ak c j d n m1) (h2:ak c j d n m2) :
    ak c j d n (m1 ||| m2):=
  fun a ha h=>(bit_or.mp h).elim (h1 a ha) (h2 a ha)
lemma oy {c j g d p q st r}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 326) (hmr:ae g r)
    (hs:ak c j d (p+q) st) (hr:Run c j d q r) :
    ak c j d p (st &&& shR (af g (low 349)) (p*d) r):=by
  intro a ha h
  obtain ⟨b1,b2⟩:=bit_and.mp h
  obtain ⟨hb,t,ht,hct⟩:=hs a ha b1
  obtain ⟨ha2,br⟩:=be hj ha hpd hmr b2
  obtain ⟨_,hfr⟩:=hr (a+p*d) ha2 br
  have hle:(p-1)*d ≤ (p+q-1)*d:=Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega,?_⟩
  by_cases htp:t < p
  · exact ⟨t,htp,hct⟩
  · have hf:=hfr (t-p) (by omega)
    have heq:a+p*d+(t-p)*d=a+t*d:=by
      rw [Nat.sub_mul]
      have:=Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq,hct] at hf
    exact Bool.noConfusion hf
lemma bk {c j g d p q st r}
    (hj:j < 2^g) (_hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 326) (hmst:ae g st)
    (hs:ak c j d (p+q) st) (hr:Run c j d p r) :
    ak c j d q (shL (af g (low 349)) (p*d) (st &&& r)):=by
  intro a ha h
  obtain ⟨hpa,hsr⟩:=pb hj ha hpd (ad hmst) h
  obtain ⟨bst,br⟩:=bit_and.mp hsr
  obtain ⟨hb,t,ht,hct⟩:=hs (a-p*d) (by omega) bst
  obtain ⟨_,hfr⟩:=hr (a-p*d) (by omega) br
  have ud:(p+q-1)*d=p*d+(q-1)*d:=by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [ud] at hb; omega,?_⟩
  by_cases htp:t < p
  · have hf:=hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t-p,by omega,?_⟩
    have heq:a+(t-p)*d=a-p*d+t*d:=by
      rw [Nat.sub_mul]
      have:=Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]
lemma ba {c j g d p q st r}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 163) (hmr:ae g r)
    (hs:ak c j d (p+q) st) (hr:Run c j d q r) :
    ak c j d p (st &&& ah (af g (low 349)) (p*d) r):=by
  have h:=oy hj hp hq (by omega) hmr hs hr
  simpa [shR,hpd] using h
lemma aq {c j g d p q st r}
    (hj:j < 2^g) (hp:0 < p) (hq:0 < q) (hpd:p*d ≤ 163) (hmst:ae g st)
    (hs:ak c j d (p+q) st) (hr:Run c j d p r) :
    ak c j d q (au (af g (low 349)) (p*d) (st &&& r)):=by
  have h:=bk hj hp hq (by omega) hmst hs hr
  simpa [shL,hpd] using h
lemma qf {c j g d st b}
    (hj:j < 2^g) (hd:d ≤ 163) (hmst:ae g st) (hmb:ae g b)
    (hs:ak c j d 2 st) (fb:am c false j b) :
    am c true j
      ((st &&& ah (af g (low 349)) d b) ||| au (af g (low 349)) d (st &&& b)):=by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst,br⟩:=bit_and.mp h1
    obtain ⟨_,t,ht,hct⟩:=hs x hx bst
    obtain ⟨hx1,bb⟩:=aj hj hx hd hmb br
    have hf1:=fb _ hx1 bb
    have hv:t=0\/t=1:=by omega
    rcases hv with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx,hsb⟩:=bc hj hx hd (ad hmst) h2
    obtain ⟨bst,bb⟩:=bit_and.mp hsb
    obtain ⟨_,t,ht,hct⟩:=hs (x-d) (by omega) bst
    have hf0:=fb _ (by omega) bb
    have hv:t=0\/t=1:=by omega
    rcases hv with rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul,show x-d+d=x by omega] at hct; exact hct
lemma bo {c j g d st b}
    (hj:j < 2^g) (hd:2*d ≤ 163) (hmst:ae g st) (hmb:ae g b)
    (hs:ak c j d 3 st) (fb:am c false j b) :
    am c true j
      (((st &&& ah (af g (low 349)) d b &&& ah (af g (low 349)) (2*d) b) |||
        au (af g (low 349)) d (st &&& b &&& ah (af g (low 349)) (2*d) b)) |||
       au (af g (low 349)) (2*d) (st &&& b &&& ah (af g (low 349)) d b)):=by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a,br2⟩:=bit_and.mp h1
      obtain ⟨bst,br1⟩:=bit_and.mp h1a
      obtain ⟨_,t,ht,hct⟩:=hs x hx bst
      obtain ⟨hx1,bb1⟩:=aj hj hx (by omega) hmb br1
      obtain ⟨hx2,bb2⟩:=aj hj hx hd hmb br2
      have hf1:=fb _ hx1 bb1
      have hf2:=fb _ hx2 bb2
      have hv:t=0\/t=1\/t=2:=by omega
      rcases hv with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx,h'⟩:=bc hj hx (by omega) (ad (ad hmst)) h2
      obtain ⟨h2a,br2⟩:=bit_and.mp h'
      obtain ⟨bst,bb0⟩:=bit_and.mp h2a
      obtain ⟨_,t,ht,hct⟩:=hs (x-d) (by omega) bst
      obtain ⟨hx2,bb2⟩:=aj hj (by omega) hd hmb br2
      have hf0:=fb _ (by omega) bb0
      have hf2:=fb _ hx2 bb2
      have hv:t=0\/t=1\/t=2:=by omega
      rcases hv with rfl | rfl | rfl
      · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul,show x-d+d=x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx,h'⟩:=bc hj hx hd (ad (ad hmst)) h3
    obtain ⟨h3a,br1⟩:=bit_and.mp h'
    obtain ⟨bst,bb0⟩:=bit_and.mp h3a
    obtain ⟨_,t,ht,hct⟩:=hs (x-2*d) (by omega) bst
    obtain ⟨hx1,bb1⟩:=aj hj (by omega) (by omega) hmb br1
    have hf0:=fb _ (by omega) bb0
    have hf1:=fb _ hx1 bb1
    have hv:t=0\/t=1\/t=2:=by omega
    rcases hv with rfl | rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x-2*d+2*d=x by omega] using hct
def pf (M d b:Nat):Nat:=
  let b1:=b
  let b2:=b1 &&& ah M (1*d) b1
  let b3:=b2 &&& ah M (2*d) b1
  let b4:=b2 &&& ah M (2*d) b2
  let b5:=b3 &&& ah M (3*d) b2
  let b9:=b5 &&& ah M (5*d) b4
  let b10:=b5 &&& ah M (5*d) b5
  let qa:=ah M (6*d) (ah M (6*d) (ah M (6*d) M))
  let l19:=qa &&& shR M (10*d) b9
  let r19:=shL M (10*d) (qa &&& b10)
  let qb:=l19
  let l10:=qb &&& ah M (5*d) b5
  let r10:=au M (5*d) (qb &&& b5)
  let st9:=r19
  let l9:=st9 &&& ah M (5*d) b4
  let r9:=au M (5*d) (st9 &&& b5)
  let st5:=l10 ||| r10 ||| l9
  let l5:=st5 &&& ah M (3*d) b2
  let r5:=au M (3*d) (st5 &&& b3)
  let st4:=r9
  let l4:=st4 &&& ah M (2*d) b2
  let r4:=au M (2*d) (st4 &&& b2)
  let st2:=r5 ||| l4 ||| r4
  let st3:=l5
  let f2:=(st2 &&& ah M d b) ||| au M d (st2 &&& b)
  let f3:=(st3 &&& ah M d b &&& ah M (2*d) b) |||
            au M d (st3 &&& b &&& ah M (2*d) b) |||
            au M (2*d) (st3 &&& b &&& ah M d b)
  f2 ||| f3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma lf {c:Nat->Bool} {j g d b:Nat}
    (hj:j < 2^g) (hn:¬ pt c) (hd:0 < d) (hd':d ≤ 19)
    (hmb:ae g b) (fb:am c false j b) :
    am c true j (pf (af g (low 349)) d b):=by
  let M:=af g (low 349)
  let b1:=b
  have hr1:Run c j d 1 b1:=tu fb
  have hm1:ae g b1:=hmb
  let b2:=b1 &&& ah M (1*d) b1
  have hr2:Run c j d 2 b2:=av (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr1 hr1
  have hm2:ae g b2:=ad hm1
  let b3:=b2 &&& ah M (2*d) b1
  have hr3:Run c j d 3 b3:=av (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr2 hr1
  have hm3:ae g b3:=ad hm2
  let b4:=b2 &&& ah M (2*d) b2
  have hr4:Run c j d 4 b4:=av (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr2 hr2
  have hm4:ae g b4:=ad hm2
  let b5:=b3 &&& ah M (3*d) b2
  have hr5:Run c j d 5 b5:=av (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr3 hr2
  have hm5:ae g b5:=ad hm3
  let b9:=b5 &&& ah M (5*d) b4
  have hr9:Run c j d 9 b9:=av (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 hr5 hr4
  have hm9:ae g b9:=ad hm5
  let b10:=b5 &&& ah M (5*d) b5
  have ue:Run c j d 10 b10:=av (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 hr5 hr5
  have uw:ae g b10:=ad hm5
  let qa:=ah M (6*d) (ah M (6*d) (ah M (6*d) M))
  have h19:ak c j d 19 qa:=qe hj hn hd hd'
  have un:ae g qa:=ar
  let l19:=qa &&& shR M (10*d) b9
  have ut:ak c j d 10 l19:=oy (p:=10) (q:=9) hj (by decide) (by decide) (by omega) hm9 h19 hr9
  let r19:=shL M (10*d) (qa &&& b10)
  have ur:ak c j d 9 r19:=bk (p:=10) (q:=9) hj (by decide) (by decide) (by omega) un h19 ue
  let qb:=l19
  have h10:ak c j d 10 qb:=ut
  have uo:ae g qb:=(ad un)
  let l10:=qb &&& ah M (5*d) b5
  have uu:ak c j d 5 l10:=ba (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 h10 hr5
  let r10:=au M (5*d) (qb &&& b5)
  have ue:ak c j d 5 r10:=aq (p:=5) (q:=5) hj (by decide) (by decide) (by omega) uo h10 hr5
  let st9:=r19
  have h9:ak c j d 9 st9:=ur
  have ms9:ae g st9:=bm
  let l9:=st9 &&& ah M (5*d) b4
  have hl9:ak c j d 5 l9:=ba (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 h9 hr4
  let r9:=au M (5*d) (st9 &&& b5)
  have hr9:ak c j d 4 r9:=aq (p:=5) (q:=4) hj (by decide) (by decide) (by omega) ms9 h9 hr5
  let st5:=l10 ||| r10 ||| l9
  have h5:ak c j d 5 st5:=bg (bg uu ue) hl9
  have ms5:ae g st5:=bd (bd (ad uo) ao) (ad ms9)
  let l5:=st5 &&& ah M (3*d) b2
  have hl5:ak c j d 3 l5:=ba (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 h5 hr2
  let r5:=au M (3*d) (st5 &&& b3)
  have hr5:ak c j d 2 r5:=aq (p:=3) (q:=2) hj (by decide) (by decide) (by omega) ms5 h5 hr3
  let st4:=r9
  have h4:ak c j d 4 st4:=hr9
  have ms4:ae g st4:=ao
  let l4:=st4 &&& ah M (2*d) b2
  have hl4:ak c j d 2 l4:=ba (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 h4 hr2
  let r4:=au M (2*d) (st4 &&& b2)
  have hr4:ak c j d 2 r4:=aq (p:=2) (q:=2) hj (by decide) (by decide) (by omega) ms4 h4 hr2
  let st2:=r5 ||| l4 ||| r4
  have h2:ak c j d 2 st2:=(bg (bg hr5 hl4) hr4)
  have ms2:ae g st2:=(bd (bd ao (ad ms4)) ao)
  let st3:=l5
  have h3:ak c j d 3 st3:=hl5
  have ms3:ae g st3:=(ad ms5)
  exact bh (qf hj (by omega) ms2 hmb h2 fb) (bo hj (by omega) ms3 hmb h3 fb)
def bf (f:Nat->Nat):Nat->Nat
  | 0=>0
  | n+1=>bf f n ||| f (n+1)
lemma pa {c b j n f} (h:∀ d,0 < d->d ≤ n->am c b j (f d)) :
    am c b j (bf f n):=by
  induction n with
  | zero=>intro x _ hh; simp [bf,ai,Bit] at hh
  | succ n ih=>
    exact bh (ih (fun d hd hb=>h d hd (by omega))) (h (n+1) (by omega) (by omega))
def aw:=Nat × Nat
def le (c:Nat->Bool) (j:Nat) (s:aw):=
  am c true j s.1/\am c false j s.2
def ld (c:Nat->Bool) (g j:Nat) (s:aw):=
  le c j s/\ae g s.1/\ae g s.2
def uc (M:Nat) (s:aw):aw:=
  let b:=(s.2 ||| bf (fun d=>pe M d s.1) 174) &&& M
  ((s.1 ||| bf (fun d=>pf M d b) 19) &&& M,b)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pz {c j g s} (hj:j < 2^g) (hn:¬ pt c) (hs:ld c g j s) :
    ld c g j (uc (af g (low 349)) s):=by
  unfold uc
  let b:=(s.2 ||| bf (fun d=>pe (af g (low 349)) d s.1) 174) &&& af g (low 349)
  have fb:am c false j b:=
    an (bh hs.1.2 (pa (n:=174) fun d hd hb=>pd hj hn hd hb hs.2.1 hs.1.1))
  have fr:am c true j ((s.1 ||| bf (fun d=>pf (af g (low 349)) d b) 19) &&& af g (low 349)):=
    an (bh hs.1.1 (pa (n:=19) fun d hd hb=>lf hj hn hd hb ag fb))
  exact ⟨⟨fr,fb⟩,ag,ag⟩
def ps (M:Nat):Nat->aw->aw
  | 0,s=>s
  | n+1,s=>ps M n (uc M s)
lemma ox {c j g} (hj:j < 2^g) (hn:¬ pt c) (n:Nat) (s:aw)
    (hs:ld c g j s):ld c g j (ps (af g (low 349)) n s):=by
  induction n generalizing s with
  | zero=>exact hs
  | succ n ih=>exact ih _ (pz hj hn hs)
def bi:Nat->Nat->Nat
  | 0,m=>m
  | n+1,m=>
    let v:=bi n m
    v ||| (v >>> (2^n))
lemma px (n m i) (h:Bit (bi n m) i):∃ x < 2^n,Bit m (i+x):=by
  induction n generalizing i with
  | zero=>exact ⟨0,by decide,by simpa [bi] using h⟩
  | succ n ih=>
    rcases bit_or.mp h with h | h
    · obtain ⟨x,hx,hb⟩:=ih _ h
      exact ⟨x,by rw [Nat.pow_succ]; omega,hb⟩
    · obtain ⟨x,hx,hb⟩:=ih _ (bit_down.mp h)
      exact ⟨2^n+x,by rw [Nat.pow_succ]; omega,by simpa [Nat.add_assoc] using hb⟩
def qh (g size M:Nat) (s:aw):Bool:=
  let ty:=s.1 &&& s.2 &&& M
  let ua:=af g 1 &&& low (512*size)
  (bi 9 ty &&& ua) == ua
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma pg {c j g n s} (hj:j < 2^g) (hj':j < n) (hs:le c j s) :
    qh g n (af g (low 349)) s ≠ true:=by
  intro h
  have hh:=beq_iff_eq.mp h
  have ub:Bit (af g 1 &&& low (512*n)) (512*j):=by
    apply bit_and.mpr
    refine ⟨?_,bit_low.mpr (by omega)⟩
    exact (bj g (m:=1) (x:=0) (by decide +kernel) hj (by decide)).mpr (by rfl)
  rw [← hh] at ub
  obtain ⟨x,hx,hc⟩:=px 9 _ _ (bit_and.mp ub).1
  obtain ⟨colors,mask⟩:=bit_and.mp hc
  have hx':=bit_low.mp ((bj g (by decide +kernel:low 349 < 2^512) hj hx).mp mask)
  obtain ⟨hr,hb⟩:=bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))
structure Block where
  size:Nat
  red:Nat
  blue:Nat
  tailCode:Nat
def up (s:aw) (next:Nat):Block:=⟨1,s.1,s.2,next⟩
def as:Nat->Nat->aw->Block
  | 0,code,s=>up s code
  | h+1,code,s=>
    if code%2=0 then up s (code >>> 1) else
    let p:=(code >>> 1)%512
    let bit:=1 <<< p
    let l:=as h (code >>> 10) (s.1 ||| bit,s.2)
    let r:=as h l.tailCode (s.1,s.2 ||| bit)
    ⟨l.size+r.size,ap (512*l.size) l.red r.red,
      ap (512*l.size) l.blue r.blue,r.tailCode⟩
lemma al {c b p m} (h:am c b 0 m) (hp:c p=b) :
    am c b 0 (m ||| (1 <<< p)):=by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e:p=x:=by simpa [ai,Bit,Nat.shiftLeft_eq,Nat.testBit_two_pow] using h2
    exact e ▸ hp
lemma oz {c b j n a d} (hj:j < n) (h:am c b j a) :
    am c b j (ap (512*n) a d):=
  fun x hx hb=>h x hx ((tv (by omega:512*j+x < 512*n)).mp hb)
lemma bn {c b j n a d} (h:am c b j d) :
    am c b (n+j) (ap (512*n) a d):=by
  intro x hx hb
  have he:=(tw (by omega:512*n ≤ 512*(n+j)+x)).mp hb
  exact h x hx (by simpa [ai,show 512*(n+j)+x-512*n=512*j+x by omega] using he)
lemma lg {c} (h code s) (hs:le c 0 s) :
    let z:=as h code s
    ∃ j < z.size,le c j (z.red,z.blue):=by
  induction h generalizing code s with
  | zero=>exact ⟨0,Nat.zero_lt_succ _,hs⟩
  | succ h ih=>
    simp only [as]
    split
    · exact ⟨0,Nat.zero_lt_succ _,hs⟩
    · let p:=(code >>> 1)%512
      let l:=as h (code >>> 10) (s.1 ||| (1 <<< p),s.2)
      cases hp:c p with
      | true=>
        obtain ⟨j,hj,hv⟩:=ih (code >>> 10) (s.1 ||| (1 <<< p),s.2) ⟨al hs.1 hp,hs.2⟩
        exact ⟨j,lt_of_lt_of_le hj (Nat.le_add_right ..),oz hj hv.1,oz hj hv.2⟩
      | false=>
        obtain ⟨j,hj,hv⟩:=ih l.tailCode (s.1,s.2 ||| (1 <<< p)) ⟨hs.1,al hs.2 hp⟩
        exact ⟨l.size+j,Nat.add_lt_add_left hj l.size,bn hv.1,bn hv.2⟩
def qc (g rounds height code:Nat) (s:aw):Bool:=
  let z:=as (height+1) code s
  let M:=af g (low 349)
  decide (z.size ≤ 2^g) && qh g z.size M (ps M rounds (z.red &&& M,z.blue &&& M))
def aa (s:aw):=∀ c,¬ pt c->le c 0 s->False
lemma qg {g rounds height code:Nat} {s} (h:qc g rounds height code s=true) :
    aa s:=by
  intro c hn hs
  obtain ⟨j,hj,hv⟩:=lg (height+1) code s hs
  simp only [qc,Bool.and_eq_true,decide_eq_true_eq] at h
  have hj':=lt_of_lt_of_le hj h.1
  have hvm:ld c g j ( (as (height+1) code s).red &&& af g (low 349),
                            (as (height+1) code s).blue &&& af g (low 349) ):=
    ⟨⟨an hv.1,an hv.2⟩,ag,ag⟩
  exact pg hj' hj (ox hj' hn rounds _ hvm).1 h.2
lemma ac (p:Nat) {r b:Nat}
    (hl:aa (r ||| (1 <<< p),b)) (hr:aa (r,b ||| (1 <<< p))) :
    aa (r,b):=by
  intro c hn hs
  cases hp:c p with
  | true=>exact hl c hn ⟨al hs.1 hp,hs.2⟩
  | false=>exact hr c hn ⟨hs.1,al hs.2 hp⟩
theorem ab (g rounds height code:ℕ) {s:aw}
    (ok:qc g rounds height code s=true):aa s:=qg ok
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem py:aa (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
  have pq:aa (0x1000000000000000000000000400000000100002000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      (ab 6 7 11 0x57c1272764fb6e87ad62be1d33ad0f24ec3ab62d6bf8cc8f39cb12730ee99c16054f0b9b6e1e786d991c10a7a064ec53ceb87d8117308196b7e61b61cef (by decide +kernel))
      (ab 8 8 11 0x3ee36e9991357c181705e71330d3c3674d6b6dcc39de1de1733bc47a3be8fc9f6dd0f2beb58c0857d031271454ed0f86c1d68792774c56494a1924e77b0ead82ea3e2cc8949451d6dbabe3a23ada544c6dc19934acd9b744c142949d6afa661276ac57db71ab6956b5fc85c9381b6d58eb57de70eb61c79ce70eb093abe818f3a1739dcb1f318115f27de73f2044e1717f79dab86dd10ef0f3a1740d5f2173ce8790b8eebce73b9621d79c4a61f42e86c5ac5d5737ddc131c11ea0644da585c90de71f90d5bce7e61b1e70778eb20719b0ef9b9a332605d33754f (by decide +kernel))
  have pp:aa (0x1000000000000000000000000400000000100002000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      (ab 7 6 11 0x43cb58ba922b3224e3f287843d993ad6b74c17387e457cda70af97f6642ff27b56fb8b597f17317f7ddc13970b8302b09452639161f0f98a28f2b08b995f64494c7e15f8a41751d6e09ab5cc8a45fc9b09b3ad5f3b5f70b09a75cc3eeacabe99b6e09496b865df3ee15b7744a45ad0f95b3e464bf221f24e6d8649363229d81d23247d21930ddd56db786c4528fd5b24f4869384a60d1b78a456cb58ae43239cb58c275882d9928a4a64574d87 (by decide +kernel))
      pq
  have po:aa (0x1000000000000000000000000000000000140002000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      (ab 8 6 12 0x11f08cce9b0ea797f15f1873bc8fd7f79c3a673a1b2d65fd1f0bfc2e79cc38dbad6f8c3a2be61c40cfba9e5fc85cfba3e0888e744ddf0b5b6e85c77d878cc2d6dba1714f2fef3c3623e1031f6768cda22a7844476b3639d7f7dcc70ad934a9f198b98fb1ce3ad7f3ce0e71e73ed7f13330eb991f0b98e75fc72d4f23e75bee94c1a2522770d8af8998eb30e77ae62e63b46ad291d339c2be5cc31d0136c768479cf0d91153c77c5cca7c36bf849c39c63a22a797f14f1dec385cce58af8e786c88a9e17366c1cf069d6bfbce29e5fe177de3d (by decide +kernel))
      (ab 7 6 10 0x1df21b2fef3b9a11f4447de1912912953c4a5732231eb962be2d6192444aca26a78b590c8c986c5ac3e50cb0e53d810b5a1e3cea78efa1b61d3b0dbc328fab611f15f7dc86488a9e898a788f94f7cc2d653d81043e0b605877e55b515dd (by decide +kernel))
  have pn:aa (0x1000000000000000000000000000000000100002000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      po
      (ab 8 8 14 0x1b730eadbba15b44411f56c865616dc44cad99b1d6d3b9afc88885cc8891494f09f3bd0379e191111cb2456641d65ad0f6dcb988f91161cef7e43f28789f15f18166d4f0f9a3e10f4454f17315f21e88ad614f452e6b022e6444432ef90c91174d8110cbe61733e434d117e61b61d5b0f891153d13775450a7b96744222f3847db71117041f653c89abe276778eb15b29e938a79131c124e77a22f3c3206da3e3adb71293a218e88bcf06888866d11865f973575 (by decide +kernel))
  have pm:aa (0x1000000000000000000000000000000000100002000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      pp
      pn
  have pl:aa (0x1000000000000000000000000000020000100008000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 8 7 13 0xe88e70b09a773d7302bc8a8f9056bbee88f9a2907c8c30e9f908aa530693e7da4e3ba122bba695f386428a7c9117e50687e4db93e36df543c1d141a7c83e5df7d50f3ad5b0cca4e34a6186643e6adc3a939a53ec3a23030c9867d50104e9860c32748659949ce70e6c3234ae887d561332739d68f894894c1a1293328f84547e5a54a43f261a8aad8514ccb020f969d7311547ceb86423e5cc75b4ae887e4cca3e2526644a4a2c321816dd270acb6e88ab634a36ec097319947ceb7d4ef (by decide +kernel))
      (ab 8 8 14 0x3a27d434a8751f088beaadbba1f63a27c447df54044a44a5f556c4a4ef5655f0baa521de88894ab24528750d83ea874c34364051f584b98949069f5202c0a9e6d82dc738606195d477a9e0f90f9915cf10c9f55143e4fab024a4ef5cceb10cbca77440c49c819453e488bf214536c454c90db40c7586da4e445f51f53f294ab6d388651f106b02266739113ea3ac34afaa023bd4f030c88a9e3ac8a9a511f2063ac88beab0873e193f214640c88bea94885ddd4328346642527785b9d6446337d47750ca0d73d8156d9b (by decide +kernel))
  have pk:aa (0x1000000000000000000000000000000000100008000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e9e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 8 12 0x15f3ec47c9994786c51dab5841153eaef87e4c31153ac73c368fad65cc2763eab5b6e28e03ec749464459b82d0fb0221e28afc8a28a28eb66c1924451528a4fbe61d21923a4eb1031d6f9beab5bbe1117e47483adf34547e4f9b3228e3264168a434d617cd9b1152225cc3f24fa06d3a9e28a28e1864fac269c4556b04fa0613b5ad0f13b34e888af91134ea782be4fac269d1f7d5b786d5b (by decide +kernel))
      (ab 8 8 13 0xf384ed4f0b0ad6c88b0afed58f886ae337d429ebabf2694695614cc8646ac8cde734afa887c2dc3ad470faad64ec9f16130e3340c3244fa6636e41a2d687c66c3bc9f8cdf5604d37e55b10116128b0f8eb20d66c4a5f50326ad864c81ab6cd81deadb26b5bf2ef8d28d3bf22b6948adad6dbc322662b63acb9828e75bf30db4e34a302778834fab02bf83330fb0234b0dab6cdbcee687d4ba9033262ea2ea7d5296ac28a1d61f27d475ab6bab56b5bbe3e21295d5ab0999f556d6b6dc336f88b097f6acb98f3851ddf6ac43ad5b369485fdab1737c56b695d1 (by decide +kernel))
  have pj:aa (0x1000000000000000000000000000000000100008000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 8 6 16 0x16b1058ba9451d70db4e30286d9b7e44ec9156b09d9113031990f8c0a9f22b36f989d84ec5d4eb86c2192064449dbf23ae1b56cb98b9b02d38b995b103094c1ad29d64edd110ca1d1d68f8d2a6620d39c4cc9d8eb7457f106b0220d6061b56d9b79c86c332bfb3643ab597321b2e62fecd8b9ad699be227614747ca7c362191d113339e1d0e786d1f5acb98515f90b5ae70589d88a58166c23e4459b2292061d1835149f64449f48ab5be622a514516291457e61b56ddd (by decide +kernel))
      pk
  have pi:aa (0x1000000000000000000000000000000000100008000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 233
      pl
      pj
  have ph:aa (0x1000000000000000000000000000008000100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 248
      (ab 7 7 10 0x7442e64464543a8a85087948a1996ace98e8ae71e8cc857d4f0768eb4cca3ae6e8c3aba839d1317f66c28e6ad4f21927632275ae65fc2763ad731331d6bfc3ae8b4a34a8748f453c0ea73ba643e85d4791429ed5947875731a55fd45 (by decide +kernel))
      (ab 8 9 13 0x11e9d11d11d14a60d07e61b2e6a788f61b1d15cd131731731733ada55fc396f287ddcb69591027c69c36436b9bf234a3963ac834332514611d6a3b3722be6adc3211569c30294c1a1455cc734d2a3f47aad8735a7644694c08c0a8a34a6647cd4566c664a2915302d3c8b0cba60a291566cd28a29730748eb36c768748ed27c88b3611f28eef9d339e4560491411fbf28a5df132bf30d914be64459b6055b08ab0221e332af874d9943673b4a29e57c8fd4708f93b2433e6939f640c9f0ed436e88694ed39c2be27273b4a88c3a1da10cc8ac09ce445f9645dd (by decide +kernel))
  have ow:aa (0x1000000000000000000000000000000008100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9de2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 8 7 14 0x28a3acfa857d0115f37457cd29d6e8842f22a1e34c758b99a522218186df5375dd1f13967d443c7c4faabee885d4d2ba27d4dd145396744ee927a3d1d6fa8949455cc72da544dab18115957c8f50f1a6114aea7351e886545914d28fc9817d50f08723d27c7e4c0bea69a0221e2eaaf8898cca1efa9ba222664695290e6c322e70ea3d51457c332f9a1e3324a4d37d4ef0775456043023245709d1751813245743dcd061a8ab9877b4a1860fa274571455cdf53add3 (by decide +kernel))
      (ab 5 7 11 0x74c7781f3864faaea7e4865069f53ba3eae5b02a38a2ba63e27d4998ba8d2a6689abe396744999d33bd73 (by decide +kernel))
  have ov:aa (0x1000000000000000000000000000000008100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 7 7 15 0x43ae88879f386506874c14240d451d70c840c43c770618ee7c8ac93e698819de3add15d4c0abe2e6302af90f7741df0c8b9906a1e53df369421ee99cd10f1453baa7ae629e43c53d73695f91d306390e9f934e1b0775453a281c7ea781de69c360a11752b45b91493e8191105b91493e8188183c9f275b56ef86045851134dd357c47a6648f4eb2dc3be87d14b0243213a28c69ba6ba88363f1dd43f22a3d6649f43df5 (by decide +kernel))
      ow
  have ou:aa (0x1000000000000000000000000000000008100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 5 6 7 0x2e6fc9a50d37d42e6d2be62be6943ac4f9f17d5331d115f7d41f65cc3e4eb11339dd1695ab (by decide +kernel))
      ov
  have ot:aa (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e6fc3ccfef9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 7 6 12 0xc89d353c8fbba0adbba1f63ac6987d51f222878e774d617e40818eb53c86c8aa3ef9bba1157cc1d6eea8a03ad0fa4ea78738eb47c77be6faba6c08cd8222b9b96f883ad4f09d39dd31d126623e1297e50f12184ec8aa7a4ee9be6ba83ac4448fb363f2e9b9a073a22c8bba087be6a78ee9f310f48a758ee95f44d1f1cb56c53c778a791f39c29e3bc8fc1623e8f5f943dd37d599 (by decide +kernel))
      (ab 8 7 13 0x26626647cc8c2e74c23e445f5114a1941a3a6fa84541d6a3a8a452ada9eeebe6c08e98fcab6ba822247d9b10f07723e4459b7755b10bb36e995f64c2ea42efa8fa945222fcab61d63323ad131f51d63eac8a1e21e40c87487df944c2844d9d6cda3e0222fcaea87b9a42e0eb605f97d47d42228a88a91139c43ae891121efabbac88874fc8adb02fa8758e722218634c758e7222fca2a0eb7743adf55159b53c252ba83754f19b3a2ada8a1d10808eb7454f5d4875457c41d60eb6451f0eb56e177d55f6addf (by decide +kernel))
  have os:aa (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e6fc3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 6 8 9 0xe690cb967d472d9934a1f3734694874fc96177db90878e70eb57ddf03ae1d7ddc17d41f3735452177d43eda57443a28654515f7947ddf572dab (by decide +kernel))
      ot
  have or:aa (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      ou
      os
  have oq:aa (0x1000000000000000000000000000000000100000002000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      ph
      or
  have op:aa (0x1000000000000000000000000000000000100000800000400201000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 7 11 0x129075a52e68e7b4b0c8d58fcaea664e79a58f40d28f634a4f9f3734222d2b9eccc1a1df1df0874db8f61b1df43688bce41a24e3ce779471291e73e28993f0eb9eba83ac57d0e90e93ef8bbe1111473b475c3a3ef1eb9e14712925144c9f8744861da4463d44c445296644a4eb79da5744332fb8f883ad476addf0b73e228e49c53c75abed5c2e2be69447acc9110779138f475999695d179df5 (by decide +kernel))
      (ab 6 7 11 0xf9bea6dd7369c1a779ce7aea69439e22647b0ebceba8e78af695d109c9815d4d2869b6e6adf506e5e739eba9a50f39cf5d4285a5014315bceba9a53e5d1175356050aea664d2bce142db9ab3e5f53ad5f (by decide +kernel))
  have oo:aa (0x1000000000000000000000000000000000100000800000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 213
      (ab 8 9 15 0x34a2e60f675beaaf857de534ab08d283ea73a063ac3ce874f2843a818eb5cda51730eb43e0eb1d43e8798f5037d61b1734a4db57c39d3b7441d6638b0a1e1d173c75ae62e6129834f89f6199835030e8929834eb12711ec36818509d6faabe08985087691e75c3a8f5e50e89d62063ad5f7d4e772c1f939e89c324324442dceb45451d068c08a2a2615f49c1ed471ce75c3214744ce5c7af28b98b98cc9d147a4fa262e62e6739d6d28518f99f714586cd321d02b91136c4fc2e7e431ccc8cc9d127da51a58f51307b1a51d4eb7d59b (by decide +kernel))
      (ab 8 6 13 0x5cc694ccb361737cdcb0c91ce3adcf04459b64ce58e5b6e1a566df315f23d72c4547cda566dcf56c0e7745470a3ba23021291ec739d6d3ae61751d620d40c8885cd2910eaea2e6d2c366dba22b24442b2db9990819117461b36c75beaaf9a756c2e6d385cc878eb1cebaba21a75cdf51616953b1452224a421d0f0c091144c665030948f675abe28a10e98eba9451d6e8831c7b13e43ae7a52b987cc878e8945252778eb5cc40c332ac9b60f675abefa88755f0c75d457cba9d63023a23ad755cc2be898f9ae62ea664eb7d4e772de7 (by decide +kernel))
  have on:aa (0x1000000000000000000000000000004000100000800000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0fb3c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 213
      (ab 7 7 10 0x147276b089d849cdb57dd110f03d98e2b22b9f651c4a423349c1923d9d694c1a7d55f72c834fa87d5451a57447d4cc8865a5744871111da2ba26043c3e938b99591d649cfaabe0aa1e5474a59b0b98d347c7d47d55f026c5551c93b3681869834c6166d130ac8309cb515131270acc3249c49e0d57d293ec9f (by decide +kernel))
      (ab 7 6 12 0x32673c6ddcb1159159d62330e8a263ad296dd7357cd38b09a74ec1757450c9f55cc2e6ba9991590fa4fabe3020ac8eb57c7b20d4328f43e93e949f6e58a28e8aea694456d2b3241a7d41a6438570d327cccc3ec08b98c09731e47451e8b9c323967cc793ed2966de7 (by decide +kernel))
  have om:aa (0x1000000000000000000000000000000000100000800000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0fb3c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      on
      (ab 6 7 9 0x8759320d103874874eb5cc64c745cf17339e9d8e89e710e8745138f5e773d9b0faa3d514644b9be611ebce89aea1031738f61d73dcb51c4ec0ed7945cc4fa517d5c120d73d9b0ed20d39c5863d72dab (by decide +kernel))
  have ol:aa (0x1000000000000000000000000000000000100000800000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      oo
      om
  have oj:aa (0x1000000000000000000000000000000000100000800000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 153
      op
      ol
  have oi:aa (0x1000000000000000000000000000000008100000020000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 6 7 11 0x39a7d469e1d3ac44cac86acf93ad5f5d4445a57441de56da72be2be4459110e9f969ce595f3ba8987761915f34e13a88beac08af90e99107b44c1861ee19605473ad450d59a564422a8ce1960529 (by decide +kernel))
      (ab 7 7 11 0x28a72c44cc30eb69c2c30f8b094586c5d4a29f922ad3a761a528a4ec69cc31cb865470a3a8a28e94ba67784d9451d6322322915cd30c6447ddd14ec079585f928a1917dda572c7941da9d8769d70e9f509f3eaee87d53b0c31291ec8a9d651430c75aeae6b4e8f8c0860475b56d2844c3eceb7442b2618745e744c864fb9d694aea3e27d440e1d0ee9f10e774cfb85c47cfab5621d3e2ba8c8b5675a8aaf8d383ada557d33 (by decide +kernel))
  have oh:aa (0x1000000000000000000000000000000000100000020000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e6fc3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 7 9 15 0x11347c5155f1453bc3bdc114710d92979ce99333bc322f281e49487d0c92524461f72dcd47ca7bf2013f0fb72e0bca382fa8e084f8965290698eb51c0a26993ea2be6eea9ec08e68878c0a6644c75abe3f274c738898eb1cd1cd0d31d631c6184e93ef3a26a78e78642261da75b9a1e753c53ceb875d110f15b53c222f38adc3e898a78e70c73bc87d0f4ec79c879d6fa98170575 (by decide +kernel))
      (ab 7 8 12 0x39a43ae89f50e8a3e7d5ab07d5616041dec98e69f5605451451f6252998eb145302898a2861a5244c758758e88eb4a5333bd751611594a43ec48b0cb56a2874575193515130748519de44d292c29984cdd10e73a2c89d6d2b961f51116ad8110cb02948d28e6c521de31c7381ecc71ce75c3ae8887439c39ceb57d751011d644473b4a0c744c758a38ee9f539c88b02a280fb222638f60e931c9f1ced29068964e70a315c324eb7d5814a5cb53de7 (by decide +kernel))
  have og:aa (0x1000000000000000000000000000000000100000020000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      oi
      oh
  have oe:aa (0x1000000000000000000000000000000000100000020000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 7 8 13 0x72d9151c19172ccda524523970ea8a32275abe18657cb08864fc986a28864fca8a9d8898fc9d34ec8344a5d33ac15b23e7593b08190f1d661861a22a2bf2dbb4e21f74d0cb36e68645cb19b396739d11611131d63bd4719139d1512920d43ae8aea33615f44c644eb72c3ba39d3b1d6b0872e3d745a54cc10cb9666da5219605290eea451b78755f47a47ad39cb1dd1818659b51451423d86e1d5d457ccd90d9199ce4a61d1e78f5a57454f (by decide +kernel))
      og
  have od:aa (0x1000000000000000000000000000000000100000040000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 7 6 12 0x81881abe0a313b0d9d62331f91d70da1e9d83825655f07387b31c6e49f3ec2844e9d6f39cf0e70c08759cef39cf57dcb4cc2bec98af9f56dc7e5cf09d91164c73cfc93e3263ac88abef3ab61f986cc0847cdb0c916e758648b707d27d3b222878e702b30e9f515927d032230d8e09cb39c7d58157dd3 (by decide +kernel))
      (ab 7 7 11 0x21d07d8e73ad3b28a089ba2638d59e72265150f1d139dcb2193e27d4758dbba673c21d40e1b0ac8eb40c43aac8f39d70d9f22b21df3822b30dbce759ce0a3ab273a22e890f9813ea1334048750310e9f5564f910344411e818f391ebea7c9d628e1478cdcf0cca66f39cee8b561d61cf51ce9a062268888993314709d136f39d67388787da6636e3e2e7a0641a7d58105b947744eb14539dab72d5f (by decide +kernel))
  have oc:aa (0x1000000000000000000000000000000000100000040000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 8 8 14 0x28a1f64fa770f86193b73c0eb1927784a5e727c1927789493ee9873cfcc3639e7e5d347cfb69c466db844c759590d31de3acaca52dbba272c0f92b28f87ca4ee9b4e24e6048987450c9868f95903e9de888899812222454a5d31a73270dc1a1de47d069d6f3860489bce6dc40ceb7d55f0f9881bf2a38fcb4e34e34a74e1f11f30244434d0fba6af8d28cc8eb57e1b79c206a3a1973d9b0949a70c0a522523270d8eb0cd99386c49c47d1327c875295642524fa22e8bce1117443ac3ae1b835cf57d33 (by decide +kernel))
      (ab 6 9 10 0x3727d4e89f1114ba27d87dc363ea74515a1b3ac199734664445d14cde70998eb875cf66c4cdab1d13562223ef0e9cf66c998d58d3914a1d744fb6ddd3 (by decide +kernel))
  have ob:aa (0x1000000000000000000000000000000000100000040000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      od
      oc
  have oa:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefffe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 7 8 11 0x4ec0c3584d31614edb714529e28a9db9e43214534aa7bba34b06814f515e76ace5914b6efaabe14779c835cf0438c31f55144f911332f39069f574e1f106b568648350cbe651c4b28a5dd432432fac2e2297747ce191f3835cf53d9b (by decide +kernel))
      (ab 7 7 11 0x734ee8e9beac88e69f53bc734ee8e983bce772c43c72ce99ce7588784f9d334d3b7d41d651c99bba3ba8647cdf574d9b53c3bc5143ea695031f5515d347c514664515cf66d131a54cc795068a2bba41ad58356a2bca695cb0d2a666ac6ac998d294574e171dd08f90d8eb51d138642760d73d9b1993a609d86ceb3962174cce9b3619186ce9a336adf553d5f (by decide +kernel))
  have nz:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfefbfe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      ob
      oa
  have ny:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfef9fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      oe
      nz
  have nx:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79fe0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      oj
      ny
  have nw:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      oq
      nx
  have nv:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      pi
      nw
  have nu:aa (0x1000000000000000000000000000000000100000000000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      pm
      nv
  have nt:aa (0x1000000000000000000000000000000000140000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfcf9de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 6 7 10 0x405031f647c2b3058e74cc7586aced85c1ce87df93e61da226738ef1d70bb7e23e1f951c77a2a3ea7447e4f98a31821111da7d5153adbf645b71d108a91f99428e3ae3f15f8ce1d05a8ad64645865cf (by decide +kernel))
      (ab 7 7 14 0x21f7e447c738dd4cc3560cc9cf05a6674d5f01da444ad1bafcb560e71d63bc6ec32f9851c2ea783754f73d9b1111ab42e2331ba7d86e9ce43c44cad8dd0dd39d270dd0dd39cc89d6f9857e0b1ce99b7e1e51d6df8afbba2bead8888508c91bb0c8878c91bafaa9edb828c85d5f36c864518518c1192939f642e7cd0e8cc9b77d4dd03e449cfb454ad1ba758874664dbbea6e9cee99328f9c8a3967461d73d6b (by decide +kernel))
  have ns:aa (0x1000000000000000000000000000000000140000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfc79de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 7 12 0x77dab0b50b539ccdbce73c87c608cd9e5089bce36f0b9cf5cc332f3a667cc3b4b98444ad1ce8a9d70cb7e03ee331bab5be616a2b466cdd14739de70dbc2e73cf9a1d1ce8aba21471d64eccdbce1f35accd8cca761ba16a3247ccdd3bd330ed22a374eb6fdf5 (by decide +kernel))
      nt
  have nr:aa (0x1000000000000000000000000000000000140000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 8 7 13 0x1df3ec8f83b51f26651de73a6e88336f3c361cee985adf71dd416b9836c7398215b5ac146809b637e202b59d6568dd74db7047d6b049c75c3656ab615b49ca79baee8df8ad97f5ade57cc794f38f2be677c32105c322e70f8eb6fcdc88f9d34443ba6e4819730dd74c753046e40dcbbead93353d9b173266df8888e774cb57e45ac53c6fcef4cc302efab62fe7dd73024e3acad1baeeb6e16b222998b59d6dfc362b60ad87415a6d8eb3230da3e40456cdd74df5 (by decide +kernel))
      ns
  have nq:aa (0x1000000000000000000000000000000000140000000000400011000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 5 11 0x2e624e61d5b1d6fcc1a0f396ae08608af1e728c734db9d661dd38643cf1e90c8b983ecb55fde787439c7d9e70c115efb9d310f2263ce15f64c999877dcfb2d477c18261d6b7dce99d706ba20b9bee2666ae1b7447ddc111ea1e23e53ca324e2d65cceb1272193ad8774df5 (by decide +kernel))
      (ab 8 7 13 0x9990c9f574d8756c4cd0c9d339e43261ce7ab6cd82d475a1b1871f63ac3ad336ad5f0d58e8c7afa839ee09f34365ac32cdafe36e0bfa66f98899331362173ec8989b5fdab30e1b76acf98874fb18728c898a79134ce1b73c3a4e98e98e973ceb6fc43afb8af8878eb6fce9c2e265865cf66d7307cc18226675be685de56fe1911f1f71f7436e7a9e6dddd1b717f2e686dcf30e2191d63ed7f1f717f86ce9a2241a226fb90ec368fb32e88c39f71c11132173ac3bc75a6661e1b6fc4cc57d131c13a2b9b6e43a49cdb8ad8b99d647c864ef61dd37d56b (by decide +kernel))
  have np:aa (0x1000000000000000000000000000000000140000000000400011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      nq
      (ab 6 6 11 0x29e5fc648e723d41ac18649d22847d45ac396b995f2d660e173a430ead88aae63a22e673afe60cc11923e856c192df8e7ad63ce24f069f560d7f1f4b5 (by decide +kernel))
  have no:aa (0x1000000000000000000000000000000000140000020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 5 7 9 0x1b63bd4701f33bd153eaada1eb590e8f28dd86447e0b4369d86e8ad0ef454eb (by decide +kernel))
      (ab 8 6 13 0xc88c16fcbf847df92196447457f2192225fcc16dc7d472c2023b4e779d4f0e5c163970f87594f23f0dabe0c918221d3b4874649d656a0243a6ea8e3228f50e88acc89368991f0874ed0c93ac6ea8ea788f94f57c4327d5010faa192b5132193ea6ead61ce1d631d6b3a2bfb6ed5829ed59d357cdf85686aced29e3ee4450f9229ce8f9d20eb51c778e7455cb1cb0ed1d315f56c8f9923ea864ad2193ea6e95e222745916dc0c12dcb585adf531c818eb6fce8aff0b81d385e4519129f19c3221931c864e8a061ba2b4eb875cf (by decide +kernel))
  have nn:aa (0x1000000000000000000000000000000000140000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67bdf0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 7 12 0x20b1277cc49c72d0f1df0b83243f2df95a27e1f1cb1f542ee9a1e3323ba7d6173a6afb6e0ef86475b9e3e621e3ec49ca39d6e98df87ce193e2e78dc9d10af7d5d33bd8701bb0c9f639df311e9f51cb3a70ca0222223d49c9151e8eb2dced1ce8990c9f5375ab21973d4f0f29f33eadf86aced744865cf074486df57cdbf1e53ea745ab1f3436745cf44d7f (by decide +kernel))
      (ab 6 7 10 0x1cf44c1f36fc7cd4f66cc383bca78eb2061de36c75ba70cb9ead873e1b03750351dab0faa8e1f513e64a763561da51d3b44dbf0f2c363caf98eb1f340ce881f73b61b40c6fc3e63ac88b7e6ad4f44df566d7f (by decide +kernel))
  have nm:aa (0x1000000000000000000000000000000000140000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      no
      nn
  have nl:aa (0x1000000000000000000000000000000000140000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 7 11 0x5688f9d314724e53cbf91f86cdd0c116a3ce744ad1f314f20235686d1f7dc664f98eb30e48a7dd1f74cdd86456c56cb99ba20216ae98e68fb856a22e9a3e23e6fc2d460ba66ec32fc87583b4dd77415b0eba2f88744ed14f14f2be8991f375f5 (by decide +kernel))
      nm
  have nk:aa (0x1000000000000000000000000000000000141000000000400001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 8 12 0x10c8a7899afe47c40c899337dc6dce797f86cd5ba228e1f721943b0d9daa7843f0cba6486fb89961986d1f77429e44c99844ce99333ac9959b865cf0e99921cf3a70fa3e1924454f77443e8f8a3a9e2fe6dce7a261da4868fc2e1059cf31c308afc2e8f8ed3ac39e81885ce7afe898a3a9e24e48686dcf42e61d1f0bf9da47ceb875d17c46ac3263acd5a8ea78e0a1b56c7dc8647ddd186d1f21d74df5 (by decide +kernel))
      (ab 7 7 11 0x51c3a6c3ab611311f3adf117f86c41a7682b276a063ae1b23e3261f13ea7699386d4f0c0ab653cbfa66d5abe14786cc09871f31f54cce990cb9ea7856ca79133b409b3b43a276c368187387461d47a7694f44d471111cf864fa828f0e96a0ed31e1b745335fd9b (by decide +kernel))
  have nj:aa (0x1000000000000000000000000000000000141000000000400001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 8 7 12 0x87cfba1b2193ea74430e3ae1d74d6b10f24e8345acc3bea86475849ca38df9d147a7d4ef3b5032174163ba7d50c96b122a4f0d8759b742ee9c3e8fab63ee3eb0d8eb1594cc76886c999130518ea7596b7c511111432e68f3851c89b56ef87d9132175adf12174323ce85cfb222fb8a38f9bee1b64447dc2e28e1f67691179e1b7448750b9f10c39e786e19222e9a9e2d644c53ce703ed4f39dd11d11d11cea78fba173ce31c0ed875f17449161944d9b21b2665ac39c7461b53c8651ea26fa844df50ed1f742e15f7c4c75ac753ad7f (by decide +kernel))
      nk
  have ni:aa (0x1000000000000000000000000000000000141000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 86
      (ab 8 7 13 0xad87db06768e88e8830e8a9d23b475c32a790684edf38643b449c9d992f8ab6e783ba865cf56cbf86fccd90c9dd5ac36d0db0ead8cdaff0f90c8ad98715b7e61f17f85d8347c3b41923b53b13b61c22ac088ab0e302a7b36ad8a383e27d4e58e594f3eb0d9da81ab647c82c41673c75ab61d6778cdaff0da66af8e883ac76b5651d4f074bba7d4f88eea190ed192f8b9ead8c397f11353d1f5ac56c3b45ac4ec3b464a9f0dab647abf9f63ce7d50c8fbad623d432c087da76ad89387da764324454f86cef23d21d3ce85cfb44c4327c47c6179151f60cc7 (by decide +kernel))
      (ab 5 8 7 0x2be66d4f19b5fc83583047cef2b639ebfad6133306bf95b3247d (by decide +kernel))
  have nh:aa (0x1000000000000000000000000000000000141000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      nj
      ni
  have ng:aa (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3dcf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 7 12 0x7683ed7542e43a8f61b1b730e466f98dbc361f661df742eb595a30e1f144ddf0efa2653e33088b7e1111da75b6e0cdbe289851ce73addf0ed7cd0bafe2195d4c3a177dc1de3e2ad97f6dc2fedbbeeb58f99e742e7d477ca797f1b747e1d0fab6e2e6445e735685e3d86cdd (by decide +kernel))
      (ab 7 8 14 0xe7040573127276ad97f10113b24e85d5b23eb59f6568075a6647ca7bce6fce7ae65fe1b17f0ef2fedb90db9eb59ba0e70fb1cebf84ecad5cc1733bc8f8fb2b56b3b426664d5f336075c6657db719b14f57dcf5cc5cc2763ad7339c53c998a79333ad5f0ed66d7f0eb2e6c38e79b75acdd7c444c66cfb1ce1f639c39c7d4e7c36c8ad60fb5ad870fb0db44cb58e75fd15 (by decide +kernel))
  have nf:aa (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      nh
      ng
  have ne:aa (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      nl
      nf
  have nd:aa (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      np
      ne
  have nc:aa (0x1000000000000000000000000000000000140000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      nr
      nd
  have nb:aa (0x1000000000000000000000001000000000100000040000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      (ab 6 6 9 0x53cad97373ce99cd1816fc86d830705e769c29e445a774c60482dd30c0b4f0d8cd8c0ab674c48a4455b3370db32df90ca1b30229e61dd360df5 (by decide +kernel))
      (ab 7 9 14 0x1f451494ae628e1f57f07351e844cada3e61df5514ed032640c889deb5a8e3ac9d0e99cb73439a4eb4e8aa9e3ea13a2e647cef11f5fdcd60c1f64cdcb0fb6fc08fbe676a8a39a2b68fb321d3274eb864432e686fd0f7d40fb2e6f9856cc316e34c878c93ae1904e9d6e9b4e8a83be3be4586434e61ddf03ac93c8ad398774df560cad12921f43a17f51ca791f0ef9cf40c40cef1a733660d1f736190f397f72e3d0d3a8e47c3a6d3ad6605f551501 (by decide +kernel))
  have na:aa (0x1000000000000000000000000000000000100000040000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 252
      nb
      (ab 7 10 14 0x72ccdaff068c89730dd39c6659b87469c3ee39d5f0ad94f2b5a76e457c6eba243e08fb070eba21130af90f0e5a2669a8e2b6356fb9cf5ad4540429e57d1304e9d144d4714f28eb59d61ab21b47d5f66479d83865cd14f2b647ccc88083b4a115a3a65fcb993a2b65ccdd3ada7199306f3853c5fd19b4eb9be615b2661116dd6b3066acdd0f39b72021ba75ba229e2be28e74cef5ad455ce1d7d5c1 (by decide +kernel))
  have mz:aa (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfe7dfe0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 7 10 11 0x2fe3bcad90d8769d639d1f85ce9b821bf336202e5c2e17f21f47dbf0818eb1bf2fe1b6d39a6e0a9ef9b020df834d9b85d7f0bf88097f34e1753dc1075905a1f4368f8e590fc36a7bce23e2fea79cb85d5f6ac3028786e86e9d243a76a3e43abf94f1cb17f3ac21b26c85d0f9868f87690b8c897f86ce91baa790b83b4ad1bb0d9d6d5abe21d37ef98df8f89d639a27619122b0f9d6dfbe70d851cd3bf2875d33bdb7 (by decide +kernel))
      (ab 8 8 13 0xe9a3e3bc1a61cee5a8e396e983e685d477059b53c0c8c36769d347c3562b5010eb3bd4f0a79d334c15aa79d63ce74c1d6a7b32cda26af83a70fabe2bedb87791fa3e3830fb7e051d0fa0628e2dc569d6d59cb3a60e92d51157c87c34df30c706d9d29386da1e1e53e6df9c134e1766d4f56c356076a26f9b7e9d86fd5b35603b5f97cdbf4ec735cb34c738a78a787cd816fc37469a173ee2b644cb529ed5b82cd810134dcb1d6c08cd99940cdb8e6839d4719947dcb08191156c72d4753d930a79a60ed6fc202e5872ced86d4f40dab57d7f (by decide +kernel))
  have my:aa (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfe7dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 8 13 0x1f31d6df88795f74c6dc6dce5c2e7cc7cdbf0878e71a6e087e4ad44c6eb561de11549ce70ad20237477a1e38215a21e39d011defc9f334c13a3bdf90a3bf2568dd3add353c3be87dab3e61bf396878df9cb57e17015afc9d6e9a1719942eafb6ead8ad9d31d33e6c08df95b1bf3a6778df95f85db70e0a9e36e85d5f6ad730605bf7cc57cb9b6e38257c699731c14042b421e1da6995ae0a2621d704dd6ad7f (by decide +kernel))
      mz
  have mx:aa (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccfc7dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 6 9 0x2d70da1e10db9aa7a2614f2d687ab60ed40c7595b21b44c3a476a3eafbba2b6436a7879cd5a9e5fcb9b9a43e86c3e66de1b1993567ccdbc3ee6a3e1e73e6a782b6748ef49d6b74df9 (by decide +kernel))
      my
  have mw:aa (0x1000000000000000000000000400000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 7 7 12 0x74c4461b17f2e61d63e637e37480c36698698eb60d5b7e40eebe660c60c7587ccaf4366d91174ce956d271df0202a3856a22fc9a6f98efb065cc22269882d5b2026d82b482c56b0690d273add315b07cd5b3a6939b615b30c2b5d32be7588883255b2fe17f7cced20215b0fa15b1a49d3a5117e4d30ad90f9b62b6769017e58386d1f0db849e1b36ed38f9b7ead8f98f9b7eb5815a75901222ad880ad6e98b991f60cef (by decide +kernel))
      mx
  have mv:aa (0x1000000000000000000000000000000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 242
      (ab 8 8 13 0x10e88791f16b56c39b0c9de0d594f36cb582bed594219b6acd33b473c32bf98170487c74d6b0609de11587cad5cc1f647c3a47dab65ce1f61c073b564edbf1cd72c64c2c276a066059b5fc73c39ae7a8e0c151cef061b6e324ad1bab98ad8ef2fe6056b13b18156c5fc778878fb1deadad61473ad7361e1919330e1ab57c6fd5b1bf5fc3728786ac2bdd36055f1ceb583bd5b0ef51c2bc778e71473add361c51c51c949d6b9b6e0c8ab61cebf9733bdcb8f5f9 (by decide +kernel))
      (ab 7 7 13 0x5fc252bfbce0eb57c8787dd1347c778326af97379d7f86420251c79cd5a9e56c72d730a3a02e9c7a28e28ecd8cd84054f23ed5abe2026fd6b23347aad853cfb23e56d870dfa0223e749155ce1f1bf39632640d9b088c3674d871ab30e2023bdd35ac1e764dcb05b9d23246e8e79873bc3748a9d6dbae70c8a797f2265cc3ad1f1131d63a48fa2223e222df9cb91472c3ad990eb61cef60df9 (by decide +kernel))
  have mu:aa (0x1000000000000000000000000000000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 7 12 0x18329e5ac3618730687860c9f10eae661cc1c368f85b8d33e661cc1a9e768c098717330ef98939b730ec19923363026dca7ae660c43af2b0e7488a8699228b9a3e3e6a796e76876b0619214f8a4ed11511f87573306508e682d44e9f953d9b2be39a914e795f122b9a8f876a3d0b5915815cc8a43b5f960ce944c5ac3f27cd4f66c43c8651f61c57c40c87d0f10fb56af90fa3ec087e54723e875b75cc2748751f0f9a8e47e4560cdd (by decide +kernel))
      mv
  have mt:aa (0x1000000000000000000000000000000000100000000000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      mw
      mu
  have ms:aa (0x1000000000000000000000001000000000100000000000400001040000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f37c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      (ab 7 8 13 0x3ec5ac3a54734d4f093b7ec18456a385acfb56c0e951cd353c3a43a51160ddd0c9bbe1a6e59cf193222bf9731b721e15a69888c16c1c32e68c0885ce951c938c98c139c14766d7f16b11f1dea383bd472d675ae66046e45fcc139e19794302a391f22237e74c6fd5b1bf5fc32669df321972c3e64455b6dcdf8405a736ee9ad6302c1a1e11f69c5fcdfc2e1d647cbf830d1f445b71cd1f36fcef5cc42e66440477a663adbf39df5 (by decide +kernel))
      (ab 7 6 12 0x21943c73873beacc8948c883a4d306995a324eb2193bdcd039d1f64477beacca9e0d337e864c19117347ccd591f11f665f55fc2227d5991995fc372077b6ee6b9632249dbf3ec0eb73485c332e9b6efaad66fd0f1df3e639b0f8f29cd73c0c31a6a78e69dee7c2ecdb0202d51f915991997358356c4a573 (by decide +kernel))
  have mr:aa (0x1000000000000000000000000000000000100000000000400001040000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f37c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 252
      ms
      (ab 8 7 13 0x18106650eb568657f1815ccc1b9a21756c6650b9f31ab39d7f1812c2c187cc44c8090f1a72228f894a9e1a736c88afe15b53c998f9b7e77c2ec0ae6fa842ecca3e332874fb2e612960447d99029e47da77cc21f51ca7a530bb026dd7344c77c49df342e66418185d273ec60466cfab32749058b598309393f0fbe62523eacc9d2c3ab6051c93b2223e14734d5b61df36650eac2ee90c8865292c20192a78e744d6b0b5b220ad3ac74b3616b22274b0eadbbaccc8a875cf (by decide +kernel))
  have mq:aa (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f37c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 138
      mr
      (ab 0 2 0 0x0 (by decide +kernel))
  have mo:aa (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf47dde0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      mt
      mq
  have mn:aa (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c7ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      na
      mo
  have mm:aa (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      nc
      mn
  have ml:aa (0x1000000000000000000000000000000000100000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      nu
      mm
  have mk:aa (0x1000000000000000000000000000000000040008000100c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 6 6 10 0x3bd0da8e8183ea0d30c8db1aaa38c940d5b1cd1cd7441d23bcb51f61f6444c57e47e4dcbca9982026d885d0d9b6818fb56dd3 (by decide +kernel))
      (ab 8 8 11 0xe8880c368f8e8b5651c79477df94363ca1f6fc9b9147745ab4cc3f2744f28e79d11df794db6e437237237264bca0e9405f94cc4366d8c940da70809b6372778dc9d637230264a06a3ab606ea229995b10b8fb202ad8bf8454ad3ad1169c1ce5fd0310f10118a1926aa06ad8808dd0dc8f2629d6a3ba60949117e5ab016afc8eb47d9356c43239f0da1743c64c519f61ba28e568a38a38f2629d6e984a5d11df0fb1f143277be63bf05b021ce1932d4629f61d21d2568c5445f94cd9b (by decide +kernel))
  have mj:aa (0x1000000000000000000000000000000000040008000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 147
      (ab 7 8 12 0x865cb5ac628998c99cb74c252e9ad63a64ccdd3ec39664d473bc744a39bf1ab051cc53add35ac6e477e1f3ea18a3541df315b9325e50ef1d63edd14cd7f1df1f17cc77db90efb72e98bf83ecad74da70fb43643c14687ba6e58314f91cb103146e69f10e90890ea314f97950f1330ef3a2f9afe1aa15a3964d8c33e472c1d4db1f27d83e4ad3add35ac35430c5198a794314eb1cb103372f99dea386fd0c9f57c40ea0a3814c56e5e53255b (by decide +kernel))
      (ab 8 8 12 0x43c7d83144d8e594680a3e28e5cc865333bc39e39ee9a8e14646246251ba68f8518649058c94cde53bd5b05fe1b1368f8ef13328e1d347c7ccb99de1f626c3ecef4ccad4543ea9998a0ad45418628c72c7c4fac367e50311f74d470779cb21c4da66628f27583bd730c947c1733a657885e19324db072e175cd0f56c372768dc9921d330d5b01df059cb1e57ce193f2b586d830ce5c3264a3eb99f60c947c0f2c9ab61a747c18a8fa8ee9836d1f07951d733ad45 (by decide +kernel))
  have mi:aa (0x1000000000000000000000000000000000040008000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      mk
      mj
  have mh:aa (0x1000000000000000000000000000000000040008000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 7 6 15 0x1b951ce598a1011de3f23f242e7e61972c22a3144545a8c551dd10c51dee599b7cd5b40c192628a79ba404864f39bf03c98a29e5ab9677a6621e080b4e202e598a8f8d39bf1f9432315cb3bd737343040dc9828a9f6ad81b98150cab66a9de0fb192ad85ce051733970c9de62bca192146432648eb0c93ecc5062a9e29f0c9ba18a1f639cc1405d3 (by decide +kernel))
      mi
  have mg:aa (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0fb3e7ee787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      (ab 7 9 12 0x1ab0794e79cd8646fc6ada77e4b71decd869cdc8f983e9f340a60ba2372745cf56c1ba305d137239dd31731453cacd9931e539c88b7eaf874c74d5f06eab677b6e3e639c219744dfbe66642e70cb9ead873ba61b61e53f30d9f33a25bb56a2ad616b33637ec98ef86ec361aa374ef93615e0fa609df36dab39eb987d4e88dc8f8b365ae173323a2e7a06af82bd9b35673c3a2d59cf5ac7448f4c9bf2795bf39d47 (by decide +kernel))
      (ab 7 7 13 0x1d2d58e8be6336e7ae63e674ce7ad6074ce89bf0f95ac3e5c16ace786d8f2ad647df32bc3e488bf2b99f628e0fb69d5b0cca8e1d128efc8e89cf39b0cab674d9b0432e8be6ad86e8c50c573437462ba2d583e6adc32e7ad60745f756ce98fc99951d9b26d03 (by decide +kernel))
  have mf:aa (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33e7ee787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 7 6 11 0xfa83eb72ad8c99f606dba6c094722233651c888444c70f9c32111864fcb365b9f63a266c43da728e6db5639e79ce986e5e50a3b32fcb261b616a2bc60bf243264de51d10dd7e4f2a8ed59ce89856c36c57c9f6ada71ab39c3eacc8c90405b96ace751d03 (by decide +kernel))
      mg
  have me:aa (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33e7e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 147
      (ab 7 7 10 0x73a063561cea39b610304a5f53a4db57d5b1b937e7d86a8f91f639c1aae6839cc57947c4f28f298adc8f28c5745030568c57e4f28f89f93cadf8c08878c91cef2bea15a2526e86e8fb1ce62ba2f985687507526c28c26cf943c324fb14722a28ce774d6b (by decide +kernel))
      mf
  have md:aa (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 153
      (ab 8 7 13 0x2197e436e768c93a677e051d31e56e60b0d51de0f2abe6ab721de0fb31c354ef865bf23106a8c78ad9966de70c71a728e1f6df95f0f8ef8dfbe6336ccbea0d51ba5b857cdb07784a4a17cd5f35434e51df33566e95e73dd107cce78dc8dfb0264ab63ca7e4e88fb6ac6e464ce99cf7d473c73caf744db57c39af983cafb936d586e8afbee3ec6fc51cf8a1937ef99de578e8b9ecda9e1f110c9aaf286abf22d6fa8314d5745030f9bca1f2e98355e518adc8815df3a673df50dd18ae89b63ed27 (by decide +kernel))
      me
  have mc:aa (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 7 7 15 0xef3ec5cc3bcfb7440c5705ab3a67386ace783be1739e7cdbf3b46ac39ce99735ac64c51b7e4ccd5099903146d398a748604c50c91821ce326b993335464c3ed33315e56e40b58ada9e0f99db0ca3d222df9d2878432cd96e7d95a1d25a83566fc5a9d216a5ace9a3e8797312719b2dcfb2051ba7398207da063ea6e55b3a64cce9315f90dfbe27d4e98df9cd0c174df919b37e778e693318a7d873cc539d99 (by decide +kernel))
      md
  have mb:aa (0x1000000000000000000000000000000000040000800100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 8 8 16 0x3bca3a9e4ccd51f93a26e87e4dc834f0c8a791f7d545664ed2052197cc815ab39e1ab865e53a229e146d386dc7e4f89d17cce79735adbf093ad6e9a1e1da3a2889f61f63ca2a5686d8cc9da1da738d5836d1310327d5b09493e998cca8e3ca7451f12939e2524fae616b0a356cb743c739aa1da354664e7304432f89f50f89332e63564ccb9b4f0c9b9794c91f44a4284f91733a6372744e7a6610357d4f0fb3e4790c08a374c1f177de56e474cb993329efa99239cc5 (by decide +kernel))
      mc
  have ma:aa (0x1000000000000000000000000000000000040000020100480001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccfa799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      (ab 7 6 13 0x6adf95ac4da262763a256428c608dcc8a645e544ced1f30f91461daa2b560f8c2ed5872e1728cfa922c321da87432619515cf064a8ac99b60ad0d3ab672e1739f0c8ee8f2c32565ab1590ad18a2312b462b3687df91452b22b2e7c32e686aa1739e0e89dd86d0b8afc3287c62b5642e1421e61b1923150cb9ec0ad68183e86193b314e7 (by decide +kernel))
      (ab 7 7 12 0x5b90f2760c136c374648d539e85d031ce3963564cddf21d73cc526c3a2c8902a1772c1153e4ad0ed3043e2509aa32437e72d9139de50578c737415e4d9aa39c15e2d4ed0ac929284d51ab3e67d4dd2dc06ead6f38f39ceaf9bf305c10dc86491526dab266ef8f899173d13 (by decide +kernel))
  have lz:aa (0x1000000000000000000000000000000000040000020100480001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 5 8 7 0x5ac998865bf454325f10e5c164ce0516b39628c72c72d6b40c6fd9385c4ecac919a3f86428b0c981915cf (by decide +kernel))
      ma
  have ly:aa (0x1000000000000000000000000000000000040000020100480001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 7 12 0x1da45422a325132b456427dc13a66e8192569011bad58c139e252c893615a0c16449b47c374454ad3bc2b68f872c605cf5ac999de644c5 (by decide +kernel))
      lz
  have lx:aa (0x1000000000000000000000000000000000040000020100400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f3bc5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 6 10 0x3e642e39afcb264cc43c75835456c8a999de26685c40477be662860873c161da3543b4e919230428c7498ad38a28629d63061f6dc9143a5910629114cdd121910c98a75b02565cf (by decide +kernel))
      (ab 8 7 16 0xb51aa9990d87955f03bd3369d6b2193260b1bf3a60914d582d3369cdb9188f8c8a864c97cc1a78c4644f2c320b72be1f44dab0325cb34e5ac324c58c6171dd3eae781e4d51923bce781015ac79192d398a75b0210bb4e768d39920ed19239cc1069c6dc1129ae4572e1719173e193b4864c92bc324eb57c2022574d64449ae4572e1719273e197340c71cedb874b970b830457a26f990b8f2be6649110779f33a6649d6dfa8a1a71ce73cb51aa31559 (by decide +kernel))
  have lw:aa (0x1000000000000000000000000000000000040000020100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f3bc5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      lx
      (ab 7 8 13 0x1f71cf85c39f0b9b61b6324fb20b1cb3a70bad61de3ed59073d936fc33639666cc143c1ab058c918219251b6e119c323230b96ee7ab68983043061940a85ce7b7e3ee0f2db9a739ead8888865814a5913ac0d58cdcf0efa263bc1df3965ac72cc944ce71a73be0b07793e75b0220218a324136ef9d3405ab0eb73d594cd5f (by decide +kernel))
  have lv:aa (0x1000000000000000000000000000000000040000020100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      ly
      lw
  have lu:aa (0x1000000000000000000000000000020000040001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 81
      (ab 6 7 8 0x73b9e898ac8568c572cfb0898fb8143ec462e5a3f05a663361d239c80b96a7824f1e9f639c43d0dbeab5885cb5a3e16ea783a50f0db18a7da4e19b73cb5a3d16b1cf404db0a7a1e40cdd51d5b (by decide +kernel))
      (ab 7 7 14 0x11f5ac15eb5ab61135ace70f92192523e286472cb556cc93ec47c53cdd0e588c50ca3d3bb0d9cb5adab44c36d5b10110113b374fb10153c73c7951ead60e59922b470486c3a5cb49cd55ae0b44c462864f89920d515b058dc99b3ea36f0cb9e6dab657a1e0af9b644415ed39927d83149f15f29e3ecaf39d330e7b361cf66d0c8949158f4fb2663f285c41685caf8f4cd851d0cb36e7ab610172c8f55b53d03 (by decide +kernel))
  have ls:aa (0x1000000000000000000000000000020000040001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 5 8 0x44cad8ada9e39cd515b0cdab6a394f37422a47d6b023ecc8c2b5a1e28e3e6a78a38a3a9e865cf66cad0c89cf47cad8518790c90f266d5b53cc5 (by decide +kernel))
      lu
  have lr:aa (0x1000000000000000000000000000000000040001000120400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 8 8 16 0x2260c77cc31c4dc2e818568793ac314a307798e1b73bca34cd5f0416e0ad60ad1ba3bd6b31c3be3be6eb565aa260f9abe186779423246e87918a3e65a88f837462be6e0ad68186e8cc8792b4eb075abe37462830ca116a374629de51a8e0b71f62d4462e698e8981ba898ef51ca313b40c2b4374793adcf06a95e3322b25bb567cc8c4f9b9e1ba31443c62a762023746286a9dea39189f373ca30ad1ba2053f27d4ad66428dab09f28e14656be61ba51c6650c95a315cf08a95a3746286e8c573c793ac3ec27c4d87d8ef28db74cd4f (by decide +kernel))
      (ab 8 7 14 0x3e46483ac6d95a37427cc5192a7b6e18a6fce78865bf39ee0819236cad1aa1f9864b744dcb03e4ad1ba355ab39e0c91ba1ba3247c95a3a46ab56578eb062c160e92b462bf218aa7873462bf27c4fab3285ce7a0628db743c1aa324af10c9dd2bc7d4ee8f28183ea568c222a3c9d628c192f98a3094942324454793ac7cce78fcc2e81a9e0db9470d55661f07d9017e5cb0e8b82322795cb39e3821d2f2b6eb58dc84490c8f26d9591920e92021f63a63d7e47961972c864808dd18a3254753d0301f63a464a9e47ca36dd336ad5f (by decide +kernel))
  have lq:aa (0x1000000000000000000000000000000000040001002100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde2f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 8 7 12 0x1010dd2027d8324fb49c11557c35624edfa2a7d95a2023e86498a202454628f2758e583a46ab96cc8949477cc3e6df8f2b9621ef39461dd9150c8915dd4330db9e1011111da568cc9f13741dacc9927d8f38e89f92b2db87e5cd219795cb43c704e59ced588f9ab0dd51c23ecc87d59973c0b77e50c8d2d595a11f28ecc8a3a1973c43c73b563247d0dd11f2b48a8f275a260c91c1665470c906a942324778dd18accb6e00f275abf0da8e865cf2190e71baa38e58e790110cbe26ec36af8e89dd0c9864c56ad03 (by decide +kernel))
      (ab 7 7 15 0x49c1f43c9d62be664cd880b5673d030a39bf7cc1f96fe0b28ee587cc75b7e22aa3b6e21e3ac7391f075abe0734f9284864ee9f537464b6e3ae2b1ce64547664454a387054739c3f2db894b828786fc7061943c734f2b3639d1f6ac21edf87d59951c8f9ab322356644eb73d13 (by decide +kernel))
  have lp:aa (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde2f33c7e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      lq
      (ab 7 7 12 0x5ac8afba3e11f1c151caf05abe638239a5aa8e818eb0faa0551ca30a394639a81851cad3adcf44c0ef0f2629d61d226c1923546ea8e51851ca373c39b0f8768890fb1ce8a8769e53f274b9620b28e39ce7b961f114747afcb9b0f936d58a382846ea8ecc82b464b7e51df30dd1472b5ab21919943256b9e1aa374a3856b5673c793ad1353d9b (by decide +kernel))
  have lo:aa (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 153
      (ab 7 7 11 0x72c3ca5783c9d6122bcb058758ef1916dd9972c2023ee0b0dd08895a39a192f89ba4060b53dab57c3bc8f87591f11593615a759de0e972c1cf05bbe1aa0e782d0fbbef985790d8739f58addf6651357c0d52bc569011ba3140dd7dcc71ab332142314eb51c9b0649d223d735993be0b53d9b (by decide +kernel))
      lp
  have ln:aa (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      lr
      lo
  have lm:aa (0x1000000000000000000000000000000000040001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 233
      ls
      ln
  have ll:aa (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcfbde0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      lm
      (ab 5 7 11 0xfc8ad8878fb1d639dd3018a8fabe3ec738eb3f2d59cf86dd1 (by decide +kernel))
  have lk:aa (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfcf9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      lv
      ll
  have lj:aa (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      mb
      lk
  have li:aa (0x1000000000000000000000000000000000040000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      mh
      lj
  have lh:aa (0x1000000000000000000000000400000000001001000100400001020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de2f33c5e6787ccf8799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 6 8 0x432322e683adb7073abe3bea3856a9e73d9b1a739e5ac0eb454ad53c734b543dc1 (by decide +kernel))
      (ab 8 7 13 0x15adba3e37ea79331bf1b72bee68ee8eb0eb43dc10354d36dc7350f0eb6461b51c29e1f986dbf43d3b0416e685abf2a7a1e39c39c2d473888b6e8f8a78a78d30db2d61b51c3ee8fcdb3be16b0d9b74cd5f72c8647e61b1c139a8f84455f07ccd51a63ad4f21e39dc11f73be3e30da19645470f88f91d61153a4d31ba1f2448e6a1ea3877cad4cdb75ac22222453c88b9aa38ef8c89df1ceaf8445cd53d33056b9a8f834e73c445b72b51f0dbabe39c22256a9e9984cc8ad031d60f96dce78eb43c0e9355b739e4448cdf334cad044a1e73c3addf375477059b (by decide +kernel))
  have lc:aa (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de2f33c5e6787ccf8799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      lh
      (ab 4 7 7 0x43610cb22b58cda66062a1f0db066e91f (by decide +kernel))
  have lb:aa (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 6 7 9 0x7e487b7e61c7c43f30db7e4ec3e245462a8eb587c55f11518ac3a66db822adb8f88f8c36c8a8e382998f88fcb7e38299a9ecd828ee093b66c11518a7cc563f30db6e32583 (by decide +kernel))
      lc
  have la:aa (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf4f9de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 8 7 12 0xe599260c28a4544495a8f847cc9315b7047d02992db830e64b6e66e17040c87c3621f31992629f953c21e0ef315471b71b761c45460cc51d687a4e7ca19222c882b462a9e60c44428a568c55ac0749aa6995a3154f0ed0c55ad836dc1b747c0a11ba3149f6dd3357c1cd2d650902a19375b739ea384363bcd31f743e445331cf3acad18aa7b361cf66c3eecdb6e33673c5145088918adbad60ad82c39e1aa3ade72b5931cf0eb79cc553c42e79ce78c553d8343dc1 (by decide +kernel))
      lb
  have kz:aa (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33e1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 5 6 7 0x1f910f4edbf08798728f15b96113266446051871f96fc6fd3353d9b0cd9cb314c9 (by decide +kernel))
      la
  have ky:aa (0x1000000000000000000000000400000000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 233
      (ab 7 6 13 0xdb454ad1d6878e7073a8e1155ad0f1a73064454f2b630e4cc8aafe7483ac444d32fe0f39cf66cdb98756cbf86dc49d8756d8343cad47c39cc190c887b8273d9b1cf21e8656b1cd53c66d7f086481a8ecd90f21961d5b14f2fe61d3337447c2063aca7b361a619275834c15ceb5accd98353d0f21961d5b19b5fcc5 (by decide +kernel))
      kz
  have kx:aa (0x1000000000000000000000000400000000001000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      ky
      (ab 7 7 13 0x29ead9830778c566d7f0a38c1a7630e60d1f734e08ad9472663a48f8c50c185aa3e3150f4ed7f062a221114cc1d672cb5b228f815a315cd47c0c5734e5a9e818698c54455b61c7340d3a8e698d3a1e1a628a49d0f61c4ec87b6ee6a3ec197f86c2fe1152b64ece923eb585fd4727611127674ad66995a2fe15b2fe87ad6628e718314f03a4889a622262ab68fb0e5fe1b74df9 (by decide +kernel))
  have kw:aa (0x1000000000000000000000040000400000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 7 8 13 0x1f60c51921badba9e1910c8850c324fbbe1b73754f23e6988a8c53ad4766c79c3ee7349f0f90ad45462a9edb834d1f07347347c8e68f94554f6dcd344c47c13edfa2a314eb51d5f0753961b63e4ad0fbb72734c88af946322322508c95acd50704704e69bad5a8e5a86a8b51d60e6a2aa386ab6e698a316b0eb28cc574c24edf8e688a8c574db760d0f12710fb7e8f83ef158dfc3ee6b0619266ce5a660f934c6a91588f90f6e4c574d87 (by decide +kernel))
      (ab 7 8 13 0xfb27633661d33075a1e44443cfb23ec187d8a3b0ee9874d8337469c0876dc4f8e08ea998ef8eb20b7346ea8e698c883a653c3a46e8a177cd351d9b093a3e3be74c8c5cd4550f5ac21928464a8e1df28c734e0847c8abe6ef9a613e23e77d153ac79c1541dc5b89f1a46483827c9423247577d3366c0518c98ad47105c5632533735cb57c2194366995a28e79cb50dd118a1ee688f90f28e445911b70e714713e6dcd31d643dc157e0b60d13 (by decide +kernel))
  have kv:aa (0x1000000000000000000000000000400000001001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 258
      kw
      (ab 7 8 13 0x891f61121a6112878889f656a9e21e2665ac34e6de1b42e82d832b436c284d51d60d285c7c9a607c98386cad0ad82c0d2748348b598385ca13550f1cea3a260e90939f661cf91871a68895a14f0d55acc195a2d70ba1e06d96a1832d5130a330641685d1343cad03554f1f947cad3ac11134c2250f06a8c3222a79cf37f0dbf20c30b9d2a38af91f11153c23e53db730e4f847c3e54f34d47044bf260d0f3155b (by decide +kernel))
  have ku:aa (0x1000000000000000000000000000400000001000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      kv
      (ab 3 7 4 0xc3b7244443d59 (by decide +kernel))
  have kt:aa (0x1000000000000000000000000000400000001000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 8 8 13 0x18a3bb36a3a9e0e6a2a8780c95ad0f734192e6b36a7882dcd57c33619357cc97351f0225c13743243256b0c90c93f2c9abe112cdb9aa3a260b590b915c0a64b9a8781114a2a39b7325cd57c192448e08e9902b82a39ba28e1d68783a830c75c0a64a3e6281927d8fc9a64490c8fb08943cdd0a39a643c7598aa7b36ad86fc4f94747ca787d87d8c92228fb261029a63ad0f1f618a88ba6c3820630287a9e20543c43c1f23049f3ec62bf2ad8a794704fb6e3f23ad4757c864069a8e74c8b0590582d6197e61b43d1373583 (by decide +kernel))
      ku
  have ks:aa (0x1000000000000000000000000000000000001000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 8 7 14 0x2be29e878e9b0e5fcdf88995b3a61136ac3255b0898fb08f99287b6e61c57d7f72c0c39a6f9ab6cd85acc383e5872fee5a4ee9c6302881862ad6060a4e20662afee9c32047dbf2b6336a38a3ba6dc8dfa225681a63ad5b086d5b47d9361c24e22449c9f6ac2d687b6e40c47c9d90372c28ee5b2627624eb59cb10314f34d4774d7f865f90648ef8c48c41f21f2bf9f643c57c51d9b0c53e4159914690ef22462a1e8180d2564d315943cd547c1a6748779123153b0e90d31de568c5446197e583 (by decide +kernel))
      (ab 7 7 14 0x4320fb5fcc38b595b43db921960c888df9833e243e192628ad8bf95b324324c3ba61130ef4cc23f158c956d5f15f5fc1d33e464ab61923bd3361dcb089192cd9838c60560449c28e5fdcb57c604dd13b09d96b5fcc3a3e0bfb9666d8130ead8c3a6660cef1873146fc31440aa38c53bd870dfbe60d5c2e814a151ce98c55fc07d18a7d90f7e58345559 (by decide +kernel))
  have kr:aa (0x1000000000000000000000000000000000001000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      kt
      ks
  have kq:aa (0x1000000000000000000000000000000000001000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      kx
      kr
  have kp:aa (0x1000000000000000000000000400000100000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 8 7 15 0xad1ba3142b4778dd18a75ae634c99822a314eb0948e92b41d48788f8e927cc534e2b56cc18ef902c3e3065fda70efa8e0dfa2aa3869d154ccc19de32669d0fa3e1d62667788a8c534d4f0ef9a65ac9988a88a9d60e945447cc534d4f56db77cc2be6fcefa8e3be57d333060f8b9aa3837e0d321c5789b9151540aa3a667784cd5f0dba8e7790f56c56ca388154711540a77a66bf8878e71f32b269887886d931dd7ccd351c39c82cfba1f34d333062763e61a6c9869a76a38568c54ccef10f1a651c7cd335fc4cc87ab6a7c2e3f2965cf (by decide +kernel))
      (ab 7 8 14 0x21f91422a60d5f1d339c6fc8654f34db7056db757cbf8db8ef06a88a95a314d356cbfa9f0b8e9b9e0c1902be673c1b623f02bba13e47ce79d669a8e20529ea393312c9f97cc699cf5ac26640a73c69a8e454ad3ad5f1029cf51ce990294f01d269c8a56a3e9d8e79d639eb598343d131de5fda7 (by decide +kernel))
  have ko:aa (0x1000000000000000000000000400000008000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 7 13 0x3bac38ac8f275abf0d99b0c921e1e4bfad616b1d6778564c39361cf914ee9862452fe325a73ad1f5cc3bc66d4f3222d6bfa661733ac998759332d6bfba61229a661861b0e1cd27c8654f03ca196e5912191592223a62974d5f01d28193eaf8c39cf43c77873d0f53c1a68784550f3add35ac21e43230c4da064cc9f21915f4cd91133432a7873ca799288b36ad86451f1273bc21efc99156d83 (by decide +kernel))
      (ab 7 8 12 0xb5888b361335fc88ae67483368fc0a1d28151534c43e8fb06e684446a9d260c5cc9998337419b3268f95b30637e1d2c1a2a2b688b9a69c362fe17f34d5b15b2fe15a889d22b2444c19bae988a8dca8e14f34e69a6660c7e50c83b4a10ed43c3b488a3e3a51556ddd (by decide +kernel))
  have kn:aa (0x1000000000000000000000000400000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      ko
      (ab 6 8 14 0xad8eb66de76e410fad643ea3862a220e91d32b4998c53ad7f79c56e1711f219222ad835afe14f16a43262ab677b0ecd9a77e40898eb86da77e40a3a264cd9b3e4759b9865dd21911369dcf (by decide +kernel))
  have km:aa (0x1000000000000000000000000400000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 224
      kp
      kn
  have kl:aa (0x1000000000000000000000000004000010000001000100400001040000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 86
      (ab 8 7 13 0x3270b88f9277cc7cccd97311f42ec9bf2df85fc5ac3b49f10b90cbf2c996e69a9e20247cbfabe1135acbfa4ed581f634dc166c6ad7f19b087c0a7789151ec167cc5cc638878ef28c75c0aaf90288993e4621f63bc74c7aa79a6db857c36caf9d23ee82cfb0e934c75b561f257df349d5b0f98eec2e819029de3e6357029d60a366c758618ef1d6b988c5131860f26d8eb6ad0f08c55b3970289f1de08fbe677c7cd4f14f3be61a177747e5bf3a4d351c36c1f66d8d369c814a795b2dc1d2618d351c186878e92053ac2b67c9f693ba615b77587 (by decide +kernel))
      (ab 5 8 11 0x808ad9cb3a674823e0f996e6998756ced077e0b42e7cc40b0db6e69a8e42ebf8ef864a1 (by decide +kernel))
  have kk:aa (0x1000000000000000000000000004000000000001000100400001040000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 220
      kl
      (ab 7 8 12 0x1ab3a63e6ada1b57c66c7cd5b3bc85dcb0fcc8a056bf2dfcca42e1f2fcb96ee8db877dab74451c8ad7f20b40a22b2b480c2eaf90bc7a2528f4acb6e202c3b963f23f30f885df98f5bf0509d35641f67751e93afc825151c8784a2adb6e7d8a395b47ca7bba43e85e3d7e4ad66dcd (by decide +kernel))
  have kj:aa (0x1000000000000000000000000004000000000001000100400001040000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 8 6 14 0x35674c6dd6b10c8e71d6b59471b707493e6dd0f2be2b2c3ab6ee8fc8e88e74326dd9115961dcb01296ace79d6b598743da70758d347c999f13a615f23e1f63ad4f0e91f261c9f021cd353c36e36ee798721ceb43d5b7759b10f1d357c8f9011de3363eeaf81d6d5bbe3be61828d0f0d59d309f7ccf934d4f19b87d47105a063ac48b059461b63266187493e2d648aa39f269b6ead8e9afe15f43c39687ad651c808ef1d31df18674c1d635666cd33e54f51c3a702a45432dbab63a6bf8f261db9 (by decide +kernel))
      kk
  have ki:aa (0x1000000000000000000000000004000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e67c7ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 6 7 12 0xc91593721dd2b613e53dab6e4c907059b322a38c888fb723a8704e7afe768dc9de39a6e5013546e4ad34c324325dd1271a647c69ccd8d38e0a9ed5a265ccad9dd15b3ba19251c3255b49dd36e4e9 (by decide +kernel))
      (ab 7 8 15 0x356af9d3132a456e4bf8ef5cc0948fba1f6e43add334d5b0bf830c87d4f3a6adb7269a3e56869814f6ddb902a94753c28eadba67c9a60ad28eaf9d68980556dce780aaafb6edc9a6ad8e0a667794211f774e081a6a7889abe34eb997f47ce988097f4cc3bc87827db757d5b6e4e966c1d6898ef20215b284f91dd37274b221d634c9388097f1a73bd3361e05 (by decide +kernel))
  have kh:aa (0x1000000000000000000000000004000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e67c7ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 8 14 0x173267028d588149f56c99ad64edb73a63264ec1b728e43c64cc393ead97f1b73bcd35ac3e41472d6db8f25650157dd12051931f140aaf8d5a055fc565878adcb07d8b99d33ac51c51d3b34c99c0acd88791f04ed1f5cc1f653c8f89f34d5f0b70d327d0f0d59a643d911b90e96dce5b0e074a063ad5f09dc0a61c75a1e0c30c94cc7913b30e27630d4734c28e324793ad1f0c90c921e21c3ec7c8e907c93adb98727c1d24f8f951cd353d9b56ddd (by decide +kernel))
      ki
  have kg:aa (0x1000000000000000000000000004000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 138
      kj
      kh
  have kf:aa (0x1000000000000000000000000000400000002001000120400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 7 7 11 0x11511f0ad3ecd33068cc47c444fb40b158a287e4ad4561b08a9f2444324fb85dcd06ac454eb2661aa22a749a660e050999f20f27586384f94734c2dc4f9d68abe656821e5b8d33e42b4fb1d30bb820fc88fbe66988a9d660dcd1149a6814c181f24f9f61931156dc9f28e698eb7cc43e17704c5 (by decide +kernel))
      (ab 7 8 16 0x28a3823824ce050a2b6e1156dc35469b8302a26af8e6850a2a22b34c7588789f0639423e63e61df7ccdb93e509a67c8eb7041f3374d339e3add38140d321e22a75c0ae09d2a3831c3b4d31d6e086e4e7c0a8a83ec76a8a3f28a8326051f91128ac56e6a3e28e22a147029871d6878748c91864ec51ceb47cc50fb23e3143ec8f8c57e410f8154770583 (by decide +kernel))
  have ke:aa (0x1000000000000000000000000000400000000001000120400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      kf
      (ab 7 8 10 0x1f957c3f2afa9e15a3146fdf918373d0f217115bf285dcd1cd1f342ea79cf315470914c56e46fcc18c9735450a398a39660c22a8f88a9cb30662a8e22a22a22a60cd504559327cc547c454c99cb53db77345148a83ad6b39660cc511522b315b974d87 (by decide +kernel))
  have kd:aa (0x1000000000000000000000000000400000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      (ab 8 8 13 0xd59330308a28f302a8e036e82d1f5cc2d63ad1f57c51cc98a79476ad152b5c13a6dc83251f0c93f2a38a78fcabe056b6efc9cf43c1cf43c1d215a86d4f914d37e547455cd077c515b77e5cd60c29e2be53cd3b823f23ac18ea38d20eb51c998f2ef9d274c3ac0ea769420d3034c87abf05c561e5c13a51f023dab3f273dcd60c8150b9f31d313e3a6af83beaf94f915476e410e27c5ba1753c1338144ce172b55f03be749a61f32261b7e50b8af847e0b43c8ac769a614627ceb39f02a8ee6a2a21951c53c3251f03b4a111229e74c527e5477347e5835159b (by decide +kernel))
      (ab 2 7 2 0xc194f (by decide +kernel))
  have kc:aa (0x1000000000000000000000000000400000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7ddf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      ke
      kd
  have kb:aa (0x1000000000000000000000000000400000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 200
      (ab 6 7 13 0xe91f656856c2e14722443c69c49c738df9a643ddf1f386d0b9cf51ce97e447ca788f8fcab660d0f0306fc93630d5b1f330e73ceb51c34efcb966286286e8c586605 (by decide +kernel))
      kc
  have ka:aa (0x1000000000000000000000040000000000002001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 6 7 11 0xf3abe4ec6447062b51cd311514f314eb0e79c1118b82db9a60568c53ac3725691134db70c512928434d1173d1556c6dce7b063825fc4554717f79c28c30c5185691894669a2adba6629e0c58acfca6660d87 (by decide +kernel))
      (ab 7 8 12 0x1153e4374226879333542b45648f9aa69a023ac2b422a998fc95b0fb7242e1f643c4546aa2656c15a8a8d547db78c42b62228fc3e8c5cf0af8ed13347c1f2639f643d152311116e4d30e7a1ec188a9d6e084cc61d8353c30c56d832764cc1d24449f34d1f11f27608aad8618ad94634cc3ba618739ea7b06878dc8e7ba626639e61dd330672d4f3acc5 (by decide +kernel))
  have jz:aa (0x1000000000000000000000040000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      ka
      (ab 7 8 13 0x7cb6e1a615a314eb0354d35cc2e66195a1460ef21e6187c9d6b99333155f276dc8fc813b34d7387db96fc18ab5810156cd5159314d30808efab624e24e4fafe62ad6db8998ad97f5ac2fe9997307c8d547d5b87db915b08f9ab159d36fc7e47d81366aba6808759275fdcb61c1f23ac82dab74583 (by decide +kernel))
  have jy:aa (0x1000000000000000000000001000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf079de4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 8 7 13 0x808ad18aa382b46eb565acc3b6e10110fa8e62b5674db901aaa395a10f0e8a3e69a8e27cc56ac35443cc56dc61c758809a68f5d372c2b42d4e91d615a47a449a60c343c26d030793ac43e53c7934cc515b2fe0efa1b44cbf9d2a3851c889d28fbce21b2bc81830d0f2066290d9a63ad1eba6cd86e83748098687843c93986115222b998e7d85ccc38c3a1ec99de15a758e88e5a45404d31871d615a699011130f87d90bae61dee588787da4e34c2b4eb74e3d6fc72c3a68788f8ef18a86dd16dc23e3bd590ad4450da1f6fd83 (by decide +kernel))
      (ab 4 6 7 0x1b72fe2fe77d476ad0bb962178f5bf (by decide +kernel))
  have jx:aa (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf079de4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 252
      jy
      (ab 3 9 4 0x72cc515f18a85d9b (by decide +kernel))
  have jw:aa (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f77c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 258
      jz
      jx
  have jv:aa (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      kb
      jw
  have ju:aa (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 242
      kg
      jv
  have jt:aa (0x1000000000000000000000000000000000000001000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      km
      ju
  have js:aa (0x1000000000000000000000000000000000000000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7dcf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      jt
      (ab 7 10 11 0x4a5ab222d3875b72999831b949c0a3876b7f328e76e5e50938c1a9f0d893ad614f315117d43727d55b14764ce59831b922293b0efc864dbf336356e59871bf0fcb96d59b70d598772cdba8eb98a3b063566dce7a761f53ac9d9cb0dba8ecd89d869a260eb455736fc4ece599b1156fd83444102a1ed59da40a39d470d588ab7e23e315b74444ec61a8efc84ed110699864ec75a8ee78e59bf3ca1d6b985cd0f0c31a6a392756d876e545 (by decide +kernel))
  have jr:aa (0x1000000000000000000000000000000000000000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      kq
      js
  have jq:aa (0x1000000000000000000000000000000000000000000100400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      li
      jr
  have jp:aa (0x1000000000000000000000000000000000000100020000cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ecf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 105
      (ab 7 7 13 0x43ce886049f6e4c56ac6e5f91b9139745cf19b01dae68748e6a52adbe60f29cd43df342f0db7e3720508ada1b3a5e569e1910cb9a1da0a2629014370eba22b643290db97d5e764c1821da56a020ee27c6e44d8ea1ec3b41ece74e4c5231085c87b2621e8abcb0c83144e469d9304fc5686dbf44c87b9b0689c8d3a1b43e1b91f6171a707d85e6b91485e437d4e96ac3024627d4e966d0c89adf51f34369ae199144e64373dc1 (by decide +kernel))
      (ab 7 8 12 0x1d22bc7e4cd9ba1a56ac6adc139634ae79ce06a9de372738062bcec99cee086accd9cb39b0c8e5a437d51eb9e7498e898704915cf864948704ed1ce3bc454c56e40c56e5ab3f273c3b46a9069ce19b39687c7e4f2a0d181272fab4ed58865f33f24323f2fabcec99cf36dc13a50f (by decide +kernel))
  have jo:aa (0x1000000000000000000000000000000000000100020000cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 129
      (ab 7 7 11 0xad70407b31443de51e518a4fb82749cf056b8273c1f386dc139e74b7e1aa39e568c57447cc1430ebce3e6df8fab9e1c139e509069e53ea13e6995a0a11ecc56adb908fe697d42023bcc70f998e73ce907b316190a107b1de3144d9cf3a4d507d0745391ecc539dcb (by decide +kernel))
      jp
  have jn:aa (0x1000000000000000000000000000000000000100020000cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 7 9 0x7d3045080f6dc8db9ab39ecd83d85772c9b3140a11ecc54a43141ec28415c21e73c7b6dc9d7042749f4a4e9 (by decide +kernel))
      jo
  have jm:aa (0x1000000000000000000000000000000000000100000000cc0001000200000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 6 7 13 0x1cf1f50c523f436569cf3ea3c8e08eb39e7d4a16e4e583acad0b5075c32834a1119c1a8649a61b2194363c95adcb7e1e53a41d2315c139e744e58f26aabe3a21c14363db7e72c1e44e43a43cc32df9cb3550f (by decide +kernel))
      (ab 7 7 11 0x7d5c16e4e8abe0a109b09b86c790a1074b823c8748748ad23d73c7986c9f57c372508c539ceb0e89f90e885127cc50f2c327d50db82436e7a1e142202e083ca1d73c629ce0fa9d222473cc51bf1aa3a262b6f1986a8e88e69d25a90c95a0f63a24d8e89b927cc5039c9b0d515a4f8f275c36afb561de3ac3a4758ef354144c50d51d673e1b0a10db1e4d58eb0b514213686c86dab1e4d557c09d794e90af8f60e90f286d5f6acc539dcb (by decide +kernel))
  have jl:aa (0x1000000000000000000000000000000000000100000020cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ecf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 105
      (ab 7 7 15 0x1c10e09d2d5b4e3824327787946ae0d1f37d5c13a5bf074a263be1121e5f31d2c0b360efc161d70d9f31de508285ab069c47ee89f579cdfc1686d93705010e7b26326fa8795936fce907060b4366198a0a119370477c7d5c16aced0dfb261d215a0efc16e094276b56f28c99870c30ef8aa1d22893ed598b2190586fcaf7cc3cb05bbe73c142d59cf4041e4e90750a273cc566db9 (by decide +kernel))
      (ab 7 6 12 0x1b925306a193ea7055f64c7781828f87cce7b361d2e5873d9b6e4af57d130cc90db9ecd8e8886e1973c73c768d56fc3a4cc886e3d73d9b016a768c118adc9b647a37e7d5753a5ab44d0f0a107930430cc50c998727cdf9b91870c993e87bea1aa30c0d543dc127c793a4eb (by decide +kernel))
  have jk:aa (0x1000000000000000000000000000000000000100000000cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ecf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      jl
      (ab 7 11 12 0xd3704cc85a8e772c39ce78cc9cf26c86ce78ad27ceb0e7a1e1d20e9795f30f2c7a3ca2264543647a7d4e973caf1f31f321b64dbf03a8893bf22a1b73cd30c51d275b361cf2bc1d2cd9a63ac66ce58d2b9e73afe1c1744404628e91c134c16a3ea4f9d2afb7272c13627d1f076b725083b5b91e4eb1bf0f29d20fa1443d83c87b3acc572ce71990d53a41824f9d620d3ea37e73c44c32cca1b34c7e43a5c13720fa8fa748c572ce76ad75 (by decide +kernel))
  have jj:aa (0x1000000000000000000000000000000000000100000000cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bdf0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 129
      jm
      jk
  have ji:aa (0x1000000000000000000000000000000000000100000000cc0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      jn
      jj
  have jh:aa (0x1000000000000000000000000000000000002100000020c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 7 8 11 0x4327e5930c504049c8e9704d30fa9f91d2638eb315a707911218e27257b4e0c713ed398a3caaf9da1c14e411369d0b9da09f396d3a1721e629d25bb561d20ad14276831ced31431c628b73a4fb06290e26c3f28150babe6d8fca0542e5ba1e0b709d27ce93adb7 (by decide +kernel))
      (ab 7 9 13 0x938eb0751d13b4d30c9874a4e6d8628d30db1e53b52727d130e90373029d26d86ac3a4cc96e15a16a1e4dd18a4fa4e0e92dc6643a5e549caf3b5130fcb561f53f2af8fa874bca1d2fca4ec998613e2dc618c51d21d23c9d61930808f22241b91e4513143a84383a87927ced0e93725bb56ef88084f98a3a49382bd270a121c1429393e7687483c83c9d2dc96ef981ab1cd7cc791124f831dc185c3a5f93b5bf34d81 (by decide +kernel))
  have jg:aa (0x1000000000000000000000000000000000002100000020c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 6 7 8 0x1931f90e98150c83f2dcb9a432fa9dac08fc9f51391d636e87c0a1a63ac628e98646e46e487e6b42efa9d11cd0c721e1a643c9f316193b573 (by decide +kernel))
      jh
  have jf:aa (0x1000000000000000000000000000000000002100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      jg
      (ab 7 8 13 0x3a5930e70878f99cf2bc64ce7047c9f1cec99cf34c75b02899da1f93b44a44a4c517f3b5e56ac106a1e1cd3b4d307693e75abe7e593064e190c7182dc9f60864e97ccfb2dc15a284ed3adb71f53a239b0cb9e16a1121d4d304f9d234c75815ce943c7ddcf3144040f27498a5b815a314790d321e3aca105a85b89f34c890748d32dca10870f627cc547c15e7d8e71a63ade57040568c59161979490c43c75c2efa9d173ced6ad73 (by decide +kernel))
  have je:aa (0x1000000000000000000000000000002000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 115
      (ab 6 6 9 0x1017d41752fedf8af889afed583e89d5cce97945cc2195d43ea41b0c9d2b9a021135d4835734e4272e883a61d7957f6acc5 (by decide +kernel))
      (ab 8 8 14 0x16e7d8758578eb2dc66474a1e899da1f60e927c66474a1e8998ad586acdb21e2fe31487a06ad80949b641a794ed6ac914f2a3ec99f60a13b4eb10f074afe578326628e943d1f11f3ad1305fce956c1f43c83c8eb44c18e75c3630286c638eb864ad8db82843cc7e8cc13f1fa3385d811011d70d81f49f315ab2fe76a06af86fc6fd0c8c521918a80a3e2261b63b4fb6acc7069ce9864142315ab2fe1cf6fd393b5030d3c323f21ab0686dbea1a727c5b8db864e943c0948c53a5ab2dc454ed3ad73 (by decide +kernel))
  have jd:aa (0x1000000000000000000000000000000080000100000000c40001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 7 6 11 0x34a08ab566941a6f9b2673d290e71ab69c2dcd2c2e73ce909f0c98b739eafc8639d397042ea3ac0e7864e96adc11d12170c118ef98eb865a539ebf81ab6e43a61943d13031df334a73e190d5c3a21d3a477be618eaf9cf6e4fb085d5f39edc8638638638f2d29cf865031293adb7 (by decide +kernel))
      (ab 7 8 13 0x3a44367d82744d89f3a4e78794e9704e70ad20227c73886de504fc1613e2b47946686c2b415afcc36bac1a7d844c2b61b6e4949d6afb262066dc0ad40c30c568608eb27db964c18630430c796e5b71cf0fcbea1cd0892b5f901e52730c26cc704e4b785cd37042b4eb8359360422943257a2640d7f57d5b (by decide +kernel))
  have jc:aa (0x1000000000000000000000000000000080000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      jd
      (ab 6 6 12 0x3a46e8d34a4fb64c21e2530bb262020e717f21e74a4370418e43ce9695296ac1d27db6eb98878dd021e6ab5606957f2bd137cde53a432682c49df357cd356c0e764c13a74ab609d3a5734a4eb (by decide +kernel))
  have jb:aa (0x1000000000000000000000000000000000080100000020c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 129
      (ab 7 7 12 0xaf86990c9cf86c15cc55cc4e4285ab0ef07b31486410e50c1a7c486df557db739e3a23a2e0823c43b8273d390779d12b450b6eb997f1390eb2bedb9cf01a6f3a72e08e09ab6dce7ae60d37041f5390ef2be7e5b739e3c8694e0b5679cdb99939e3aca127ced (by decide +kernel))
      (ab 7 7 15 0x1a6bf8698769f60834e957c744fb0808c51da1cd834fa9d139e5ba722724f9a68fc3627206adf73eae09a6808699da898508508f23a43b43b4791d24f9d6c98c381d2639f6d58356898fb3a5b70e09cf34a314c70af1d12ddb713e44ced079ce7c368087e5069f5704e79d20c54a49c80a13550698e7d5c11f573ce96acdb0b72fe09f314e7a7210e27c3a4b70b77d48a8769f51e541a7d5ab1d13eae7a72e09a60e936c5b85b8ad0b73a49f3ad73 (by decide +kernel))
  have ja:aa (0x1000000000000000000000000000000000280100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df2f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 8 9 13 0xea0ea80821e90dc134d291b943222634c39e27ce943c75a526281c139e31c321422b44fb727d8568508ad6e50305693e758224224e910e1427385687d0ad1cd864a11d23a27d48927dc134c0ea7381acdb21c73c570bfb8273c7b03e9d2382698e89f506b865cf0f64f98a768768c538273c694865c139e9483b456a020c71ec8998adc8694fc9b77343ca7692906291331c7349c9a60fa3150f3cb0c887beae0899e452198f4fab9e748568948ed284628e93acb7 (by decide +kernel))
      (ab 7 8 12 0x568d30ad0d327ced05689f3b5031d6034ca115a3161b3b43ee8fd0d8c50a10cc90e5690d96ee889f3b44e4e73ec4040ea5098a75aea0ea06ab8269a021b91d4e789f3145fc18215afc9c139e878d321c3827e50f074a1e3adb72fe73cb70dbb723323ac304759f62fe69b8273c9f3b41d43a4795c139e3a2704e793e382bf9da09c942e09cf13927cc539d13 (by decide +kernel))
  have iz:aa (0x1000000000000000000000000000000000080100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df2f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 213
      ja
      (ab 5 6 10 0xc510c8c51da3d90c8ed18a4f9a6432749f613a1d43a41d4a118a3d89f3ad73 (by decide +kernel))
  have iy:aa (0x1000000000000000000000000000000000080100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      jb
      iz
  have ix:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3ee7dbecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 213
      (ab 7 10 13 0x40440cc51932e65fd2936c1cf1b72dd7343c8a827c7d3b432661c40db756cb9841ac99731d6dba172dc39c5b9da3260793b473ae660a021f61f621d1e543af3b2687c875cf404db1df10db26f39028818797e4fab9e023c4fa06c9c2ef29da5687d8e71d63ce73c40ce793e76814247a834faa1d1e5b786c19379cf9a1f73461c30486d198f2db90dbcf068c9a3379443c4d30da06faab62193eaf3921b9e46673db75ccdb315b9 (by decide +kernel))
      (ab 7 7 14 0x744744dbae619936cdb8fba33436326c38814e91d61d20f3a338350db26432b99421290e98659310f2063ace7ae6569b63ea32644c3a5731931e539eb98f2608819731933ec82cc99cf1e4ad0db19330c64c15e6dbe65b8b99821732dce79d6509da0a21e4758759da21d41a864fab261427590ca0643a40c759cf5ccdb315b76e55b (by decide +kernel))
  have iw:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3ee7d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      iy
      ix
  have iv:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 223
      jc
      iw
  have iu:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ecf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      je
      iv
  have it:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f3bc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      jf
      iu
  have is:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      ji
      it
  have ir:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 7 6 14 0x37e759ab11366c0f2638eb5cc69c1e493b3634e24e7d59b73d5b0af84e83e93e2b5a70c36fc43c4e8638ad57df564c6acdb856a8e15a7347d5cf69c2b46dcc36fd73061beaad8d286fd7f21e51c86573735cb0c31bf17351cad95a758898569d63561b6878eb39eb9b36748a38a3ae60ad13e0fb7345cdf51f5a72bed587455f09f69d5b12902e6fa8a24f8ada1e748a389cb5673b9615b3ec51ce966cc5 (by decide +kernel))
      is
  have iq:aa (0x1000000000000000000000000000000000000100000000c40001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 9 11 0xfb86d7f3b41daef86d8ed28f0db562b41f6ef98ae89cb21d3e21031d63966d9117de1973c5fc47c629733a41f63adab24e694e7851cf38eb6ac72d271e7694e7c3294862843dbf0c50c724e3ac878c57e4865cf66ce9445cd (by decide +kernel))
      ir
  have ip:aa (0x1000000000000000000000000004000000000100002000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      (ab 8 7 12 0x66c6ac939131ab24e44c791d6af8ef8e78e0b56898b994687869cf39cf7044528655f219452e0b7e12722650b5620566c1421dd5f1f3452e0b7e73c1cf2dc49d5f285ab56cd3051cd334ef983ec8781ec3b9a63ad5f69de71a773c66c336b98efa1b28d0f10c8865df21979ce7ab64387d90f2b63b9198b9c367cc43c7dc864f9a6d598a0ef1d628e6fcd315f37e7dbe60e934c759189cb3ec15a72cfb57dab39e0d31d6f99cf04fbe6ad83a4e5a1e13e72cfb0793adab31515 (by decide +kernel))
      (ab 6 6 9 0x93abe43c4e4eb0a134c087b4e0eea389f34d3931443c19327cad3967d8326569cb3ed5f10f13913e72cfb07d3acc5455ab (by decide +kernel))
  have io:aa (0x1000000000000000000000000004000000000100002000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 7 8 11 0x17f326396d58f983b46aa1972dab43c4545792c8748e595f0ca1eb98865f310f73c39687b564555f0154af43c8643aae622aaf9d650843df33960eb60490c3a48fc69e1b8650f03d94275ae6e78af8e889c8638a313f0cb967d83a43a61972d0f0a10bf9f634e72d5f1e4eb6acc5 (by decide +kernel))
      ip
  have im:aa (0x1000000000000000000000000004000000000100020000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479ff0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 6 6 11 0x865cb3142b63ac6dc31d5b1d70b85186dce7ab65b85793e15e31418ad596e36d0f0db13e75b4e0c52dc4cce70db1ab2dc738c543dcb864e9 (by decide +kernel))
      (ab 8 7 13 0x698eb3260d31dead8e90e93adb708f9ab1ab3366dd5b2841ab28431c7944c73890cad83d95b51dab1ab39ecd8d58e0ab6db9a615f6accd8df836dab57ccdab6878eb3a581034e51d5b34c1361dd471ce146d38a13ad3906e55b0fb0e956dab57c15a28ce90d314627c7b69c36e21f34d4739eadb3634e66c9d604c50569d273c3a456cef69c266f98adb6e73c1d2c0882d0bab6db887b9e63abe266738698698999ce1a6879d247a47a56df302844dc330bb26432e79de1a60f67784f8c343c37227dab39e356e59ce6284f8c30c3314eb51d15 (by decide +kernel))
  have il:aa (0x1000000000000000000000000004000000000100000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bff0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      (ab 8 8 13 0x455f30e785ce7b7e10f147028c50e91ce31515074a2a3148150cb6e73cd31b739e0ea629d6a3885c865ab1cf07734c738629d6a3a2ac9869cdb81ec4f9f639dab34a6282b46fc82dab1cee59d21de3ac4f8e7315154cc51c20d3a4454eb6fc42e73d1564c6941d25197f39e694c522a22a18a454d307522a0f2629d6a3b563560f99f6d5a2ae5abe40a6fcd5a1739e15adb8774870f27487ddab36e73c73cdb93a6282b41e55f3a450a2a1dd3a434c74a2a0fbb566dce79a61a64e86990f1d627c3bc759cf30d153154766d5b (by decide +kernel))
      (ab 5 6 10 0x6d9a543c2dc66ce598a7d87d88a80aa3d89f3ecc54cc454284c53ad5f6ac6ace7 (by decide +kernel))
  have ik:aa (0x1000000000000000000000000004000000000100000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479ff0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      im
      il
  have ij:aa (0x1000000000000000000000000004000000000100000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      io
      ik
  have ii:aa (0x1000000000000000000000000400000000000101000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 7 13 0x66c759cb3ce4ccd583ad0f5ac5fc778eb2d60eb6acdbb3621ee5ab61931f76ac0eb5acafb56f38cdc2e69dc1087a263adcb86466c336afb6e72e291e760c45260e3f075843c75a8e47d6b35689843e175cc3364e87919b3bcf99cb56c43c43c778eb9ad83915cf (by decide +kernel))
      (ab 7 7 16 0x57c35673d13146878e09a607489b1d6a3b3639ae58d59c11cd48a1cf66c9b34c3a4eb5cc5cc5cc89abe15f6ace09cb03a55f1cb3ce6ad0c94289b3221944dcf43c13909f0f6a3942af90f3ad6b47c1ab1d68991f66447c39ecda261ab39e3ad1323f0cbba0e91de0b5664e7a26af8c983a43ce85cb518e50b3273d130748ef6650b9cf28d0f1d647e3e615acca1739f229a6e0ab660c1e42452198fc2861b27cd33b4778e69cf3a515 (by decide +kernel))
  have ig:aa (0x1000000000000000000000000000400000000101000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 138
      (ab 7 7 14 0x1ab41614734f22be673c9f34ced099c0a133815f303187b6fc31df313e699f62d60c31df34d471d6cd877cc3abe2e64445cd5f2b5ab1a70ad66d330efabe3becd9bf56ce79d216e27c35672ce71d6a3885c21ea391182ddf3e672c7dc074b56a391177ce5c161f6f98f9861c1672d8727c75ab673cc5 (by decide +kernel))
      (ab 7 8 14 0x13ecd847ced1d635673cc543d6b0cd8f20e91422b4629a68990c8865ab31447c62b82878eb5cc1d6b980508ad18a69ae6a3b5689836c3a56b18a1d277c75abeb9a1e018447d0da1718a3ca8e69a260e9055146508ef84fbee85c7944c0f27484f94247c1443c98a69a4e03a5ab77cdb1460ad0870aa77ca182d0b9a60f228cc543c759cf66d5b (by decide +kernel))
  have ie:aa (0x1000000000000000000000000000000000000101000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      ig
      (ab 8 9 18 0x1eca134c8a95a1b61e4c556db706da1e3ac202454a10fb2b42843c98af9b5603bcd322a5686d9113155b10122a0b98a356c9996e4446d98a1f636d7f1d6d5ba2af88788f915093bbe1a643de71d662ba2b5817f46706abead8ad8eb22a73d730758d37056b6fc37ef99b71f320b42e24ed5bbe35628e6993309d3ac21e34cad0698eb22afb9420797dcc556db78c41df6ace0a8e08713eef84555b37e1ba3149f7cd2787c85dcf66c6fc73d9b60e05 (by decide +kernel))
  have id:aa (0x1000000000000000000000000000000000000101000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f73c1e67d7ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      ii
      ie
  have ic:aa (0x1000000000000000000000000000000000000101000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f73c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 8 7 15 0x7483ec75c366e80d5219374a395e3adbf1336ac44dcf57d5b0e95cc15b2e66a9f53a5cb1ab38272c3cee881f6f9c160d582ceb6fc2be5ccd572dcd10ba191d63a30dae6735cf5ac73c3ec6d8eb6ac27c7450c9871d1432d59cf1d6b9b4e173080828df327dd13ec2e6f3a1e3adab2193eae7ad615b266cc87d8b9a1e21e3ad5f17339dab30e7d473e1972cc50e0c1a0fb7cc75901105a330af8f3a1f05c3630e4cdf71d70698ae89f50dd1c139673cc586583 (by decide +kernel))
      id
  have ib:aa (0x1000000000000000000000000000000000000100000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f73c1e67d3ccf579df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 8 7 12 0x30ec18d597311f105a433ec759117dc3e67d8eb6ac3ec64c51a1e3ac79c7d8eb6ac88c36b5856ddf0fb0fb5cc888b99d6fb8938865f343c518f38878fb7cc9995e3bed591186d833740fb1d6afb56222b98f9a1b2225cc43c7d8509d65cc88b9673c5cc898e0a1e4665fcfb1732261da8782723dbce73cbf9f70d8509d6d5ad63be72c57cc38fb7dc7cce790cb96b988088cdf33ecefb561de272226bf9ce3ec3563ca023e62b6ef9e71e73be51a1f0d9110ef9cf39639677dab1e4eb60cc5 (by decide +kernel))
      (ab 7 8 11 0x7798756c44dab0898ef1131dead8eb6dd7316b18756c61cdbae66adf512760c4e4db81d650875abeccad624ec1a3e1f35ac7cd5b30e0ed3edab2228a8cd81d6f9b4e79d6b0eb13934cb989cab61131d6b587d9111d6ada2ad58b9b0e2221a679c75b5661d831331d6222ad89c9b75cc2728f9111111d62e643c888eb79d935ac49c3ad3917f1275ac8a5391393ac8ac36d58c998721b6ad837d4c5 (by decide +kernel))
  have ia:aa (0x1000000000000000000000000000000000000100000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f73c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      ic
      ib
  have hz:aa (0x1000000000000000000000000000000000000100000000c00011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 242
      ij
      ia
  have hy:aa (0x1000000000000000000000000000000000001101000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df2f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 9 14 0xaf8759ce20b4327d59343c1753b4d31d117f8341aa3b48893e39ddd432115774e7b361dd432878865dd39dcb44c86411127c2224f9ce9cbba818d287d0ea75b56063beac988987d59343ca319b3563b4704835d13e43b4e6b9e265432e7bea698d58f39f17340a1745e739e72da51f1432fa864c6e89161b432e79f52be4449f04493e284e7775030a30e91f24d89d3ad47 (by decide +kernel))
      (ab 7 8 13 0xee83ec75b4e3ce998759b70eb79c3bb0db9ea3aea34e57c23e13b0dabe7593b7d436e3eae7a7603ea0640a7e53b43c82c4f84ed135fce70ad3ec759cf69c7343ae0d3ea2223e43e4eb1030f93adf54cd5f6ac1da9d91126622640c7581f5031d6a3a1e1d63eabf8f3a663eaa39ce0f89dd40c284739d614613618e0b59949f86d030a11ce86ceb7d547075c1a7d5ab266afb963560eb814814f8a1939e0ea73ceb7d5471f54cd9b (by decide +kernel))
  have hw:aa (0x1000000000000000000000000000000000001101000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 8 7 14 0x21e3e6c38c31b730e3ba432fab9e9d87cc5fd0cbcf0682fef3b570288641d6d5c0a6d906a053e488ba22050b52063adab3e488a197d55f06940faef8d381475ba215f1a64f87e4355e73ee4fa1e1df2be518d303e95f27d031d6a3bba0ae1d5f56ac7750c843e45432fab9eb586960d4322223ecaf98777473d0c8e7861c888fa8183a63328d0f7d5cb0225f942e0eb51c88b9eee8fb887df32661d2224519116addf36f028f986ac9990f82df742e6dc865cf7d59b (by decide +kernel))
      hy
  have hu:aa (0x1000000000000000000000000000000000001101000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 6 10 0xb59cb0afc1685cf3864df310f82d0bab6e087dd9b7341bac38e71e7396879116941df4367ddab3827c8e5c32fa888a192196948fd22a197d5cf (by decide +kernel))
      hw
  have ho:aa (0x1000000000000000000000000000000000001101000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 116
      (ab 7 8 12 0x1874ec8f8fc857c2be34dab5ac44d9b736053ea76866cb5a1f734fa8ad9477e51508abea13b2d68a9331c160c1df66cc1bba7055b81415f31c69bea22a2bed593b09cb7ead869ce78af95b7e51551c57c57d4760c51cad8fcb9ecdbba449f215b7d511 (by decide +kernel))
      (ab 8 9 13 0xee8dbab64cc6a9f23ac454224ed0d53ad0f0ed34c14281434ccd9121e74327d48986d4704d9f29986950c86e4154f97ce05205432fa942ad844840a7c98e3ea865cf56c1f250c36c19de17522420541a638eea052755b0ed4cc48aee83adab0d59bf5ad5b2661d6c1c0a8a9f27d8ee857c774e78fcb7e57ced6ac9986ad5f56c86481a8e2196fc1131f302a72d59475ac39ca387dabe08990315f7ce196fd5b0579da39c90c57e1b40c39c7d9037cd6b1ab10f86c7da1960da5224dd (by decide +kernel))
  have gz:aa (0x1000000000000000000000000000000000001101000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      hu
      ho
  have gy:aa (0x1000000000000000000000001000000000001100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 68
      (ab 7 8 15 0x5acc18336695335fcc196b3ec695133b40ed6ac34c432dfa1eada8e1dac187d84327698a87ad68f834e4363e2f9b7e73d5b3961dd3ea3151ea1e57dab51c51c4fafe60c34c3e2d2a1e09f0ae8798ab5a061f62066dcc54ec2fe66cc19ba2fe1a51d56b314e70c50c540cf9 (by decide +kernel))
      (ab 7 7 15 0xfb073afe1f564d6b3066282b5ab37e08f8c536dab69c40dcb076b564cc56c99b4e206df88a9f572d7f3062062b66a84f8c9ab660cc523e22a60cd2afeb5847cb511f0d39bf3ba73d931ab2b660cb5a1b7d5030d588189f5adb9454d330e0db6ac73469c1ab0db7e72ce7a06c986a8c5075a3e1a63adab454734ee91f8e6c661d669e1b7d5031cd3eac9ad660d0f51c7382dc73b263068a8c38e7073b96326b598343cc5444e9 (by decide +kernel))
  have gx:aa (0x1000000000000000000000000000000000001100000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf779ff0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 7 11 0xd29f51d6819ce1d61f63ac73b9689843672cd59ce818af8eb44d4707d9476ac1f63ada739e9d87c91157ccda663ce3e651dab2766947cc75835457c9f40c9db4b06889bea0db28ed587d8eb1de9dc0a3722be15f694fa93e81c3640a22640df54455b (by decide +kernel))
      (ab 7 7 14 0x15f39e81ab62be0fb43673cdb07d4364f90cabead8878eb0db1d6afa3e44443cdba7641a4ec864835f73e28191315b2220db7cce7a064ec34ef99e739e4ecd31110f8b6e1aae59cf40d5f86c75a8e2721d69983963adf1436e7a8e73b261f622686c758d3a7687834db721e4cc445030f93ad5f13b0894e4e70d3069ab687856df303755f47a47a3ebe673e1b40c3ad131e711373ce751dab (by decide +kernel))
  have gw:aa (0x1000000000000000000000000000000000001100000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf579ff0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 7 8 0xeb3562721363ada539c818fa9f20fa8888191106a89cbea8191186d5b (by decide +kernel))
      gx
  have gv:aa (0x1000000000000000000000000000000000001100000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 8 7 15 0x1390c98eb0f940c88abe34e73cd31cf1a53eaf3a1e3e6694e7afe32673d9b56c3ac1f2818eb21ee5843cd30773ad9b0818eb4360afc1a818eb7dd0b91177472df110321e34c738eb07c91157c738eb86de764c4c6f8a1b73d470326519123e50f1ce34c5fcfb0ad0a135428e69df339e46686c2850dbe67c5a53ea4fa061e71e739d391cf1a63e673d0351c21e3ede71031cef8b4a1a6073a72f3a1f0287c5a585c7d0509f275b561a643c31c49cd33ced587395f21e5fc9cbea42e79c39c7d827d3940df71f173da50f93ad83 (by decide +kernel))
      gw
  have gu:aa (0x1000000000000000000000000000000000001100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799f0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      gv
      (ab 7 11 13 0x1d603ad9344c2256b51c99876850b724455b306102ab6b59113070d9de276076b563260db7cd031d6ad9335d41d6ad902a2ab59833e4889f61f103e276a06d38e713357c4e56b28ed587d87d93328e5fe1b10356c3b440c89a8e5fdab08f9f156cd586d87dafe2be39d4786d8307d9037dcd5873be21da39e1b5ada5224dd (by decide +kernel))
  have gt:aa (0x1000000000000000000000000000000000001100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf579df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 252
      gy
      gu
  have gs:aa (0x1000000000000000000000000000000000001100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      gz
      gt
  have gr:aa (0x1000000000000000000000000000010000000100000000c00001000010000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf679df0f37c5f67c7ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 105
      (ab 7 7 12 0x2725fd8136e66c3364ec3ce4fad6c98272ba8f393ec99cf69c7d4865751a727702b6e21721f814e7b36432dbb02ad89d83aca113e2730db4e2eabf89cae60eb5d46ab0209f0e75ccbf839d7373d9b34e768864bfa4e6049c84e45527d6b6ac4e48185cd0dbce73d93219075ae61738150cab64ed756dc2723acdb85089f7cd75139814e090ea050d536e73c9c8eb5d61b6ac704d599b106a195d502be686c1e47b1aa0fcb4e6dd753ea8149d60547 (by decide +kernel))
      (ab 6 8 11 0xeb17f4cc5fc3961d6f9abe39d4739e818382a3a063ac2fe2063bcaf8eb51de786c1731d6a3bceb58ee8705472fef39cec983ec759035d5b7 (by decide +kernel))
  have gq:aa (0x1000000000000000000000000000010000000100000000c00001000010000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf679df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 138
      (ab 6 7 12 0x15b0e71d61d627669c36c98758509a639dab0284d31ced5afe0e735689933089b564ecd31dd40c758758fca053e673c6187b13e69ab6c09111a732673c1a60f26a83c9d6ef9cf6ad6b (by decide +kernel))
      gr
  have gp:aa (0x1000000000000000000000000000010000000100000000c00001000010000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 5 8 0xfa8fac36d5838286cc76acd39cf1df3823ce69e1b7d581 (by decide +kernel))
      gq
  have go:aa (0x1000000000000000000000000000010000000100000000c00001000010000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      gp
      (ab 7 9 12 0x1ce2fe998449cf40c3743cebf9f61ba73b2609d95a374759f6dbaea18136e0a1436a3b26e09cf356181284d51931752193f2c0b7e13b2242ea5b942d58432bab02db9ba698285cd2d615b43c354afa260c356c999de1ab0778f2ada1e758f99931f316b64c39e7cde540ac0ab640a44533066ddd22440ac096b7cc75b567d95a8a87050d9cd6041ba705817d583 (by decide +kernel))
  have gn:aa (0x1000000000000000000000000000010000000100000000c01001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 8 7 17 0x795d4ed1e730e3eae78cd99339e1b63acb58769474364ae7dd0dad6c9bcee08a38ba9a579c0f39cf4047b5d4d2a66455cb39c1ce1a651cd5a7672c64ce78698e76acd2ad63e836c75b561a6ad8d29931a5326f388a53193ac36a3914ab6e7830d0f1ce0ee698eb6ad6b15b0bf94734ef98ad95f28edb9cf3ce22a6961715b2be39ca3c363da0606d9a63ac89b560db34d5b0c9bbe72c43cc9bce07734dab5ac8191528c35657c6dc47dab51cd31d628e818e08699036ace726c793548888886a91169583 (by decide +kernel))
      (ab 7 8 15 0x699472d669422ae58d2ad673839e6988155b3bc34e34e8193b13b4cd7534a102b02ad933454c19f6769112b40ea4457536e0fb5cc9d8db8df881a8ef9ab604dae664c7586cb5983694dd04ec73cafab61cf56ce09a55ad0f1c110da17382a3abe695031ce60c28ead857d4740c7384ecb585ac9d993356f2a8e698e7704d29831f5011029a51f41f49b1b71e53ea2d65ce056acdd47cd5 (by decide +kernel))
  have gm:aa (0x1000000000000000000000000000010000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 156
      gn
      (ab 0 2 0 0x0 (by decide +kernel))
  have gl:aa (0x1000000000000000000000000000010000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 124
      go
      gm
  have gk:aa (0x1000000000000000000000000000000010000100000000c00001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      (ab 7 8 16 0x864df9f556c795069f56addf2053eae79c14048a8c509da021132e64365cc44cb98f2b4e85cb734c5d4e71f573cfc8794faa06afa02069c9d90e0db1d6d3a1b66ddd0ae3c98ad58ee844da76ac9d8d599b57c2063ad391ce15f48672d1343c32673c315ab44c618eb66d6b0e083b4797743ba3c98a9cae68f837e37e3cabef2879cc38797e5f521f17330e18aafc1602847b0c31e52782cfc9cf66ddd56ce9 (by decide +kernel))
      (ab 7 10 13 0x272b589db6e11f3ac9db26df82b4808c508f8c536d1369c43d3b19317f4ece59ce16e64c4548fa4e0b70aed398a39d6b10323e18a73ae615a3ac69d0bad618a47d7357dab16b16b82c1ecb59131b72fe2d705a060791de6984fa3e41681a72af86acf3a720ef815b703a475c1624e3ade764c416818eb6ad5f20b21b416815b761da756c6ace5844dab5fc64cbfad6064c2babe81afe18757d0f56df9 (by decide +kernel))
  have gj:aa (0x1000000000000000000000000000000000000100000000c00001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787cdf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 220
      gk
      (ab 7 9 12 0x3025accd8c0b4e69a0260dc108186294644c73b9613b64c40cc9ae617f2d6d599357dbf08f9d60c53ac39d136ac3153b062aea64cd2ad6206206c998756c4541d64edb722a694c55cda710f14711f2d6c9b7e17312744d0f1cee581d6a38e723ec9843d132061cec991f5ac64cc3ab62023148aae6d3847dcd30e695837e4e9 (by decide +kernel))
  have gi:aa (0x1000000000000000000000000000000000000100000000c00001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 124
      (ab 7 7 14 0x794fac2e39669de71cd0551ab69de557c865cf01555b3262b6e7b360aad58818eb051d029cf66ce5abe89815462b56b9b4eee9c121960ca12193f21cb15f1a6df99b15f15f64c7cc57cadc1664d9b7742263ba819ab075a2702abe5cda73a5c10d31d669cad9ab1cb20d1f97d5a779c57c4ed0f28e35651cadb361ab44cb9a593f2d3bba62862a190fab9a1ab39e69df5315f960c79 (by decide +kernel))
      gj
  have gh:aa (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33d1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 106
      gi
      (ab 0 2 0 0x0 (by decide +kernel))
  have gg:aa (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3dcf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      gl
      gh
  have gf:aa (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      gs
      gg
  have ge:aa (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f37c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      hz
      gf
  have gd:aa (0x1000000000000000000000000000000000000100000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      iq
      ge
  have gc:aa (0x10000000000000000000000000000000000001000200004c0001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e77d3ccfc79df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 8 7 13 0x30681877c9b18340c202e598347dab1033560c540db78643ca306628c19e526c2d439a794af28440cc51f726e196ada511fc32436e8b9e15e34c818cd9363ce3a220630c7344d9a6dfb263a2e78745069363ca1069d29c95e41a7449b47c2bc69a2641a0508c547dcd745036ae291130d5bee30c2bc694b544c3be7dc2bc63b7ed5936878748c50f99f72bd1f94239c3a4734a107b3151f40c23e57ce68e6b7ec9843cfb9bf26c47ef2a2609f2245089148f13e89843efb9bf2245095e0f21ec9b47dab34c2433e733a6b915cf865c1 (by decide +kernel))
      (ab 7 8 14 0x86464cd58e8b9e4d84487795a06dc374695f36fce795e38273cd356c47c85ce79dee5c323e8c51a5023efbb56cd84061941a7d5bf704874e8b9e4da061a70e772c39dbf64c43c73b5621e10bb366fc9b40c87c40c87b4e22685c43da7396af889886da715b8cd036fcaf6dc8fc814df91321e39e4573ce9 (by decide +kernel))
  have gb:aa (0x10000000000000000000000000000000000001000200004c0001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 220
      (ab 8 7 15 0x62862a3e32616e1d24d8ad93b7cc4ec4e8c187c1d231460c1685c79462be60fa314e7030461c1685c795f343c18af9a0650c32db87940ef64cd374447f0cbeaad9cb79c1cd4049b1f51017dd030738e6b36878735df34d1306093639a508898c313e21c1e43a9360a134c285031ecc547dab10f1f33bc64cd58c998289815a4061d6acf38fa914c1a3ea4530688cce9865131def9847c80b570ba063e65d439a8993b1f50e5a270cbce1cd44c26d1f85d93101040caf2844da3e0790fb0ca26d59a6dfb8243a18a142314d31bf4ec7d617735cf (by decide +kernel))
      gc
  have ga:aa (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fb3c5e6797ccf6799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 97
      (ab 8 8 14 0xfc83157540db71cd1cd86c6986dd358fcc36e6a06e781ba34c62ba26e4284e78699ba1a662a528086e9ce1df0c1a0615e40c1ab18942dba3ee6877c6fd0fc36e6b9e74b5604fba21d11e49b10315e062a061aa3151f07911287b563ee87d0ca4510cbce3a6fbc7ec99cf34d2940441686ce9b4e3263a6d3a526e4ef1ab32636e87d2906acd387db90d34ec3266388f88fb26698136fbb561ab26e170dd6dd0310c98e34c8650373d9b3a413e6989b2521ba73886d930fa92964ce7ab677880815ac9c8a36ead83bd931cd40e294a4e96fdc1 (by decide +kernel))
      (ab 4 6 6 0x41ae0a527489d9de129374e7 (by decide +kernel))
  have fz:aa (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      gb
      ga
  have fy:aa (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 4 7 6 0x618d293634c18a18a9489b6950f094ab65fcef (by decide +kernel))
      fz
  have fx:aa (0x10000000000000000000000000000000000001000200004c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 7 12 0x2851f10cb7e778c507dcfa8699f5182dfb826947ddcf0c147c9b3b41866e83d9cf1420ea274c31cf61cc54a427c704e789f4a41f9865cf61ce9 (by decide +kernel))
      fy
  have fw:aa (0x1000000000000000000000000000000010000100020000440001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      (ab 7 7 14 0x1f526c43c9c89f32613a3143e89f6dc734315e566cfb1d61e541a73864c21e1e4b71ce305b739e89b3619b79c66c66d9385c3a4568c9c2e42e60b6e73cfb0ad3adbf1931930f28c566d8179ce7820d3ea814b744c7595a0f26082dc60a1e1e5864faa0d40c7594240a83418e30cad08198650844df30f21f4c1794759f613e07910ef29f540a8798adbab63be3141a736e50b9a85c72c1d5b707d27cc547dab (by decide +kernel))
      (ab 6 8 13 0x3263bc43c7ccd5b361e7356e694213a04ec73b7e4e9d24d88184ec795a742e7483ac665789d8e726c75942db8f389cb5607564c1d5ab27c13e3db6e62a3e10e98ae887455b4edcf (by decide +kernel))
  have fv:aa (0x1000000000000000000000000000000000000100020000440011000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e77d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      (ab 8 7 16 0x1f5027227e2979dc139e206dbab613970413e69ba27d5ab0d5b6e39ad28698448a118a81869ab616a39a698448818d328427c3d98a57b56e08f29cd73e191d6d38e087359339e3ac13e26c75abed59a58644b2619130c307495e89c323adb76fc6dcd58d585089b6fe0d0db97f2844d8e79ab30e27cc5744fa839cdbbca2be61cc50afb5643ed29b730ee6c32e582053ea0aa4f98ad5b4e6dc3eae6835618ec99b7864e9075315e557c0891423166739b0c90ea3f7d4e8b9ecd8e78f99cf74583 (by decide +kernel))
      (ab 6 7 11 0x60c66c5fce7b0687869c21e695e772c66cd3a1773c15e396734e7a070cb6ead8e5b561ab5fcd2840e191d6db9cf0d29b78341cec99b734a73e1944dbf1ab60d5f (by decide +kernel))
  have fu:aa (0x1000000000000000000000000000000000000100020000440001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e77d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      fv
      (ab 7 10 10 0x30e10339ead89dafedf9de1b766c2bed28e730ee58db8305130af4eda56fd0f19b07d8ef0ef26de572c85c69cef4ec37e4eda50e9112e090bb9e3ca735cb07ddb739e7359b0db8e779487dcd72c9b47c6dce7873cd316ed398374539 (by decide +kernel))
  have ft:aa (0x1000000000000000000000000000000000000100020000440001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 220
      fw
      fu
  have fs:aa (0x1000000000000000000000000000000000000100020000440001000000000000080000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf4799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 8 10 14 0xf2b0269420269ba21158f662b6e7d8694c507db6e34dcd72c5d4d28f9a1764c375b710f2fe1d27db963adbf1b721e20d3eadb8b51b743262a061ba39a72cc53ec374d36ac0d3404374628568748eb03127cc56e4fb6ace783a43a47598adcb6e382432d288986aa063ad7f0dd0569d23266e9863adb76fc4047486ace7857a596dce944c1ab1012bdc139e9c87d4d5a7257ce7a26698356e08c5404e7830cc51d2dba063ada70ef17f36e748749f6202226af9a60e918a7da1e61dcb56c30e628d2862b6e36e6961973583 (by decide +kernel))
      (ab 6 8 8 0x37e18a2be61c62b720dca1ec39d2ad82850307d0b5704735cf34c2843e8d59b739e62b7237e74a3e3a273c1cf1d6ada1ec386291f73583 (by decide +kernel))
  have fq:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfe79df0fbbc5e6797ccf4799e0fb3c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 7 8 12 0x1b71cd0c543dcf0818eb73c85c3a6e682263add13eaf393ec9902b9e69874cd31d677b4e3266ace788651f66c2030bba618e1d34330ba063adb71d33568787cce78d2a1d74c432f2a1d79c794e77dc34c73c09f315e569c272d3ba287c0a1d364c18ad3873b96f38d388798ad5843cdd0c7315b78343970c97f09d15e34dd33563960dd10f315e566c1d334cdd07b315d156e173ed5f (by decide +kernel))
      (ab 6 7 11 0x356075b6eaf8dca1ead81cec99ab704e78748c56dc36ee6b961ba2d418a4f9d2d386e8c57442843266ada721973cdb9d23ee13979c40c1f50f1d6e985089f6ada70c31d6db8865cd73cc56e51f (by decide +kernel))
  have fp:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc79df0fbbc5e6797ccf4799e0fb3c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 4 5 6 0x3a20d39b74a50f21973dcd (by decide +kernel))
      fq
  have fo:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf4799e0fb3c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 5 5 8 0xc51cf34c3a48a9d6062c36e7a7615b0f9c330d86ac9b1d6fb87590f87da513b73d83 (by decide +kernel))
      fp
  have fn:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf4799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 91
      fs
      fo
  have fm:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fbbc5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      ft
      fn
  have fl:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      fx
      fm
  have fk:aa (0x1000000000000000000000000000000000000100020000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 7 7 11 0x89834e6ddc139ead9de3f20b51f418e3adb71f939ec193ae68af9830c719335673cd31d6a39a52b4e915b1d157c6ac40db727273c0fa8f8adb9e43cc369c36e61c43c698fab9ed39d29d847c879861d23ea3e93e28e694c39cee58e69d160c73c0a147c87b9e6186ad0b9e736e43c510ea3f2744145cd73c9b66cc5 (by decide +kernel))
      fl
  have fj:aa (0x1000000000000000000000000000010000000100020000402001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 5 8 9 0xb59472663b4628d522228e2fe51d331d67c82d662be63ac99877cc50fb26d8713373d83 (by decide +kernel))
      (ab 8 7 13 0x1111dabf83e4d31de11f1de768f9795a717f17f13913e8f87789ca3e5fde53ead398a28e2fe2fea398a37e18afc8704628ef51c3bdbf077b7ebfc2efa80fa315391c11f2314fca1ed385fc7e5bf0d31d68fb822fe43cc51f91f96fcef51d7564c79460e050e99337d5029833143ec7591f0f91bf3bc75a8ebab6e2221cb60472c62a727db0e0f97940fac38d38d3c3677877a6616b4e51f07d0f986c4e51f0bf9117c43e61b3bd475d41133963ad751810d32223ad395ac47d8751c604774fa869d0f91134e054e55b102a7299983315cf (by decide +kernel))
  have fi:aa (0x1000000000000000000000000000000000000100020000402001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      fj
      (ab 7 9 14 0xc98ad91f73c47da522ad39d2087ab6db9876e43f2c9828e47c51c80b7efcb26d3860cdf9a747c40a7d46fd0cbca1de4d9f2a3856e0506e62b3a4814fa9de0779f269936df98310cb7e60da53b5b710fa3e1dd4327ca8e432c1870477a1b3b447c1f31fa8e382c18e0ba61f2864fcc36b5b4ee788088655b1cf60cc51b91a526c86472ce7b4e6e4c547d87604d5 (by decide +kernel))
  have fh:aa (0x1000000000000000000000000000000000000101020000400011020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d7ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 7 10 0x11f0e71028314e5c32babce87abe11f72c1ba2b4d377c1d2432e5aeaf3839de52192be8abe61cb3826acd50e7456170374568568a1864d377c416ef922c3622a416efa66d38864864a110cb7e569a637e8a84326e827e192842dc8649f2b4d377dab8142d657c5ac3da3ed381a61ed6b79c39c9990f66c82c8647d0878d321c5b8f2d5bbe4b226613ed596b865cb31547 (by decide +kernel))
      (ab 8 8 15 0x34e20231434c3ec39d9b315e76e4794734fa83a4739aa1a639cc5795e772c1bf3ea1aa22a56b7302b9a18621940a569a62fe1d2ad9aa4328abca3ea3a30290ca057940d31e5750998a31a6dcc0a222c1b9a62b6e11579447c39cb5afe4330bbea19b22a37e0748a115a314ed66d4734db70c50748a118acd9a737e8aa6616b3546282d435426d0cb7e27cad18aa39a6455ab3060b7115087d18b9acd9bf34d476ac15aaf83b4d345457c43ea388fabe6998a37e749836dd5b815c1 (by decide +kernel))
  have fg:aa (0x1000000000000000000000000000000000000101020000400011020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d3ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 6 6 11 0x382d3828e5781f46e95e2d663afef9b7e1d23a262b6e22a09b6acd516a3ce20d3ea8791f6acc572c4cc744fab56c1879c1b72bcdd11f315f760e19 (by decide +kernel))
      fh
  have ff:aa (0x1000000000000000000000000000000000000101020000400011020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 7 7 12 0x23e36e4f98a4459b043a3e4443bb058eeb9634a34a815b756cb71e71110fac2ee5b7e73abe219794ee91ebea18e30c628ad8e09da314d381440a3ba87c10f0fc0a452fa9a63ba7d4c566dcd51c205432dbab63ea0749a70f86fd0b9d216b31c6990d98650ab63ea62c0a3ca3161951d151cd1cd7d583 (by decide +kernel))
      fg
  have fe:aa (0x1000000000000000000000000000000000000101020000400011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      ff
      (ab 7 8 14 0x136808774774e79c17d4f284d8e09cf18afa862b4a80a06a38baa1e3e67d5028f3ba63be2ea45502b6ef28f99f51b7794c511518334f02b823966fc77d8334e3bec3b4a245704ad86dde539e62851de53ea8a8adb4b0b9de0a135439660dcd3ba432d28fa0d53a5e51028efb56a384525ad5f6ac39dcb1f540ae0bce0d320640a87bcad398704ebca7d474e05106887c0b19b9a705b7087b566dcfa89655f39e69cdb89d794d2c2e34a7d5833151f (by decide +kernel))
  have fc:aa (0x1000000000000000000000000000000000000101020000400011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 7 13 0x1d44549d1dd34a3eae79aa0df9a73066ace7ad6898704e986ace7a26fb8ead29ba0fa1873bc3065b8571ceaf86ad471a53ead3828bce61c1edb747c22a4387b1cebf8ee9d13ea865cf11530622a60dcf43c791c11d4c5 (by decide +kernel))
      fe
  have ez:aa (0x1000000000000000000000000000000000000101020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5f6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 106
      (ab 8 7 16 0x3bc5acc506ae0534a73d6b44c0f236cc330e07926c56c7d3b443c81881481942d387d0d39837040fad3b4a1465fcc51cd17f315cf44d6b0d3ad61da0ea34af38e8b9e062d3ad6629d68f83a23c9361cf1d126d0147c382e89de142142e78b50356ef9cb6fc7926c628143029f5306e09a51d11cb85c7461b73c62ad6898eb1d22192841d28f8df90ca3d73c8f9363ea454454e7bba0df82bab67486adbf26c34d6b7046ac69b9f028699cf3150c8568618573a447ce798afca263ac793e547 (by decide +kernel))
      (ab 7 6 14 0x2023acdd22204e5c130e5fd3311f2053ea44c44c4d8eb47dc11131d6e7886502b8277a8eba8c1b4a7687944cc2d54744cdd0af8efa8e47c85dcf26c75b067c88f856d6b1cd07c9112fe1f24e9a62198fc88a1b73d6b51c16e21d9b0d34e4af87c46e5e73bc31ddf51cdb83b48893e3e57f4cd131d61f21d6d2888a1973d83315d1 (by decide +kernel))
  have ey:aa (0x1000000000000000000000000000000000000101020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      fc
      ez
  have ex:aa (0x1000000000000000000000000000000000000100020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      ey
      (ab 6 7 11 0x64c43cbf894a8e252e7894b260d31de314e7ad64440ef355cb1cb73c354629d6a3a7225257c3b46e476b822be73cc551c4a457ca398a75b6eba8c18d51ab42e73c314eb4a5a5 (by decide +kernel))
  have ew:aa (0x1000000000000000000000000000000000000100020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      fi
      ex
  have ev:aa (0x1000000000000000000000000000000000000100020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      fk
      ew
  have eu:aa (0x1000000000000000000000000000004000000100000020440011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 105
      (ab 7 8 14 0x1f70fb4e41648adfb820fb0891c11e4c313686443c3bd471c1405bf64c3147d9198c51bf51cd3830c62c16efa170efa8e4da02d58404915e764c3eef992ba1b79c7961743e7d864d0151c1f5604891ab3266050b8f276b3610e0772b49f43e69c1932176ad011933bcc351dd357c1da3ea3ea85ced0efa173b54766cdfb02e7987 (by decide +kernel))
      (ab 7 7 14 0x57c3a6c39de0db97f2bd5f44c3a66185fcc744c27cd39bf17f66c37ef982bc3149f2859b3b5273ec3bc57c6a85b85ac3647c0db9bf8cd0fa4e57c6650ca2973d9b19b06343ee5afe579da89a1e0efc1621982d0bb6e4330d9d33bc5a8faa0d432404ed022adbabe2fee5906a29101865bf22946218f0c823d5f1e573e1b42e3159b3b50f0d3827df31e557c27cc566c6fcbf95f834ed3ed03 (by decide +kernel))
  have es:aa (0x1000000000000000000000000000004000000100000020440011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 4 4 4 0x1471866e843c30d9b1e4c5 (by decide +kernel))
      eu
  have er:aa (0x1000000000000000000000000000004000000100000020440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      es
      (ab 7 9 11 0x3e98a193206af864c51dab57c51dcf34c34d874040a3b266ad5f15f28ee798734c8a83ad5f0c9abe73cd30d31b93bd87314790a3be608fa33057a06bfc1a28e47d811810fcc328f9cf86d1366c3e61a679cf98e0b0286d9b08cd7f2b449c778d308f936cd82dcfb03ec62698cd936bfba23ca069c81a63ec27686d933bcad09b314796e4ed (by decide +kernel))
  have ep:aa (0x1000000000000000000000000000004000000100000020440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 5 6 6 0x1cf5fd130fa9bf7ccef0fb1cf3bc8783e93e1f643c1449f66cc5 (by decide +kernel))
      er
  have eo:aa (0x1000000000000000000000000000004000001101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 68
      (ab 7 8 10 0x7d86295f1872be30e18edfc66d2861d477e40d313ebf9875ae0510f36e8f5f5089c0a36e7d4c566ced0c70fb374698af98728e5a8af98a11357cc3844d5f30ea3bba23f0f86283756b2bf02857d1518adb862906a052d49b66cf9 (by decide +kernel))
      (ab 7 6 13 0x3e4694758629a56dd290eb1b95fc51cbf8309d6af89d844cd507d3ad5f6dc3b45acf9122c567786a9d6df8ee9b913b0eb30eb5c62e991583e63383482cdb842f19a0b1de94abe0aa3ac76aff18857e3141a3b48f8eb0553bc9b66e051cf131a1b6dd5f20520574c81466e1798d7f0e59f23ad1f2054362056de6319b74cef7d4a1 (by decide +kernel))
  have en:aa (0x1000000000000000000000000000004000000101000020400011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3dcf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 138
      (ab 6 7 12 0x3ea03e5f33a65accdc62938eb19b37e142a38b5a1e2312bce79b757d130a121e2ff15836e6fcad7ce1f436462e99df028a3874d6b43caf8cd8dbabe814794b584391166ce598a7d9029d33be17 (by decide +kernel))
      (ab 8 8 14 0x466e8bbea39228314eb77d5f6ace59229cb382df872c354354ad18a93abe0ad20231475b56a398774c2b4888628f29f58cc3ee73e313eb0d87de331f78c6050b5101354628f99cf2b61f2221131de6a8c585d5f07d5bf8cc8c5df1e73be452dfc360d515af29c187c3ea80b9e3ea3be1723106a8aa2750115b0291981e4eb77c0f275c3e85c275cf3154766c74c15f15f3b60544cad1cf0fb05789f3b5132b5750c307908090e44c758f381e50174d4707c8ef74c1dc439b70f911744faabe1e557dcb2310e795f28f198619cf2be3cc0a7d59b315b7 (by decide +kernel))
  have em:aa (0x1000000000000000000000000000004000000101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3dcf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      en
      (ab 7 10 13 0x814db9a60bf915b7e8188adbf09b66d1f276ba84393b314790dd19b2d44ec23366cd5bbe61cbfa8e57c4f98a3ea3ea1d6afbe685c6acdf862b6efc8df9b71b761c3bc6fccd9b74cd5f815153e41e73a66fd1f1cf44c1b766cdf95f746054048a8404793e4d5 (by decide +kernel))
  have el:aa (0x1000000000000000000000000000004000000101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      eo
      em
  have ek:aa (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf77bdf0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 147
      (ab 7 9 12 0x3b46e6053541de3ad0f1b93ed29074cad0ad285b921b10db366fced1df19b1f757cc54a5031a7133206cd8e98315291bf86d0351cef1a70c557c2be43cc551c081b6e4f98a119a8eef876b6e4db368f834c6aa060dd04f98a699da0629dacda668f8dc8769f23e64546e840c7b1031424f98a949f6bf8c99a50948f92b464d150e99de1d6af90f1291933567c93e5fcc53ec5fccd88798a8fad6e8911 (by decide +kernel))
      (ab 7 8 9 0x9c9b721e06db6e3ad2957c37e8786dd1f1b740c75abea3834c75a8e88842e9cb3228e1aa4550f6ac51c7e50f075a524455f64c1aa8782bc75a52afb4ab5837475abe18a43c28e8a9a6768b58d30818eb4a43adb957cd50c54457f (by decide +kernel))
  have ej:aa (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf77bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 8 7 14 0xc3b723261f61df3b48f8ef66da70779a60ed0eb1de6ab7e87a8e21e22b8c447ce086189f314e9c3e1b93b47c91186cd31b922b43687ce99f2444fb6dc64c938d30fa87d9f94543e449c779aa3acfcb26695bf43d6b04e4d335451c9c98a28e445150d30f93ed2701da6998a1a643e85cfb4546fcd5704fcb260938c52228a9f61aa23140b2b8dccc67691134db707c9f6d2afe3be6958774430e24eef9029a55fcfb2051a586cef07db6e21b3a67787da3ed3887869b4eb598720d0ef1d70288798742efa9115fcc511f7e599 (by decide +kernel))
      ek
  have ei:aa (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      el
      ej
  have eh:aa (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      ep
      ei
  have eg:aa (0x1000000000000000000000000000004000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 8 13 0x3150db320af98721b43cc54a5a50cca2964c49c49e1b69444c7587c8d326db730e8f91107d887c36cc9870d37e53b20530e39e1de40473cc398a47d0f9363c89388fa8e3ea10f1a686d0fa2a48a47b0dbea814893e599082e31744452dbbea1b77047d4c534b06a52c08939470d31f6bf874d0db6e0faa1941a3ea8350c98a81b6eaf83acc3c32d28fab9e948e78c544545 (by decide +kernel))
      eh
  have ef:aa (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5ee7d3ccfe7bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 125
      (ab 7 9 13 0x56ba26e40ad1ba938c5175356d382b462c32afbca34a34e5fc315b757e0d049dab69c47c34c62a1e1d23ca604ad49d9b8143266add11d12fed38bf9ab72cb74a4372db8c99b757c1ab17f15a27d03864dcbcacd849cdb88fbced38314f29cf5d59b03cacd96e3364fa064ed7f74423e4ed06b36336e8c0a76911 (by decide +kernel))
      (ab 7 8 11 0x21e1c1356698878dd0791d1225f91f573d750c0a1e4ec888758a39d126d031d110f1a615e6ac64cd593e81b823ea7444fb9e89afecd88886042fe3ca06e0b3634a222604d31cf40dcb0795f339e3caf3b360f9bca175794fa9f943d1305685693e899d60babca7d4a10bac1a7d47940db76e55f (by decide +kernel))
  have ee:aa (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 223
      (ab 8 8 14 0xd51c13a4ad0c99866eabe3364321a636e81beaaf881afe2be2becd849c778c9abe618cd96e3adb70f2887beae08cd90f0b70b726c2bcad49df95d42dc4ecef5fc34c64d5f1c1103326382dbabe15f6dc7e59b49d750578eb20d40d5f1a6bf93e899da18e1ab57cc302265689b7e4ed08345a9d261837256bf21ab8ccf9bca13630df53b55f0af99b136768794fab36619ba8182064d93e2be619d6074527206ba83a43c8dc9db069f50ed5fd810eb0834ed2fef29f540dab57c2454ed7f0f9c3e20322b02fc9a6a3911 (by decide +kernel))
      ef
  have ed:aa (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 6 8 10 0x604ef1d60fb6acdb74dd10fa9b690cdf9472760939de404db74db91d1080bf2df8808eb0eb49ca3ba661911 (by decide +kernel))
      ee
  have ec:aa (0x1000000000000000000000000000000000000100000020440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 2 6 2 0x43c4ecfb (by decide +kernel))
      ed
  have eb:aa (0x10000000000000000000000000000000000001010000a0400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb7c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 258
      (ab 7 7 12 0xad3ec3ea7456b04a48895a7d56b6fc15a315110c515a7d87c8fb74d9b34c47c2b47ca4e618808ef02b4629f2445d136e2d6445bf0dd115794794664750f93324a49f3159b49d3309f1aa3a2db834c1543a8748c51e5273e40c274813eb5a4e6dc890c547d9908a4ad22921982c9f49c1a64388a4774e8c166993e30dbf39e6dd2966d13 (by decide +kernel))
      (ab 8 8 17 0xad0438b7222db8d5ad6628628568c5455dd02fe6eb7e2fe6dd3366448adfbf2d28628ee9a519b19b36e698cd9ab5acc54a4774774791b709b10e0af2fe4d8f2cd9a61b734c836333260612591e464cd58c99ab1e6298343565fc26db7834d33b5bf0550c21dd66c705bf3563c82294321dde73f2704e7a8e898cd8f91d293893b5669ad66a9059f9132ba30ba2af286961739e085e1b34c22a3ca06cdb6e3f20b58644544a4439a630c5ac8b0ba296fc1b71b68ac2e0db98a94c5215a37462a22998fc880914a261ba8f91498af39cf1dd11f6ae175adf5 (by decide +kernel))
  have ea:aa (0x10000000000000000000000000000000000001010000a0400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 6 9 0xa14546a8cc8819aa6e83e5991e50dfbf273df51d1815150748c21d2416815151e4d52b43266183087566c1363a87c99b0ea5ba660f232673c1e5ab21c2b8755acc5 (by decide +kernel))
      eb
  have dz:aa (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf8fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 8 8 16 0x3ea814315f939e04d8b583a8ed27d131d70281443c89f2d6446055d4dd1cf09b1d6136fa902b9e0c71463564448f93b34c1e4eb8157537421e8982243ca3e698ba87940c7586988f91144c818879d6b598aa3bba0ad34c356a39ba205184374790baa8e2fe6fd028e094240a569da1bf15a9383a4ad03e5ab39ee081f54b2898eb774e7b56ba942a3ad6699aa1dd27c1e4b71dd16e4e861c0a1b727d332d60ad12926c1849f1dd40cd31030eb0772064e9a6b5a8e62932947455e5 (by decide +kernel))
      (ab 7 8 14 0x3553b079469b6e938cc8c70ad12728cccbf28787789152734c794915a531d7f0ad444a3b7e1752fe9386fd2734c1271d656ba21111aafcc1a0dd44c1aa3265ba2634c75bce7e4e7bea2eaf2832694a261f54a4889d225228ecc9ba1029753ea5b864ced0dc9f96fce949d130e93acd57748341d6d5bca0a3b5673ceb7d43a65181f49f3f2818eb774c543d6b (by decide +kernel))
  have dy:aa (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccfe7bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      ea
      dz
  have dx:aa (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf67bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 7 8 11 0x40a40a62ba27d413adcbca05a9f69385a8769a622a4da3e4161152b4eb1bf1e5136fca768786fce916b3746a86a9862d675ba60dc9f51f4d30cc9a69d8eb06d9d23326e8c30ad10cbea6e9d6e9a8e075a2ae88e78f2c1613e4eca393387db9315dd1f906da6617f835033a61f21e4eb74415a768d51d33741da375990e9355f96fda5 (by decide +kernel))
      dy
  have dw:aa (0x1000000000000000000000000000000000000101000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 8 12 0x22a314eb28e276445870fb10f09160d3ea9495e28c638fa856b7e1e4eb39eaf87d8c561da5 (by decide +kernel))
      dx
  have dv:aa (0x1000000000000000000000000000000000000100000020400009000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf57bdf0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 242
      (ab 8 7 14 0xdc9da1336e466d348374864c540e5986cf974423e40d9b103372af87c827d5f3a451c15f6dcd5a2604f87b6de1b40c226af936768f2df9aa36e74cdf90f0769473159b139061b7ea389f03b4fb6acad0568a313e2742dd2c94215a3c9f60ea1eccd89f4ccc557d290fb03d8af95e27d294cc82c76933356dc821b66c2dc4f8f2e89da33657c0fb1ec1f49f57cc54a466c1f5bf2be6aa06bf80f24550f9aadcb0e0f939ee981ba99a3e40d9b17508aba28fb26372c38898af90f4a443c66cdd0bf9390bfa524e49f3148743e494aea454ad3edd16ad6b (by decide +kernel))
      (ab 6 8 10 0xad3bc6ac6fd032226e8fb07d91f07b13e819113140f9815ab1f540c889bacd8af86e83a8791114ccc566c9b1032224cd7f04daea2ea568878fb10f1f6d599310f1f6052cd8878eb26d753156b (by decide +kernel))
  have du:aa (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf57bdf0fb7e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 147
      dv
      (ab 6 8 12 0x1b63b5a728e28ebf8e78a3b56034c6293ed5c0a1d6baa7264d6b1390fb695830d511519347c2d66aa063ad2957c5d511 (by decide +kernel))
  have dt:aa (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf57bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 7 7 14 0x8884d9f2ba9a5026ced222cd88f9029d33bc66c7d93e445a728e3ea73c6ac5b87791127d3334a1aa66488c0abf87db061753ec5d4cca1eb581e5f5139307029a561cc51751a736e62860d0f695f909cba266c3367683f30db26dfa1e0c566d470f906e477a6618e2ea699a56fd02ba2769028dfb266aafe0f91aad584e5d121ec9ad63a2354d29b961de5 (by decide +kernel))
      du
  have ds:aa (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      dw
      dt
  have dr:aa (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      ec
      ds
  have dq:aa (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      eg
      dr
  have dp:aa (0x1000000000000000000000000000000000000100000020400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 248
      (ab 7 7 10 0x24e3ac1d6d2a26cc82264ecfb09b61da540408fb56276b598734a80a726a8d396b0ed51c73d7f2be0fb0f27686a9d29387d9011de3261d2db902b0e40a61cd5794fca7607db4e1f6af98736ca380fa748a10f2a38938dfa1e1a6a386dd9357d133b5456e4139375d10e951511 (by decide +kernel))
      dq
  have dn:aa (0x1000000000000000000000000000004000000101002000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccfc7bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 6 7 8 0x6a8948e88faa53148fa8225131d702b326e83c83adf508713e44b323a66ac13a75a8eef8448948f2112ccbce13a1e48a99973cc5 (by decide +kernel))
      (ab 8 6 13 0x4a4dd1da41a22a39662ba20c57450f8eb6657f0ed16a2523ba7d475b326e87745abbe24e818eb3543acbf98a16a3545fcc572c2ea8a4355f96fce79059f93eaccb2640a7d47587d4b50eb31529113077ccca4e7794618a759aae98df9cf60d0f1d10949ba37e26cd51cb314314eb4e41366a872dab0ba9a5834fa8eb6fd2940464c3a4664dd19918a4061b40c665130d5193314eb51c4cc758093a263acd583431c75beadfbe616a35479cc543ee5afe16a3142d462bea21e1b977c4543c9f2939aae98809d3075b5673d4760d5f (by decide +kernel))
  have dm:aa (0x1000000000000000000000000000004000000101002000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 6 6 9 0x3bce58d29834a4774e584dc3e454fab320eb51cc1901060ce949c75ba61016fcc1875ba6778809366a8774fa8faa2ad598307d3a6cc8454d2ba220260df572cc5 (by decide +kernel))
      dn
  have dl:aa (0x1000000000000000000000000000004000000100002000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      dm
      (ab 7 7 13 0x9c89cb0e43cd50c5175326af8ba8c543cd2a5208659361cd54ec2725fda5099b4a25251d9357c6ac315932721da35435476b96d2a1e17f31c272cc86fdf339674cc1b4a2297d4d2862bf2c9a1e61d3b0c99393ec79ce5881b56356694ccba63be8a4f3b2660d0f1331df0892664fb5669477d933062fe74c64cf390366c7db326ea4e22a69449cd29ba2520ef8ae26c794e4c53add1 (by decide +kernel))
  have dk:aa (0x1000000000000000000000000000000000000100002000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      dl
      (ab 8 10 14 0x37e332fa9dd021b1df02b0289887c66e1b05543ed5c0a87527665d13741f61128790332645422460c8a8f29c857c7393644c4e4a39874ec75aeae881d6d5ba23562be43dc17d5068748948818cd851a8e899833b47391220672c8a9831031d6a39029f522a60d0f1e5dd604c51ab1d13746a869d3939e0e99dd3ce3c9cf66d8110eb4ec981d702abe19b1d702a1e39c64e1d6ac7446e49d61cc50dc8875d16acc5455e50d506e8d58d587d49b61ce7b9662a72e88888dd181089744c5665f1 (by decide +kernel))
  have dj:aa (0x1000000000000000000000000000000000000100000000440001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 8 8 13 0x5b911744c506e8eb51c3741d45b98a7d813a1e462bce6ac44cc9b7e4d9daf2827430c30dd33745a83c98a948b710f0e99cf604d30699867486e9e72fe2ff0c86a8c526c2ea73cc374c219452509aa4326e88a4e7ba6864c586d031d6a384389f08721986d030c99e739e16e2bdb78643266dce7c324fa262022525088648661b40c79c865bf44c890fb94787c79cd5c6243efa8c98d59bf8ce0d0c50fcb270c88ce196dd751e43566fe3321f6657f26ced0c5445cd (by decide +kernel))
      (ab 8 8 17 0x74474488ba60dd09b31488ba2c386e89b0898eb7d47946dc9b834ed222df8cc851dbf30ee8862a22f88768375b70ed13a808628d583be3cbf273e194043e28649d1ab3e27e50c8f2dbc3636e36e2ea2750136dd330c3142d436c6fcdb9cb51ca11e737e18a9ca193a65fcdb8db9cb51c793546fc6acdb97f72ced26c18a80a19069a020c527ce5c325b8df9da444fb0dc87db6e74827ced2246dc34e382dcaea878c101dc4fb82d39a60c31bf3a669a527da021069f65fc878c117f34d0172d130d51823a228e3b5cb314eb73593 (by decide +kernel))
  have di:aa (0x1000000000000000000000000000004000000101000000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 8 12 0x1da2523a4889990cc9da445b72740ed51c8893a8a8b5118a2986c454094c1702b6e73d0144c40a509366a81e418715a1b452e8a064cc43681a5244c4cc949110793b434c66482ce7a2986d0351c2528993387c1aa8181e4d577c225998349b1473acc5 (by decide +kernel))
      (ab 7 9 12 0x13a6a88a9f5315d337e332332628618c574c1864544d9aa22622a6191593662ba21d3455f537edb86a8db98a758769151aa3a25a8c510daea31435462918a2adba1f02843c9aae8929404c310117f665330d518a75b563ea3543561f0705229132843c9aa8090586dd9335674e171a5835148898c39d64cdf5315cb (by decide +kernel))
  have dh:aa (0x1000000000000000000000000000000000000101000000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      di
      (ab 7 7 13 0xc3891462c167e426c75a72ee87686293644c314eb7d421f436c39bf0eec366ac36f0db7e76aea3147e43ad39455e564c0dc8939d24e9da354815157943a7069e503a87915ef987dbce73ddd1470ea7589384d83a93e698eb814c566c374454e583a48abcacd93a19b375991011991d466c4d99927cc54cc355f1 (by decide +kernel))
  have dg:aa (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb7c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      dh
      (ab 6 8 9 0xd53a672c13627dbf356ef8efb720a113e618c50c713ed59cb2291d61d6df9ab77d290452a3c366e86e87c840cb73159b0f898abf9f603a9113159b0f9222bfa6611128e7586a84a5b773418a355cd72d7f44dd1 (by decide +kernel))
  have df:aa (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf67bff2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      dj
      dg
  have de:aa (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bff2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 7 11 0xe683146ab6e0eb4a5a544c354629069f54629144cce7a2618a75b4a7c41f26a8e88faa5280b9ac083ee628eb222f881e6191da1ab36f069f50d298736efbc329491173545 (by decide +kernel))
      df
  have dd:aa (0x1000000000000000000000000000000000000100000000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      dk
      de
  have dc:aa (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 8 14 0x354739d109cba2cc8df9d33561298155f18a7c41029d34a5270e8a1f34d47105a1739e1d7029d34a47e4e7902b32a3abe6a887df91bf85ce78df8355bf85c6fdcf57d151e739674ce787d4870ae33224ee89cb27dab315cd6040d56ada73060769116fcc1b9acc8c18355e70f39da2be6a8fa3ad9906a8fa3adf1745a5 (by decide +kernel))
      (ab 8 9 16 0xeb3752904a413694bca07926d4572c49c7593e819da1cb8343b5f139c0d51a61de3723730d9a63ae05604ed0c09ba7c4e766c88b7e111514695028df9cb2dc18a81a220db6043ec6da061ba315117352974c6fc665cb073b32f88dc8e8b323ca3ce3ca0d64f95a314eb604605cf0e8b32f88888cc85796a28a40acc9a6c08eb21705789b13e3c9cf514e8a06e6b36a3851c738eb6941dacc876b6e73c88839a7c4eb664e7b4aa2b061f21f2628e88dc9111029f5315d166cc1b3222a60ce88e69d12d434ac09ba1031d6e881d44389f6059b11160cc54a533 (by decide +kernel))
  have db:aa (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf2fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      dd
      dc
  have da:aa (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      dp
      db
  have cz:aa (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      ev
      da
  have cy:aa (0x1000000000000000000000000000000000000100000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      gd
      cz
  have cx:aa (0x1000000000000000000000000000000100000000800000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      (ab 7 7 11 0x1477e59910c8509aad59471ce081b563ad5f06a9116ad0f1451d67e4e77d457c6e4fa9ceccb9606ad47734436f8bea14740e1d57c874e7744734b9874444cd51d65cdab11174db90e72b6266266d5850a1e5ccdb1ab2e61d32dd0f1ce758c09f93e69d9117d5a7 (by decide +kernel))
      (ab 7 8 13 0x40a0f21731e4e76ac1068eb57dab72c1f131c758d357dd109987493b3e2a3be674cd58e9b9e2b66ac36c77a8e1de2ddd314712774c9f85d9b7340c75cc73879e2b43e86c4c686c793ad5f6ac1f136c24e6db56afc2e3567cc56c2dc4fa666ae1766cd390c8e992cab6cd86ad5f15b66e1773df510f1932666ac206a39ab72d5f11311351c999d366d99 (by decide +kernel))
  have cw:aa (0x1000000000000000000000000000000100000000800000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 7 7 14 0xc99733a6dca1e0579cf56ce9a2618136c88a661aa8190f1ab2764a426640c9f69d737d44a5d1049df356c6653311321e1b627c889f6d590e8778939b70bba673d9b0af8f675864c40c4a4eb73d470e91b93a23c8cc8eb13b1d164c9f44c34e74836d0f04fb4e745034e44a4eb5cdab11524e3f2c990eb9e40c4a4eb74ce7 (by decide +kernel))
      cx
  have cv:aa (0x1000000000000000000000000000000100000001000020c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 8 8 14 0x16e0f24389f7cddd20b43f02844c5190f9a63adf308998e24e518eb0eb0889d2664a343c6acee87750ccb213b22bca69c16a38c99069dd0fb1d33bc3bc7d93e8a81aa15c79454eb0a38f63ba0eaf290e27674cee93e69be61f30af0871364ecc71e4e904d8f2758a389f34dab0c993377482df5222ccbee1420815df834fa81aa758a285790f05902c368a50f774e91e41d2fb96b00f26a90e1e582cc351c4fa2a22909d9e521e0b51cee89f274d36dc0e9136fbc0a7741dd1e4e9796170749d607cc8aa389d93e69885cd374dcf (by decide +kernel))
      (ab 7 8 13 0x7973422a87851de534c2761e5744774f29f2a38f2828a8a4f9a6f39cf6e40d374e0d24f42eee81a6e9b9a0d5929734d3795d157c73c9d84e84e93e08710327cd379ce7ad6021c793a56b2762d64ed750eb73d0f10fb5673d0b8f9a1739e8aabefa99913b1d343c2764a4e95cc40c7586a83da53059d10795ac1297d4e943ed5abe1f54324ed730fb2063ad5f1f543274d0f73da5 (by decide +kernel))
  have cu:aa (0x1000000000000000000000000000000100000001000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787ccf8799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 128
      (ab 7 7 15 0xf281a6a2bce0eb515d305087c4c71e4e9a8a4a5cb0e995f10f0d59d33e4d3086cd598e698f89d30eb79d0f3f23ca8ebaba2e680ae39dcb51494bea08784e9d6b993335674d75094a1b57cb99d37d5a710f09d3ac43c75ba6cd8748a2874cd5a061d143263a663ad5f1333a6738f24a5a5 (by decide +kernel))
      (ab 7 8 13 0x24f4a4774d3ae641a34e6641e5297755f00ae39de716b77415c73ba6a28795ab3ce0db1452dd732d62b5dd0bac8ae9b4e3cb7209db4e99873b56252e9b4a0b736e252a382b84543c7387c84508708a87b4e3cbea1ab814ee9d31ce7947c87c9cf22408728e69d0bbba7d47386ad14a0b21c51a1743cd505751421e39cf2c6234e3eedba1b11f18e26c73c1610e15c64cc71cef981ed471cf0bbba7d5291e59b (by decide +kernel))
  have cs:aa (0x1000000000000000000000000000000100000001000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 7 7 13 0x7cc432744d33eadb887b9eb5879ce7b9a1cd09d1a6f29f509d3ae1b57d933361031ec1eceb5cd4703727d5e757d930dc9f569d73336998695028f266c1464a4790a28afa52c98fab4e3ee24f0f99342ecd93b228734fab2669c51d9b73dd3 (by decide +kernel))
      cu
  have cr:aa (0x1000000000000000000000000000000100000001000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      cv
      cs
  have cq:aa (0x1000000000000000000000000000000100000000000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      cr
      (ab 8 9 16 0x759cef3839de73566381ab27e173a2fbb9e15f1cee58acbea1f5080905ab643cd51e427ce76e4acb4e0e6c327d5a77e409f07b05127cb9ad60ef43c1541ec790a26984e9d70da8e0438f2698eb21e39c7d8508608d327d136ac1421824f9f64160a24f9a6adb721cefca8a2d643c13aa39a62e62b2af843e1b1d6a38fa9f15ac18635674cd321ed38f8863ab2af81ecc739e39a87a8e818f23ca7d43a651cd38742be436a387b3ad5928428e73c44c698eb79e1d39dd110f66575 (by decide +kernel))
  have cp:aa (0x1000000000000000000000000000000100000000000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf679df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      cw
      cq
  have co:aa (0x1000000000000000000000000000000100000000000000c00001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 8 12 0x3c90e27c80844c75a1e13e404ad8c991131df766c445cf73485c664d5a177dcd3882df756c57c6661f47ee7beac090c9991f939ad38e79a73f2fa8d390e8f3c3669df5745751111069f54321e743c75ab6c0a520fb35685d290fca177d4e99e739d59073885cfb9e71d6508e731d590c11331e4d5a171332193ad0bbee94ba221e86415f7de0d3ea3ea73ab2129875d173da5 (by decide +kernel))
      cp
  have cn:aa (0x1000000000000000000000000000000100000000040000c00001000100000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 8 9 15 0x3a2b993335674c3ce6acfb795b9043e2b416dc85b8305030b594263815a2756b82d0d9a615a28e5089d3ad5f22b1470d5a8a3e56b82d0da1f0c82dc77a1b1058ef0ef86ced31cfb06ac624550f16b0ed0ad13aa3851d730d50d52b5ab5ae0b21d86c23f0eba669834cad142274eb74491448a4e8dfa452b60b24586c5ac9161b74df90d53ce73d837340db31c35715a1f1f186d0f0d5c1687435687a1d86cd324539d450d589d57c7385090f1ce2761b21d21d86dd13ac4cb1fa457e443c5ccd33a66e5811813f23a27e50f60df5 (by decide +kernel))
      (ab 7 9 15 0x432e690e843c79c63abe60e1b604fcbea39a0c7735cb03a669bcefcb72073cb737f0c9b93f2878875e707e6195ad0eb7e698f28c137273beaa28af9f515f0878c13bc3acb70779da0d54e50f1f108f9aa3ade757cc703e96e10cbeedb81424fa2b5cc95e1b79c2e6274f96fc1aa2b60b6acc734d6b3060c19b6638eb03e4d56dcfc831cad0a123e6ab5669818e432db90cb7e699833b44e4d543d47735d1 (by decide +kernel))
  have cm:aa (0x1000000000000000000000000000000100000000000000c00001000100000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47ddf0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      (ab 8 11 14 0x818c990317f4ccc721e01d247d7351c77c94ab610e51c77e0b43e9993acd9a660c2be60cac8d583a59b34c85cc99cf43d47355151471e7356229835bf118b723e31483cbf273d0f07e62b3967d5e722b6fc21ea3a2a3a2f8abe63856831c2dd4739eaf93a7583b5ab3a602b5ab744fabce74d6b1f515a15ae9835456bce15ae9ba2a3843e86ce9c8a8ad471d13ea452914e993ab5b7e6981bf3a4769f66390f08a5bf3a673c9d3ac7ccd58769068510777e4e7ad6df86fd931ab37e3566fd1f7cce7a8e3f27cce7a1774cd366d45 (by decide +kernel))
      (ab 6 9 11 0x6ac3ec738455b734d9308a5b756d9b22939e452699330454eb1b90faa4551d6b34df32054cda73561ab2b66a89d64d5f (by decide +kernel))
  have cl:aa (0x1000000000000000000000000000000100000000000000c00001000100000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      cn
      cm
  have ck:aa (0x1000000000000000000000000000000100000000000000c00001000100000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 8 9 14 0x30616e73c57df31d6a29da3061189f53b4e9514ad05fc85d933eced28a4a41f67692960cc10c71bf3a6462d58a3a725650308ad0fb4ef98d38f29d15fde703d8f2a0d2197c4db69ca3c1673c1a7604bf9b656422a4da8e63a660c7564e8a1760c3a42bead9733a62e674c74d5f6ac5cc37269e45146e9b9e3727d50c9e53a2ba959284744fa9f912934ef99e742e245865cf60d0f3541cf3563ad453b45d4bf9833046ac9999306ad7f10d9823f251b265cc73dd33063e8d59d30ba98ec998326e45354e7 (by decide +kernel))
      cl
  have cj:aa (0x1000000000000000000000000000000100000000800000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 7 9 13 0x39a899732665a9831b6219276df9831451f30fb6ac999831733070b98e73d9b3b428a454ad44428a3726fd151132e6949831f4e71d32661934ec44c75abead98304ccc195e8986d98340c0db23d031cf1933bca3056cd5946f28dfb9e8998343c1333e6d383ca87b4ef39de2666ac7950f2dc638cd98373c2064edbf1031b6d5c2eb98794e79ab44c226d5ae660ce73b4d5 (by decide +kernel))
      (ab 8 8 12 0x2770b83adbf5144a48ad0fa6628e4cce99292228a8445bf2316ac8c5cf5159b115b7e0db1d646269a8e23177d3366c81434ed58df9ab85d156e5e51e53e673c6e46d93b1ab1b6afc2e3567cce78f29cf85d9b34efa8e99830a3a2633622715a66206c1abe0fca8e818eb063b363ec75a662666aca39117cc73c88b068a8d58a3b961113eadf9473a6b58898eb1a644434c89b56226a39d366d456648c4889e51e51ab0c75cd473061bf796197344cc5cce9b4e1d62b64ccd5088ba6d3bf234ef2b723061bf3b4a3a8a2b61ab51cad93357cc1b323f2795a77d575 (by decide +kernel))
  have ci:aa (0x1000000000000000000000000000000100000000000020c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 7 8 11 0x604ed07cd9b063c1618ef9a1739eb99daa28cda191391990af39ecd8e787d27d13079205416db922b9e0fa1e49f2728aabe0f29cf2e631c64ccc8b9c2e519da60c7d43cd50c9a1757cc19e51733064f8cd9d30d55cc73d8343d29 (by decide +kernel))
      (ab 8 9 16 0x13b10357c57c1b743eafbe619957e0b454ad6e41a64cc7590f7dcef8d59111937cc0c318e43826cc71f349c9f0793725b87587598e30661a8e445df82d151933e70bb361f309d34d451f941687d1579440a41686d0f90f664ad07b2e61e61711528a13915aa290ba2aaf90f1f325985d9b795f56043badc86dca38eb18334c2b50f665f53f2043e1b2dc0ad1429cc36afbea11f0d54e4416818a151c274354759f52b450c36af81daf3c5687c0d52b44eb7305922c363ce3ce7e61b1f982df55cda779575 (by decide +kernel))
  have ch:aa (0x1000000000000000000000000000000100000000000000c00001000000800000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 6 6 0x2527d433682d99082d9943da5834336c08c0aea695cf (by decide +kernel))
      (ab 8 9 15 0xc9bce0698eb64d290fcb268aba611574dcb0d3075c1a034d477cc4ee1739f06c8ac9b7e1e757c85cdcb7e37ed3bca1734cc4a5d3129222dfb4a33273ce987cd471bf0f2c2e3cf0da8ec986650db96999d357c74c7c4dfc2e73cd3ae6fa87d5291f517381440a5cd157954707d5bf2b53309d39ee9b36c08604fcb26444e9874df91e71d674df509da1b21b3a6fcb9a15a3ac86c6a8eb7947d58157c13af382764586c7584ebf23727d5815cda70e9c0a39e74df5040c88b2610364c8893b43dcd7e59951c64c7e46e4fab02d38dc9f51937e5994cd75 (by decide +kernel))
  have cg:aa (0x1000000000000000000000000000000100000000040000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 7 8 13 0xdc88c5cd3ea16a2b5b943c3ca3f2e6887c75c8afaa1e21e445bf076921a1b3f26048c50c9f56dc9c96e445a75cc2b4758df8e995ac9abe8f8fc9e5118a198ac3f26dc3e86c2d46a90c8d58c5cb1d60faa1934ced1f23ea8c4d51d6b5b9a3ea3f243ae7b3216a274f28796193ea56847c4461b27ceb64d5f1b93ba7d4774fa905a1b0c71d63ba8649d8a41da274d3875e52197e5935cd47 (by decide +kernel))
      (ab 6 9 11 0x2312313ea21d7d445619794fcb2623e4543567691534c3b48a9423ac37e8793a13a2b5f90f2c6213a74cee9f93cadc8dcbeac0b4e2310ed1ce43cafc570287595f7d47d50c83ea2230cb263ea8650f735477e599 (by decide +kernel))
  have cf:aa (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f73c1e67d7cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 9 10 0x11f085d4722b42edba8a69d730d39152b55f08f96a1d64ed1501a6db9dab9817347e0b69ce9abe0eb326afa2a56b72064cd318e40b15a8e8a8f98c9c368a418e5089d82c4b2f98c9c521422760b51d4542e42e0f24cc72c75a3ed388f8eb5ac3e619972c34c7593a34e3cc168fabe0c99daf98a38372ef9aa4a55f82c3a651d5f85d152b59b (by decide +kernel))
      (ab 7 8 14 0x28e64c0ed5156b6ac4541f634c878eb28ea2ad6e98b98e9abee585140eb6dd455cc1aa147454eb64d5f835bf10fa1739eb986dd05a1f47ce7abe45603560b1d6afc1a40b18a1f39ea38fc922b7273ced057d4739f18a528a83ac69be673c835ab094514be618e49d11835bf16b22221e3ac41afc9a687d0b9cf51dd35159b (by decide +kernel))
  have ce:aa (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d7cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 242
      (ab 7 9 12 0x42edf84164e57369c3566fcad51457c51c28e75abed3a2adc905a1b34e85c50877c998d31d6af93a0dcc1664cd3a172843730599320b69c2b44dc2e3c9290871bf2665b84a55f27c04389f77cd357d47275150c99f343615e1ec3cc166a89d0d320d6fcad5159b (by decide +kernel))
      cf
  have cd:aa (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67d3cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 4 7 6 0x4540b76adb93b48885b8f39d35ad29 (by decide +kernel))
      ce
  have cc:aa (0x1000000000000000000000000000000100000001000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      (ab 7 7 11 0x1a71d36ace796a21b794e7a8a10da1f6accc9cf2b59b02b4795144e877dab0999ab85cd3be65a90ba1f11f64c15a3c89d69c948d59bf0fcbce85d470eec16d38f99bf079112d5a1766d4534ce7ae60db1d63f24a4e99a63e687d0bb36372795a70d31d679ce9b9e105a171936dddd0eb79cf9a3e73d992b55f (by decide +kernel))
      cd
  have cb:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fddf2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      cc
      (ab 0 2 0 0x0 (by decide +kernel))
  have ca:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      cg
      cb
  have bz:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2f33c5e6787dcf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 8 11 0x8783a62bf059cf664354c98cc92918f05918b9ecdb9a0ad5cc6655f39efab02118b32e683ad9939efa857c87beafcaea2224a42b4faa197e5a5 (by decide +kernel))
      ca
  have bx:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      ch
      bz
  have bw:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      ci
      bx
  have bv:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787dcf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      cj
      bw
  have bu:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 128
      ck
      bv
  have bt:aa (0x1000000000000000000000000000000100000000000000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      co
      bu
  have bs:aa (0x1000000000000000000000000000000100040000820000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3e5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 7 8 10 0x43e0d3ea864b70c539c51c878629ce4d8df8749069f543262ad610cbeecd9bf0e95ac9b31c1ba818e70db3370c8af8fb90fbf2cd9f61f93a43cf0c9da1ba1ba898899cea3b7e3ea0f93ec3a51382cfcad63a22262be66d1f86423e7455f21943ecd9f634e1d13eaf39ab44d6b06ec32dfbe6579cf (by decide +kernel))
      (ab 7 7 13 0x9b6ad476fc3f2f99ab5ac1ba3d87d5e736c28e4d83be2b1ec40a9c9b6efa661da8646e879cd5ad63ea34f02a66864d52192d43eaf3a191a714713e39d9b03e8ae7d56b6ac5ad0cb9e62a521112526e8a3840c40cef1ab39e64c9b51ced2d60ef0fa0c728e5a82ea6ac6939ea3a724d9ba999aa0b5a8e1aa998fa628998d560dd1 (by decide +kernel))
  have bq:aa (0x1000000000000000000000000000000100040000820000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 7 10 0x16b1a73066fc64db91bf28c4d874e0b39eb59aa51418a9c83e61f5a73066d84327d5f31f537eef89cba2579de1d226df935533 (by decide +kernel))
      bs
  have bp:aa (0x1000000000000000000000000000000100040000820000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 6 10 11 0x1451d22526e83e4c1ba20949ba3a942638748ed02dc6dc7b1bf26d813a22524f9ba999aa09d9833b5d1304604cd98318169c1ecc1ba21293ecb598339cc5 (by decide +kernel))
      bq
  have tt:aa (0x1000000000000000000000000000004100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf67bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 7 12 0xad9473a621f43221943e310f2768e9a8e4da061d143e9990318126633281ab619928b0f87c918a1916b744ed231432949ba1ab3e44324390c93e9498a7da4e1ba3ed3b06fcc70b59334e4d58341baf98a3b561da0f274cc516b0bba23f220d31c7e4dd6ae1f088c1a0efab6d58fb94764c56c2b52728ef9836c40ced56ca3c2ee8b328986d9111da374226768744a14ccd50a113369c2dc69ce7ad651dd3314eb (by decide +kernel))
      (ab 8 7 12 0x7c8e89aa3f218a4060d3ca818d39d615b0ed10e15dab23ee8be6080ba26a90c9f21aa1aa939463a275ba6b58d5875ba63a23ac3add369cfb106a4e2d6759333a628a2225aceb0fb2061368085a911101355130e7ba6103354638818fb08895a89b32f9ad61aa64c3e488be635664c355332221997cd6b27ceb835bf10305a90356d130cca2699889a8e44432674c49dab4a43544a457a26999b609cbe66e8c50fb2069382bd9944d6b1110dd1aa3153306fdf313e6e8c55aceb7455f (by decide +kernel))
  have ts:aa (0x1000000000000000000000000000004100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 7 9 0x1ba8190f16b2222231598e1ab79caf19b20d10326cd549c9d84a4dd3add1 (by decide +kernel))
      tt
  have tr:aa (0x1000000000000000000000000100000100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c5e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 3 7 4 0x76a261da75945 (by decide +kernel))
      (ab 8 8 14 0x24e4eca28336898eb6656b181087b7e1bf44d5f1cf0c135673d135ad450514b5933306638c53ec5acc18136818eb0af44d9966cdd744ed044d9b0898eb27676b7e0fa1a46ace78744ed18acca261ba3f2516451d628dd31d160d6b43c0ed6fd031d139eb5860d6b04d81a4e956cc19da23e3156b40d2707d0dd1e462a6632606928e4d8c0b9ecd98309399b3064d9476fc3a23a2e79836656b1df0b57e4375994cd130744a10f23a273d135acc18794e8942999d6af9aa1d10eb6fc28eccb368982d51360c3a21ba3a2768e88eb3159944c3ad835ace7 (by decide +kernel))
  have tq:aa (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e1f33c5e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 4 7 7 0x222af857a661111da4ccdd18a758878375d13ed3b (by decide +kernel))
      (ab 8 8 13 0xeb51c1011d656851d993759b6fc2527dba6043c75c0a89b363723ea81abe07b3b414766ced26c2be768dd49c1bacd84d8b51033755f44c374eb6fc49c6fd130332dfa050d58e8c0a93902b9e4fa2676b3615f44c49c49c40d1357dd10875d344c44e0566cdb3ed5b0899b92456fd0f102b366fc375d13ed3b1271d34ec665029cf0db13e758136639da9d874474502c626ea4ecd80fa6e9f640a27ced1d121f3a257902c1a6d8f29f9102b33069068779aa444332579b6e8a26118c16c0a050a136c31c664dd27ceb57d33 (by decide +kernel))
  have tp:aa (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c5e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 248
      tr
      tq
  have tn:aa (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      ts
      tp
  have tm:aa (0x1000000000000000000000000000000100040000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      bp
      tn
  have tl:aa (0x1000000000000000000000000000000100000000840000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47bdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      (ab 7 7 13 0x26651c7447d83e27d58140c43e564fb49d5b0db14727c7448ac9f7cc72c6e4df9f5604e88e894727d933ac0445f16fe2b66466472d4511128ee8b2689835674e1f37ec088886a8c9a266d8889473add14cd5f1cb3a213610f0f9136fcd3856488b7e69c69dd13ed3b0ad8fb2263add113b2be3564ecfb56583 (by decide +kernel))
      (ab 7 7 12 0x2762663ca9d9f63720dca2640d5b72c72c665b90d5911815d13ec226a286acdd5643266eba23cadcb7e60c79422628e444eb875d14cc40c44c664ef9363ad9303e4819113a55b0d3b96898eb6fc1f13566e8c5565831d130634e3a2cc98344c77c3bec09d14e46ada73ad337d55f (by decide +kernel))
  have tk:aa (0x1000000000000000000000000000000100000000840000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 7 8 11 0x2665649d83ad471471b728e7593b1ce2763adf56fd4515f0e76fc57d3303ea4db7e4cdab39ea38738ed039c9b47c47c6ace789e4fa8e0c557c315474cceb0ed4edd11f50c19ba39c6d860cdd18a7dab2372356fa8fa8c51f9081ba262ab2c18dc86dbea3ea60dd14cd1307d5813a428a74874583314fb0dc9f5605334ec1ce6284e89f4447942ddf5372306629da0510750a21e5f5605333ada7 (by decide +kernel))
      tl
  have tj:aa (0x1000000000000000000000000000000100001000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf67ddf1fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 8 12 0x7691f06de2b44d5f11f11f23f13936e3ae2b7d51311f3a619b0dbabe1da28d0f1d621e63c5689c0ac09ba07da3e40c898eb74443c2263ad5f21efab026288644fa0621e51c43c758f9857e2b3adbf20b66c3e621ef8ba2818835f343a3a2a38e89f54321aa18a75856be706a1ed59ba43a865cf44d45 (by decide +kernel))
      (ab 7 9 11 0xb51f639643ecda8a37e43ecda660eb8ac24e76911093c0a998c98814dd1932d62b0dd16af99cf51d9b12728ee5a261d106fcfab02818dba2715902851c6da8ae889cbeaf9869cdb04ec564f9d6af83b4a3a261930449b63b43b5476ad130f99da81a8a46287cfa851df321f28ee99118158166d5b (by decide +kernel))
  have ti:aa (0x1000000000000000000000000000000100001000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf67ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 6 7 11 0xf636cfa8df9f527d0322608996adfa1e15f44cfb56c47c44c8f84e5f108fa73069f57cd0f5ac2b605b9123155b44d3902a88909f315ab02a8c54e5f308713ee9a4e09c96a8984d8769f544d0351d9b (by decide +kernel))
      tj
  have th:aa (0x1000000000000000000000000000000100001000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 6 9 0x3ea2b62267d56b0ed26c62a4e3ac9d821f158fa31559 (by decide +kernel))
      ti
  have tg:aa (0x1000000000000000000000000000004100002000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0f99e0f33c9e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 258
      (ab 7 7 10 0x3ac4a488a264edab0b713e13e75876a76445330d30769a6898629d61d11d187c87cc744c75a66a3835443ef996a9c8266759aae98222df87d529222d5a2616b3541463acd54a488ba63be999d21aa444354871110fb2229cbe64cc2666aba60fb4ec9f31527 (by decide +kernel))
      (ab 7 9 13 0x101514404d5075bbe628745150b70fa89f31c3b5d12b45aa8a3be13e34c18e34d472840552843ca8e4da026a824e4384d8871d6a389f77cc582c7c45148a8c57e61f6ac7450f8d58a2874a2adfc1a28a26628a698a29f5375d113311540c9d8514d316a8998e15e1ab44cfc9a63f28ac3e0e91428a8c53ad471e53ea1d24561f49df3 (by decide +kernel))
  have tf:aa (0x1000000000000000000000000000004100002000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0f99e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 6 7 10 0xd556c4fa261da9d9470fb2221de3edd31189aa462949111f54e46fc9f44d2709d051314eb022a314fb21f15ab627618e89874d4522a8189d94534c314eb51d01 (by decide +kernel))
      tg
  have te:aa (0x1000000000000000000000000000004100002000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 267
      (ab 7 7 11 0x24e24edf86a9152053147c4b556c5cc26c6e8c51cf22b26d7340c6fc62840cdd27d1303a48a9f56fcf88d5c0a8996aa383567e55f2228a86e4db13e0fb49d39815330e90e93544a44f98a37227d150ef11540c8153351dd3 (by decide +kernel))
      tf
  have td:aa (0x1000000000000000000000000000004100000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      te
      (ab 6 9 10 0x13b08a8d54edbf05a85aba2514454629d6a391588aa226e53b5cc1297d4c51330b5396899aa1bf3a64a61722b73c8ac2666ac3e93a2a106a062b60ed2030693663b7e72d45133115b56456e7a2a3a27d4c53ad5f (by decide +kernel))
  have tc:aa (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7ddf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      td
      (ab 7 8 13 0x6e8cd8749ce62ad60dd66dbf0acc0a2d662a8e0e91aa45413a13a4389f3ecb598a8159b56c3e6df8b588a8c53edab1138155f102b3640aafa66073cd5a26ac933814356af96b7d5f11a728a16b42ed58d5933814d51bf06aced51485c3b43b4999aa9cc0acd8fa8f99472666aceb69cdd15b0e76ac3ead5ad64cc4e44f9a715b6e60531573 (by decide +kernel))
  have tb:aa (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf47ddf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      th
      tc
  have ta:aa (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d7cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      tk
      tb
  have sz:aa (0x1000000000000000000000000000000100000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      tm
      ta
  have sy:aa (0x1000000000000000000000000000000100000001020000400001800000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67dbcdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 7 10 0x7cd0bb4a026c7944c7596b51c31c75beed581d25649493ee6831c758e989b1d6ad8578eb7ddd16944a50f8e891fa52fbbeadb90c8d2a52744744995297d5cf (by decide +kernel))
      (ab 8 9 14 0x3570b8dc9d1139775e70511cb1d6fb96b51c4e4a38738eb74dcf0eb15b85c43e619cb2d61f72d673c793ad4769413a618514949860510ae618f21d4514758f613a4f91581e50121e3e4695031d7198d29113ec695337455f1d134a9db6e063b563ad6b030d0f09b3adab2053e6afbee1a61ec4ae949863ac0e956cc30fba8e3d8749452dcaf13a0f27440f2d5a8a1a61a6638699862be99ab64d8744949a60a29293ec7b2bc64c9d27db713b1d67d469494a0209d3ac5153b9148649d8e99d67955b73d9b (by decide +kernel))
  have sx:aa (0x1000000000000000000000000000000100000001020000400001800000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 8 7 13 0x4ec7b306274565228eb4a421e3ac871111d22b8768eb1ec1443d93ea2856427e193747d86983a89f13a8198621e20269a76081929284dd13a75840c751d618e1f9416ba9ab43c3a4c19d64383a93e1471b93eadb89f34c758948f29f53cea3a063da26fb90c8898eb276e883d87513e0ea1d20f6819b91e5137742263d8eb0e90799153b7d5331e739e4046e4758e99ab0eb73e0d0739291e5dd0814d59e718443c949f908792982de71e4e7a261ce7e4e7851a1e9d8309d6fa9d213a0eb745a510f1d6fa9cf60d6b (by decide +kernel))
      sy
  have sw:aa (0x1000000000000000000000000000000100000001020000400001800000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3edf6f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 7 8 11 0x2766ac1d46ac7b1d34ed331e539e1da41689b560551ed335ac5aceb81474c3e6ac8f28f295ed58f38af35636e2454ae3cb57029d276a8a0f21ab1e5e501ec9d9aa74c0aba81ee0b0ed1b6818794af226d590ca1f0d582d3307460b1d1432f39cf44d6b2451461d31d182caf4cd3b1753ada506392c95e252699b606aa266da662ea03d9ab05a1b43289ad64167e4998ba93315e43d6b1751d35147e49d9153b1331da44413a5d4e7ad64ccef3adf5 (by decide +kernel))
      (ab 6 8 15 0x1b70ee89d8cc945ab51c898eb1131d6b583ad45175087df930c9d8eb515b704b30b9d356cc32d63a69d8769753a675beadf8b5836e1f34e4af83442ed5bea8663315b87c7593b1e7252b58e8929432e79d36fda5 (by decide +kernel))
  have sv:aa (0x1000000000000000000000000000000100000001020000400001800000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 8 15 0xe99e50735f9515f340a40a40a6986394509f0fca05734fa89f6fcd344c0808866293b4d31dd40d457dcaf07693e75b56a3837ef29a53ea24543ed295ef9922876bca3cad28fcbead5831c7d4514fb0308798c5132bc3ca5791334dab10f9f52bd330ac8db13e3b4d313a75c0ad39059591a60c207b03dc62d3c0a5087d518b4a3c89f1331d64e918a8a74b6e1d64523a718a8a12943275b4a1d640a4a422545914275a7795cf (by decide +kernel))
      sw
  have su:aa (0x1000000000000000000000000000000100000001020000400001800000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 7 10 0x274f921f73413b02aea1ab7dce788646dd7539e898769331331cf43cfcaea9d8768ef3ada77d436f0d85bc1685ce784f8fa9d1432db90fb563570b8e89f573cd508c50c9f56ac7dcfab9e898eb4a5a5 (by decide +kernel))
      sv
  have ss:aa (0x1000000000000000000000000000000100000001020000400001800000000000004000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 128
      (ab 7 7 14 0x1bf10fc0acd9830d31f95d4c1ba26a823151cc334d290a38c772ce9863b6e1da1a6a3ba20e99a618e43c74cd383475a8e1b7834ed6fc16edb876b7e35604fb7e69be621e3ac7ccd381413e69bf273d473a6cda8ae6896466cd59a73b50306dcd3cb26aa663ce23326715c2e638639d61d134ebaa1e13928a5b84e4d551cd3866ce98e98fcb3660d47915291a74cc336a284da7227c6e51f8eb69ced34df507457509cba285d8331da5 (by decide +kernel))
      (ab 7 7 16 0x66c7761f075918a1f44dab39ea380d230d0f8eb8144d8814a39da3d89f66c0c21e4c327628e326768f627dbf6dc7d5832310eead61a676b723061472746e4610f322bea37240b189029830690f322bea77b4e6a851c6fcd589db4e1ab34f02902b9ecd81e42b702b3718b6e76b7240a7d4ad8619d688a8a16b69c06aa1e36e69c619a702843c30cd3815e58c59b2317d529 (by decide +kernel))
  have sr:aa (0x1000000000000000000000000000000100000001020000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 86
      ss
      (ab 7 9 13 0x99a17051cd366c34dbf834fa91f8d2c2ee9879d0bba60dfb260618f6698c76ad4766c814fa91503dc0b19b6f158fab06509aa0965334e496499ab60b728edb818ea2c1a80b9a6a874d0134e1cd3f2c983f2a2b9a27db739ecd93a2d4e9 (by decide +kernel))
  have sq:aa (0x1000000000000000000000000000000100000001020000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      su
      sr
  have sp:aa (0x1000000000000000000000000000000100000001020000400001800000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      sx
      sq
  have so:aa (0x1000000000000000000000000000000100000001020000480001020000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf6f9df0fb3c5e6f87ccf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      (ab 6 10 11 0x77caf8790d27485a89d51407b3b6310e927415e40c2b4d31d6768878af1d63ce81448a57c3e698578d31d6afad6a2bca3ca1423e474c0aba875b4a3ca5d4af8964e92665acb70b73ac0e91f257caf1d6a289d915f5 (by decide +kernel))
      (ab 7 9 14 0x6a9f54e5d15d45d4a2abe0c75d42027c83f30698e3adb751485df56fc1f342f0cb7ed282d61d24fc0a6947e5456dc5143a269c0a1e58a434cfc8ee88088973629515ab07696a694fa84f8b5219914d29f54a42193a287cd30e8901734c78a5457cc09f2195164534a40a452a28d59337d4d2a72fbc2edf80f913e3ad453a4b713a13331c28a5ba1e5a89c83f287934c3e08977442e82d0f913349f927dab514fa86ad45102a1f51539794d377d9b (by decide +kernel))
  have sn:aa (0x1000000000000000000000000000000100000001020000480001020000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf4f9df0fb3c5e6f87ccf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 6 7 0x735df34e1ab7dcd3bea2663ac5acefb56d2831c759f70c716aefba20ed13b029f569d75 (by decide +kernel))
      so
  have sm:aa (0x1000000000000000000000000000000100000001020000480001020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf4f9df0fb3c5e6f87ccf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      sn
      (ab 7 9 15 0x45637e13eefc1a13e4d9aa0d286aaea60cc743c6e4d32b44a4e58a2831d45835bf0df82230682d51185dbf51411528a28a4549f34cad13a3065abbee688c529106a052b42b53910f1d637e69c3ea2bcacd8949397d419b4a4ad0df9e787cfa919a1743e8a4af9df66cb56e422a37e7e5756e4fa8514ad0df9a64e9150df96e1bf2b5229a70f86a8d37d5e569ce9 (by decide +kernel))
  have sl:aa (0x1000000000000000000000000000000100000001020000480001020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67d3cdf4f9df0fb3c5e6f87ccf8799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 7 13 0xe91a6cd98309c8355393e27d479306ba92904389f3a5455ac3ce27d6b69c33621940c75b6ea28db8e69e53ea695e74a44cc1f24a5b70f9252f3ad63ada757c0d36dd9b0eb69c66c40a08a15dab66c2d494b06e68758284d5146f399b10cbca0873a5450a15d4c1b56b5a1e2ea31c0b593b69d75374a307d0c26989d27ddf (by decide +kernel))
      sm
  have sk:aa (0x1000000000000000000000000000000100000001020000480001020000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf8799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 5 8 11 0x1f534a34a60e45106b7e7d44526e813e69915834fa9aa2d59b73466c5d4c1ad6629a7 (by decide +kernel))
      sl
  have sj:aa (0x1000000000000000000000000000000100000001020000480001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf8799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      sk
      (ab 8 10 15 0xba8b59bf336a2bba37e42ecdbca0fca59515b739e37f0bbea0e7ad66fc18adb82bdab37e1421e42843c9cf34e051b75ade566d4543c7583553b1293ac1d643e0b3f273c72c7587d5ab22a8788a60d0e91a63adf922adf8d59f91df454454eb0b73ea40a7d4fc8fc9f54a4ad22a25262a1ecdc5635673d831f90eb7440c727e3f3f273df55d418e315ab2ea2525186a9159291aafb8df915bee355750c1bef0ba0637e37e57a661452b44e4a29293745d4c53ac514948a320628a4a4eb73da526d01 (by decide +kernel))
  have si:aa (0x1000000000000000000000000000000100000001020000480001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 8 8 13 0x2665ac1aabab7e0815df31c75ba23a694b0621f3bef9840af293a13956c306f99296944e9ba15b13f0290293a62b6e3e240a99c2ecd8e68dcba63723cae89f579c79422ae68b52450dd3ad297cc22b1b99145abf2a28a2915794fac2edf8db827274cf8b9adbba23f2dfaeac987ccc19ba22942edf8748c5815e510c9d137436c9db721ba432744dc98a3724e9d648afaaead3837462b4a34a69ce99831f96fe451d32293a6df9830ad8eb74c81485dd30e9a17915f54a59b735cf (by decide +kernel))
      sj
  have sh:aa (0x1000000000000000000000000000000100000001020080400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fbbc7e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      (ab 7 7 12 0x39e34e73cd31d639d0110134a043e0b1bf7e4e92bc1aa748dd3adb756c774e685ae197d40a33b49f0698c543d6b814354864c51bad2866d930b58eb374d2b6e73dbf0758d3514794e69f53145a8dc9f5695e70808b587791166c404d33ea5687cddd34a7d4759ba73dbf69d291a519b73d83 (by decide +kernel))
      (ab 7 8 11 0x1aa0ed3066a85a8e7b06949ba07c8ed3ee0b21973c105c0adb83ba6d8568fa8f276a730b9d2cd834cad19b0f2b370b856ad642e5a9d20ed6fcb58b590b9dacd9ba2d662936a286a8dd15a0e91ba452e7a8a0ea60d292dc66cc18189835ac3ba834faad660cb7314eb (by decide +kernel))
  have sg:aa (0x1000000000000000000000000000000100000001020080400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fbbc5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 153
      (ab 7 6 11 0x639a72313ea948814c70d28cdc0b189f54a5390c73360c726db70af087e453ea416d295ed38d28d293edba2640a274948cd8c54e427da73acdd0c722a1b969d75039cc520b3744d9aa3ac094c567460b79c3cf158629d6d398ed28374629ce0ef18a7582d664e2b26c5d4629d6f398e22625275b4e19331e177d501 (by decide +kernel))
      sh
  have sf:aa (0x1000000000000000000000000000000100000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fbbc5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      sg
      (ab 4 6 6 0x1013a68a8694ba9ba1a53eab598a73d83 (by decide +kernel))
  have se:aa (0x1000000000000000000000000000000100000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6f87ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      si
      sf
  have sd:aa (0x1000000000000000000000000000000100000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      sp
      se
  have sc:aa (0x1000000000000000000000000000000100000000060000440001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      (ab 7 9 12 0x1f70e9031d639c2be51c40c62831e1d44c758769ced3bcadc90f843ad3a264f84f89b4e5f51e53eae883551320618a758186a3a2648a9d8a39d6dc9f90af8d590f0d313680a8e4ec28e569d62224ec1aa808c551d134e5d17342b434c6093e3ea4047955b3f23721867484db567e51310f06989b86ced09f13673a7643a3a427c4d9da75a8e445bf (by decide +kernel))
      (ab 8 8 15 0x3156b1f50768b543c43c3a4609d6dbab689abe09cc36818eb1f709b27cfc8fca1e3f273c87bea21e7e426c7349f7d4eb4046e4372ee8f889c98a69cfcbeab5815adc8b518ae89f973469c2b4628b51d6e687e5a71f52b462ad6af8f283728788098e15a274eb73439de58a43ac374404d309b39c75b570e86ae1d7d43ea808d39d2fcb7e1f54321cd0c29c8eb27cfbc3ae7a2621e3ac4e4878eb74440462bf23f23e2db8878eb3f221e3adf574c3ac864e9bf2e7ad621d07493a75bea20213a748eb7e5bf3bd47 (by decide +kernel))
  have sb:aa (0x1000000000000000000000000000000100000000060000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      sc
      (ab 6 9 9 0x8fab63bda73f211f2663153901aa3e8c54e4eb51c0ef51c629d69dba22be1d69981d689ba2a38628af851dd126cd5057cc5745f540559 (by decide +kernel))
  have sa:aa (0x1000000000000000000000000000000100000000060000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf5f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 7 16 0x69c47c23e3ee73d4707d3acdd1cf3151307d51f1366a80eb39e8fc3a9c90c828ef99e70898eb815b78cc57c44c7593b05b89f44c4da66efc1673c4328ad477dc3ee82c77a2628e4dc3663b4a6e84cc7598e1e731d5f1331d63568fb4e11357c26c8993b034cc33eaad93b7dc75a3edb8a393973cc5565d1 (by decide +kernel))
      sb
  have rz:aa (0x1000000000000000000000000000000100000000020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf5f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      sa
      (ab 7 8 14 0x44c7589b1de266e7880abe6e83acd5875c2eaf8fb91309b1ce44c75a8ee798a1820fa1ce4d9aa0dfc2e79c5adf543c3e7069f5356578eb1361d15acfbabe23e1e72d5130c726c31ceb08094779c57c3cee8a72fb88f8ef69caf4cc2bc31c57a6613e2bf0b9d13acadb9e6e8778998c757c69c4cdb7094beed5840c75bef0ba3e2174a44cc75ba256dcf31583 (by decide +kernel))
  have ry:aa (0x1000000000000000000000000000000100000000020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      sd
      rz
  have rx:aa (0x1000000000000000000000000000000100040002000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      (ab 7 7 12 0x18e3acad18adba3e332354ef9cd1df31475a1e1993e685c7595a3a2252e6885c9b07d95a75bbe638508793155f089abe37e74c7cdd12527d8cd8fa86387cbe6e886ac2e1e751c3eaefa72ccabe818639cd06a9cd1cd28db742ee984e5d137e735e71390dfc1689bbe8789c8aca1935443c136af94777d991cd4a42be6a9291e4eb37424e39a949f63a24a40f306a0641a314664e8a192b4eb57c24ecc9df0ac929835cd0cca192b4eb43dcf (by decide +kernel))
      (ab 6 9 9 0x3ec6dce7a1743c336a38f8aea85c7c5cf40c206fb8f3c36139355f149c73409b47d397c4eb1bf39a73c1f66283a6db9cf734dd47d59 (by decide +kernel))
  have rv:aa (0x1000000000000000000000000000000100040002000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 5 5 7 0x8343366e8c519b18ae7ba27d877ce9b9a3a2b581d6779aa31dbf1df332564835cd73d0f (by decide +kernel))
      rx
  have ru:aa (0x1000000000000000000000000000000100000002000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      rv
      (ab 7 8 12 0x85c1f10c586df57457506ddf15d44e451df15641d6b588fa721031d6e89597c5f56647d415f31c2be26ced3743b4af98a1031d66ea8eefb02cd88a843efabf21017cd5920522b43efaa522b23ea94b9ecd8d3aea2d6252c09111811d30ed18a4fa4ecd834c88a263ac7d43149f40c41664ce7a263ac5650366d47040ae9886506ad705b6e206f38565f541ae7a261da5ac9489495922251dd33ad0f665cd (by decide +kernel))
  have rt:aa (0x1000000000000000000000000000004100002001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787dcf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      (ab 6 9 11 0x2b41e4628578c71d63ba3150302ac1673c62b4a7d5028448c540a4db324f85089b1f50618144da8a1a610e3087931539 (by decide +kernel))
      (ab 8 10 13 0x3caf983e43e4b70ed35488a728ae050e89f24a488c521de09b3b5391f548aacc2e1f213aac9111999161f0e99e50f29a687df3034cad13ef9c0a2057cd997dc089664949112b45144da720ad5146aba70babe1f37e4456df9df1df8c60b1df1f36fc7cc56ba626c6fcefbcb1481291daa2c52df8ef85c07593ed5b7e77c094a292d5136fc27c889d6f9843c69bee85c2b44e8c53add3814062a269cc0a112665f10f984e8c53ae051291df0bba70fa8e3e21f54a43ea0891db18a8a698fa8c53ad39815cf (by decide +kernel))
  have rs:aa (0x1000000000000000000000000000004100002001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 128
      (ab 7 8 12 0xc534d331453ac1d702a261450f90f262a1e0ef11577cc74cc9b034df387c34c5087928a22a1152b41e4d518a8998f0d90284f98a1aa8ac5605ba263acad18a1451e49492ca296fc9f0df98618a7693719a3edb8898f8a0622a758dd1150b5a261de519aa3150f04a49ca26b584e48fc664d86aa2a16b8142749493e6287cddf02762b43e2730bb260eb5ac4dc66df918a1b46609d0f24f939915cf514d310f42e0d35142b44a4c53adcf74d47 (by decide +kernel))
      rt
  have rr:aa (0x1000000000000000000000000000000100002001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      rs
      (ab 8 9 15 0x7d415f1ed2728e0b50f2af90e16a3ac4a4889a64f8af98f0287d59969423e0ad6dc79774c51b748a23e1132b463abe11357c0d31e42aa268f93b27c664998d391447caf94713e75c0a3e685df50ed37e66473df512946209395e28c63a261f675b3302b4a6e80d54e442e8a95aeea053a40af1452dcb5a1eeea053143ba34c77469a723564f84f9f56fc86514ad6a29a503cc620f98354af95e2be51c7790d0fad7189a610f8f29383cabe99c0a6ebca0e7b4a6e834ae8a72102abe50ab26a81f322676849c63abe9987687cd030ed44c8951c7cdcf694dd665f1 (by decide +kernel))
  have rq:aa (0x1000000000000000000000000000000100000001000080400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3edf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 201
      (ab 8 8 13 0x5ac1d2315e579c90e171f974c101354e89cf076a8a37e2d4d585d3921b35673d0b86aa02ac84e4dd665f17d43ac3ad991bf1293ad4717507d13687d4517518a75a7274c15a3324f83b46da721994e56b1366389c9d6a283caee9f53e4456ee88f9f118ae89f50c53ad395d5b71b71b925251dd31131361d147d39118b7237237222626cf96fd470f974d450f384db7e74d454a4d304168f9b979c3eaba8dc9f9455b78ac3ce22a47df96dc36f19915266252dfc2e4d98e27213aba84398a454eb405cd (by decide +kernel))
      (ab 7 8 14 0x2451cf7d41ab15915a0d6fc44c8160d3e4fa9ba39a272fa98a2263ac6fe0d199051933206664dd745f169474c41a0dd835a582dbf048b06a316960b1cb87d3320d21f062c8adb8759bafaad60d540c759010b5a064cc7586aa02e88f2a171e75ac85c80a6674df57c431447d3928e22b1aa0a38ed2bd390ed2b54518a8184a47c8eb51462ad6db9d3085ce5c6239642edf9f31cb74e0d40c6dd3309987c95a3162b3ad01735ab (by decide +kernel))
  have rp:aa (0x1000000000000000000000000000000100000001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3edf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      rq
      (ab 7 9 15 0x5ac4553b2b45ac4f98adb86e8c537ed2839e74d454ec28a4043b48883e4ed31d3b735bf1dd0e995a315f5034d391d61a6808c50d518afc81aa80b7f148f8b9ea28889f5127c52e88f906fcd33ea3ad451189f54e4d540427cc50eb7e575115bce1d705902ba62ea23174e0541a118ba7029f58adb7665cd06e83ac2d4e7a726e880913355d17c41011d6101744a3355f174da55ad0f (by decide +kernel))
  have ro:aa (0x1000000000000000000000000000000100000001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      rr
      rp
  have rn:aa (0x1000000000000000000000000000000100000000000080400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      (ab 6 7 11 0x69c56447d6b28e2b251c8ac7c8eb28eb5bbe0db28ef98fa851d1f7356b86c86d110fbb266dc9c83ad6b1932d68990d9f32261391d66da0b43ab5a06a39117c5d1 (by decide +kernel))
      (ab 8 9 15 0x1b92b226537427c7c50321b7343bf0c8eb1597c56b69c16b736196fc6dca39bf1b71476fc9f027e0b34c82c4f9d6d383ee51cc337e568c10c71ab37e618df9824f834c4570e8f24570587de1d22660a1f0dfa8e7595ad3be2dc828469837e56c3a818eb0e6874b6e4f90e86fc734df9a63ad1f20b40c794e4c386c6ac1059cf40c758ef4e6677c56b7d439adc8e6beafca8a06aa72f88938314793ac89b9a0dba06436939131d6e6a8e0d57c55911f062c36fa849c3151340c49d1f1d6e68564dd159159226809aaf8ad6445d1 (by decide +kernel))
  have rm:aa (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf7fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      rn
      (ab 7 10 13 0x4ec15a4f9d6e894564c4449d8eb111514acba66dc744745b749c4ece68fa94539a34a7d43b488b9a9db7e3a26943a2f8bea08f91149c4526a8c54ec75ba23ea6e46dcdf84365b8eb40462c52e89f9515cd5ac3ea735bf276047e058ac37e8f91186dcd06aa4e3acdb8898349d6d2be27e56b6650f (by decide +kernel))
  have rl:aa (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      ro
      rm
  have rk:aa (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4fbdf0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      ru
      rl
  have rj:aa (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      ry
      rk
  have ri:aa (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0fb3c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      sz
      rj
  have rh:aa (0x1000000000000000000000000000000100000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      bt
      ri
  have rg:aa (0x1000000000000000000000000000004000001000800000c00001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 252
      (ab 7 8 12 0xa39bf0eb28e3723ec4a4a39d615a1b63ad474cd5f6ac57c2bed59f611557c9145a98751d0372c444d58f98eb326a3840b0fbbe7d53366c1d666cfa9cb6ac51c3ec6490f9a6df8878d31467d5ab7cc72c4a50f74c3151115f0ed112314f9a1e1f5455bf28e81ad63967d4df9d328e26651d754ec49c3ec75b4a1a743c432df9f557d0319b0db16e75a224ed83 (by decide +kernel))
      (ab 7 8 11 0x759931270f991518a699f60629d67cd6b0d572c28ef99cf66d136ac0fb1a613e62ad603d89f18b19ad6afb562d61b6e59ab51d030cda263ac8c47cda539e314fb0d51cf324864db0fa9bf1d6af93e8191160c336f99bf1bf094894a26af828d5f315cb79c72c57db98141daf99bf057dab3a664b96f8872cc97d581 (by decide +kernel))
  have rf:aa (0x1000000000000000000000000000004000001000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      rg
      (ab 7 9 13 0x1116fc74c445bf0e58fa1f534e8795ad5ad6356a38879059cf0df93e2d4f8abe8191160c3367d59319b1b772d13089b7e7d58347c39e60d0f4ec456f39d313322619251ceb2330325f940a518eb8ac7e61f5adbf08ad1383479e3143ecd857c8fc1a115a26afc0a3a61029922d5bf28f1588ad5f30e8fbf2e59199d37d581 (by decide +kernel))
  have re:aa (0x1000000000000000000000000000004000000001800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d7fdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 7 7 10 0x514948698ba98e3ad0112928a25251453cd5405ab57c5146ac5151f28e28edfc3e252a78a2813b8cc9b2e68f9aac3834c7594f57c3553b14f2e6a38206a793b35587405f904ed750a791f14740dd13eaafbce1451d129e49d2957c28ebabf210353c75b0ee986a9f5127081ba27d54f0a290e3a27d54f3ad5f6acc5 (by decide +kernel))
      (ab 7 7 12 0x14f6fce78df8df8a29151f943e3cb189aa14774487d0bbea62a9e3f315851d150a3ba2629d680abed588a82e64cd016ac30e40a99a02e99aa0a33eae9836cfa8eb4a5ab31436c53c36d3335436cac98ae893b0809aa3a22e674df53156b0b593b16b2767485ac87c3266388091f2dc2025b9d715ae674a8a2023ac3a53b455f96fdb7 (by decide +kernel))
  have rd:aa (0x1000000000000000000000000000004000000001800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d7ddf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 7 12 0xf2b561aa455d38c428e4d94f1293ac04ea0322bcedc98aaf8e9b9e43e06a8c57d415c61c8713f0f8629d6d58778d30a349c3548a9d6dfa9e1de4ccc38df8314eb51c6ac99b0ea787590bb0e2064ec9996ee9a02fc88c60529e22a51444c79cd598740a1e49b29e6aa0243e22aa78e99470d553c29e6ab0e80bf21e7356af849dd315b61c6ac4ed8753df9315cb (by decide +kernel))
      re
  have rc:aa (0x1000000000000000000000000000004000000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d7ddf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      rd
      (ab 6 8 9 0xe9889b3629e2665cceb226afa020949b656453c898eb7442526d9591132b21f275ba262abe4edb70aca5222618a75864cdb1933ad4f74428e53d017e5cb (by decide +kernel))
  have rb:aa (0x1000000000000000000000000000004000000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3ddf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 6 8 12 0xc94a44a4a31452520d54048ac56b989489d851a026a86a929375d37e5bf06a8db604b993b08997326612940c252a7ae64ccdb57c2b46e88a98e2e61bf40c99851ba6779aa14229e3c98ab585ccd518a9db6e60dd1 (by decide +kernel))
      rc
  have ra:aa (0x1000000000000000000000000000004000000000800000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      rf
      rb
  have qz:aa (0x1000000000000000000000000000004008000001020000400001000000000004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 6 9 0x2ba3e08fbf2a29293a2e98ad8dd1f62be898e79de1ba73d0f21f07d0a27d5291f95143e4d5ba28f8e89454ec9f (by decide +kernel))
      (ab 8 10 14 0x13e8788880eb3bdd318727df951403e87943ca7ad62023ad5f4a457d456adb901e43e8ae226af94f1de47c88a52e5888873d6b2be4a4a2b56fa85143e494aeaaf9a5744136ad83acc707790e94a661ba26caf9cf09d27c4a444c7e5031d6a29d23bc88a8e16e15e4ec7584489d30c570e79d18fc31c31c75b2673e1b0c70fb41a57851c793ae331f90af2333be618eb57e2b1ec7443a54526c1543089d93a4fa3e1d6372ad888bba1422b23c9d10748aa1e52907491131c75a8ad59f153d9b (by decide +kernel))
  have qy:aa (0x1000000000000000000000000000004008000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf8799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      (ab 7 9 12 0x1d2cd853ce91f543e8ad18a3ed58e8aea3e229e057a1f3a4db47c404a7853cdf95a4628cd1593e8fa0637e25247d9b3ec456a79d6fca8a2526fc1aae8be2d28d586ada54a42527483564fc5687d1f07d8eb57c44c9d90f23e2527596e73d457e583 (by decide +kernel))
      (ab 8 9 13 0x13b47c37e1d61471a49b13e1e59b3068fb564a47c41293ec8895a14757c43c7599347c66c759f519b3566fc6fceb32715a9e64bf2a2827d2911f0ad43c0ad7e4af3243727e4ad1f13f260c9d2dc32479cc1918c0a7c48adf93ecc70569837e4eb5141931b98ccdb0c740d4f1f13ea85cfc9331f92663c94f26c0ee4625d5159f52dd4f1f927c31c698fc8f24da3e6a8cd8e9bea60c948354c1bf2a2b9e0ad14f0a347c28c9b355f909496e18e56860c2863343e26d1f355d169501 (by decide +kernel))
  have qx:aa (0x1000000000000000000000000000004008000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 6 6 13 0x1aa22a1d2baa5228a37e74c1113a5e73a63ad295d48a8a2be2c9885dd33e22054a59b306e78326df98340448adf9f1514252444e90d51d322b6fce928e44593455f906fdf95143246ea52745a5 (by decide +kernel))
      qy
  have qw:aa (0x1000000000000000000000000000004008000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      qz
      qx
  have qv:aa (0x1000000000000000000000000000004000000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f6fd3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 7 8 12 0x94abe28a53d9b0efb361f96fd1112928ad5a8e34a252cd84459b51c252d2b0e77842f22ba60c551c2dc60c6395a3ce62abecd8a39bf61c4a479d0b874cad7e54507d14f79d0b8a7831c3c8d379d0ba3e4d9aa09f063aea5148717528a3acb779d0b98ad5879dab08f9aa09b35475a8e1aa28e568c531c1366a8c18793158707789b0573158728df969501 (by decide +kernel))
      (ab 8 8 15 0x43ee9b4a080bf261d6b0e8869ba680abe027cd56fce8a02a3b561de2668981a623efcc56a2818a7e56b8acc7404326695bf1bf2668884cc9485ac8713e8aa2634a8084048713e62b56a78a78eb06ad4f7e4e7a261117e4e79de18a73c3ac7e4d30e923e26c34d452dc23efc828a4560b47c759a553cc739e0d321c21ca28a798e308638698c71cf3ac8716e3c98ad5a02a3b363ce61c12918aa7a1e51c66ca3a262d60c52de0b030ea29a60db2b41f2568f6638698c521c6fc9b1461d15146290f9aa7d4b753c3749f7e5016ad83 (by decide +kernel))
  have qu:aa (0x1000000000000000000000000000004000000001020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      qw
      qv
  have qt:aa (0x1000000000000000000000000000004000000000020000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      qu
      (ab 8 9 16 0x19b14f2be09f47c66c75a8e3560ae1ec4fa3e18e3accda8e62a8adb823e1d6a3b0e10fbe218a75b26dba8a778af862862b2673d450878fb2263acad043c21d8fca79b6638d31f656a8a3ad9308786a8eb2dd390b5b5628a7d8ac9a63adb70d32261a618ed5a9e14f6aceb64cc57441de53d937e5010dd0d553c314eb0d50a1314142a38638eb47cdd1e718e13628c74cb737413379cc39ab2843e8c39ab26cd51f31f37dc3e68f95f29e5093b31583565a5 (by decide +kernel))
  have qs:aa (0x1000000000000000000000000000004000000001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d7cdf6fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 12 11 0x61cf38a29296dc2064ce1720542e36e8f93653c45414f21c55355df6ae310dba8a30e79c0f64fb6e9484f847db73be0f30b936115564fa87953dab31422a778c508a8c53bc45519a3edb8a28dfa2a3ce6ac26d8727ddf028ddf51c8ad0d8a289b85d8774c23e698d58e9b0ea28568d545428cc553df91ab0a3c8ae987e5754a424534df95141d64edd335606993e648a28f26adb7315cf (by decide +kernel))
      (ab 7 9 14 0x4ecfb6dc36e85c9d9f6df828a3edd3087bf2dfb6ee78df8a2844cad09f31423e3a647d0da9e6a83ac3549b10e27dab315d11d17c5750dfbf28a84554f115131a1b53c8f9aa314949a622a314eb7d5b757c74c7d4fcb7217528a4ecd36fc1cb0ad74cd35141f256a2a13622b77c53c3eb15a3177c56426dcb85dd308f19327c82d0f8fac2e4da3e699aa45613e0a7c3e4389f16eacba209f10e69b967d4c56ad87 (by decide +kernel))
  have qr:aa (0x1000000000000000000000000000004000000001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 210
      (ab 7 8 16 0x1ba35462a064cc06e95e1e462a064cc75abe0fb8cc62a9eb5b560f8a064cc758818eb081c6685c75abe3ed6b6dc8f5876fc3143144d9aa18a355f93e2cd8878fb1032661aa878639f6fcb962b215a314c3bf210f43ee89aa4a475ba621e06aba272d0f74c374628ef9cf74c3bed586a8c56dc8f61739ea7b3661ca3 (by decide +kernel))
      qs
  have qq:aa (0x1000000000000000000000000000004000000001000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 9 9 0x29e61df922939e0fb45473cc3a8afcb6e3ce7c45d43ec87894a9e518568c510da1f27653cc528d877e5a5 (by decide +kernel))
      qr
  have qp:aa (0x1000000000000000000000000000004000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4fbdf0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      qq
      (ab 7 10 11 0x73caf81d6d5abe62ab211895a1d662a721f6db9cf514081a263ad5f515931f90eb31427269a8ac383ac86c75ba221b31c75a8aaf86a8565d1314e79f961d4f0dd0f8b0ea78568dd18a75837462a263ac43c4cc8cd1f1d351dab26c77d871e73e661d83565a5 (by decide +kernel))
  have qo:aa (0x1000000000000000000000000000004000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      qt
      qp
  have qn:aa (0x1000000000000000000000000000004000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      ra
      qo
  have qm:aa (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      qn
      (ab 7 8 11 0x32618a36e898c39130d3a261a6e99ab266c0bbe40a3f23a66ae1745479c999d33266acc509986283ecc772d937440d518a99b56d3aeaa7abe2be16b2be89ba25141d137ee9a1e39d3b0c09d616e3b4515bf28e1d36e55f44c57c0949ba315d157ceb4cc9dbbe04eda71a728cd5252e982766ac324a5bf15f3a61ab10374c3541ec4a46393e62a66afbbedc861c1b681abe1da36d0f0c118a182314db3ed392523260db40d5f39dd153da5 (by decide +kernel))
  have ql:aa (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 224
      rh
      qm
  have qk:aa (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 200
      cy
      ql
  have qj:aa (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      jq
      qk
  have qi:aa (0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      ml
      qj
  exact qi
theorem checked:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H2:=by
  intro w c0 c348 support c154 c194 c134 c214 c144 c182 c166
  change pt w
  by_contra avoid
  apply py w avoid
  constructor
  · intro x hx bit
    have pv:∀ i:Fin 349,(0x1000000000000000000000000000000000000000000000400001000000000000000000000000000000000001:ℕ).testBit i.val=true->
        i.val=0\/i.val=348\/i.val=144\/i.val=166:=by decide +kernel
    rcases pv ⟨x,hx⟩ (by simpa [ai,Bit] using bit) with eq | eq | eq | eq
    · simpa [show x=0 from eq] using c0
    · simpa [show x=348 from eq] using c348
    · simpa [show x=144 from eq] using c144
    · simpa [show x=166 from eq] using c166
  · intro x hx bit
    have pv:∀ i:Fin 349,(0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val=true->
        i.val=154\/i.val=194\/i.val=134\/i.val=214\/
        i.val=182\/
        (0 < i.val/\i.val < 348/\(52286:ℕ).testBit (i.val%19)=false):=by
      decide +kernel
    rcases pv ⟨x,hx⟩ (by simpa [ai,Bit] using bit) with eq | eq | eq | eq | eq | ⟨pos,lt,off⟩
    · simpa [show x=154 from eq] using c154
    · simpa [show x=194 from eq] using c194
    · simpa [show x=134 from eq] using c134
    · simpa [show x=214 from eq] using c214
    · simpa [show x=182 from eq] using c182
    · cases h:w x with
      | false=>rfl
      | true=>exact Bool.noConfusion ((support x pos lt h).symm.trans off)
end OMA.Green14Board52286CaseH2
theorem ay:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H2:=OMA.Green14Board52286CaseH2.checked
end OMACombCase2
namespace OMACombCase3
namespace OMA.Green14Board52286CaseH3
open OMACombCase2.OMA.Green14Board52286CaseH2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem py:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
  have pq:aa (0x1000000000000000000000000000400000000000040110000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 5 9 0x3be73d5f30e39a8790e93b74c1476644edb77342768788795f1ab61d4770451c9d95f15b28e86d8774d130d38a38c56adcd53c39c8882bc61c9f21ee0887b9ad38e68ed6dc21d704ed0ed0ed27dcd6ad37 (by decide +kernel))
      (ab 8 6 14 0x2662294e4d28c3a4e2e63824458769d5b1131ab30e74cdb864c6958760449d7320674d3956c09b3e47449f1b639d731cd356695d34cd5f1a50ccb9a20543cdfb82b98d287595b3a6d399357c39adb8dbb5634e444d5ba61156ad0eb82c3a8e00f974d5f6dd8118734e88ab60e9abe22ac38c3879315cd6ad4f0db987326758df84fb269981d6b9b7e1b743632661c1e5b727d0369c186315b70c369d1156c18a888758ef95e0c136c63b7e40a206a78af2264f9da0e09dac99ced5a6e3266953b (by decide +kernel))
  have pp:aa (0x1000000000000000000000000000400000000000040010000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 8 8 14 0xd583e55b69c9d81d3815ab3e4c183bf059e769cc757c39a1d664c9f0db0e6b6e81b4eaf864c818eb69c0b73b5456adbf51c6ac0b72be1827d4c3ad6d59daa281b75ad5b57ca3b3216e27c8a86d87360b40d4769c28ecc882d0dbce27701b4ec1a1e28a2d60f3a1b36c4f93b34c8a8c51131134369c91127627639c7c89f49c1d4c5875871391ab49c3b50dab6c1b4e3ce18e18e44cb53eea38769031d624313e74d05b5624ef99e74e40a143e2aa0b7350f69c3ea27227e1f3b5b76651f (by decide +kernel))
      (ab 6 8 11 0xdb91130602d68fb32f386190351dab19319330c4ed6b6dc11f2064461d86c6ddf10c9a263ac1113e2db9ab8750351da714760d5f087d476ac6ac226d5be2a284ec8991f5141031f24461d44cf887c51386d4769d87 (by decide +kernel))
  have po:aa (0x1000000000000000000000000000400000000000040010000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 7 10 13 0xd3a061935ac9da1e2763ac69cd59cd30e81a8e10351c61cc99b730c7349f44430e0e76ac226d593ec98df80c127d938c5a743c0630db1d6279422bda71a72d661cc993edb83564f8d5936df82ddab436462d396b43d393b428e6dc9c89f3b4284af93b0a12764f98a88ae61f13b421ee6a22093a1e34e27db70c54e4ed5cd83 (by decide +kernel))
      pp
  have pn:aa (0x1000000000000000000000000000400000000000040010000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      pq
      po
  have pm:aa (0x1000000000000000000000000000400000000000040000000001000010004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df1ff3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 7 9 12 0x21f69c44c44d8718757c31cc3a7660dd1191102b2203ac0adf8816317359951c1d2d5991336026c693b5c16dce886fc31c90d274cdf511f19b14726626dbf8159104ce0547c28f059b740c4db9accabe04db32af98760d810226dfa8e0af4ed8719928e0e6b0263b6e0735811cd86db764c4ec6dd0369c2062bd73082da736e87dcd3edab4e460451dab61d5f70545 (by decide +kernel))
      (ab 6 9 12 0x1b7306a2823edbb32c08e88df8c19f61f33ce6dcaf18e40a314814fab4e1da314fabce40adb9aa6db024ec6fcd38b5515c106190323143687dcd073e19665736040ed64c6061f77c7461b4ed91 (by decide +kernel))
  have pl:aa (0x1000000000000000000000000000400000000000040000000001000010004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1ff3c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      (ab 8 7 14 0x4cc0c536cc1a4eadb0211360c49c34ecc8c0b6e8986acdb8db9da61d0f7055b514322c0864c61dab7043be61dab60c49cdb8dbb0639e4068799b08916ac1b5619330e6dd05b4e0ed16a4787693e40687847b0ed5b82a28705871c157c326df9871cd21974db756c1dac88c8b0ed5902919816ed5bbe6dc6de1b8c48ce297359b077df96ac8c50cb82c1b0289a8e0648e0b02afa662e67e4c890f0d39b7192e89f91c136ec0abead8c886ddcd604226af90f089c52c0b82a3887947076a1e7358160d3b (by decide +kernel))
      pm
  have pk:aa (0x1000000000000000000000000000400000000000040000000001000010004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 8 8 16 0x10f98728e6dc7e443640686cdb514fcae6147266b9879da70f2c36db8735b76055b0ad85cc99b4e2e64cde74169c9b708918a47cada8e2e62b6db81f582cfca064495b23e31547605cd6ad5f6645cc21f0d88790d89b44c7e5036ad470cc91f18a11e912cc91f199315476ad8160c20b17386c82d3369d8103a8d398a0ea1121d5993b5816ac6053b04ed8169c2195842c23d8aa1d43c886c1a62a8c543681857ae60630c50aa6d857a3ead8df8316031bf86da71df40686dcf40d5f2245cc3150da2626686c36c8fab6af89b1d599605ab51d91 (by decide +kernel))
      pl
  have pj:aa (0x1000000000000000000000000000400000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 124
      pk
      (ab 7 13 13 0x27c27ddf04fa1ed3ae658460c51440cc1a4ec3881849c75ad624e04fb5693ad660d034e57315b1275cc34cb9c36c8a3e43660c08fad626e0b1bf13624ef99cf40d996454f00f989f5cd0f64d6b10302bc4fc627d5735ad39705370c898311e1877050f18358419330628e60d0f0c561d5b1835cd6b47c6454f4e53b (by decide +kernel))
  have pi:aa (0x1000000000000000000000000000400000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 7 8 13 0x1d68f95f049d6b276b989d8eb57c5cd8311361c61cc18f2ad849c62ad657c0f2adb069b99105aabe0c557cc1ab64dcc8b0229e35666ca783a64d8eb2b6a7bf2081936a79370e9a9e758df889b0e40c75ab603c9d2898eb66d8151c24e6dc99abe29e64547063abe51d9b1a733621e3161960426651da57e53b1471cd60413b1a71a786d4f0794dd0f735f960d61 (by decide +kernel))
      pj
  have ph:aa (0x1000000000000000000000000000400000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      pn
      pi
  have ow:aa (0x1000000000000000000000000400000000000000040080000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 7 7 13 0x1f1077c77c62ae65849bb6ecd84dd9b2d623351c39e5ad1f5ccbf94f26ed588191f19b2d70db7eccb9a1930e696186cf8b0ead81b764e1b6fd731bf2663a287d871bf5cc6fc745875fdab1d306dd99735390c99994cc874cca72b9ad61736fc37eccad620639d931bf0df9cf40439a75a8e9982bcdb1a63ad6b6ad377046dc61c5adb76fc37e37f0dae63be3330db36f39d303b4ef23ea29990ed4ddab05acd5b32df9b77c5a9 (by decide +kernel))
      (ab 6 10 12 0x11f074d02a8f198382b9bce6a4e99b787d5b0d491eb32ad8d4a670d83326054709b5ccbfa0247c51cc388f8c549d330cca023154f6ac6659b0d4b8226979c349ab26609c9a93161f23d86d5b0c553c53d1f6656b (by decide +kernel))
  have ov:aa (0x1000000000000000000000000400000000000000040080000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 6 8 10 0x382ac8e889cb021bf1732664ddab1395ad99336acb9a3562722b69b96b356e08ad9ab1473ac44c9bad6db8cd8c5735a9 (by decide +kernel))
      ow
  have ou:aa (0x1000000000000000000000000400000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      ov
      (ab 8 9 14 0x2b68fa9e18756cb98ef9991393330db366ac77ce088797386c4c686dab2b64166dce7ae6cc8ccb36f89a940c436d590d8eb5fc44c272579d6e09a94dc081c36c8a9e173664c8b560d31d349c34c74d2739e81ae63a640d8756c49c644b09a98759b3e4644734c8b321131de3ad7326e069b0ead90e8eb5cc9ba72e088757326ed4820520527dc1322939135cc3828a4314e78cca3e3bd7349d5b1871de0cca263bd0eb82b9a8a21d5cda91733226a54f3e56b1610b5ba2a78fcb9a33639a7596b6a511 (by decide +kernel))
  have ot:aa (0x1000000000000000000000000400000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 7 9 12 0x1b7745911590f91d1444acb6ee68b988798756cbf89ca1d3e47e42fe9cba2888a384f97361cbf8c997f2053e2c38c9b7e6ad393a628e1dad59d34dd5970470462818756c8fad62d69bb82768af937018ad5b0e5fdd12c234a9bb6e2fe21d745870ed4ddc15640bfab25ad1f29e2d653d157443b5370e68eb69ccd8a7ab61f369c3bed394f79d3337e74d61445a9 (by decide +kernel))
      ou
  have os:aa (0x1000000000000000000000000400000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 8 7 14 0x3323f30d961061d1f26e9cb820a7874e1b49c9bb322be5fc436cca9e4ddab0b728e4ec21940cc521b47c9d93e74c74c62a6edbb9a39a4e4878e68691cd1e49c8879df2729db0e39abf90e83bec39b72fe4e5ab7443a63adcd2723ee73d33665731cd2724ec999875845fc77d01a7213b6adcd4ddc156486c23ec394f21d47aa38d39bf36e1876fc3bdb73bead94f1c14dd6b3b436e6ac6961b744f886390d9ab2664edcd1bf3a621e9dac20f8c56914ed4ddc1565a9 (by decide +kernel))
      ot
  have or:aa (0x1000000000000000000000000000010000000002040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      (ab 8 7 14 0x40a3566050dc7a34a706191b75ac32462a223823e224e3e28191f87420306979d736961909994f26e56da586d010ef2fe0f2ad94f27629e33669cdbab70da2a2664dca787d14f1e4c55644ec58477d5b1735fd471994dc6654f0d292769c69d0f1c161c24e40c88b7e9b877c9bb56a38b9861c93b7ead893a6ecd849df1356bf9028c3be23e2445376dc86ca38ad97323d86d0f11eab626651c93ae644451c87a76778d593b031b8227d735fc28e86da553c2bc6953b2229bbceac8f3a056a4ed (by decide +kernel))
      (ab 6 8 10 0xb0b0e27228e3bc6fc4e5cf36e8fab2b9851c9d89cab2b9afe0b9b7e5fd594ddc1061cef23e5fc5fd470a3bbea78db9df23d79d37695a9 (by decide +kernel))
  have oq:aa (0x1000000000000000000000000000010000000000040000002001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      (ab 7 8 14 0xefb4ebf94726e2fef8b4a0f889b6dd5b34a73c66cf96445fc51c2b4ef2fe61d5b087ab65fc47c356e6afec38c9ae6ac8a3873d3928e37e6dd0f0df9cf36eb981a69ca8e15a1a6a3b4e6ddcd1597c4ef56c10f734c3ab61f36fcf39cf5cc61c87ab28fad618751c64d7f4ddc116b2e661ccd8d3a050dfab6b59370db9cf5ac39ead8ac881a8ebf91f61c30e5ad474de1d70451cbf94f2222d6f89610a3c3a8f537695a9 (by decide +kernel))
      (ab 6 9 12 0x5655b23edb8c891f16b1732b647cb593374da72b2e08206ad93729e34e6acdbad6336998aa16129e7c8c22b23e816b3bcbf94f2b64ccd33e4793147040f2c397f56515 (by decide +kernel))
  have op:aa (0x1000000000000000000000000000010000000000040080000001000010004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 6 8 9 0x1848f9ab5cc36ee986ddd335681ab653c69ccd8e0ba66ad3311f0c31a626d5b29e1b7604d582aae6644a78f6b588191f1b756c1de26d5b23eb594f14f4cc79 (by decide +kernel))
      (ab 7 9 15 0x938b5b6e74d7320606458144db70b5b3293ab617f3a6e0a660c320329e3365ad272031b753c36ee996b49d8134d5b04d8cca9e69ae647a33674c6650d9c11c16dd4734c2b66fc664432b5b82f39b734d7344c22956ca7973436df8436a3bca41686c24eb595902d461704cca8f0191e0796dcc393653dab0c0bf2875d340c0f2b994f17f17f7045fca7b5647a66808332332b5a06938665015651f (by decide +kernel))
  have oo:aa (0x1000000000000000000000000000010000000000040080000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 124
      op
      (ab 6 8 8 0xf39b730ead9ab0aa38235670470533404690eb1a736e34e6dd8756c186ad93314f0c356d1518ad584cd0117f2b68a8c566c79 (by decide +kernel))
  have on:aa (0x1000000000000000000000000000010000000000040080000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 4 6 6 0xef08f94f1e4eb4541f4c5 (by decide +kernel))
      oo
  have om:aa (0x1000000000000000000000000000010000000000040010000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de8f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      (ab 7 8 12 0x382c38bf874d61074d471deadb6e2662b61da89a8ee0b0e1bf3be86c2bc51a1b79c28e0336c314207019da4fa6ed586954f11f1df1f16dcef61c6acdb8d593e6a46a5114dd6b15b0a38ef26e86d61694d4b3638219b51c66d3349c1a42b666c79d6b49c16acd905a66d294234a3ea020f21f4c50e0b562036ac77e0b69429e3bd271ab0ef6fd0326edb818a8fad613e436578eb4dc2d6e09a949c66444537695e73b573 (by decide +kernel))
      (ab 7 8 12 0x3e230e5fc61cbfa6e1871b6a3899861dab1b6a39de2721cf3ce9cad64060af4e5e761d1f0779822dc61cdb1d630e578c986dbce6fc9f4dc18749c9bb563ce6dafeb9b822b65accd9371bf0999de30e8fad64dc7c5cf5cda9 (by decide +kernel))
  have ol:aa (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679fe9f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      (ab 7 10 11 0x47c53c53cbf8e0b0e89b5614f1c134a899b6b98382938705ab35289b0e1a544c22673c77b826a5275cd5b093ab63326a51366c24e3ad4f17f0c553dab2b629e56d871ab4363567c475c163ca3e6e08d29c16fcd48ccbe30eae61bf794b0889be21b73be938db99944c66456da53f30db9a6a59b40c0cc9b6e0ae610db9ae0a0644c33236dab53c16ee685cd0d96ebf856caf704eb19b6a537 (by decide +kernel))
      (ab 7 8 14 0x1de53c22222ac387c9a64dcef14f1733e2938a781ecf89f95cd2786d030664349f23bc3cae09a518a7c443213a699f2315f940d7308f9031ed8744d5b0c52b618aa7933062b56c387794f1a510e9f940dc11a53f30d8c544d7336c7583be7c5b710366434a7c47986d271d61a56dc1a59944d9b (by decide +kernel))
  have oj:aa (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de9f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 8 13 0xc887c5870a38665473bd455cc34c34c5789f66475a6ee08d2881877ae630e5cd1f0d31d69bb822261a649d0319b3bc79d01a3e069142d5a9e40647d371f11131d669486c1a49f49de75cd9903be578ef19947d5b0695cd270cca4e3bc15e8990f09c9b744cef0ef15b35679c9f03bdab87443c285ab8159949d735146654f3e449c7594f445cd0f886de0507cd473bc3ad1f875730f99a62bc75a6e73ced0c5445a9 (by decide +kernel))
      ol
  have oi:aa (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de8f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      om
      oj
  have oh:aa (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      on
      oi
  have og:aa (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      oq
      oh
  have oe:aa (0x1000000000000000000000000000010000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      or
      og
  have od:aa (0x1000000000000000000000000000000000080000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      (ab 8 9 16 0x1131aa016e76a8e898ef09f4ddab5842d628e20240c75a6e3bc879b60a24fc0609f4dd3b5cc44ce99731734ed7f865c108788f8fc816af8b7f01a062022024f87d8ef5843bc3bc9f28ea7a66af826644cc127d376ac28e4cd1311343673cfc889c6244449cfcbe2ad8e98eb1ab44c818899f149d7f0999037c488a6ecd8cd86acf957c66c2663ac51b567c488abf019371f153d6b1df0f2b4ad583549f49cdb901b9e4064063ac1f5f951ce988083496b26e76bce8784488f8f3a6605a887ad6e0c06768d27cae6cc81de6fd736dc2230cb9e24e1c15cd3779da9 (by decide +kernel))
      (ab 7 8 13 0x7c41ab276af97f13311351d8715b17f11315e4fb569bac20ef51c2dc698eb0c11a64fa6e5fc28c51c8f06298e27240c1469cad6cca3e3e277836c7596e3bc3bc818db1d647a6e20626647c9cad64dc9f0ef073834ad6cca3e11340d4714713e9b861d0324e3ac9b93b10324e4ddab5fde5865737040c57c5cf16b13b2d6c38818999cf5ad7307389f64d37705a9 (by decide +kernel))
  have oc:aa (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf679de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      od
      (ab 8 9 16 0x3321df26ed5afe1010e75146acb58eb4dd935cdc111ea8a28abf91e8808ef4cd6115b2e64dc1474cdab2e674d616941f9585151f11f15ccb08f8a6edbb3640a093853d0351c9bc56f9a1b7e426f158a7ad605ab024dd9b44c4e50c8fca1940482ca3a9e99bce23e0dbc628f440447a80a8e5aab61472d54f2fe13e445376ac7c47c63d11328e4456110311321940cb55fc40c88a6ecd83e30ca0253d6b80d9973440cb993719926eb59a51f18f5a91f934a0a3b26b98c397339abf96117f32627d377045847c63d6a53b (by decide +kernel))
  have ob:aa (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 9 10 0x35221f049d5b29e4dd81405f914514f276b08f88c911f2064fa6f188d28349df436fc9c1865cd (by decide +kernel))
      oc
  have oa:aa (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      oe
      ob
  have nz:aa (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      os
      oa
  have ny:aa (0x1000000000000000000000000000000000000000040000000001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      ph
      nz
  have nx:aa (0x1000000000000000000000000000002000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0ff3c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 7 11 0x1ce28a4389f57c252814814e8a3d10e778819ceb0a76d5840c88a4e0835393ed275646acdb906bce27239e44527814faabe36e2263bc88bce30249c39e7da7302a76ad8e78875d11f77d4e7ae6069a263ade739e1823ae0557c2c2818eb1931d673d1339d47 (by decide +kernel))
      (ab 8 8 13 0x89a8e3564cc44d4773c1456dce7933122a52515e744d5f13315f16b51db70ac91e93b4a48649a61d3ea8f54557de713328ee79de080a66af9470d5879d594cd5f1cf13321c79ce7a76a39deb08cd84ec51d035cc87b6e33636e2e6445e73bda71a70c889f49c8f4fa911815ab0b5c327d422634c81c3228cac9f53bdb711322222302a3d0c0a53069f51b90a112769e0d11324f1e9114cde757c3a2819111113bc33277d5f3367460d0b595f1d151d9112727211149d3366e3d73d5b (by decide +kernel))
  have nw:aa (0x1000000000000000000000000000002000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 7 8 12 0x56c47a7d5451d173c6dc5cda707461d5cdcf56d6b044c81c3a73d4504fa0622251a1e07e63d6ace7a064cc64ce7a2673a8e2c22c2faabe18e2263a2e79ce57c57d3310f2be1f50f24d91339d473ac5fc3248cc63beacc86ac9998e7d8226356758c78342263adf17d59957d59 (by decide +kernel))
      nx
  have nv:aa (0x1000000000000000000000000000000000180000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67c3ecf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 7 6 12 0xafb262768158704a58780c80c88c0a1a6fab6e0509f5705730698eb43e253069f557c6655947c6dc31d4f0e8c1a8f81ed330e0ab2699de9d84a49f0d31f51179c48a446031b9222745e7086d4713e69bf223d3a2c38dbae644605079d731df61dd1835cf (by decide +kernel))
      (ab 7 9 10 0x7ccc983e51307cae677b9e36e1f2834e89f57cc2e630289c06e7ad63e673c14273d1f5aceb089b0e3e63e675bea64c2b23ad9373d33044c875069f68fabe2be3ed4f094ab2252266ac9b6b9839d4f10ea0321d86d5f47c1b629e44cbfc3ae0ae6758af9cf29e06d8c7875c11d6bf8af9cd29e1593e434cc10285933047b5ccef4ede7 (by decide +kernel))
  have nu:aa (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67cbecf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 7 10 0xdc95f6addf15b2263bc28aadbbe21d77dd161c1dee8874427d453bcafb561f31d67c5ab3a23e63acaf9ab7d54f09f21977c4ec1de53d03695d10c39393bc276445d153c874afbbefaab6db853cd590eab6a28d28c98ccab6b98adb0e2e60d31cea3b2228e47c80c6e49da0577d5b61e1d745cf (by decide +kernel))
      (ab 7 8 11 0xc99912fe53c584a79131cf20639ea79f223e5fcc894f3adab0e08a2887ac2a7bce6dc29e69b9e11ebf2ef90eb821a6e7b0ead85854f1591d625956ca7b0eef8b09912fe0fb21d34cc8c3ead94f6dc29e738b998729e7cb9e9d87d44fab618627cb99de1b627d4f2c203e57387c6ac31d932063ae1d5146ac3bd5b1d60f934c75869a76f3ac2db820d8a4f980cf8853e337d40b71cef3ac21824fa66ef8f39f173d5f (by decide +kernel))
  have nt:aa (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67c3ecf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 211
      nv
      nu
  have ns:aa (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67c3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 9 13 0x34e47a69c5fd3b11327647a4461b57de77341336e4266f3a1d1ab13675beaaf8af93315f06961d26d871d6a3afe3723acfa839abfbce9d85fcafbce7d5330d326640c75a8eb09068afbea3563eac38af9871292be99a3d79db90c3a521d640d4714730e9dba2adbbe3be7e43a30e9597c409993b1d68f89d9df0eac244c1f144c949d187573089b728f44a49dba2bfbce0a3bbe3a28161b8f4088bbed393b7460d56dcf (by decide +kernel))
      nt
  have nr:aa (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      nw
      ns
  have nq:aa (0x1000000000000000000000000000000000100000040000000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 8 7 12 0x3961a729e3d8d394f21c4f8fcb368adcd0f8bbe3e2e5c7a2530686dc3ec73aff0e8e59e70a398777c15e3ad4723d4ede756c13f02afe1ce0fb1ceef9cb0e779cc753da574444c69c18e75b6e8f8d3831d5928adb8afbce77840c56533087b829d9deb08d38705df61c47c27d0f6dc38249cef09db82c3bcead83ad5f04a4b0bce1d6efabe99afe1f71ab16b276778c98878e76ad7f2b61ce75bbe2be43c758e779cc71e71e743c7dcf3abe39dcb53df5 (by decide +kernel))
      nr
  have np:aa (0x1000000000000000000000000000000000100000040000000801000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      (ab 7 7 11 0x25215b2d63ea22ef8948c9ac23ce88b96fc85ac7d16a2d65685ac8a95e2525acc115925275942d28808e91ab113133326a7b963ac51ca7a7628e4ece5ab25aca116b2518ad0f8808e98ccc1879cefc560c98eb51d018cd0f9839143a511735c1 (by decide +kernel))
      (ab 8 7 14 0xf2ae660b4e326e5901888b7e222e5b9a1d60c11d6b0b96d28705470778eb39ea395a19b1d6a39835846447c5cf3be322585cb113326585c130430672df90c1705cd6e410f9cf51cb586e4e5a8e4ecb59363e8ac8ac94713ee094260819b34e2fee5ab234a9d983584c173456ba23f237237e1423ade71bf3ce77dab3723be9d983745a515f2b23a23a54773c7e41612d651dd13066086ad6128e28e509d6d2b971e82b42b6f99cf3ce39e7dc88b9657b4a7e416e5fda505acc993673cc115a8f9d639e57c6955944e0d (by decide +kernel))
  have no:aa (0x1000000000000000000000000400000000100000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 7 7 13 0x37e326f3843c69c3e80db712961d4734e37e0a130c704ef9a60ad22269c36f38508569a6dbabead840c9988fd737cd470df97f5ccafab2e586fc34de757c30ed2844c9451f206445cd7e5470ef8d2afea387ddcb3be86d5f15f5653366c326a3864df93e6d38f9b7e1cb34c324878748a115a69ab63e6dfb6e34e43ac9864cc115f4cc3a4304a12692b4d35fc2851179d3b (by decide +kernel))
      (ab 7 6 10 0x6e547039d7f79d3b14f72c72c1a6d397f08790e9a70f9a756c64c43d5b1131d6bfb96a38878d3887b26a3873a9e1bf29e87ab60ad1113a47cd0da3e698e75fd3b70464c77d871bf0a11a6adb6e15b4ec899289ce1934ec2230db362b64cc2fe4463d44dcb34c1f4eb79d5f (by decide +kernel))
  have nn:aa (0x1000000000000000000000000400000000100000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 4 6 7 0x3be61cf39cb7e415b1d702a8e0b71de87a76875c1 (by decide +kernel))
      no
  have nm:aa (0x1000000000000000000000000000000000100000040100000001000000400000000000000000000000000001,0x799e0f33c1e6787ccf0799e4f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 270
      (ab 7 8 14 0x51cbf95b1de0e0a26a3834ad59f6a78888a394f284ef72c64c77dab087d476acefb0e0a7b56af8c8927ab69d82b6e0c32a3b6e23e3bc66cc3ab62763e680c47ceb51e1973c1a63ac4cc61d131b721f6ace59a614247ceb51c2fe7d8d34ecf909cabe22614275a8ecd89d9471821f4e779c285836e451c47c778f3869d131d68f869df30c179cef51d87079cfb1d639d7f60c0ef51d871471e74ed7f6940ad51d7f0ad47c2b4ef73dd1 (by decide +kernel))
      (ab 7 7 13 0x1d6a39132b64ee05087a76142304eb60dc13f30f83bc898eb27660e297442066dca793357c40ca78d3840dcb34eaf99b1a733657c77b0e99ab20fca0680857d0311534d1f089129564ef1b944c7e4f3847c77c0615934c77c36e7ab63becd8405731f940c40d4f0f3ae622a998fca06778fc8c91f934d1372c1a61152dc69942898508d347ceb51c1dec98ac8eb6dc2be3bcb98eb6fc57ca78ef72c28e3bdcb66da54ee19 (by decide +kernel))
  have nl:aa (0x1000000000000000000000000000000000100000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 286
      (ab 5 6 7 0xdc86dd3b1131dea3ba22be0c144c182509dea3b96d286ac53d3330679c3054772df9 (by decide +kernel))
      nm
  have nk:aa (0x1000000000000000000000000000000000100000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      nn
      nl
  have nj:aa (0x1000000000000000000000000000000000100000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679df0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 7 9 12 0x43c7388766939e818c0a2636e28ae7ae61229f939e89a8ad58db9cf1cf3f27cd2711143c6dcd387461d73d7356c9d88347e63d1f37d5030f9bea7489d906a3d1f37d5033bc898fa83bdd1694744404898749df0eb9eb981456e4b9982372748515733bc7d39d47028e899d6faabe1f65cc7d4356e69f65cc7c55f66559 (by decide +kernel))
      (ab 7 7 12 0xe68f8abe1931f2226758c98875c187c2b470456b261422b5ab3acada8e1f11b76ace7b26b5a8adc85ccc9b4e32261c73d730e0b562fe3e647af39cf64e1b6e5471a517334a645cf5ac9dba217335621d87d4551c1f4569455ac70487573088b82ad8416874914eb5ccadb82b5b4e1d215a564ef4ec21f2270ea8a2336fd9957df5 (by decide +kernel))
  have ni:aa (0x1000000000000000000000000000000000100000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 4 6 4 0x515b911eb4ae887e5cd21d705f5 (by decide +kernel))
      nj
  have nh:aa (0x1000000000000000000000000000000000100000040020080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccf479df0ff3cde6f87ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 7 7 12 0x645f36fc7c4c8b6e14227269bcedc869ba220669c5ce1f1e73571986fdf33562bedbad6fa8372a2b8216b705d11d10dba26a2beac381f31f340dbf21f284c3b4af2c1a2518ac57cc38a11a53f281c661a56dc5ccfcbe648a8184a5a52861f1d1306433198698699430f869cc1c8afab82e6874864c28cc311134ca11031df30e72ce932432661da50d5987306ef9cb7e4c11f63d (by decide +kernel))
      (ab 7 7 11 0xfc9a677d0f0c39f369472c57c87a3d30eefbf28181cd8650357c3971498343c34c75afe21f187875031df3ac87beae0848afaa3d7e4664bf86dd5f30eefb4a21e2be30e79db934c34d7f15f34efab828986e48359b13b2223ead598357d1e98777c83477cf39838f5cb02270fb0ea29f5704e9 (by decide +kernel))
  have ng:aa (0x1000000000000000000000000000000000100000040020080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c9e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      (ab 7 7 10 0xe887e58715f3eadb874bced39831f51df0d3382f39b769c34dd11b71f577d838a457c1456e5c112930efa81b627c3195ac3ba269834c6959b2be15a26c69b0e60ddf17330ee8c1a0f38eb57d990fab827e4d330615f1d6cc8fc8fab82383229a660cad7361f (by decide +kernel))
      nh
  have nf:aa (0x1000000000000000000000000000000000100000040020080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 231
      (ab 5 7 8 0xad47c644ef0c8c062263be33864e8c3a2be915198e9834694c39911cb3a63d (by decide +kernel))
      ng
  have ne:aa (0x1000000000000000000000000000000000100000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ffbcde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      (ab 7 7 12 0x15f1df1e739e8fb4e074bce6dcc3b4a7e44370e919c1a323228f2c7ae7a5208cd0dabe60c1bf86d2721b79da730efa90f85acc1bea8f52772df91cb2be3a2c38df877b0e09f15adcbced3857db70eb69c4ecaf875b4ec3beae083a256c3a1d23be3d73d45 (by decide +kernel))
      (ab 7 9 11 0x34e61c9152739e2fe382d3ab20ef61c28a382d3c5228a38273da7915271870eb19949ce7b4e8fad611f80d0d8c111f26d5f30620d66ce92291d11992be4a60d10ead6332af9837d5270af9a75acc19d61a73ea33706a4e24531c915cf43c1b7834c71d10eb1991f969ce8c3706a4e7d866c57df577cd3a3e3ce60c60db71cf69cef4ecad (by decide +kernel))
  have nd:aa (0x1000000000000000000000000000000000100000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      nf
      ne
  have nc:aa (0x1000000000000000000000000000000000100000060000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4f9df2ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 7 7 11 0x21f37e1bf734fa9d16dc1117cdbf12907d7461f72c7444a4875d186c664875d180dcf0266fab4ee58f888993b7d5b709da52f3abe3e239a48afab82ac843e57ce5b56182565e71f315979dbf0e5a1f51c7c95916b7461d20b4663ce2bed59bf87d0ebeae085643a2b59cb51c6ac9a5473e61d73d45 (by decide +kernel))
      (ab 7 7 11 0x999835645144a4a293673d5f1a51f51b930672e1d70466ce5b9ea38ac8d58c3b7e565c107c53337e60dcb1f11f172c4a43ad456fcc1b6e047a52d28182dc9f5515c179d5f1e53a256437e6aca3c3aa2b9e8981a6e69d139e39a0c726dd139e75a8e2be3eac18af9d6ac8fa8e89cd3ace7a8a34a04fb727449150ebeaa2b822520eb875453a2e7a2639e0dcbce7d4dfb6e73d5f6451f (by decide +kernel))
  have nb:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4f9df2ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      nc
      (ab 5 6 7 0x1f5734e89df1d173c4cc25286cefc1ac9864c89bbe3326ac735930c13ae1b7d55f (by decide +kernel))
  have na:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df2ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 7 13 0x89b9660c1cb3064da025149d819b79d9336e60d4544cc1036dcd3eab986da666fc515ab0a2b9a7d40d379ce7a8e89b963f21362b61d41a3ce77cccbeacd844ca2beac19f237e28ee59831296e470437e60d4544c1a724f27cd33330da3efa9d60f8b3672d470899f557c1d6b98e58c3b2605a98ee59872bed5c3aa398370559 (by decide +kernel))
      nb
  have mz:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0ff3cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      nd
      na
  have my:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479df0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      ni
      mz
  have mx:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      nk
      my
  have mw:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      np
      mx
  have mv:aa (0x1000000000000000000000000000000000100000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      nq
      mw
  have mu:aa (0x1000000000000000000000000000004000000002040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 7 9 0x1f6adb6e08ad5b47db739ea38a38ef9c11e786c77df92dc704dbab68783a2336fcb26878fa9d11452b22b244a1edb8604fc9f2044a1ee0ba210f73c43db710f705f551cef0e88879477e59307cba20893bd596dd7f (by decide +kernel))
      (ab 8 9 12 0x1bf6ad5f0fa91357c30e79cfcabe77b3630e30e6dd1f18736e8791111f3564443ec3270d86e61b61d1318747d9b1f55fc40c40c9f372dbabea28744faa3e1cf36e8fab61df7442b6dbbea77834d930e79de406ada1e1de56cbfa06a2822a73d7f1cf09b61c6990f56d1f0a11ab2064483248910322a6dca126cef56477cf39b70dba3e77c56472c6e4d5bbf01a1eee8fa9591f18adcf0c39cf35618772d9334c3be8f8455df6ad0f7e40878d327e2b774fa83e4d306a8d22250f744acb828982bc15e5090f7051309b13e43c18ad389f2851f3ad47 (by decide +kernel))
  have mt:aa (0x1000000000000000000000000000004000000002040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      (ab 7 8 11 0xd5abe0ef6ac888d38c50c090e564ef4ed0f1cf32623d564112ac9ded581f240c86df92b2e0b4e0b75643e45ba263a2112ac9ded5b0e0ef18ae58ac8455df16e898508ac91277b5608abf30d8759f92b22b277b82d384fe8adc17d5cf43d471f50e0a1ee8851d035657f (by decide +kernel))
      mu
  have ms:aa (0x1000000000000000000000000000004000000002040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 6 6 10 0xc113ec9b721f6705d10888c118adbab22222062063ee1b0d3c36a78396a3a063724fa264a48887445fdf52b53b64df9 (by decide +kernel))
      mt
  have mr:aa (0x1000000000000000000000000000000000000002040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      ms
      (ab 6 6 11 0x62ab23e2e79f90c574456c9bbba1b72722729bab228e4e45649dafe4ddd114714761c9d809f6dcc56e5812b221d51d131594dddd1471f928ea78c090f4ec315591f90c5565377d5c1 (by decide +kernel))
  have mq:aa (0x1000000000000000000000000000004000000000840100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      (ab 6 7 9 0x3e4d35ce1f069a3e314eb2051d61f30fb020eb57c2038659920369d0f0e5a1f604d37d45cc69ba2072cb76650f1a734c40c432cc8c120634ca13bc5cc47cd331559 (by decide +kernel))
      (ab 8 6 14 0x56420b31d93032687b72fbb56e08c985b8564fb1a62b4c70c70744fcc3e6990e206ac9de51dab77c66c19b34dd13eaa3be618e222778ac8fca0351db919b1f33bea3beae783a27d51f1d107d1a5745f33ecc70b706e4cdb02694af1ec32632660a1e0a1564564cdba27d8448c09426990e102a1f47adf9f5604d28e8b263becd93677bce2b62b21d13f281b4ed58898284449a63a27e5933bd470ef1c1372744949f60c743c8cce89f547a87cd31d6c085b87d98e10f14734dd13bd9379dcb (by decide +kernel))
  have mo:aa (0x1000000000000000000000000000000000000000840100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      mq
      (ab 6 8 11 0x29e73ce08d28698e7705f519314f19339dab03e5330ad3ada514f64de7057c7c9a6ad873b560d347ceb6dc39c4cde70a7bcec9bf20fa1033bc7d8e7315596e43726ddcf3821a70cd98e3ade73ec64ce7695d1 (by decide +kernel))
  have mn:aa (0x1000000000000000000000000000000000000000040100002001000000c00000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      (ab 8 7 14 0x326f38142664610ad1423da1ed3843d731391922255f1731a6e8832643e43f01b567c90e21e40c18a439a6445f5605b70faabe36e7441d13967c4d36dce7b02b9834dbf0c721e1f16dd813f2fa8444c721e0a1112e09a6e8b26a38d38d585cc8969d0f0999030896ad5f1a739eb9a8e0c50e5881c06d5912af8508895cdb7564694c990336e0d33e426c698f8a0644a8e03593a2be87c9b04e8a11ed470db9e73570f9cf3f2744873e423d7e5472243f2df8f8b6e445f56043e434c8198a27240c3e287b6e39e7e5471ab1ab4327c5b757c895659b (by decide +kernel))
      (ab 6 8 9 0x1a709998a64d590f3abe5cc57c39da56ac39ce88fbb960e7704e8bce2e63ee73b9ec9a8e0afb561ce57d936e453dd10b998aacb6e1cb39e998db9477459b (by decide +kernel))
  have mm:aa (0x1000000000000000000000000000000008000000040120002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 125
      (ab 7 8 10 0x14f69487c2b59b0df8fa75abe39e0c97340c97348f31c3be5b8438c787cd3bcaafa8a47ac08e7840cb7695d10304225812dc6e4d2b4e8f8f890fb320fa3142dc4395adc8cc8e68694b70a318e4395a10e28cc54e58157c1f2dc87dcd3436e8862915b9a6958153ddd (by decide +kernel))
      (ab 7 7 16 0xeb0efb9a3baa7a0621940cc957c332564c10dcb2253cb709b16e31d1f0ccbea14653db934a7487498a878c88cca1e1b91bf222faa1ec083323326e5a72bde50ac8af9cf795a73bee682bde539ec88fa9cd1e51e573d9143d130d39911a744db93a207c8c539aee85b8e918afaabec085b9f51a77355953c0c11428ac4e4c8beaaf99b37e336d38e0c3edc86e5dd10cbbafab020c118adcba239e66cd38c55643151147cd3 (by decide +kernel))
  have ml:aa (0x1000000000000000000000000000000000000000040120002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e6fd3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      (ab 7 9 12 0x6e59b32215e3ee77c7361b73c7d4dc9a5066cd29132b8cc8b777dcd04d8c99f319386cd36fc694d5bbe73d9143d131cf1ab19370457c694c9a1e1ab326dc99134dbf7741d6af866cdfb32878d599b3263369c9a6e6a3e073e1b734142315cd7050f07c9f92b23ca8181f269903775816ac73c79431df91f518a4461b7340f973462a1e39a638e78e7a1e7e5f57059357d4f (by decide +kernel))
      (ab 7 8 12 0x64c5b9f6f3abe0dfa7253c18eafb4a1cd05689b705f553d9379d0f06e51f31d9b1593ca1b9063b4a73dd10ccb4a1823e8c5564fb53c06298f058252564e8b4a63bce2e6e79f634d1f10db4a1e52b43ec628ad77d1f66da7 (by decide +kernel))
  have mk:aa (0x1000000000000000000000000000000000000000040120002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      mm
      ml
  have mj:aa (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de2f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 200
      (ab 8 7 13 0x4cdcb57c3564cc6ac72cd59f6a78ee9d10fa8fa720a13ec326f29d2105bba1df0e91130db9afcb268f88f8e89f90890e69a6314f97754f6ad0f69c47c53c1f4795dd57cfb0e5b7e3ca47c89840aafbbaef8a7b96d5a1e06fd137950d899beeaf8734fb8fca1d86d9347d9b73c1813a2a7b561bf794e8888bea8fb6e0896ac302ee888c361bf7746fdf534d930f9b021f3605cb3560c1356e5b4a34a7e4332c087dc26dbf22474a1b7e5dd64c2053e5cd0c11f2f28fab4adb9cf44c694e7875b6e1e56dc3f2df9b70e89f9445cf86d9347d47 (by decide +kernel))
      (ab 8 9 12 0x6fd9308fbea23e95db9102a3ed28ac993735a7040c2dda5735a723e39d9b15f0ee834f0da1f43287b9ac9a3edb80d37e4356fc96ee68e68305ab2ddb764d4f0e6a0660415934da739e0d339ed3b02b9840e1b1cb0e59cf2bd335cda51f339e3cadb872de56941b780d0c90cc368786dc8934dcd66c774d29cf0faa1e2656fd0e8875f708947df534c694e77041991c17d50c9121f2694225c1744fca1e0b536c744d347dcd10f21d1cf304e71dd2457d4d30b53f20a3604e88b70d51d22ddf943c0f9774705f5604e8856a197e4d37354f64d47 (by decide +kernel))
  have mi:aa (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf87d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      mk
      mj
  have mh:aa (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      mn
      mi
  have mg:aa (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      mo
      mh
  have mf:aa (0x1000000000000000000000000000000000000000040100002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 8 8 13 0x2b6e78e69c13a21cd564e8b9ed58735ab10f1f53a2564d310c8744ad7c415af8be6e68e79c17d466ddd40d5b04798a75b6e1732b68781cf57e193a2432ac82b55f7e5ab0e89596ac2259b56d030285ab314744ad3ada50ee9ab37e568e087389e508c50a118a9483bc608c71ab3826fce76e54504498e1f63e28187d8ef21d28e4d89e6082b4704e7982dc9a615a75ba20608eb285e517f1d61d6a798aac83a54f39e734628314744897350f04a5cd744ad7e593 (by decide +kernel))
      mg
  have me:aa (0x1000000000000000000000000000000000000000040110000001000000400004000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 5 6 8 0x875cc75b4e39ecd8d5a9e0d36ac758704a78758f9735ab19b3961d67043bc3be1d72dab61c735cf40d47 (by decide +kernel))
      (ab 8 6 12 0xb987db960e777d470e69a539e36e66df55cd1f29e0e5a06a38c986d9b951c64c734dcb56af8af99366c0fb2bd5f0b995ec3b9699872d33035b0e6e4734dcabe72dab53cef02023262b2bda70e5b0e0ef21da71b932661c815a727c1816641d443b72f2b36af87355f39e2be0afbca7d5b739e619de0ef9cf3f27d4c33bd8751c57c3821a6dbb0ed38e89b739e15f1b769c897359b47c23e444819931933eac0abe11f21b40da70d31ab3ba81a8e72d8753d5b (by decide +kernel))
  have md:aa (0x1000000000000000000000000000000000000000040130000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73ede6787cef87d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      (ab 6 7 10 0xd59cf37e2190db9a702942d386fdab10169c34e1a734dbf734fa8d38d3bba50b6eaf8df8509c11ab26d5f15f1477742841d5c169cd361c0b757c57d0f1cf34c57c6dcb70d3b9e4f8d395f15f39e5b91151ca17359b (by decide +kernel))
      (ab 7 8 13 0x15f19b1f161ce7a1e818cd840ce7b9adb8d58af9cb705871e5077d871f143ce7a0615f456db834b0fa1e57e571870b5694af9cf86c16a5b840ca3222afbbe50b9a32673c578dc877d0fb9ae599343c6dc86502b4e64d5f1b91bf24587c5b90eb4ae58eeabe1f934c7e61b1d640c57b4ec3b82a38326a3abe1a506991e2ddab2221a7356698dc9cb7d5c151d8753d13 (by decide +kernel))
  have mc:aa (0x1000000000000000000000000000000000000000040130000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73ede6787ccf87d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 125
      (ab 6 7 9 0x1ab3ce73d391e739ecd8e686d84e5b943dc11df33639a1f5cb2dd870a11120795b9305390c927c7d57c1c119330e73cb74e5a70a11a71a761dcd57c206af98772d4f (by decide +kernel))
      md
  have mb:aa (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf6f9de0f73ede6787ccf87d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      mc
      (ab 7 9 13 0x80d470e5b0e28e1f6cd823c1f4b73edcb57d33057c75a3ee6ae62e647c1e573d9b0e5b4e64ccdabe39666d874cca783be72ca3794111284eb1dd1d645434c2dd1561dab088b4a0fab6e86488b32af8af8d396e21b2dc648b56958772c2dc4783ade711172caf877e1f3eae7942cdb9a0f2c36758206699b93bac3b561871ce57e57073c3aa7b260ef90ca1ee6ae610369cc9abe1a63044372296e2bc304874af0c9c366acb753d8772dc151d13 (by decide +kernel))
  have ma:aa (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf87d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 9 11 0x72c53dab3263e8a16e461cb99cb1b9396af86ac6e59361d4770439687889b0e66c5cda729e1cb22a898cd9ab40c3ced39ab39eb9a8e4560a13ced3ae61f63e680ca39b6d58818db9873ce3025cdbf18751d130d59736fcfb72c2061aa3049b4059b57dcd (by decide +kernel))
      mb
  have lz:aa (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 8 8 15 0x53c6e4d2a8e3a21331ab51dcf66c695cb2240d36dd1f2e6336998ada0635639669caf9475cc998d38865bf3eaafa3e064b56d38d38dbabecd832487be2e5a06448af881b4e53c35635628c2791566c37213d9b3561462bc64b964558744c69c69db722b3966dc8ab5622b43ee59b703d4559b34c66cd584db6e15ed2857a2ab988adb734e22ad584490ca2acd8d58af94f6dc7c4fa8fcc32c3b9681a8e1150af72d7308ab5622ae5b0e1f969c57c73d1551c4543a2d29f972d8766d33285cd (by decide +kernel))
      ma
  have ly:aa (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      me
      lz
  have lx:aa (0x1000000000000000000000000000000000000000040110000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 7 7 12 0x818c3a66081a8ec38f39bf5fd730af26644c794e09cd3ba2befca06d5840dcb1116fcfa8775bf1330af36e698eea06e583ecaf0d36dc704fca06d3853dab1f6d2b0e043d7326640c9b07c50380c897345cc3ec88a6615e2be4d9cf40cc566d5b0b99ab15f66c2067db96448d2942142629d6032477457c875cb6acc11f50307d39c09f1ce7d98209e75942f288886adcb25209f30ca7bba8186ad4f39c284eb31593 (by decide +kernel))
      ly
  have lw:aa (0x1000000000000000000000000000000000000000040100880001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c3e67d3ccf679de1f73e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 8 7 15 0x23e4447e50361c3ea81a6e21e0fa3147cdf561c30c6acd32223567cce7a069bb7218a1823e888beaaf811f87d0c9a643210c9a650c3ee082192b413e3e8872866534e1b1c18a462a1e039e77d81645ab36c0f936d931a68f838269830c5b89f34d1f222c9a2634e18177dab36e436e7a06af8f98efc0635664e1b06189b18ac98d347c1d11f2d59cf7ccfc8fcc360d318adb9f339ec0a061b93a440c6acaf3e440cc90db9f340686d21b7243669c4561813f30fa2b7348f1361d5ab3e4d344d87064e0318a698d58dbb4e3567ccc521b73d034dddd (by decide +kernel))
      (ab 7 7 13 0x1b911f6fc6048f816a605c143c73839a2b5a730ee0856b6e69a26ee862862a6e0c14048643e4fc83e50323f01c3a568c50739823e83047d18b1e877df93a22fee0828462a6630e34d1322ae6c3edc864d030d339e8f87e46e6292dc7387ca291150893e5cd0f9644d31150d31367cb0e8981368191364d37775ab (by decide +kernel))
  have lv:aa (0x1000000000000000000000000000000000000000040100880001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 7 10 12 0x51b26372775ab43c15e7c8c90ef6ac34a6acaf192dc91161c9b83e8372f2946c99ce8987398739a1ab1f462c7a1de315d10f9b0e1b757ce7be2fa8af9870734e09f23255f44c57c64cc54dddd40c44c3046287d6e44041ce6ad0d9218d2c36dc96e898dc9dec38c98c918a284285f90c5326e89114dd33 (by decide +kernel))
      lw
  have lu:aa (0x10000000000000000000000000000000000000000401000c0001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff3e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 129
      (ab 6 6 10 0x3ea0e798aad9133e5b90285c16dce782beadb6e34e6ddcb7c420239e899f2382e8b56e6864cd5ae666c396db9cf1b76ac21edb9cf64c36e44b36e6877c57db739e1b743d1f7355b0284c56dce7818adb9cf735934dddd (by decide +kernel))
      (ab 8 8 12 0x35673c43ae7880a1e37277b261f311273cef3e44dc0fa20234b72372315dd43c64cd59111932229b9861b970426ee0c3610f0e7a6e775ab2bc0fa182349cf136dca3e9c81a48f9116e41364451f7758134d5b0d3b9666c69ce599b73c0891cb11269b9acdb0e0479f2dc856db90479cf1991d2879873e444b9aeeb560f9182d38795b96446e4eeb561b90e7b4ed59f22b66addd43db70fcb7237272dc10e0ba25a8fa92bb7223e1d30d8b5735dd1bf39a39a3726ae1d21d39b0db9e1bf39e5fde5034b56445cd72c6e46e5d1704d364d13 (by decide +kernel))
  have ls:aa (0x1000000000000000000000000000000000000001040100080001020000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff7e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 7 12 0x199027d1f34db97943e469df50b511f37e61cd319330ead90da1f45223169c8c51489f2b4d36adb970464cd5a2b1b772c47c4168ac34e1b3e48f12b8d33e49f1f94528f4891df25121b08f23ed593f02c064459b7344326ad0f1cf39c30ead843269a1e222e7b360ad2b60ea7c83e8890ea4f9a6d5bbe21934c864e772d91 (by decide +kernel))
      (ab 7 7 11 0xfa9f90efa1b1116dd9b57c0f934dab0db11e9f57ccef9a70586dc361b71b739eb990f0ad9116dcd364434c8ab570f8fa846215b0f9a6dbc0a1921e58c48fe1f43669bce73c34c77d0fa1b2b5f966db91f916a20215a2850db368f4382445bf2053f2cdc3e698c90c908a96e8787c85a912324ef19b38269ba236e40afc9c17d5cb (by decide +kernel))
  have lr:aa (0x1000000000000000000000000000000000000001040100080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff7e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 137
      ls
      (ab 7 8 11 0xfa8fab9e2bf158d587d60366cee839ecdbea46273db911120b40ad5bbab9a3e1b95cc3ea9482b450a2a7d4fcc06cd9de1f53badb8eebbe3bae78fa86dc6dce7ae616a28462b0f0f9188dbc3ecdb723be79ce78c990357c4064d8c561c73cdb91134ddd47c57c3247d46ac32450b6f0f9f966db93bd5b (by decide +kernel))
  have lq:aa (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff7e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      lr
      (ab 6 9 8 0xad9ab11515acdb6e322e78d59b9704436d38d59114a43bce097f6e45cc70477b0e6e488b96d2864ccdb7269461ccd8e0b263269b8ef97f1c164cd3735f9 (by decide +kernel))
  have lp:aa (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1ff3e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      lu
      lq
  have lo:aa (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf27d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      lv
      lp
  have ln:aa (0x1000000000000000000000000000000000000000040100080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 7 9 13 0x14f1cedc8f89d10bf89b745a51ab19113c4f8889ab53ddd0b714521c4f97f15b35636e694e795f86c57dcb53db90d2b963ba1148ccbea50bba87b4e1a61a61a63054f285b9705131a715f7d413913e6995a18212913c3049f34ca118adc840c6dce79ab33610e6fd9313c4f9820c993634d810a789f57c69a26568ad98aeea3e0dcba2568206a286acaf16ea7b724a4a112931537 (by decide +kernel))
      lo
  have lm:aa (0x1000000000000000000000000000000000000000040180040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      (ab 5 7 7 0x4444dceb13722643c734e79f140c21edb8568c54e5c10818eb1a6e68c54455b (by decide +kernel))
      (ab 8 7 14 0xdb882d1f64c1a43051326ecd81829ca3e0ad47d373ac3048182b42b61b1ac629d641687c40473c3a18275a3e075304ef193073b2621b1a4ad0c5324509d69bb5632639e64cc3a7223e4dd9b0ad02b63123c43bca325b7119a1f03eb4e4de036acc39cf1c10fc9cf27e1b64c23ec088fb263261bf0f939e8191e1823ea72d383481f4d34e4c9b0e21b64d3782c1f30fa2b062c7a87c8c50f88992ba1e1929bc7a3ec06db834e0317386c348b99d61991b769e3143e8f8c9864b6e61cd3a263ca80d0da6e3ca2022b5f921d9b7355b (by decide +kernel))
  have ll:aa (0x1000000000000000000000000000000000000000040180040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 8 12 0x305933362e664c64d871732062e67345cdb92067d861cc147d3907dae618a8f8dc9cd18ac0b362e640c43c43a618878eb5ccfb0c5142818608c944db9040c7596e31cfb0d518e878c905b9f631c7590c9f540cc5605b756c37ead9ab36e2063ad9b09c9d613e6091164d37 (by decide +kernel))
      lm
  have lk:aa (0x1000000000000000000000000000000000000000040180000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7fe5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      (ab 7 9 13 0x4060322a1f479e1f19b7d4ee88087d43e37e66c08980e1f6ddf51870fb6dddd56c1ce8f9d63ea07d47ddd0ad18a1f41a61a6c390585a8c53230c8568c57d41a62d5cd8a59347c0f9734fab6e1f38a58740ddd56d4f10283eb7e3965fccdc3ec38315012fe66de71bf1bf5fc3159b7d42b43edcb0a78d587547de703e8c553c40dcb61d5b08f8fb56d9b77533 (by decide +kernel))
      (ab 7 9 12 0x1a7332ad8d39996ac1d68f8e703e6c3c625688f860886db7182619cb40c7d56c1a764d5b0d3073b96818739d6d5a6e075bcec99ab1bf3ce0eb79d931198fac3b96356bfa66dc8e59371330ef26e39d931bf2b6fa81f6638eb64dcb5fdf9 (by decide +kernel))
  have lj:aa (0x1000000000000000000000000000000000000000040180000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      ll
      lk
  have li:aa (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f7be5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      lj
      (ab 3 8 4 0xef069bba8f937 (by decide +kernel))
  have lh:aa (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de1f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      ln
      li
  have lc:aa (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      lx
      lh
  have lb:aa (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf679de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      mf
      lc
  have la:aa (0x1000000000000000000000000000000000000000040100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      mr
      lb
  have kz:aa (0x1000000000000000000000000000000000000100040080040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      (ab 7 7 14 0x47dab11f6fc6ac9d80e751dcb33693a26444c10c98db47c9b8f88e694f6646e462ae687837ecc9b943c664c38665bf06d9d2dca4e372db95e898e59cf0e923edf8e7b560e91cf315272694e5b934c7dc436fc8ef8ef9c180dab0ef96e27c7348726ef9b7e1d22b462a9e3f2874a7b9e2192847c4796dd030c54455b1df1c15cc1e54f0a10f2818f88f8b6e332df9cf0c115adca261828f828451cd5921ab64d233690c9b47ca78f2dc98a4dceb (by decide +kernel))
      (ab 8 8 13 0x44b32142db89f56c6aceb0ad1e54043326dc4f9121990518cd0126cf2ab63adbf04dab63ac01426189f40e196dcd59bf56c75bcae58568c506982b462c1a3cab613e13e3c856cdfbbe7347347966d1307955b2764389d8a128e39c7d1ab1e56dce799b1e70b76ac73b9627c795cc47c9d8405bf1e7119bca7e5bf66d131e539c4168fa1d1ce3e9068e7a3e2b4462f2a1b66c4f84fa0d2e6738f2c981ab326f29f634c7d064ccda3e13627d732767486195a1d6628f203c98a1f57339d39305b9 (by decide +kernel))
  have ky:aa (0x10000000000000000000000000000000000001000400000c0001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df8f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 7 8 14 0x73d731cf1993f269a061a639e758fc9cf40d370d31d61d2e7a221de39eb99130d34dc3ee5b8c510f1ab3e67e4d326e26e77b7e73d030e798a88b961ab36ef283bc77d0da3e6986dd1f1df0c547d0f66cdfb9a3a248b0cb9e9481e547c53d0ec366983bde55ccc10c3bbe72c0d321ddf66c72c797e415edf887de53a21f343e779132062020af4e61f3a2698eb6fd7339a43afab8273db9 (by decide +kernel))
      (ab 6 8 10 0x779cf2b50322224e39c2336fe1d3f273dab6e43149b82b4628f2dc9d61cf43c0b9a4edc91130418a23c3ea4e73a261de8186e5130c126c628629ce0793142dca113939d373adcb (by decide +kernel))
  have kx:aa (0x1000000000000000000000000000000000000100040000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df8f73e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      ky
      (ab 5 9 7 0x6fcaf13e5cde510f97f2b42243c98ae68795731e54324368642249f07943cc5735cf (by decide +kernel))
  have kw:aa (0x1000000000000000000000000000000000000100040000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df8f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 7 8 13 0x3becd8b98ef8fab829cb4e1474e451c9b9f33bc4447d877c7d112778a3be693b7e21e077dab66c6fdf349cfb0b9b7e2e63eda73bc665371ab2fe32611f1de7d9376ada70bfb96272efb0e62ba21bf3a41f37441df1d70eb4e87db92b4fb1bf39a1f6875d13eae088191f1d11d1814ef04db368798a3323ca2b4e90e91b91e4c54ddb71391b75cc4321e4c573430e62ba21a621e4167cd0eae6778e92190d39a70298a1d2445377d5cf (by decide +kernel))
      kx
  have kv:aa (0x1000000000000000000000000000000000000100040000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      kz
      kw
  have ku:aa (0x1000000000000000000000000000010000000100040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f77c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 7 8 14 0x3edcb09b8e73047d0ef20d39e3bd0f0945c169ce78ef34c326d381dec998e49dbf0b724ed59e739e7d9372b41029dd1d6878fa9a64dd472b6d38ee80ea279dd1d6878609031d6738d351c3ba1f475a1e3ec1f47583e93e738578e710e7d4f989f34da70d34ddab0eb1f21f6888d384d89f64c875cb39c4453779c43a4ddf573cc5 (by decide +kernel))
      (ab 7 7 12 0x1a6ad83823830d95b34c8f40c73d370e088f56c60b720864f891e81a1e266136818eb4dc73b961a734c99877ae61de73c864e78ef43c1f56ac6fce7ab6d39a67750310da069b95a1cf56cd58eb088a6640c20669ab63ac206ad8eb4dda707590343c40c75a6e39dcb3141b90ad93382c4cdf331ddd39e7d877856cfb1ce18e39c439a61aa77b4e43a445cf3153b (by decide +kernel))
  have kt:aa (0x1000000000000000000000000000000000000100040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f77c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      ku
      (ab 7 10 12 0xeb2b616b40d470ccab69d8c5020662ab66a9bf0ef3329d947099bce37e4cca3b96193396a3946739821d21151d61f541adfa0641aadabe0ef56d3b1a715b3e5dd2b41f23c98a0d39cf3966ad5f224206af8f990339e4ecfb0f908737e81830830a06ad87cad610c9f55cd0f2193ea3ba7ce0d40d471bf1cf56c7d47ccef51d3b6e4ad0890897d4c566581 (by decide +kernel))
  have ks:aa (0x1000000000000000000000000000010000000100040020002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 7 13 0xeb1462d669b561f6814fb9475fc3bc07d77d1f19b3bc66477dab5fcfb17f07d15e1ab2bc87111814ef02bd3977d1f34da7034d7f72c23e43cbf86ad1f51cd377d8717f1029de56821e47ca30ef31c2845fca3814fb66430e3360a39de31c7b10f1de43c3ee6c321a75cc47c1f43c83c8a11ec439df0f97f14726e0534db70cd947436ee91173c40c3c888b362222b5b711173d37 (by decide +kernel))
      (ab 7 8 13 0x1bf0b777ce7a8e1df77506831cfcbbe66ce796e0876dc416d39b71f33f28159b77c4167cccd8f9b6e578878efb361d67ccc9b6e63b7e3be86cf980eb8660b3e6f29f2bf90eb9e939f61f95fcdb81f2639f624e7e4d369c37e7c50f10e9f340ae09f934d4739e778db99b1de73d37 (by decide +kernel))
  have kr:aa (0x1000000000000000000000000000000000000100040020002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      ks
      (ab 7 7 14 0xcc861d390c751ddf1df66c3bed598769c12977de50f91de4a418e7db324dcad6fc252c0b9e21b21e47c3043c9de6a847c2bcef39e7d8509f50354f995a2061e4c52bc7346e43ec3c98aef9461cf3be578eb2861957c28456a6e1931d67d87591ebbeaf856a6edfa52111336fa906b7237e23d7d4285b973599605b7 (by decide +kernel))
  have kq:aa (0x1000000000000000000000000000000000000100040000002001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      kr
      (ab 7 8 13 0x30e08a95af2b6e39c5fd33044a7220d3ba7d44e5e564c7d1f51dd0eb7d5813151f0eb4dc0b76ddcd3ba34ae88f98d39cb37e8a9a53265fc2bc698a36dde50dba1b734865e53a2e78744cd86287d6acf88745f373475bea3a23a2e6b261d632622a3adb737edc83161f1bf8346fc665b70ccb6ee686661f73df51f31df82c6290db9eeeb021d664ce7ba2b9a3e1d622a3add14dd47 (by decide +kernel))
  have kp:aa (0x1000000000000000000000000000000000000101040000080001800000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 7 8 11 0x10d8315e51d66661f1991b73320fa1e4db98a94bea09b34c7588ce1f3ea1f305179e311f586c1f43cc3e3acc56e5d10cdb723a2d3869d99694111735bf34e1f2ef8cd8cdb9accabe07915f3725198a75c1a3ce87d028226f390db9ecc8f9082dab77c31c5184449f0a269bce3e686dcf56c1e4eb315dd (by decide +kernel))
      (ab 7 7 11 0x9b226af8898cd9a63360a318e34c7d6fd5f56c146629d607966c40c89b5656c0f27582243cb363561e58756cc5774f8862862bba23166446273d9986c77cad8ef9cf66cdb8eb8cc6fc9161f39e1df66cdf9dd19b37ee79118ccd34a4112cc8448dbc52452fa81e4c53ad2957dcd (by decide +kernel))
  have ko:aa (0x1000000000000000000000000000000000000101040020080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6f87ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 7 8 13 0x8650321e3ac77c41af2abe73cd30d29cf734694af9cf2fe21e57ddf7943be699068db9991bf05ba06dbbbef2abe436e783cedfa1f7944cadf98739f0d8cd9cf30e11f9a65bb56efbba56a261992b41df57cdf9cf2b4d30518734af146af97366473cd3284ef1df05ccd5b966fd5f794ee9d215f6acc38b59877442d6b98b996b57cc3b9640a39666c50bce1e5cd1ab30e0f240c88bbeee9028819111de86dcd73cc5 (by decide +kernel))
      (ab 6 8 11 0x6fcbfb8273cd31b92becc8ef8e09cf332dc95f40c0e09362243e9a62e637273d031b934cad7441a644b32778ee9d201f2dc9cf3bdd134c758eea06444c5 (by decide +kernel))
  have kn:aa (0x1000000000000000000000000000000000000101040000080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6f87ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      ko
      (ab 7 8 15 0x1bf0eb40a3159b0f38eb735cb1c139e0dcc1a37273df53a4629f23ea7446fcf39df39e1cf6643cf06bbeaf9f24d8e89cb0dbb7e1156de050a10f2f3b9a1a71b979c79dbf39621f3ea834ad432dbabe69477c6adcb315e50afb4e08957de70c39e726dcb18715f21c4f8b7072cb77961977ddd1dd1e587d0c8815dd86dcf44c44c1e4c53ad73 (by decide +kernel))
  have km:aa (0x1000000000000000000000000000000000000101040000080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 143
      kp
      kn
  have kl:aa (0x1000000000000000000000000000000000000100040000080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf579df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      (ab 7 8 14 0x73c8f0f8815a7d5ab5addf23ce7a06ad823cd35fc1c1734d30ef9f139e87a065cc39e699730e790c9f139e87ab68195a77873c9b01f2dc9de73cd30ef0ef1363c9cf40c88ab662825269912112b5835673ddf4a4b59361030c134c4f8891cf36e20622294bbe4db363e226c0f6818eb5cc738f8875a1d5cdcf5acc547c6dc355ab39e4540f239cc53ad13 (by decide +kernel))
      (ab 6 9 12 0x35664cb5ab6182738ef8e788fb7e77d5b1cb0e787d5ab77d031dd03acd58cdcd0db9cf40ddf2855b0c52b63ac44c39efaa0628c75bbe8fabe2d636ead9cb1d62d672c454ad9863aca15cc6ac72d7339d29 (by decide +kernel))
  have kk:aa (0x1000000000000000000000000000000000000100040000080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      km
      kl
  have kj:aa (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0fffe5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      (ab 7 8 17 0x3ec3550356c5ad1f1ce6088f8628629f6ad8eb17339673a52077c793e49b0e79cb15b1cb3ec82d0d99b47dcd4a4890fa0fb3ce73cf91d607940c1e4f90449f2cc8f2a1f3ea3be356332f3b963cadf83ec6990c9bf40de56de0d0d59bf3eddd4a55b2b47d4ee847ddd03967ccf39b756c56c876e472c9b39e47d291e4f90793acc56041363ec30c6ac99b966fd031ce608759154a537 (by decide +kernel))
      (ab 7 9 12 0x4489b15a0f262b9e1d22241d23ba7d87d9b739e69e311bf34e81bca56877479315270c539e6fc8783bc46273d293ecad0814ef39e6998ae883e8818d30ef919b9a949f65681e4c53ba15a12777c779cf315d107d15a079774834fa9dd72ce798a94b0ec0ad605b9cb13e73cdf8f228422273c4459b315d14a537 (by decide +kernel))
  have ki:aa (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7e5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      kk
      kj
  have kh:aa (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0ff7c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      kq
      ki
  have kg:aa (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f77c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      kt
      kh
  have kf:aa (0x1000000000000000000000000000000000000100040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      kv
      kg
  have ke:aa (0x1000000000000000000000000000000100000000040010000801000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 4 5 6 0x3f218237e64cbfba30e8508d59b7735f5 (by decide +kernel))
      (ab 8 7 12 0xb9818a3ade769d5b0eb37230e5fdd16ac1b934d871d6df8bf93317f0f8a8e6fd8740c31573060b0e20618a75afed5b963e25cc0eb51c7b09b3543bc7955f1131d653d472fe5b86093ed58b98dfabe2e6dc9cec9816e27dab5acaf86acb98c53ada70c3a062e675b7e37e8643be99875a8e1a6d586acc143cdfb0e1aa27cb9afee5b9a3560c99ab8754f51c356a78db9ab32662ad616b6640c573cb59d6d586282256b0c53ace764d5f08186093e285ab069b56c3844c1ed031d6a7b260dfa0628e75b2614f40c3548ac9f44c73462864d4f284eb6ad7f72df5 (by decide +kernel))
  have kd:aa (0x1000000000000000000000000000000100000000040000000801000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      ke
      (ab 7 8 15 0x28e31410109f04fb561d6a3a9ec9826d9304d8fab5826c7d51d393041369c83ad5f2b618228439c7951d4f13e62b720c1142315470c527c10f0274d343c508e764c819d2a3a9e4e418aa7a22faa8a1a653c057a3e73d3934c794fa9cf40c40d4f56c314eb0b99033263adcd72c0f26294f03c98a7589c97f29e60b7260dd1 (by decide +kernel))
  have kc:aa (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37d1e67d3cdf6f9df1f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      (ab 7 8 13 0x326665812192e6436759228eb15b1d6c3c3e43e61e1d1134363ac6ac75b0e21d44c36d0e9de3ad731ab3ce73c34d8756da7245199193865cb0eb69c48b0c8a390f8c556e1d0f3c323270eb9606990e96edca2635643aa39de13e758938ef18a73c698eb56da75cd6b1bf08990351dcb2d66ac9146fe1d3ac91427240456b266dcc390fc864d262c3a4455b57d45 (by decide +kernel))
      (ab 7 7 13 0x9996b332332c08665813bc0ef0e5a0273c13e8fc16899820c10b71e473c3a75b260f2c6239d9307d86b3145cc9b3e4304629d618277b563323e248b0c82b55f2e639e1d64c0fa6081f4c14048747795a0793e47598ad5ad6118c1686d0f88f193206508b9847b0e30e50c3a8090c8818b99de3563966ad8744e1d3145cc778e58d5b0e64d13304284284628f213e09b64dbf187326738c385b8e764ca1874eb51d45 (by decide +kernel))
  have kb:aa (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3cdf6f9df1f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 232
      (ab 4 6 6 0x43ab98dc9991995cc3ace5b0e87547 (by decide +kernel))
      kc
  have ka:aa (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 9 13 0xb58d383144db0ed586d95f30e39c27c4d90c8e72dc62a1e1b923e61da72d60c3bca26cf907927dab34d9351c64c1f22d57310361da704789b0fa34f0f93b28e5adb93eacc8dc8348628f2fa8dc9f56658107c824ec9905b4e5aa06332396c38ccbea8782dcfaa1e0fa4f98aaf8c992719912769d031bf35632682cd5905bead39a622632669cdba06af86fdb93ea8787d50f18e34c44da761d475155b (by decide +kernel))
      kb
  have jz:aa (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 6 8 9 0xaf857d9330ee5864c8798772dd10f90f90478c557cb98e764e1d69c2be72dcd3722e628e43dcb10e96e3ad5f7d599 (by decide +kernel))
      ka
  have jy:aa (0x1000000000000000000000000000000100000000040000800001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 4 7 5 0xdc9f56647e46661d21d332faab221e39dd1 (by decide +kernel))
      jz
  have jx:aa (0x1000000000000000000000000000000100000000040020080001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1ff3ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      (ab 8 7 14 0x3320f26983c9d646693e034e5b973449e432df9a7332e68356b5a1f6e5dd03549b15a37262a7222647c874db9cf3f281b4e445f557c3ea1de794fa877ba30eb72272ee823c36c436df9a63047593e898875f51dd21d7d4e947c794875f53bc2d701a1b73da70e69e58648650eba2372ee8d5857ca16dce78899cf08896a1d650a3e1e539eb59ded3beaccae61a611f34da70e689b0d5c061deb991f21d7d460a7269b72028b7e698df9a744c36c23f0fbcab98d3a3343efa88f9189f543ddd3a587 (by decide +kernel))
      (ab 5 9 10 0x193034e5ad1f64c77c9b735730ad136c3ba21996e4354ccbea0dc9f55cd9977581 (by decide +kernel))
  have jw:aa (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1ff3ede6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      jx
      (ab 8 8 12 0x6ac87b9a61c27c4dae6e88eeb0200ad18a9cbea77b4e135bead3b9eb98eea1e1365cc8888749f1110d31d6b9b4ee78b983eab9b4e5789b222778eea1ec3a8a0fb0d540cc11dd0dcbba20211262beaccb021bf4e4db8df93e16a37e0c110edbc3ef2ae61038ccfca03101b56406df807936c9f80da78c433240647d87864dbc3ee68b9843a27d031867c41829c8608dcc5669c9f5cde56dddd073d9321d61c3ac938df9cf40cb9b4e808d38758b5a1eccb6e1122024d8ad0db9cf40c0ae818f2444c54e5f55155f (by decide +kernel))
  have jv:aa (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df1ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 9 9 0x1935ccc3a8e16b1f6cc8406569f6a2a7217323e77d8721e0fb21eb5843d7377c99502c3ecc8665b96041873ed390dfae60f2628315397d50f515dd (by decide +kernel))
      jw
  have ju:aa (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf6f9df0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 7 9 11 0x10f21d0c187c315f561c24e4fb7e01ab23dd18761f61c6fd7351c332a3811e6aa7210fb9a77c8f51c1a70ea8ac3b960b5827d6b26cd30b9beac9a8a37e6e4225f56655f08fabe1ab40c34d1f61c3727c4ef050c063151f5cda7 (by decide +kernel))
      jv
  have jt:aa (0x1000000000000000000000000000000100000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 7 7 0x1b93eacc9d10e88f38819f961da77343be4d9397d559 (by decide +kernel))
      ju
  have js:aa (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df2ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 6 8 11 0x1d128ac394734e0ef93e30e77a6651dcb06093eaf8e8b06628266c38c3a8ee588f88f83e60b3bd33050b56a387789f1cf51c8fa8a18a75b4e07c89f3970c9f56655f1d11159d6a39f560dcd (by decide +kernel))
      (ab 8 8 13 0x19957c18264c64ceb6e4c188650ea4e0ea1e4c198a26c75a3ee88664fab0211210e6289b0fae89de21e27c8080c53e5b918739efab5677837efa8305b744d1f05ae1921d7d59308c49b13e3e427ceb73480df56ad0157c47c72c73c8fb4efa8795a718a05ad2743ef2b4e27cc16e43ac3ac1430c89f0cc83dc670c9363adcd80c33287ba239e2be4d91f1b90794e4cc9d6875f540431430e6fd0fbca608305b974418a202509f216b87e1d7d4ef51d45 (by decide +kernel))
  have jr:aa (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0ff3cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      jt
      js
  have jq:aa (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      jy
      jr
  have jp:aa (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 8 9 12 0x15b7441131f540d451d6e8ae61e509b745731e519339ce8a9e07574464ce73adb907ca660e7305271d6332c086658115b515f557c3ca6a80f24da7228a3f2e68c0ae6d38c0a9efaa7632614764c29ed5b4e14740c51ca7b56e5b0e23e1df6fc7d5f140c53c26ca7a06d58a38a7b563be1aaf8b7e37e73b26af97306e50f72c0dcc56898f9a06e5abe69c4e4a79a71451aaa3887df50319aa3ea5b86fcfac661aa7ce2b27d0357dab1a72beb9b9aac857c735f556583 (by decide +kernel))
      jq
  have jo:aa (0x1000000000000000000000000000000100000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      kd
      jp
  have jn:aa (0x1000000000000000000000000000004000000000840000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 7 8 11 0x51c3727db32df8cc97369c43cc3843d9930e81828a354d3206a3b565cdcb06e462a72e7869d99103103515cb1a75cd2704d9a65cc77cf99f91df73d031d6a3b360d32e6d584a46a86984fa0662b56e58c08dca26372b98f8a0677d9b0c50e584db370fb021f11476059b1b972d1303e98ab98d58ad9ab6fc66cdf8eb7c5036655f1ab39e1f10fb7e4284c56652715f6dd83 (by decide +kernel))
      (ab 8 8 15 0x514c086e5ab07784a5ab40c6d8eb664dcae62e611e818e7b32cd8dc8dca262527e50319914f6e57372d471cb3be1b98ac1f3326808a151dcb66477ce599953c72c72ccd9f17d5450eb18a77c173267158eb79c405ab664202136778fb1013e24cc7d98e3ad9914f2e62723eaa7b26252372ef8fab32809b6df86e4faa020b98eb6e48ac314eb7d50177d9b145064d472e680a5228e3eaa78dc9f5405990d58949991d6f3b723327c5f5315cb6055f0dbbea36edc8d39059f36fc6fdcb06382262b605bf6dd990db91e26c3047d39ea7a763a23a22be53df551583 (by decide +kernel))
  have jm:aa (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6f9df9f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 8 8 14 0xb99871bf23ecda8a08f17317321cef23e37e1421e4ef23e4f847d4761c36e8f84d9de46636e8f8ef136df89c82b5396dc8703be3343669862a72a388f83c9de77c79e1b23d7e49f66d2734ae886951f10f36e08fb4e6fe330a1136142224284870a127c4da3f0f850c7acda4e1278f444c75b4a0fa26d7351d991870462568c54e5276dc23d6ad990e78df9e734b19ad6db8d29cf5cc73c6adf961d471df0568c54e47949f6dc4e42251f6fcd285691ea8e3bec3bf22337d5cf66d81 (by decide +kernel))
      (ab 6 9 10 0x18a699a5744cc8e7b022e61993cea786652769c605877e428462b9ea28cc86fe3334a1a628c3f31eb56cc86acd361cb98d28fcb3234ac3a06e5834c87a8a32666c34e69b0efc807931573515cf6e547 (by decide +kernel))
  have jl:aa (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6f9df8f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 7 9 11 0xfcb7209b0ef3bea394f7e4d2b96c384f9453be28ae7834c62b6e73d2912723328a879df1bf30e51c206a393677b96cd80c717327cfb77d271df73c5cc51d03266778d29b747c73cf8b0ed3853d0f09b28ecd9a719b37e0fb4e4a394f72c2668f94f11f5cda76946dca3849cfb6fc6e4f8b362e67c5a773d99 (by decide +kernel))
      jm
  have jk:aa (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf6f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      (ab 7 8 13 0x77c34cef89f69c0c56dda753c11e9c9873e2a291887d18a1df6ac77c3be73cd59f93eb198f2cda8a1df6ac77c6fdf566c3144fb6e94b0209b72c8cc315b766c3ca14223e036fda71a77c5590fcbe23723e27e63d1f97d58103e88991234e11226c37e72cb751dab7e6510df99b7e5f156599 (by decide +kernel))
      jl
  have jj:aa (0x1000000000000000000000000000004000000000040020000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 8 11 0x31d93043687b02f3b36086d0f6048fb36c38e7b4e09f43623edfb3639ed3a4e1bf6e48f83149f3eaaf8fa9f173db71811275cc15f49db986c47df151c21ecc88f5991cf30ed39a551d4f (by decide +kernel))
      jk
  have ji:aa (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 128
      (ab 8 10 15 0xef8ef19930664d1f49c3143151f3ac6941d6d2ad6a784d8315b908fdb73bc79ddf23e23ed29cf4a5471990c713e21ccc877dab0c56dc2244f87dd4726dcb37f06862bea3ad2957d8106e5ab3bc69d831810142f39ab3064398a050b263becdbce1b764dbf0c56acc19361936fc23f18b563366dd83304306629d6dcabe3e23563563ad473363e28656b66441a7d59960dcf51419b6ac9987794f60d2719923160d5f1e71cf1a52d6f3b3218ae58ccabe1997d5833e439e57c9b14214f1e4c53ad59 (by decide +kernel))
      (ab 7 9 13 0x9f605470b5b0e396c1947336047d9357cc198253db70f96046dce783e460b6e73d0f2be1828f86e4609dd39eb5a9e057862a1edb8dc836ddd69ce5a9e29ee79f2a38a3a0b10f24ef384f90f182db9cf60d995142be13369d3b28ecc8a38dfa52c08c39471471f164db70e5b56372dbb0203e48769c3047cb6e0fa8fad38e5b6e73d6b6ac07b3e5a707c50cc7edb84466953dcb0d5a193e5cf51d991a739e60425151de734e73d990f96dd83514ef (by decide +kernel))
  have jh:aa (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf4f9df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      jj
      ji
  have jg:aa (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      jn
      jh
  have jf:aa (0x1000000000000000000000000000004000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 8 8 13 0x6089f57c9d8d5836e4fb261b6d5abe3ac73c64d5f56c1824fb06a28462609f928ec99831473a44ec72c4fb2660cc553c044cc11d6af8d59931d643d6b5cd450d59bf28e356b59833a47d4c553c5146dd473060d311edfafe53d3b222cc8cd8cd98a29e29e18a75b4aa3837e93ab653d8374424ecd8eb1b73360afb566fdcb5fcc10cd97f6ace798a3bed2873c45681b565b8c509d3ac35623edfafe314c16640c549c79c62b4a5b9188e8b4a7e479cd5afe314c160d59 (by decide +kernel))
      jg
  have je:aa (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1f67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      jf
      (ab 7 10 12 0x1b961c326dca6ea38e5861d4706a9996ac6659353db919b013e818a114f7d5996adcb029efab56e5839dab37edcb269bab20f883adf17d5cb66444cd399926e1390eb4ddcb7c414730e1f127d2740d5b09b1a61a64f9373ac0e779cc3a8e3ce61d5b44c1b624e4fb5699bbe26e266ef91eb3218122620639c8f5ab64d9972d4f6e55f (by decide +kernel))
  have jd:aa (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3cdf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 224
      jo
      je
  have jc:aa (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 200
      kf
      jd
  have jb:aa (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      la
      jc
  have ja:aa (0x1000000000000000000000000000000000000000040000000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      mv
      jb
  have iz:aa (0x1000000000000000000000000000000000000000040000000011000000000000004000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 200
      (ab 7 8 14 0x226af881581436ad9de4dc604e78c093357c604e91d1302778604e94ddf5034c3bed59b739e81abe43c7d851c18ec983bf05a8ed59b73a661d5f3547d5cf3bd5b5146fc30e87b0234e6fc2b68788793357cc3b022bee8a262be1f71276fc3570292769c745871d173d5b4ecfb1ab37e7443a5814dddd (by decide +kernel))
      (ab 8 9 15 0x8ad05bbadb9830efbbacdb02a381de57d9b60537057db728e60d991830d53eadb9dea284e449c77ad660a0209b2264ec999832dc404db093a0630e89933099b329d9aabf90681cf6650357c6643ce73d9934d1f18743c20b28e6dd5f1cf2be43d6b66436eaf8939a643c6dd8760cef7d55b7340cdbca898ef51c745370a3ab61f69b877856cef57c20b30e08913e74b36ee86de1b7d5131b737e36efa9dea38af83a6316fc14737f188fa9f987cc366c7d5834ddcd60561 (by decide +kernel))
  have iy:aa (0x1000000000000000000000000000000000000000040000000011000000000000004000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 5 6 8 0x21b1d218a7788995b1875fc8f8af9873bc3bd377e5f5 (by decide +kernel))
      iz
  have ix:aa (0x1000000000000000000000000000000000000000040000000001000010000000004000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5f6787ccf47d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      (ab 7 8 13 0x1d619b86c77dab19b1b9462d5bca0c38c3c3ed5c0a1aa4ae86ce9c3e0f318c16c0a1e89a8eb086dcc3a3e1cd6dceb10f1d1099b0ec08c08c0a663027d98eafa761d111f60444c75ac2af8795611df1df5858161d4756c3249d983031d8143c35687ac22065cc18ed5b0e1cd306b0a1ead88181e4e943d9117330e13eaf843d6156c0796050f644eb51d4f (by decide +kernel))
      (ab 7 8 15 0xc095b15b0c540c75a9eaf844ca796b3064ed0f0a11611a41de43689ac22724ed5b1614cca78f2afba205ada71d61b95843ad4f0b08f27798687a8e0ef9d339e898ef30d831cf4ec56c744fca26051a26cd9832b66fce9b0217347cad8508793bd392662b69d87e428e818aa0808d261a1e1e4d5061a1e4ccef53c0d2508372432303028c99a77e61b51d611e4eb57df5 (by decide +kernel))
  have iw:aa (0x1000000000000000000000000000000000000000040000000001000000000000004000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5f6787ccf47d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 124
      ix
      (ab 6 9 11 0x11f26e1833a619260db73bc3243c96b0793acc198aad870410357ce7b5674d7f1e56454f06dd0f30ef2ab619153c3155b3ad15 (by decide +kernel))
  have iv:aa (0x1000000000000000000000000000000000000000040000000001000000000000004000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      iy
      iw
  have iu:aa (0x1000000000000000000000000000000000000000040010000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6797ccf47d9e4f37c1e6783ccf0799e0f33c0):=by
    exact ac 128
      (ab 7 8 12 0xbf9372d621e18693ab621e1a76dcef1a71de93ae6094b4e5ac1a972c2d6f3b4e17f72c2d677b4ee9ae67ca4e69828ee999b3540d557c39e1aa4dabebf8db8d3b9eb9b7e2e62e673da72bee99f2818eb0d518236e49ce79813e475b0630e60c34eaf98709b66c3366fc73da73a6afae61a739efcb066a8df9a71bf3362c256cb597369d5f18334e1733065ad99336afb9e34e6a5874cd15 (by decide +kernel))
      (ab 6 8 11 0xd4abe1dd1b6b9b4e21e61c5ccc3a8e4cdcb10f19951d3b0db9f551c8ab36087bce73d993823ba7043ba7d61b4524edd36dcd4b0629e7583ace5a8e37e14761cdbb4e6a55b1f534e6a58314f050b366a533454ef (by decide +kernel))
  have it:aa (0x1000000000000000000000000000000000000000040010000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 8 16 0x28e2023bdd32fe1de1833e475bce1290f95ac83583405cf69c1131de47ca796b69c73c7791f2d6c19f24edb70e7afe1f23ac2d68085ad011d6e7a2a0f8a02e7a06d38b583acc956c3ad830808ef23ecc840d9956c3ad4f2d62b67d4b5b067c93b6dd5f08a9de192758ada062e660cf9276c389da6e1de2be75849c835cf69c834e79e7081ac2206adb6eaf8db9f560cf92761d69bb3618361c73c32587455a9 (by decide +kernel))
      iu
  have is:aa (0x1000000000000000000000000000000000000000040000000011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479df1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 200
      (ab 6 6 10 0x13710f3a24dd470b99bf1bf2dc35474a8e758c39cf0511bf36f189cf51c30e19964da704d9aadf9188fa98adbabe73cb756d45 (by decide +kernel))
      (ab 8 9 16 0xbf87d8c98c9ba6c38fab3634e3eacd918b6e24ee9b0636e24e47d9b60469c51c49ca3b3628ee98af91f1d349da77e59901aadfa061f6c1abe07d5bf6655f6057f1b703149f6dc182af8ef74d9319336e0fb56ca38ad8698eb1f631474bce74d6b49ce7b3624e18adbb060e9a4ed397f1273ce04fa3e3ede764c64c26947c7db26f3b4e18a3edb757c51c0898ee3ede764c3edb757c314077355a774d275ad9915f28e60c09f23e3ec75abef39cf66cdf862b6e1b739e48a8f87c96b49cd574d815cd01 (by decide +kernel))
  have ir:aa (0x1000000000000000000000000000000000000000040000000011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf479de1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 176
      (ab 2 6 3 0x3a49b8ef (by decide +kernel))
      is
  have iq:aa (0x1000000000000000000000000000000000000000040000000011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 5 8 9 0x1d21d23bc3a53745461c3a679cc18d320677abe834c5 (by decide +kernel))
      ir
  have ip:aa (0x1000000000000000000000000000000000000000040000040001000010000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf679de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 163
      (ab 7 8 13 0x10cb32219436eeb3633669c69ca7b3233619943d3b74cd51b9075942b993b3bc3a6af853c3be47a8c60343650ab669b7219b33274d5b29e231456ad8ad8cca9e6aabe818fc9cf396704664d55cd010b9a1e3ac6e457c604d4ab6b58b5ae64ecef0fab02136b99a944c11369cafba6775033141dd60481b364ec778ee9011deb997f033269bba3ad5f0e0bba72c382eeabe8196b01d6d3b320c9665cb7757353ce9 (by decide +kernel))
      (ab 7 9 15 0x41ac083557f40c3022fe66d9336e5bae619943c74cd39a936eb9ad635234e3021991813268c4cd9a6fb8cd9a736f0db724623ed032dd0101f6648eb6dccdb72336336192dbb32c08eea066a4c510f1f634e778649a93153b0e99e739e6dd7319936e878fab0e3321f533230ee5b7efca4e34e6a4c55ad5b (by decide +kernel))
  have io:aa (0x1000000000000000000000000000000000000000040000040001000010000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 8 14 0x3247e469ca79cf3be72cdbbbaa38fb06dd8751cef1d22e61b71f91995ad275ccc0bea80873d7315b1470fb56c0e7a1edba7651cef58449cc98b589390382da70ef74c74c2e735c32e7a9edc85cc44cb9a8ee7844ddd15b1b713e89beaaf86dc5cdd37d4ef1f52e661c0ee939cf30ee9a9ec098a13b20660456d6b315a9 (by decide +kernel))
      ip
  have im:aa (0x1000000000000000000000000000000000000000040000000001000010000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 162
      io
      (ab 6 10 12 0x43c44d5f64ccd889b064ce1b74410f74443cafbf30d8dc8af8afb4efcab672c21ed3b06a78e9874df53bb058dc8315f557e051830c9b7e74d5f0c51bf3bc5fd3366df96047cc43df96a547 (by decide +kernel))
  have il:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5f6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 124
      im
      (ab 3 5 5 0x22a7480c53bd5b584c9 (by decide +kernel))
  have ik:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de1f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 148
      iq
      il
  have ij:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6797ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 172
      it
      ik
  have ii:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 8 8 15 0xb9b3266c66cc39f934d4706494f7758308799b56c43d8322a7d8649d61871a760ccdab26a4649de23e396a396b29e0eb53cf93061923363ada92761f94ec276fab529b8af8d4b9610f26efc9a960d4f454e913b29e28e326c1a8a1d21d22d644cad8b09cf60cf95143e55969c29e4dd5f3960fa0a24f8c096129e565d34ecb58eeab61d21de56cb590f3227ca8e60db7013630d47276b09f228a5845166c40cc187783eddd3eaad8ad9371dec1ac264856c56cb594f3bdf56a4c5 (by decide +kernel))
      ij
  have ig:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf47d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 86
      iv
      ii
  have ie:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      ja
      ig
  have id:aa (0x1000000000000000000000000000000000000000040000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      ny
      ie
  have ic:aa (0x1000000000000000000000000000400000000000000100040801000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 7 6 11 0x2e6087ae66d8fb2262b62b6d49a63ada7062a3e44486c89b4ae58c9813634e57b566dae6352698eb072dab2dc356d295e1a51ab454b73ac69a26a3822a898c551cd582bd4706de3f7d428474b4a3150f5cc80cad88a469e457cce78455f36fd730fb0b744c758ef95e34dab6a422ad48c54456b (by decide +kernel))
      (ab 7 8 14 0xe59ceaf840c7596e3141d6c9abecd873a0509d928bca3160543da739e14230413e2850321e62b6e1a63ac3eae0873cdbab70c8c543d6b10b9b644c758e5a2b0dd18aac9ce2512846dd592bf028628e79ceb5b5618a88b320b595f6ace90a147c10f5ad9315f1bf5adab1ab182dbb8216a0fa4f8a1445a9 (by decide +kernel))
  have ib:aa (0x1000000000000000000000000000400000000000000100040801000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      ic
      (ab 7 8 14 0x8a8c519935239ecd91506ac2063ad9b73c3324eb6e6dab662b0215b6046640fb199315cd56d813253b2d61030b766c6058719910d8e95cd871870759d2c9864cb72063ad9b6049d075b0e1b709d39ecd8d5a9e818eb604c53e5470cc9b71036a436e6ad8115b3563ad8751cdd0fb2d61f2c398aac840c9d8b999b10f5ac5ada9454e91031813e4604c931511 (by decide +kernel))
  have ia:aa (0x1000000000000000000000000000400000000000000100040801000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 6 11 0x3a66e874d993143f24e8818fb1f921e6198a0c12193a42dcc53e43a46e88f9da2765ac43c8196e62992051ccd96e4e9d21d26486498a88b32e68748454e944451c914d5ab26e8c3928b566dcfaa453b5a9 (by decide +kernel))
      ib
  have hz:aa (0x1000000000000000000000000000400000000000000100040001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      (ab 7 9 16 0x19b30ee08b98c99cf1a6c3b5234a1a9075b6e6a5cd64d5f0b71a93826dc9d1991d239ed48d4a19704ed66c66c66ddf39e34e6a8e9057c87c52cd9992b25a869cdb9cf664864ac88650f1b769d99704102a2943da737e6adc121d182db9cf6a4ed5ccb5856c3f286e45452cd874ae61d2d59f22e636e5786de1986cef81f2c0c32e085acd5bee34e34edb9cf86c1a6d5bbed49dac3a261ab1f556d5f0d335643d9b1229f566c8655b61d4f (by decide +kernel))
      (ab 7 7 11 0x5cc69d87069522ae67d56b43d5b5643521f6cc8cd9a90fb31466c629a953d81159356c3ab60ccae617343d8136ead8ef877d813e2db94f6ac2d6b98dba2608155956d0f605c10dbae629ed5b5276abe2be1b739ed48ac866dc10ed3e2db9a957d8156d3b (by decide +kernel))
  have hy:aa (0x1000000000000000000000000000400000000000000100040001000000004000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 7 9 12 0x87bf207d4b9ba6aca4e1132066490f06390f10f3e276b6eb9abe043e571b73026addf1df18743e1b73461c7c46de1b43dd344d471cd0448c551dab53d990a790f31444ca7a8e2e661caf8629f6ac8ef8c3c3651c3ec3ee1b3eeaf94f3b5a9 (by decide +kernel))
      hz
  have hw:aa (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccfe7dde0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      (ab 7 7 12 0xfb0c998e87a7653c0b57050305b9121f4fb03ec75ae639a69b5618ec9a1e0fb31ce794f66c43c8f9130e953da90fb08784fa063527596e5087d992dbabe1c140c7582bd0f0d5bbe42e7e5b71b7352e7a061933567cce7a9e7596e29e336e59df01f314a1e27d9307566c6accda9ee09a934c3cadc92886385aa06af86fcb543c7d4dc99b34dc12451117d5a93a547 (by decide +kernel))
      (ab 7 9 12 0x9450f0b5b6e08f0fa9c928b6f029f625121740a5bb6e89b3210f1f6dbb52af84a2f283adb7815993524a243a815a93a547010ba063ac2065bc5650b6ee68d3851dab34e9c8878c9142dbc0acc922a2937e43e69e056a51f (by decide +kernel))
  have hu:aa (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 7 8 13 0x3028a48a5a92222d6b98d343c664d48649d616b304304704d495eaf902a290605996ddf71cd1f743e8a5c13530d875914b56ef86ac39b0db2673d4753cb743c72cd344c0db2bc4fb7e4364364fb5243c8150d9df35237222a2246e47d734d49a6b5887d0f06990e3243a94234a16ec0912272324272dc9823e9a957cfb (by decide +kernel))
      hw
  have ho:aa (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e4f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 5 5 9 0x77ceb32644461cd38cc9126dcfb7342be53cf999302ddcd86d8736e7d86983270d9423a4b7445a9 (by decide +kernel))
      hu
  have gz:aa (0x1000000000000000000000000000400000000000000120040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 7 10 12 0x6a50f15921e4451f05ce0543c3edb704f9f557c87a8e0c74ec4e466cd4c0a27c1f66389f6dd5f0750d543c88a8e8f840c69abe0864fab3273c9f43c2bed599b34d4753d810d316b3ec564a391147d871df1df61c915cf11f69c3edb70f98efb0e72cdb8f38f9b0e6dc9f3ec43d116a583 (by decide +kernel))
      ho
  have gy:aa (0x1000000000000000000000000000400000000000000120040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      gz
      (ab 6 8 10 0x60d7343cf9051d270c0a513e54f6646285ccc093b664fb3242e660c57ca3b0e53c57c53d833ec629f2d488783ed9932460c64b5205acc1b0e7d99216b3eda931511 (by decide +kernel))
  have gx:aa (0x10000000000000000000000000004000000000000001000c0001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 6 8 12 0x9b115229114b8239c7cd4f86d931df396d596e382356d49820c09d2cd9ab074b022e64330db4ae590c84483a936d59289cf6a5152bc1ab324d49152bc6ac9161b29e5b9d61cd72cd3 (by decide +kernel))
      (ab 8 9 12 0x578c999b2d464a06066cb5abee08e0a9e819ce356229705931c108a880d9b224b76ac452e0b26e68e79cb0b76ac5accd874a296adc12bd0f064cd59f339ea796e758b58a7b266a408f94f285c164c38286cef942d5b7210f15f27ca7b26326d4b9a02be6fd93704a78ea508a78e08e0a9e508a7912e6b36698d585b8ac9b934dc11b93a4735a50db9a594422a509ab34e21943c64b6ee6b324521f3604d59930c16dce79d245236e73e1d06dda743e73e453a51f6a573 (by decide +kernel))
  have gw:aa (0x1000000000000000000000000000400000000000000100040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf67dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      gx
      (ab 7 8 11 0xe799320542eb98b9874b2673abe3521cf64cb5a1e6ad4f03ad9b1113523259357c0dc9a933239e665cd69d0f64c0eb605a7081bce73d9b04f8c939d930891d632427cc16dc305a957d7347c5ac81505873b262221d2304649a964d1f57d87 (by decide +kernel))
  have gv:aa (0x1000000000000000000000000000400000000000000100040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 8 9 0x222d385b9110b72230db0ecd86ac88b32a384fb6ee684455f0889a6a389f1df0898cc8760343e11f9161b2dda9 (by decide +kernel))
      gw
  have gu:aa (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde2f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      gv
      (ab 7 9 15 0x15f1932228f848a81b360939f31487c9117e5930d48c953ceb069b366a436c21e4459b34eef9cf6647587c8d49993243ad113a5730fca29222e9829e6d88a863864d05a4553cd36059b1cb5ccf9222748664d50d3b32649d6c3a8e1f96dc3e4ac8c91289f24366aa8ecc877ca78e91a729e75a8e88828e509f228e749116a583 (by decide +kernel))
  have gt:aa (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf07d9e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      gy
      gu
  have gs:aa (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      hy
      gt
  have gr:aa (0x1000000000000000000000000000400000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      ia
      gs
  have gq:aa (0x1000000000000000000000000000400000100000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 116
      (ab 7 7 13 0x5ac72cdb98318a6fc64c79ce5c5260d5f22973c8a51f3b51310fa8e5ac86ce599b30648ac988aad6768cd98319b1a739eb9993306af96b3754f030714b0e48a8f514b9e76894460ca7c8a66d1e8e5885d036dc945df1f311ec36dba1753df53b56b56c2be2bec194727537 (by decide +kernel))
      (ab 7 7 12 0x37e31431583039e4fa4e1c161cdba1eb987698aad86aced3069b829eafab629e4dd473064a42b643a9151f0ed4dc39e8f93757c6dce795f26eb5b3228e4548f87c8b99da1cf3b51f56c3b4b5a6ec38af97323e0fb3b53760d5900f993eb59f629e818c398147c14f27cfb20547d8356ced31539 (by decide +kernel))
  have gp:aa (0x1000000000000000000000000000400000100000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 6 7 10 0x192a795b15f27628ecd9832d69b832660bce6dcc183563049f3b5cf1f739e8f94f0a7a0643c77c605cf23e698af90f29e1428f8c098729ee78c098727ced56cc5 (by decide +kernel))
      gq
  have go:aa (0x1000000000000000000000000000400100000001000020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73cde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 116
      (ab 7 7 13 0xb713e33663a9eaf87d4c50b9a521a630e5a86283727d50330c4d8c52d5933b55f0db0f9abe5b87ccb72e6db91882d46927616e3cbe6093abe5a8c55cc0f262b6e0b981e4d37ccb73265a83c98aa79dacda720faabe0f2a4eaf94736ecd87db0e1ba13e62ae61a63ed4f4a56b (by decide +kernel))
      (ab 7 8 11 0x57cc38ccad62e661c28e26c4f847cb56fc3adb764c2514525a89b64d8757c36e27c4da4e57c40c4d84f88f1365aa8e3b43e68a5bf1733e6ef876abe5bb360b7147665bf06a8c5665b71bf03547d4c543d996dd7314707d8eb41687b6ecd9228ed61c16efb922ae620b3e6cda4e3b55f5ad39 (by decide +kernel))
  have gn:aa (0x1000000000000000000000000000400100000001000020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 0 4 0 0x0 (by decide +kernel))
      go
  have gm:aa (0x1000000000000000000000000000400100000001000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      gn
      (ab 6 9 12 0x4443ad6b11f1d22522523a5475ac6fc075b6e27dab43cdfad605b96adf8db85b89f82c314eb5ad470579f62453ecb505a89f224ed07698769c0ed2be5a8b76adbf276aca3e9c9ba04e8cd98ac99a751c4455f0eb5ad4f (by decide +kernel))
  have gl:aa (0x1000000000000000000000000000400100000001000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 6 8 13 0xcd98aadabe0a793a4e55f0898d382bdb766cc31d6af94f51ce907493957c29e13a53d5f3a4326cd9a729e62a8e6a96b062ab6ac911 (by decide +kernel))
      gm
  have gk:aa (0x1000000000000000000000000000400100000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      gl
      (ab 6 8 10 0x16aa3a1e08f2d45b85a93e2851f04487d3b5371a7080d0f6ac81a3e0890fa76a6eaf8899031b71b71daada1e57c7d5375ad73 (by decide +kernel))
  have gj:aa (0x1000000000000000000000000000400000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67d3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 224
      gk
      (ab 7 12 13 0x37ea3983031cfca1764ce796b077d0b9cf36d0f1d6a3a9e60d9b10f88f8eb64d5f075a9ea39830af1d6b5b6e01d6e7a22cd82dceb0eb445b757c1d6db8e586dce7ca2cda9e1936dce7a720b553c628eb4454708885b91153dab0afb6edf877cdba521f96dc7d515b326491151d6b0a7a22c1a260cc8c98eb66c53dab51cc19f237e60cdb99b44537 (by decide +kernel))
  have gi:aa (0x1000000000000000000000000000400000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      gp
      gj
  have gh:aa (0x1000000000000000000000000000400000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      gr
      gi
  have gg:aa (0x1000000000000000000000000000004000000002000100040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 4 7 6 0x79cdbbea1f67d43971e8d38dbc7b0f9f53bdf9 (by decide +kernel))
      (ab 8 8 14 0x23e6389f07c91551cc391e3269b860887d0f23c75b6f0183ce879bf66418adcb0e6acdbab2326372c397f0dca1e23e638eb2fedbbea2be43c1f564d1f0eb2b687b0e3569b8d39873266ad4715b22635615b64d8747c7d93704496e27c9bab2cd8c9afe0eb1593ea818ac8bfa1f7d51f57c47cad89d96b5fd0f15f2767d8ac9f508795e6ac818e89f60e895923c4d88980c15a638af7d47da7677a6edbbf21b73bc0fb7e59b061cef20623e759921f13f322a1e3edb76e40acab68fb0e23e758dc915b6e8797f7d5cf (by decide +kernel))
  have gf:aa (0x1000000000000000000000000000004000000002000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      gg
      (ab 7 7 16 0xd317349c7e41de56d6b3150f0405d14324e8c098a057cc3a263be7590f15f30e43c57ceb3bc9bb6e33251c61c9bb36a78a393710f21b61ccc82756b1b69ba4ee9b021bad482be61cef1d34dc56c3acef061b0e9bb6ec0860481a9e5fc6049d9ded498afa9f20dd66ce984050cbf2cc83c98a21e1ba315871d60dd6dc18293ba61f226e9d98accbea6a559 (by decide +kernel))
  have ge:aa (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47ddf1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      (ab 8 8 15 0x8a52721e3eac39b712721e07787789b93df97d58774cd51273561dec3872c758e59f51d662bce73c72cfa84f8573158743c8f4748e89de1f73be808834fa8638eb315df3bdab39ea38af8c53ea18afc81de8a8809d6dc9f53a5b70664c39069f573d0f0ad1aa93a0228e0d556d8703561f6dc114c3e6a9f2e7a4e77877887df573c355a53add35cc24e39e7d4d2ae6079834fa98a21e0fcc36cca4ee99aa1f23ace99cb37e3a6fa9d2a781f53bdf934a3a46e4fa98a6aa6e0a79373a46dcaf88a4ef61cc57d5a9 (by decide +kernel))
      (ab 7 9 13 0xd2a521df19974d0f3364dc6fccd8a3ba6c39b722908a5f51f51e4ed01e4c58a40eb8343adf58a4e90d5bea8a48195a94b2214f26efab52afb2645210f9733a4ed2191731d62e6fa9d294b22e78d488f9030b993b2068a4d4bea768af9733562e62bed59cf864d54a57f (by decide +kernel))
  have gd:aa (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47ddf0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      (ab 7 8 12 0x6652721e24e43c3eae790f3bd8706650f1a561d3b30439e93822a779a543c0f973cef49dd309f06157c39e9d9de628fc8778768fc8fa87b4a3ee3b47dc778eb1e73ea73e1907d74d9949cc15cc356d28629d31f31f35ccd5b4a60a6e34a2be0dba26af93e6286acf99da9bb522e622618e4d8b5a2a18edbabe3e28644560d3eae781f56b3057f (by decide +kernel))
      ge
  have gc:aa (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      gf
      gd
  have gb:aa (0x1000000000000000000000000000004000000002000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 7 7 15 0x879b73bc3f2509a93b441a1d3416d39b71f2136cd8c89d6fc906b9e4e90699248a8f5a93a473c9b8608eb39e22a1d275abe2521d63ec354ef73d5b64414f0d39b77e50c9de0fb18634c3cbf29b9d28aac234e745a92b40a7bf2322322e7c3274a2a3040d39de4dc9d584f90f96a4c5 (by decide +kernel))
      gc
  have ga:aa (0x1000000000000000000000000400004000100000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 119
      (ab 7 6 10 0x37e252445d36046fc665a71bf1993f23161b3a6dbae63a61d64445cd993a6db90b81da3757386ce9b6e21b3a6db98ad5abe30228e74cdfae63e63e63adbf58458413a7c8ac9393b5c10dc98177c3ad5f0c31a64f98aad87cced1bf3a656c9d0fa2b61f4c544587 (by decide +kernel))
      (ab 7 8 13 0x1bf3a41291d6a79d2e99611d318a8883e66acdbafe1daa7ae636e37e6ac27476ac289844ced53c4e4dbab636e7ccad88cced6ad7f43c37e9d95b24513b0d3a8e3a49d18a7c851d613b43029dafe89b0e1a63a462a22e085fcad9133143a46e8c51d6948664dd11331559102a1718a6dd5b18736edf89c8698dba06bf862a9ed59da22622656cc54455f (by decide +kernel))
  have fz:aa (0x1000000000000000000000000400004000100000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 5 7 9 0x13a202ac8ad8814df9f3705730dbac23e6a39bf4ecd59da1de3a511 (by decide +kernel))
      ga
  have fy:aa (0x1000000000000000000000000000004000100000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      fz
      (ab 7 8 11 0x39eb0a264dd8709bb0ead887d876ac44cad8ef26edf8694e79f96fe3d077d5b08abbe898ef1c14dd87072db739e276df89d9cb6ad610c54455986456cdf8db9bf3bc2b57f1bf3569b8e58b9b7e30e2fe3e69ba7672dab695d1 (by decide +kernel))
  have fx:aa (0x1000000000000000000000000400004000000000002100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      (ab 8 6 11 0x14729e1da1daa3a260c54323b5473bc3e48aca79da3f2808c50ad19218782ce7942314ef56c31434ced1929b81de8792772c66c375b718a24edfabe37e74c62a6eac851d130628eb51cef2fe24e3acbf8d39b739e7787790118aaf876873dd34046fc98d0db6e778c543d5b15b10f1a686449dd34047ccc99da0e7992ad8618619d6e998a9ba7603246993a75a2616a324698324ad3ad5b0455f31a674a6e1f13e613a75a8e0c92b55b3bc10e7ccef26e34e73d5b31511 (by decide +kernel))
      (ab 7 9 11 0x8098726edf83f28a8fc9d6df9f16dc1153e5271cf10da02c3a1e22a314e58ada76758274628d36e434d3b09d09d18a9d9d69b91174c382898e7a9e3823155b0c54dc37e74d4f2fe1d638269ab640c36e7055b1b951c43c704d374d130eb4dc3151157d9b (by decide +kernel))
  have fw:aa (0x1000000000000000000000000000004000000000002100040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67d3ccf67dde0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 8 8 14 0xfc8e0a761c140c5fc3e2d59deb9880c80d733bd870878ef61dcb10f0fb1f35cd7f4eda51a7031c4fb4e6fd99016e80dab69c44dbf6657f33619244db757c6dc698cca76219665cb43c3e680c34c89b9687b0eac8406d5abe10118a0c5143019ded5a8e47a6fd810ef29e3828786fc21c8648f14f27de70a7bce6fcc76655f64c43c182cc8898d5a0622a7d90e10e62abecd80a17e50f2e6778815810fb142fcabedb87d90f1dee78758d30e089c8fa699019cf5ccfb0b51a632423c1b72b90e87a260c921e4447cc649f656915a1928e456db942314ef61db9 (by decide +kernel))
      (ab 7 7 14 0x416c0845460a1e1c186cb99d6db872d0db02694454e5b0e1cb43c75b6eac8705b9222a783bd933321a63ad7f4ec44c57cc39de063b7e332865cb077b4ae8a76bf816e898db9dedc8dbb965fd4f6ac1b943c698dd53c0cd94281abe61c3e68aa1e142758c90a7b2629ec091534c224d2ba2898d2afe356396db8d2ae62e634d8710f1a6142d597330e455b93bd47 (by decide +kernel))
  have fv:aa (0x1000000000000000000000000000004000000000002100040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 6 6 10 0x43cdb8778c5396d5ae639e406ad8315c139e15a1f462ab60fa314e7b56b9b723269d83e8ad18a88843cdf844c75c32d583e2d595e18a759cb745730bfba29d8568c5445a5 (by decide +kernel))
      fw
  have fu:aa (0x1000000000000000000000000000004000000000002100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e4f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      fv
      (ab 7 8 13 0x3363024ece5861c4ed0f6fcef372ccab63021811994edd31813323eab219918134c44cb98ef26e49df96fc6655b018269b3293ba6dca020c397349ce5889abe396142d39ab0a16fcef5641737e49bb7e1131de2e693840493ae63bd0f26efcab61132029393774db945453c40cb9afe1870eb5cc610f2779371010eb5fc374bf85743c30c698eb4ddd314f1031d6bf8d59a53bc34c75a6ea3872d3b1cb3bc34c88a6e2761ab8a55f34ae89b956cc5 (by decide +kernel))
  have ft:aa (0x1000000000000000000000000000004000000000002100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      fx
      fu
  have fs:aa (0x1000000000000000000000000000004000000001002000840011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6797ccf2799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 105
      (ab 6 6 11 0x15b2b46287955b0ad0d528462bcee88af9cf7d5ab0fcb32df87e47e474beaccba60fcc3ed59d337e56c86c898e99bf1d33a5277d59b0f39d13ead582b5932b615b22b7e37e2b6fab3674dc1 (by decide +kernel))
      (ab 7 9 13 0xcd88f5b70c523d2b5d35cc1d2f382b472cfa9d263b561bf8348fdf50f39bf3a63d6dc0bfa036fce59933ea74a4eaf83ea74a4e3f218afa98ecda263560e927293b7e1d23269cbce1e70939d2d5874b7e808f39bf6dc6ac64de737e9cc1a7d8509151990e97e63d1e702dc4fc0672ce96ac15a2d46290198ed58ccbceb98f39bf332c98e0879d730e5b56396f38cc9c16fd133a4375d3079314d58343f273c899d20f2629c17d50f (by decide +kernel))
  have fq:aa (0x1000000000000000000000000000004000000001002000840011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 117
      (ab 4 5 6 0x1ba0f20f22b98a9c9068e083c88787915cc57d4e9 (by decide +kernel))
      fs
  have fp:aa (0x1000000000000000000000000000004000000001002000840001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      fq
      (ab 5 8 8 0xcc9730db9ab27262abe0f940435451ce945451cc509cb7e1c16fc704fab56cd87e63d664454e93b5b9 (by decide +kernel))
  have fo:aa (0x1000000000000000000000000000004000000001002000840001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 5 5 8 0x629473a66fcef454454eb0c51d33bcaf90f10f3adf5 (by decide +kernel))
      fp
  have fn:aa (0x1000000000000000000000000000004000000001802000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c3e67d3ccf67ddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 6 10 0x704cc83ed994045cceb0664779aa80ab233222a3321ba40a62a72ad8cc863ab63ad736dc354794e09a60d5704dd076b825685689f07b0ae27cd308713e8998ad585cc49cd340475ba6e888982d469a023145cdd3665f5 (by decide +kernel))
      (ab 8 8 13 0x40430e43cd51113ac8197347a8a5d106e8c544c759e70509aa3826e8448790fb27cc56ace98704d51c13a456874a063ace9856893be67d874b0e0e9202d2ae6dfc1a08089f6acc50f2a722e640c7e4416e08ef8c4d54041a640c75a720705f344d992b410344d991d62063326aab280c1adf86292911308f5996fc49dab34c6fc705ab14714744d991ab1130faf393e15a3143ea7281a02e881a640c75a020eb6fce9b82cd816e8183e476a4e69a023142525647c98a75b561011d6b98f3a2674db77d55f (by decide +kernel))
  have fm:aa (0x1000000000000000000000000000004000000001802000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 6 8 9 0x7d443e8f4d507e4d31d719bea80827dd11137d4c50ed18a3ea0ed6acdf86997351d0120d3ea62c161229738347e63d404744c587d99 (by decide +kernel))
      fn
  have fl:aa (0x1000000000000000000000000000004000000001002020041001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 98
      (ab 6 6 11 0x1b90d32290d3704d52053bc18415a778f2afba23723accd87d8dc8578eb0f294a1edb89db0e372e78308790818c21e4ed57e0d06dcef1e721f6dd0f10f1a62770f9029dec3b8236e1843c8e99b73bd5f22973df5 (by decide +kernel))
      (ab 8 8 14 0x10688c55f39e46277bea9487d83822e677b7e73c6e4665f557d031872be7d96a2be079db96acfa9bf336af8d599b09dc164d8df8faa38225e53eac3b823eae79a676837ecd9b749cd28db99b07da0531c41a878fb2bc75840a93c1669b7e30e66c336a39876fe297040d330f069d13eae0a763323331e836e3ad99704704455b710336eccab20af13618724e448793b5c166e0d04a26fe0d665a504d8893e41de3ae0504d88995ce999b8a529705d108c599705f557cdd (by decide +kernel))
  have fk:aa (0x1000000000000000000000000000004000000001002020040001000100000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3dde6797ccf0799e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 233
      (ab 5 7 7 0xe5b0e36eaf872d871cb3beafa4e0b995e3ea629b60fab0ee099934d0f0a38c9a4eb9834d2961cef (by decide +kernel))
      (ab 8 8 15 0xdfb0e1c14a59b1bf23d66c77d3b396a38d58df9ab0e79bf40dc139637eefc1611366409b2523cb8314b36af88998712912944d993962e60fcae7158f6ef8cc9c123c6647d43c27619b7052939eb9873d7349c15477c7909d9b98ac7d43c3563971ec162294623cb361421ab093b7e77ce7b36e09b71e47d421efb8dfca2cc9df08abf2814fab6e3e86e4310c262c56af88784ec7d24e69b0e4f893837ec9abe37e73d7351c20664d5f2e6db8e59b937e3be252df822a34c7d18a6fe0b6e62b61cef (by decide +kernel))
  have fj:aa (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3dde6797ccf0799e0f37c1e6783ccf0799e0f33c0):=by
    exact ac 128
      fk
      (ab 3 6 3 0x10f5643153b (by decide +kernel))
  have fi:aa (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3dde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 86
      (ab 5 7 8 0x2762be1f757c938df9defc9d36e4664e792b8df9defc834d0f19949c61cef74d29 (by decide +kernel))
      fj
  have fh:aa (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 156
      fl
      fi
  have fg:aa (0x1000000000000000000000000000004000000001002020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 0 1 0 0x0 (by decide +kernel))
      fh
  have ff:aa (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf6fddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      fg
      (ab 8 10 14 0x1cb3b44e456841a6e8eb4e422a834fa9d24fb6e94b5604559357db76fc4ec948db99b3727488a8c51cb1cb6dcdf99b20d3eae0a529c875a22a3821c4f8dbb961d6744e59f50e89f53965b8eb6dc18e41a6e8eb6dc9f4a441a7d4dd1d641a7d4ed57dab08ac6388162b15a75abe3bdb76fc6e419b3a6298346946fdf98f46944a5cf0f90939ba382698c539e9493e9c88f5b937e1423147447d4e4ef0c50c526c315391bf36e9d87043b5ab8a51e8d58508e08c52be6eb6e18edfc1a7d5298ad471470d549c0ad4a52703e4faa7672c75a4e0ad4a62b51cef74d01 (by decide +kernel))
  have fe:aa (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0ff3cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      fm
      ff
  have fc:aa (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 167
      fo
      fe
  have ez:aa (0x1000000000000000000000000000004000000001002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 6 6 10 0x6acd340464cdb9ab31437e6ad0118aac856851c9d1ab3a613a27dbf454e91148e97d4c56e43a41ab564dc8ac9b974d011d21936dcd5875ba6629aa9d88a84ed157d511 (by decide +kernel))
      fc
  have ey:aa (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf77ddf0f73cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 8 13 0x1275ccaf83143eabe07d56d734e44e43b52704fa4e0d50ed0fa1db069821da4fa4ed39cb44c4a41848987d57c43ce78949cb49c3b4758768faafa7281822621c4dabe73ca111511e9f556d0339e3e83e9820fa3821f4ed4e57310322a16a3153918240674dcf4ed01 (by decide +kernel))
      (ab 8 9 14 0x74cd31d680a4e43e6950f1d3113694ef1b706eb4a878698e09ba3a2664db89f315394ec888808878adabe09f3b4745069f54a433687abe9c8e795f0c3a1e57c779cf56c18e6ac6131443c43c939dee989391ea1e063b6eaf89d9de47a878d3b9ead849d3b74c7d07781f58707d6dd0f075b6e1f62be73cd31d6cda4ead877c551da24e1d11f969e3d3ea878fad589d84e89d9f51f52774cc109f1cf4a441a7d52943c203864fab561d621e4dab6af82be72d0f56c9d9da10cb5627643d5b3b47d4e50166573 (by decide +kernel))
  have ex:aa (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf77ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 5 7 12 0x74d730d5857cdd0fa0d31d657cdd0fad5ae6768b9876b5662a724440afb5676ae6076b323ad73405a5 (by decide +kernel))
      ey
  have ew:aa (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      ez
      ex
  have ev:aa (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      ft
      ew
  have eu:aa (0x1000000000000000000000000000004000000000002000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      fy
      ev
  have es:aa (0x1000000000000000000000000000004000001000800010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dfe0f73e5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 229
      (ab 6 9 9 0xaf9361f462a061821f57317311302855f6dd030c54dc40c4063ae055cc40c4ddb744e193b449c74c36e76a3e445131b740c6dd737d561 (by decide +kernel))
      (ab 8 8 15 0x61c61c30e6ac7a80ab60888c14ddab12916116a898eb0448a13b43047d3a680c759b6b9b4e10f026c18f069f12847c47d8ad0105084d96a6e87d4e488a06df8d382d4ed0769420db4047d3548896103e89b36c4a4e89f527cc540dab056c3edab050b6e1031d7159df406d59b676b4eb9abe1011da40d131d33ac182182284f3ae676a4e0fb49d2907d50144c47cb984058144c44c4d84dc9b4e5031f66e87d8eb2066acc5101b0216160488a2608f13e2023149b4e4888d5ac281849df339e103585e70d518211228561202315ab5cced57d9b (by decide +kernel))
  have er:aa (0x1000000000000000000000000000004000001000800010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 7 11 0x4d9d30ef39e3b4c394222a3e9aa1131cf5cced1f51f4c10778dbae62843f2f383e8a16acdb881c32e591e9376fc6dcdfbea76ac20c134c758899871612229b815c3d9f64dd033b4c5 (by decide +kernel))
      es
  have ep:aa (0x1000000000000000000000000000004000000000800010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67d3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 204
      er
      (ab 6 9 11 0x43eaf8e08c54ec35444d6172c1da315cb101080929354dd0fb1d61aad586a91174cc50e7ae6276b091103964496a3e687c9b4043e706a1f3741e4c54e4ed7059b (by decide +kernel))
  have eo:aa (0x1000000000000000000000000000004000000000800010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 5 6 7 0x4e44ec6dc8aae60c1704e7a26b08508e899b39662a2227630440c9d902a2918a76a720afa0634cc5445f5 (by decide +kernel))
      ep
  have en:aa (0x1000000000000000000000000000004000000008000110040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fffe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      (ab 8 8 16 0x1d637e6a4ef0a11472033bc89b7e142cd8e7889c3ed49da19b6a4c50405bf0ed0ed87dab07d8273189f543e76a3ef98fa9013723721e4c586d9b1f51f586da934c0d2c16df87e4fa9df382c08fca1b69488b366a4b544c0d3404704d2a266a91174d5f19911f0c53ac9b92786c6ac47d011d63bc6ac888dba3e3bced44c49c202939a622211e80a2618a75ba6d38604ef011182e310e0a3e43e1f3f2c09a61ab3246fc2259b22a69841718a1f245864b543d133b424e8082dd133b447cc500f701a1b2860b04e4a13563318a779117d5cb (by decide +kernel))
      (ab 5 6 8 0xed6e43b51f22220b454404dc91151c182768eb47c202698e7a2ae9abe1a70b519234dcb3b5ab (by decide +kernel))
  have em:aa (0x1000000000000000000000000000004000000008000110040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 7 7 13 0x768c522a6d8eb1a96fc10144c3728a90118a77ab63a66acdb1d61f60d49a6ada3e20b36e1a536e47c0639ed4ab6778eb1a90ef1d6db9a544c44c6d8d30c53ad373b5a71011373ac69cef10f11320b3bd4734a18a46248a3ae19695373b5cb (by decide +kernel))
      en
  have el:aa (0x1000000000000000000000000000004000000000000110040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccfefdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 8 7 15 0x28e47c9b8dd66c1de8a83ea021ba4dceb6fc74c374808c510ca023eb4e3a6e5b321ba20237462abe2223adcf26e2be3960ef82d3b0dd57db719b73d997d4372a3822223d3ec8890dc3eadb32afbce6fc20231477b96080c32e598121f21f47d9b1cb11ea39a957dab1cb2763e23e2d58864fa85091ee58508c96e59957db70d31f140c2dceb0192286193e281b6ead84788c55b47c11f0185088f8acef060b6e0ef865a544dab69c2193eacdabe3ea9d8fa93b37269d5b352e78f38d29031d6d38628c16dc864fab9e44411e1b640c6993ed390ca3172dab4dced (by decide +kernel))
      (ab 7 7 12 0x1bf023e036fc6ddcb07d1cb23147adfa8e1cb40db756ced0a10704b744c698dd18a3727d5cf51c1d68f8fa85a8d33542842dc893ec3ecdd08f9a63ac81879ceb7d4c50e09a63eae7ba6ad8e78698eb0dd1d702a8e40a39e448dd3eaf38444d339ee9a26af86e8c54dd9b (by decide +kernel))
  have ek:aa (0x1000000000000000000000000000004000000000000110040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      em
      el
  have ej:aa (0x1000000000000000000000000000004000000000000010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 185
      (ab 8 10 15 0x1cf3521f673d9b081ab63acdf906a1f45214231479c3568650321ea396a4dd99352cdabe1c166cc3a763821421012d43e9aa19b79c23e73c9f21ed5850ba694b32d38af8814df9b721f136e7abecd86644fb5666c2d50369c9d823c3eb321f2356cdabe9b8e89f56a46a41cf57c665a747cd48d495f4dc3e93e15f3360fae5b321a5352df83ec69a76332fa9a966dcf26d010e7a8e56c372ad9cb20677840d9947c2becca6e2b61b68f8db9de9d8e78faa3e30e77b52629da0fa73d11 (by decide +kernel))
      (ab 7 9 12 0x396c388c42be5bb8269b3630e1a6cd9365a874d5f0699278c5148e0a763320d385c34df30d3814e9b82afb366e81a6af9cb0d34ed870d30d30af0f89d96e2263ec9b93b20634c9f0cca060f275874dc10f269abecd98a2296fc09b57c9bc6287d14b36e7911 (by decide +kernel))
  have ei:aa (0x1000000000000000000000000000004000000000000010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      ek
      ej
  have eh:aa (0x1000000000000000000000000000004000000000000010040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      eo
      ei
  have eg:aa (0x1000000000000000000000000400004000000000000100040001010000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      (ab 6 7 13 0x3bc3bcbf8e90b99de75a8e1d634e6644ddb735277ab61de47c07791f64c605cf34d470ef43c43db756c3a46fd9934e21edb8f39b73e63e669b52bf8db9934dced03249b9de43c4dd0317f39e604d356cc5 (by decide +kernel))
      (ab 7 7 11 0x40c3f20ef7e58786cef9a6d38c883a59169ceb11320620674856c3b51369cd318a39e0792b45fce969ceb66c30e778878f9a6e66d0317f326336c08302768f99de1f462ab6c39a63223826a57f1de75b9623e13774ca391f181314d4b9623e2069b91366c11f26e769b633261c1e4ad3bc30e77869c690fa66cd49da698d498aad853ce93522b63b447c1e55b53cad3ad5f (by decide +kernel))
  have ef:aa (0x1000000000000000000000000000004000000000000100040001010000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 250
      eg
      (ab 7 7 13 0x28e1f237269cef56c47cad856a6e2e615aad9de51d1510328e4ec39666cd39f2ad98a07d5ccad8b98f92b63adb73361d218a7c8b997f26e44c8649b91334dcb11366c0c53e4d356c34c8f9d6a3856c3bc748c551c18a87a6e18abf9f29d8284629f2276315d16a4ed (by decide +kernel))
  have ee:aa (0x1000000000000000000000000000004000000000000100042001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      (ab 7 7 12 0x3ac6fc79d9b1f56dd5b11f1de4164670f9b756dab57c1ab23d5f10f15b34c75b7e1c11a68991f66c66dd115f382382cdbeaa38778639cf0eb6dc73cc99b70ef1f64ae47b0db6ecca1ead8cc90fb261b93526659369c7d47d581352e78878c11f573c64cad98e3adb747c664d48d4b4a19943c314eb6dd37043cc764c758698eb050b7287b82191994fa83e4d49f57ce451d6e7a8eb986aca3a0634a9b8e09a934d7f (by decide +kernel))
      (ab 6 7 13 0x5cc7797f24e4ddbf23e13a3024dcc50fca02315b956c274604c551c15f1814dd016fc3327cab639e39ead97f3242fe0cd95f39e5fc9bba64e856c9bb3662b02664f951df5 (by decide +kernel))
  have ed:aa (0x10000000000000000000000000000040100000000001000c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      (ab 8 8 13 0x87c87834d133adc121f1d63526988f50fab6afb5643680c3144630d8878d38cc43c818eb87d1f56c73c40c8c50fa1e3ac6a4d37051366c16a8f887c361926191e9151372dceb1a60b715e6d8ef1d66ac15a46274a1f3e6878d3053ca12dceb2330d595f0f8d31d6d4b8289b0e26e332e5843e47b327cd5b1930a17ccdb1d60a156cd48eb6ac15a1f5393520e92191ab2bca12453e68786ada734d1326ecd877862a6e1131de50ab620643c69b530f835250a264dceb70443ed58fa8478a118a1f61f56c7d59b06495a2847d4c53ac865a973d73 (by decide +kernel))
      (ab 5 7 8 0xe91d32e618a9b8a793766d8108f6034663bca11d231587 (by decide +kernel))
  have ec:aa (0x10000000000000000000000000000040000000000001000c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 220
      ed
      (ab 6 8 10 0x1a91a957c4e8c55cc1017d59b089b368a87793708193766df5314e5b020d31034ddab069a3e1de36e705ab44d8719b1d64363ada55cc21eb98e09a50d2c3287a261a55cd031a54dc704d317319334da972ced (by decide +kernel))
  have eb:aa (0x1000000000000000000000000000004000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      ec
      (ab 8 8 15 0x18174cd597340474cc50c0a0222a508dc9811b71e4c556c2026a5d30dd18aadbea075b4e8f88a8eb6040870fa8a8508c91824dceb47d9318119319126e75b6eb9881830475b226a51f060b6e87c7e54f35277815a285a743e8a8c89d66a57326ed5821e23c66d3787d990c919943e2264dc879189923ec06db9a90314f93ea356d4833243c3ecdbce21e2846487d8a11930fb6ec0823c3e9a600a1192db8faa293f30d9864786190d9b61927590ec99a987d1f0649421b63248f11536e7cc1a61b1f321e3ac6490e5682dceb21e3247d44d8756ced (by decide +kernel))
  have ea:aa (0x1000000000000000000000000000004000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      ee
      eb
  have dz:aa (0x1000000000000000000000000000004000000000000100040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      ef
      ea
  have dy:aa (0x1000000000000000000000000000004000000000800080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 8 8 15 0x4047785a85a9aa8f87d4e90b56653b063a3e2176fc72ccdbce0e7b6e85dbf3ce74d4f21f2d421933635656d993748a9aac8a1e356322df9f6b98605d306d9b747c6fd7305a8644ccbe657b7e9d88f87052730e6a58166c6dc15e939b7604d4820d604b579c79caf0af49d9911f61dcb3a460a261d21811f52192270689b6650135447ed588f5010b54e4cdbea27232424e6d93e0c7326449993ea80b7e15b1421997d50c91e26cd51f522a4fb22272d49da8181cb7d51f44c6fcfa87d5cc18a354ed40ceb (by decide +kernel))
      (ab 5 10 14 0x3560cd85089b396ccb7e6ac72c66433306b3672c9d89b3f2df9ab2d423d53cc3bf2e9a02314d5 (by decide +kernel))
  have dx:aa (0x1000000000000000000000000000004000000001000080041001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      (ab 8 8 14 0x14f1ab08911e1f24d8eb79d732b632256db714f22902064489b404b50c9a026dcad7055b2e6df875862856a2a18a7599b53c1de628629d640a23f0f8db9de8aae61152b462ab6dc86a49f1b718a4d88c514c36cd86fc8919318a4da7618a7583366dce5a8e42edfbee452e78c51bf3bc374e784f8d491273d010892311e5b7022a73cdb2064388a936cdc3e15a0ae629d68fae61936dc705e739e3ce3526ea3e18a75862a06a783825a9363366e86e48c4e78cdc3e85d03704ad0610571e4c556df5 (by decide +kernel))
      (ab 8 9 14 0xad90104483ecaf1a6cdab6044beecd99909f0fb1997dc9b5cc3154f19b3266ad37404f914f1cb18a07918b14b82ad88a8314d31d66eae629e39674c1e4c50699de37e6e834cdd229114b26452c395a77ba6e0ab622a1c174c1cf31c75b6edf9bab9c1a0dd1d637e73c332a38b739efb818e6a4db3751f1d6809148d4c66914ef5cc6646651f1c119330ee98666316dcef0db0e09a64b28a4db1b73bdd337447c818ef1d61e4c556c1de3746286390b8e08c579ce7a1eb99b63523823155b04063118aad86e8e99cf3154766cd31bf3ad4f7d529 (by decide +kernel))
  have dw:aa (0x1000000000000000000000000000004000000001000080040001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37e1e6fc3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 8 12 0x1bf3ce18626c791bf1bf1e744cc8a3e3f20c726c8fbce47a23e23e23e6393706b7e80ae61e71d6c883c98a41a1871e43e47dc8f89b41a3cb7ee08fcb3280ab61ab70475a6e10131c436fc9cf43c41a7d4e91734043a480b826984a4a39d228ee09373ac1da2b6808c536c2b63c8348ad8f2808c534c4dceb6ad4f (by decide +kernel))
      (ab 7 8 13 0x3a232477c72c7d5c13be4da0232275ae63723241e4c51c13be3be6e5874055b0e08e087d5c136d010c915b36c7598af385682b4793140c51e4d320607d1df18a3ca3d56cdb405d10a38ef40c3bceb72d4f26ed5837280b821d6252778e09f50f209b2297d52913b09d36c7d49b1e51f26e80b221d20f24a46655b40427456c51ceb2b5c153dbf (by decide +kernel))
  have dv:aa (0x1000000000000000000000000000004000000001000080040001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37e1e67c3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 219
      (ab 6 8 10 0x1731de94b224dc404f88c953c14737e4d9068f39bf8ad1f5cc3bd5b1914dc47c404454a156c73c6d880c7a81a9e638748c90749912b453cc51e4eb (by decide +kernel))
      dw
  have du:aa (0x1000000000000000000000000000004000000001000080040001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 233
      (ab 7 9 12 0x44cad94f0a795b61cef4a40e0ab68f98e07055b31d2953c15a69869ab6c3a0217329e2e64ddab8a429e74872e29069a9e3ea41a914d311f26ce5ae6fca02056cc77e5b701e4a795a72e29704ef4a54709493704e9de0c730c77114a3d0d37454f21c47a5689393a3723e93e29e22a9151f1cb36e7786ddd137272d2726d015ccc9 (by decide +kernel))
      dv
  have dt:aa (0x1000000000000000000000000000004000000001000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73d5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 106
      du
      (ab 6 7 9 0x2e61156fd4f1e787c37e6ac202df9ab53c8a9da3966ac53c53db76fd298342e63cea79da1d38a46fce9ae645239e79cd31e7452878f39d344c6fc629a93ad4f4a5f5 (by decide +kernel))
  have ds:aa (0x1000000000000000000000000000004000000001000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 156
      dx
      dt
  have dr:aa (0x1000000000000000000000000000004000000000000080040011000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 156
      (ab 7 8 15 0x3e8815b711f3ea3ade70af02ba1e3bd14bead589f1b7093c2e6ddab1f579c34c9f72c64c1a63ad476acd49b76fc35714b3644810e23e3ec7593ed39bf3966a426d0f8fb66de734a1360c621cad09b1b65b88794716ee58a38698eb79c34c75c2e1f61f475b4e4f84789b10e3ea3ead393ecd9a96ac36c3744f9f6454455031d6db8f22297d5cf (by decide +kernel))
      (ab 7 10 14 0x45406fc9b396f3c327d50135236e31c452fa90ecd87d50136e6a4cd93e07d28421c3e831c7d1cb1bf3970c99b1e49b404d51ab3ce3571487da4e34c13627e0d3ea06313e21e0d3ea4328ab6e8195ac986fd151d647a91514bea6a5cf (by decide +kernel))
  have dq:aa (0x1000000000000000000000000000004000000000000080040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      dr
      (ab 7 8 13 0x33273cd58cd820d66df342edf860c6222b0d9a921c304d48fac9813e66e29352c98f20d4847c87986d58dbb7e608fa0c1115182cd8d4b9e4d84d8fa1e786c4547588aa8e2313bc7dab6db87595b352d59cf2b415cc51e539 (by decide +kernel))
  have dp:aa (0x1000000000000000000000000000004000000000000080040011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf4799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 106
      (ab 8 9 14 0x1ab043d933bc81ab6276186ad9036dc44c4d8c99cf1d313613e26dab1e4d323d4521bf64cdba7672ce92061036dc2b68183c9a6d5830d0f0c32763964d98e0ee1e4d364cef51c206d39a50e9830a1e6e9156ac053c6137453c7943d3915b40db706983ca2640c8a50f79c40c0f231c81b8272d4785c2b61ba8f94f31c79c0e9374798a50f66c43c40c13a8098f0e82751f10131c87c5210147c274ef85dd310311f11f56c2b687a9e63b6ec9880d0b84e514ab735beae79b609c90c8ef51ce78f6508791391f4eb (by decide +kernel))
      (ab 5 8 7 0x779ba0ccb3718a3d4527483bcdd09cc628f4e7a293a4db (by decide +kernel))
  have dn:aa (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf4799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      dp
      (ab 4 8 5 0x22a32607964cef56c56ceb (by decide +kernel))
  have dm:aa (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf7fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      dq
      dn
  have dl:aa (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 192
      ds
      dm
  have dk:aa (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      dy
      dl
  have dj:aa (0x1000000000000000000000000000004000000000000080040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 8 9 12 0x3bc35277a9e4dc6dce79d308aba644c3ce15adfb267599b53c455372ff0689b97f14f3ac2fe4dcad352e9bea26e36e29e85c69a2a21e61c7956c5cc3723cab6182182ad93e1a613e3cb362060f20f2818d356c30469a264ddf53b43f285c37e74d932b48f436e1f73d7313714f40c2d4698818d34dd3b7d4e90a7bea0e90f26fc3a5472b68a81e55b22628e74bea569d6c88d4856d0322615b40c89bea13a744fab023ead48c221e604e88878879933bc818d33026a5f51f4c5 (by decide +kernel))
      dk
  have di:aa (0x1000000000000000000000000000004000000000000020042001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff9f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 156
      (ab 8 9 12 0xef0e0b7e73c15ae09a67686481069f56fce7b82699baa3815adf9a63ec34cc50e09a64d8814629a63edcf0e08c564c225cf13637e2244d9cf34d1f3b59b0dbb221f6cc87c8c99b7077a8ecc9aa0fb37e69ca395a33234e6998a76b821f11154a475c2e0ed1d6d3b32d283542d428ec89a92b4644d498a76b720e0cd6cd848b35a5209b18a8f8ef3b591332fab9eb982d4629a61b66a8fb1f221e11e698478938e083eb9e478c56e4fb0b51b61b6628e7840462b8210118adcb9e479a60b540415cc503cb8273cd326d1f3b587 (by decide +kernel))
      (ab 5 8 10 0x1a6878878df9d339e69a023ac74c34c75b7e77a520cc9cf1cf1df43628ee991f7e4d340474dc166d81 (by decide +kernel))
  have dh:aa (0x1000000000000000000000000000004000000000000020042001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 6 7 10 0x39e10f23e3bd9910161cd508fb3235234c2bc5ba0d1cf18a47a062064da721821f62313ed0310291240a4789b231704d34e424e7d9cf0f98c53ed030cca1939e3bca135529644ed (by decide +kernel))
      di
  have dg:aa (0x1000000000000000000000000000004000000000000020040011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf6fdff9f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 205
      (ab 7 8 14 0x73ca7914a1e3a693837e3cb8273d1f1d614f49c4621b753c7948fa1b27ce9bf293a023146fdc16046acdb90f29e3ea0c349c3eae093634c759baa3843856b2622443ca798a19351c9b08f1a92bc51c9b09b1ba3145690e1ba3149f49ced1f51a942e0f2629dae786fcad0f22021016fd1f8c4314229704ad47c23130e698c523c2248a461c795278c4ad0793142b4c39368f9db0f9cf118a4e73e3d19938273df560539 (by decide +kernel))
      (ab 7 7 15 0x44cd329e1e74051f056ba6779cf0568c53b43ea1bf2b4629dae09a61cb6441d3354a16642d4508eb6940d5069cc98f256872c79314ed34c6ec6200a13bde70ef74d9369c1aa112769a6dfb2314b821f52b41e4c51f569c705bf73d7306ea261ba31415a57a021278f469e4573cdb0c30c90c33147d46aba6322704f98f9beae795e7783c86a86e91f18b0f823dbf08f47c6a9f5405c11bf10118ac09a973cd361d39 (by decide +kernel))
  have df:aa (0x1000000000000000000000000000004000000000000020040011000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 6 6 10 0x938694939aa818eb0405d336c75b0e0c536c818eb11f1f61992b43ec3c98a819da3040d2cc8808c50508c56052736c11ea1926d994041e4c540c314eb3559b (by decide +kernel))
      dg
  have de:aa (0x1000000000000000000000000000004000000000000020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73e5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      df
      (ab 6 9 9 0x202b98e0a061365ccd3076a261393b4d35fc17347c9b8698efb325fc08f2fed5b8314a069cb4e19330e73c73c3eab98fa9a6e095a0d3604c53b5b9 (by decide +kernel))
  have dd:aa (0x1000000000000000000000000000004000000000000020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 157
      dh
      de
  have dc:aa (0x1000000000000000000000000000004000000000000020040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 7 7 10 0x87c796e4ef1b93ac3ec9b849c75b4e0793b5f53bd3b19b0df89f1df13ea38f2698699f60d369cef4a443ea381e4d31d63ec9bb361a63ac2453a6698eb69cef7d5cf034d8103e9a6c3c3e322e789b8fb20634c7d5cf69c4a47d5a91813ea6a5cf66cc5 (by decide +kernel))
      dd
  have db:aa (0x10000000000000000000000000000040000000000000000c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dffbf73c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 7 8 11 0x1a538219b37477a72031d9326dcb02fe64c9b7d4c7122beae7b367486957f0dd4e4226e0b2641a1f3915f50fab366a51373c778e98629011de73c39ecd9ba9c83f28a59370469dcf3a50f36c272808382455ab69c455bf21973d913520432df9f53a5c164c7d47cd0b8c99dae0a722722727cdf573d9b34c1ba1361362847b3153920d1f938273cbfbea38273d913a4eb (by decide +kernel))
      (ab 6 8 11 0x4e49b81b70da726a5031393ac452143188db08a50f24e217322df9a6c987cd0db26e7b36202644314db3363ad393b5b90ed1aa0dfb82192315393b46aa060ef2d43a49c8ef2fe7c9b63adcb (by decide +kernel))
  have da:aa (0x10000000000000000000000000000040000000000000000c0001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dffbf73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 4 8 7 0x62834e77a2a314136748c572d0302dd293a4eb (by decide +kernel))
      db
  have cz:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dffbf73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 163
      da
      (ab 7 9 14 0x1d30d39a630243e878c09d6e7bea37e74c39e74bea1aa759920639b721c49c3adb727d9309c8e91a63145690e1ba2b4748c527c1d29384f88734c75942d38d2afe11e8eb85df573c4e4c08404604e931d0bb266947d5cf6fced0e918a3ad11 (by decide +kernel))
  have cy:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff9f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      dc
      cz
  have cx:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dff1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      dj
      cy
  have cw:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe1f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      dz
      cx
  have cv:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dfe0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      eh
      cw
  have cu:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 181
      eu
      cv
  have cs:aa (0x1000000000000000000000000000004000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      gb
      cu
  have cr:aa (0x1000000000000000000000000000000100000000000000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67d3cdf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 6 9 8 0x3565ac2729d89c94f57d5b0f999b56c2d6d395f6ac40cf99cf6fc09f3745acafb57059cf1f31296acc53ad73 (by decide +kernel))
      (ab 8 10 14 0x28e20626c7ccaf4ecaf856873d5f375bf15f3e22bee7ad63261ab20b6fce79f15ad1361c3acb5818e3adab3e6b5ab6a78374d396b6dc66cd39cb85c4a49d8608eb0dd2bd5f0375996dd6b7cc3e6b59a7396c39f10375472be9c91118756457c9b87dcc384d98e3acc5077b4e57cdd82d6b6ac15f3743746386acad9ba578c10af9ba818eb69cc9c2edf874888ab2e786dc2be9393736eb5837462a3ec39cf1b93960dd57c3ad375ac23e4d8c511f0db4dc4ecfb2bd8779c2be4dc4dcb593b11f27657b0e6eb7e9c91187573 (by decide +kernel))
  have cq:aa (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67d3cdf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 224
      cr
      (ab 5 9 10 0x356cc83ecaf1d694ad6015af39cf6650f1ce3ad6b4ec6fd5f (by decide +kernel))
  have cp:aa (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67d3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 200
      (ab 7 9 12 0x6ea1d0f3c32949b626e7586650327661c9b8c38818eb1d216a41a7d4c54e5734a55b1ab02338657f56c96440d7f6ac43cbfb26f2b7e0c54e40c54e44f91274b960df9cf2ff0c9d211216aad88f93b1cf1cf1d6dfae66e840c79315397d418afa8eb4455f (by decide +kernel))
      cq
  have co:aa (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf67ddf0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 6 7 9 0xcd8e8b96f39bf4e43a272cc5444564e88744c5445cf1115fc6fc39e938b98df9cf3bd8756c18244475b7e13e445ab4dd6b (by decide +kernel))
      cp
  have cn:aa (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf67dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      (ab 8 9 11 0x1824ecac8acbea8f8ac9ab4dc33673df51133ea6a5cb06ad13794d4b72a38e789bba2bf8f8875a6e5fc6dce5a8e1ce3ec182e8afef38e89a92fe1031d6a38304eb4dcbfab6e781cf794d49dea386e4d49d173c73ceb4dc0c52bc64a0618a758e0a766a57f6ad6b0b9a8e5ac2b2d39cb06db722e6ac86a5b93eaafab68f8d48b9857a6eac8d5ad67d86a55f0c91b96a5591e71f17446a5cf056b826a5b910c8e7705cb51c3e4ac8b59a91c1352a3b722b251dcb6ad130e8afe0af565371f557c0d4abeada3e0b70c951d4f44c5ac53d474ddb913723e6adcb3ad87 (by decide +kernel))
      co
  have cm:aa (0x1000000000000000000000000000000000000000000000040001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 193
      (ab 6 8 10 0x818fb2fe444758874628fb4e46fc7d8252f9b7e73d733e2bfab6e882fe47c62ba27c5390e58a796b744c5445a9 (by decide +kernel))
      cn
  have cl:aa (0x1000000000000000000000000000000000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c5e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      cm
      (ab 6 10 10 0x1010705395cd5f03545ac455bf57dc15cd5907058756c0b56fce9abebf835664d9157d4f044c6d96ad38e0b0e13964443c43273d5b44dc16fd731d1382b5a522b61e583 (by decide +kernel))
  have ck:aa (0x1000000000000000000000000000000000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f37c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 230
      cs
      cl
  have cj:aa (0x1000000000000000000000000000000000000000000000040001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 238
      gh
      ck
  have ci:aa (0x1000000000000000000000000000000000000000000110000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 110
      (ab 7 9 11 0xdf9dd0d59bf57d9b0eea9e57c1da89b7e4cd6b1dd0efb564624628f5f96fcee8eeb9eafab61331f6af85ad5f336a7887947081a8eafab6e98736192190a3ba70eba221e51c445d31476a5dd0ee9d386df561c7343bc99877a8e3f2afb7e7d415f1ced59d315f82d0f0c351c51da977573 (by decide +kernel))
      (ab 7 10 13 0x578a1182af86089994f2dd871871ab39c5ccaf8e74cc39c3566fce58609ab77ce7936b9877cad902a193eb0d9cb1b714f7cc69cdc9dd86cef9cb6acb71e535260b0ea3a261a961c51c6fd5f1a737e4cca3ae6047a8e80da71031bf4cca38999477450cb96c3b9a30e0af61ce6a8e30e2bd33284ef (by decide +kernel))
  have ch:aa (0x1000000000000000000000000000000000000000000100000001000000400000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde1f77c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 7 7 10 0x30e26673a9e0b9ab70fa6e1d636e36ed5a9e1f572c5cddd14f6e42b4eb4dd6b1f51f73be36e3bec38efb570f9cf6e44dc73873cad182898eb72c0b73be51877d8730472c61c61ce7875cf44c44c75a6e35664c3970eb9e87d1f77547 (by decide +kernel))
      (ab 8 8 15 0x3e6704ef9f1372c3877d29372bfa8e3a2040c999296acdca8ee8b0e0d5bbe73db9050b5639c2069b8e751dd15fd4f1dd0db9875ac36e61ddd08fb6e75abead843289839687901b3661c73a26d58735b710f1d6cd83ba864af1dd0a18f50c9463adb739eaf8774faabec3ab694a9e1ce5fc2fe4db0e36e1dec3ad61ab3960ad1bad38b99cb39e0b073bee77ce5b361f613672c56c16c3853ca36dddd57d3310b8af9461d6b9bba5fc6ac57df342e73c3ea8150c9f2c3808f3e5ab7750f14f34e57c6650cb9616e27d292842dc72ca339d131de129774dd51d81 (by decide +kernel))
  have cg:aa (0x1000000000000000000000000000000000000000000100000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde1f77c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 118
      ch
      (ab 7 9 13 0xd4861d0f1cd43e43e7d50cb9e9bb020d5a6661dd11dd02d51f1f6ee8dd21f61d5b036e61e0b56ddd1dd3ea6ea660d596a1e4ad094b561b739e2b7058792b50fbbae6a6ec0abe1814dc6047d5a94a56b030c5cd876045cc0af0f2f9c36c3a2615b43e1e5814dddd0775813529b9d615b26609b4dd1317f86dd10f2a264dce6b026a82845cdf93026a4eb37547 (by decide +kernel))
  have cf:aa (0x1000000000000000000000000000000000000000000100000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde1f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 136
      (ab 6 7 12 0x3bc6e8c56041de568dd3ac3a66e8c50999d337440c4ddd303a49bbbaaf8fa93766ce5a66568c56054f0e718727c998c509bbba3a6faad615a314774dd0ad1dd374eb51da9 (by decide +kernel))
      cg
  have ce:aa (0x1000000000000000000000000000000000000000000100000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      ci
      cf
  have cd:aa (0x1000000000000000000000000000000000000000000010000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 212
      (ab 5 8 7 0x3ea1734a47453b61c30e53dd160cdd03baccae61d153d8337511 (by decide +kernel))
      (ab 8 11 16 0x314af61d3b19b37e18e9158757c2be18e2bc8750361df560cdd4e4074d3b375471f33560c740c51c2e20d40c35466cc53adcf03550318e1e4519badbabe06a9bf70413e8f90ba063ee77c5adf318141ae995ee8877dd11d17053b375874e5cd09d9873066a9c153c3324ecc19a73540c1abe37e61cef4a419356c47d9b3066fcc101470b8af56da737e7789b3b44ec6655f19942e61c3b5cf60df537404da7611f3a626df757c2844ecaf936e78c99cf6fc1421e49da3e0af39e85d0356c75847dd33140ae509ded39834e4dd354432d390cb0674d1170573 (by decide +kernel))
  have cc:aa (0x1000000000000000000000000000000000000000000020000001000000000400000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77cdf6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 195
      (ab 6 7 13 0xe6839a898fa9c140dcb51c6443a21daef9de998644e08e094f1e61740d5f1011d23742d4b9a1e0c55cc3a46ea266381d11d11f582d0f9368f95a374629b6998648dd07d1d23146e8f23227061740d3b2190ed70583 (by decide +kernel))
      (ab 8 9 14 0xe686dc75ae61cd1ba314ef8a31cd6643065ccc71833ac60c7356b28e050c190331c7356b1831cd5aca385db739e87a7639a73ce99b71cd72c74ca30dd66cb98e0b06a380e69c13bf05a061de26cef9d6d5a8e0c88dd744324794e6942cc8a786e9daf9a060769cd37e7cd03266bf98e1dd3a46e86e879142779461ba284c88e8b9a1ba644e68f275b6e21e1f5382a3a060a1704b98749f210e6284da8e28e3c9d6e786384ed0f1de518e6847dcd7450385d5f (by decide +kernel))
  have cb:aa (0x1000000000000000000000000000000000000000000020000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77cdf6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 106
      cc
      (ab 6 7 8 0xb58e6abe0e6abeeeb0e1dea3839ec38d4a8e1f6afbba6383baaf873ddd4ece91ba3826a5830fb30619b1c161d3b1c160cdd744ed (by decide +kernel))
  have ca:aa (0x1000000000000000000000000000000000000000000020000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 148
      (ab 7 8 14 0xe09a91cd1cd66c1f73a63ee77c53dd328dab3bc3821c16fdcd3a677cd4b5675a8e07786fd0cae67d95e3ba29ee99463ad5f1a95adb7086d472bc6dccd8cdae6638db8e69a966c18eb9abe3ea5cd473adcf1d11c1353068e0c323826a5f561c44c44caf21e39e759a960cdd (by decide +kernel))
      cb
  have bz:aa (0x1000000000000000000000000000000000000000000020000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 5 8 9 0x1cd39e6196b1cf0eeb6e73c1e4eb7355f3067c8e69a91cd35239a6a5cf3ad29 (by decide +kernel))
      ca
  have bx:aa (0x1000000000000000000000000000000000000000000080000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf3f77cde6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 191
      (ab 7 7 9 0xdd18a8887d5ab1f36fced40c3ea28e6a8df9da778fb026cd51da77b369989489988f94640dcd0dc8dd28c8f8d58dd39b0f9da1292226ebea9d8814dfbbe2e64cdb73563ea1c14cdd10fa9badfbe67345cc2e63bea39ba315f573ceb (by decide +kernel))
      (ab 7 8 13 0x13660dcf396768889d173439610135494be6fb8948f29dd664252774af7cc3b4f29dd09498a75b56d388f8ef0f2a3e77d3b0c8b4e759290889ba794e69dd665b70c8bba1dd39a322768809915ad1f1de6a9290e99dd2bc51a770b8ee90f90151c3b58310f0e0b0640503354948c8a7618a75b9eb98808769112521d31d64cd29734ef0a387d4eb6ac999830fb3ea864ed4a42b5116454f (by decide +kernel))
  have bw:aa (0x1000000000000000000000000000000000000000000080000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf3f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 155
      (ab 6 8 11 0x70482cdb9f24441cd2bddf0f96de1f1111112b5f54cc66cc19ab0ee9bf5cca7866cf919b87dcd7cc66cc194f85c37eb994f73c88a060f2136ee9bf0e095ef98834fabbed58735290eeb9a7cb6e2d62523e57373ceb (by decide +kernel))
      bx
  have bv:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf3f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 175
      bw
      (ab 7 8 13 0x72c62bbab98bf894ae63ba9b8b9b96e68948375f54dda90ed1f51cd18a73cfa9d63244cc6fce79ba3bced4a43526e8c544437e6a4ed1dd3a6628e88888898fb1d63bd291114ddbf73422231591129222e69a972c352888949113142064dddd735cf1cd1f56a5b75ad4f (by decide +kernel))
  have bu:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf1f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 173
      bz
      bv
  have bt:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47ddf0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 172
      cd
      bu
  have bs:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f77c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 176
      ce
      bt
  have bq:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf47dde0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 162
      cj
      bs
  have bp:aa (0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001,0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0):=by
    exact ac 186
      id
      bq
  exact bp
theorem checked:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H3:=by
  intro w c0 c348 support c154 c194 c134 c214 c144 c182 c166
  change pt w
  by_contra avoid
  apply py w avoid
  constructor
  · intro x hx bit
    have pv:∀ i:Fin 349,(0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000001:ℕ).testBit i.val=true->
        i.val=0\/i.val=348\/i.val=144:=by decide +kernel
    rcases pv ⟨x,hx⟩ (by simpa [ai,Bit] using bit) with eq | eq | eq
    · simpa [show x=0 from eq] using c0
    · simpa [show x=348 from eq] using c348
    · simpa [show x=144 from eq] using c144
  · intro x hx bit
    have pv:∀ i:Fin 349,(0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479de0f73c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val=true->
        i.val=154\/i.val=194\/i.val=134\/i.val=214\/
        i.val=182\/i.val=166\/
        (0 < i.val/\i.val < 348/\(52286:ℕ).testBit (i.val%19)=false):=by
      decide +kernel
    rcases pv ⟨x,hx⟩ (by simpa [ai,Bit] using bit) with eq | eq | eq | eq | eq | eq | ⟨pos,lt,off⟩
    · simpa [show x=154 from eq] using c154
    · simpa [show x=194 from eq] using c194
    · simpa [show x=134 from eq] using c134
    · simpa [show x=214 from eq] using c214
    · simpa [show x=182 from eq] using c182
    · simpa [show x=166 from eq] using c166
    · cases h:w x with
      | false=>rfl
      | true=>exact Bool.noConfusion ((support x pos lt h).symm.trans off)
end OMA.Green14Board52286CaseH3
theorem ax:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H3:=OMA.Green14Board52286CaseH3.checked
end OMACombCase3
theorem OMA.solution:OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1.H1:=
  OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.main OMACombCase1.az OMACombCase2.ay OMACombCase3.ax
