import OMAStatements.S_mo_357489
namespace _Z
open Finset Filter Topology
open OMA.S_mo_357489 (Assoc Nil3 classes)
open Real (log exp log_pos log_nonneg log_le_log log_lt_log log_mul log_div log_pow log_exp exp_pos exp_le_exp exp_add log_le_sub_one_of_pos add_one_le_exp log_inv log_natCast_nonneg tendsto_exp_atBot rpow_def_of_pos log_one exp_zero exp_neg log_rpow rpow_natCast)
open Nat (factorial factorial_pos cast_nonneg cast_pos cast_le cast_lt cast_sub cast_add cast_mul cast_pow descFactorial_le_pow pos_of_ne_zero mul_div_le eq_zero_or_pos card_le_card_of_injective card_congr div_mul_le_self succ_le_of_lt le_of_lt_succ cast_one cast_zero sub_add_cancel add_sub_cancel ceil_le le_ceil floor_le lt_floor_add_one)
open Equiv (Perm)
alias _jN:=Finset.mem_filter
alias _jO:=Finset.mem_product
alias _jP:=Finset.mem_sdiff
alias _jQ:=Finset.sdiff_subset
alias _jR:=Finset.mem_image
alias _jS:=Finset.mem_union_left
alias _jT:=Finset.mem_union_right
alias _jU:=Finset.card_union_le
alias _jV:=Finset.filter_subset
alias _jW:=Finset.mem_univ
alias _jX:=Finset.mem_union
alias _jY:=Finset.mem_image_of_mem
alias _jZ:=Finset.card_image_le
alias _j0:=Finset.notMem_empty
alias _j1:=Finset.sum_le_sum
alias _j2:=Finset.card_pos
alias _j3:=Finset.mem_compl
alias _j4:=Finset.mem_powersetCard
alias _j5:=Finset.mem_insert
alias _j6:=Finset.card_sdiff_add_card_eq_card
alias _j7:=Finset.card_insert_le
alias _j8:=Finset.card_filter_add_card_filter_not
alias _j9:=Finset.mem_insert_self
alias _j':=Finset.mem_insert_of_mem
alias _ka:=Finset.disjoint_left
alias _kb:=Real.log_nonneg
alias _kc:=Real.log_le_log
alias _kd:=Real.log_mul
alias _ke:=Real.log_pow
alias _kf:=Real.exp_pos
alias _kg:=Real.exp_le_exp
alias _kh:=Real.log_le_sub_one_of_pos
alias _ki:=Nat.cast_nonneg
alias _kj:=Nat.cast_pos
alias _kk:=Nat.cast_le
alias _kl:=Nat.cast_sub
alias _km:=Nat.pos_of_ne_zero
alias _kn:=Nat.mul_div_le
alias _ko:=Nat.factorial_pos
alias _kp:=Nat.eq_zero_or_pos
alias _kq:=Nat.mul_le_mul_left
alias _kr:=Nat.mul_le_mul_right
alias _ks:=Nat.mul_le_mul
alias _kt:=Nat.sub_le
alias _ku:=Nat.add_le_add_right
alias _kv:=Nat.pow_le_pow_left
alias _kw:=Nat.pow_le_pow_right
alias _kx:=Nat.pow_pos
alias _ky:=mul_le_mul_of_nonneg_left
alias _kz:=mul_le_mul_of_nonneg_right
alias _kA:=mul_le_mul
alias _kB:=mul_nonneg
alias _kC:=mul_pos
alias _kD:=div_nonneg
alias _kE:=div_le_iff₀
alias _kF:=le_div_iff₀
alias _kG:=div_lt_iff₀
alias _kH:=lt_div_iff₀
alias _kI:=add_le_add
alias _kJ:=lt_of_lt_of_le
alias _kK:=pow_le_pow_left₀
alias _kL:=pow_pos
alias _kM:=sq_nonneg
alias _kN:=tendsto_natCast_atTop_atTop
def Iso {n:ℕ} (op op':Fin n → Fin n → Fin n):Prop :=
 ∃ σ : Perm (Fin n),∀ a b,σ (op a b)=op' (σ a) (σ b)
lemma _cf (n k:ℕ) : Nat.choose n k ≤ n^k :=
 Nat.le_of_mul_le_mul_left
  (Nat.descFactorial_eq_factorial_mul_choose n k ▸
   (descFactorial_le_pow n k).trans (Nat.le_mul_of_pos_left _ (_ko k)))
  (_ko k)
lemma _bf {α : Type*} (s:Finset α) (k:ℕ) :
  (s.powersetCard k).card ≤ s.card^k:=by
 rw[card_powersetCard];exact _cf s.card k
lemma _B {α : Type*}{N:ℕ} (S:Finset α) (f : α → Finset (Fin N)) (k:ℕ)
  (hf:∀ x∈S,(f x).card=k):(S.image f).card ≤ N^k:=by
 refine (card_le_card (t:=(univ:Finset (Fin N)).powersetCard k) ?_).trans ?_
 ·intro T hT;rcases _jR.mp hT with⟨x,hx,rfl⟩
  exact _j4.mpr ⟨subset_univ _,hf x hx⟩
 ·simpa using _bf (univ:Finset (Fin N)) k
lemma _Y {α κ : Type*} [DecidableEq κ] (S:Finset α) (w : α → ℕ) (key : α → κ)
  (K M:ℕ) (hK:(S.image key).card ≤ K)
  (hM:∀ x₀∈S,∑ x∈S.filter (fun x=>key x=key x₀),w x ≤ M) :
  ∑ x∈S,w x ≤ K*M:=by
 have h1 : ∑ x∈S,w x ≤ ∑ _k∈S.image key,M:=by
  rw[← sum_fiberwise_of_maps_to (fun _ hx=>mem_image_of_mem key hx) w];refine _j1 fun k hk=>?_
  rcases _jR.mp hk with⟨x₀,hx₀,rfl⟩
  exact hM x₀ hx₀
 rw[sum_const,smul_eq_mul] at h1;exact h1.trans (_kr M hK)
lemma _5 {α ι γ : Type*} [DecidableEq γ]
  (S:Finset α) (w : α → ℕ) (I:Finset ι) (g : α → ι → γ) (P:Finset γ) (B M:ℕ)
  (_cO:∀ x∈S,∀ i∈I,g x i∈P) (hB : P.card ≤ B)
  (hM:∀ x₀∈S,∑ x∈S.filter (fun x=>∀ i∈I,g x i=g x₀ i),w x ≤ M) :
  ∑ x∈S,w x ≤ B^I.card*M:=by
 classical
 let key : α → ∀ i∈I,γ:=fun x i _=>g x i
 have hK:(S.image key).card ≤ B^I.card:=by
  have hsub : S.image key⊆I.pi fun _=>P:=by
   intro f hf;rcases _jR.mp hf with⟨x,hx,rfl⟩
   exact mem_pi.mpr fun i hi=>_cO x hx i hi
  calc
   (S.image key).card≤(I.pi fun _=>P).card:=card_le_card hsub
   _=P.card^I.card:=by simp[card_pi]
   _ ≤ B^I.card:=_kv hB _
 refine _Y S w key (B^I.card) M hK fun x₀ hx₀=>?_
 have heq:(S.filter fun x=>key x=key x₀) =
   S.filter fun x=>∀ i∈I,g x i=g x₀ i :=
  filter_congr fun x _ =>
   ⟨fun h i hi=>congr_fun (congr_fun h i) hi,
    fun h=>funext fun i=>funext fun hi=>h i hi⟩
 rw[heq];exact hM x₀ hx₀
lemma _b {α κ : Type*} [DecidableEq κ] (S:Finset α) (key : α → κ)
  (K M:ℕ) (hK:(S.image key).card ≤ K)
  (hM:∀ x₀∈S,(S.filter fun x=>key x=key x₀).card ≤ M) :
  S.card ≤ K*M:=by
 have h1 : S.card ≤ ∑ _k∈S.image key,M:=by
  rw[card_eq_sum_card_image key S];refine _j1 fun k hk=>?_
  rcases _jR.mp hk with⟨x₀,hx₀,rfl⟩
  exact hM x₀ hx₀
 rw[sum_const,smul_eq_mul] at h1;exact h1.trans (_kr M hK)
lemma _d {α ι γ : Type*}
  (S:Finset α) (I:Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ι → ℕ)
  (_gx:∀ x∈S,∀ y∈S,(∀ i∈I,g x i=g y i) → x=y)
  (_cO:∀ x∈S,∀ i∈I,g x i∈P i)
  (hB:∀ i∈I,(P i).card ≤ B i) :
  S.card ≤ ∏ i∈I,B i:=by
 classical
 let g' : α → ∀ i∈I,γ:=fun x i _=>g x i
 have hsub : S.image g'⊆I.pi P:=by
  intro f hf;rcases _jR.mp hf with⟨x,hx,rfl⟩
  exact mem_pi.mpr (_cO x hx)
 have hinj' : Set.InjOn g' S:=fun x hx y hy hxy =>
  _gx x hx y hy fun i hi=>congr_fun (congr_fun hxy i) hi
 calc
  S.card=(S.image g').card:=(card_image_of_injOn hinj').symm
  _≤(I.pi P).card:=card_le_card hsub
  _ = ∏ i∈I,(P i).card:=card_pi I P
  _ ≤ ∏ i∈I,B i:=prod_le_prod' hB
lemma _a3 {α ι γ : Type*} [DecidableEq γ]
  (S:Finset α) (I:Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ι → ℕ)
  (_cO:∀ x∈S,∀ i∈I,g x i∈P i) (hB:∀ i∈I,(P i).card ≤ B i) :
  (S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)).card ≤ ∏ i∈I,B i:=by
 classical
 let g' : α → ∀ i∈I,γ:=fun x i _=>g x i
 have h1:(S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)).card ≤
   (S.image g').card:=by
  have heq : S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1) =
    (S.image g').image (fun (f:∀ i∈I,γ) (i : {i // i∈I})=>f i.1 i.2):=by
   rw[image_image];rfl
  rw[heq];exact card_image_le
 have hsub : S.image g'⊆I.pi P:=by
  intro f hf;rcases _jR.mp hf with⟨x,hx,rfl⟩
  exact mem_pi.mpr (_cO x hx)
 calc
  (S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)).card
   ≤ (I.pi P).card:=h1.trans (card_le_card hsub)
  _ = ∏ i∈I,(P i).card:=card_pi I P
  _ ≤ ∏ i∈I,B i:=prod_le_prod' hB
lemma _3 {α ι γ : Type*} [DecidableEq γ]
  (S:Finset α) (I:Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B:ℕ)
  (_cO:∀ x∈S,∀ i∈I,g x i∈P i) (hB:∀ i∈I,(P i).card ≤ B) :
  (S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)).card ≤ B^I.card :=
 (_a3 S I g P (fun _=>B) _cO hB).trans (by rw[prod_const])
lemma _S {α ι γ : Type*} [DecidableEq γ] [Fintype γ]
  (S:Finset α) (I:Finset ι) (g : α → ι → γ) :
  (S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)).card ≤
   (Fintype.card γ)^I.card :=
 _3 S I g (fun _=>univ) (Fintype.card γ)
  (fun _ _ _ _=>mem_univ _) (fun _ _=>by simp)
lemma _c {α ι γ : Type*} [DecidableEq γ]
  (S:Finset α) (I:Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B M:ℕ)
  (_cO:∀ x∈S,∀ i∈I,g x i∈P i) (hB:∀ i∈I,(P i).card ≤ B)
  (hM:∀ x₀∈S,(S.filter fun x=>∀ i∈I,g x i=g x₀ i).card ≤ M) :
  S.card ≤ B^I.card*M:=by
 classical
 refine _b S (fun x : α=>fun i : {i // i∈I}=>g x i.1)
  (B^I.card) M (_3 S I g P B _cO hB) fun x₀ hx₀=>?_
 refine (card_le_card fun x hx=>?_).trans (hM x₀ hx₀)
 rcases _jN.mp hx with⟨hxS,_i3⟩
 exact _jN.mpr ⟨hxS,fun i hi=>congr_fun _i3 ⟨i,hi⟩⟩
lemma _q {α β : Type*} [DecidableEq β] (S:Finset α) (U:Finset β)
  (f : α → Finset β) (hf:∀ x∈S,f x⊆U) :
  (S.image f).card≤2^U.card:=by
 have hsub : S.image f⊆U.powerset:=by
  intro A hA;rcases _jR.mp hA with⟨x,hx,rfl⟩
  exact mem_powerset.mpr (hf x hx)
 exact (card_le_card hsub).trans (by rw[card_powerset])
lemma _ao {α ι γ : Type*} [DecidableEq γ]
  (S:Finset α) (I:Finset ι) (g : α → ι → γ) (P Q : ι → Finset γ) (p q t:ℕ)
  (hpq : q ≤ p) (ht : t ≤ I.card)
  (_c4:∀ x∈S,∃ J⊆I,t ≤ J.card ∧
   (∀ i∈J,g x i∈Q i)∧(∀ i∈I,i∉J → g x i∈P i))
  (hP:∀ i∈I,(P i).card ≤ p) (hQ:∀ i∈I,(Q i).card ≤ q) :
  (S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)).card ≤
   2^I.card*(q^t*p^(I.card - t)):=by
 classical
 set R:=S.image (fun x : α=>fun i : {i // i∈I}=>g x i.1)
 have hR:∀ r∈R,∃ J⊆I,t ≤ J.card ∧
   (∀ (i : ι) (hi : i∈I),i∈J → r ⟨i,hi⟩∈Q i) ∧
   (∀ (i : ι) (hi : i∈I),i∉J → r ⟨i,hi⟩∈P i):=by
  intro r hr;rcases _jR.mp hr with⟨x,hx,rfl⟩
  rcases _c4 x hx with⟨J,hJI,hJt,hJQ,hJP⟩
  exact⟨J,hJI,hJt,fun i _ hij=>hJQ i hij,fun i hi hij=>hJP i hi hij⟩
 let Jof:({i // i∈I} → γ) → Finset ι:=fun r =>
  if hr : r∈R then (hR r hr).choose else ∅
 refine _b R Jof (2^I.card) (q^t*p^(I.card - t))
  (_q R I Jof fun r hr=>by
   simp only[Jof,dif_pos hr];exact (hR r hr).choose_spec.1) ?_
 intro r₀ hr₀;set J₀:=Jof r₀ with hJ₀_def
 have _gS:=(hR r₀ hr₀).choose_spec;have _g7 : J₀=(hR r₀ hr₀).choose:=by simp[hJ₀_def,Jof,dif_pos hr₀]
 have hsub : J₀⊆I:=_g7 ▸ _gS.1;have htj : t ≤ J₀.card:=_g7 ▸ _gS.2.1;have hji : J₀.card ≤ I.card:=card_le_card hsub;let Pal : ι → Finset γ:=fun i=>if i∈J₀ then Q i else P i
 let B : ι → ℕ:=fun i=>if i∈J₀ then q else p
 have hle:(R.filter fun r=>Jof r=J₀).card ≤ ∏ i∈I.attach,B i.1:=by
  refine _d _ I.attach (fun r i=>r i) (fun i=>Pal i.1)
   (fun i=>B i.1)
   (fun r₁ _ r₂ _ h=>funext fun i=>h i (mem_attach I i))
   (fun r hr i _=>?_)
   (fun i _=>by dsimp[Pal,B];split_ifs;exacts [hQ i.1 i.2,hP i.1 i.2])
  rcases _jN.mp hr with⟨hrR,hJr⟩
  have hsp:=(hR r hrR).choose_spec;have heq:(hR r hrR).choose=J₀:=by simpa[Jof,dif_pos hrR] using hJr
  dsimp[Pal]
  split_ifs with hij
  ·exact hsp.2.2.1 i.1 i.2 (heq.symm ▸ hij)
  ·exact hsp.2.2.2 i.1 i.2 (heq.symm ▸ hij)
 rw[prod_attach I B] at hle;refine hle.trans ?_
 have _hm : ∏ i∈I,B i=q^J₀.card*p^(I.card - J₀.card):=by
  rw[← prod_sdiff hsub,mul_comm]
  congr 1
  ·calc ∏ i∈J₀,B i = ∏ _i∈J₀,q:=prod_congr rfl fun i hi=>if_pos hi
    _=q^J₀.card:=prod_const q
  ·calc ∏ i∈I\J₀,B i = ∏ _i∈I\J₀,p :=
      prod_congr rfl fun i hi=>if_neg (_jP.mp hi).2
    _=p^(I.card - J₀.card):=by
      rw[prod_const,card_sdiff_of_subset hsub]
 rw[_hm];set d₁:=J₀.card - t;set d₂:=I.card - J₀.card;have h1 : J₀.card=t+d₁:=by omega
 have h2 : I.card - t=d₁+d₂:=by omega
 rw[h1,h2,pow_add,pow_add,mul_assoc]
 exact _kq (q^t)
  (_kr (p^d₂) (_kv hpq d₁))
lemma _aU {β : Type*} [DecidableEq β] (B F:Finset β) (g : β → β) (v : β)
  (hFB : F⊆B) (_hD:∀ u∈F,g u=u) :
  (B.filter fun u=>g u=v).card ≤ B.card+1 - F.card:=by
 have _c9 : Disjoint (B.filter fun u=>g u=v) (F.erase v):=by
  rw[Finset.disjoint_left];intro u hu1 hu2
  exact (mem_erase.mp hu2).1
   ((_hD u (mem_of_mem_erase hu2)).symm.trans (_jN.mp hu1).2)
 have _c':=card_le_card
  (union_subset (_jV (fun u=>g u=v) B)
   ((erase_subset v F).trans hFB))
 rw[card_union_of_disjoint _c9] at _c';have her : F.card-1≤(F.erase v).card:=pred_card_le_card_erase;omega
lemma _ap {β σ : Type*} [DecidableEq σ]
  (B:Finset β) (sig : β → σ) (k:ℕ) (hk : k+1≤(B.image sig).card) (s : σ) :
  (B.filter fun b=>sig b=s).card ≤ B.card - k:=by
 classical
 have h1:((B.image sig).erase s).card≤(B.filter fun b=>sig b≠s).card:=by
  have hsub:(B.image sig).erase s⊆(B.filter fun b=>sig b≠s).image sig:=by
   intro t ht;rcases _jR.mp (mem_of_mem_erase ht) with⟨b,hb,rfl⟩
   exact _jR.mpr ⟨b,_jN.mpr ⟨hb,(mem_erase.mp ht).1⟩,rfl⟩
  exact (card_le_card hsub).trans _jZ
 have h2:(B.filter fun b=>sig b=s).card+(B.filter fun b=>sig b≠s).card=B.card :=
  _j8 (fun b=>sig b=s)
 have h3:(B.image sig).card-1≤((B.image sig).erase s).card :=
  pred_card_le_card_erase
 omega
lemma _as {α : Type*} (f : α → α) :
  ∀ (k:ℕ) (S:Finset α),(∀ v∈S,f v≠v)→(k=0∨3*(k-1)+1≤S.card) →
   ∃ Z⊆S,Z.card=k∧∀ z∈Z,f z∉Z
 | 0,_,_,_=>⟨∅,empty_subset _,rfl,fun _ h=>absurd h (_j0 _)⟩
 | k+1,S,_dh,hcard'=>by
  classical
  have _c' : 3*k+1≤S.card:=by rcases hcard' with h | h;exacts [by omega,h]
  have hne : S.Nonempty:=_j2.mp (by omega)
  let _h9 : α → ℕ:=fun v=>if f v∈S then 1 else 0
  let ind : α → ℕ:=fun v=>(S.filter fun w=>f w=v).card
  have hout : ∑ v∈S,_h9 v ≤ S.card :=
   (sum_le_sum (g:=fun _=>1) fun v _=>by dsimp[_h9];split_ifs <;> omega).trans
    (by simp)
  have hin : ∑ v∈S,ind v ≤ S.card:=by
   have heq : ∑ v∈S,ind v=(S.filter fun w=>f w∈S).card:=by
    have hfb:=Finset.card_eq_sum_card_fiberwise (f:=f) (s:=S.filter fun w=>f w∈S)
     (t:=S) (fun w hw=>(_jN.mp hw).2)
    rw[hfb];refine sum_congr rfl fun v hv=>congr_arg Finset.card ?_
    ext w;simp only[mem_filter]
    exact⟨fun⟨hw,hfw⟩=>⟨⟨hw,hfw ▸ hv⟩,hfw⟩,fun⟨⟨hw,_⟩,hfw⟩=>⟨hw,hfw⟩⟩
   rw[heq];exact card_filter_le _ _
  have hsum : ∑ v∈S,(_h9 v+ind v) < ∑ _v∈S,3:=by
   rw[sum_add_distrib,sum_const,smul_eq_mul]
   have:=hne.card_pos;omega
  obtain⟨v,hvS,hvdeg⟩:∃ v∈S,_h9 v+ind v≤2:=by
   by_contra! hall
   exact absurd (_j1 fun u hu=>hall u hu) (not_le.mpr hsum)
  let bad:Finset α:=insert v ((if f v∈S then {f v} else ∅)∪S.filter fun w=>f w=v)
  have hbad : bad.card≤3:=by
   refine (_j7 _ _).trans ?_
   have hu:=_jU (if f v∈S then ({f v}:Finset α) else ∅)
    (S.filter fun w=>f w=v)
   have ho:(if f v∈S then ({f v}:Finset α) else ∅).card=_h9 v:=by
    dsimp[_h9];split_ifs <;> simp
   rw[ho] at hu;dsimp[ind] at hvdeg;omega
  let S':=S\bad
  have _eO : k=0∨3*(k-1)+1≤S'.card:=by
   have hs : S.card - bad.card ≤ S'.card:=le_card_sdiff bad S;rcases k with _ | k'
   ·exact Or.inl rfl
   ·exact Or.inr (by simp only[add_sub_cancel];omega)
  obtain⟨Z',hZ'sub,hZ'card,hZ'ind⟩ :=
   _as f k S' (fun u hu=>_dh u (_jQ hu)) _eO
  have hvnotZ' : v∉Z':=fun hv =>
   (_jP.mp (hZ'sub hv)).2 (_j9 _ _)
  refine⟨insert v Z',insert_subset hvS (hZ'sub.trans _jQ),
   by rw[card_insert_of_notMem hvnotZ',hZ'card],?_⟩
  intro z hz hfz;rcases _j5.mp hz with rfl | hz'
  ·rcases _j5.mp hfz with hfv | hfv'
   ·exact _dh z hvS hfv
   ·have hm:=_jP.mp (hZ'sub hfv')
    exact hm.2 (_j'
     (mem_union_left _ (by rw[if_pos hm.1];simp)))
  ·rcases _j5.mp hfz with hfv | hfv'
   ·have hm:=_jP.mp (hZ'sub hz')
    exact hm.2 (_j'
     (_jT _ (_jN.mpr ⟨hm.1,hfv⟩)))
   ·exact hZ'ind z hz' hfv'
lemma _au {α : Type*} (f : α → α) (k:ℕ) (S:Finset α)
  (_dh:∀ v∈S,f v≠v) (_c' : 3*k ≤ S.card) :
  ∃ Z⊆S,Z.card=k∧∀ z∈Z,f z∉Z :=
 _as f k S _dh (by omega)
lemma _M {α : Type*} (f : α → α) (S:Finset α)
  (_dh:∀ v∈S,f v≠v) :
  ∃ Z⊆S,Z.card=(S.card+2)/3∧∀ z∈Z,f z∉Z :=
 _as f ((S.card+2)/3) S _dh (by omega)
lemma _ar {α : Type*} (f₁ f₂ : α → α) :
  ∀ (k:ℕ) (S:Finset α),(∀ v∈S,f₁ v≠v∧f₂ v≠v) →
   (k=0∨5*(k-1)+1≤S.card) →
   ∃ Z⊆S,Z.card=k∧∀ z∈Z,f₁ z∉Z∧f₂ z∉Z
 | 0,_,_,_=>⟨∅,empty_subset _,rfl,fun _ h=>absurd h (_j0 _)⟩
 | k+1,S,_dh,hcard'=>by
  classical
  have _c' : 5*k+1≤S.card:=by rcases hcard' with h | h;exacts [by omega,h]
  have hne : S.Nonempty:=_j2.mp (by omega)
  let _id : α → ℕ:=fun v=>if f₁ v∈S then 1 else 0
  let _ic : α → ℕ:=fun v=>if f₂ v∈S then 1 else 0
  let in1 : α → ℕ:=fun v=>(S.filter fun w=>f₁ w=v).card;let in2 : α → ℕ:=fun v=>(S.filter fun w=>f₂ w=v).card
  have ho:∀ g : α → α,∑ v∈S,(if g v∈S then 1 else 0)≤S.card:=fun g =>
   (sum_le_sum (g:=fun _=>1) fun v _=>by split_ifs <;> omega).trans (by simp)
  have hi:∀ g : α → α,∑ v∈S,(S.filter fun w=>g w=v).card ≤ S.card:=fun g=>by
   have heq : ∑ v∈S,(S.filter fun w=>g w=v).card =
     (S.filter fun w=>g w∈S).card:=by
    have hfb:=Finset.card_eq_sum_card_fiberwise (f:=g) (s:=S.filter fun w=>g w∈S)
     (t:=S) (fun w hw=>(_jN.mp hw).2)
    rw[hfb];refine sum_congr rfl fun v hv=>congr_arg Finset.card ?_
    ext w;simp only[mem_filter]
    exact⟨fun⟨hw,hgw⟩=>⟨⟨hw,hgw ▸ hv⟩,hgw⟩,fun⟨⟨hw,_⟩,hgw⟩=>⟨hw,hgw⟩⟩
   rw[heq];exact card_filter_le _ _
  have hsum : ∑ v∈S,(_id v+_ic v+in1 v+in2 v) < ∑ _v∈S,5:=by
   simp only[sum_add_distrib,sum_const,smul_eq_mul];have h1:=ho f₁;have h2:=ho f₂;have h3:=hi f₁;have h4:=hi f₂
   have:=hne.card_pos;dsimp[_id,_ic,in1,in2];omega
  obtain⟨v,hvS,hvdeg⟩:∃ v∈S,_id v+_ic v+in1 v+in2 v≤4:=by
   by_contra! hall
   exact absurd (_j1 fun u hu=>hall u hu) (not_le.mpr hsum)
  let o1:Finset α:=if f₁ v∈S then {f₁ v} else ∅
  let o2:Finset α:=if f₂ v∈S then {f₂ v} else ∅
  let i1:Finset α:=S.filter fun w=>f₁ w=v;let i2:Finset α:=S.filter fun w=>f₂ w=v;let bad:Finset α:=insert v (o1∪o2∪i1∪i2)
  have hbad : bad.card≤5:=by
   have hc1 : o1.card=_id v:=by dsimp[o1,_id];split_ifs <;> simp
   have hc2 : o2.card=_ic v:=by dsimp[o2,_ic];split_ifs <;> simp
   have hu1:=_jU (o1∪o2∪i1) i2;have hu2:=_jU (o1∪o2) i1;have hu3:=_jU o1 o2;have hins:=_j7 v (o1∪o2∪i1∪i2);rw[← hc1,← hc2] at hvdeg;have hvd : o1.card+o2.card+i1.card+i2.card≤4:=hvdeg
   change (insert v (o1∪o2∪i1∪i2)).card≤5;omega
  let S':=S\bad
  have _eO : k=0∨5*(k-1)+1≤S'.card:=by
   have hs : S.card - bad.card ≤ S'.card:=le_card_sdiff bad S;rcases k with _ | k'
   ·exact Or.inl rfl
   ·exact Or.inr (by simp only[add_sub_cancel];omega)
  obtain⟨Z',hZ'sub,hZ'card,hZ'ind⟩ :=
   _ar f₁ f₂ k S' (fun u hu=>_dh u (_jQ hu)) _eO
  have hvnotZ' : v∉Z':=fun hv =>
   (_jP.mp (hZ'sub hv)).2 (_j9 _ _)
  refine⟨insert v Z',insert_subset hvS (hZ'sub.trans _jQ),
   by rw[card_insert_of_notMem hvnotZ',hZ'card],?_⟩
  intro z hz;rcases _j5.mp hz with rfl | hz'
  ·constructor <;> intro hfz <;> rcases _j5.mp hfz with hfv | hfv'
   ·exact (_dh z hvS).1 hfv
   ·have hm:=_jP.mp (hZ'sub hfv')
    have : f₁ z∈o1:=by dsimp[o1];rw[if_pos hm.1];simp
    exact hm.2 (mem_insert_of_mem (by simp only[mem_union];tauto))
   ·exact (_dh z hvS).2 hfv
   ·have hm:=_jP.mp (hZ'sub hfv')
    have : f₂ z∈o2:=by dsimp[o2];rw[if_pos hm.1];simp
    exact hm.2 (mem_insert_of_mem (by simp only[mem_union];tauto))
  ·have hm:=_jP.mp (hZ'sub hz')
   constructor <;> intro hfz <;> rcases _j5.mp hfz with hfv | hfv'
   ·have : z∈i1:=_jN.mpr ⟨hm.1,hfv⟩
    exact hm.2 (mem_insert_of_mem (by simp only[mem_union];tauto))
   ·exact (hZ'ind z hz').1 hfv'
   ·have : z∈i2:=_jN.mpr ⟨hm.1,hfv⟩
    exact hm.2 (mem_insert_of_mem (by simp only[mem_union];tauto))
   ·exact (hZ'ind z hz').2 hfv'
lemma _b1 {α : Type*} (f₁ f₂ : α → α) (k:ℕ) (S:Finset α)
  (_dh:∀ v∈S,f₁ v≠v∧f₂ v≠v) (_c' : 5*k ≤ S.card) :
  ∃ Z⊆S,Z.card=k∧∀ z∈Z,f₁ z∉Z∧f₂ z∉Z :=
 _ar f₁ f₂ k S _dh (by omega)
lemma _aM {α : Type*} (f₁ f₂ : α → α) (S:Finset α)
  (_dh:∀ v∈S,f₁ v≠v∧f₂ v≠v) :
  ∃ Z⊆S,Z.card=(S.card+4)/5∧∀ z∈Z,f₁ z∉Z∧f₂ z∉Z :=
 _ar f₁ f₂ ((S.card+4)/5) S _dh (by omega)
def F0 (N:ℕ):ℕ :=
 (Ico 1 N).sup fun m=>m^((N - m)^2)
noncomputable def phi (N m:ℕ):ℝ :=
 ((N - m:ℕ):ℝ)^2*log (m:ℝ)
lemma _cg {N m:ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
  m^((N - m)^2)≤F0 N :=
 Finset.le_sup (f:=fun k=>k^((N - k)^2)) (mem_Ico.mpr ⟨hm1,hmN⟩)
lemma _bi {N:ℕ} (hN : 2≤N) : 0 < F0 N :=
 lt_of_lt_of_le (by positivity : 0<1^((N-1)^2)) (_cg (le_refl 1) (by omega))
lemma _az {N m:ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
  phi N m ≤ log (F0 N:ℝ):=by
 have hle:((m^((N - m)^2):ℕ):ℝ)≤(F0 N:ℝ):=_kk.mpr (_cg hm1 hmN)
 calc
  phi N m=log (((m^((N - m)^2):ℕ):ℝ)):=by simp[phi,log_pow]
  _ ≤ log (F0 N:ℝ):=log_le_log (by positivity) hle
lemma tendsto_log_nat : Tendsto (fun N:ℕ=>log (N:ℝ)) atTop atTop :=
 Real.tendsto_log_atTop.comp _kN
lemma tendsto_log_two_log_div_log :
  Tendsto (fun N:ℕ=>log (2*log (N:ℝ))/log (N:ℝ)) atTop (nhds 0):=by
 have h1 : Tendsto (fun x:ℝ=>log x/x) atTop (nhds 0) :=
  (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x=>by simp
 have h2 : Tendsto (fun x:ℝ=>2*(log (2*x)/(2*x))) atTop (nhds (2*0)) :=
  (h1.comp (Tendsto.const_mul_atTop (by norm_num:(0:ℝ)<2) tendsto_id)).const_mul 2
 rw[mul_zero] at h2;refine (h2.comp tendsto_log_nat).congr' ?_
 filter_upwards[tendsto_log_nat.eventually_gt_atTop 1] with N hN
 dsimp at hN ⊢;field_simp
lemma _X (k:ℕ) :
  Tendsto (fun N:ℕ=>log (N:ℝ)^k/(N:ℝ)) atTop (nhds 0):=by
 have h1 : Tendsto (fun x:ℝ=>log x^k/x) atTop (nhds 0) :=
  (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).congr fun x=>by simp
 exact h1.comp _kN
lemma _at:∀ᶠ N:ℕ in atTop,
  (N:ℝ)^2*(log (N:ℝ) - log (2*log (N:ℝ))-1 -
   4*log (2*log (N:ℝ))/log (N:ℝ)) ≤ log (F0 N:ℝ):=by
 filter_upwards[tendsto_log_nat.eventually_gt_atTop 100,
  tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/4)),
  (_X 2).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/4))]
  with N hL _c5 hL2
 set L:=log (N:ℝ)
 have hNpos:(0:ℝ)<(N:ℝ):=by
  rcases _kp N with rfl | h
  ·simp[L] at hL;linarith
  ·exact _kj.mpr h
 have h2L : 0<2*L:=by linarith
 have hNL2 : 4*L^2<(N:ℝ):=by
  have:=(_kG hNpos).mp hL2;linarith
 set m:ℕ:=Nat.floor ((N:ℝ)/(2*L));have hm_le:(m:ℝ)≤(N:ℝ)/(2*L):=floor_le (by positivity)
 have hm_gt:(N:ℝ)/(2*L)-1<(m:ℝ):=Nat.sub_one_lt_floor _
 have hm_ge:(N:ℝ)/(2*L)*(1-1/L)≤(m:ℝ):=by
  have h1:(1:ℝ)≤(N:ℝ)/(2*L^2):=by
   rw[one_le_div (by positivity)];nlinarith
  have heq:(N:ℝ)/(2*L)*(1-1/L)=(N:ℝ)/(2*L)-(N:ℝ)/(2*L^2):=by
   field_simp
  linarith
 have hm1 : 1 ≤ m:=by
  have:(2:ℝ)≤(N:ℝ)/(2*L):=by rw[le_div_iff₀ h2L];nlinarith
  exact_mod_cast (by linarith:(1:ℝ)≤(m:ℝ))
 have hmN : m < N:=by
  have:(m:ℝ)<(N:ℝ):=lt_of_le_of_lt hm_le (by rw[div_lt_iff₀ h2L];nlinarith)
  exact_mod_cast this
 refine le_trans ?_ (_az hm1 hmN)
 have _fJ : L - log (2*L)-2/L ≤ log (m:ℝ):=by
  have hx : 1/2≤1-1/L:=by
   have : 1/L≤1/2:=by rw[div_le_div_iff₀ (by linarith) (by norm_num)];linarith
   linarith
  have hxp : 0<1-1/L:=by linarith
  have h1 : log ((N:ℝ)/(2*L)*(1-1/L)) ≤ log (m:ℝ) :=
   _kc (_kC (div_pos hNpos h2L) hxp) hm_ge
  rw[log_mul (div_pos hNpos h2L).ne' hxp.ne',log_div hNpos.ne' h2L.ne'] at h1;have h2:=_kh (inv_pos.mpr hxp);rw[log_inv] at h2
  have h3:(1-1/L)⁻¹-1≤2/L:=by
   rw[sub_le_iff_le_add',inv_le_iff_one_le_mul₀ hxp];have hLne : L≠0:=by linarith
   have _hm:(1+2/L)*(1-1/L)=1+(L-2)/L^2:=by field_simp;ring
   rw[_hm];linarith[show (0:ℝ)≤(L-2)/L^2 from
    _kD (by linarith) (_kM L)]
  linarith
 have _gX : 2 ≤ log (2*L):=by
  rw[Real.le_log_iff_exp_le h2L];have he:=Real.exp_one_lt_d9;have hsq : exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
  nlinarith[_kf (1:ℝ)]
 have _de : 0≤L - log (2*L)-2/L:=by
  have h1:=(_kG (show (0:ℝ) < L by linarith)).mp _c5
  have h2 : 2/L≤1:=by rw[div_le_one (by linarith)];linarith
  linarith
 have hnm2:(N:ℝ)^2*(1-1/L)≤((N:ℝ)-(m:ℝ))^2:=by
  have hnm:(N:ℝ)*(1-1/(2*L))≤(N:ℝ)-(m:ℝ):=by
   have:(N:ℝ)*(1-1/(2*L))=(N:ℝ)-(N:ℝ)/(2*L):=by ring
   linarith
  have hnn : 0≤1-1/(2*L):=by
   have : 1/(2*L)≤1/2:=by rw[div_le_div_iff₀ h2L (by norm_num)];linarith
   linarith
  have h1:((N:ℝ)*(1-1/(2*L)))^2≤((N:ℝ)-(m:ℝ))^2 :=
   pow_le_pow_left₀ (by positivity) hnm 2
  have hid:((N:ℝ)*(1-1/(2*L)))^2 =
    (N:ℝ)^2*(1-1/L)+(N:ℝ)^2/(4*L^2):=by field_simp;ring
  linarith[show (0:ℝ)≤(N:ℝ)^2/(4*L^2) by positivity]
 dsimp[phi]
 calc
  (N:ℝ)^2*(L - log (2*L)-1-4*log (2*L)/L)
   ≤ (N:ℝ)^2*(1-1/L)*(L - log (2*L)-2/L):=by
    suffices h : L - log (2*L)-1-4*log (2*L)/L ≤
      (1-1/L)*(L - log (2*L)-2/L) by
     nlinarith[_kM (N:ℝ)]
    have heq:(1-1/L)*(L - log (2*L)-2/L) =
      L - log (2*L)-1+(log (2*L)-2)/L+2/L^2:=by
     field_simp;ring
    rw[heq];have hpos1 : 0≤(log (2*L)-2)/L:=_kD (by linarith) (by linarith)
    have hpos2 : 0≤4*log (2*L)/L:=_kD (by linarith) (by linarith)
    have hpos3 : 0≤2/L^2:=by positivity
    linarith
  _≤((N - m:ℕ):ℝ)^2*(L - log (2*L)-2/L) :=
    by rw[cast_sub hmN.le];exact mul_le_mul_of_nonneg_right hnm2 _de
  _≤((N - m:ℕ):ℝ)^2*log (m:ℝ) :=
    _ky _fJ (_kM _)
lemma _aD {N m:ℕ} (hNpos:(0:ℝ)<(N:ℝ))
  (hLpos : 0 < log (N:ℝ)) (hm1 : 1 ≤ m) (hmN : m < N) :
  let L:=log (N:ℝ);let c:=(m:ℝ)*L/(N:ℝ)
  phi N m≤(N:ℝ)^2*(L - log (2*L)+log (2*c)-2*c +
   2*c*(log (2*L)/L)-2*c*log (2*c)/L+c^2/L):=by
 intro L c;have _hp:(0:ℝ)<(m:ℝ):=_kj.mpr hm1;have hcpos : 0 < c:=by positivity
 have _fl:(m:ℝ)=c*(N:ℝ)/L:=by
  have : L≠0:=hLpos.ne';dsimp[c];field_simp
 have _fJ : log (m:ℝ)=L - log (2*L)+log (2*c):=by
  have:(m:ℝ)=(N:ℝ)/(2*L)*(2*c):=by rw[_fl];field_simp
  rw[this,log_mul (by positivity) (by positivity),
   log_div hNpos.ne' (by positivity)]
 have _dr : log (m:ℝ)≤L:=_kc _hp (_kk.mpr hmN.le)
 have hsub:((N - m:ℕ):ℝ)=(N:ℝ)*(1 - c/L):=by
  rw[cast_sub hmN.le,_fl];field_simp
 dsimp[phi];rw[hsub]
 rw[show ((N:ℝ)*(1 - c/L))^2*log (m:ℝ) =
  (N:ℝ)^2*((1-2*c/L)*log (m:ℝ) +
   (c/L)^2*log (m:ℝ)) by ring]
 refine _ky ?_ (_kM (N:ℝ))
 have hcsq:(c/L)^2*log (m:ℝ) ≤ c^2/L :=
  (_ky _dr (_kM _)).trans
   (le_of_eq (by have : L≠0:=hLpos.ne';field_simp))
 have hlin:(1-2*c/L)*log (m:ℝ) =
   L - log (2*L)+log (2*c)-2*c +
   2*c*(log (2*L)/L)-2*c*log (2*c)/L:=by
  have : L≠0:=hLpos.ne';rw[_fJ];field_simp;ring
 linarith
lemma _a6 {u:ℝ} (hu : 0 < u) : -u*log u≤1:=by
 rcases le_or_gt u 1 with hu1 | hu1
 ·have h1:=_kh (one_div_pos.mpr hu)
  rw[one_div,log_inv] at h1;have h2:=_ky h1 hu.le;rw[mul_sub,mul_inv_cancel₀ hu.ne',mul_one] at h2;linarith
 ·nlinarith[_kb hu1.le]
lemma _bD {u:ℝ} (hu : 10 ≤ u) : log u ≤ u/2-2:=by
 have hsu:(3:ℝ) < Real.sqrt u:=by rw[Real.lt_sqrt (by norm_num)];linarith
 have h1:=log_le_sub_one_of_pos (show 0 < Real.sqrt u/3 by positivity)
 rw[log_div (by positivity) (by norm_num)] at h1
 have hlog3 : log 3<6/5:=by
  rw[Real.log_lt_iff_lt_exp (by norm_num)]
  have:=Real.sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤6/5) 4
  simp[sum_range_succ,factorial] at this;linarith
 have h2 : log u=2*log (Real.sqrt u):=by
  rw[Real.log_sqrt (by linarith)];ring
 have hsq : Real.sqrt u*Real.sqrt u=u:=Real.mul_self_sqrt (by linarith)
 nlinarith[_kM (Real.sqrt u-2)]
lemma _bp : log (9/10:ℝ)+1/10 ≤ -(1/200):=by
 rw[show log (9/10:ℝ) = -log (10/9) by rw[← log_inv];norm_num]
 suffices h : exp (21/200)≤10/9 by
  have:=log_le_log (exp_pos _) h;rw[log_exp] at this;linarith
 have hb:=Real.exp_bound (x:=(21/200:ℝ)) (by norm_num) (n:=3) (by norm_num)
 rw[abs_le] at hb
 simp[sum_range_succ,factorial,abs_of_pos] at hb;linarith
lemma _bk : log (11/10:ℝ)-1/10 ≤ -(1/250):=by
 suffices h:(11/10:ℝ) ≤ exp (24/250) by
  have:=log_le_log (by norm_num) h;rw[log_exp] at this;linarith
 have:=Real.sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤24/250) 3
 simp[sum_range_succ,factorial] at this;linarith
lemma log_ten_gt:(22/10:ℝ) < log 10:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)]
 have h1 : exp (11/10)<31/10:=by
  have hhalf : exp (11/20:ℝ)<175/100:=by
   have hb:=Real.exp_bound (x:=(11/20:ℝ))
    (by rw[abs_of_pos (by norm_num)];norm_num) (n:=5) (by norm_num)
   rw[abs_of_pos (by norm_num:(0:ℝ)<11/20),abs_le] at hb
   simp[sum_range_succ,factorial] at hb;norm_num at hb;linarith
  have hsq : exp (11/10:ℝ)=exp (11/20)*exp (11/20):=by
   rw[← exp_add];norm_num
  nlinarith[_kf (11/20:ℝ)]
 have hsq : exp (22/10)=exp (11/10)*exp (11/10):=by
  rw[← exp_add];norm_num
 nlinarith[_kf (11/10:ℝ)]
lemma _co {N m:ℕ} (hNpos:(0:ℝ)<(N:ℝ))
  (hL : 100000 < log (N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (hF0:(N:ℝ)^2*(log (N:ℝ) - log (2*log (N:ℝ))-1 -
   4*log (2*log (N:ℝ))/log (N:ℝ)) ≤ log (F0 N:ℝ))
  (_eZ:∀ k:ℕ,5*(N:ℝ)/log (N:ℝ)≤(k:ℝ) → k ≤ N/3 →
   phi N k - log (F0 N:ℝ) ≤ -(1/2)*(k:ℝ)*(N:ℝ)*log (N:ℝ))
  (hm : 11/20*(N:ℝ)/log (N:ℝ)<(m:ℝ)) (hmN : m < N) :
  phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2:=by
 set L:=log (N:ℝ);have hLpos : 0 < L:=by linarith only[hL]
 have _i7 : 4*log (2*L)/L<1/10000:=by
  rw[mul_div_assoc];linarith only[_c5]
 rcases le_or_gt (m:ℝ) (5*(N:ℝ)/L) with hm5 | hm5
 ·have hm1 : 1 ≤ m:=by
   rcases _kp m with rfl | h
   ·simp at hm;linarith[show (0:ℝ)<11/20*(N:ℝ)/L by positivity]
   ·exact h
  have hp:=_aD hNpos hLpos hm1 hmN;dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ)
  have _fX : 11/20 < c:=by
   dsimp[c];rw[lt_div_iff₀ hNpos];linarith only[(div_lt_iff₀ hLpos).mp hm]
  have _jg : c≤5:=by
   dsimp[c];rw[div_le_iff₀ hNpos];linarith only[(le_div_iff₀ hLpos).mp hm5]
  have _iG : log (2*c)-2*c ≤ log (11/10)-11/10:=by
   have h1:=log_le_sub_one_of_pos (show 0<(2*c)/(11/10) by positivity)
   rw[log_div (by positivity) (by norm_num)] at h1;linarith only[h1,_fX]
  have he1 : 2*c*(log (2*L)/L)≤1/4000:=by
   have hrl : 0 ≤ log (2*L)/L :=
    _kD (_kb (by linarith only[hL])) hLpos.le
   nlinarith only[_jg,_fX,_c5,hrl]
  have he2 : 0≤2*c*log (2*c)/L :=
   _kD (_kB (by linarith only[_fX])
    (_kb (by linarith only[_fX]))) hLpos.le
  have he3 : c^2/L≤1/4000:=by
   have hc25 : c^2≤5^2:=_kK (by linarith only[_fX]) _jg 2
   rw[div_le_iff₀ hLpos];linarith only[hc25,hL]
  have _ea : L - log (2*L)+log (2*c)-2*c +
    2*c*(log (2*L)/L)-2*c*log (2*c)/L+c^2/L -
    (L - log (2*L)-1-4*log (2*L)/L) ≤ -(1/300):=by
   linarith only[_iG,he1,he2,he3,_i7,_bk]
  have hm2:=_ky _ea (_kM (N:ℝ));have hd:=sub_le_sub hp hF0;rw[← mul_sub] at hd;exact (hd.trans hm2).trans (le_of_eq (by ring))
 ·rcases le_or_gt m (N/3) with hm3 | hm3
  ·have h4:=_eZ m hm5.le hm3
   have h5N:(5:ℝ)*(N:ℝ)^2≤(m:ℝ)*(N:ℝ)*L:=by
    have h1:=(_kG hLpos).mp hm5;have h2:=_kz h1.le hNpos.le
    linarith only[h2,show 5*(N:ℝ)*(N:ℝ)=5*(N:ℝ)^2 by ring,
     show (m:ℝ)*L*(N:ℝ)=(m:ℝ)*(N:ℝ)*L by ring]
   linarith only[h4,h5N,_kM (N:ℝ)]
  ·have hnm:((N - m:ℕ):ℝ)≤2/3*(N:ℝ):=by
    rw[cast_sub hmN.le];have h3m : N≤3*m:=by omega
    have h3mr:(N:ℝ)≤3*(m:ℝ):=by exact_mod_cast h3m
    linarith only[h3mr]
   have _ho : phi N m≤4/9*(N:ℝ)^2*L:=by
    have h1:((N - m:ℕ):ℝ)^2≤4/9*(N:ℝ)^2:=by
     have hp:=_kK (_ki (α:=ℝ) _) hnm 2;linarith only[hp,show (2/3*(N:ℝ))^2=4/9*(N:ℝ)^2 by ring]
    have h2 : log (m:ℝ)≤L:=by
     rcases _kp m with rfl | _hp
     ·simp;linarith only[hLpos]
     ·exact _kc (_kj.mpr _hp) (_kk.mpr hmN.le)
    rcases le_or_gt (log (m:ℝ)) 0 with hneg | hpos
    ·have h0 : phi N m≤0:=mul_nonpos_of_nonneg_of_nonpos (_kM _) hneg
     have hnn : 0≤4/9*(N:ℝ)^2*L:=by positivity
     linarith only[h0,hnn]
    ·have hm2:=mul_le_mul h1 h2 hpos.le (by positivity)
     dsimp[phi];linarith only[hm2]
   have hF0' : 1/2*(N:ℝ)^2*L ≤ log (F0 N:ℝ):=by
    have h1 : log (2*L)<1/40000*L:=(_kG hLpos).mp _c5
    have _ea : 1/2*L ≤ L - log (2*L)-1-4*log (2*L)/L:=by
     linarith only[h1,_i7,hL]
    have hm2:=_ky _ea (_kM (N:ℝ))
    linarith only[hm2,hF0,
     show (N:ℝ)^2*(1/2*L)=1/2*(N:ℝ)^2*L by ring]
   have _jw:(N:ℝ)^2*100000≤(N:ℝ)^2*L :=
    _ky hL.le (_kM (N:ℝ))
   linarith only[_ho,hF0',_jw,_kM (N:ℝ)]
lemma _aZ:∀ᶠ N:ℕ in atTop,
  let L:=log (N:ℝ)
  (∀ m:ℕ,1 ≤ m→(m:ℝ)<9/20*(N:ℝ)/L →
   phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
  (∀ m:ℕ,1 ≤ m→(m:ℝ)≤(N:ℝ)/(10*L) →
   phi N m - log (F0 N:ℝ) ≤
    -(1/5)*(N:ℝ)^2*log ((N:ℝ)/((m:ℝ)*L))) ∧
  (∀ m:ℕ,11/20*(N:ℝ)/L<(m:ℝ) → m < N →
   phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
  (∀ m:ℕ,5*(N:ℝ)/L≤(m:ℝ) → m ≤ N/3 →
   phi N m - log (F0 N:ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*L):=by
 filter_upwards[_at,
  tendsto_log_nat.eventually_gt_atTop 100000,
  tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/40000))]
  with N hF0 hL _c5
 dsimp only at hF0 hL _c5 ⊢
 set L:=log (N:ℝ)
 have hN1 : 1≤N:=by
  rcases _kp N with rfl | h
  ·simp[L] at hL;linarith
  ·exact h
 have hNpos:(0:ℝ)<(N:ℝ):=_kj.mpr hN1;have hLpos : 0 < L:=by linarith
 have _i7 : 4*log (2*L)/L<1/10000:=by rw[mul_div_assoc];linarith
 have hlog2 : log 2<7/10:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hrat_nn : 0 ≤ log (2*L)/L:=_kD (_kb (by linarith)) hLpos.le
 have _eZ:∀ m:ℕ,5*(N:ℝ)/L≤(m:ℝ) → m ≤ N/3 →
   phi N m - log (F0 N:ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*L:=by
  intro m hm hm3
  have hm1 : 1 ≤ m:=by
   rcases _kp m with rfl | h
   ·simp at hm;linarith[show (0:ℝ)<5*(N:ℝ)/L by positivity]
   ·exact h
  have hmN : m < N:=by omega
  have hp:=_aD hNpos hLpos hm1 hmN;dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ);have hc5 : 5 ≤ c:=by dsimp[c];rw[le_div_iff₀ hNpos];linarith[(div_le_iff₀ hLpos).mp hm]
  have hcL : c ≤ L/3:=by
   dsimp[c];rw[div_le_div_iff₀ hNpos (by norm_num)]
   have:(3:ℝ)*(m:ℝ)≤(N:ℝ):=by exact_mod_cast (show 3*m ≤ N by omega)
   nlinarith
  have hg : log (2*c) ≤ c-2:=by
   linarith[_bD (u:=2*c) (by linarith)]
  have he1 : 2*c*(log (2*L)/L) ≤ c/1000:=by nlinarith
  have he2 : 0≤2*c*log (2*c)/L :=
   _kD (by nlinarith[_kb (show (1:ℝ)≤2*c by linarith)]) hLpos.le
  have he3 : c^2/L ≤ c/3:=by rw[div_le_iff₀ hLpos];nlinarith
  have _ea : L - log (2*L)+log (2*c)-2*c +
    2*c*(log (2*L)/L)-2*c*log (2*c)/L+c^2/L -
    (L - log (2*L)-1-4*log (2*L)/L) ≤ -(1/2)*c:=by linarith
  have hm2:=_ky _ea (_kM (N:ℝ))
  have heq:(N:ℝ)^2*(-(1/2)*c) = -(1/2)*(m:ℝ)*(N:ℝ)*L:=by
   dsimp[c];field_simp
  linarith
 refine⟨?_,?_,?_,_eZ⟩
 ·intro m hm1 hm
  have hmN : m < N:=cast_lt.mp
   (lt_of_lt_of_le hm (by rw[div_le_iff₀ hLpos];nlinarith))
  have hp:=_aD hNpos hLpos hm1 hmN;dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ);have hcpos : 0 < c:=by positivity
  have hc : c<9/20:=by
   dsimp[c];rw[div_lt_iff₀ hNpos];linarith[(lt_div_iff₀ hLpos).mp hm]
  have _iG : log (2*c)-2*c ≤ log (9/10)-9/10:=by
   have h1:=log_le_sub_one_of_pos (show 0<(2*c)/(9/10) by positivity)
   rw[log_div (by positivity) (by norm_num)] at h1;linarith
  have he1 : 2*c*(log (2*L)/L)≤1/4000:=by nlinarith
  have he2 : -(2*c*log (2*c)/L)≤1/10000:=by
   rw[← neg_div,div_le_iff₀ hLpos]
   have:=_a6 (show 0<2*c by positivity);linarith
  have he3 : c^2/L≤1/10000:=by rw[div_le_iff₀ hLpos];nlinarith
  have _ea : L - log (2*L)+log (2*c)-2*c +
    2*c*(log (2*L)/L)-2*c*log (2*c)/L+c^2/L -
    (L - log (2*L)-1-4*log (2*L)/L) ≤ -(1/300):=by
   linarith[_bp]
  have hm2:=_ky _ea (_kM (N:ℝ));linarith
 ·intro m hm1 hm
  have hmN : m < N:=cast_lt.mp
   (lt_of_le_of_lt hm (by rw[div_lt_iff₀ (by positivity)];nlinarith))
  have hp:=_aD hNpos hLpos hm1 hmN;dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ);have hcpos : 0 < c:=by positivity
  have hc : c≤1/10:=by
   dsimp[c];rw[div_le_iff₀ hNpos]
   have:=(le_div_iff₀ (show (0:ℝ)<10*L by positivity)).mp hm;linarith
  rw[show (N:ℝ)/((m:ℝ)*L)=c⁻¹ by dsimp[c];rw[inv_div]]
  have hcinv : 10 ≤ c⁻¹:=by
   rw[show (10:ℝ)=(1/10:ℝ)⁻¹ by norm_num];exact inv_anti₀ hcpos hc
  have _gs:(22/10:ℝ) ≤ log c⁻¹ :=
   log_ten_gt.le.trans (log_le_log (by norm_num) hcinv)
  have hlog2c : log (2*c)=log 2 - log c⁻¹:=by
   rw[log_mul (by norm_num) hcpos.ne',log_inv];ring
  have he1 : 2*c*(log (2*L)/L)≤1/4000:=by nlinarith
  have he2 : -(2*c*log (2*c)/L)≤1/1000:=by
   rw[← neg_div,div_le_iff₀ hLpos]
   have:=_a6 (show 0<2*c by positivity);linarith
  have he3 : c^2/L≤1/1000:=by rw[div_le_iff₀ hLpos];nlinarith
  have _ea : L - log (2*L)+log (2*c)-2*c +
    2*c*(log (2*L)/L)-2*c*log (2*c)/L+c^2/L -
    (L - log (2*L)-1-4*log (2*L)/L) ≤ -(1/5)*log c⁻¹:=by
   have : log (2*c)-2*c-(-(1/5)*log c⁻¹) ≤ -(106/100):=by linarith
   linarith
  have hm2:=_ky _ea (_kM (N:ℝ));linarith
 ·exact fun m hm hmN=>_co hNpos hL _c5 hF0 _eZ hm hmN
noncomputable def _aC (N:ℕ):Finset (Fin N → Fin N → Fin N) :=
 letI:=Classical.decPred (@Assoc N)
 univ.filter Assoc
def _m {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Prop :=
 ∀ x∈A,∀ y∈A,op x y∉A
noncomputable def _o {N:ℕ} (op:Fin N → Fin N → Fin N):ℕ :=
 letI:=Classical.decPred (_m op)
 ((univ:Finset (Fin N)).powerset.filter (_m op)).sup Finset.card
lemma _aV {N:ℕ} (op:Fin N → Fin N → Fin N) :
  ∃ A:Finset (Fin N),_m op A∧A.card=_o op:=by
 classical
 let fam:=((univ:Finset (Fin N)).powerset.filter (_m op))
 have hne : fam.Nonempty:=⟨∅,_jN.mpr
  ⟨empty_mem_powerset _,fun _ h=>absurd h (_j0 _)⟩⟩
 obtain⟨A,hA,hsup⟩:=exists_mem_eq_sup fam hne Finset.card
 exact⟨A,(_jN.mp hA).2,hsup.symm⟩
lemma _' {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (hA : _m op A) : A.card ≤ _o op:=by
 classical
 exact Finset.le_sup (f:=Finset.card)
  (_jN.mpr ⟨mem_powerset.mpr (subset_univ A),hA⟩)
noncomputable def Dε:ℕ:=Classical.choose (⟨10^50,rfl⟩:∃ x:ℕ,x=10^50)
lemma Dε_def : Dε=10^50:=Classical.choose_spec (⟨10^50,rfl⟩:∃ x:ℕ,x=10^50)
def _O {N:ℕ} (op:Fin N → Fin N → Fin N) (g:Fin N)
  (R:Finset (Fin N)):Finset (Fin N) :=
 R.filter fun z=>∃ y∈R,y≠z∧op g y=z
def _aQ {N:ℕ} (op:Fin N → Fin N → Fin N) (g:Fin N)
  (R:Finset (Fin N)):Finset (Fin N) :=
 R.filter fun z=>∃ y∈R,y≠z∧op y g=z
lemma _al {N:ℕ} (op:Fin N → Fin N → Fin N)
  (R:Finset (Fin N)) {x y:Fin N} (_hx : x∈R) (hy : y∈R) :
  op x y∈Rᶜ∪_O op x R∪{y}:=by
 classical
 by_cases hR : op x y∈R
 ·by_cases heq : y=op x y
  ·exact _jT _ (mem_singleton.mpr heq.symm)
  ·refine _jS _ (_jT _ ?_)
   simp only[_O,mem_filter]
   exact⟨hR,y,hy,heq,rfl⟩
 ·exact _jS _ (_jS _ (_j3.mpr hR))
abbrev _ac (N:ℕ):=Fin N×Finset (Fin N)×(Fin N → Fin N)×(Fin N → Fin N)
def _T {N:ℕ} (op:Fin N → Fin N → Fin N) (K:ℕ) :
  Finset (Fin N) → List (_ac N) → Finset (Fin N) → Prop
 | R,[],R_end=>R_end=R∧∀ g:Fin N,(_O op g R).card<3*K
 | R,(g,Z,row,col) :: rest,R_end =>
   Z⊆R∧Z.card=K∧row=op g∧col=(fun a=>op a g) ∧
   (∀ z∈Z,∃ y∈R\Z,op g y=z)∧_T op K (R\Z) rest R_end
lemma _bU {N:ℕ} (op:Fin N → Fin N → Fin N) {K:ℕ} (hK : 1≤K) :
  ∀ R:Finset (Fin N),∃ (steps : List (_ac N)) (R_end:Finset (Fin N)),
   _T op K R steps R_end∧R_end⊆R ∧
   steps.length*K+R_end.card=R.card:=by
 classical
 intro R
 induction hn : R.card using Nat.strong_induction_on generalizing R with
 | _ n ih =>
  classical
  by_cases hex:∃ g:Fin N,3*K≤(_O op g R).card
  ·obtain⟨g,hg⟩:=hex
   have _i4:∀ z:Fin N,∃ y:Fin N,
     z∈_O op g R → y∈R∧y≠z∧op g y=z:=fun z=>by
    by_cases h:∃ y∈R,y≠z∧op g y=z
    ·rcases h with⟨y,hy⟩;exact⟨y,fun _=>hy⟩
    ·exact⟨z,fun hz=>absurd (_jN.mp hz).2 h⟩
   choose f hf using _i4
   obtain⟨Z,hZsub,_dY,hZind⟩ :=
    _au f K (_O op g R) (fun z hz=>(hf z hz).2.1) hg
   have hZR : Z⊆R:=hZsub.trans (_jV _ _)
   have hcard':(R\Z).card=n - K:=by
    rw[card_sdiff_of_subset hZR,hn,_dY]
   have hlt_n : n - K < n:=by have:=card_le_card hZR;omega
   obtain⟨rest,R_end,hv,hsub,hlen⟩:=ih (n - K) hlt_n (R\Z) hcard'
   refine⟨(g,Z,fun z=>op g z,fun u=>op u g) :: rest,R_end,
    ⟨hZR,_dY,rfl,rfl,fun z hz =>
     ⟨f z,_jP.mpr ⟨(hf z (hZsub hz)).1,hZind z hz⟩,
      (hf z (hZsub hz)).2.2⟩,hv⟩,
    hsub.trans _jQ,?_⟩
   ·simp only[List.length_cons]
    have hsd:(R\Z).card+K=R.card:=by
     rw[card_sdiff_of_subset hZR,_dY];have : K ≤ R.card:=_dY ▸ card_le_card hZR;omega
    rw[← hn];nlinarith
  ·push Not at hex
   exact⟨[],R,⟨rfl,fun x=>hex x⟩,Subset.rfl,by simp[hn]⟩
lemma _bl {N:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂) {K:ℕ} :
  ∀ {R R₁ R₂:Finset (Fin N)}{steps : List (_ac N)},
   _T op₁ K R steps R₁ → _T op₂ K R steps R₂ →
   (∀ x∈R₁,∀ y∈R₁,op₁ x y=op₂ x y) →
   R₁=R₂∧(∀ x∈R,∀ y∈R₁,op₁ x y=op₂ x y) ∧
    ((∀ c:Fin N,∀ u∈R₁,op₁ c u=op₂ c u) → ∀ a:Fin N,∀ y∈R,op₁ a y=op₂ a y)
 | R,R₁,R₂,[],hv₁,hv₂,_dC=>by
  rcases hv₁ with⟨rfl,_⟩;rcases hv₂ with⟨rfl,_⟩
  exact⟨rfl,_dC,fun hall a y hy=>hall a y hy⟩
 | R,R₁,R₂,(g,Z,row,col) :: rest,hv₁,hv₂,_dC=>by
  rcases hv₁ with⟨_,_,hrow₁,hcol₁,hwit₁,hrest₁⟩
  rcases hv₂ with⟨_,_,hrow₂,hcol₂,_,hrest₂⟩
  obtain⟨hReq,hphase1,hphase2⟩:=_bl ha₁ ha₂ hrest₁ hrest₂ _dC
  have hp1:∀ x∈R,∀ y∈R₁,op₁ x y=op₂ x y:=by
   intro x hx y hy;by_cases hxZ : x∈Z
   ·obtain⟨w,hw,hgw⟩:=hwit₁ x hxZ
    have hgw₂ : op₂ g w=x:=by rw[← hrow₂,hrow₁,hgw]
    calc
     op₁ x y=op₁ (op₁ g w) y:=by rw[hgw]
     _=op₁ g (op₁ w y):=ha₁ g w y
     _=op₂ g (op₁ w y):=by rw[← hrow₁,hrow₂]
     _=op₂ g (op₂ w y):=by rw[hphase1 w hw y hy]
     _=op₂ (op₂ g w) y:=(ha₂ g w y).symm
     _=op₂ x y:=by rw[hgw₂]
   ·exact hphase1 x (_jP.mpr ⟨hx,hxZ⟩) y hy
  refine⟨hReq,hp1,fun hall a y hy=>?_⟩
  by_cases hyZ : y∈Z
  ·obtain⟨w,hw,hgw⟩:=hwit₁ y hyZ
   have hgw₂ : op₂ g w=y:=by rw[← hrow₂,hrow₁,hgw]
   have _hL : op₁ a g=op₂ a g:=congr_fun (hcol₁.symm.trans hcol₂) a
   calc
    op₁ a y=op₁ a (op₁ g w):=by rw[hgw]
    _=op₁ (op₁ a g) w:=(ha₁ a g w).symm
    _=op₂ (op₁ a g) w:=hphase2 hall (op₁ a g) w hw
    _=op₂ (op₂ a g) w:=by rw[_hL]
    _=op₂ a (op₂ g w):=ha₂ a g w
    _=op₂ a y:=by rw[hgw₂]
  ·exact hphase2 hall a y (_jP.mpr ⟨hy,hyZ⟩)
lemma _aA {N:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂) {K:ℕ}{R₁ R₂:Finset (Fin N)}
  {steps : List (_ac N)}
  (hv₁ : _T op₁ K univ steps R₁)
  (hv₂ : _T op₂ K univ steps R₂)
  (_dC:∀ x∈R₁,∀ y∈R₁,op₁ x y=op₂ x y) : op₁=op₂:=by
 obtain⟨_,hp1,hp2⟩:=_bl ha₁ ha₂ hv₁ hv₂ _dC
 exact funext fun a=>funext fun b =>
  hp2 (fun c u hu=>hp1 c (_jW c) u hu) a b (_jW b)
lemma _bt (N t:ℕ) :
  Fintype.card (Fin t → _ac N)≤(N*2^N*N^(2*N))^t:=by
 have hstep : Fintype.card (_ac N)=N*2^N*N^(2*N):=by
  simp only[_ac,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun];rw[two_mul,pow_add];ring
 rw[Fintype.card_fun,Fintype.card_fin,hstep]
lemma _br (N s:ℕ) :
  ((univ:Finset (Finset (Fin N))).filter fun E=>E.card ≤ s).card ≤
   (N+1)^s:=by
 classical
 let decode:(Fin s → Option (Fin N)) → Finset (Fin N):=fun f =>
  (univ.image f).biUnion fun o=>match o with | none=>∅ | some x=>{x}
 have hsurj:((univ:Finset (Finset (Fin N))).filter fun E=>E.card ≤ s) ⊆
   univ.image decode:=by
  intro E hE;have hEs : E.card ≤ s:=(_jN.mp hE).2;let l:=E.toList;have hlen : l.length ≤ s:=by simpa[l] using hEs
  let f:Fin s → Option (Fin N):=fun i=>l[i.1]?;refine _jR.mpr ⟨f,_jW _,?_⟩
  ext x
  simp only[decode,mem_biUnion,mem_image,mem_univ,true_and]
  constructor
  ·rintro⟨o,⟨i,rfl⟩,hxo⟩
   cases hfi : f i with
   | none=>simp[hfi] at hxo
   | some y =>
    simp only[hfi,mem_singleton] at hxo;have _cO : x∈l:=List.mem_of_getElem? (hxo ▸ hfi);exact mem_toList.mp _cO
  ·intro hx
   have hxl : x∈l:=mem_toList.mpr hx;obtain⟨idx,hidx,hget⟩:=List.getElem_of_mem hxl
   refine⟨some x,⟨⟨idx,by omega⟩,?_⟩,mem_singleton_self x⟩
   simp[f,List.getElem?_eq_getElem hidx,hget]
 calc
  ((univ:Finset (Finset (Fin N))).filter fun E=>E.card ≤ s).card
   ≤ (univ.image decode).card:=card_le_card hsurj
  _≤(univ:Finset (Fin s → Option (Fin N))).card:=_jZ
  _=(N+1)^s:=by simp[Fintype.card_option]
lemma _bn {N:ℕ} (S:Finset (Fin N → Fin N → Fin N))
  (R:Finset (Fin N)) (K:ℕ)
  (_eW:∀ op∈S,∀ x:Fin N,(_O op x R).card≤3*K) :
  (S.image (fun op:Fin N → Fin N → Fin N=>fun x:Fin N=>_O op x R)).card ≤
   (N+1)^(3*K*N):=by
 let small:=(univ:Finset (Finset (Fin N))).filter fun E=>E.card≤3*K
 have h1:=_3 S univ
  (fun op x=>_O op x R) (fun _=>small) ((N+1)^(3*K))
  (fun op hop x _=>_jN.mpr ⟨_jW _,_eW op hop x⟩)
  (fun _ _=>_br N (3*K))
 let e:({x // x∈(univ:Finset (Fin N))} → Finset (Fin N)) ≃
   (Fin N → Finset (Fin N)) :=
  {toFun:=fun f x=>f ⟨x,_jW x⟩
   invFun:=fun f x=>f x.1
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 have heq : S.image (fun op=>fun x:Fin N=>_O op x R) =
   (S.image fun op=>fun x : {x // x∈(univ:Finset (Fin N))} =>
    _O op x.1 R).image e:=by rw[image_image];rfl
 rw[heq,card_image_of_injective _ e.injective];exact h1.trans (by rw[card_univ,Fintype.card_fin,← pow_mul])
lemma _bJ {N K:ℕ} (F:Finset (Fin N → Fin N → Fin N))
  (steps : List (_ac N)) (R:Finset (Fin N)) (E:Fin N → Finset (Fin N))
  (hF:∀ op∈F,Assoc op∧_T op K univ steps R ∧
   (∀ x,_O op x R=E x))
  (hE:∀ x,(E x).card≤3*K) :
  F.card≤(Rᶜ.card+3*K+1)^(R.card^2):=by
 let I:=R×ˢR;let P:Fin N×Fin N → Finset (Fin N):=fun p=>Rᶜ∪E p.1∪{p.2}
 have hB:∀ p∈I,(P p).card ≤ Rᶜ.card+3*K+1:=fun p _=>by
  have h1:=_jU (Rᶜ∪E p.1) {p.2};have h2:=_jU Rᶜ (E p.1);have h3:=hE p.1;rw[card_singleton] at h1;dsimp only[P];omega
 calc
  F.card ≤ ∏ _p∈I,(Rᶜ.card+3*K+1):=by
    refine _d F I (fun op p=>op p.1 p.2) P _
     (fun op₁ h₁ op₂ h₂ hag=>_aA (hF op₁ h₁).1 (hF op₂ h₂).1
      (hF op₁ h₁).2.1 (hF op₂ h₂).2.1
      (fun x hx y hy=>hag (x,y) (_jO.mpr ⟨hx,hy⟩)))
     (fun op hop p hp=>by
      rcases _jO.mp hp with⟨hx,hy⟩
      simpa[P,(hF op hop).2.2 p.1] using _al op R hx hy)
     hB
  _=(Rᶜ.card+3*K+1)^(R.card^2):=by
    rw[prod_const,card_product,sq]
lemma _bh {N K:ℕ}
  (F F_C4a:Finset (Fin N → Fin N → Fin N))
  (R W:Finset (Fin N)) (E:Fin N → Finset (Fin N))
  (_dI:Fin N×Fin N → Finset (Fin N))
  (k₄:ℕ)
  (_e6:∀ op∈F,Assoc op)
  (_fu:∀ a∈F,∀ b∈F,(∀ x∈R,∀ y∈R,a x y=b x y) → a=b)
  (_cB:∀ op∈F,∀ x∈R,∀ y∈R,op x y∈_dI (x,y))
  (_dP:∀ p,_dI p=W∪E p.1∪{p.2})
  (_cz:∀ p,(_dI p).card ≤ W.card+3*K+1)
  (hE:∀ x,(E x).card≤3*K)
  (_ec:∀ op∈F_C4a,op∈F)
  (_cH:∀ op∈F_C4a,∃ E'⊆R,E'.card=k₄ ∧
   ∀ e∈E',op e e=e∧(W.filter fun u=>op e u=u).card≤9*W.card/10) :
  F_C4a.card≤2^N*2^(k₄*W.card) *
   (9*W.card/10+3*K+1)^(k₄*R.card) *
   (W.card+3*K+1)^((R.card - k₄)*R.card):=by
 set w:=W.card;set r:=R.card;set B:=w+3*K+1
 let Fe:(Fin N → Fin N → Fin N) → Fin N → Finset (Fin N):=fun op e =>
  W.filter fun u=>op e u=u
 let _h8:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  if h : op∈F_C4a then (_cH op h).choose else ∅
 rw[mul_assoc (2^N),mul_assoc (2^N)]
 refine _b F_C4a _h8 (2^N) _
  ((_q F_C4a univ _h8 fun _ _=>subset_univ _).trans
   (by simp)) fun op₀ hop₀=>?_
 set E₀:=_h8 op₀
 have hE0 : E₀⊆R∧E₀.card=k₄:=by
  have hs:=(_cH op₀ hop₀).choose_spec;have heq : E₀=(_cH op₀ hop₀).choose:=by simp[E₀,_h8,dif_pos hop₀]
  exact⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
 let S₁:=F_C4a.filter fun op=>_h8 op=E₀
 let Feof:(Fin N → Fin N → Fin N)→({e // e∈E₀} → Finset (Fin N)):=fun op e =>
  Fe op e.1
 rw[mul_assoc];refine _b S₁ Feof (2^(k₄*w)) _ ?_ fun op₁ hop₁=>?_
 ·have h1:=_3 S₁ E₀ Fe (fun _=>W.powerset) (2^w)
   (fun _ _ _ _=>mem_powerset.mpr (_jV _ _))
   (fun _ _=>by rw[card_powerset])
  rwa [hE0.2,← pow_mul,mul_comm w k₄] at h1
 ·rcases _jN.mp hop₁ with⟨hop₁C,hE₁⟩
  have hsp₁:=(_cH op₁ hop₁C).choose_spec;have heq₁:(_cH op₁ hop₁C).choose=E₀:=by simpa[_h8,dif_pos hop₁C] using hE₁
  let _es:=9*w/10+3*K+1
  let Pal:Fin N×Fin N → Finset (Fin N):=fun p =>
   if p.1∈E₀ then Fe op₁ p.1∪E p.1∪{p.2} else _dI p
  let Bf:Fin N×Fin N → ℕ:=fun p=>if p.1∈E₀ then _es else B
  refine (_d _ (R×ˢR) (fun op p=>op p.1 p.2) Pal Bf
   (fun a ha b hb hag=>_fu a
    (_ec a (_jN.mp (_jN.mp ha).1).1)
    b (_ec b (_jN.mp (_jN.mp hb).1).1)
    fun x hx y hy=>hag (x,y) (_jO.mpr ⟨hx,hy⟩)) ?_ ?_).trans ?_
  ·intro a ha p hp
   rcases _jN.mp ha with⟨ha1,haFe⟩
   rcases _jN.mp ha1 with⟨haC,haE⟩
   have haF : a∈F:=_ec a haC;rcases _jO.mp hp with⟨hx,hy⟩
   dsimp[Pal]
   split_ifs with hxE
   ·have hm:=_cB a haF p.1 hx p.2 hy
    rw[_dP] at hm;simp only[mem_union] at hm ⊢;rcases hm with (hW | hEx) | hself
    ·have hspa:=(_cH a haC).choose_spec
     have heqa:(_cH a haC).choose=E₀:=by
      dsimp only[_h8] at haE;rwa [dif_pos haC] at haE
     have _hA : a p.1 p.1=p.1:=(hspa.2.2 p.1 (heqa.symm ▸ hxE)).1
     have _hD : a p.1 (a p.1 p.2)=a p.1 p.2:=by
      rw[← _e6 a haF,_hA]
     have _cO : a p.1 p.2∈Fe op₁ p.1:=by
      have _i3 : Fe a p.1=Fe op₁ p.1:=congr_fun haFe ⟨p.1,hxE⟩;rw[← _i3];exact mem_filter.mpr ⟨hW,_hD⟩
     exact Or.inl (Or.inl _cO)
    ·exact Or.inl (Or.inr hEx)
    ·exact Or.inr hself
   ·exact _cB a haF p.1 hx p.2 hy
  ·intro p _
   dsimp[Pal,Bf]
   split_ifs with hxE
   ·have h1:=_jU (Fe op₁ p.1∪E p.1) {p.2}
    have h2:=_jU (Fe op₁ p.1) (E p.1);have h3:(Fe op₁ p.1).card≤9*w/10:=(hsp₁.2.2 p.1 (heq₁.symm ▸ hxE)).2;have h4:=hE p.1;rw[card_singleton] at h1;dsimp[_es];omega
   ·exact _cz p
  ·have _c4 : R×ˢR=(E₀×ˢR)∪((R\E₀)×ˢR):=by
    ext p;simp only[mem_product,mem_union,Finset.mem_sdiff]
    exact⟨fun⟨hx,hy⟩=>if h : p.1∈E₀ then Or.inl ⟨h,hy⟩ else Or.inr ⟨⟨hx,h⟩,hy⟩,
     fun h=>by rcases h with⟨hx,hy⟩ | ⟨⟨hx,_⟩,hy⟩;exacts [⟨hE0.1 hx,hy⟩,⟨hx,hy⟩]⟩
   have _c9 : Disjoint (E₀×ˢR) ((R\E₀)×ˢR) :=
    _ka.mpr fun p hp1 hp2 =>
     (_jP.mp (_jO.mp hp2).1).2 (_jO.mp hp1).1
   rw[_c4,prod_union _c9]
   have hp1 : ∏ p∈E₀×ˢR,Bf p=_es^(k₄*r):=by
    calc
     ∏ p∈E₀×ˢR,Bf p = ∏ _p∈E₀×ˢR,_es :=
       prod_congr rfl fun p hp=>if_pos (_jO.mp hp).1
     _=_es^(k₄*r):=by rw[prod_const,card_product,hE0.2]
   have hp2 : ∏ p∈(R\E₀)×ˢR,Bf p=B^((r - k₄)*r):=by
    calc
     ∏ p∈(R\E₀)×ˢR,Bf p = ∏ _p∈(R\E₀)×ˢR,B :=
       prod_congr rfl fun p hp =>
        if_neg (_jP.mp (_jO.mp hp).1).2
     _=B^((r - k₄)*r):=by
       rw[prod_const,card_product,card_sdiff_of_subset hE0.1,
        hE0.2]
   rw[hp1,hp2]
lemma _bg {N K:ℕ} (hN : 1≤N)
  (F F_C4b:Finset (Fin N → Fin N → Fin N))
  (R:Finset (Fin N)) (E:Fin N → Finset (Fin N))
  (_dI:Fin N×Fin N → Finset (Fin N))
  (_e6:∀ op∈F,Assoc op)
  (_fu:∀ a∈F,∀ b∈F,(∀ x∈R,∀ y∈R,a x y=b x y) → a=b)
  (_cB:∀ op∈F,∀ x∈R,∀ y∈R,op x y∈_dI (x,y))
  (_dP:∀ p,_dI p=Rᶜ∪E p.1∪{p.2})
  (_cz:∀ p,(_dI p).card ≤ Rᶜ.card+3*K+1)
  (hE:∀ x,(E x).card≤3*K)
  (hsub:∀ op∈F_C4b,op∈F)
  (_cH:∀ op∈F_C4b,∃ e∈R,op e e=e ∧
   (R.filter fun x=>op e x=x).card ≤ N/10 ∧
   9*Rᶜ.card/10<(Rᶜ.filter fun u=>op e u=u).card) :
  F_C4b.card ≤ N*N^N*N^(Rᶜ.card*R.card) *
   (Rᶜ.card-9*Rᶜ.card/10+3*K+2)^((R.card - N/10-3*K)*R.card) *
   (Rᶜ.card+3*K+1)^(R.card^2-(R.card - N/10-3*K)*R.card):=by
 classical
 set W:=Rᶜ;set w:=W.card;set r:=R.card;set B:=w+3*K+1
 let Fe:(Fin N → Fin N → Fin N) → Fin N → Finset (Fin N):=fun op e =>
  W.filter fun u=>op e u=u
 let z0:Fin N:=⟨0,hN⟩
 let eof:(Fin N → Fin N → Fin N) → Fin N:=fun op =>
  if h : op∈F_C4b then (_cH op h).choose else z0
 let key:(Fin N → Fin N → Fin N) →
   Fin N×(Fin N → Fin N)×({p // p∈W×ˢR} → Fin N):=fun op =>
  (eof op,op (eof op),fun p=>op p.1.1 p.1.2)
 rw[mul_assoc (N*N^N*N^(w*r))]
 refine _b F_C4b key (N*N^N*N^(w*r)) _
  ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans (le_of_eq (by
   rw[card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_product,← mul_assoc])))
  fun op₀ hop₀=>?_
 have hsp₀:=(_cH op₀ hop₀).choose_spec;set e₀:=eof op₀;have _fU : e₀=(_cH op₀ hop₀).choose:=by simp[e₀,eof,dif_pos hop₀]
 have _iX : op₀ e₀ e₀=e₀:=_fU ▸ hsp₀.2.1;have _hD:(R.filter fun x=>op₀ e₀ x=x).card ≤ N/10:=_fU ▸ hsp₀.2.2.1;have hFe₀ : 9*w/10+1≤(Fe op₀ e₀).card:=_fU ▸ hsp₀.2.2.2;have hop₀F : op₀∈F:=hsub op₀ hop₀;set Fix₀:=R.filter fun z=>op₀ e₀ z=z;have _h2 : Fix₀⊆R:=_jV _ _
 have _hz:∀ x∈R,op₀ e₀ x∈W∨op₀ e₀ x∈Fix₀:=fun x _=>by
  by_cases hW : op₀ e₀ x∈W
  ·exact Or.inl hW
  ·refine Or.inr (_jN.mpr ⟨notMem_compl.mp hW,?_⟩)
   rw[← _e6 op₀ hop₀F e₀ e₀ x,_iX]
 set Bsm:=w-9*w/10+3*K+1;set S₁:=F_C4b.filter fun op=>key op=key op₀
 refine (_c S₁ (Fix₀×ˢR) (fun op p=>op p.1 p.2) _dI B
  (Bsm^((r - Fix₀.card)*r))
  (fun a ha p hp=>_cB a (hsub a (_jN.mp ha).1)
   p.1 (_h2 (_jO.mp hp).1) p.2 (_jO.mp hp).2)
  (fun p _=>_cz p) fun op₁ hop₁=>?_).trans ?_
 ·rw[filter_congr_decidable]
  set S₂:=S₁.filter fun op=>∀ p∈Fix₀×ˢR,op p.1 p.2=op₁ p.1 p.2
  let Pal:Fin N×Fin N → Finset (Fin N):=fun p =>
   (W.filter fun u=>op₀ e₀ u=op₁ (op₀ e₀ p.1) p.2)∪E p.1∪{p.2}
  have _iS:=(_jN.mp hop₁).2;simp only[key,Prod.mk.injEq] at _iS
  refine (_d S₂ ((R\Fix₀)×ˢR) (fun op p=>op p.1 p.2) Pal
   (fun _=>Bsm)
   (fun a ha b hb hag=>_fu a (hsub a (_jN.mp (_jN.mp ha).1).1)
    b (hsub b (_jN.mp (_jN.mp hb).1).1) fun x hx y hy=>by
     by_cases hxF : x∈Fix₀
     ·have hp:(x,y)∈Fix₀×ˢR:=_jO.mpr ⟨hxF,hy⟩
      exact ((_jN.mp ha).2 _ hp).trans ((_jN.mp hb).2 _ hp).symm
     ·exact hag (x,y) (_jO.mpr ⟨_jP.mpr ⟨hx,hxF⟩,hy⟩))
   ?_ ?_).trans (by
    rw[prod_const,card_product,card_sdiff_of_subset _h2])
  ·intro a ha p hp
   rcases _jN.mp ha with⟨ha1,haFix⟩
   rcases _jN.mp ha1 with⟨haC,haK⟩
   have haF : a∈F:=hsub a haC;rcases _jO.mp hp with⟨hx,hy⟩
   have hxR : p.1∈R:=(_jP.mp hx).1;simp only[key,Prod.mk.injEq] at haK;rcases haK with⟨hae,harow,haWR⟩
   have hrow:∀ u,a e₀ u=op₀ e₀ u:=fun u=>by have:=congr_fun harow u;rwa [hae] at this
   have hm:=_cB a haF p.1 hxR p.2 hy;rw[_dP] at hm;simp only[Pal,mem_union] at hm ⊢;rcases hm with (hW | hEx) | hself
   ·refine Or.inl (Or.inl (_jN.mpr ⟨hW,?_⟩))
    calc
     op₀ e₀ (a p.1 p.2)=a e₀ (a p.1 p.2):=(hrow _).symm
     _=a (a e₀ p.1) p.2:=(_e6 a haF e₀ p.1 p.2).symm
     _=a (op₀ e₀ p.1) p.2:=by rw[hrow]
     _=op₁ (op₀ e₀ p.1) p.2:=by
       rcases _hz p.1 hxR with huW | huF
       ·exact (congr_fun haWR ⟨(op₀ e₀ p.1,p.2),_jO.mpr ⟨huW,hy⟩⟩).trans
         (congr_fun _iS.2.2 ⟨(op₀ e₀ p.1,p.2),_jO.mpr ⟨huW,hy⟩⟩).symm
       ·exact haFix (op₀ e₀ p.1,p.2) (_jO.mpr ⟨huF,hy⟩)
   ·exact Or.inl (Or.inr hEx)
   ·exact Or.inr hself
  ·intro p _
   have _f8:(W.filter fun u=>op₀ e₀ u=op₁ (op₀ e₀ p.1) p.2).card ≤
     w+1-(Fe op₀ e₀).card :=
    _aU W (Fe op₀ e₀) (op₀ e₀) _
     (_jV _ _) (fun u hu=>(_jN.mp hu).2)
   have h1:=_jU
    ((W.filter fun u=>op₀ e₀ u=op₁ (op₀ e₀ p.1) p.2)∪E p.1) {p.2}
   have h2:=_jU
    (W.filter fun u=>op₀ e₀ u=op₁ (op₀ e₀ p.1) p.2) (E p.1)
   have h3:=hE p.1;rw[card_singleton] at h1;dsimp only[Pal,Bsm];omega
 ·
  rw[card_product];set t₀:=r - N/10-3*K;set d:=(r - Fix₀.card) - t₀;have _c4 : r - Fix₀.card=t₀+d:=by omega
  have hsum : Fix₀.card*r+d*r=r^2 - t₀*r:=by
   have hf_le : Fix₀.card ≤ r:=card_le_card _h2;have ht_le : t₀ ≤ r - Fix₀.card:=by omega
   have hfd : Fix₀.card+d=r - t₀:=by omega
   calc
    Fix₀.card*r+d*r=(Fix₀.card+d)*r:=(Nat.add_mul _ _ _).symm
    _=(r - t₀)*r:=by rw[hfd]
    _=r^2 - t₀*r:=by rw[Nat.sub_mul,sq]
  have _h3 : Bsm ≤ B:=by dsimp only[Bsm,B];omega
  calc
   B^(Fix₀.card*r)*Bsm^((r - Fix₀.card)*r)
    = B^(Fix₀.card*r)*(Bsm^(t₀*r)*Bsm^(d*r)):=by
      rw[_c4,Nat.add_mul,pow_add]
   _ ≤ B^(Fix₀.card*r)*(Bsm^(t₀*r)*B^(d*r)) :=
      _kq _ (_kq _ (_kv _h3 _))
   _=Bsm^(t₀*r)*B^(r^2 - t₀*r):=by
      rw[← hsum,pow_add];ring
   _≤(w-9*w/10+3*K+2)^(t₀*r)*B^(r^2 - t₀*r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp only[Bsm];omega) _)
lemma _a4 {N K:ℕ} (F:Finset (Fin N → Fin N → Fin N))
  (steps : List (_ac N)) (R:Finset (Fin N)) (E:Fin N → Finset (Fin N))
  (hN : 1≤N)
  (hF:∀ op∈F,Assoc op∧_T op K univ steps R ∧
   (∀ x,_O op x R=E x)∧Dε*_o op<(Dε-1)*N)
  (hE:∀ x,(E x).card≤3*K)
  (_d1 : 10*Dε*Rᶜ.card ≤ N)
  (_hK_small : 30*K ≤ N) :
  let w:=Rᶜ.card;let r:=R.card;let B:=w+3*K+1;let _cx:=N/(10*Dε);let _ct:=N/(6*Dε)
  F.card ≤
   2*(2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10))) +
   (2^N*N^(2*(_ct/5))*N^(2*w*N)*B^((r - _ct/5)*r)) +
   (2^N*N^(_ct/3)*N^(2*w*N) *
    B^((r - _ct/3)*r+(_ct/3)*(N/10+3*K))) +
   (N*2^N*N^N*B^(r*(r - N/30))) +
   (2^N*N^(_ct/3)*N^(2*w*N) *
    B^(r*(r - _ct/3)+(_ct/3)*(2*(N/10)))) +
   (2^N*2^((_ct/2)*w)*(9*w/10+3*K+1)^((_ct/2)*r) *
    B^((r - _ct/2)*r)) +
   (N*N^N*N^(w*r)*(w-9*w/10+3*K+2)^((r - N/10-3*K)*r) *
    B^(r^2-(r - N/10-3*K)*r)):=by
 classical
 intro w r B _cx _ct
 have hwr : w+r=N:=by
  dsimp[w,r];simp[card_compl_add_card]
 have hBpos : 1≤B:=by dsimp[B];omega
 let W:=Rᶜ;have _e8 : W.card=w:=rfl
 let border:Finset (Fin N×Fin N) :=
  (univ×ˢW)∪(W×ˢuniv)
 have _db : border.card≤2*w*N:=by
  refine (_jU _ _).trans ?_
  simp only[card_product,card_univ,Fintype.card_fin,_e8];linarith
 let _hb:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  R.filter fun y=>N/10<(R.filter fun z=>op y z=z).card
 let _ha:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  R.filter fun x=>N/10<(R.filter fun z=>op z x=z).card
 let F_HL:=F.filter fun op=>_cx≤(_hb op).card;let F_HR:=F.filter fun op=>_cx≤(_ha op).card;let F':=F.filter fun op=>(_hb op).card < _cx∧(_ha op).card < _cx;let _dF:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op=>R\(_hb op∪_ha op)
 let Pof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (_dF op).filter fun v=>∃ x∈_dF op,∃ y∈_dF op,x≠v∧y≠v∧op x y=v
 let Lof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (_dF op).filter fun v=>∃ y∈_dF op,y≠v∧op v y=v
 let Mof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (_dF op).filter fun v=>∃ x∈_dF op,x≠v∧op x v=v
 let Eof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (_dF op).filter fun v=>op v v=v
 let F_C1:=F'.filter fun op=>_ct≤(Pof op).card;let F_C2:=F'.filter fun op=>_ct≤(Lof op).card;let F_C3a:=F'.filter fun op=>∃ g:Fin N,N/10<(_aQ op g R).card
 let F_C3b:=F'.filter fun op =>
  _ct≤(Mof op).card∧∀ g:Fin N,(_aQ op g R).card ≤ N/10
 let Fe:(Fin N → Fin N → Fin N) → Fin N → Finset (Fin N):=fun op e =>
  W.filter fun u=>op e u=u
 let F_C4a:=F'.filter fun op =>
  _ct/2≤((Eof op).filter fun e=>(Fe op e).card≤9*w/10).card
 let F_C4b:=F'.filter fun op=>∃ e∈Eof op,9*w/10<(Fe op e).card
 have _jd : F⊆F_HL∪F_HR∪F_C1∪F_C2∪F_C3a∪F_C3b∪F_C4a∪F_C4b:=by
  intro op hop;simp only[mem_union];by_cases h1 : _cx≤(_hb op).card
  ·have : op∈F_HL:=_jN.mpr ⟨hop,h1⟩;tauto
  by_cases h2 : _cx≤(_ha op).card
  ·have : op∈F_HR:=_jN.mpr ⟨hop,h2⟩;tauto
  have hop' : op∈F':=_jN.mpr ⟨hop,Nat.lt_of_not_le h1,Nat.lt_of_not_le h2⟩;let A0:=_dF op\(Pof op∪Lof op∪Mof op∪Eof op)
  have _eC : _m op A0:=by
   intro x hx y hy hxy;have hxR : x∈_dF op:=(_jP.mp hx).1;have hyR : y∈_dF op:=(_jP.mp hy).1;rcases _jP.mp hxy with⟨hvR,hvnot⟩
   apply hvnot;simp only[mem_union]
   by_cases hxv : x=op x y
   ·by_cases hyv : y=op x y
    ·right;exact _jN.mpr ⟨hvR,by
      have h1 : op (op x y) (op x y)=op x y:=by
       nth_rw 1 [← hxv];nth_rw 1 [← hyv]
      exact h1⟩
    ·left;left;right
     exact _jN.mpr ⟨hvR,y,hyR,hyv,by
      have h1 : op (op x y) y=op x y:=by nth_rw 1 [← hxv]
      exact h1⟩
   ·by_cases hyv : y=op x y
    ·left;right
     exact _jN.mpr ⟨hvR,x,hxR,hxv,by
      have h1 : op x (op x y)=op x y:=by nth_rw 1 [← hyv]
      exact h1⟩
    ·left;left;left
     exact _jN.mpr ⟨hvR,x,hxR,y,hyR,hxv,hyv,rfl⟩
  have hA0 : Dε*A0.card<(Dε-1)*N :=
   lt_of_le_of_lt (_kq Dε (_' _eC)) (hF op hop).2.2.2
  have hR1 : r-2*_cx≤(_dF op).card:=by
   have hs:=le_card_sdiff (_hb op∪_ha op) R;have hu:=_jU (_hb op) (_ha op);dsimp[_dF,r] at *;omega
  have h4 : _ct≤(Pof op).card∨_ct≤(Lof op).card ∨
    _ct≤(Mof op).card∨_ct≤(Eof op).card:=by
   have hs:=le_card_sdiff (Pof op∪Lof op∪Mof op∪Eof op) (_dF op);have hu1:=_jU (Pof op∪Lof op∪Mof op) (Eof op);have hu2:=_jU (Pof op∪Lof op) (Mof op);have hu3:=_jU (Pof op) (Lof op)
   have hr2 : r≤2*_cx+(_dF op).card:=by
    have:=hR1;omega
   have ha2:(_dF op).card ≤
     (Pof op).card+(Lof op).card+(Mof op).card+(Eof op).card+A0.card:=by
    have h1:(_dF op).card-(Pof op∪Lof op∪Mof op∪Eof op).card ≤ A0.card:=hs
    have h2:(Pof op∪Lof op∪Mof op∪Eof op).card ≤
      (Pof op).card+(Lof op).card+(Mof op).card+(Eof op).card:=by
     linarith[hu1,hu2,hu3]
    exact (Nat.le_add_of_sub_le h1).trans (by linarith)
   have hDε : 10≤Dε:=by rw[Dε_def];norm_num
   have hht : 10*Dε*_cx ≤ N:=_kn N (10*Dε);have hct : 6*Dε*_ct ≤ N:=_kn N (6*Dε)
   by_contra! hlt
   have hbd:∀ x,x < _ct→6*Dε*x ≤ N:=fun x hx =>
    (_kq (6*Dε) hx.le).trans hct
   have hp:=hbd _ hlt.1;have hl:=hbd _ hlt.2.1;have hm:=hbd _ hlt.2.2.1;have he:=hbd _ hlt.2.2.2
   have hsum : 30*Dε*r≤30*(2*(Dε*_cx)) +
     5*(6*Dε*(Pof op).card+6*Dε*(Lof op).card +
        6*Dε*(Mof op).card+6*Dε*(Eof op).card)+30*(Dε*A0.card):=by
    have:=_kq (30*Dε) (hr2.trans (Nat.add_le_add_left ha2 _))
    exact this.trans (le_of_eq (by ring))
   have hht' : 10*(Dε*_cx)≤N:=by rwa [mul_assoc] at hht
   have _gi:(Dε-1)*N+N=Dε*N:=by
    have hd1 : 1≤Dε:=le_trans (by norm_num) hDε
    have h0:=Nat.add_mul (Dε-1) 1 N;rw[one_mul,sub_add_cancel hd1] at h0;exact h0.symm
   have hrw : r+Rᶜ.card=N:=by
    have:=card_add_card_compl R;dsimp only[r];omega
   have hDr : Dε*r+Dε*Rᶜ.card=Dε*N:=by rw[← mul_add,hrw]
   have hw' : 10*(Dε*Rᶜ.card)≤N:=by have:=_d1;rwa [mul_assoc] at this
   have hmulr : 30*(Dε*r)=30*Dε*r:=(mul_assoc 30 Dε r).symm;linarith
  rcases h4 with hP | hL | hM | hE4
  ·have : op∈F_C1:=_jN.mpr ⟨hop',hP⟩;tauto
  ·have : op∈F_C2:=_jN.mpr ⟨hop',hL⟩;tauto
  ·by_cases h3a:∃ g:Fin N,N/10<(_aQ op g R).card
   ·have : op∈F_C3a:=_jN.mpr ⟨hop',h3a⟩;tauto
   ·push Not at h3a
    have : op∈F_C3b:=_jN.mpr ⟨hop',hM,h3a⟩;tauto
  ·by_cases h4b:∃ e∈Eof op,9*w/10<(Fe op e).card
   ·have : op∈F_C4b:=_jN.mpr ⟨hop',h4b⟩;tauto
   ·push Not at h4b
    have hfilt:(Eof op).filter (fun e=>(Fe op e).card≤9*w/10)=Eof op :=
     filter_true_of_mem h4b
    have : op∈F_C4a:=mem_filter.mpr ⟨hop',by rw[hfilt];omega⟩
    tauto
 have _fu:∀ op₁∈F,∀ op₂∈F,(∀ x∈R,∀ y∈R,op₁ x y=op₂ x y) → op₁=op₂ :=
  fun op₁ h₁ op₂ h₂=>_aA (hF op₁ h₁).1 (hF op₂ h₂).1
   (hF op₁ h₁).2.1 (hF op₂ h₂).2.1
 let _dI:Fin N×Fin N → Finset (Fin N):=fun p=>W∪E p.1∪{p.2}
 have _cB:∀ op∈F,∀ x∈R,∀ y∈R,op x y∈_dI (x,y):=fun op hop x hx y hy=>by
  simpa[_dI,W,(hF op hop).2.2.1 x] using _al op R hx hy
 have _cz:∀ p:Fin N×Fin N,(_dI p).card ≤ B:=fun p=>by
  have h1:=_jU (W∪E p.1) {p.2};have h2:=_jU W (E p.1);have h3:=hE p.1;rw[card_singleton] at h1;dsimp only[_dI];change (W∪E p.1∪{p.2}).card ≤ w+3*K+1;omega
 have hb_HL : F_HL.card≤2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10)):=by
  have _cH:∀ op∈F_HL,∃ H⊆R,H.card=_cx ∧
    ∀ y∈H,N/10≤(R.filter fun z=>op y z=z).card:=fun op hop=>by
   obtain⟨H,hHsub,hHc⟩:=exists_subset_card_eq (_jN.mp hop).2
   exact⟨H,hHsub.trans (_jV _ _),hHc,
    fun y hy=>Nat.le_of_lt (_jN.mp (hHsub hy)).2⟩
  let Hof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op∈F_HL then (_cH op h).choose else ∅
  rw[mul_assoc]
  refine _b F_HL Hof (2^N) _
   ((_q F_HL univ Hof fun _ _=>subset_univ _).trans
    (by simp)) fun op₀ hop₀=>?_
  set H₀:=Hof op₀
  have hH0 : H₀⊆R∧H₀.card=_cx ∧
    ∀ op∈F_HL,Hof op=H₀ → ∀ y∈H₀,N/10≤(R.filter fun z=>op y z=z).card:=by
   have hs0:=(_cH op₀ hop₀).choose_spec;have _i8 : H₀=(_cH op₀ hop₀).choose:=by simp[H₀,Hof,dif_pos hop₀]
   refine⟨_i8 ▸ hs0.1,_i8 ▸ hs0.2.1,fun op hop hH=>?_⟩
   have hsp:=(_cH op hop).choose_spec
   have:(_cH op hop).choose=H₀:=by simpa[Hof,dif_pos hop] using hH
   exact this ▸ hsp.2.2
  let Fixof:(Fin N → Fin N → Fin N)→({y // y∈H₀} → Finset (Fin N)):=fun op y =>
   R.filter fun z=>op y.1 z=z
  let S₁:=F_HL.filter fun op=>Hof op=H₀;refine _b S₁ Fixof (2^(_cx*N)) (B^(r^2 - _cx*(N/10))) ?_ ?_
  ·have:(S₁.image Fixof).card≤(2^N)^H₀.card:=by
    refine (card_le_card (t:=univ) (fun _ _=>_jW _)).trans ?_
    rw[card_univ,Fintype.card_fun,Fintype.card_finset,
     Fintype.card_fin,Fintype.card_coe]
   rwa [hH0.2.1,← pow_mul,mul_comm N _cx] at this
  ·intro op₁ hop₁
   rcases _jN.mp hop₁ with⟨_ek,hHop₁⟩
   let Z:Finset (Fin N×Fin N):=H₀.biUnion fun y =>
    (R.filter fun z=>op₁ y z=z).map
     ⟨fun z=>(y,z),fun _ _ h=>(Prod.mk.inj h).2⟩
   have hZsub : Z⊆R×ˢR:=by
    intro p hp;simp only[Z,mem_biUnion,Finset.mem_map] at hp;rcases hp with⟨y,hy,z,hz,rfl⟩
    exact _jO.mpr ⟨hH0.1 hy,(_jN.mp hz).1⟩
   have _dY : _cx*(N/10)≤Z.card:=by
    rw[card_biUnion (fun y₁ _ y₂ _ hne=>Finset.disjoint_left.mpr fun p hp1 hp2=>by
     simp only[Finset.mem_map] at hp1 hp2;rcases hp1 with⟨_,_,rfl⟩;rcases hp2 with⟨_,_,h⟩
     exact hne (Prod.mk.inj h.symm).1)]
    calc
     _cx*(N/10) = ∑ _y∈H₀,(N/10):=by
       rw[sum_const,smul_eq_mul,hH0.2.1]
     _ ≤ ∑ y∈H₀,((R.filter fun z=>op₁ y z=z).map _).card :=
       _j1 fun y hy=>by
        rw[card_map];exact hH0.2.2 op₁ _ek hHop₁ y hy
   let I:=(R×ˢR)\Z
   refine (_d _ I (fun op p=>op p.1 p.2) _dI (fun _=>B) ?_ ?_
    (fun p _=>_cz p)).trans ?_
   ·intro a ha b hb hag
    rcases _jN.mp ha with⟨ha1,haFix⟩
    rcases _jN.mp hb with⟨hb1,hbFix⟩
    have haF : a∈F:=(_jN.mp (_jN.mp ha1).1).1;have hbF : b∈F:=(_jN.mp (_jN.mp hb1).1).1;refine _fu a haF b hbF fun x hx y hy=>?_
    by_cases hxy:(x,y)∈Z
    ·simp only[Z,mem_biUnion,Finset.mem_map] at hxy
     rcases hxy with⟨x',hx',y',hy',heqp⟩
     rcases Prod.mk.inj heqp with⟨rfl,rfl⟩
     have hay : y'∈Fixof a ⟨x',hx'⟩:=by rw[congr_fun haFix ⟨x',hx'⟩];exact hy'
     have hby : y'∈Fixof b ⟨x',hx'⟩:=by rw[congr_fun hbFix ⟨x',hx'⟩];exact hy'
     exact (_jN.mp hay).2.trans (_jN.mp hby).2.symm
    ·exact hag (x,y) (_jP.mpr ⟨_jO.mpr ⟨hx,hy⟩,hxy⟩)
   ·intro a ha p hp
    have haF : a∈F:=(_jN.mp (_jN.mp
     (_jN.mp ha).1).1).1
    rcases _jO.mp (_jQ hp) with⟨hx,hy⟩
    exact _cB a haF p.1 hx p.2 hy
   ·rw[prod_const,card_sdiff_of_subset hZsub,card_product,← sq]
    exact Nat.pow_le_pow_right hBpos (by dsimp[r];omega)
 have hb_HR : F_HR.card≤2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10)):=by
  have _cH:∀ op∈F_HR,∃ H⊆R,H.card=_cx ∧
    ∀ x∈H,N/10≤(R.filter fun z=>op z x=z).card:=fun op hop=>by
   obtain⟨H,hHsub,hHc⟩:=exists_subset_card_eq (_jN.mp hop).2
   exact⟨H,hHsub.trans (_jV _ _),hHc,
    fun x hx=>Nat.le_of_lt (_jN.mp (hHsub hx)).2⟩
  let Hof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op∈F_HR then (_cH op h).choose else ∅
  rw[mul_assoc]
  refine _b F_HR Hof (2^N) _
   ((_q F_HR univ Hof fun _ _=>subset_univ _).trans
    (by simp)) fun op₀ hop₀=>?_
  set H₀:=Hof op₀
  have hH0 : H₀⊆R∧H₀.card=_cx ∧
    ∀ op∈F_HR,Hof op=H₀ → ∀ x∈H₀,N/10≤(R.filter fun z=>op z x=z).card:=by
   have hs0:=(_cH op₀ hop₀).choose_spec;have _i8 : H₀=(_cH op₀ hop₀).choose:=by simp[H₀,Hof,dif_pos hop₀]
   refine⟨_i8 ▸ hs0.1,_i8 ▸ hs0.2.1,fun op hop hH=>?_⟩
   have hsp:=(_cH op hop).choose_spec
   have:(_cH op hop).choose=H₀:=by simpa[Hof,dif_pos hop] using hH
   exact this ▸ hsp.2.2
  let Fixof:(Fin N → Fin N → Fin N)→({x // x∈H₀} → Finset (Fin N)):=fun op x =>
   R.filter fun z=>op z x.1=z
  let S₁:=F_HR.filter fun op=>Hof op=H₀;refine _b S₁ Fixof (2^(_cx*N)) (B^(r^2 - _cx*(N/10))) ?_ ?_
  ·have:(S₁.image Fixof).card≤(2^N)^H₀.card :=
    (card_le_card (t:=univ) (fun _ _=>_jW _)).trans
     (by rw[card_univ,Fintype.card_fun,Fintype.card_finset,
      Fintype.card_fin,Fintype.card_coe])
   rwa [hH0.2.1,← pow_mul,mul_comm N _cx] at this
  ·intro op₁ hop₁
   rcases _jN.mp hop₁ with⟨_ek,hHop₁⟩
   let Z:Finset (Fin N×Fin N):=H₀.biUnion fun x =>
    (R.filter fun z=>op₁ z x=z).map
     ⟨fun z=>(z,x),fun _ _ h=>(Prod.mk.inj h).1⟩
   have hZsub : Z⊆R×ˢR:=by
    intro p hp;simp only[Z,mem_biUnion,Finset.mem_map] at hp;rcases hp with⟨x,hx,z,hz,rfl⟩
    exact _jO.mpr ⟨(_jN.mp hz).1,hH0.1 hx⟩
   have _dY : _cx*(N/10)≤Z.card:=by
    rw[card_biUnion (fun x₁ _ x₂ _ hne=>Finset.disjoint_left.mpr fun p hp1 hp2=>by
     simp only[Finset.mem_map] at hp1 hp2;rcases hp1 with⟨_,_,rfl⟩;rcases hp2 with⟨_,_,h⟩
     exact hne (Prod.mk.inj h.symm).2)]
    calc
     _cx*(N/10) = ∑ _x∈H₀,(N/10):=by
       rw[sum_const,smul_eq_mul,hH0.2.1]
     _ ≤ ∑ x∈H₀,((R.filter fun z=>op₁ z x=z).map _).card :=
       _j1 fun x hx=>by
        rw[card_map];exact hH0.2.2 op₁ _ek hHop₁ x hx
   let I:=(R×ˢR)\Z
   refine (_d _ I (fun op p=>op p.1 p.2) _dI (fun _=>B) ?_ ?_
    (fun p _=>_cz p)).trans ?_
   ·intro a ha b hb hag
    rcases _jN.mp ha with⟨ha1,haFix⟩
    rcases _jN.mp hb with⟨hb1,hbFix⟩
    have haF : a∈F:=(_jN.mp (_jN.mp ha1).1).1;have hbF : b∈F:=(_jN.mp (_jN.mp hb1).1).1;refine _fu a haF b hbF fun x hx y hy=>?_
    by_cases hxy:(x,y)∈Z
    ·simp only[Z,mem_biUnion,Finset.mem_map] at hxy
     rcases hxy with⟨y',hy',x',hx',heqp⟩
     rcases Prod.mk.inj heqp with⟨rfl,rfl⟩
     have hax : x'∈Fixof a ⟨y',hy'⟩:=by rw[congr_fun haFix ⟨y',hy'⟩];exact hx'
     have hbx : x'∈Fixof b ⟨y',hy'⟩:=by rw[congr_fun hbFix ⟨y',hy'⟩];exact hx'
     exact (_jN.mp hax).2.trans (_jN.mp hbx).2.symm
    ·exact hag (x,y) (_jP.mpr ⟨_jO.mpr ⟨hx,hy⟩,hxy⟩)
   ·intro a ha p hp
    have haF : a∈F:=(_jN.mp (_jN.mp
     (_jN.mp ha).1).1).1
    rcases _jO.mp (_jQ hp) with⟨hx,hy⟩
    exact _cB a haF p.1 hx p.2 hy
   ·rw[prod_const,card_sdiff_of_subset hZsub,card_product,← sq]
    exact Nat.pow_le_pow_right hBpos (by dsimp[r];omega)
 have hb_C1 : F_C1.card ≤
   2^N*N^(2*(_ct/5))*N^(2*w*N)*B^((r - _ct/5)*r):=by
  set k₁:=_ct/5
  have _cH:∀ op∈F_C1,∃ Z⊆R,Z.card=k₁ ∧
    ∀ v∈Z,∃ x∈R\Z,∃ y∈R\Z,op x y=v:=fun op hop=>by
   have _c' : 5*k₁≤(Pof op).card :=
    (_kn _ct 5).trans (_jN.mp hop).2
   have hex:∀ v,(∃ x∈_dF op,∃ y∈_dF op,x≠v∧y≠v∧op x y=v) →
     ∃ p:Fin N×Fin N,p.1∈_dF op∧p.2∈_dF op∧p.1≠v∧p.2≠v ∧
      op p.1 p.2=v:=fun v ⟨x,hx,y,hy,h1,h2,h3⟩=>⟨(x,y),hx,hy,h1,h2,h3⟩
   let z0:Fin N:=⟨0,hN⟩
   let wp:Fin N → Fin N×Fin N:=fun v =>
    if h:∃ x∈_dF op,∃ y∈_dF op,x≠v∧y≠v∧op x y=v
    then (hex v h).choose else (z0,z0)
   obtain⟨Z,hZP,hZc,hZind⟩:=_b1 (fun v=>(wp v).1) (fun v=>(wp v).2)
    k₁ (Pof op) (fun v hv=>by
     have h:=(_jN.mp hv).2;simp only[wp,dif_pos h]
     exact⟨(hex v h).choose_spec.2.2.1,(hex v h).choose_spec.2.2.2.1⟩) _c'
   have hZR : Z⊆R:=hZP.trans ((_jV _ _).trans _jQ)
   refine⟨Z,hZR,hZc,fun v hv=>?_⟩
   have h:=(_jN.mp (hZP hv)).2;have hsp:=(hex v h).choose_spec;have _eC:=hZind v hv;simp only[wp,dif_pos h] at _eC
   exact⟨(hex v h).choose.1,_jP.mpr ⟨_jQ hsp.1,_eC.1⟩,
    (hex v h).choose.2,_jP.mpr ⟨_jQ hsp.2.1,_eC.2⟩,
    hsp.2.2.2.2⟩
  let Zof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op∈F_C1 then (_cH op h).choose else ∅
  rw[mul_assoc (2^N),mul_assoc (2^N)]
  refine _b F_C1 Zof (2^N) _
   ((_q F_C1 univ Zof fun _ _=>subset_univ _).trans
    (by simp)) fun op₀ hop₀=>?_
  set Z₀:=Zof op₀
  have hZ0 : Z₀⊆R∧Z₀.card=k₁:=by
   have hs:=(_cH op₀ hop₀).choose_spec;have heq : Z₀=(_cH op₀ hop₀).choose:=by simp[Z₀,Zof,dif_pos hop₀]
   exact⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
  let S₁:=F_C1.filter fun op=>Zof op=Z₀
  have _cX:∀ op∈S₁,∀ v : {v // v∈Z₀},
    ∃ p:Fin N×Fin N,p.1∈R\Z₀∧p.2∈R\Z₀∧op p.1 p.2=v.1:=by
   intro op hop v;rcases _jN.mp hop with⟨hopC,hZeq⟩
   have hs:=(_cH op hopC).choose_spec;have heq:(_cH op hopC).choose=Z₀:=by simpa[Zof,dif_pos hopC] using hZeq
   obtain⟨x,hx,y,hy,hxy⟩:=hs.2.2 v.1 (heq.symm ▸ v.2)
   exact⟨(x,y),heq ▸ hx,heq ▸ hy,hxy⟩
  let z0:Fin N:=⟨0,hN⟩
  let Wof:(Fin N → Fin N → Fin N)→({v // v∈Z₀} → Fin N×Fin N):=fun op v =>
   if h : op∈S₁ then (_cX op h v).choose else (z0,z0)
  rw[mul_assoc];refine _b S₁ Wof (N^(2*k₁)) _ ?_ fun op₁ hop₁=>?_
  ·refine (card_le_card (t:=univ) (fun _ _=>_jW _)).trans ?_
   rw[card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,hZ0.2,two_mul,pow_add,← mul_pow]
  ·let S₂:=S₁.filter fun op=>Wof op=Wof op₁
   refine _b S₂
    (fun op=>fun p : {p // p∈border}=>op p.1.1 p.1.2)
    (N^(2*w*N)) (B^((r - k₁)*r))
    ((_S S₂ border (fun op p=>op p.1 p.2)).trans
     (by rw[Fintype.card_fin];exact Nat.pow_le_pow_right hN _db))
    fun op₂ hop₂=>?_
   let I:=(R\Z₀)×ˢR
   refine (_d _ I (fun op p=>op p.1 p.2) _dI (fun _=>B) ?_ ?_
    (fun p _=>_cz p)).trans ?_
   ·intro a ha b hb hag
    rcases _jN.mp ha with⟨ha2,haBd⟩
    rcases _jN.mp hb with⟨hb2,hbBd⟩
    rcases _jN.mp ha2 with⟨ha1,haW⟩
    rcases _jN.mp hb2 with⟨hb1,hbW⟩
    have haF : a∈F :=
     (_jN.mp (_jN.mp (_jN.mp ha1).1).1).1
    have hbF : b∈F :=
     (_jN.mp (_jN.mp (_jN.mp hb1).1).1).1
    have hbd:∀ p∈border,a p.1 p.2=b p.1 p.2:=fun p hp =>
     congr_fun (haBd.trans hbBd.symm) ⟨p,hp⟩
    have _cU:∀ x∈R\Z₀,∀ y∈R,a x y=b x y:=fun x hx y hy =>
     hag (x,y) (_jO.mpr ⟨hx,hy⟩)
    refine _fu a haF b hbF fun x hx y hy=>?_
    by_cases hxZ : x∈Z₀
    ·have hwa:=(_cX a ha1 ⟨x,hxZ⟩).choose_spec
     have hwb:=(_cX b hb1 ⟨x,hxZ⟩).choose_spec;set p:=(_cX a ha1 ⟨x,hxZ⟩).choose
     have _gl:(_cX b hb1 ⟨x,hxZ⟩).choose=p:=by
      have:=congr_fun (hbW.trans haW.symm) ⟨x,hxZ⟩
      simp only[Wof,dif_pos ha1,dif_pos hb1] at this;exact this
     rw[_gl] at hwb;have hyz : a p.2 y=b p.2 y:=_cU p.2 hwa.2.1 y hy
     calc
      a x y=a (a p.1 p.2) y:=by rw[hwa.2.2]
      _=a p.1 (a p.2 y):=(hF a haF).1 p.1 p.2 y
      _=a p.1 (b p.2 y):=by rw[hyz]
      _=b p.1 (b p.2 y):=by
        by_cases hu : b p.2 y∈R
        ·exact _cU p.1 hwa.1 (b p.2 y) hu
        ·exact hbd (p.1,b p.2 y) (_jS _
          (_jO.mpr ⟨_jW _,_j3.mpr hu⟩))
      _=b (b p.1 p.2) y:=((hF b hbF).1 p.1 p.2 y).symm
      _=b x y:=by rw[hwb.2.2]
    ·exact _cU x (_jP.mpr ⟨hx,hxZ⟩) y hy
   ·intro a ha p hp
    have haF : a∈F:=(_jN.mp (_jN.mp (_jN.mp
     (_jN.mp (_jN.mp ha).1).1).1).1).1
    rcases _jO.mp hp with⟨hx,hy⟩
    exact _cB a haF p.1 (_jQ hx) p.2 hy
   ·rw[prod_const,card_product,card_sdiff_of_subset hZ0.1,hZ0.2]
 have hb_C2 : F_C2.card≤2^N*N^(_ct/3)*N^(2*w*N) *
   B^((r - _ct/3)*r+(_ct/3)*(N/10+3*K)):=by
  set k₂:=_ct/3
  have _cH:∀ op∈F_C2,∃ Z⊆R,Z.card=k₂ ∧
    ∀ v∈Z,∃ y∈R\Z,y∉_hb op∧op v y=v:=fun op hop=>by
   have _c' : 3*k₂≤(Lof op).card :=
    (_kn _ct 3).trans (_jN.mp hop).2
   let yof:Fin N → Fin N:=fun v =>
    if h:∃ y∈_dF op,y≠v∧op v y=v then h.choose else v
   obtain⟨Z,hZL,hZc,hZind⟩:=_au yof k₂ (Lof op) (fun v hv=>by
    have h:=(_jN.mp hv).2;simp only[yof,dif_pos h];exact h.choose_spec.2.1) _c'
   refine⟨Z,hZL.trans ((_jV _ _).trans _jQ),hZc,
    fun v hv=>?_⟩
   have h:=(_jN.mp (hZL hv)).2;have hsp:=h.choose_spec;have _eC:=hZind v hv;simp only[yof,dif_pos h] at _eC;rcases _jP.mp hsp.1 with⟨hyR,_gc⟩
   exact⟨h.choose,_jP.mpr ⟨hyR,_eC⟩,
    fun hyH=>_gc (_jS _ hyH),hsp.2.2⟩
  let Zof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op∈F_C2 then (_cH op h).choose else ∅
  rw[mul_assoc (2^N),mul_assoc (2^N)]
  refine _b F_C2 Zof (2^N) _
   ((_q F_C2 univ Zof fun _ _=>subset_univ _).trans
    (by simp)) fun op₀ hop₀=>?_
  set Z₀:=Zof op₀
  have hZ0 : Z₀⊆R∧Z₀.card=k₂:=by
   have hs:=(_cH op₀ hop₀).choose_spec;have heq : Z₀=(_cH op₀ hop₀).choose:=by simp[Z₀,Zof,dif_pos hop₀]
   exact⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
  let S₁:=F_C2.filter fun op=>Zof op=Z₀
  have _cX:∀ op∈S₁,∀ v : {v // v∈Z₀},
    ∃ y:Fin N,y∈R\Z₀∧y∉_hb op∧op v.1 y=v.1:=by
   intro op hop v;rcases _jN.mp hop with⟨hopC,hZeq⟩
   have hs:=(_cH op hopC).choose_spec;have heq:(_cH op hopC).choose=Z₀:=by simpa[Zof,dif_pos hopC] using hZeq
   rw[heq] at hs;exact hs.2.2 v.1 v.2
  let z0:Fin N:=⟨0,hN⟩
  let Yof:(Fin N → Fin N → Fin N)→({v // v∈Z₀} → Fin N):=fun op v =>
   if h : op∈S₁ then (_cX op h v).choose else z0
  rw[mul_assoc]
  refine _b S₁ Yof (N^k₂) _
   ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
    (by rw[card_univ,Fintype.card_fun,Fintype.card_fin,
     Fintype.card_coe,hZ0.2])) fun op₁ hop₁=>?_
  let S₂:=S₁.filter fun op=>Yof op=Yof op₁
  refine _b S₂
   (fun op=>fun p : {p // p∈border}=>op p.1.1 p.1.2)
   (N^(2*w*N)) _
   ((_S S₂ border (fun op p=>op p.1 p.2)).trans
    (by rw[Fintype.card_fin];exact Nat.pow_le_pow_right hN _db))
   fun op₂ hop₂=>?_
  let S₃:=S₂.filter fun op =>
   (fun p : {p // p∈border}=>op p.1.1 p.1.2) =
   (fun p : {p // p∈border}=>op₂ p.1.1 p.1.2)
  rw[pow_add];let Ibase:=(R\Z₀)×ˢR
  refine (_c S₃ Ibase (fun op p=>op p.1 p.2) _dI B
   (B^(k₂*(N/10+3*K)))
   (fun a ha p hp=>by
    have haF : a∈F:=(_jN.mp (_jN.mp (_jN.mp
     (_jN.mp (_jN.mp ha).1).1).1).1).1
    rcases _jO.mp hp with⟨hx,hy⟩
    exact _cB a haF p.1 (_jQ hx) p.2 hy)
   (fun p _=>_cz p) fun op₃ hop₃=>?_).trans
   (by rw[card_product,card_sdiff_of_subset hZ0.1,hZ0.2])
  have hop₃_1 : op₃∈S₁:=(_jN.mp (_jN.mp hop₃).1).1
  have hop₃F : op₃∈F:=(_jN.mp (_jN.mp
   (_jN.mp hop₃_1).1).1).1
  let Imv:Fin N → Finset (Fin N):=fun v =>
   if hv : v∈Z₀ then (R.image (op₃ (Yof op₃ ⟨v,hv⟩)))∩R else ∅
  have _dQ:∀ v∈Z₀,(Imv v).card ≤ N/10+3*K:=by
   intro v hv;have hsp:=(_cX op₃ hop₃_1 ⟨v,hv⟩).choose_spec;set y:=(_cX op₃ hop₃_1 ⟨v,hv⟩).choose;have hy_eq : Yof op₃ ⟨v,hv⟩=y:=by simp only[Yof,dif_pos hop₃_1];rfl
   have hsub : Imv v⊆(R.filter fun z=>op₃ y z=z)∪E y:=by
    intro u hu;simp only[Imv,dif_pos hv,hy_eq,mem_inter,mem_image] at hu;rcases hu with⟨⟨z,hz,rfl⟩,huR⟩
    by_cases hzu : z=op₃ y z
    ·exact _jS _ (_jN.mpr ⟨huR,congr_arg (op₃ y) hzu.symm⟩)
    ·refine _jT _ ?_
     rw[← (hF op₃ hop₃F).2.2.1 y];exact _jN.mpr ⟨huR,z,hz,hzu,rfl⟩
   have _hD:(R.filter fun z=>op₃ y z=z).card ≤ N/10:=by
    by_contra hlt;push Not at hlt
    exact hsp.2.1 (_jN.mpr ⟨_jQ hsp.1,hlt⟩)
   exact (card_le_card hsub).trans
    ((_jU _ _).trans (Nat.add_le_add _hD (hE y)))
  let Iextra:Finset (Fin N×Fin N):=Z₀.biUnion fun v =>
   (Imv v).map ⟨fun u=>(v,u),fun _ _ h=>(Prod.mk.inj h).2⟩
  have _dc : Iextra.card ≤ k₂*(N/10+3*K):=by
   refine card_biUnion_le.trans ?_
   calc
    ∑ v∈Z₀,((Imv v).map _).card
     ≤ ∑ _v∈Z₀,(N/10+3*K) :=
      sum_le_sum fun v hv=>by rw[card_map];exact _dQ v hv
    _=k₂*(N/10+3*K):=by rw[sum_const,smul_eq_mul,hZ0.2]
  rw[filter_congr_decidable (s:=S₃)]
  refine (_d _ Iextra (fun (op:Fin N → Fin N →
   Fin N) p=>op p.1 p.2) _dI (fun _=>B) ?_ ?_
   (fun p _=>_cz p)).trans
   (by rw[prod_const];exact Nat.pow_le_pow_right hBpos _dc)
  ·intro a ha b hb hag
   rcases _jN.mp ha with⟨ha3,haBase⟩
   rcases _jN.mp hb with⟨hb3,hbBase⟩
   rcases _jN.mp ha3 with⟨ha2,haBd⟩
   rcases _jN.mp hb3 with⟨hb2,hbBd⟩
   rcases _jN.mp ha2 with⟨ha1,haY⟩
   rcases _jN.mp hb2 with⟨hb1,hbY⟩
   have haF : a∈F:=(_jN.mp (_jN.mp
    (_jN.mp ha1).1).1).1
   have hbF : b∈F:=(_jN.mp (_jN.mp
    (_jN.mp hb1).1).1).1
   refine _fu a haF b hbF fun v hv z hz=>?_
   by_cases hvZ : v∈Z₀
   ·have hY3 : Yof op₃=Yof op₁:=(_jN.mp (_jN.mp hop₃).1).2
    set y:=Yof op₃ ⟨v,hvZ⟩
    have hya:(_cX a ha1 ⟨v,hvZ⟩).choose=y:=by
     have:=congr_fun (haY.trans hY3.symm) ⟨v,hvZ⟩
     simp only[Yof,dif_pos ha1] at this;exact this
    have hyb:(_cX b hb1 ⟨v,hvZ⟩).choose=y:=by
     have:=congr_fun (hbY.trans hY3.symm) ⟨v,hvZ⟩
     simp only[Yof,dif_pos hb1] at this;exact this
    have hsp3:=(_cX op₃ hop₃_1 ⟨v,hvZ⟩).choose_spec
    have hy3:(_cX op₃ hop₃_1 ⟨v,hvZ⟩).choose=y:=by
     simp only[y,Yof,dif_pos hop₃_1]
    have hyR : y∈R\Z₀:=hy3 ▸ hsp3.1;have havy : a v y=v:=hya ▸ (_cX a ha1 ⟨v,hvZ⟩).choose_spec.2.2;have hbvy : b v y=v:=hyb ▸ (_cX b hb1 ⟨v,hvZ⟩).choose_spec.2.2;have hayz : a y z=op₃ y z:=haBase (y,z) (_jO.mpr ⟨hyR,hz⟩);have hbyz : b y z=op₃ y z:=hbBase (y,z) (_jO.mpr ⟨hyR,hz⟩)
    calc
     a v z=a (a v y) z:=by rw[havy]
     _=a v (a y z):=(hF a haF).1 v y z
     _=a v (op₃ y z):=by rw[hayz]
     _=b v (op₃ y z):=by
       by_cases hu : op₃ y z∈R
       ·refine hag (v,op₃ y z) (mem_biUnion.mpr ⟨v,hvZ,Finset.mem_map.mpr
         ⟨op₃ y z,?_,rfl⟩⟩)
        simp only[Imv,dif_pos hvZ,mem_inter,mem_image]
        exact⟨⟨z,hz,rfl⟩,hu⟩
       ·exact congr_fun (haBd.trans hbBd.symm) ⟨(v,op₃ y z),_jS _
         (_jO.mpr ⟨_jW _,_j3.mpr hu⟩)⟩
     _=b v (b y z):=by rw[hbyz]
     _=b (b v y) z:=((hF b hbF).1 v y z).symm
     _=b v z:=by rw[hbvy]
   ·have hp:(v,z)∈Ibase:=_jO.mpr ⟨_jP.mpr ⟨hv,hvZ⟩,hz⟩
    exact (haBase (v,z) hp).trans (hbBase (v,z) hp).symm
  ·intro a ha p hp
   have haF : a∈F:=(_jN.mp (_jN.mp (_jN.mp
    (_jN.mp (_jN.mp (_jN.mp ha).1).1).1).1).1).1
   simp only[Iextra,mem_biUnion,Finset.mem_map] at hp;rcases hp with⟨v,hvZ,u,hu,rfl⟩
   have huR : u∈R:=by simp only[Imv,dif_pos hvZ,mem_inter] at hu;exact hu.2
   exact _cB a haF v (hZ0.1 hvZ) u huR
 have hb_C3a : F_C3a.card ≤ N*2^N*N^N*B^(r*(r - N/30)):=by
  set k₃:=N/30
  have _cH:∀ op∈F_C3a,∃ (g:Fin N) (Z:Finset (Fin N)),
    Z⊆R∧Z.card=k₃∧∀ z∈Z,∃ y∈R\Z,op y g=z:=fun op hop=>by
   obtain⟨g,hg⟩:=(_jN.mp hop).2;have _c' : 3*k₃≤(_aQ op g R).card:=by omega
   have yof_ex:∀ z,(∃ y∈R,y≠z∧op y g=z) → ∃ y,y∈R∧y≠z∧op y g=z :=
    fun _ h=>h
   have _if:∀ z:Fin N,∃ y:Fin N,
     z∈_aQ op g R → y∈R∧y≠z∧op y g=z:=fun z=>by
    by_cases h:∃ y∈R,y≠z∧op y g=z
    ·rcases h with⟨y,hy⟩;exact⟨y,fun _=>hy⟩
    ·exact⟨z,fun hz=>absurd (_jN.mp hz).2 h⟩
   choose yof hyof using _if
   obtain⟨Z,hZR',hZc,hZind⟩ :=
    _au yof k₃ (_aQ op g R) (fun z hz=>(hyof z hz).2.1) _c'
   exact⟨g,Z,hZR'.trans (_jV _ _),hZc,fun z hz =>
    ⟨yof z,_jP.mpr ⟨(hyof z (hZR' hz)).1,hZind z hz⟩,
     (hyof z (hZR' hz)).2.2⟩⟩
  let z0:Fin N:=⟨0,hN⟩
  let key:(Fin N → Fin N → Fin N) → Fin N×Finset (Fin N)×(Fin N → Fin N):=fun op =>
   if h : op∈F_C3a then
    let g:=(_cH op h).choose
    (g,(_cH op h).choose_spec.choose,fun a=>op a g)
   else (z0,∅,fun _=>z0)
  refine _b F_C3a key (N*2^N*N^N) (B^(r*(r - k₃)))
   ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
    (by rw[card_univ];simp[Fintype.card_finset,mul_assoc])) fun op₀ hop₀=>?_
  set g₀:=(_cH op₀ hop₀).choose;set Z₀:=(_cH op₀ hop₀).choose_spec.choose;have hZ0:=(_cH op₀ hop₀).choose_spec.choose_spec;let I:=R×ˢ(R\Z₀)
  refine (_d _ I (fun op p=>op p.1 p.2) _dI (fun _=>B) ?_ ?_
   (fun p _=>_cz p)).trans
   (by rw[prod_const,card_product,
    card_sdiff_of_subset hZ0.1,hZ0.2.1])
  ·intro a ha b hb hag
   rcases _jN.mp ha with⟨haC,haK⟩
   rcases _jN.mp hb with⟨hbC,hbK⟩
   have haF : a∈F:=(_jN.mp (_jN.mp haC).1).1;have hbF : b∈F:=(_jN.mp (_jN.mp hbC).1).1;simp only[key,dif_pos haC,dif_pos hop₀,Prod.mk.injEq] at haK;simp only[key,dif_pos hbC,dif_pos hop₀,Prod.mk.injEq] at hbK
   have hcol:∀ u,a u g₀=b u g₀:=fun u=>by
    have h1:=congr_fun haK.2.2 u;have h2:=congr_fun hbK.2.2 u;simp only[haK.1] at h1;simp only[hbK.1] at h2;exact h1.trans h2.symm
   refine _fu a haF b hbF fun x hx z hz=>?_
   by_cases hzZ : z∈Z₀
   ·have hspa:=(_cH a haC).choose_spec.choose_spec
    obtain⟨y,hy,hayg⟩:=hspa.2.2 z (haK.2.1.symm ▸ hzZ);rw[haK.1] at hayg;rw[haK.2.1] at hy;have hby : b y g₀=z:=by rw[← hcol y,hayg]
    calc
     a x z=a x (a y g₀):=by rw[hayg]
     _=a (a x y) g₀:=((hF a haF).1 x y g₀).symm
     _=b (a x y) g₀:=hcol (a x y)
     _=b (b x y) g₀:=by rw[hag (x,y) (mem_product.mpr ⟨hx,hy⟩)]
     _=b x (b y g₀):=(hF b hbF).1 x y g₀
     _=b x z:=by rw[hby]
   ·exact hag (x,z) (_jO.mpr ⟨hx,_jP.mpr ⟨hz,hzZ⟩⟩)
  ·intro a ha p hp
   have haF : a∈F:=(_jN.mp (_jN.mp
    (_jN.mp ha).1).1).1
   rcases _jO.mp hp with⟨hx,hy⟩
   exact _cB a haF p.1 hx p.2 (_jQ hy)
 have hb_C3b : F_C3b.card≤2^N*N^(_ct/3)*N^(2*w*N) *
   B^(r*(r - _ct/3)+(_ct/3)*(2*(N/10))):=by
  set k₂:=_ct/3
  have _cH:∀ op∈F_C3b,∃ Z⊆R,Z.card=k₂ ∧
    ∀ v∈Z,∃ x∈R\Z,x∉_ha op∧op x v=v:=fun op hop=>by
   have _c' : 3*k₂≤(Mof op).card :=
    (_kn _ct 3).trans (_jN.mp hop).2.1
   let xof:Fin N → Fin N:=fun v =>
    if h:∃ x∈_dF op,x≠v∧op x v=v then h.choose else v
   obtain⟨Z,hZM,hZc,hZind⟩:=_au xof k₂ (Mof op) (fun v hv=>by
    have h:=(_jN.mp hv).2;simp only[xof,dif_pos h];exact h.choose_spec.2.1) _c'
   refine⟨Z,hZM.trans ((_jV _ _).trans _jQ),hZc,
    fun v hv=>?_⟩
   have h:=(_jN.mp (hZM hv)).2;have hsp:=h.choose_spec;have _eC:=hZind v hv;simp only[xof,dif_pos h] at _eC;rcases _jP.mp hsp.1 with⟨hxR,_ff⟩
   exact⟨h.choose,_jP.mpr ⟨hxR,_eC⟩,
    fun hxH=>_ff (_jT _ hxH),hsp.2.2⟩
  let Zof:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op∈F_C3b then (_cH op h).choose else ∅
  rw[mul_assoc (2^N),mul_assoc (2^N)]
  refine _b F_C3b Zof (2^N) _
   ((_q F_C3b univ Zof fun _ _=>subset_univ _).trans
    (by simp)) fun op₀ hop₀=>?_
  set Z₀:=Zof op₀
  have hZ0 : Z₀⊆R∧Z₀.card=k₂:=by
   have hs:=(_cH op₀ hop₀).choose_spec;have heq : Z₀=(_cH op₀ hop₀).choose:=by simp[Z₀,Zof,dif_pos hop₀]
   exact⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
  let S₁:=F_C3b.filter fun op=>Zof op=Z₀
  have _cX:∀ op∈S₁,∀ v : {v // v∈Z₀},
    ∃ x:Fin N,x∈R\Z₀∧x∉_ha op∧op x v.1=v.1:=by
   intro op hop v;rcases _jN.mp hop with⟨hopC,hZeq⟩
   have hs:=(_cH op hopC).choose_spec;have heq:(_cH op hopC).choose=Z₀:=by simpa[Zof,dif_pos hopC] using hZeq
   rw[heq] at hs;exact hs.2.2 v.1 v.2
  let z0:Fin N:=⟨0,hN⟩
  let Xof:(Fin N → Fin N → Fin N)→({v // v∈Z₀} → Fin N):=fun op v =>
   if h : op∈S₁ then (_cX op h v).choose else z0
  rw[mul_assoc]
  refine _b S₁ Xof (N^k₂) _
   ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
    (by rw[card_univ,Fintype.card_fun,Fintype.card_fin,
     Fintype.card_coe,hZ0.2])) fun op₁ hop₁=>?_
  let S₂:=S₁.filter fun op=>Xof op=Xof op₁
  refine _b S₂
   (fun op=>fun p : {p // p∈border}=>op p.1.1 p.1.2)
   (N^(2*w*N)) _
   ((_S S₂ border (fun op p=>op p.1 p.2)).trans
    (by rw[Fintype.card_fin];exact Nat.pow_le_pow_right hN _db))
   fun op₂ hop₂=>?_
  let S₃:=S₂.filter fun op =>
   (fun p : {p // p∈border}=>op p.1.1 p.1.2) =
   (fun p : {p // p∈border}=>op₂ p.1.1 p.1.2)
  rw[pow_add];let Ibase:=R×ˢ(R\Z₀)
  refine (_c S₃ Ibase (fun op p=>op p.1 p.2) _dI B
   (B^(k₂*(2*(N/10))))
   (fun a ha p hp=>by
    have haF : a∈F:=(_jN.mp (_jN.mp (_jN.mp
     (_jN.mp (_jN.mp ha).1).1).1).1).1
    rcases _jO.mp hp with⟨hx,hy⟩
    exact _cB a haF p.1 hx p.2 (_jQ hy))
   (fun p _=>_cz p) fun op₃ hop₃=>?_).trans
   (by rw[card_product,card_sdiff_of_subset hZ0.1,hZ0.2])
  have hop₃_1 : op₃∈S₁:=(_jN.mp (_jN.mp hop₃).1).1;have hop₃C : op₃∈F_C3b:=(_jN.mp hop₃_1).1
  let Imv:Fin N → Finset (Fin N):=fun v =>
   if hv : v∈Z₀ then (R.image (fun z=>op₃ z (Xof op₃ ⟨v,hv⟩)))∩R else ∅
  have _dQ:∀ v∈Z₀,(Imv v).card≤2*(N/10):=by
   intro v hv;have hsp:=(_cX op₃ hop₃_1 ⟨v,hv⟩).choose_spec;set x:=(_cX op₃ hop₃_1 ⟨v,hv⟩).choose;have hx_eq : Xof op₃ ⟨v,hv⟩=x:=by simp only[Xof,dif_pos hop₃_1];rfl
   have hsub : Imv v⊆(R.filter fun z=>op₃ z x=z)∪_aQ op₃ x R:=by
    intro u hu;simp only[Imv,dif_pos hv,hx_eq,mem_inter,mem_image] at hu;rcases hu with⟨⟨z,hz,rfl⟩,huR⟩
    by_cases hzu : z=op₃ z x
    ·refine _jS _ (_jN.mpr ⟨huR,?_⟩)
     exact congr_arg (fun t=>op₃ t x) hzu.symm
    ·exact _jT _ (_jN.mpr ⟨huR,z,hz,hzu,rfl⟩)
   have _hD:(R.filter fun z=>op₃ z x=z).card ≤ N/10:=by
    by_contra hlt;push Not at hlt
    exact hsp.2.1 (_jN.mpr ⟨_jQ hsp.1,hlt⟩)
   have hrh:(_aQ op₃ x R).card ≤ N/10:=(_jN.mp hop₃C).2.2 x;have hu:=(card_le_card hsub).trans (_jU _ _);omega
  let Iextra:Finset (Fin N×Fin N):=Z₀.biUnion fun v =>
   (Imv v).map ⟨fun u=>(u,v),fun _ _ h=>(Prod.mk.inj h).1⟩
  have _dc : Iextra.card ≤ k₂*(2*(N/10)):=by
   refine card_biUnion_le.trans ?_
   calc
    ∑ v∈Z₀,((Imv v).map _).card
     ≤ ∑ _v∈Z₀,2*(N/10) :=
      sum_le_sum fun v hv=>by rw[card_map];exact _dQ v hv
    _=k₂*(2*(N/10)):=by rw[sum_const,smul_eq_mul,hZ0.2]
  rw[filter_congr_decidable (s:=S₃)]
  refine (_d _ Iextra (fun (op:Fin N → Fin N →
   Fin N) p=>op p.1 p.2) _dI (fun _=>B) ?_ ?_
   (fun p _=>_cz p)).trans
   (by rw[prod_const];exact Nat.pow_le_pow_right hBpos _dc)
  ·intro a ha b hb hag
   rcases _jN.mp ha with⟨ha3,haBase⟩
   rcases _jN.mp hb with⟨hb3,hbBase⟩
   rcases _jN.mp ha3 with⟨ha2,haBd⟩
   rcases _jN.mp hb3 with⟨hb2,hbBd⟩
   rcases _jN.mp ha2 with⟨ha1,haX⟩
   rcases _jN.mp hb2 with⟨hb1,hbX⟩
   have haF : a∈F:=(_jN.mp (_jN.mp
    (_jN.mp ha1).1).1).1
   have hbF : b∈F:=(_jN.mp (_jN.mp
    (_jN.mp hb1).1).1).1
   refine _fu a haF b hbF fun z hz v hv=>?_
   by_cases hvZ : v∈Z₀
   ·have hX3 : Xof op₃=Xof op₁:=(_jN.mp (_jN.mp hop₃).1).2
    set x:=Xof op₃ ⟨v,hvZ⟩
    have hxa:(_cX a ha1 ⟨v,hvZ⟩).choose=x:=by
     have:=congr_fun (haX.trans hX3.symm) ⟨v,hvZ⟩
     simp only[Xof,dif_pos ha1] at this;exact this
    have hxb:(_cX b hb1 ⟨v,hvZ⟩).choose=x:=by
     have:=congr_fun (hbX.trans hX3.symm) ⟨v,hvZ⟩
     simp only[Xof,dif_pos hb1] at this;exact this
    have hx3:(_cX op₃ hop₃_1 ⟨v,hvZ⟩).choose=x:=by
     simp only[x,Xof,dif_pos hop₃_1]
    have hxR : x∈R\Z₀:=hx3 ▸ (_cX op₃ hop₃_1 ⟨v,hvZ⟩).choose_spec.1;have haxv : a x v=v:=hxa ▸ (_cX a ha1 ⟨v,hvZ⟩).choose_spec.2.2;have hbxv : b x v=v:=hxb ▸ (_cX b hb1 ⟨v,hvZ⟩).choose_spec.2.2;have hazx : a z x=op₃ z x:=haBase (z,x) (_jO.mpr ⟨hz,hxR⟩);have hbzx : b z x=op₃ z x:=hbBase (z,x) (_jO.mpr ⟨hz,hxR⟩)
    calc
     a z v=a z (a x v):=by rw[haxv]
     _=a (a z x) v:=((hF a haF).1 z x v).symm
     _=a (op₃ z x) v:=by rw[hazx]
     _=b (op₃ z x) v:=by
       by_cases hu : op₃ z x∈R
       ·refine hag (op₃ z x,v) (mem_biUnion.mpr ⟨v,hvZ,Finset.mem_map.mpr
         ⟨op₃ z x,?_,rfl⟩⟩)
        simp only[Imv,dif_pos hvZ,mem_inter,mem_image]
        exact⟨⟨z,hz,rfl⟩,hu⟩
       ·exact congr_fun (haBd.trans hbBd.symm) ⟨(op₃ z x,v),_jT _
         (_jO.mpr ⟨_j3.mpr hu,_jW _⟩)⟩
     _=b (b z x) v:=by rw[hbzx]
     _=b z (b x v):=(hF b hbF).1 z x v
     _=b z v:=by rw[hbxv]
   ·have hp:(z,v)∈Ibase:=_jO.mpr ⟨hz,_jP.mpr ⟨hv,hvZ⟩⟩
    exact (haBase (z,v) hp).trans (hbBase (z,v) hp).symm
  ·intro a ha p hp
   have haF : a∈F:=(_jN.mp (_jN.mp (_jN.mp
    (_jN.mp (_jN.mp (_jN.mp ha).1).1).1).1).1).1
   simp only[Iextra,mem_biUnion,Finset.mem_map] at hp;rcases hp with⟨v,hvZ,u,hu,rfl⟩
   have huR : u∈R:=by simp only[Imv,dif_pos hvZ,mem_inter] at hu;exact hu.2
   exact _cB a haF u huR v (hZ0.1 hvZ)
 have hb_C4a : F_C4a.card≤2^N*2^((_ct/2)*w) *
   (9*w/10+3*K+1)^((_ct/2)*r)*B^((r - _ct/2)*r):=by
  have h:=_bh F F_C4a R W E _dI (_ct/2)
   (fun op hop=>(hF op hop).1) _fu _cB (fun _=>rfl)
   (fun p=>by simpa only[_e8] using _cz p) hE
   (fun op hop=>(_jN.mp (_jN.mp hop).1).1)
   (fun op hop=>by
    obtain⟨E',hE'sub,hE'c⟩:=exists_subset_card_eq (_jN.mp hop).2
    refine⟨E',hE'sub.trans ((_jV _ _).trans
     ((_jV _ _).trans _jQ)),hE'c,fun e he=>?_⟩
    rcases _jN.mp (hE'sub he) with⟨heE,hFe⟩
    exact⟨(mem_filter.mp heE).2,by simpa only[_e8] using hFe⟩)
  simpa only[_e8] using h
 have hb_C4b : F_C4b.card ≤ N*N^N*N^(w*r) *
   (w-9*w/10+3*K+2)^((r - N/10-3*K)*r) *
   B^(r^2-(r - N/10-3*K)*r) :=
  _bg hN F F_C4b R E _dI
   (fun op hop=>(hF op hop).1)
   _fu _cB (fun _=>rfl) _cz hE
   (fun op hop=>(_jN.mp (_jN.mp hop).1).1)
   (fun op hop=>by
    obtain⟨e,heE,hFe⟩:=(_jN.mp hop).2;rcases _jN.mp heE with⟨heR1,_hA⟩
    have heR : e∈R:=_jQ heR1
    refine⟨e,heR,_hA,?_,hFe⟩
    by_contra hlt;push Not at hlt
    exact (_jP.mp heR1).2
     (_jS _ (_jN.mpr ⟨heR,hlt⟩)))
 have htot:=card_le_card _jd;have u1:=_jU (F_HL∪F_HR∪F_C1∪F_C2∪F_C3a∪F_C3b∪F_C4a) F_C4b;have u2:=_jU (F_HL∪F_HR∪F_C1∪F_C2∪F_C3a∪F_C3b) F_C4a;have u3:=_jU (F_HL∪F_HR∪F_C1∪F_C2∪F_C3a) F_C3b;have u4:=_jU (F_HL∪F_HR∪F_C1∪F_C2) F_C3a;have u5:=_jU (F_HL∪F_HR∪F_C1) F_C2;have u6:=_jU (F_HL∪F_HR) F_C1;have u7:=_jU F_HL F_HR;omega
lemma _bx {N K w r B _ct:ℕ}{M:ℝ}
  (hN1 : 1≤N)
  (hL : 100000*(Dε:ℝ) < log (N:ℝ))
  (hL2N : log (N:ℝ)^2≤(N:ℝ))
  (hB1 : 1≤B) (_cR : log (N:ℝ)/2 ≤ log (B:ℝ))
  (_cY : 9/10*(N:ℝ)≤(r:ℝ)) (_hk:(r:ℝ)≤(N:ℝ))
  (hwNL : 2*(w:ℝ)*(N:ℝ)*log (N:ℝ)≤6/5*(N:ℝ)^2)
  (_fd : 3*(K:ℝ)≤(N:ℝ)/100)
  (_dt:(N:ℝ)/(7*(Dε:ℝ))≤(_ct:ℝ))
  (_jc : 6*(Dε:ℝ)*(_ct:ℝ)≤(N:ℝ))
  (_cD:∀ X:ℝ,0 < X →
   log X≤(r:ℝ)^2*log (B:ℝ)-30*(N:ℝ)^2/log (N:ℝ) →
   X ≤ exp M) :
  let k₂:=_ct/3
  ((2^N*N^k₂*N^(2*w*N) *
   B^((r - k₂)*r+k₂*(N/10+3*K)):ℕ):ℝ) ≤ exp M ∧
  ((N*2^N*N^N*B^(r*(r - N/30)):ℕ):ℝ) ≤ exp M ∧
  ((2^N*N^k₂*N^(2*w*N) *
   B^(r*(r - k₂)+k₂*(2*(N/10))):ℕ):ℝ) ≤ exp M:=by
 intro k₂;set L:=log (N:ℝ)
 have hD1:(1000:ℝ)≤(Dε:ℝ):=by
  exact_mod_cast (show 1000≤Dε by rw[Dε_def];norm_num)
 have hDpos:(0:ℝ)<(Dε:ℝ):=by linarith only[hD1]
 have _cw : 100000 < L:=by nlinarith only[hL,hD1]
 have hLpos : 0 < L:=by linarith only[_cw]
 have hNpos:(0:ℝ)<(N:ℝ):=_kj.mpr hN1;have hBpos:(0:ℝ)<(B:ℝ):=_kj.mpr hB1;have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have _eR : 100000*L≤(N:ℝ):=by nlinarith only[hL2N,_cw]
 have _g5:(N:ℝ)*L≤1/100*(N:ℝ)^2:=by
  have hm:=_ky (show L≤1/100*(N:ℝ) by
   linarith only[_eR,hLpos]) hNpos.le
  linarith only[hm,show (N:ℝ)*(1/100*(N:ℝ))=1/100*(N:ℝ)^2 by ring]
 have _g9 : 30*(N:ℝ)^2/L≤1/10*(N:ℝ)^2:=by
  rw[div_le_iff₀ hLpos]
  linarith only[_ky
   (show (300:ℝ)≤L by linarith only[_cw]) (_kM (N:ℝ))]
 have _dj:((N/10:ℕ):ℝ)≤(N:ℝ)/10:=by
  have h : 10*((N/10:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast _kn N 10
  linarith only[h]
 have _iO:(N:ℝ)/(25*(Dε:ℝ))≤(k₂:ℝ):=by
  have h1:(_ct:ℝ)<3*((k₂:ℝ)+1):=by
   exact_mod_cast Nat.lt_mul_div_succ _ct (by norm_num : 0<3)
  have h2:(N:ℝ)≤(_ct:ℝ)*(7*(Dε:ℝ)) :=
   (div_le_iff₀ (mul_pos (by norm_num) hDpos)).mp _dt
  have h3 : 21*(Dε:ℝ)≤1/100*(N:ℝ):=by nlinarith only[_eR,hL,hDpos]
  rw[div_le_iff₀ (mul_pos (by norm_num) hDpos)]
  have hm:=_ky h1.le hDpos.le;nlinarith only[h2,h3,hm,hDpos]
 have _hu : k₂ ≤ r:=by
  have hk_ct:(k₂:ℝ)≤(_ct:ℝ):=by exact_mod_cast Nat.div_le_self _ct 3
  have hcr:(_ct:ℝ)≤(r:ℝ):=by nlinarith only[_jc,_cY,hD1,hNpos]
  exact_mod_cast hk_ct.trans hcr
 have hov:(N:ℝ)*log 2+(k₂:ℝ)*L+2*(w:ℝ)*(N:ℝ)*L ≤
   2*(N:ℝ)^2:=by
  have hkN:(k₂:ℝ)≤(N:ℝ):=le_trans (by exact_mod_cast _hu) _hk
  have h1:(N:ℝ)*log 2≤(N:ℝ)*L :=
   _ky (by linarith only[hlog2,_cw]) hNpos.le
  have h2:(k₂:ℝ)*L≤(N:ℝ)*L:=_kz hkN hLpos.le;linarith only[h1,h2,_g5,hwNL,_kM (N:ℝ)]
 have hsav_k2 : 3*(N:ℝ)^2≤(k₂:ℝ)*((N:ℝ)/2)*log (B:ℝ):=by
  have h1:(N:ℝ)^2/(50*(Dε:ℝ))≤(k₂:ℝ)*((N:ℝ)/2):=by
   have hm:=mul_le_mul_of_nonneg_right _iO (show 0≤(N:ℝ)/2 by positivity)
   exact (le_of_eq (by ring)).trans hm
  have h2 : 3*(N:ℝ)^2≤((N:ℝ)^2/(50*(Dε:ℝ)))*(L/2):=by
   rw[div_mul_div_comm,le_div_iff₀ (mul_pos (mul_pos (by norm_num) hDpos) (by norm_num))]
   linarith only[_ky (show 300*(Dε:ℝ)≤L by
    linarith only[hL,hDpos]) (_kM (N:ℝ)),
    show (N:ℝ)^2*(300*(Dε:ℝ))=3*(N:ℝ)^2*(50*(Dε:ℝ)*2) by ring]
  exact h2.trans (mul_le_mul h1 _cR (by positivity)
   (mul_nonneg (cast_nonneg (α:=ℝ) k₂) (by positivity)))
 have _cW : 0 ≤ log (B:ℝ):=by linarith only[_cR,hLpos]
 refine⟨?_,?_,?_⟩
 ·refine _cD _ (by positivity) ?_
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   _ke,_ke,_ke,_ke]
  push_cast;rw[cast_sub _hu]
  have _gT:(N:ℝ)/2≤(r:ℝ)-((N/10:ℕ):ℝ)-3*(K:ℝ):=by
   linarith only[_cY,_dj,_fd]
  have _d2:=hsav_k2.trans (_kz
   (_ky _gT (_ki (α:=ℝ) k₂)) _cW)
  have _eo : log (N:ℝ)=L:=rfl
  linarith only[hov,_d2,_g9,_eo,_kM (N:ℝ),
   show (((r:ℝ)-(k₂:ℝ))*(r:ℝ)+(k₂:ℝ)*(((N/10:ℕ):ℝ)+3*(K:ℝ))) *
    log (B:ℝ)=(r:ℝ)^2*log (B:ℝ) -
    (k₂:ℝ)*((r:ℝ)-((N/10:ℕ):ℝ)-3*(K:ℝ))*log (B:ℝ) by ring]
 ·refine _cD _ (by positivity) ?_
  have _jK:(N:ℝ)/35≤((N/30:ℕ):ℝ):=by
   have h:(N:ℝ)<30*(((N/30:ℕ):ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ N (by norm_num : 0<30)
   linarith only[h,_eR,_cw]
  have _jJ:((N/30:ℕ):ℝ)≤(N:ℝ)/30:=by
   have h : 30*((N/30:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast _kn N 30
   linarith only[h]
  have h30_r : N/30 ≤ r:=by exact_mod_cast (show ((N/30:ℕ):ℝ)≤(r:ℝ) by
   linarith only[_jJ,_cY,hNpos])
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   _ke,_ke,_ke]
  push_cast;rw[cast_sub h30_r]
  have h1 : 1/40*(N:ℝ)^2≤(r:ℝ)*((N/30:ℕ):ℝ):=by
   have hm:=mul_le_mul _cY _jK (by positivity) (by linarith only[_cY,hNpos])
   linarith only[hm,_kM (N:ℝ)]
  have h2 : 3*(N:ℝ)^2≤(r:ℝ)*((N/30:ℕ):ℝ)*log (B:ℝ):=by
   have hm:=mul_le_mul h1 _cR (by positivity) (by linarith only[h1,sq_nonneg (N:ℝ)])
   have h3:=_ky (show (240:ℝ)≤L by linarith only[_cw])
    (_kM (N:ℝ))
   linarith only[hm,h3]
  have _eo : log (N:ℝ)=L:=rfl;have hL1 : L≤(N:ℝ)*L:=le_mul_of_one_le_left hLpos.le (by exact_mod_cast hN1)
  have h2l:(N:ℝ)*log 2≤(N:ℝ)*L :=
   _ky (by linarith only[hlog2,_cw]) hNpos.le
  linarith only[h2,hL1,h2l,_g5,_g9,_eo,_kM (N:ℝ),
   show (r:ℝ)*((r:ℝ)-((N/30:ℕ):ℝ))*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) -
    (r:ℝ)*((N/30:ℕ):ℝ)*log (B:ℝ) by ring]
 ·refine _cD _ (by positivity) ?_
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   _ke,_ke,_ke,_ke]
  push_cast;rw[cast_sub _hu]
  have _gT:(N:ℝ)/2≤(r:ℝ)-2*((N/10:ℕ):ℝ):=by
   linarith only[_cY,_dj]
  have _d2:=hsav_k2.trans (_kz
   (_ky _gT (_ki (α:=ℝ) k₂)) _cW)
  have _eo : log (N:ℝ)=L:=rfl
  linarith only[hov,_d2,_g9,_eo,_kM (N:ℝ),
   show ((r:ℝ)*((r:ℝ)-(k₂:ℝ))+(k₂:ℝ)*(2*((N/10:ℕ):ℝ))) *
    log (B:ℝ)=(r:ℝ)^2*log (B:ℝ) -
    (k₂:ℝ)*((r:ℝ)-2*((N/10:ℕ):ℝ))*log (B:ℝ) by ring]
lemma _bT {N K w r B _ct:ℕ}{M:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hN1 : 1≤N)
  (hDε_pos : 0 < Dε) (hDε_rpos:(0:ℝ)<(Dε:ℝ)) (hDε_ge:(1000:ℝ)≤(Dε:ℝ))
  (hL : 100000*(Dε:ℝ) < log (N:ℝ))
  (_cw : 10000 ≤ log (N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_c0 : 100*log (N:ℝ)^2≤(N:ℝ))
  (_jv : log (N:ℝ)^5<(N:ℝ))
  (hNDε:(1000:ℝ)*(Dε:ℝ)≤(N:ℝ))
  (hBpos:(0:ℝ)<(B:ℝ)) (hBr:(B:ℝ)=(w:ℝ)+3*(K:ℝ)+1)
  (_du:(w:ℝ)+(r:ℝ)=(N:ℝ))
  (_cY : 99/100*(N:ℝ)≤(r:ℝ))
  (_fw : 2/5*(N:ℝ)/log (N:ℝ)≤(w:ℝ))
  (hw_hi:(w:ℝ)≤3/5*(N:ℝ)/log (N:ℝ))
  (h3K1 : 3*(K:ℝ)+1≤4*(N:ℝ)/log (N:ℝ)^2)
  (h4L : 4*(N:ℝ)/log (N:ℝ)^2≤1/100*(N:ℝ)/log (N:ℝ))
  (_dj:((N/10:ℕ):ℝ)≤(N:ℝ)/10)
  (_fd : 3*(K:ℝ)≤(N:ℝ)/100)
  (_dt:(N:ℝ)/(7*(Dε:ℝ))≤(_ct:ℝ))
  (_eJ : 6*(Dε:ℝ)*(_ct:ℝ)≤(N:ℝ))
  (hlog2 : log 2<1)
  (_cD:∀ X:ℝ,0 < X →
   log X≤(r:ℝ)^2*log (B:ℝ)-30*(N:ℝ)^2/log (N:ℝ) →
   X ≤ exp M) :
  ((2^N*2^((_ct/2)*w)*(9*w/10+3*K+1)^((_ct/2)*r) *
   B^((r - _ct/2)*r):ℕ):ℝ) ≤ exp M ∧
  ((N*N^N*N^(w*r)*(w-9*w/10+3*K+2)^((r - N/10-3*K)*r) *
   B^(r^2-(r - N/10-3*K)*r):ℕ):ℝ) ≤ exp M:=by
 set L:=log (N:ℝ);have _:=hN1;have _:=hDε_pos;have _:=hDε_rpos;have _:=hDε_ge;have _:=_c0;have _:=_jv;have _:=hNDε;have _:=_fw;have _:=h3K1;have _:=h4L;have _:=hlog2;have h7D:(0:ℝ)<7*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h15D:(0:ℝ)<15*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h20D:(0:ℝ)<20*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have _gM : 3*(K:ℝ)+1≤1/100*(N:ℝ)/L:=h3K1.trans h4L
 have ht6:((2^N*2^((_ct/2)*w) *
   (9*w/10+3*K+1)^((_ct/2)*r) *
   B^((r - _ct/2)*r):ℕ):ℝ) ≤ exp M:=by
  have hB1 : 1≤B:=pos_of_ne_zero (fun h=>by simp[h] at hBpos)
  have hp6:(0:ℝ)<((2^N*2^((_ct/2)*w) *
    (9*w/10+3*K+1)^((_ct/2)*r) *
    B^((r - _ct/2)*r):ℕ):ℝ) :=
   _kj.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)))
    (_kx (by omega))) (_kx hB1))
  refine _cD _ hp6 ?_
  set k₄:=_ct/2
  have hk₄_ge:(N:ℝ)/(15*(Dε:ℝ))≤(k₄:ℝ):=by
   have hc:(_ct:ℝ)<2*((k₄:ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ _ct (by norm_num : 0<2)
   rw[div_le_iff₀ h15D];have h0:=(_kE h7D).mp _dt;nlinarith only[hc,h0,hNDε,hDε_rpos]
  have hk₄_r : k₄ ≤ r:=by
   have:(k₄:ℝ)≤(r:ℝ):=by
    have hk:(k₄:ℝ)≤(_ct:ℝ):=by exact_mod_cast Nat.div_le_self _ct 2
    nlinarith only[hk,_eJ,_cY,hDε_ge,hNpos]
   exact_mod_cast this
  set Bs:=9*w/10+3*K+1;have hBs_pos:(0:ℝ)<(Bs:ℝ):=_kj.mpr (by omega)
  have _dM : log (Bs:ℝ) - log (B:ℝ) ≤ -(1/20):=by
   rw[← log_div hBs_pos.ne' hBpos.ne'];refine (_kh (div_pos hBs_pos hBpos)).trans ?_
   rw[sub_le_iff_le_add,div_le_iff₀ hBpos]
   have hw9:((9*w/10:ℕ):ℝ)≤9/10*(w:ℝ):=by
    have h9 : 10*((9*w/10:ℕ):ℝ)≤9*(w:ℝ):=by
     exact_mod_cast _kn (9*w) 10
    linarith only[h9]
   have hBs_r:(Bs:ℝ)=((9*w/10:ℕ):ℝ)+3*(K:ℝ)+1:=by
    simp[Bs,add_assoc]
   have hKw : 3*(K:ℝ)+1≤1/10*(w:ℝ):=by
    have a1:=_gM;have a2:=_fw;rw[mul_div_assoc] at a1 a2;linarith only[a1,a2,show (0:ℝ)≤(N:ℝ)/L from _kD hNpos.le hLpos.le]
   linarith only[hw9,hBs_r,hBr,hKw]
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity)]
  simp only[log_pow];push_cast;rw[cast_sub hk₄_r]
  have hkr:(N:ℝ)^2/(20*(Dε:ℝ))≤(k₄:ℝ)*(r:ℝ):=by
   rw[div_le_iff₀ h20D];have h0:=(_kE h15D).mp hk₄_ge;nlinarith only[h0,_cY,hNpos,hDε_rpos]
  have _d2:(k₄:ℝ)*(r:ℝ)*(log (Bs:ℝ) - log (B:ℝ)) ≤
    -(N:ℝ)^2/(400*(Dε:ℝ)):=by
   calc
    (k₄:ℝ)*(r:ℝ)*(log (Bs:ℝ) - log (B:ℝ))
     ≤ (k₄:ℝ)*(r:ℝ)*(-(1/20)) :=
      mul_le_mul_of_nonneg_left _dM (by positivity)
    _≤((N:ℝ)^2/(20*(Dε:ℝ)))*(-(1/20)):=by linarith only[hkr]
    _ = -(N:ℝ)^2/(400*(Dε:ℝ)):=by ring
  have hov:(N:ℝ)*log 2+(k₄:ℝ)*(w:ℝ)*log 2 ≤
    (N:ℝ)^2/L:=by
   have hk₄_N:(k₄:ℝ)≤(N:ℝ) :=
    le_trans (_kk.mpr hk₄_r) (by linarith only[_du,_ki (α:=ℝ) w])
   have hkw:(k₄:ℝ)*(w:ℝ)≤3/5*(N:ℝ)^2/L:=by
    calc
     (k₄:ℝ)*(w:ℝ)≤(N:ℝ)*(3/5*(N:ℝ)/L) :=
       mul_le_mul hk₄_N hw_hi (cast_nonneg (α:=ℝ) _) (by positivity)
     _=3/5*(N:ℝ)^2/L:=by ring
   have hN_sm:(N:ℝ)≤1/5*(N:ℝ)^2/L:=by
    rw[le_div_iff₀ hLpos];have t : 5*L≤(N:ℝ):=by nlinarith only[_c0,_cw]
    nlinarith only[_ky t hNpos.le]
   have hl2p : 0 ≤ log 2:=(log_pos (by norm_num:(1:ℝ)<2)).le
   have c1:(N:ℝ)*log 2≤(N:ℝ):=by nlinarith only[hlog2,hNpos]
   have c2:(k₄:ℝ)*(w:ℝ)*log 2≤(k₄:ℝ)*(w:ℝ):=by
    nlinarith only[hlog2,show (0:ℝ)≤(k₄:ℝ)*(w:ℝ) by positivity]
   have c3 : 1/5*(N:ℝ)^2/L+3/5*(N:ℝ)^2/L≤(N:ℝ)^2/L:=by
    have:(0:ℝ)≤(N:ℝ)^2/L:=by positivity
    linarith only[this,show 1/5*(N:ℝ)^2/L+3/5*(N:ℝ)^2/L =
     4/5*((N:ℝ)^2/L) by ring]
   have _:=hl2p;linarith only[c1,c2,hN_sm,hkw,c3]
  have _iZ : 31*((N:ℝ)^2/L)≤(N:ℝ)^2/(400*(Dε:ℝ)):=by
   rw[← mul_div_assoc,div_le_div_iff₀ hLpos (mul_pos (by norm_num) hDε_rpos)]
   have t : 12400*(Dε:ℝ)≤L:=by linarith only[hL,hDε_rpos]
   have m:=_ky t (_kM (N:ℝ))
   linarith only[m,show 31*(N:ℝ)^2*(400*(Dε:ℝ)) =
    (N:ℝ)^2*(12400*(Dε:ℝ)) by ring]
  linarith only[_d2,hov,_iZ,
   show 30*(N:ℝ)^2/L=30*((N:ℝ)^2/L) by ring,
   show (k₄:ℝ)*(r:ℝ)*log (Bs:ℝ) +
    ((r:ℝ)-(k₄:ℝ))*(r:ℝ)*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) +
    (k₄:ℝ)*(r:ℝ)*(log (Bs:ℝ) - log (B:ℝ)) by ring,
   show -(N:ℝ)^2/(400*(Dε:ℝ)) = -((N:ℝ)^2/(400*(Dε:ℝ))) by ring]
 have ht7:((N*N^N*N^(w*r) *
   (w-9*w/10+3*K+2)^((r - N/10-3*K)*r) *
   B^(r^2-(r - N/10-3*K)*r):ℕ):ℝ) ≤ exp M:=by
  have hB1 : 1≤B:=pos_of_ne_zero (fun h=>by simp[h] at hBpos)
  have hp7:(0:ℝ)<((N*N^N*N^(w*r) *
    (w-9*w/10+3*K+2)^((r - N/10-3*K)*r) *
    B^(r^2-(r - N/10-3*K)*r):ℕ):ℝ) :=
   _kj.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN1
    (_kx hN1)) (_kx hN1)) (_kx (by omega))) (_kx hB1))
  refine _cD _ hp7 ?_
  set t₀:=r - N/10-3*K;have _ik : t₀ ≤ r:=by omega
  have _hf : t₀*r ≤ r^2:=by rw[sq];exact Nat.mul_le_mul_right r _ik
  have _gi : N/10+3*K ≤ r:=by
   have:((N/10:ℕ):ℝ)+3*(K:ℝ)≤(r:ℝ):=by
    linarith only[_dj,_fd,_cY,hNpos]
   exact_mod_cast this
  have _il : 4/5*(N:ℝ)≤(t₀:ℝ):=by
   have he:(t₀:ℝ)=(r:ℝ)-((N/10:ℕ):ℝ)-3*(K:ℝ):=by
    rw[show t₀=r-(N/10+3*K) by omega,cast_sub _gi];push_cast;ring
   linarith only[he,_dj,_fd,_cY,hNpos]
  set Bsm:=w-9*w/10+3*K+2;have hBsm_pos:(0:ℝ)<(Bsm:ℝ):=_kj.mpr (by omega)
  have _hi:(Bsm:ℝ)/(B:ℝ)≤1/5:=by
   rw[div_le_iff₀ hBpos];have _jH : 9*w/10 ≤ w:=by omega
   have _jI : 9/10*(w:ℝ)-1≤((9*w/10:ℕ):ℝ):=by
    have h9:(9:ℝ)*(w:ℝ)<10*(((9*w/10:ℕ):ℝ)+1):=by
     exact_mod_cast Nat.lt_mul_div_succ (9*w) (by norm_num : 0<10)
    linarith only[h9]
   have _jB:(Bsm:ℝ)=(w:ℝ)-((9*w/10:ℕ):ℝ)+3*(K:ℝ)+2:=by
    simp[Bsm,cast_sub _jH,add_assoc]
   have _gN:(3:ℝ)≤1/100*(N:ℝ)/L:=by
    rw[le_div_iff₀ hLpos];nlinarith only[_c0,_cw]
   have hwl:=_fw;have h3k:=_gM;have h2s:=_gN;rw[mul_div_assoc] at hwl h3k h2s
   linarith only[_jI,_jB,hBr,hwl,h3k,h2s,_ki (α:=ℝ) K,
    show (0:ℝ)≤(N:ℝ)/L by positivity]
  have _em:(3/2:ℝ) ≤ log 5:=by
   rw[Real.le_log_iff_exp_le (by norm_num)]
   have he1 : exp 1<2.72:=lt_trans Real.exp_one_lt_d9 (by norm_num)
   have he3 : exp (3/2)*exp (3/2)=exp 1*exp 1*exp 1:=by
    simp only[← exp_add];norm_num
   have ep1:=_kf 1;have ep2:=_kf (3/2);have h25 : exp (3/2)*exp (3/2)<25:=by nlinarith only[he1,he3,ep1]
   nlinarith only[h25,ep2]
  have _dM : log (Bsm:ℝ) - log (B:ℝ) ≤ -(3/2):=by
   rw[← log_div hBsm_pos.ne' hBpos.ne'];refine (_kc (div_pos hBsm_pos hBpos) _hi).trans ?_
   rw[one_div,log_inv];linarith only[_em]
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity)]
  simp only[log_pow];push_cast;rw[cast_sub _hf];push_cast
  have htr : 7/10*(N:ℝ)^2≤(t₀:ℝ)*(r:ℝ):=by
   have hm:=mul_le_mul _il _cY (by positivity) (by positivity)
   linarith only[hm,_kM (N:ℝ),
    show 4/5*(N:ℝ)*(99/100*(N:ℝ))=99/125*(N:ℝ)^2 by ring]
  have _d2:(t₀:ℝ)*(r:ℝ)*(log (Bsm:ℝ) - log (B:ℝ)) ≤
    -(1:ℝ)*(N:ℝ)^2:=by
   have hm:=mul_le_mul_of_nonneg_left _dM (show 0≤(t₀:ℝ)*(r:ℝ) by positivity)
   linarith only[hm,htr,_kM (N:ℝ)]
  have hwrL:(w:ℝ)*(r:ℝ)*L≤3/5*(N:ℝ)^2:=by
   have hr_N:(r:ℝ)≤(N:ℝ):=by linarith only[_du,_ki (α:=ℝ) w]
   have hwL:(w:ℝ)*L≤3/5*(N:ℝ):=(_kF hLpos).mp hw_hi;have m1:=_kz hr_N (_kB (_ki (α:=ℝ) w) hLpos.le);have m2:=_kz hwL hNpos.le
   linarith only[m1,m2,show (r:ℝ)*((w:ℝ)*L)=(w:ℝ)*(r:ℝ)*L by ring,
    show (N:ℝ)*((w:ℝ)*L)=(w:ℝ)*L*(N:ℝ) by ring,
    show 3/5*(N:ℝ)*(N:ℝ)=3/5*(N:ℝ)^2 by ring]
  have _g9 : 30*(N:ℝ)^2/L≤1/10*(N:ℝ)^2:=by
   rw[div_le_iff₀ hLpos];have m:=_ky _cw (_kM (N:ℝ))
   linarith only[m,_kM (N:ℝ),
    show 1/10*(N:ℝ)^2*L=1/10*((N:ℝ)^2*L) by ring]
  have hNL : L+(N:ℝ)*L≤1/10*(N:ℝ)^2:=by
   have t1 : 20*L≤(N:ℝ):=by nlinarith only[_c0,_cw]
   have t2:=_ky t1 hNpos.le;have t3:(1:ℝ)≤(N:ℝ):=by linarith only[t1,_cw]
   have t4:=_kz t3 hLpos.le
   linarith only[t2,t4,show (N:ℝ)*(20*L)=20*((N:ℝ)*L) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have _f4 : log (N:ℝ)=L:=rfl;simp only[_f4]
  linarith only[_d2,hwrL,_g9,hNL,_kM (N:ℝ),
   show (t₀:ℝ)*(r:ℝ)*log (Bsm:ℝ) +
    ((r:ℝ)^2-(t₀:ℝ)*(r:ℝ))*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) +
    (t₀:ℝ)*(r:ℝ)*(log (Bsm:ℝ) - log (B:ℝ)) by ring]
 exact⟨ht6,ht7⟩
lemma _bw {N w r B _cx _ct:ℕ}{M:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ))
  (hDε_pos : 0 < Dε) (hDε_rpos:(0:ℝ)<(Dε:ℝ)) (hDε_ge:(1000:ℝ)≤(Dε:ℝ))
  (hL : 100000*(Dε:ℝ) < log (N:ℝ))
  (_cw : 10000 ≤ log (N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_c0 : 100*log (N:ℝ)^2≤(N:ℝ))
  (hNDε:(1000:ℝ)*(Dε:ℝ)≤(N:ℝ))
  (hBpos:(0:ℝ)<(B:ℝ))
  (_cR : log (N:ℝ)/2 ≤ log (B:ℝ))
  (_du:(w:ℝ)+(r:ℝ)=(N:ℝ))
  (_cY : 99/100*(N:ℝ)≤(r:ℝ))
  (hw_hi:(w:ℝ)≤3/5*(N:ℝ)/log (N:ℝ))
  (_dj:((N/10:ℕ):ℝ)≤(N:ℝ)/10)
  (_hX:(N:ℝ)/12≤((N/10:ℕ):ℝ))
  (_fQ:(N:ℝ)/(11*(Dε:ℝ))≤(_cx:ℝ))
  (hht_le:(_cx:ℝ)≤(N:ℝ)/(10*(Dε:ℝ)))
  (_dt:(N:ℝ)/(7*(Dε:ℝ))≤(_ct:ℝ))
  (_eJ : 6*(Dε:ℝ)*(_ct:ℝ)≤(N:ℝ))
  (hlog2 : log 2<1)
  (_cD:∀ X:ℝ,0 < X →
   log X≤(r:ℝ)^2*log (B:ℝ)-30*(N:ℝ)^2/log (N:ℝ) →
   X ≤ exp M) :
  ((2*(2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10))):ℕ):ℝ) ≤ exp M ∧
  ((2^N*N^(2*(_ct/5))*N^(2*w*N) *
   B^((r - _ct/5)*r):ℕ):ℝ) ≤ exp M:=by
 set L:=log (N:ℝ);have _:=hDε_pos;have hB1 : 1≤B:=pos_of_ne_zero (fun h=>by simp[h] at hBpos)
 have hN1 : 1≤N:=pos_of_ne_zero (fun h=>by simp[h] at hNpos)
 have h7D:(0:ℝ)<7*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h40D:(0:ℝ)<40*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h50D:(0:ℝ)<50*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h132D:(0:ℝ)<132*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have _jL:(0:ℝ)<300*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have _g9 : 30*(N:ℝ)^2/L≤(N:ℝ)^2:=by
  rw[div_le_iff₀ hLpos];have m:=_ky _cw (_kM (N:ℝ));linarith only[m,_kM (N:ℝ)]
 have _f7 : 10*L≤(N:ℝ):=by nlinarith only[_c0,_cw]
 have _cW : 0 ≤ log (B:ℝ):=by linarith only[_cR,hLpos]
 have _iN : 0 ≤ log 2:=(log_pos (by norm_num:(1:ℝ)<2)).le
 have ht1:((2*(2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10))):ℕ):ℝ) ≤
   exp M:=by
  have hp1:(0:ℝ) <
    ((2*(2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10))):ℕ):ℝ) :=
   cast_pos.mpr (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))) (Nat.pow_pos hB1)))
  refine _cD _ hp1 ?_
  have _g0:(_cx:ℝ)≤(N:ℝ)/10:=hht_le.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith only[hDε_ge]))
  have _hg : _cx*(N/10) ≤ r^2:=by
   have hm:=mul_le_mul _g0 _dj (cast_nonneg (α:=ℝ) _) (by positivity)
   have hr2:=mul_le_mul _cY _cY (by positivity) (cast_nonneg (α:=ℝ) r)
   exact_mod_cast (show (_cx:ℝ)*((N/10:ℕ):ℝ)≤(r:ℝ)^2 by
    linarith only[hm,hr2,_kM (N:ℝ),
     show (N:ℝ)/10*((N:ℝ)/10)=1/100*(N:ℝ)^2 by ring,
     show 99/100*(N:ℝ)*(99/100*(N:ℝ)) =
      9801/10000*(N:ℝ)^2 by ring,
     show (r:ℝ)*(r:ℝ)=(r:ℝ)^2 by ring])
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity)]
  simp only[log_pow];push_cast;rw[cast_sub _hg];push_cast
  have _d2:(N:ℝ)^2*L/(300*(Dε:ℝ)) ≤
    (_cx:ℝ)*((N/10:ℕ):ℝ)*log (B:ℝ):=by
   have h1:(N:ℝ)^2/(132*(Dε:ℝ))≤(_cx:ℝ)*((N/10:ℕ):ℝ):=by
    calc
     (N:ℝ)^2/(132*(Dε:ℝ))
      = ((N:ℝ)/(11*(Dε:ℝ)))*((N:ℝ)/12):=by ring
     _≤(_cx:ℝ)*((N/10:ℕ):ℝ) :=
       mul_le_mul _fQ _hX (by positivity) (cast_nonneg (α:=ℝ) _)
   calc
    (N:ℝ)^2*L/(300*(Dε:ℝ))
     ≤ ((N:ℝ)^2/(132*(Dε:ℝ)))*(L/2):=by
      rw[div_mul_div_comm,div_le_div_iff₀ _jL (mul_pos h132D (by norm_num))]
      have m:=_ky hDε_rpos.le
       (_kB (_kM (N:ℝ)) hLpos.le)
      linarith only[m,
       show (N:ℝ)^2*L*(132*(Dε:ℝ)*2) =
        264*((Dε:ℝ)*((N:ℝ)^2*L)) by ring,
       show (N:ℝ)^2*L*(300*(Dε:ℝ)) =
        300*((Dε:ℝ)*((N:ℝ)^2*L)) by ring]
    _≤(_cx:ℝ)*((N/10:ℕ):ℝ)*log (B:ℝ) :=
      mul_le_mul h1 _cR (by positivity) (by positivity)
  have hov : log 2+(N:ℝ)*log 2+(_cx:ℝ)*(N:ℝ)*log 2 ≤
    (N:ℝ)^2:=by
   have c1 : log 2+(N:ℝ)*log 2≤1/2*(N:ℝ)^2:=by
    have t1:(10:ℝ)≤(N:ℝ):=by linarith only[_f7,_cw]
    have t2:=_ky t1 hNpos.le;nlinarith only[hlog2,_iN,t1,t2]
   have c2:(_cx:ℝ)*(N:ℝ)*log 2≤1/10*(N:ℝ)^2:=by
    have m1:=_kz _g0 hNpos.le
    have m2:(_cx:ℝ)*(N:ℝ)*log 2≤(_cx:ℝ)*(N:ℝ):=by
     nlinarith only[hlog2,show (0:ℝ)≤(_cx:ℝ)*(N:ℝ) by positivity]
    linarith only[m1,m2,show (N:ℝ)/10*(N:ℝ)=1/10*(N:ℝ)^2 by ring]
   linarith only[c1,c2,_kM (N:ℝ)]
  have h2sav : 2*(N:ℝ)^2≤(N:ℝ)^2*L/(300*(Dε:ℝ)):=by
   rw[le_div_iff₀ _jL];have t : 600*(Dε:ℝ)≤L:=by linarith only[hL,hDε_rpos]
   have m:=_ky t (_kM (N:ℝ))
   linarith only[m,
    show 2*(N:ℝ)^2*(300*(Dε:ℝ))=(N:ℝ)^2*(600*(Dε:ℝ)) by ring]
  have _:=_cW
  linarith only[_d2,hov,h2sav,_g9,
   show ((r:ℝ)^2-(_cx:ℝ)*((N/10:ℕ):ℝ))*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) -
    (_cx:ℝ)*((N/10:ℕ):ℝ)*log (B:ℝ) by ring]
 have ht2:((2^N*N^(2*(_ct/5))*N^(2*w*N) *
   B^((r - _ct/5)*r):ℕ):ℝ) ≤ exp M:=by
  have hp2:(0:ℝ)<((2^N*N^(2*(_ct/5))*N^(2*w*N) *
    B^((r - _ct/5)*r):ℕ):ℝ) :=
   _kj.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by norm_num)) (Nat.pow_pos hN1)) (Nat.pow_pos hN1)) (Nat.pow_pos hB1))
  refine _cD _ hp2 ?_
  set k₁:=_ct/5
  have _iQ:(N:ℝ)/(40*(Dε:ℝ))≤(k₁:ℝ):=by
   have hc:(_ct:ℝ)<5*((k₁:ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ _ct (by norm_num : 0<5)
   rw[div_le_iff₀ h40D];have h0:=(_kE h7D).mp _dt;nlinarith only[hc,h0,hNDε,hDε_rpos]
  have _iP : k₁ ≤ r:=by
   have:(k₁:ℝ)≤(r:ℝ):=by
    have hk:(k₁:ℝ)≤(_ct:ℝ):=by exact_mod_cast Nat.div_le_self _ct 5
    nlinarith only[hk,_eJ,_cY,hDε_ge,hNpos]
   exact_mod_cast this
  push_cast
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity)]
  simp only[log_pow];push_cast;rw[cast_sub _iP]
  have _f4 : log (N:ℝ)=L:=rfl;simp only[_f4]
  have hov:(N:ℝ)*log 2+2*(k₁:ℝ)*L+2*(w:ℝ)*(N:ℝ)*L ≤
    2*(N:ℝ)^2:=by
   have hk₁_N:(k₁:ℝ)≤(N:ℝ) :=
    le_trans (_kk.mpr _iP) (by linarith only[_du,_ki (α:=ℝ) w])
   have c1:(N:ℝ)*log 2≤1/10*(N:ℝ)^2:=by
    have t1:(10:ℝ)≤(N:ℝ):=by linarith only[_f7,_cw]
    have t2:=_ky t1 hNpos.le;nlinarith only[hlog2,t2]
   have c2 : 2*(k₁:ℝ)*L≤1/5*(N:ℝ)^2:=by
    have m1:=_kz hk₁_N hLpos.le;have m2:=_ky _f7 hNpos.le
    linarith only[m1,m2,show (N:ℝ)*(10*L)=10*((N:ℝ)*L) by ring,
     show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
   have c3 : 2*(w:ℝ)*(N:ℝ)*L≤6/5*(N:ℝ)^2:=by
    have hwL:(w:ℝ)*L≤3/5*(N:ℝ):=(_kF hLpos).mp hw_hi;have m:=_kz hwL hNpos.le
    linarith only[m,show (w:ℝ)*L*(N:ℝ)=(w:ℝ)*(N:ℝ)*L by ring,
     show 3/5*(N:ℝ)*(N:ℝ)=3/5*(N:ℝ)^2 by ring]
   linarith only[c1,c2,c3,_kM (N:ℝ)]
  have _d2 : 3*(N:ℝ)^2≤(k₁:ℝ)*(r:ℝ)*log (B:ℝ):=by
   have h1:(N:ℝ)^2/(50*(Dε:ℝ))≤(k₁:ℝ)*(r:ℝ):=by
    rw[div_le_iff₀ h50D];have h0:=(_kE h40D).mp _iQ;nlinarith only[h0,_cY,hNpos,hDε_rpos]
   have h2 : 3*(N:ℝ)^2≤((N:ℝ)^2/(50*(Dε:ℝ)))*(L/2):=by
    rw[div_mul_div_comm,le_div_iff₀ (mul_pos h50D (by norm_num))]
    have t : 300*(Dε:ℝ)≤L:=by linarith only[hL,hDε_rpos]
    have m:=_ky t (_kM (N:ℝ))
    linarith only[m,
     show 3*(N:ℝ)^2*(50*(Dε:ℝ)*2) =
      (N:ℝ)^2*(300*(Dε:ℝ)) by ring]
   exact h2.trans (mul_le_mul h1 _cR (by positivity) (by positivity))
  linarith only[hov,_d2,_g9,
   show ((r:ℝ)-(k₁:ℝ))*(r:ℝ)*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ)-(k₁:ℝ)*(r:ℝ)*log (B:ℝ) by ring]
 exact⟨ht1,ht2⟩
theorem _aW:∀ᶠ N:ℕ in atTop,
  letI:=Classical.decPred fun op:Fin N → Fin N → Fin N =>
   Dε*_o op<(Dε-1)*N
  (((_aC N).filter fun op=>Dε*_o op<(Dε-1)*N).card:ℝ) ≤
   exp (-2*(N:ℝ)*log (N:ℝ))*(F0 N:ℝ):=by
 have hDε_pos : 0 < Dε:=by rw[Dε_def];positivity
 have hDε_rpos:(0:ℝ)<(Dε:ℝ):=_kj.mpr hDε_pos
 filter_upwards[_at,_aZ,
  tendsto_log_nat.eventually_gt_atTop (100000*(Dε:ℝ)),
  tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/40000)),
  (_X 5).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))]
  with N hF0_ge haps hL _c5 hL5
 classical
 dsimp only at hF0_ge haps hL _c5 hL5 ⊢
 rcases haps with⟨_d9,_,_d',_⟩
 set L:=log (N:ℝ)
 have hDε_ge:(1000:ℝ)≤(Dε:ℝ):=by
  have : 10^3≤Dε:=by rw[Dε_def];exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact_mod_cast this
 have _cw : 10000≤L:=by nlinarith
 have hLpos : 0 < L:=by linarith
 have hNpos:(0:ℝ)<(N:ℝ):=by
  rcases _kp N with rfl | h
  ·simp[L] at _cw;linarith
  ·exact _kj.mpr h
 have _jv : L^5<(N:ℝ):=by simpa using (div_lt_iff₀ hNpos).mp hL5
 have _c0 : 100*L^2≤(N:ℝ):=by
  have hL2:(100:ℝ)≤L^2:=by nlinarith only[_cw]
  have hL3:(100:ℝ)≤L^3:=by
   linarith only[_kz hL2 hLpos.le,_cw,
    show L^2*L=L^3 by ring]
  have hm : 100*L^2≤L^3*L^2:=_kz hL3 (_kM L);linarith only[hm,_jv,show L^3*L^2=L^5 by ring]
 have hN_ge : 1000≤N:=_kk.mp (show (1000:ℝ)≤(N:ℝ) by
  nlinarith only[_c0,_cw])
 have hN1 : 1≤N:=by omega
 set K:ℕ:=Nat.floor ((N:ℝ)/L^2);have _hZ:(K:ℝ)≤(N:ℝ)/L^2:=floor_le (by positivity)
 have hK_gt:(N:ℝ)/L^2-1<(K:ℝ):=Nat.sub_one_lt_floor _
 have h1_2L2:(1:ℝ)≤(N:ℝ)/(2*L^2) :=
  (one_le_div (by positivity)).mpr (by linarith only[_c0,sq_nonneg L])
 have _jy:(N:ℝ)/(2*L^2)≤(K:ℝ):=by
  have heq:(N:ℝ)/L^2-(N:ℝ)/(2*L^2)=(N:ℝ)/(2*L^2):=by
   field_simp;ring
  linarith only[hK_gt,h1_2L2,heq]
 have _g6 : 0 < K:=_kj.mp (_kJ zero_lt_one (h1_2L2.trans _jy))
 have _gI : 30*K ≤ N:=by
  have h1:(K:ℝ)*L^2≤(N:ℝ):=(_kF (sq_pos_of_pos hLpos)).mp _hZ;have h2:(30:ℝ)≤L^2:=by nlinarith only[_cw]
  have h3:=_ky h2 (_ki (α:=ℝ) K)
  exact_mod_cast (show (30:ℝ)*(K:ℝ)≤(N:ℝ) by
   linarith only[h1,h3,show (K:ℝ)*30=30*(K:ℝ) by ring])
 have h3K1 : 3*(K:ℝ)+1≤4*(N:ℝ)/L^2:=by
  have h1:(1:ℝ)≤(N:ℝ)/L^2 :=
   (one_le_div (by positivity)).mpr (by linarith only[_c0,sq_nonneg L])
  have h2 : 3*((N:ℝ)/L^2)+(N:ℝ)/L^2=4*(N:ℝ)/L^2:=by ring
  linarith only[_hZ,h1,h2]
 rw[filter_congr_decidable];set S:=(_aC N).filter fun op=>Dε*_o op<(Dε-1)*N
 have _eF:∀ (steps : List (_ac N)) (R:Finset (Fin N))
   (E:Fin N → Finset (Fin N)),
   (∀ x,(E x).card≤3*K) →
   let F:=S.filter fun op=>_T op K univ steps R ∧
    ∀ x,_O op x R=E x
   (F.card:ℝ) ≤ exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
  intro steps R E hE F;by_cases hFne : F.card=0
  ·rw[hFne,cast_zero];exact (exp_pos _).le
  have _eb:∀ op∈F,Assoc op∧_T op K univ steps R ∧
    (∀ x,_O op x R=E x)∧Dε*_o op<(Dε-1)*N:=by
   intro op hop;rcases _jN.mp hop with⟨hopS,hv,hleft⟩
   rcases _jN.mp hopS with⟨hopA,_h'⟩
   exact⟨(_jN.mp hopA).2,hv,hleft,_h'⟩
  set w:=Rᶜ.card;set r:=R.card;have hwr : w+r=N:=by dsimp[w,r];simp[card_compl_add_card]
  have _du:(w:ℝ)+(r:ℝ)=(N:ℝ):=by exact_mod_cast hwr
  set B:=w+3*K+1;have hB1 : 1≤B:=by omega
  have hBpos:(0:ℝ)<(B:ℝ):=by positivity
  have hBr:(B:ℝ)=(w:ℝ)+3*(K:ℝ)+1:=by simp[B,add_assoc]
  have _cW : 0 ≤ log (B:ℝ):=_kb (by exact_mod_cast hB1)
  have _ew : B < N→(r:ℝ)^2*log (B:ℝ) ≤
    phi N B+8*(N:ℝ)^2/L:=by
   intro hBN
   have _d7 : log (B:ℝ)≤L :=
    _kc hBpos (by exact_mod_cast hBN.le)
   have hsub:(r:ℝ)≤((N - B:ℕ):ℝ)+(3*(K:ℝ)+1):=by
    rw[cast_sub hBN.le];linarith only[_du,hBr]
   have _iE:((N - B:ℕ):ℝ)≤(N:ℝ):=by
    rw[cast_sub hBN.le];linarith only[hBpos]
   have _hk:(r:ℝ)≤(N:ℝ):=by linarith only[_du,_ki (α:=ℝ) w]
   have _i':(r:ℝ)^2-((N - B:ℕ):ℝ)^2≤2*(N:ℝ)*(3*(K:ℝ)+1):=by
    have h1:(r:ℝ)-((N - B:ℕ):ℝ)≤3*(K:ℝ)+1:=by linarith only[hsub]
    have h2:(r:ℝ)+((N - B:ℕ):ℝ)≤2*(N:ℝ):=by linarith only[_hk,_iE]
    have hnn : 0≤(r:ℝ)+((N - B:ℕ):ℝ):=by positivity
    rcases le_or_gt ((r:ℝ)-((N - B:ℕ):ℝ)) 0 with hn | hp
    ·have hle:(r:ℝ)^2-((N - B:ℕ):ℝ)^2≤0:=by
      linarith only[mul_nonpos_of_nonneg_of_nonpos hnn hn,
       show ((r:ℝ)+((N - B:ℕ):ℝ))*((r:ℝ)-((N - B:ℕ):ℝ)) =
        (r:ℝ)^2-((N - B:ℕ):ℝ)^2 by ring]
     exact hle.trans (by positivity)
    ·calc (r:ℝ)^2-((N - B:ℕ):ℝ)^2
       = ((r:ℝ)+((N - B:ℕ):ℝ))*((r:ℝ)-((N - B:ℕ):ℝ)):=by ring
      _≤(2*(N:ℝ))*(3*(K:ℝ)+1):=mul_le_mul h2 h1 hp.le (by positivity)
   have h2:(3:ℝ)*(K:ℝ)+1≤4*(N:ℝ)/L^2:=h3K1
   have h3 : 2*(N:ℝ)*(3*(K:ℝ)+1)≤2*(N:ℝ)*(4*(N:ℝ)/L^2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
   have _i7 : 2*(N:ℝ)*(3*(K:ℝ)+1)*log (B:ℝ) ≤
     8*(N:ℝ)^2/L :=
    (mul_le_mul h3 _d7 _cW (by positivity)).trans
     (le_of_eq (by field_simp;ring))
   dsimp[phi];have hm:=_kz _i' _cW
   linarith only[hm,_i7,
    show ((r:ℝ)^2-((N - B:ℕ):ℝ)^2)*log (B:ℝ) =
     (r:ℝ)^2*log (B:ℝ)-((N - B:ℕ):ℝ)^2*log (B:ℝ) by ring]
  have _fm:((F.card:ℝ)>0) →
    (log (F.card:ℝ) ≤ log (F0 N:ℝ)-20*(N:ℝ)^2/L) →
    (F.card:ℝ) ≤ exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L) :=
   fun hpos hle=>(Real.log_le_iff_le_exp hpos).mp hle
  have _eS:(0:ℝ)<(F.card:ℝ):=_kj.mpr (_km hFne);refine _fm _eS ?_
  have _dA : log (F.card:ℝ)≤(r:ℝ)^2*log (B:ℝ):=by
   have hb:(F.card:ℝ)≤((B^(r^2):ℕ):ℝ):=_kk.mpr
    (_bJ F steps R E (fun op hop=>⟨(_eb op hop).1,
     (_eb op hop).2.1,(_eb op hop).2.2.1⟩) hE)
   exact (log_le_log _eS hb).trans (by rw[cast_pow,log_pow,cast_pow])
  have h28L : 28*(N:ℝ)^2/L≤1/300*(N:ℝ)^2:=by
   rw[div_le_iff₀ hLpos,mul_assoc,mul_comm ((N:ℝ)^2) L,← mul_assoc];exact _kz (by linarith only[_cw]) (_kM (N:ℝ))
  rcases lt_or_ge (B:ℝ) (9/20*(N:ℝ)/L) with hBlo | hBge
  ·
   have hBN : B < N:=by
    have h1 : 9/20*(N:ℝ)/L≤(N:ℝ):=by
     rw[div_le_iff₀ hLpos]
     linarith only[hNpos,_ky
      (show (1:ℝ)≤L by linarith only[_cw]) hNpos.le]
    exact cast_lt.mp (_kJ hBlo h1)
   have h1:=_ew hBN;have h2:=_d9 B hB1 hBlo;rw[mul_div_assoc] at h1 h28L ⊢;linarith only[_dA,h1,h2,h28L]
  rcases lt_or_ge (11/20*(N:ℝ)/L) (B:ℝ) with hBhi | hBmid
  ·
   rcases lt_or_ge B N with hBN | hBN
   ·have h1:=_ew hBN;have h2:=_d' B hBhi hBN
    rw[mul_div_assoc] at h1 h28L ⊢;linarith only[_dA,h1,h2,h28L]
   ·
    have hK3 : 4*(N:ℝ)/L^2≤(N:ℝ)/3:=by
     rw[div_le_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num)]
     have hL2:(12:ℝ)≤L^2:=by nlinarith only[_cw]
     linarith only[_ky hL2 hNpos.le]
    have _gj:(r:ℝ)≤(N:ℝ)/3:=by
     have hNB:(N:ℝ)≤(B:ℝ):=by exact_mod_cast hBN
     linarith only[hNB,hBr,_du,h3K1,hK3]
    have hB2N:(B:ℝ)≤2*(N:ℝ):=by
     have hwN:(w:ℝ)≤(N:ℝ):=by linarith only[_du,_ki (α:=ℝ) r]
     linarith only[hBr,hwN,h3K1,hK3,hNpos]
    have _iM : log (B:ℝ)≤2*L:=by
     refine (_kc hBpos hB2N).trans ?_
     rw[log_mul (by norm_num) hNpos.ne']
     have _eo : log (N:ℝ)=L:=rfl;rw[_eo];linarith only[Real.log_two_lt_d9,_cw]
    have hr2B:(r:ℝ)^2*log (B:ℝ)≤2/9*(N:ℝ)^2*L:=by
     have h1:(r:ℝ)^2≤((N:ℝ)/3)^2 :=
      _kK (_ki (α:=ℝ) _) _gj 2
     have hm:=mul_le_mul h1 _iM _cW (by positivity)
     linarith only[hm,
      show ((N:ℝ)/3)^2*(2*L)=2/9*(N:ℝ)^2*L by ring]
    have _gK : 1/2*(N:ℝ)^2*L ≤ log (F0 N:ℝ):=by
     have h1 : log (2*L)<1/40000*L:=(_kG hLpos).mp _c5
     have h2 : 4*log (2*L)/L<4/40000:=by
      rw[mul_div_assoc];linarith only[_c5]
     have hc : 1/2*L ≤ L - log (2*L)-1-4*log (2*L)/L:=by
      linarith only[h1,h2,_cw]
     linarith only[hF0_ge,_ky hc (_kM (N:ℝ)),
      show (N:ℝ)^2*(1/2*L)=1/2*(N:ℝ)^2*L by ring]
    have hgapN : 20*(N:ℝ)^2/L≤1/4*(N:ℝ)^2*L:=by
     have h1 : 20*(N:ℝ)^2/L≤(N:ℝ)^2:=by
      rw[div_le_iff₀ hLpos]
      linarith only[_ky
       (show (20:ℝ)≤L by linarith only[_cw]) (_kM (N:ℝ))]
     have h2:(N:ℝ)^2*4≤(N:ℝ)^2*L :=
      _ky (by linarith only[_cw]) (_kM (N:ℝ))
     linarith only[h1,h2,_kM (N:ℝ)]
    have _jw : 0≤(N:ℝ)^2*L:=by positivity
    linarith only[_dA,hr2B,_gK,hgapN,_jw]
  ·
   have hBN : B < N:=cast_lt.mp (lt_of_le_of_lt hBmid (by
    rw[div_lt_iff₀ hLpos]
    linarith only[hNpos,_ky
     (show (1:ℝ)≤L by linarith only[_cw]) hNpos.le]))
   have _iq:(r:ℝ)^2*log (B:ℝ) ≤
     log (F0 N:ℝ)+8*(N:ℝ)^2/L :=
    (_ew hBN).trans (add_le_add_left (_az hB1 hBN) _)
   have h4L : 4*(N:ℝ)/L^2≤1/100*(N:ℝ)/L:=by
    rw[div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]
    have hm:=_ky (show (400:ℝ)≤L by linarith only[_cw])
     (_kB hNpos.le hLpos.le)
    linarith only[hm,
     show 400*((N:ℝ)*L)=400*(N:ℝ)*L by ring,
     show L*((N:ℝ)*L)=(N:ℝ)*L^2 by ring]
   have _fw : 2/5*(N:ℝ)/L≤(w:ℝ):=by
    have _gM : 3*(K:ℝ)+1≤1/100*((N:ℝ)/L):=by
     simpa only[mul_div_assoc] using h3K1.trans h4L
    have hb : 9/20*((N:ℝ)/L)≤(B:ℝ):=by rwa [mul_div_assoc] at hBge
    rw[mul_div_assoc];linarith only[hb,hBr,_gM,show (0:ℝ)≤(N:ℝ)/L by positivity]
   have hw_hi:(w:ℝ)≤3/5*(N:ℝ)/L:=by
    have hb:=hBmid;rw[mul_div_assoc] at hb ⊢
    linarith only[hb,hBr,_ki (α:=ℝ) K,
     show (0:ℝ)≤(N:ℝ)/L by positivity]
   have _d1 : 10*Dε*w ≤ N:=by
    have h1:(w:ℝ)*L≤3/5*(N:ℝ):=(_kF hLpos).mp hw_hi;have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤10*(Dε:ℝ) by positivity)
    have h3:=_kz
     (show 6*(Dε:ℝ)≤L by linarith only[hL,hDε_rpos]) hNpos.le
    have h4:(10*(Dε:ℝ)*(w:ℝ))*L≤(N:ℝ)*L:=by
     linarith only[h2,h3,
      show 10*(Dε:ℝ)*((w:ℝ)*L)=(10*(Dε:ℝ)*(w:ℝ))*L by ring,
      show 10*(Dε:ℝ)*(3/5*(N:ℝ))=6*(Dε:ℝ)*(N:ℝ) by ring,
      show L*(N:ℝ)=(N:ℝ)*L by ring]
    exact_mod_cast (mul_le_mul_iff_left₀ hLpos).mp h4
   have _cY : 99/100*(N:ℝ)≤(r:ℝ):=by
    have hw1:(w:ℝ)≤1/100*(N:ℝ):=hw_hi.trans (by
     rw[div_le_iff₀ hLpos]
     linarith only[_ky
      (show (60:ℝ)≤L by linarith only[_cw]) hNpos.le])
    linarith only[_du,hw1]
   have _d7 : log (B:ℝ)≤L :=
    _kc hBpos (by exact_mod_cast hBN.le)
   have _cR : L/2 ≤ log (B:ℝ):=by
    have hBsq:(N:ℝ)≤(B:ℝ)^2:=by
     have h1:(N:ℝ)/(3*L)≤(B:ℝ):=le_trans (by
      rw[div_le_div_iff₀ (by positivity) hLpos]
      have hnl : 0≤(N:ℝ)*L:=by positivity
      linarith only[hnl,show 9/20*(N:ℝ)*(3*L)=27/20*((N:ℝ)*L) by ring])
      hBge
     have h2 : 9*L^2≤(N:ℝ):=by linarith only[_c0,_kM L]
     calc
      (N:ℝ)≤((N:ℝ)/(3*L))^2:=by
        rw[div_pow,le_div_iff₀ (by positivity)]
        linarith only[_ky h2 hNpos.le,
         show (3*L)^2=9*L^2 by ring,
         show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
      _≤(B:ℝ)^2:=pow_le_pow_left₀ (by positivity) h1 2
    have:=_kc hNpos hBsq
    rw[log_pow] at this;push_cast at this;linarith
   have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
   have _iH:=_a4 F steps R E hN1 _eb hE _d1 _gI;dsimp only at _iH
   set _cx:=N/(10*Dε);set _ct:=N/(6*Dε)
   have hNDε:(1000:ℝ)*(Dε:ℝ)≤(N:ℝ):=by
    have t1:(1000:ℝ)*(Dε:ℝ)≤L:=by linarith only[hL,hDε_rpos]
    have t2 : L ≤ L^2:=by nlinarith only[_cw]
    linarith only[t1,t2,_c0,_kM L]
   have _fQ:(N:ℝ)/(11*(Dε:ℝ))≤(_cx:ℝ):=by
    have h10p:(0:ℝ)<10*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
    have h110p:(0:ℝ)<110*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
    have t0:(N:ℝ)/(10*(Dε:ℝ))-1≤(_cx:ℝ):=by
     have h:=Nat.lt_mul_div_succ N (Nat.mul_pos (by norm_num : 0<10) hDε_pos)
     have hr:(N:ℝ)<10*(Dε:ℝ)*((_cx:ℝ)+1):=by exact_mod_cast h
     rw[sub_le_iff_le_add,div_le_iff₀ h10p]
     linarith only[hr,show ((_cx:ℝ)+1)*(10*(Dε:ℝ)) =
      10*(Dε:ℝ)*((_cx:ℝ)+1) by ring]
    have h1:(1:ℝ)≤(N:ℝ)/(110*(Dε:ℝ)) :=
     (one_le_div h110p).mpr (by linarith only[hNDε,hDε_rpos])
    have hDne:(Dε:ℝ)≠0:=hDε_rpos.ne'
    have heq:(N:ℝ)/(10*(Dε:ℝ))-(N:ℝ)/(110*(Dε:ℝ)) =
      (N:ℝ)/(11*(Dε:ℝ)):=by field_simp;ring
    linarith only[t0,h1,heq]
   have hht_le:(_cx:ℝ)≤(N:ℝ)/(10*(Dε:ℝ)):=by
    rw[le_div_iff₀ (mul_pos (by norm_num) hDε_rpos)]
    have hm : 10*(Dε:ℝ)*(_cx:ℝ)≤(N:ℝ):=by
     exact_mod_cast _kn N (10*Dε)
    linarith only[hm,show (_cx:ℝ)*(10*(Dε:ℝ)) =
     10*(Dε:ℝ)*(_cx:ℝ) by ring]
   have _dt:(N:ℝ)/(7*(Dε:ℝ))≤(_ct:ℝ):=by
    have h:=Nat.lt_mul_div_succ N (Nat.mul_pos (by norm_num : 0<6) hDε_pos)
    have hr:(N:ℝ)<6*(Dε:ℝ)*((_ct:ℝ)+1):=by exact_mod_cast h
    rw[div_le_iff₀ (mul_pos (by norm_num) hDε_rpos)]
    nlinarith only[hr,hNDε,hDε_rpos]
   have hN10_le':((N/10:ℕ):ℝ)≤(N:ℝ)/10:=by
    have h : 10*((N/10:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast _kn N 10
    linarith only[h]
   have hN10_ge':(N:ℝ)/12≤((N/10:ℕ):ℝ):=by
    have h:(N:ℝ)<10*(((N/10:ℕ):ℝ)+1):=by
     exact_mod_cast Nat.lt_mul_div_succ N (by norm_num : 0<10)
    nlinarith only[h,_c0,_cw]
   have h3K_le' : 3*(K:ℝ)≤(N:ℝ)/100:=by
    have h1 : 4*(N:ℝ)/L^2≤(N:ℝ)/100:=by
     rw[div_le_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num)]
     have h2:(400:ℝ)≤L^2:=by nlinarith only[_cw]
     linarith only[_ky h2 hNpos.le]
    linarith only[h3K1,h1]
   have hct_mul' : 6*(Dε:ℝ)*(_ct:ℝ)≤(N:ℝ):=by
    exact_mod_cast _kn N (6*Dε)
   set M:=log (F0 N:ℝ)-20*(N:ℝ)^2/L-3
   have _cD:∀ x:ℝ,0 < x →
     log x≤(r:ℝ)^2*log (B:ℝ)-30*(N:ℝ)^2/L →
     x ≤ exp M:=fun x hx hle=>by
    rw[← Real.log_le_iff_le_exp hx]
    have h3le : 3≤2*(N:ℝ)^2/L:=by
     rw[le_div_iff₀ hLpos];have t1 : 3*L≤(N:ℝ):=by nlinarith only[_c0,_cw]
     have t2:(1:ℝ)≤(N:ℝ):=by linarith only[t1,_cw]
     have t3:=mul_le_mul t1 t2 (by positivity) hNpos.le
     linarith only[t3,hLpos,show 3*L*1=3*L by ring,
      show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
    have _:=_d7
    linarith only[hle,_iq,h3le,show (0:ℝ)≤(N:ℝ)^2/L by positivity,
     show 8*(N:ℝ)^2/L=8*((N:ℝ)^2/L) by ring,
     show 20*(N:ℝ)^2/L=20*((N:ℝ)^2/L) by ring,
     show 30*(N:ℝ)^2/L=30*((N:ℝ)^2/L) by ring,
     show 2*(N:ℝ)^2/L=2*((N:ℝ)^2/L) by ring]
   obtain⟨ht1,ht2⟩:=_bw hNpos hDε_pos hDε_rpos hDε_ge hL _cw hLpos
    _c0 hNDε hBpos _cR _du _cY hw_hi hN10_le' hN10_ge' _fQ hht_le _dt
    hct_mul' hlog2 _cD
   obtain⟨ht3,ht4,ht5⟩:=_bx (w:=w) hN1 hL
    (by linarith only[_c0,_kM L]) hB1 _cR
    (by linarith only[_cY,hNpos])
    (by linarith only[_du,_ki (α:=ℝ) w])
    (by
     have h2:=_kz ((_kF hLpos).mp hw_hi) hNpos.le
     change 2*(w:ℝ)*(N:ℝ)*L≤6/5*(N:ℝ)^2
     linarith only[h2,
      show 2*(w:ℝ)*(N:ℝ)*L=2*((w:ℝ)*L*(N:ℝ)) by ring,
      show 3/5*(N:ℝ)*(N:ℝ)=3/5*(N:ℝ)^2 by ring])
    h3K_le' _dt hct_mul' _cD
   obtain⟨ht6,ht7⟩:=_bT hNpos hN1 hDε_pos hDε_rpos hDε_ge hL _cw hLpos
    _c0 _jv hNDε hBpos hBr _du _cY _fw hw_hi h3K1 h4L hN10_le' h3K_le' _dt
    hct_mul' hlog2 _cD
   have hcast:(F.card:ℝ)≤7*exp M:=by
    have hmid' : F.card ≤
      2*(2^N*2^(_cx*N)*B^(r^2 - _cx*(N/10))) +
      2^N*N^(2*(_ct/5))*N^(2*w*N)*B^((r - _ct/5)*r) +
      2^N*N^(_ct/3)*N^(2*w*N) *
       B^((r - _ct/3)*r+(_ct/3)*(N/10+3*K)) +
      N*2^N*N^N*B^(r*(r - N/30)) +
      2^N*N^(_ct/3)*N^(2*w*N) *
       B^(r*(r - _ct/3)+(_ct/3)*(2*(N/10))) +
      2^N*2^((_ct/2)*w)*(9*w/10+3*K+1)^((_ct/2)*r) *
       B^((r - _ct/2)*r) +
      N*N^N*N^(w*r) *
       (w-9*w/10+3*K+2)^((r - N/10-3*K)*r) *
       B^(r^2-(r - N/10-3*K)*r):=_iH
    refine (_kk.mpr hmid').trans ?_
    rw[cast_add,cast_add,cast_add,cast_add,cast_add,cast_add]
    exact (_kI (_kI (_kI (_kI (_kI
     (_kI ht1 ht2) ht3) ht4) ht5) ht6) ht7).trans (le_of_eq (by ring))
   have h7:(7:ℝ) ≤ exp 3:=by
    have he:=Real.exp_one_gt_d9
    have h3 : exp 3=exp 1*exp 1*exp 1:=by
     rw[← exp_add,← exp_add];norm_num
    have ep:=_kf (1:ℝ);nlinarith only[he,h3,ep]
   have _gF:(F.card:ℝ) ≤ exp (M+3):=by
    rw[exp_add]
    exact hcast.trans (by
     simpa only[mul_comm (exp M)] using
      _kz h7 (_kf M).le)
   have _iL:=(Real.log_le_iff_le_exp _eS).mpr _gF;dsimp only[M] at _iL;linarith only[_iL]
 have _cZ:∀ op∈S,∃ (steps : List (_ac N)) (R:Finset (Fin N)),
   _T op K univ steps R∧steps.length ≤ N/K:=by
  intro op _;obtain⟨steps,R,hv,_,hlen⟩:=_bU op _g6 univ;rw[card_univ,Fintype.card_fin] at hlen
  exact⟨steps,R,hv,(Nat.le_div_iff_mul_le _g6).mpr (Nat.le.intro hlen)⟩
 let stepsOf:(Fin N → Fin N → Fin N) → List (_ac N):=fun op =>
  if h : op∈S then (_cZ op h).choose else []
 let ROf:(Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  if h : op∈S then (_cZ op h).choose_spec.choose else ∅
 have _hS : S.card ≤ ∑ t∈range (N/K+1),
   (S.filter fun op=>(stepsOf op).length=t).card:=by
  refine (card_le_card (t:=(range (N/K+1)).biUnion
   fun t=>S.filter fun op=>(stepsOf op).length=t) ?_).trans card_biUnion_le
  intro op hop
  refine mem_biUnion.mpr ⟨(stepsOf op).length,mem_range.mpr ?_,
   _jN.mpr ⟨hop,rfl⟩⟩
  simp only[stepsOf,dif_pos hop];exact Nat.lt_succ_of_le (_cZ op hop).choose_spec.choose_spec.2
 have hterm:∀ t∈range (N/K+1),
   (((S.filter fun op=>(stepsOf op).length=t).card:ℕ):ℝ) ≤
    ((N*2^N*N^(2*N))^t:ℝ)*(2:ℝ)^N *
    ((N+1:ℝ)^(3*K*N)) *
    exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
  intro t _;set St:=S.filter fun op=>(stepsOf op).length=t
  let vecOf:(Fin N → Fin N → Fin N)→(Fin t → _ac N):=fun op i =>
   if h : i.1<(stepsOf op).length then (stepsOf op)[i.1]
   else (⟨0,hN1⟩,∅,fun _=>⟨0,hN1⟩,fun _=>⟨0,hN1⟩)
  have hkey1:(St.image fun op=>(vecOf op,ROf op)).card ≤
    (N*2^N*N^(2*N))^t*2^N:=by
   refine (card_le_card (t:=univ) (fun _ _=>_jW _)).trans ?_
   rw[card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin];exact _kr (2^N) (_bt N t)
  have hfib1:∀ op₀∈St,
    (((St.filter fun op=>(vecOf op,ROf op)=(vecOf op₀,ROf op₀)).card:ℕ):ℝ) ≤
     ((N+1:ℝ)^(3*K*N)) *
     exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
   intro op₀ hop₀;set S₁:=St.filter fun op=>(vecOf op,ROf op)=(vecOf op₀,ROf op₀);set s₀:=stepsOf op₀;set R₀:=ROf op₀
   have _eq:∀ op∈S₁,_T op K univ s₀ R₀:=by
    intro op hop;rcases _jN.mp hop with⟨hopSt,heq⟩
    rcases _jN.mp hopSt with⟨hopS,hlen⟩
    have hlen₀:(stepsOf op₀).length=t:=(_jN.mp hop₀).2;simp only[Prod.mk.injEq] at heq;rcases heq with⟨hv_eq,hR⟩
    have hs : stepsOf op=s₀:=List.ext_getElem (hlen.trans hlen₀.symm) fun i hi1 hi2=>by
     have hc:=congr_fun hv_eq ⟨i,hlen ▸ hi1⟩;dsimp only[vecOf] at hc;have hi2' : i<(stepsOf op₀).length:=hi2;rw[dif_pos hi1,dif_pos hi2'] at hc;exact hc
    have hv:=(_cZ op hopS).choose_spec.choose_spec.1
    have hs':(_cZ op hopS).choose=s₀:=by
     dsimp only[stepsOf] at hs;rwa [dif_pos hopS] at hs
    have hR':(_cZ op hopS).choose_spec.choose=R₀:=by
     dsimp only[ROf] at hR;rwa [dif_pos hopS] at hR
    rwa [← hs',← hR']
   have _eW:∀ op∈S₁,∀ x:Fin N,(_O op x R₀).card≤3*K:=by
    intro op hop x;have h:=_eq op hop
    have _fi:∀ {Rinit:Finset (Fin N)}{st : List (_ac N)},
      _T op K Rinit st R₀→(_O op x R₀).card≤3*K:=by
     intro Rinit st hv
     induction st generalizing Rinit with
     | nil=>exact hv.1 ▸ (hv.2 x).le
     | cons hd tl ih =>
      rcases hd with⟨g,Z,row,col⟩
      exact ih hv.2.2.2.2.2
    exact _fi h
   have _jz:(S₁.image fun op=>fun x:Fin N=>_O op x R₀).card ≤
     (N+1)^(3*K*N):=_bn S₁ R₀ K _eW
   rw[card_eq_sum_card_image (fun op=>fun x:Fin N=>_O op x R₀) S₁,
    Nat.cast_sum]
   calc
    ∑ E∈S₁.image (fun op=>fun x:Fin N=>_O op x R₀),
      (((S₁.filter fun op=>(fun x=>_O op x R₀)=E).card:ℕ):ℝ)
     ≤ ∑ _E∈S₁.image (fun op=>fun x:Fin N=>_O op x R₀),
      exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
       refine _j1 fun E hE=>?_
       rcases _jR.mp hE with⟨op₁,hop₁,rfl⟩
       refine le_trans (_kk.mpr (card_le_card fun op hop=>?_))
        (_eF s₀ R₀ (fun x=>_O op₁ x R₀) (_eW op₁ hop₁))
       rcases _jN.mp hop with⟨_dg,hEeq⟩
       exact _jN.mpr
        ⟨(_jN.mp (_jN.mp _dg).1).1,
         _eq op _dg,fun x=>congr_fun hEeq x⟩
    _=((S₁.image fun op=>fun x:Fin N=>_O op x R₀).card:ℝ) *
      exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
       rw[sum_const,nsmul_eq_mul]
    _≤((N+1:ℝ)^(3*K*N)) *
      exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
       refine _kz ?_ (_kf _).le
       exact_mod_cast _jz
  rw[card_eq_sum_card_image (fun op=>(vecOf op,ROf op)) St,Nat.cast_sum]
  calc
   ∑ k∈St.image (fun op=>(vecOf op,ROf op)),
     (((St.filter fun op=>(vecOf op,ROf op)=k).card:ℕ):ℝ)
    ≤ ∑ _k∈St.image (fun op=>(vecOf op,ROf op)),
     ((N+1:ℝ)^(3*K*N)) *
     exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
      refine _j1 fun k hk=>?_
      rcases _jR.mp hk with⟨op₀,hop₀,rfl⟩
      exact hfib1 op₀ hop₀
   _=((St.image fun op=>(vecOf op,ROf op)).card:ℝ) *
     (((N+1:ℝ)^(3*K*N)) *
     exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L)):=by
      rw[sum_const,nsmul_eq_mul]
   _≤(((N*2^N*N^(2*N))^t:ℝ)*(2:ℝ)^N) *
     (((N+1:ℝ)^(3*K*N)) *
     exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L)):=by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hkey1
   _=_:=by ring
 have _gR:((N/K:ℕ):ℝ)≤2*L^2:=by
  have h1:(K:ℝ)*((N/K:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast _kn N K
  have h2:((N:ℝ)/(2*L^2))*((N/K:ℕ):ℝ)≤(N:ℝ) :=
   le_trans (_kz _jy (_ki (α:=ℝ) _)) h1
  rw[div_mul_eq_mul_div] at h2;have h3:=(div_le_iff₀ (show (0:ℝ)<2*L^2 by positivity)).mp h2
  exact (mul_le_mul_iff_right₀ hNpos).mp (by
   linarith only[h3,show (N:ℝ)*(2*L^2)=2*L^2*(N:ℝ) by ring])
 have _fG:((N/K+1:ℕ):ℝ) *
   (((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N/K)*(2:ℝ)^N *
    ((N+1:ℝ)^(3*K*N))) ≤ exp (19*(N:ℝ)^2/L):=by
  rw[← Real.log_le_iff_le_exp (by positivity)]
  rw[log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   _ke,_ke,_ke,
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   _ke,_ke]
  push_cast
  have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
  have hN1r:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN1
  have hlogN1 : log ((N:ℝ)+1)≤L+1:=by
   refine (log_le_log (by positivity)
    (show (N:ℝ)+1≤2*(N:ℝ) by linarith only[hN1r])).trans ?_
   rw[log_mul (by norm_num) hNpos.ne']
   have hd : log (N:ℝ)=L:=rfl;linarith only[hd,hlog2]
  have h1 : log (((N/K:ℕ):ℝ)+1)≤L :=
   log_le_log (by positivity) (by nlinarith only[_gR,_c0,_cw])
  have h2l:(N:ℝ)*log 2≤(N:ℝ)*L :=
   _ky (by linarith only[hlog2,_cw]) hNpos.le
  have h2:((N/K:ℕ):ℝ)*(L+(N:ℝ)*log 2+2*(N:ℝ)*L) ≤
    8*(N:ℝ)*L^3:=by
   have hL1 : L≤(N:ℝ)*L:=le_mul_of_one_le_left hLpos.le hN1r
   have _cU : L+(N:ℝ)*log 2+2*(N:ℝ)*L≤4*(N:ℝ)*L:=by
    linarith only[hL1,h2l]
   exact (mul_le_mul _gR _cU (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hL4N : L^4≤(N:ℝ):=by
   have hm:=_ky (show (1:ℝ)≤L by linarith only[_cw])
    (show 0≤L^4 by positivity)
   linarith only[hm,_jv,show L^4*L=L^5 by ring]
  have h3 : 8*(N:ℝ)*L^3≤8*(N:ℝ)^2/L:=by
   rw[le_div_iff₀ hLpos]
   linarith only[_ky hL4N hNpos.le,
    show 8*(N:ℝ)*L^3*L=8*((N:ℝ)*L^4) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have h4 : 3*(K:ℝ)*(N:ℝ)*log ((N:ℝ)+1)≤6*(N:ℝ)^2/L:=by
   have hlp : L+1≤2*L:=by linarith only[_cw]
   calc
    3*(K:ℝ)*(N:ℝ)*log ((N:ℝ)+1)
     ≤ 3*((N:ℝ)/L^2)*(N:ℝ)*(2*L) :=
      _kA (_kz
       (mul_le_mul_of_nonneg_left _hZ (by norm_num)) hNpos.le)
       (hlogN1.trans hlp) (log_nonneg (by linarith only[hN1r])) (by positivity)
    _=6*(N:ℝ)^2/L:=by field_simp;ring
  have h5 : L+(N:ℝ)*log 2≤(N:ℝ)^2/L:=by
   rw[le_div_iff₀ hLpos];have hL1 : L≤(N:ℝ)*L:=le_mul_of_one_le_left hLpos.le hN1r
   have hm:=_ky (show 2*L^2≤(N:ℝ) by
    linarith only[_c0,_kM L]) hNpos.le
   linarith only[_kz (_kI hL1 h2l) hLpos.le,hm,
    show ((N:ℝ)*L+(N:ℝ)*L)*L=(N:ℝ)*(2*L^2) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have hd : log (N:ℝ)=L:=rfl;have _jw : 0≤(N:ℝ)^2/L:=by positivity
  rw[mul_div_assoc] at h3 h4 ⊢;linarith only[h1,h2,h3,h4,h5,hd,_jw]
 have _f0:(1:ℝ)≤(N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N) :=
  one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN1) (one_le_pow₀ (by norm_num)))
   (one_le_pow₀ (by exact_mod_cast hN1))
 have hsum:(S.card:ℝ)≤((N/K+1:ℕ):ℝ) *
   (((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N/K)*(2:ℝ)^N *
    ((N+1:ℝ)^(3*K*N))) *
   exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
  refine le_trans (_kk.mpr _hS) ?_
  rw[Nat.cast_sum]
  calc
   ∑ t∈range (N/K+1),
     (((S.filter fun op=>(stepsOf op).length=t).card:ℕ):ℝ)
    ≤ ∑ _t∈range (N/K+1),
     (((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N/K)*(2:ℝ)^N *
      ((N+1:ℝ)^(3*K*N))) *
     exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by
      refine _j1 fun t ht=>(hterm t ht).trans ?_
      have htle : t ≤ N/K:=Nat.lt_succ_iff.mp (mem_range.mp ht)
      have hpow:((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^t ≤
        ((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N/K) :=
       pow_le_pow_right₀ _f0 htle
      have hnn : 0≤(2:ℝ)^N*((N+1:ℝ)^(3*K*N)) *
        exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L):=by positivity
      have:=_kz hpow hnn
      simpa only[mul_assoc] using this
   _=_:=by rw[sum_const,card_range,nsmul_eq_mul];ring
 have hF0_pos:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi (by omega))
 have _gO : 2*(N:ℝ)*L≤(N:ℝ)^2/L:=by
  rw[le_div_iff₀ hLpos];have hm:=_ky _c0 hNpos.le
  linarith only[hm,_kB hNpos.le (_kM L),
   show 2*(N:ℝ)*L*L=2*((N:ℝ)*L^2) by ring,
   show (N:ℝ)*(20*L^2)=20*((N:ℝ)*L^2) by ring,
   show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
 calc
  (S.card:ℝ)
   ≤ exp (19*(N:ℝ)^2/L) *
     exp (log (F0 N:ℝ)-20*(N:ℝ)^2/L) :=
    hsum.trans (_kz _fG (_kf _).le)
  _=exp (-(N:ℝ)^2/L)*exp (log (F0 N:ℝ)):=by
    rw[← exp_add,← exp_add];congr 1;ring
  _ ≤ exp (-2*(N:ℝ)*L)*(F0 N:ℝ):=by
    rw[Real.exp_log hF0_pos];refine _kz (_kg.mpr ?_) hF0_pos.le
    rw[neg_div];linarith only[_gO]
noncomputable def Mth:ℕ:=Classical.choose (⟨2^150,rfl⟩:∃ x:ℕ,x=2^150)
lemma _bZ : Mth=2^150:=Classical.choose_spec (⟨2^150,rfl⟩:∃ x:ℕ,x=2^150)
lemma _aL : 0 < Mth:=by rw[_bZ];positivity
lemma _aB:(103:ℝ) ≤ log (Mth:ℝ):=by
 have:(Mth:ℝ)=(2:ℝ)^(150:ℕ):=by rw[_bZ];norm_num
 rw[this,log_pow];have h2:(693/1000:ℝ) < log 2:=lt_trans (by norm_num) Real.log_two_gt_d9
 norm_num;linarith
lemma _aO:(60:ℝ) ≤ log (Mth:ℝ):=by
 linarith only[_aB]
lemma eight_hundred_mul_Mth_le_Dε:(800:ℝ)*(Mth:ℝ)≤(Dε:ℝ):=by
 have h1:(2:ℝ)^(10:ℕ)=1024:=by norm_num
 have h2:(Mth:ℝ)=((2:ℝ)^(10:ℕ))^(15:ℕ):=by rw[_bZ];ring
 have h3:(Dε:ℝ)=(10:ℝ)^(50:ℕ):=by rw[Dε_def];norm_num
 rw[h2,h1,h3];norm_num
lemma million_le_Dε:(1000000:ℝ)≤(Dε:ℝ):=by
 have h1:(2:ℝ)^(10:ℕ)=1024:=by norm_num
 have h2:(Mth:ℝ)=((2:ℝ)^(10:ℕ))^(15:ℕ):=by rw[_bZ];ring
 have h3:(10000:ℝ)≤(Mth:ℝ):=by rw[h2,h1];norm_num
 linarith[eight_hundred_mul_Mth_le_Dε]
lemma Dε_pos' : 0 < Dε:=by rw[Dε_def];positivity
lemma thousand_le_Dε:(1000:ℝ)≤(Dε:ℝ):=by linarith[million_le_Dε]
def _z {N:ℕ} (op:Fin N → Fin N → Fin N):Fin N → Fin N → Fin N:=fun a b=>op b a
lemma _9 {N:ℕ} (op:Fin N → Fin N → Fin N) : _z (_z op)=op:=rfl
lemma _ck {N:ℕ}{op:Fin N → Fin N → Fin N} (h : Assoc op) : Assoc (_z op) :=
 fun a b c=>(h c b a).symm
lemma isMulIndep_flipOp {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)} :
  _m (_z op) A↔_m op A :=
 ⟨fun h x hx y hy=>h y hy x hx,fun h x hx y hy=>h y hy x hx⟩
lemma _aX {N:ℕ} (op:Fin N → Fin N → Fin N) :
  _o (_z op)=_o op:=by
 classical
 refine le_antisymm ?_ ?_
 ·obtain⟨A,hA,hc⟩:=_aV (_z op)
  rw[← hc];exact _' (isMulIndep_flipOp.mp hA)
 ·obtain⟨A,hA,hc⟩:=_aV op
  rw[← hc];exact _' (isMulIndep_flipOp.mpr hA)
def _f {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (A×ˢA).image fun p=>op p.1 p.2
def _C {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 Aᶜ\_f op A
def _8 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (_C op A).filter fun v=>∃ u∈_C op A,∃ x∈A,op u x=v
def _7 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _8 (_z op) A
def _R {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 A.filter fun y=>∃ u∈_C op A,∃ x∈A,x≠y∧op u x=y
def _ak {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _R (_z op) A
def _K {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _C op A\(_8 op A∪_7 op A)
def _Q {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (_K op A).filter fun v =>
  ∃ u₁∈_K op A,∃ u₂∈_K op A,u₁≠v∧u₂≠v∧op u₁ u₂=v
def _ae {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (A\_R op A).filter fun y=>∃ u₁∈_K op A,∃ u₂∈_K op A,op u₁ u₂=y
def _aq {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (_K op A).filter fun u=>A.card/3≤(A.filter fun x=>op u x=x).card
def _a5 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _aq (_z op) A
def _ah {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (_K op A\_aq op A).filter fun u =>
  A.card/3≤(A.filter fun x=>op u x∈_8 op A∪_R op A).card
def _a0 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _ah (_z op) A
def _J {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _K op A\(_aq op A∪_a5 op A∪_ah op A∪_a0 op A)
def _bb {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (A\_R op A).filter fun x=>∃ u∈_J op A,op u x=x
def _b8 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 _bb (_z op) A
def _an {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (_J op A\_Q op A).filter fun v=>∃ u₂∈_J op A,u₂≠v∧op v u₂=v
def _bj {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):Finset (Fin N) :=
 (_J op A\(_Q op A∪_an op A)).filter fun v=>∃ u₁∈_J op A,op u₁ v=v
def _cp {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):ℕ :=
 (_8 op A).card+(_7 op A).card+(_Q op A).card +
 (_R op A).card+(_ak op A).card+(_ae op A).card
lemma _am {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _f (_z op) A=_f op A:=by
 ext v;simp only[_f,_z,mem_image,mem_product,Prod.exists]
 exact⟨fun⟨a,b,⟨ha,hb⟩,h⟩=>⟨b,a,⟨hb,ha⟩,h⟩,
  fun⟨a,b,⟨ha,hb⟩,h⟩=>⟨b,a,⟨hb,ha⟩,h⟩⟩
lemma _D {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _C (_z op) A=_C op A:=by simp[_C,_am]
lemma _bd {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _K (_z op) A=_K op A:=by
 simp[_K,_7,_9,_D,union_comm]
lemma _b' {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _Q (_z op) A=_Q op A:=by
 ext v;simp only[_Q,_bd,mem_filter,_z]
 exact⟨fun⟨hv,u₁,h1,u₂,h2,n1,n2,he⟩=>⟨hv,u₂,h2,u₁,h1,n2,n1,he⟩,
  fun⟨hv,u₁,h1,u₂,h2,n1,n2,he⟩=>⟨hv,u₂,h2,u₁,h1,n2,n1,he⟩⟩
lemma _ca {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _J (_z op) A=_J op A:=by
 ext u
 simp only[_J,_bd,_a5,_a0,_9,
  _jP,_jX]
 tauto
lemma _b0 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _cp (_z op) A≤2*_cp op A:=by
 have hw2 : _ae (_z op) A⊆_R op A∪_ae op A:=by
  intro y hy;rcases _jN.mp hy with⟨hyA,u₁,h1,u₂,h2,heq⟩
  rw[_bd] at h1 h2;by_cases hL : y∈_R op A
  ·exact _jS _ hL
  ·exact _jT _
    (_jN.mpr ⟨_jP.mpr ⟨(_jP.mp hyA).1,hL⟩,
     u₂,h2,u₁,h1,heq⟩)
 have hc:=(card_le_card hw2).trans (_jU _ _);simp only[_cp,_7,_ak,_9,_b'] at hc ⊢;omega
lemma _bH {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (hA : _m op A) : _f op A⊆Aᶜ:=by
 intro v hv;rcases _jR.mp hv with⟨⟨x,y⟩,hxy,rfl⟩
 rcases _jO.mp hxy with⟨hx,hy⟩
 exact _j3.mpr (hA x hx y hy)
lemma _s {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (hA : _m op A) :
  A.card+(_f op A).card+(_C op A).card=N:=by
 have hsub:=_bH hA
 have h1:(_C op A).card+(_f op A).card=Aᶜ.card :=
  _j6 hsub
 have h2 : Aᶜ.card+A.card=N:=by simp[card_compl_add_card]
 omega
lemma _bm {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N))
  {u x:Fin N} (hu : u∈_C op A) (hx : x∈A) :
  op u x=x∨op u x∈_f op A∪_8 op A∪_R op A:=by
 by_cases heq : op u x=x
 ·exact Or.inl heq
 ·right
  by_cases hA : op u x∈A
  ·exact _jT _ (_jN.mpr ⟨hA,u,hu,x,hx,Ne.symm heq,rfl⟩)
  ·by_cases hB0 : op u x∈_f op A
   ·exact _jS _ (_jS _ hB0)
   ·exact _jS _ (_jT _
     (_jN.mpr ⟨_jP.mpr ⟨_j3.mpr hA,hB0⟩,
      u,hu,x,hx,rfl⟩))
lemma _b6 {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N))
  {u₁ u₂:Fin N} (h₁ : u₁∈_K op A) (h₂ : u₂∈_K op A) :
  op u₁ u₂=u₁∨op u₁ u₂=u₂ ∨
   op u₁ u₂∈_f op A∪_8 op A∪_7 op A∪_Q op A ∪
    _R op A∪_ae op A:=by
 by_cases he1 : op u₁ u₂=u₁
 ·exact Or.inl he1
 by_cases he2 : op u₁ u₂=u₂
 ·exact Or.inr (Or.inl he2)
 refine Or.inr (Or.inr ?_)
 by_cases hA : op u₁ u₂∈A
 ·by_cases hWL : op u₁ u₂∈_R op A
  ·simp only[mem_union];tauto
  ·have : op u₁ u₂∈_ae op A:=_jN.mpr
    ⟨_jP.mpr ⟨hA,hWL⟩,u₁,h₁,u₂,h₂,rfl⟩
   simp only[mem_union];tauto
 ·by_cases hB0 : op u₁ u₂∈_f op A
  ·simp only[mem_union];tauto
  ·have hB1 : op u₁ u₂∈_C op A:=_jP.mpr ⟨_j3.mpr hA,hB0⟩
   by_cases hRC : op u₁ u₂∈_8 op A∪_7 op A
   ·rcases mem_union.mp hRC with h | h <;> (simp only[mem_union];tauto)
   ·have hBc : op u₁ u₂∈_K op A:=_jP.mpr ⟨hB1,hRC⟩
    have : op u₁ u₂∈_Q op A:=_jN.mpr
     ⟨hBc,u₁,h₁,u₂,h₂,Ne.symm he1,Ne.symm he2,rfl⟩
    simp only[mem_union];tauto
lemma _bV {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (_ha3 : 3≤A.card) {u:Fin N} (hu : u∈_J op A) :
  A.card/3≤(A.filter fun x=>op u x∈_f op A).card:=by
 rcases _jP.mp hu with⟨huBc,hunot⟩
 simp only[mem_union,not_or] at hunot;rcases hunot with⟨⟨⟨hnId,_⟩,hnLow⟩,_⟩
 have hlt1:(A.filter fun x=>op u x=x).card < A.card/3:=by
  by_contra hge;push Not at hge;exact hnId (_jN.mpr ⟨huBc,hge⟩)
 have hlt2:(A.filter fun x=>op u x∈_8 op A∪_R op A).card < A.card/3:=by
  by_contra hge;push Not at hge
  exact hnLow (_jN.mpr ⟨_jP.mpr ⟨huBc,hnId⟩,hge⟩)
 have _jd : A⊆(A.filter fun x=>op u x=x) ∪
   (A.filter fun x=>op u x∈_8 op A∪_R op A) ∪
   (A.filter fun x=>op u x∈_f op A):=by
  intro x hx;rcases _bm op A (_jQ huBc) hx with heq | _cO
  ·exact _jS _ (_jS _ (_jN.mpr ⟨hx,heq⟩))
  ·simp only[mem_union] at _cO ⊢
   rcases _cO with (h0 | hr1) | hwl
   ·right;exact _jN.mpr ⟨hx,h0⟩
   ·left;right;exact _jN.mpr ⟨hx,Or.inl hr1⟩
   ·left;right;exact _jN.mpr ⟨hx,Or.inr hwl⟩
 have hc:=(card_le_card _jd).trans
  ((_jU _ _).trans (_ku (_jU _ _) _))
 omega
lemma _bI {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (_eC : _m op A) (_h' : A.card=_o op) :
  (_C op A).card ≤
   (_8 op A).card+(_7 op A).card+(_aq op A).card+(_a5 op A).card +
   (_ah op A).card+(_a0 op A).card+(_Q op A).card+(_an op A).card +
   (_bj op A).card+(_R op A).card+(_ak op A).card+(_ae op A).card +
   (_bb op A).card+(_b8 op A).card:=by
 let Adrop:=_R op A∪_ak op A∪_ae op A∪_bb op A∪_b8 op A;let Akeep:=A\Adrop;let Badd:=_J op A\(_Q op A∪_an op A∪_bj op A)
 have hnew : _m op (Akeep∪Badd):=by
  intro x hx y hy hxy;have _dl:=_jX.mp hxy;rcases _jX.mp hx with hxA | hxB <;> rcases _jX.mp hy with hyA | hyB
  ·have h0 : op x y∈_f op A:=_jR.mpr
    ⟨(x,y),_jO.mpr ⟨(_jP.mp hxA).1,
     (_jP.mp hyA).1⟩,rfl⟩
   rcases _dl with h1 | h2
   ·exact _eC _ (_jP.mp hxA).1 _ (_jP.mp hyA).1
     (_jP.mp h1).1
   ·exact (_jP.mp (_jQ (_jQ
     (_jQ h2)))).2 h0
  ·have hx0 : x∈A:=(_jP.mp hxA).1
   have _ff : x∉Adrop:=(_jP.mp hxA).2;have _gd : y∈_J op A:=(_jP.mp hyB).1;have hyB1 : y∈_C op A:=_jQ (_jQ _gd);rcases _dl with h1 | h2
   ·rcases _jP.mp h1 with⟨hzA,hznot⟩
    by_cases heq : op x y=x
    ·have hxWR : x∉_ak op A :=
     fun h=>_ff (by simp only[Adrop,mem_union];tauto)
     have hSR : x∈_b8 op A:=_jN.mpr
      ⟨_jP.mpr ⟨hx0,hxWR⟩,y,(_ca op A).symm ▸ _gd,heq⟩
     exact _ff (by simp only[Adrop,mem_union];tauto)
    ·have hWR : op x y∈_ak op A:=_jN.mpr
      ⟨hzA,y,(_D op A).symm ▸ hyB1,x,hx0,fun h=>heq h.symm,rfl⟩
     exact hznot (_jS _ (_jS _
      (_jS _ (_jT _ hWR))))
   ·have _ie : op x y∈_K op A:=_jQ (_jQ h2)
    have hC1 : op x y∈_7 op A :=
     _jN.mpr ⟨(_D op A).symm ▸ _jQ _ie,
      y,(_D op A).symm ▸ hyB1,x,hx0,rfl⟩
    exact (_jP.mp _ie).2 (_jT _ hC1)
  ·have hy0 : y∈A:=(_jP.mp hyA).1
   have _gc : y∉Adrop:=(_jP.mp hyA).2;have _gf : x∈_J op A:=(_jP.mp hxB).1;have hxB1 : x∈_C op A:=_jQ (_jQ _gf);rcases _dl with h1 | h2
   ·rcases _jP.mp h1 with⟨hzA,hznot⟩
    by_cases heq : op x y=y
    ·have hyWL : y∉_R op A :=
     fun h=>_gc (by simp only[Adrop,mem_union];tauto)
     have hSL : y∈_bb op A:=_jN.mpr
      ⟨_jP.mpr ⟨hy0,hyWL⟩,x,_gf,heq⟩
     exact _gc (by simp only[Adrop,mem_union];tauto)
    ·have hWL : op x y∈_R op A :=
      _jN.mpr ⟨hzA,x,hxB1,y,hy0,fun h=>heq h.symm,rfl⟩
     exact hznot (by simp only[Adrop,mem_union];tauto)
   ·have _ie : op x y∈_K op A:=_jQ (_jQ h2)
    have hR1 : op x y∈_8 op A :=
     _jN.mpr ⟨_jQ _ie,x,hxB1,y,hy0,rfl⟩
    exact (_jP.mp _ie).2 (_jS _ hR1)
  ·have _gf : x∈_J op A:=(_jP.mp hxB).1
   have _gd : y∈_J op A:=(_jP.mp hyB).1;have hxBc : x∈_K op A:=_jQ _gf;have hyBc : y∈_K op A:=_jQ _gd;rcases _dl with h1 | h2
   ·rcases _jP.mp h1 with⟨hzA,hznot⟩
    by_cases hWL : op x y∈_R op A
    ·exact hznot (_jS _ (_jS _
      (_jS _ (_jS _ hWL))))
    ·have hW2 : op x y∈_ae op A:=_jN.mpr
      ⟨_jP.mpr ⟨hzA,hWL⟩,x,hxBc,y,hyBc,rfl⟩
     exact hznot (_jS _ (_jS _
      (_jT _ hW2)))
   ·rcases _jP.mp h2 with⟨hzBd,hznot⟩
    simp only[mem_union,not_or] at hznot;rcases hznot with⟨⟨hnP,hnS⟩,hnE⟩
    by_cases hyz : y=op x y
    ·have hnr : op x y∉_Q op A∪_an op A:=fun hu =>
      (_jX.mp hu).elim hnP hnS
     have hid : op x (op x y)=op x y:=congr_arg (op x) hyz.symm;exact hnE (_jN.mpr ⟨_jP.mpr ⟨hzBd,hnr⟩,x,_gf,hid⟩)
    ·by_cases hxz : x=op x y
     ·exact hnS (_jN.mpr ⟨_jP.mpr ⟨hzBd,hnP⟩,
       y,_gd,hyz,congr_arg (fun t=>op t y) hxz.symm⟩)
     ·exact hnP (_jN.mpr ⟨_jQ hzBd,
       x,hxBc,y,hyBc,hxz,hyz,rfl⟩)
 have _c9 : Disjoint Akeep Badd:=_ka.mpr fun z hzA hzB =>
  _j3.mp (_jP.mp (_jQ (_jQ
   (_jQ hzB)))).1 (_jQ hzA)
 have hle : Akeep.card+Badd.card ≤ A.card:=by
  rw[← card_union_of_disjoint _c9,_h'];exact _' hnew
 have hsA:=le_card_sdiff Adrop A
 have huA : Adrop.card≤(_R op A).card+(_ak op A).card+(_ae op A).card +
   (_bb op A).card+(_b8 op A).card:=by
  have h1:=_jU (_R op A∪_ak op A∪_ae op A∪_bb op A) (_b8 op A);have h2:=_jU (_R op A∪_ak op A∪_ae op A) (_bb op A);have h3:=_jU (_R op A∪_ak op A) (_ae op A);have h4:=_jU (_R op A) (_ak op A);dsimp only[Adrop];omega
 have hs1:=le_card_sdiff (_8 op A∪_7 op A) (_C op A);have hu1:=_jU (_8 op A) (_7 op A)
 have hs2:=le_card_sdiff
  (_aq op A∪_a5 op A∪_ah op A∪_a0 op A) (_K op A)
 have hu2:(_aq op A∪_a5 op A∪_ah op A∪_a0 op A).card ≤
   (_aq op A).card+(_a5 op A).card+(_ah op A).card+(_a0 op A).card:=by
  have a1:=_jU (_aq op A∪_a5 op A∪_ah op A) (_a0 op A);have a2:=_jU (_aq op A∪_a5 op A) (_ah op A);have a3:=_jU (_aq op A) (_a5 op A);omega
 have hs3:=le_card_sdiff (_Q op A∪_an op A∪_bj op A) (_J op A)
 have hu3:(_Q op A∪_an op A∪_bj op A).card ≤
   (_Q op A).card+(_an op A).card+(_bj op A).card:=by
  have a1:=_jU (_Q op A∪_an op A) (_bj op A);have a2:=_jU (_Q op A) (_an op A);omega
 change (_K op A).card ≥ _ at hs1
 change (_J op A).card ≥ _ at hs2
 change Badd.card ≥ _ at hs3
 change Akeep.card ≥ _ at hsA
 omega
lemma _bc {α β γ : Type*} [DecidableEq γ]
  (B:Finset β) (A:Finset α) (f : β → α → γ) (hB : B.Nonempty) :
  let c:=(B.image fun b (x : {x // x∈A})=>f b x.1).card
  ∃ S⊆A,S.card ≤ c-1∧c≤(B.image fun b (x : {x // x∈S})=>f b x.1).card ∧
   ∀ b₁∈B,∀ b₂∈B,(∀ x∈S,f b₁ x=f b₂ x) → ∀ x∈A,f b₁ x=f b₂ x:=by
 classical
 intro c;let cnt:Finset α → ℕ:=fun S=>(B.image fun b (x : {x // x∈S})=>f b x.1).card
 have _fW:∀ S⊆A,cnt S ≤ c:=fun S hSA=>by
  let proj:({x // x∈A} → γ)→({x // x∈S} → γ):=fun g x=>g ⟨x.1,hSA x.2⟩
  have : B.image (fun b (x : {x // x∈S})=>f b x.1) =
    (B.image fun b (x : {x // x∈A})=>f b x.1).image proj:=by
   rw[image_image];rfl
  dsimp only[cnt];rw[this];exact card_image_le
 have hstep:∀ (rem:ℕ) (S:Finset α),S⊆A → S.card+1 ≤ cnt S → c - cnt S ≤ rem →
   ∃ T⊆A,T.card ≤ c-1∧c ≤ cnt T ∧
    ∀ b₁∈B,∀ b₂∈B,(∀ x∈T,f b₁ x=f b₂ x) → ∀ x∈A,f b₁ x=f b₂ x:=by
  intro rem
  induction rem with
  | zero =>
   intro S hSA hSc _gT;by_cases hsep:∀ b₁∈B,∀ b₂∈B,(∀ x∈S,f b₁ x=f b₂ x) → ∀ x∈A,f b₁ x=f b₂ x
   ·have:=_fW S hSA;exact⟨S,hSA,by omega,by omega,hsep⟩
   ·push Not at hsep
    rcases hsep with⟨b₁,hb₁,b₂,hb₂,hag,x,hxA,hne⟩
    exfalso
    have hlt : cnt S < c:=by
     let proj:({u // u∈A} → γ)→({u // u∈S} → γ):=fun g u=>g ⟨u.1,hSA u.2⟩;set IA:=B.image fun b (u : {u // u∈A})=>f b u.1
     have _hz : B.image (fun b (u : {u // u∈S})=>f b u.1)=IA.image proj:=by
      rw[image_image];rfl
     dsimp only[cnt];rw[_hz];refine Nat.lt_of_not_ge fun hge=>?_
     have _gx:=injOn_of_card_image_eq (le_antisymm _jZ hge)
     have heq:=_gx (_jY _ hb₁) (_jY _ hb₂)
      (funext fun u=>hag u.1 u.2)
     exact hne (congr_fun heq ⟨x,hxA⟩)
    omega
  | succ rem ih =>
   intro S hSA hSc _gT;by_cases hsep:∀ b₁∈B,∀ b₂∈B,(∀ x∈S,f b₁ x=f b₂ x) → ∀ x∈A,f b₁ x=f b₂ x
   ·have hge : c ≤ cnt S:=by
     set IS:=B.image fun b (u : {u // u∈S})=>f b u.1
     have _iz:∀ g∈IS,∃ b∈B,(fun u : {u // u∈S}=>f b u.1)=g :=
      fun g hg=>_jR.mp hg
     let lift:({u // u∈S} → γ)→({u // u∈A} → γ):=fun g u =>
      if hg : g∈IS then f (_iz g hg).choose u.1 else f hB.choose u.1
     have hsub:(B.image fun b (u : {u // u∈A})=>f b u.1)⊆IS.image lift:=by
      intro h hh;rcases _jR.mp hh with⟨b,hb,rfl⟩
      have hg:(fun u : {u // u∈S}=>f b u.1)∈IS:=_jY _ hb;refine _jR.mpr ⟨_,hg,funext fun u=>?_⟩
      simp only[lift,dif_pos hg];have hsp:=(_iz _ hg).choose_spec;exact hsep _ hsp.1 b hb (fun s hs=>congr_fun hsp.2 ⟨s,hs⟩) u.1 u.2
     exact (card_le_card hsub).trans _jZ
    have hle:=_fW S hSA
    exact⟨S,hSA,by omega,hge,hsep⟩
   ·push Not at hsep
    rcases hsep with⟨b₁,hb₁,b₂,hb₂,hag,x,hxA,hne⟩
    have _ff : x∉S:=fun hxS=>hne (hag x hxS);let S':=insert x S;have hS'A : S'⊆A:=insert_subset hxA hSA
    have hlt : cnt S < cnt S':=by
     let proj:({u // u∈S'} → γ)→({u // u∈S} → γ):=fun g u =>
      g ⟨u.1,_j' u.2⟩
     set IS':=B.image fun b (u : {u // u∈S'})=>f b u.1
     have _hz : B.image (fun b (u : {u // u∈S})=>f b u.1)=IS'.image proj:=by
      rw[image_image];rfl
     dsimp only[cnt];rw[_hz];refine Nat.lt_of_not_ge fun hge=>?_
     have _gx:=injOn_of_card_image_eq (le_antisymm _jZ hge)
     have heq:=_gx (_jY _ hb₁) (_jY _ hb₂)
      (funext fun u=>hag u.1 u.2)
     exact hne (congr_fun heq ⟨x,_j9 x S⟩)
    refine ih S' hS'A (by rw[card_insert_of_notMem _ff];omega) (by omega)
 have h0 : cnt ∅=1:=by
  rcases hB with⟨b₀,hb₀⟩
  refine le_antisymm ?_ (_j2.mpr ⟨_,_jY _ hb₀⟩)
  have hsub:(B.image fun b (u : {u // u∈(∅:Finset α)})=>f b u.1) ⊆
    {fun u=>f b₀ u.1}:=fun g hg=>by
   rcases _jR.mp hg with⟨b,_,rfl⟩
   exact mem_singleton.mpr (funext fun u=>absurd u.2 (_j0 _))
  exact (card_le_card hsub).trans (by simp)
 exact hstep c ∅ (empty_subset A) (by simp[h0]) (by omega)
noncomputable def _ai {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)):ℕ :=
 let cL:=((_f op A).image fun b (x : {x // x∈A})=>op x.1 b).card;let cR:=((_f op A).image fun b (x : {x // x∈A})=>op b x.1).card
 max cL cR-1
lemma _ce {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  _ai (_z op) A=_ai op A:=by
 simp only[_ai,_am,_z,max_comm]
lemma _aP {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (hA : A.Nonempty) : _ai op A<(_f op A).card:=by
 rcases hA with⟨x₀,hx₀⟩
 have hB : 1≤(_f op A).card:=_j2.mpr
  ⟨op x₀ x₀,_jR.mpr ⟨(x₀,x₀),_jO.mpr ⟨hx₀,hx₀⟩,rfl⟩⟩
 have h1:((_f op A).image fun b (x : {x // x∈A})=>op x.1 b).card≤(_f op A).card :=
  _jZ
 have h2:((_f op A).image fun b (x : {x // x∈A})=>op b x.1).card≤(_f op A).card :=
  _jZ
 have _h' : max ((_f op A).image fun b (x : {x // x∈A})=>op x.1 b).card
   ((_f op A).image fun b (x : {x // x∈A})=>op b x.1).card≤(_f op A).card :=
  max_le h1 h2
 dsimp[_ai];omega
abbrev _g (N d:ℕ) :=
 Finset (Fin N)×Finset (Fin N) ×
 (Fin (d+1) → Fin N)×(Fin (d+1) → Fin N)×(Fin (d+1) → Fin N) ×
 (Fin (d+1) → Fin N)×(Fin (d+1) → Fin N)×(Fin (d+1) → Fin N)
def _w {N d:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N))
  (fr : _g N d):Prop :=
 let (SL,SR,yL,zL,bL,yR,zR,bR):=fr;let B₀:=_f op A
 SL⊆A∧SL.card ≤ d∧SR⊆A∧SR.card ≤ d ∧
 (∀ i,yL i∈A∧zL i∈A∧bL i=op (yL i) (zL i)∧bL i∈B₀) ∧
 (∀ i,yR i∈A∧zR i∈A∧bR i=op (yR i) (zR i)∧bR i∈B₀) ∧
 (∀ b∈B₀,∃ i,∀ s∈SL,op s b=op s (bL i)) ∧
 (∀ b₁∈B₀,∀ b₂∈B₀,(∀ s∈SL,op s b₁=op s b₂) → ∀ x∈A,op x b₁=op x b₂) ∧
 (∀ b∈B₀,∃ i,∀ s∈SR,op b s=op (bR i) s) ∧
 (∀ b₁∈B₀,∀ b₂∈B₀,(∀ s∈SR,op b₁ s=op b₂ s) → ∀ x∈A,op b₁ x=op b₂ x) ∧
 (d+1≤(B₀.image fun b (s : {s // s∈SL})=>op s.1 b).card ∨
  d+1≤(B₀.image fun b (s : {s // s∈SR})=>op b s.1).card)
lemma _aI {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N))
  (hA : A.Nonempty):∃ fr : _g N (_ai op A),_w op A fr:=by
 classical
 set B₀:=_f op A;set d:=_ai op A;rcases hA with⟨x₀,hx₀⟩
 have hB : B₀.Nonempty :=
  ⟨op x₀ x₀,_jR.mpr ⟨(x₀,x₀),_jO.mpr ⟨hx₀,hx₀⟩,rfl⟩⟩
 set cL:=(B₀.image fun b (x : {x // x∈A})=>op x.1 b).card;set cR:=(B₀.image fun b (x : {x // x∈A})=>op b x.1).card;have hcL_pos : 1 ≤ cL:=_j2.mpr ⟨_,_jY _ hB.choose_spec⟩;have hcR_pos : 1 ≤ cR:=_j2.mpr ⟨_,_jY _ hB.choose_spec⟩;have _ja : d+1=max cL cR:=by change max cL cR-1+1=max cL cR;omega
 obtain⟨SL,hSLA,hSLc,hSLimg,hSLsep⟩:=_bc B₀ A (fun b x=>op x b) hB;obtain⟨SR,hSRA,hSRc,hSRimg,hSRsep⟩:=_bc B₀ A (fun b x=>op b x) hB
 have hmk:∀ (f:Fin N → Fin N → Fin N) (S:Finset (Fin N)),
   (B₀.image fun b (s : {s // s∈S})=>f b s.1).card ≤ d+1 →
   ∃ y z bv:Fin (d+1) → Fin N,
    (∀ i,y i∈A∧z i∈A∧bv i=op (y i) (z i)∧bv i∈B₀) ∧
    (∀ b∈B₀,∃ i,∀ s∈S,f b s=f (bv i) s):=by
  intro f S hle;set IS:=B₀.image fun b (s : {s // s∈S})=>f b s.1;let il:=IS.toList;have hlen : il.length ≤ d+1:=by simpa[il] using hle
  have hrep:∀ g∈IS,∃ p:Fin N×Fin N,p.1∈A∧p.2∈A ∧
    (fun s : {s // s∈S}=>f (op p.1 p.2) s.1)=g:=fun g hg=>by
   rcases _jR.mp hg with⟨b,hb,rfl⟩
   rcases _jR.mp hb with⟨⟨u,v⟩,huv,rfl⟩
   rcases _jO.mp huv with⟨hu,hv⟩
   exact⟨(u,v),hu,hv,rfl⟩
  let pOf:Fin (d+1) → Fin N×Fin N:=fun i =>
   if hi : i.1 < il.length then
    (hrep il[i.1] (mem_toList.mp (List.getElem_mem hi))).choose
   else (x₀,x₀)
  refine⟨fun i=>(pOf i).1,fun i=>(pOf i).2,fun i=>op (pOf i).1 (pOf i).2,
   fun i=>?_,fun b hb=>?_⟩
  ·have h12:(pOf i).1∈A∧(pOf i).2∈A:=by
    dsimp[pOf];split_ifs with hi
    ·have hs:=(hrep il[i.1] (mem_toList.mp (List.getElem_mem hi))).choose_spec
     exact⟨hs.1,hs.2.1⟩
    ·exact⟨hx₀,hx₀⟩
   exact⟨h12.1,h12.2,rfl,
    _jR.mpr ⟨_,_jO.mpr ⟨h12.1,h12.2⟩,rfl⟩⟩
  ·have hg:(fun s : {s // s∈S}=>f b s.1)∈il :=
    mem_toList.mpr (_jY _ hb)
   obtain⟨idx,hidx,hget⟩:=List.getElem_of_mem hg
   refine⟨⟨idx,by omega⟩,fun s hs=>?_⟩
   dsimp[pOf];rw[dif_pos hidx];have hsp:=(hrep il[idx] (mem_toList.mp (List.getElem_mem hidx))).choose_spec;exact (congr_fun (hsp.2.2.trans hget) ⟨s,hs⟩).symm
 have hSL_le:(B₀.image fun b (s : {s // s∈SL})=>op s.1 b).card ≤ cL:=by
  let proj:({x // x∈A} → Fin N)→({s // s∈SL} → Fin N):=fun g s=>g ⟨s.1,hSLA s.2⟩
  have:(B₀.image fun b (s : {s // s∈SL})=>op s.1 b) =
    (B₀.image fun b (x : {x // x∈A})=>op x.1 b).image proj:=by
   rw[image_image];rfl
  rw[this];exact card_image_le
 have hSR_le:(B₀.image fun b (s : {s // s∈SR})=>op b s.1).card ≤ cR:=by
  let proj:({x // x∈A} → Fin N)→({s // s∈SR} → Fin N):=fun g s=>g ⟨s.1,hSRA s.2⟩
  have:(B₀.image fun b (s : {s // s∈SR})=>op b s.1) =
    (B₀.image fun b (x : {x // x∈A})=>op b x.1).image proj:=by
   rw[image_image];rfl
  rw[this];exact card_image_le
 have hcL_le : cL ≤ d+1:=by rw[_ja];exact le_max_left cL cR
 have hcR_le : cR ≤ d+1:=by rw[_ja];exact le_max_right cL cR
 obtain⟨yL,zL,bL,hbL,hcovL⟩:=hmk (fun b x=>op x b) SL (by omega)
 obtain⟨yR,zR,bR,hbR,hcovR⟩:=hmk (fun b x=>op b x) SR (by omega)
 refine⟨(SL,SR,yL,zL,bL,yR,zR,bR),hSLA,by omega,hSRA,by omega,
  hbL,hbR,hcovL,hSLsep,hcovR,hSRsep,?_⟩
 have hleL : cL≤(B₀.image fun b (s : {s // s∈SL})=>op s.1 b).card:=hSLimg;have hleR : cR≤(B₀.image fun b (s : {s // s∈SR})=>op b s.1).card:=hSRimg
 change d+1≤(B₀.image fun b (s : {s // s∈SL})=>op s.1 b).card ∨
  d+1≤(B₀.image fun b (s : {s // s∈SR})=>op b s.1).card
 rcases le_total cR cL with h | h
 ·left;have : max cL cR=cL:=max_eq_left h;omega
 ·right;have : max cL cR=cR:=max_eq_right h;omega
def _l {N d:ℕ} (fr : _g N d):Finset (Fin N) :=
 fr.1∪univ.image fr.2.2.2.2.2.2.1
def _h {N d:ℕ} (fr : _g N d):Finset (Fin N) :=
 univ.image fr.2.2.1∪fr.2.1
def _aH {N d:ℕ} (A:Finset (Fin N)) (fr : _g N d):Finset (Fin N×Fin N) :=
 (_l fr×ˢA)∪(A×ˢ_h fr)
def _G {N d:ℕ} (B₀:Finset (Fin N)) (fr : _g N d):Finset (Fin N×Fin N) :=
 ((fr.1∪univ.image fr.2.2.2.2.2.1)×ˢB₀) ∪
 (B₀×ˢ(univ.image fr.2.2.2.1∪fr.2.1))
lemma _aa {N d:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  {fr : _g N d} (h : _w op A fr):(_l fr).card≤2*d+1:=by
 have h1:=_jU fr.1 (univ.image fr.2.2.2.2.2.2.1)
 have h2:(univ.image fr.2.2.2.2.2.2.1).card ≤ d+1 :=
  card_image_le.trans (by rw[card_univ,Fintype.card_fin])
 have h3:=h.2.1;dsimp[_l];omega
lemma _ab {N d:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  {fr : _g N d} (h : _w op A fr):(_h fr).card≤2*d+1:=by
 have h1:=_jU (univ.image fr.2.2.1) fr.2.1
 have h2:(univ.image fr.2.2.1).card ≤ d+1 :=
  card_image_le.trans (by rw[card_univ,Fintype.card_fin])
 have h3 : fr.2.1.card ≤ d:=h.2.2.2.1;dsimp[_h];omega
lemma _aK {N d:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  {fr : _g N d} (h : _w op A fr) :
  (_G (_f op A) fr).card≤2*(_f op A).card*(2*d+1):=by
 set B₀:=_f op A
 have hu:=_jU
  ((fr.1∪univ.image fr.2.2.2.2.2.1)×ˢB₀)
  (B₀×ˢ(univ.image fr.2.2.2.1∪fr.2.1))
 rw[card_product,card_product] at hu
 have h1:(fr.1∪univ.image fr.2.2.2.2.2.1).card≤2*d+1:=by
  have:=_jU fr.1 (univ.image fr.2.2.2.2.2.1)
  have:(univ.image fr.2.2.2.2.2.1).card ≤ d+1 :=
   card_image_le.trans (by rw[card_univ,Fintype.card_fin])
  have:=h.2.1;omega
 have h2:(univ.image fr.2.2.2.1∪fr.2.1).card≤2*d+1:=by
  have:=_jU (univ.image fr.2.2.2.1) fr.2.1
  have:(univ.image fr.2.2.2.1).card ≤ d+1 :=
   card_image_le.trans (by rw[card_univ,Fintype.card_fin])
  have : fr.2.1.card ≤ d:=h.2.2.2.1;omega
 have hm1:=_kr B₀.card h1;have hm2:=_kq B₀.card h2;dsimp only[_G];linarith
lemma _I {N d:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}{A B₀:Finset (Fin N)}
  {fr : _g N d}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂)
  (hB₁ : _f op₁ A=B₀) (hB₂ : _f op₂ A=B₀)
  (hfr₁ : _w op₁ A fr) (hfr₂ : _w op₂ A fr)
  (_dx:∀ p∈_G B₀ fr,op₁ p.1 p.2=op₂ p.1 p.2)
  (_dN:∀ p∈_aH A fr,op₁ p.1 p.2=op₂ p.1 p.2) :
  (∀ x∈A,∀ b∈B₀,op₁ x b=op₂ x b) ∧
  (∀ b∈B₀,∀ x∈A,op₁ b x=op₂ b x) ∧
  (∀ y∈A,∀ z∈A,op₁ y z∈B₀.filter fun b =>
   (∀ s∈fr.1,op₂ s b=op₂ (op₂ s y) z) ∧
   (∀ s∈fr.2.1,op₂ b s=op₂ y (op₂ z s))) ∧
  (∀ y∈A,∀ z∈A,(B₀.filter fun b =>
   (∀ s∈fr.1,op₂ s b=op₂ (op₂ s y) z) ∧
   (∀ s∈fr.2.1,op₂ b s=op₂ y (op₂ z s))).card ≤ B₀.card - d):=by
 rcases fr with⟨SL,SR,yL,zL,bL,yR,zR,bR⟩
 rcases hfr₁ with⟨hSLA,_,hSRA,_,hbL₁,hbR₁,hcovL₁,hsepL₁,hcovR₁,hsepR₁,_⟩
 rcases hfr₂ with⟨_,_,_,_,hbL₂,hbR₂,_,hsepL₂,_,hsepR₂,hcard₂⟩
 have hAB:∀ x∈A,∀ b∈B₀,op₁ x b=op₂ x b:=by
  intro x hx b hb;obtain⟨i,hi⟩:=hcovL₁ b (hB₁.symm ▸ hb);have hbi : bL i∈B₀:=hB₁ ▸ (hbL₁ i).2.2.2
  have hi₂:∀ s∈SL,op₂ s b=op₂ s (bL i):=fun s hs=>by
   have h1:=_dx (s,b) (_jS _
    (_jO.mpr ⟨_jS _ hs,hb⟩))
   have h2:=_dx (s,bL i) (_jS _
    (_jO.mpr ⟨_jS _ hs,hbi⟩))
   rw[← h1,← h2,hi s hs]
  have hxy : op₁ x (yL i)=op₂ x (yL i):=_dN (x,yL i) (_jT _
   (_jO.mpr ⟨hx,_jS _ (_jY _
    (_jW i))⟩))
  have hxyB : op₂ x (yL i)∈B₀:=hB₂ ▸ _jR.mpr
   ⟨(x,yL i),_jO.mpr ⟨hx,(hbL₁ i).1⟩,rfl⟩
  calc
   op₁ x b=op₁ x (bL i):=hsepL₁ b (hB₁.symm ▸ hb) (bL i) (hbL₁ i).2.2.2 hi x hx
   _=op₁ (op₁ x (yL i)) (zL i):=by rw[(hbL₁ i).2.2.1,← ha₁]
   _=op₁ (op₂ x (yL i)) (zL i):=by rw[hxy]
   _=op₂ (op₂ x (yL i)) (zL i):=_dx (op₂ x (yL i),zL i) (_jT _
     (_jO.mpr ⟨hxyB,_jS _
      (_jY _ (_jW i))⟩))
   _=op₂ x (bL i):=by rw[ha₂,← (hbL₂ i).2.2.1]
   _=op₂ x b:=(hsepL₂ b (hB₂.symm ▸ hb) (bL i) (hbL₂ i).2.2.2 hi₂ x hx).symm
 have hBA:∀ b∈B₀,∀ x∈A,op₁ b x=op₂ b x:=by
  intro b hb x hx;obtain⟨i,hi⟩:=hcovR₁ b (hB₁.symm ▸ hb);have hbi : bR i∈B₀:=hB₁ ▸ (hbR₁ i).2.2.2
  have hi₂:∀ s∈SR,op₂ b s=op₂ (bR i) s:=fun s hs=>by
   have h1:=_dx (b,s) (_jT _
    (_jO.mpr ⟨hb,_jT _ hs⟩))
   have h2:=_dx (bR i,s) (_jT _
    (_jO.mpr ⟨hbi,_jT _ hs⟩))
   rw[← h1,← h2,hi s hs]
  have hzx : op₁ (zR i) x=op₂ (zR i) x:=_dN (zR i,x) (_jS _
   (_jO.mpr ⟨_jT _
    (_jY _ (_jW i)),hx⟩))
  have hzxB : op₂ (zR i) x∈B₀:=hB₂ ▸ _jR.mpr
   ⟨(zR i,x),_jO.mpr ⟨(hbR₁ i).2.1,hx⟩,rfl⟩
  calc
   op₁ b x=op₁ (bR i) x:=hsepR₁ b (hB₁.symm ▸ hb) (bR i) (hbR₁ i).2.2.2 hi x hx
   _=op₁ (yR i) (op₁ (zR i) x):=by rw[(hbR₁ i).2.2.1,ha₁]
   _=op₁ (yR i) (op₂ (zR i) x):=by rw[hzx]
   _=op₂ (yR i) (op₂ (zR i) x):=_dx (yR i,op₂ (zR i) x) (_jS _
     (_jO.mpr ⟨_jT _
      (_jY _ (_jW i)),hzxB⟩))
   _=op₂ (bR i) x:=by rw[← ha₂,← (hbR₂ i).2.2.1]
   _=op₂ b x:=(hsepR₂ b (hB₂.symm ▸ hb) (bR i) (hbR₂ i).2.2.2 hi₂ x hx).symm
 refine⟨hAB,hBA,fun y hy z hz=>?_,fun y _ z _=>?_⟩
 ·have hyzB : op₁ y z∈B₀:=hB₁ ▸ _jR.mpr
   ⟨(y,z),_jO.mpr ⟨hy,hz⟩,rfl⟩
  refine _jN.mpr ⟨hyzB,fun s hs=>?_,fun s hs=>?_⟩
  ·have hsy : op₁ s y=op₂ s y:=_dN (s,y) (_jS _
    (_jO.mpr ⟨_jS _ hs,hy⟩))
   have hsyB : op₂ s y∈B₀:=hB₂ ▸ _jR.mpr
    ⟨(s,y),_jO.mpr ⟨hSLA hs,hy⟩,rfl⟩
   rw[← hAB s (hSLA hs) (op₁ y z) hyzB,← ha₁,hsy,hBA _ hsyB z hz]
  ·have hzs : op₁ z s=op₂ z s:=_dN (z,s) (_jT _
    (_jO.mpr ⟨hz,_jT _ hs⟩))
   have hzsB : op₂ z s∈B₀:=hB₂ ▸ _jR.mpr
    ⟨(z,s),_jO.mpr ⟨hz,hSRA hs⟩,rfl⟩
   rw[← hBA (op₁ y z) hyzB s (hSRA hs),ha₁,hzs,hAB y hy _ hzsB]
 ·rw[hB₂] at hcard₂
  rcases hcard₂ with hcL | hcR
  ·refine (card_le_card (t:=B₀.filter fun b =>
     (fun s : {s // s∈SL}=>op₂ s.1 b)=fun s=>op₂ (op₂ s.1 y) z) fun b hb=>?_).trans
    (_ap B₀ _ d hcL _)
   rcases _jN.mp hb with⟨hbB,h1,_⟩
   exact _jN.mpr ⟨hbB,funext fun s=>h1 s.1 s.2⟩
  ·refine (card_le_card (t:=B₀.filter fun b =>
     (fun s : {s // s∈SR}=>op₂ b s.1)=fun s=>op₂ y (op₂ z s.1)) fun b hb=>?_).trans
    (_ap B₀ _ d hcR _)
   rcases _jN.mp hb with⟨hbB,_,h2⟩
   exact _jN.mpr ⟨hbB,funext fun s=>h2 s.1 s.2⟩
lemma _aG {N:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}
  {A B₀ R₁ C₁:Finset (Fin N)}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂)
  (hB₁ : _f op₁ A=B₀) (hB₂ : _f op₂ A=B₀)
  (_dk:∀ u∈Aᶜ\B₀,∀ b∈B₀,op₁ u b=op₂ u b)
  (_ed:∀ b∈B₀,∀ u∈Aᶜ\B₀,op₁ b u=op₂ b u)
  (_dR:∀ u∈Aᶜ\B₀,∀ v∈Aᶜ\B₀,op₁ u v=op₂ u v)
  (_fs:∀ u∈(Aᶜ\B₀)\R₁,∀ x∈A,op₁ u x=op₂ u x)
  (hAB1:∀ x∈A,∀ u∈(Aᶜ\B₀)\C₁,op₁ x u=op₂ x u)
  (hwR1:∀ v∈R₁,∃ u∈Aᶜ\B₀,∃ x∈A,op₁ u x=v∧op₂ u x=v)
  (hwC1:∀ v∈C₁,∃ u∈Aᶜ\B₀,∃ x∈A,op₁ x u=v∧op₂ x u=v)
  (_ft:∀ x∈A,∀ b∈B₀,op₁ x b=op₂ x b)
  (_fa:∀ b∈B₀,∀ x∈A,op₁ b x=op₂ b x)
  (hAA:∀ x∈A,∀ y∈A,op₁ x y=op₂ x y) : op₁=op₂:=by
 have _gL:∀ u∈Aᶜ\B₀,∀ z∈A,op₁ u z=op₂ u z:=fun u hu z hz=>by
  by_cases hR : u∈R₁
  ·obtain⟨w,hw,x,hx,h1,h2⟩:=hwR1 u hR
   have hxz : op₁ x z=op₂ x z:=hAA x hx z hz
   have hxzB : op₂ x z∈B₀:=hB₂ ▸ _jR.mpr
    ⟨(x,z),_jO.mpr ⟨hx,hz⟩,rfl⟩
   calc
    op₁ u z=op₁ (op₁ w x) z:=by rw[h1]
    _=op₁ w (op₁ x z):=ha₁ w x z
    _=op₂ w (op₂ x z):=by rw[hxz,_dk w hw _ hxzB]
    _=op₂ u z:=by rw[← ha₂,h2]
  ·exact _fs u (_jP.mpr ⟨hu,hR⟩) z hz
 have _fc:∀ z∈A,∀ u∈Aᶜ\B₀,op₁ z u=op₂ z u:=fun z hz u hu=>by
  by_cases hC : u∈C₁
  ·obtain⟨w,hw,x,hx,h1,h2⟩:=hwC1 u hC
   have hzx : op₁ z x=op₂ z x:=hAA z hz x hx
   have hzxB : op₂ z x∈B₀:=hB₂ ▸ _jR.mpr
    ⟨(z,x),_jO.mpr ⟨hz,hx⟩,rfl⟩
   calc
    op₁ z u=op₁ z (op₁ x w):=by rw[h1]
    _=op₁ (op₁ z x) w:=(ha₁ z x w).symm
    _=op₂ (op₂ z x) w:=by rw[hzx,_ed _ hzxB w hw]
    _=op₂ z u:=by rw[ha₂,h2]
  ·exact hAB1 z hz u (_jP.mpr ⟨hu,hC⟩)
 have _h7:∀ b₁∈B₀,∀ b₂∈B₀,op₁ b₁ b₂=op₂ b₁ b₂:=fun b₁ hb₁ b₂ hb₂=>by
  rcases _jR.mp (hB₁.symm ▸ hb₁) with⟨⟨x,y⟩,hxy,rfl⟩
  rcases _jO.mp hxy with⟨hx,hy⟩
  have _ig : op₁ x y=op₂ x y:=hAA x hx y hy;have hyb : op₁ y b₂=op₂ y b₂:=_ft y hy b₂ hb₂
  have _jG:∀ w:Fin N,op₁ x w=op₂ x w:=fun w=>by
   by_cases hwA : w∈A
   ·exact hAA x hx w hwA
   ·by_cases hwB : w∈B₀
    ·exact _ft x hx w hwB
    ·exact _fc x hx w (_jP.mpr ⟨_j3.mpr hwA,hwB⟩)
  calc
   op₁ (op₁ x y) b₂=op₁ x (op₁ y b₂):=ha₁ x y b₂
   _=op₂ x (op₂ y b₂):=by rw[hyb,_jG]
   _=op₂ (op₁ x y) b₂:=by rw[← ha₂,← _ig]
 funext u v
 by_cases huA : u∈A <;> by_cases hvA : v∈A
 ·exact hAA u huA v hvA
 ·by_cases hvB : v∈B₀
  ·exact _ft u huA v hvB
  ·exact _fc u huA v (_jP.mpr ⟨_j3.mpr hvA,hvB⟩)
 ·by_cases huB : u∈B₀
  ·exact _fa u huB v hvA
  ·exact _gL u (_jP.mpr ⟨_j3.mpr huA,huB⟩) v hvA
 ·by_cases huB : u∈B₀ <;> by_cases hvB : v∈B₀
  ·exact _h7 u huB v hvB
  ·exact _ed u huB v (_jP.mpr ⟨_j3.mpr hvA,hvB⟩)
  ·exact _dk u (_jP.mpr ⟨_j3.mpr huA,huB⟩) v hvB
  ·exact _dR u (_jP.mpr ⟨_j3.mpr huA,huB⟩)
    v (_jP.mpr ⟨_j3.mpr hvA,hvB⟩)
def _ag {N:ℕ} (op:Fin N → Fin N → Fin N) (p:Fin N×Fin N) : Option (Fin N) :=
 if op p.1 p.2=p.2 then none else some (op p.1 p.2)
def _b2 {N:ℕ} (op:Fin N → Fin N → Fin N) (p:Fin N×Fin N) : Option (Fin N) :=
 if op p.1 p.2=p.1 then none else some (op p.1 p.2)
def _b3 {N:ℕ} (op:Fin N → Fin N → Fin N) (p:Fin N×Fin N):Fin N ⊕ Bool :=
 if op p.1 p.2=p.1 then Sum.inr true
 else if op p.1 p.2=p.2 then Sum.inr false
 else Sum.inl (op p.1 p.2)
lemma _L {N:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}{p:Fin N×Fin N}
  (h : _ag op₁ p=_ag op₂ p) : op₁ p.1 p.2=op₂ p.1 p.2:=by
 dsimp only[_ag] at h
 by_cases h1 : op₁ p.1 p.2=p.2 <;> by_cases h2 : op₂ p.1 p.2=p.2 <;>
  simp only[h1,h2,↓reduceIte,reduceCtorEq,Option.some.injEq] at h
 ·exact h1.trans h2.symm
 ·exact h
lemma _cq {N:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}{p:Fin N×Fin N}
  (h : _b2 op₁ p=_b2 op₂ p) : op₁ p.1 p.2=op₂ p.1 p.2:=by
 dsimp only[_b2] at h
 by_cases h1 : op₁ p.1 p.2=p.1 <;> by_cases h2 : op₂ p.1 p.2=p.1 <;>
  simp only[h1,h2,↓reduceIte,reduceCtorEq,Option.some.injEq] at h
 ·exact h1.trans h2.symm
 ·exact h
lemma _cr {N:ℕ}{op₁ op₂:Fin N → Fin N → Fin N}{p:Fin N×Fin N}
  (h : _b3 op₁ p=_b3 op₂ p) : op₁ p.1 p.2=op₂ p.1 p.2:=by
 dsimp[_b3] at h
 split_ifs at h with h1 h2 h3 h4 h2 h3 <;> try (cases h;done)
 ·exact h1.trans h2.symm
 ·exact h4.trans h3.symm
 ·exact Sum.inl.inj h
structure SmallParams where
 m₁:ℕ
 q:ℕ
 r₁:ℕ
 c₁:ℕ
 r₂p:ℕ
 wL:ℕ
 wR:ℕ
 w₂:ℕ
 d:ℕ
 deriving DecidableEq
def SmallParams.g (P : SmallParams):ℕ:=P.r₁+P.c₁+P.r₂p+P.wL+P.wR+P.w₂
noncomputable def _j {N:ℕ} (op:Fin N → Fin N → Fin N) (A:Finset (Fin N)) :
  SmallParams :=
 ⟨(_f op A).card,(_C op A).card,(_8 op A).card,(_7 op A).card,
  (_Q op A).card,(_R op A).card,(_ak op A).card,(_ae op A).card,_ai op A⟩
structure IsCommonFiber {N:ℕ} (P : SmallParams) (F:Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d):Prop where
 cards : B₀.card=P.m₁∧(Aᶜ\B₀).card=P.q∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
  R₂p.card=P.r₂p∧WL.card=P.wL∧WR.card=P.wR∧W₂.card=P.w₂ ∧
  A.card=N - P.m₁ - P.q
 subs : R₁⊆Aᶜ\B₀∧C₁⊆Aᶜ\B₀∧R₂p⊆(Aᶜ\B₀)\(R₁∪C₁) ∧
  WL⊆A∧WR⊆A∧W₂⊆A\WL
 mem:∀ op∈F,Assoc op∧_m op A∧_f op A=B₀ ∧
  _8 op A=R₁∧_7 op A=C₁∧_Q op A=R₂p ∧
  _R op A=WL∧_ak op A=WR∧_ae op A=W₂∧_w op A fr
 agree:∀ a∈F,∀ b∈F,
  (∀ u∈Aᶜ\B₀,∀ v∈B₀,a u v=b u v) ∧
  (∀ v∈B₀,∀ u∈Aᶜ\B₀,a v u=b v u) ∧
  (∀ u∈Aᶜ\B₀,∀ v∈Aᶜ\B₀,a u v=b u v) ∧
  (∀ x∈A,∀ u∈(Aᶜ\B₀)\C₁,a x u=b x u) ∧
  (∀ p∈_G B₀ fr,a p.1 p.2=b p.1 p.2)
 uniq:∀ a∈F,∀ b∈F,
  (∀ u∈(Aᶜ\B₀)\R₁,∀ x∈A,a u x=b u x) →
  (∀ p∈_aH A fr,a p.1 p.2=b p.1 p.2) →
  (∀ x∈A,∀ y∈A,a x y=b x y) → a=b
def _aF (N:ℕ) (P : SmallParams):ℕ :=
 let a:=N - P.m₁ - P.q
 2^(10*N) *
 N^(2*(P.r₁+P.c₁)+6*(P.d+1)+2*P.q*P.m₁ +
    2*P.q*(P.r₁+P.c₁)+2*P.m₁*(2*P.d+1)) *
 (P.m₁+P.g+2)^(P.q^2) *
 (P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*a)
lemma _bW (N d:ℕ) :
  Fintype.card (Finset (Fin N)×Finset (Fin N)×Finset (Fin N)×Finset (Fin N) ×
   Finset (Fin N)×Finset (Fin N)×Finset (Fin N)×Finset (Fin N)×_g N d) =
   2^(10*N)*N^(6*(d+1)):=by
 have hcf : Fintype.card (_g N d)=2^(2*N)*N^(6*(d+1)):=by
  simp only[_g,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,
   Fintype.card_fun]
  rw[show 2*N=N+N by ring,
   show 6*(d+1)=(d+1)+((d+1)+((d+1) +
    ((d+1)+((d+1)+(d+1))))) by ring]
  simp only[pow_add,mul_assoc]
 simp only[Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,hcf];rw[show 10*N=N+(N+(N+(N+(N+(N+(N+(N+2*N))))))) by ring]
 simp only[pow_add,mul_assoc]
lemma _cj {N d:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (B₀ B₁ R₁ C₁:Finset (Fin N)) (fr : _g N d)
  (hvf : _w op A fr) (hB : _f op A=B₀) :
  (((B₁×ˢB₀)∪(B₀×ˢB₁) ∪
   ((B₁×ˢB₁)\((B₁\(R₁∪C₁))×ˢ(B₁\(R₁∪C₁))))∪_G B₀ fr).card) ≤
   2*B₁.card*B₀.card+2*B₁.card*(R₁.card+C₁.card) +
    2*B₀.card*(2*d+1):=by
 classical
 have u1:=_jU
  ((B₁×ˢB₀)∪(B₀×ˢB₁)∪((B₁×ˢB₁)\((B₁\(R₁∪C₁))×ˢ(B₁\(R₁∪C₁)))))
  (_G B₀ fr)
 have u2:=_jU ((B₁×ˢB₀)∪(B₀×ˢB₁))
  ((B₁×ˢB₁)\((B₁\(R₁∪C₁))×ˢ(B₁\(R₁∪C₁))))
 have u3:=_jU (B₁×ˢB₀) (B₀×ˢB₁)
 have hsub:(B₁×ˢB₁)\((B₁\(R₁∪C₁))×ˢ(B₁\(R₁∪C₁))) ⊆
   ((R₁∪C₁)×ˢB₁)∪(B₁×ˢ(R₁∪C₁)):=fun p hp=>by
  rcases _jP.mp hp with⟨hp1,hp2⟩
  rcases _jO.mp hp1 with⟨h1,h2⟩
  by_cases hr : p.1∈R₁∪C₁
  ·exact _jS _ (_jO.mpr ⟨hr,h2⟩)
  ·have hc : p.2∈R₁∪C₁:=by
    by_contra h
    exact hp2 (_jO.mpr
     ⟨_jP.mpr ⟨h1,hr⟩,_jP.mpr ⟨h2,h⟩⟩)
   exact _jT _ (_jO.mpr ⟨h1,hc⟩)
 have hd:=(card_le_card hsub).trans (_jU _ _);have hrc:=_jU R₁ C₁
 have hfs:(_G B₀ fr).card≤2*B₀.card*(2*d+1):=by
  rw[← hB];exact _aK hvf
 rw[card_product,card_product] at u3 hd;have hm1:=_kr B₁.card hrc;have hm2:=_kq B₁.card hrc;have e1 : B₀.card*B₁.card=B₁.card*B₀.card:=mul_comm _ _;have e2:(R₁.card+C₁.card)*B₁.card=B₁.card*(R₁.card+C₁.card):=mul_comm _ _;have e3 : 2*B₁.card*B₀.card=B₁.card*B₀.card+B₁.card*B₀.card:=by ring
 have e4 : 2*B₁.card*(R₁.card+C₁.card) =
   B₁.card*(R₁.card+C₁.card)+B₁.card*(R₁.card+C₁.card):=by ring
 omega
lemma _bY {N:ℕ} (P : SmallParams) (B₀ R₁ C₁ R₂p WL W₂:Finset (Fin N))
  (hc : B₀.card=P.m₁∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
   R₂p.card=P.r₂p∧WL.card=P.wL∧W₂.card=P.w₂) :
  (({Sum.inr true,Sum.inr false}:Finset (Fin N ⊕ Bool)) ∪
   (B₀∪R₁∪C₁∪R₂p∪WL∪W₂).image Sum.inl).card ≤ P.m₁+P.g+2:=by
 classical
 have c0:=_jU ({Sum.inr true,Sum.inr false}:Finset (Fin N ⊕ Bool))
  ((B₀∪R₁∪C₁∪R₂p∪WL∪W₂).image Sum.inl)
 have c1:({Sum.inr true,Sum.inr false}:Finset (Fin N ⊕ Bool)).card≤2 :=
  (card_insert_le _ _).trans (by simp)
 have c2:=_jZ (f:=(Sum.inl:Fin N → Fin N ⊕ Bool))
  (s:=B₀∪R₁∪C₁∪R₂p∪WL∪W₂)
 have u1:=_jU (B₀∪R₁∪C₁∪R₂p∪WL) W₂;have u2:=_jU (B₀∪R₁∪C₁∪R₂p) WL;have u3:=_jU (B₀∪R₁∪C₁) R₂p;have u4:=_jU (B₀∪R₁) C₁;have u5:=_jU B₀ R₁;dsimp only[SmallParams.g];omega
lemma _bL {N:ℕ}{op:Fin N → Fin N → Fin N}
  {A B₀ R₁ C₁ R₂p WL W₂:Finset (Fin N)}{p:Fin N×Fin N}
  (hB : _f op A=B₀) (hr1 : _8 op A=R₁) (hc1 : _7 op A=C₁)
  (hr2 : _Q op A=R₂p) (hwl : _R op A=WL) (hw2 : _ae op A=W₂)
  (hp : p∈((Aᶜ\B₀)\(R₁∪C₁))×ˢ((Aᶜ\B₀)\(R₁∪C₁))) :
  _b3 op p∈({Sum.inr true,Sum.inr false}:Finset (Fin N ⊕ Bool)) ∪
   (B₀∪R₁∪C₁∪R₂p∪WL∪W₂).image Sum.inl:=by
 classical
 rcases _jO.mp hp with⟨h1,h2⟩
 have hbc : _K op A=(Aᶜ\B₀)\(R₁∪C₁):=by simp[_K,_C,hB,hr1,hc1]
 have hm:=_b6 op A (hbc.symm ▸ h1) (hbc.symm ▸ h2);rw[hB,hr1,hc1,hr2,hwl,hw2] at hm;dsimp[_b3]
 split_ifs with e1 e2
 ·simp
 ·simp
 ·rcases hm with h | h | h
  ·exact absurd h e1
  ·exact absurd h e2
  ·exact _jT _ (_jY _ h)
lemma _bK {N:ℕ}{op:Fin N → Fin N → Fin N}
  {A B₀ C₁ WR:Finset (Fin N)}{p:Fin N×Fin N}
  (hB : _f op A=B₀) (hc1 : _7 op A=C₁) (hwr : _ak op A=WR)
  (hp : p∈A×ˢ((Aᶜ\B₀)\C₁)) :
  _b2 op p∈insert none ((B₀∪C₁∪WR).image some):=by
 classical
 rcases _jO.mp hp with⟨hx,hu⟩
 have hu' : p.2∈_C (_z op) A:=by
  rw[_D,_C,hB];exact (Finset.mem_sdiff.mp hu).1
 have hm:=_bm (_z op) A hu' hx
 change op p.1 p.2=p.1∨op p.1 p.2∈_f (_z op) A∪_7 op A∪_ak op A at hm
 rw[_am,hB,hc1,hwr] at hm;dsimp[_b2];split_ifs with e
 ·exact _j9 _ _
 ·rcases hm with h | h
  ·exact absurd h e
  ·exact _j' (_jY _ h)
lemma _bA {N:ℕ} (hN : 1≤N) {α : Type*} (S₁:Finset α)
  {R₁ C₁:Finset (Fin N)}{Iraw:Finset (Fin N×Fin N)}{r₁ c₁ b:ℕ}
  (hr₁ : R₁.card=r₁) (hc₁ : C₁.card=c₁) (hI : Iraw.card ≤ b)
  (rawKey : α→({v // v∈R₁} → Fin N×Fin N)×({v // v∈C₁} → Fin N×Fin N) ×
   ({p // p∈Iraw} → Fin N)) :
  (S₁.image rawKey).card ≤ N^(2*(r₁+c₁)+b):=by
 classical
 refine (card_le_univ _).trans ?_
 simp only[Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hr₁,hc₁]
 have heq:(N*N)^r₁*((N*N)^c₁*N^Iraw.card)=N^(2*(r₁+c₁)+Iraw.card):=by
  simp only[pow_add,pow_mul,sq];ring
 rw[heq];exact Nat.pow_le_pow_right hN (Nat.add_le_add_left hI _)
lemma _bX {N:ℕ} (B₀ C₁ WR:Finset (Fin N)) {m₁ c₁ wR:ℕ}
  (hm : B₀.card=m₁) (hc : C₁.card=c₁) (hw : WR.card=wR) :
  (insert none ((B₀∪C₁∪WR).image some):Finset (Option (Fin N))).card ≤
   m₁+c₁+wR+1:=by
 classical
 refine (_j7 _ _).trans ?_
 have c1:=_jZ (f:=(some:Fin N → Option (Fin N))) (s:=B₀∪C₁∪WR);have u1:=_jU (B₀∪C₁) WR;have u2:=_jU B₀ C₁;omega
lemma _ba {N d:ℕ}{x y:Fin N → Fin N → Fin N}
  {A B₀ R₁ C₁:Finset (Fin N)}{fr : _g N d}
  (hax : Assoc x) (hay : Assoc y)
  (hbx : _f x A=B₀) (hby : _f y A=B₀)
  (hfx : _w x A fr) (hfy : _w y A fr)
  (h1:∀ u∈Aᶜ\B₀,∀ v∈B₀,x u v=y u v)
  (h2:∀ v∈B₀,∀ u∈Aᶜ\B₀,x v u=y v u)
  (h3:∀ u∈Aᶜ\B₀,∀ v∈Aᶜ\B₀,x u v=y u v)
  (_fs:∀ u∈(Aᶜ\B₀)\R₁,∀ z∈A,x u z=y u z)
  (h4:∀ z∈A,∀ u∈(Aᶜ\B₀)\C₁,x z u=y z u)
  (h5:∀ p∈_G B₀ fr,x p.1 p.2=y p.1 p.2)
  (_dN:∀ p∈_aH A fr,x p.1 p.2=y p.1 p.2)
  (hAA:∀ u∈A,∀ v∈A,x u v=y u v)
  (hwR:∀ v∈R₁,∃ u∈Aᶜ\B₀,∃ a∈A,x u a=v∧y u a=v)
  (hwC:∀ v∈C₁,∃ u∈Aᶜ\B₀,∃ a∈A,x a u=v∧y a u=v) :
  x=y:=by
 obtain⟨_ft,_fa,_,_⟩:=_I hax hay hbx hby hfx hfy h5 _dN;exact _aG hax hay hbx hby h1 h2 h3 _fs h4 hwR hwC _ft _fa hAA
lemma _aN {N:ℕ} (P : SmallParams)
  (S₂ F:Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d)
  (hF2:∀ op∈F,op∈S₂)
  (_cs : B₀.card=P.m₁∧(Aᶜ\B₀).card=P.q∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
   R₂p.card=P.r₂p∧WL.card=P.wL∧WR.card=P.wR∧W₂.card=P.w₂ ∧
   A.card=N - P.m₁ - P.q)
  (_dT : R₁⊆Aᶜ\B₀∧C₁⊆Aᶜ\B₀∧R₂p⊆(Aᶜ\B₀)\(R₁∪C₁) ∧
   WL⊆A∧WR⊆A∧W₂⊆A\WL)
  (_cO:∀ op∈S₂,Assoc op∧_m op A∧_f op A=B₀ ∧
   _8 op A=R₁∧_7 op A=C₁∧_Q op A=R₂p ∧
   _R op A=WL∧_ak op A=WR∧_ae op A=W₂∧_w op A fr)
  (_hh:∀ x∈S₂,∀ y∈S₂,∀ p ∈
   ((Aᶜ\B₀)×ˢB₀)∪(B₀×ˢ(Aᶜ\B₀)) ∪
   (((Aᶜ\B₀)×ˢ(Aᶜ\B₀))\(((Aᶜ\B₀)\(R₁∪C₁))×ˢ((Aᶜ\B₀)\(R₁∪C₁)))) ∪
   _G B₀ fr,x p.1 p.2=y p.1 p.2)
  (_eT:∀ x∈S₂,∀ y∈S₂,∀ v∈R₁,
   ∃ u∈Aᶜ\B₀,∃ z∈A,x u z=v∧y u z=v)
  (_eU:∀ x∈S₂,∀ y∈S₂,∀ v∈C₁,
   ∃ u∈Aᶜ\B₀,∃ z∈A,x z u=v∧y z u=v)
  (_hG:∀ x∈F,∀ y∈F,∀ p∈((Aᶜ\B₀)\(R₁∪C₁))×ˢ((Aᶜ\B₀)\(R₁∪C₁)),
   _b3 x p=_b3 y p)
  (_hF:∀ x∈F,∀ y∈F,∀ p∈A×ˢ((Aᶜ\B₀)\C₁),_b2 x p=_b2 y p) :
  IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr:=by
 have _dC:∀ x∈F,∀ y∈F,
   (∀ u∈Aᶜ\B₀,∀ v∈B₀,x u v=y u v) ∧
   (∀ v∈B₀,∀ u∈Aᶜ\B₀,x v u=y v u) ∧
   (∀ u∈Aᶜ\B₀,∀ v∈Aᶜ\B₀,x u v=y u v) ∧
   (∀ z∈A,∀ u∈(Aᶜ\B₀)\C₁,x z u=y z u) ∧
   (∀ p∈_G B₀ fr,x p.1 p.2=y p.1 p.2):=fun x hx y hy=>by
  have hraw:=_hh x (hF2 x hx) y (hF2 y hy)
  refine⟨fun u hu v hv=>hraw (u,v) (_jS _
    (_jS _ (_jS _ (_jO.mpr ⟨hu,hv⟩)))),
   fun v hv u hu=>hraw (v,u) (_jS _
    (_jS _ (_jT _ (_jO.mpr ⟨hv,hu⟩)))),
   fun u hu v hv=>?_,
   fun z hz u hu=>_cq (_hF x hx y hy (z,u) (_jO.mpr ⟨hz,hu⟩)),
   fun p hp=>hraw p (_jT _ hp)⟩
  by_cases hbc:(u,v)∈((Aᶜ\B₀)\(R₁∪C₁))×ˢ((Aᶜ\B₀)\(R₁∪C₁))
  ·exact _cr (_hG x hx y hy (u,v) hbc)
  ·exact hraw (u,v) (_jS _ (_jT _
    (_jP.mpr ⟨_jO.mpr ⟨hu,hv⟩,hbc⟩)))
 refine⟨_cs,_dT,fun op h=>_cO op (hF2 op h),_dC,
  fun x hx y hy _fs _dN hAA=>?_⟩
 have hsx:=_cO x (hF2 x hx);have hsy:=_cO y (hF2 y hy);obtain⟨h1,h2,h3,h4,h5⟩:=_dC x hx y hy
 exact _ba hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
  hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2 h1 h2 h3 _fs h4 h5 _dN hAA
  (_eT x (hF2 x hx) y (hF2 y hy)) (_eU x (hF2 x hx) y (hF2 y hy))
lemma _bB {N:ℕ} (P : SmallParams)
  (S₃:Finset (Fin N → Fin N → Fin N))
  (A B₀ C₁ WR:Finset (Fin N)) (M:ℕ)
  (_cs : B₀.card=P.m₁∧(Aᶜ\B₀).card=P.q∧C₁.card=P.c₁ ∧
   WR.card=P.wR∧A.card=N - P.m₁ - P.q)
  (hC1 : C₁⊆Aᶜ\B₀)
  (hmemR:∀ op∈S₃,_f op A=B₀∧_7 op A=C₁∧_ak op A=WR)
  (hfin:∀ F:Finset (Fin N → Fin N → Fin N),(∀ op∈F,op∈S₃) →
   (∀ x∈F,∀ y∈F,∀ p∈A×ˢ((Aᶜ\B₀)\C₁),_b2 x p=_b2 y p) →
   F.card ≤ M) :
  S₃.card≤(P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*(N - P.m₁ - P.q))*M:=by
 let PalR:Finset (Option (Fin N)):=insert none ((B₀∪C₁∪WR).image some)
 have _eP : PalR.card ≤ P.m₁+P.c₁+P.wR+1 :=
  _bX B₀ C₁ WR _cs.1 _cs.2.2.1 _cs.2.2.2.1
 have hdom:(A×ˢ((Aᶜ\B₀)\C₁)).card=(P.q - P.c₁)*(N - P.m₁ - P.q):=by
  rw[card_product,card_sdiff_of_subset hC1,
   _cs.2.1,_cs.2.2.1,_cs.2.2.2.2,mul_comm]
 rw[← hdom]
 exact _c S₃ (A×ˢ((Aᶜ\B₀)\C₁)) _b2 (fun _=>PalR)
  (P.m₁+P.c₁+P.wR+1) M
  (fun op hop p hp=>by
   obtain⟨h1,h2,h3⟩:=hmemR op hop;exact _bK h1 h2 h3 hp)
  (fun _ _=>_eP) fun op₃ _=>by
   rw[filter_congr_decidable]
   exact hfin _ (fun _ h=>(_jN.mp h).1)
    (fun _ hx _ hy p hp=>((_jN.mp hx).2 p hp).trans
     ((_jN.mp hy).2 p hp).symm)
lemma _bC {N:ℕ} (P : SmallParams)
  (S₂:Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL W₂:Finset (Fin N)) (K:ℕ)
  (_cs : B₀.card=P.m₁∧(Aᶜ\B₀).card=P.q∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
   R₂p.card=P.r₂p∧WL.card=P.wL∧W₂.card=P.w₂)
  (_fk:∀ op∈S₂,_f op A=B₀∧_8 op A=R₁∧_7 op A=C₁ ∧
   _Q op A=R₂p∧_R op A=WL∧_ae op A=W₂)
  (hnext:∀ S₃:Finset (Fin N → Fin N → Fin N),(∀ op∈S₃,op∈S₂) →
   (∀ x∈S₃,∀ y∈S₃,∀ p∈((Aᶜ\B₀)\(R₁∪C₁))×ˢ((Aᶜ\B₀)\(R₁∪C₁)),
    _b3 x p=_b3 y p) → S₃.card ≤ K) :
  S₂.card≤(P.m₁+P.g+2)^(P.q^2)*K:=by
 set B₁c:=(Aᶜ\B₀)\(R₁∪C₁)
 let PalB:Finset (Fin N ⊕ Bool) :=
  {Sum.inr true,Sum.inr false}∪(B₀∪R₁∪C₁∪R₂p∪WL∪W₂).image Sum.inl
 have _eQ : PalB.card ≤ P.m₁+P.g+2 :=
  _bY P B₀ R₁ C₁ R₂p WL W₂
   ⟨_cs.1,_cs.2.2.1,_cs.2.2.2.1,_cs.2.2.2.2.1,
    _cs.2.2.2.2.2.1,_cs.2.2.2.2.2.2⟩
 have hdom:(B₁c×ˢB₁c).card ≤ P.q^2:=by
  rw[card_product,sq];have hq : B₁c.card ≤ P.q:=_cs.2.1 ▸ card_le_card _jQ;exact _ks hq hq
 refine (_c S₂ (B₁c×ˢB₁c) _b3 (fun _=>PalB) (P.m₁+P.g+2) K
  (fun op hop p hp=>by
   obtain⟨h1,h2,h3,h4,h5,h6⟩:=_fk op hop;exact _bL h1 h2 h3 h4 h5 h6 hp)
  (fun _ _=>_eQ) fun op₂ _=>by
   rw[filter_congr_decidable]
   exact hnext _ (fun _ h=>(_jN.mp h).1)
    (fun _ hx _ hy p hp=>((_jN.mp hx).2 p hp).trans
     ((_jN.mp hy).2 p hp).symm)).trans
  (_kr K (_kw (by omega) hdom))
lemma _bs {N:ℕ} (hN : 1≤N) (P : SmallParams)
  (S:Finset (Fin N → Fin N → Fin N))
  (Aof:(Fin N → Fin N → Fin N) → Finset (Fin N))
  (hS:∀ op∈S,Assoc op∧_m op (Aof op)∧(Aof op).Nonempty ∧
   _j op (Aof op)=P)
  (M:ℕ)
  (_f8:∀ (F:Finset (Fin N → Fin N → Fin N))
   (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d),
   F⊆S→(∀ op∈F,Aof op=A) →
   IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr → F.card ≤ M) :
  S.card ≤ _aF N P*M:=by
 classical
 set a:=N - P.m₁ - P.q;let z0:Fin N:=⟨0,hN⟩
 have hfr:∀ op∈S,∃ fr : _g N P.d,_w op (Aof op) fr:=fun op hop=>by
  obtain⟨_,_,hne,hp⟩:=hS op hop;have hd : _ai op (Aof op)=P.d:=congr_arg SmallParams.d hp;obtain⟨fr,hvf⟩:=_aI op (Aof op) hne;exact hd ▸ (⟨fr,hvf⟩:∃ fr : _g N (_ai op (Aof op)),_w op (Aof op) fr)
 let dfltFr : _g N P.d :=
  (∅,∅,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0)
 let setsKey:=fun op =>
  (Aof op,_f op (Aof op),_8 op (Aof op),_7 op (Aof op),
   _Q op (Aof op),_R op (Aof op),_ak op (Aof op),_ae op (Aof op),
   if h : op∈S then (hfr op h).choose else dfltFr)
 have _fB:(S.image setsKey).card≤2^(10*N)*N^(6*(P.d+1)) :=
  (card_le_univ _).trans (_bW N P.d).le
 suffices h1:∀ op₀∈S,(S.filter fun op=>setsKey op=setsKey op₀).card ≤
   N^(2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁) +
      2*P.m₁*(2*P.d+1)) *
   (P.m₁+P.g+2)^(P.q^2) *
   (P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*a)*M by
  have:=_b S setsKey (2^(10*N)*N^(6*(P.d+1))) _ _fB h1
  refine this.trans (le_of_eq ?_)
  dsimp only[_aF,a];simp only[pow_add];ring
 intro op₀ hop₀;set A:=Aof op₀;set B₀:=_f op₀ A;set B₁:=Aᶜ\B₀;set R₁:=_8 op₀ A;set C₁:=_7 op₀ A;set B₁c:=B₁\(R₁∪C₁);set R₂p:=_Q op₀ A;set WL:=_R op₀ A;set WR:=_ak op₀ A;set W₂:=_ae op₀ A;set fr : _g N P.d:=(hfr op₀ hop₀).choose;obtain⟨_,hind₀,_,hp₀⟩:=hS op₀ hop₀
 have _cs : B₀.card=P.m₁∧B₁.card=P.q∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
   R₂p.card=P.r₂p∧WL.card=P.wL∧WR.card=P.wR∧W₂.card=P.w₂∧A.card=a:=by
  cases hp₀
  refine⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have hcp:=_s hind₀
  change A.card+B₀.card+B₁.card=N at hcp
  change A.card=N - B₀.card - B₁.card;omega
 have _dT : R₁⊆B₁∧C₁⊆B₁∧R₂p⊆B₁c∧WL⊆A∧WR⊆A∧W₂⊆A\WL :=
  ⟨_jV _ _,
   fun v hv=>by have:=_jV _ _ hv;rwa [_D] at this,
   _jV _ _,_jV _ _,_jV _ _,
   _jV _ _⟩
 set S₁:=S.filter fun op=>setsKey op=setsKey op₀
 have hS₁:∀ op∈S₁,Aof op=A∧Assoc op∧_m op A∧_f op A=B₀ ∧
   _8 op A=R₁∧_7 op A=C₁∧_Q op A=R₂p ∧
   _R op A=WL∧_ak op A=WR∧_ae op A=W₂∧_w op A fr:=by
  intro op hop;rcases _jN.mp hop with⟨hopS,hk⟩
  simp only[setsKey,dif_pos hopS,dif_pos hop₀,Prod.mk.injEq] at hk;rcases hk with⟨hA,hB,hr1,hc1,hr2,hwl,hwr,hw2,_i3⟩
  have hvf : _w op A fr:=by
   have h0:=(hfr op hopS).choose_spec;rw[_i3] at h0;rwa [hA] at h0
  rw[hA] at hB hr1 hc1 hr2 hwl hwr hw2;have _eC : _m op A:=by have hi:=(hS op hopS).2.1;rwa [hA] at hi
  exact⟨hA,(hS op hopS).1,_eC,hB,hr1,hc1,hr2,hwl,hwr,hw2,hvf⟩
 let Iraw:Finset (Fin N×Fin N) :=
  (B₁×ˢB₀)∪(B₀×ˢB₁)∪((B₁×ˢB₁)\(B₁c×ˢB₁c))∪_G B₀ fr
 have _fr : Iraw.card ≤
   2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁)+2*P.m₁*(2*P.d+1):=by
  simpa only[_cs.1,_cs.2.1,_cs.2.2.1,_cs.2.2.2.1] using
   _cj B₀ B₁ R₁ C₁ fr (hfr op₀ hop₀).choose_spec rfl
 have hwR:∀ op∈S₁,∀ v : {v // v∈R₁},
   ∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧op p.1 p.2=v.1:=fun op hop v=>by
  have hv : v.1∈_8 op A:=(hS₁ op hop).2.2.2.2.1.symm ▸ v.2;rcases (_jN.mp hv).2 with⟨u,hu,x,hx,hux⟩
  exact⟨(u,x),by rw[_C,(hS₁ op hop).2.2.2.1] at hu;exact hu,hx,hux⟩
 have hwC:∀ op∈S₁,∀ v : {v // v∈C₁},
   ∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧op p.2 p.1=v.1:=fun op hop v=>by
  have hv : v.1∈_7 op A:=(hS₁ op hop).2.2.2.2.2.1.symm ▸ v.2;rcases (_jN.mp hv).2 with⟨u,hu,x,hx,hux⟩
  exact⟨(u,x),by rw[_D,_C,(hS₁ op hop).2.2.2.1] at hu;exact hu,hx,hux⟩
 let rawKey:=fun op =>
  ((fun v : {v // v∈R₁}=>if h : op∈S₁ then (hwR op h v).choose else (z0,z0)),
   (fun v : {v // v∈C₁}=>if h : op∈S₁ then (hwC op h v).choose else (z0,z0)),
   (fun p : {p // p∈Iraw}=>op p.1.1 p.1.2))
 have _d3:(S₁.image rawKey).card ≤
   N^(2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁) +
      2*P.m₁*(2*P.d+1)):=by
  simpa only[Nat.add_assoc] using
   _bA hN S₁ _cs.2.2.1 _cs.2.2.2.1 _fr rawKey
 rw[mul_assoc,mul_assoc];refine _b S₁ rawKey _ _ _d3 fun op₁ _=>?_
 set S₂:=S₁.filter fun op=>rawKey op=rawKey op₁;have hF1:∀ op∈S₂,op∈S₁:=fun _ h=>(_jN.mp h).1
 refine _bC P S₂ A B₀ R₁ C₁ R₂p WL W₂ _
  ⟨_cs.1,_cs.2.1,_cs.2.2.1,_cs.2.2.2.1,_cs.2.2.2.2.1,
   _cs.2.2.2.2.2.1,_cs.2.2.2.2.2.2.2.1⟩
  (fun op h=>by
   have s:=hS₁ op (hF1 op h)
   exact⟨s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.2.1⟩)
  fun S₃ hS₃ _hG=>_bB P S₃ A B₀ C₁ WR M
   ⟨_cs.1,_cs.2.1,_cs.2.2.2.1,_cs.2.2.2.2.2.2.1,_cs.2.2.2.2.2.2.2.2⟩
   _dT.2.1
   (fun op h=>by
    have s:=hS₁ op (hF1 op (hS₃ op h))
    exact⟨s.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.1⟩)
   fun F hF3 _hF=>_f8 F A B₀ R₁ C₁ R₂p WL WR W₂ fr
    (fun op h=>(_jN.mp (hF1 op (hS₃ op (hF3 op h)))).1)
    (fun op h=>(hS₁ op (hF1 op (hS₃ op (hF3 op h)))).1)
    (_aN P S₂ F A B₀ R₁ C₁ R₂p WL WR W₂ fr
     (fun op h=>hS₃ op (hF3 op h)) _cs _dT (fun op h=>(hS₁ op (hF1 op h)).2)
     (fun x hx y hy p hp=>by
      have he:=(_jN.mp hx).2.trans (_jN.mp hy).2.symm;simp only[rawKey,Prod.mk.injEq] at he;exact congr_fun he.2.2 ⟨p,hp⟩)
     (fun x hx y hy v hv=>by
      have he:=(_jN.mp hx).2.trans (_jN.mp hy).2.symm;simp only[rawKey,Prod.mk.injEq] at he;have hpx:=(hwR x (hF1 x hx) ⟨v,hv⟩).choose_spec;have hpy:=(hwR y (hF1 y hy) ⟨v,hv⟩).choose_spec;have hq:=congr_fun he.1 ⟨v,hv⟩;simp only[dif_pos (hF1 x hx),dif_pos (hF1 y hy)] at hq;rw[← hq] at hpy;exact⟨_,hpx.1,_,hpx.2.1,hpx.2.2,hpy.2.2⟩)
     (fun x hx y hy v hv=>by
      have he:=(_jN.mp hx).2.trans (_jN.mp hy).2.symm;simp only[rawKey,Prod.mk.injEq] at he;have hpx:=(hwC x (hF1 x hx) ⟨v,hv⟩).choose_spec;have hpy:=(hwC y (hF1 y hy) ⟨v,hv⟩).choose_spec;have hq:=congr_fun he.2.1 ⟨v,hv⟩;simp only[dif_pos (hF1 x hx),dif_pos (hF1 y hy)] at hq;rw[← hq] at hpy;exact⟨_,hpx.1,_,hpx.2.1,hpx.2.2,hpy.2.2⟩)
     (fun x hx y hy p hp=>_hG x (hF3 x hx) y (hF3 y hy) p hp) _hF)
lemma _2 {N:ℕ}{P : SmallParams}{F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) :
  let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some)
  PalL.card ≤ P.m₁+P.r₁+P.wL+1 ∧
  ∀ op∈F,∀ u∈Aᶜ\B₀,∀ x∈A,_ag op (u,x)∈PalL:=by
 refine⟨?_,fun op hop u hu x hx=>?_⟩
 ·refine (_j7 _ _).trans ?_
  have c1:=_jZ (f:=(some:Fin N → Option (Fin N))) (s:=B₀∪R₁∪WL);have u1:=_jU (B₀∪R₁) WL;have u2:=_jU B₀ R₁;have hc:=hcf.cards;omega
 ·have hs:=hcf.mem op hop
  have hm:=_bm op A (by simpa[_C,hs.2.2.1] using hu) hx
  rw[hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.2.2.1] at hm;dsimp[_ag];split_ifs with e
  ·exact _j9 _ _
  ·rcases hm with h | h
   ·exact absurd h e
   ·exact _j' (_jY _ h)
lemma _0 {N:ℕ}{P : SmallParams}{F G:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) (hGF : G⊆F)
  (_fs:∀ x∈G,∀ y∈G,∀ u∈(Aᶜ\B₀)\R₁,∀ z∈A,x u z=y u z) :
  G.card ≤ P.m₁^((N - P.m₁ - P.q)^2):=by
 refine (_d G (A×ˢA) (fun op p=>op p.1 p.2) (fun _=>B₀)
  (fun _=>P.m₁) (fun x hx y hy hag=>?_) (fun op hop p hp=>?_)
  (fun _ _=>hcf.cards.1.le)).trans
  (by rw[prod_const,card_product,hcf.cards.2.2.2.2.2.2.2.2,sq])
 ·have hAA:∀ u∈A,∀ v∈A,x u v=y u v:=fun u hu v hv =>
   hag (u,v) (_jO.mpr ⟨hu,hv⟩)
  refine hcf.uniq x (hGF hx) y (hGF hy) (_fs x hx y hy) (fun p hp=>?_) hAA
  have hfr:=(hcf.mem x (hGF hx)).2.2.2.2.2.2.2.2.2
  have hR : _l fr⊆A:=union_subset hfr.1 fun u hu=>by
   rcases _jR.mp hu with⟨i,_,rfl⟩;exact (hfr.2.2.2.2.2.1 i).2.1
  have hC : _h fr⊆A:=union_subset
   (fun u hu=>by rcases _jR.mp hu with⟨i,_,rfl⟩;exact (hfr.2.2.2.2.1 i).1)
   hfr.2.2.1
  rcases _jX.mp hp with h | h <;> rcases _jO.mp h with⟨h1,h2⟩
  ·exact hAA p.1 (hR h1) p.2 h2
  ·exact hAA p.1 h1 p.2 (hC h2)
 ·rcases _jO.mp hp with⟨hx,hy⟩
  exact (hcf.mem op (hGF hop)).2.2.1 ▸ _jR.mpr
   ⟨(p.1,p.2),_jO.mpr ⟨hx,hy⟩,rfl⟩
lemma _cd {N:ℕ} (hN : 1≤N) {P : SmallParams} (hm1 : 1≤P.m₁)
  {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) :
  let a:=N - P.m₁ - P.q;let kp:=(P.r₂p+4)/5;let fL:=max ((P.wL+2)/3) P.w₂;let fR:=(P.wR+2)/3;let bd:=2*P.d+1;let kept:=(a - bd - fL)*(a - bd - fR);let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  F.card ≤
   2^(3*N)*N^(2*(kp+fL+fR)) *
   (P.m₁+P.r₁+P.wL+1)^((P.q - P.r₁ - kp)*a) *
   (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept):=by
 classical
 intro a kp fL fR bd kept omitA;set pL:=P.m₁+P.r₁+P.wL+1;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀;set B₁c:=B₁\(R₁∪C₁);let z0:Fin N:=⟨0,hN⟩
 have hZp:∀ op∈F,∃ Z⊆R₂p,Z.card=kp ∧
   ∀ v∈Z,∃ p:Fin N×Fin N,p.1∈B₁c\Z∧p.2∈B₁c\Z∧op p.1 p.2=v:=by
  intro op hop;have hs:=hcf.mem op hop
  have hbc : _K op A=B₁c:=by
   simp[_K,_C,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,B₁c,B₁]
  have hex:∀ v,(∃ u₁∈B₁c,∃ u₂∈B₁c,u₁≠v∧u₂≠v∧op u₁ u₂=v) →
    ∃ p:Fin N×Fin N,p.1∈B₁c∧p.2∈B₁c∧p.1≠v∧p.2≠v∧op p.1 p.2=v :=
   fun _ ⟨u₁,h1,u₂,h2,n1,n2,e⟩=>⟨(u₁,u₂),h1,h2,n1,n2,e⟩
  let wp:Fin N → Fin N×Fin N:=fun v =>
   if h:∃ u₁∈B₁c,∃ u₂∈B₁c,u₁≠v∧u₂≠v∧op u₁ u₂=v
   then (hex v h).choose else (z0,z0)
  have _cO:∀ v∈R₂p,∃ u₁∈B₁c,∃ u₂∈B₁c,u₁≠v∧u₂≠v∧op u₁ u₂=v:=fun v hv=>by
   have:=(_jN.mp (hs.2.2.2.2.2.1.symm ▸ hv)).2
   rwa [hbc] at this
  obtain⟨Z,hZR,hZc,hZi⟩:=_aM (fun v=>(wp v).1) (fun v=>(wp v).2)
   R₂p fun v hv=>by
    have h:=_cO v hv;have hsp:=(hex v h).choose_spec;have heq : wp v=(hex v h).choose:=dif_pos h
    exact⟨heq ▸ hsp.2.2.1,heq ▸ hsp.2.2.2.1⟩
  rw[hcf.cards.2.2.2.2.1] at hZc
  refine⟨Z,hZR,hZc,fun v hv=>?_⟩
  have h:=_cO v (hZR hv);have hsp:=(hex v h).choose_spec;have heq : wp v=(hex v h).choose:=dif_pos h;have hi:=hZi v hv;rw[heq] at hi
  exact⟨_,_jP.mpr ⟨hsp.1,hi.1⟩,_jP.mpr ⟨hsp.2.1,hi.2⟩,
   hsp.2.2.2.2⟩
 have _f':∀ op∈F,∃ Z⊆A,Z.card=fL ∧
   ∀ y∈Z,∃ p:Fin N×Fin N,
    ((p.1∈B₁c∧p.2∈B₁c)∨(p.1∈B₁∧p.2∈A\Z))∧op p.1 p.2=y:=by
  intro op hop;have hs:=hcf.mem op hop;have hb1 : _C op A=B₁:=by simp[_C,hs.2.2.1,B₁]
  have hbc : _K op A=B₁c:=by
   simp[_K,hb1,hs.2.2.2.1,hs.2.2.2.2.1,B₁c]
  rcases le_or_gt ((P.wL+2)/3) P.w₂ with hle | hgt
  ·refine⟨W₂,hcf.subs.2.2.2.2.2.trans _jQ,
    by rw[hcf.cards.2.2.2.2.2.2.2.1];exact (max_eq_right hle).symm,fun y hy=>?_⟩
   rcases (_jN.mp (hs.2.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with⟨u₁,h1,u₂,h2,e⟩
   rw[hbc] at h1 h2;exact⟨(u₁,u₂),Or.inl ⟨h1,h2⟩,e⟩
  ·have _cO:∀ y∈WL,∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧p.2≠y ∧
     op p.1 p.2=y:=fun y hy=>by
    rcases (_jN.mp (hs.2.2.2.2.2.2.1.symm ▸ hy)).2 with⟨u,hu,x,hx,ne,e⟩
    exact⟨(u,x),hb1 ▸ hu,hx,ne,e⟩
   let wp:Fin N → Fin N×Fin N :=
    fun y=>if hy : y∈WL then (_cO y hy).choose else (z0,z0)
   obtain⟨Z,hZW,hZc,hZi⟩:=_M (fun y=>(wp y).2) WL fun y hy=>by
    have heq : wp y=(_cO y hy).choose:=dif_pos hy;exact heq ▸ (_cO y hy).choose_spec.2.2.1
   rw[hcf.cards.2.2.2.2.2.1] at hZc
   refine⟨Z,hZW.trans hcf.subs.2.2.2.1,hZc.trans (max_eq_left hgt.le).symm,fun y hy=>?_⟩
   have hyW:=hZW hy;have hsp:=(_cO y hyW).choose_spec
   have hi:(_cO y hyW).choose.2∉Z:=by
    have:=hZi y hy;rwa [show wp y=(_cO y hyW).choose from dif_pos hyW] at this
   exact⟨_,Or.inr ⟨hsp.1,_jP.mpr ⟨hsp.2.1,hi⟩⟩,hsp.2.2.2⟩
 have _ga:∀ op∈F,∃ Z⊆A,Z.card=fR ∧
   ∀ y∈Z,∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A\Z∧op p.2 p.1=y:=by
  intro op hop;have hs:=hcf.mem op hop;have hb1 : _C (_z op) A=B₁:=by rw[_D,_C,hs.2.2.1]
  have _cO:∀ y∈WR,∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧p.2≠y ∧
    op p.2 p.1=y:=fun y hy=>by
   rcases (_jN.mp (hs.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with⟨u,hu,x,hx,ne,e⟩
   exact⟨(u,x),hb1 ▸ hu,hx,ne,e⟩
  let wp:Fin N → Fin N×Fin N:=fun y=>if hy : y∈WR then (_cO y hy).choose else (z0,z0)
  obtain⟨Z,hZW,hZc,hZi⟩:=_M (fun y=>(wp y).2) WR fun y hy=>by
   have heq : wp y=(_cO y hy).choose:=dif_pos hy;exact heq ▸ (_cO y hy).choose_spec.2.2.1
  rw[hcf.cards.2.2.2.2.2.2.1] at hZc
  refine⟨Z,hZW.trans hcf.subs.2.2.2.2.1,hZc,fun y hy=>?_⟩
  have hyW:=hZW hy;have hsp:=(_cO y hyW).choose_spec
  have hi:(_cO y hyW).choose.2∉Z:=by
   have:=hZi y hy;rwa [show wp y=(_cO y hyW).choose from dif_pos hyW] at this
  exact⟨_,hsp.1,_jP.mpr ⟨hsp.2.1,hi⟩,hsp.2.2.2⟩
 let _dD:=fun op =>
  (if h : op∈F then (hZp op h).choose else ∅,
   if h : op∈F then (_f' op h).choose else ∅,
   if h : op∈F then (_ga op h).choose else ∅)
 have _fA:(F.image _dD).card≤2^(3*N) :=
  (card_le_card (t:=univ) (fun _ _=>_jW _)).trans
   (by simp[Fintype.card_prod,Fintype.card_finset,Fintype.card_fin];ring_nf;exact le_rfl)
 rw[show 2^(3*N)*N^(2*(kp+fL+fR))*pL^((P.q - P.r₁ - kp)*a) *
   (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept) =
  2^(3*N)*(N^(2*(kp+fL+fR))*(pL^((P.q - P.r₁ - kp)*a) *
   ((P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept)))) by ring]
 refine _b F _dD (2^(3*N)) _ _fA fun op₀ hop₀=>?_
 set Zp:=(hZp op₀ hop₀).choose;set ZR:=(_f' op₀ hop₀).choose;set ZC:=(_ga op₀ hop₀).choose;have _hN:=(hZp op₀ hop₀).choose_spec;have _e7:=(_f' op₀ hop₀).choose_spec;have _eL:=(_ga op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>_dD op=_dD op₀
 have hw1:∀ op∈F₁,∀ v : {v // v∈Zp},
   ∃ p:Fin N×Fin N,p.1∈B₁c\Zp∧p.2∈B₁c\Zp∧op p.1 p.2=v.1:=fun op h v=>by
  rcases _jN.mp h with⟨hF,hk⟩
  simp only[_dD,dif_pos hF,dif_pos hop₀,Prod.mk.injEq] at hk;have hsp:=(hZp op hF).choose_spec;have h1:=hk.1;rw[h1] at hsp;exact hsp.2.2 v.1 v.2
 have hw2:∀ op∈F₁,∀ y : {y // y∈ZR},∃ p:Fin N×Fin N,
   ((p.1∈B₁c∧p.2∈B₁c)∨(p.1∈B₁∧p.2∈A\ZR))∧op p.1 p.2=y.1:=fun op h y=>by
  rcases _jN.mp h with⟨hF,hk⟩
  simp only[_dD,dif_pos hF,dif_pos hop₀,Prod.mk.injEq] at hk;have hsp:=(_f' op hF).choose_spec;have h1:=hk.2.1;rw[h1] at hsp;exact hsp.2.2 y.1 y.2
 have hw3:∀ op∈F₁,∀ y : {y // y∈ZC},
   ∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A\ZC∧op p.2 p.1=y.1:=fun op h y=>by
  rcases _jN.mp h with⟨hF,hk⟩
  simp only[_dD,dif_pos hF,dif_pos hop₀,Prod.mk.injEq] at hk;have hsp:=(_ga op hF).choose_spec;have h1:=hk.2.2;rw[h1] at hsp;exact hsp.2.2 y.1 y.2
 let _fe:=fun op =>
  ((fun v : {v // v∈Zp}=>if h : op∈F₁ then (hw1 op h v).choose else (z0,z0)),
   (fun y : {y // y∈ZR}=>if h : op∈F₁ then (hw2 op h y).choose else (z0,z0)),
   (fun y : {y // y∈ZC}=>if h : op∈F₁ then (hw3 op h y).choose else (z0,z0)))
 have _fv:(F₁.image _fe).card ≤ N^(2*(kp+fL+fR)):=by
  refine (card_le_card (t:=univ) (fun _ _=>_jW _)).trans ?_
  rw[card_univ,Fintype.card_prod,Fintype.card_prod,
   Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
   _hN.2.1,_e7.2.1,_eL.2.1]
  exact le_of_eq (by simp only[mul_add,pow_add,pow_mul,sq];ring)
 refine _b F₁ _fe _ _ _fv fun op₁ hop₁=>?_
 set F₂:=F₁.filter fun op=>_fe op=_fe op₁
 have _eK : Zp⊆B₁\R₁:=_hN.1.trans (hcf.subs.2.2.1.trans fun u hu=>by
  rcases _jP.mp hu with⟨h1,h2⟩
  exact _jP.mpr ⟨h1,fun h=>h2 (_jS _ h)⟩)
 refine (_c F₂ (((B₁\R₁)\Zp)×ˢA) _ag (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op
   (_jN.mp (_jN.mp hop).1).1
   p.1 (_jQ (_jQ (_jO.mp hp).1))
   p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ hop₂=>?_).trans
  (by rw[card_product,card_sdiff_of_subset _eK,
    card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,_hN.2.1,
    hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable (s:=F₂)];set F₃:=F₂.filter fun op=>∀ p∈((B₁\R₁)\Zp)×ˢA,_ag op p=_ag op₂ p
 have _dB:∀ x∈F₃,∀ y∈F₃,∀ u∈B₁\R₁,∀ z∈A,x u z=y u z:=by
  intro x hx y hy u hu z hz
  have _cU:∀ w∈(B₁\R₁)\Zp,∀ t∈A,x w t=y w t:=fun w hw t ht =>
   _L (((_jN.mp hx).2 (w,t) (_jO.mpr ⟨hw,ht⟩)).trans
    ((_jN.mp hy).2 (w,t) (_jO.mpr ⟨hw,ht⟩)).symm)
  by_cases huZ : u∈Zp
  ·have hx1 : x∈F₁:=(_jN.mp (_jN.mp hx).1).1
   have hy1 : y∈F₁:=(_jN.mp (_jN.mp hy).1).1;have hxF : x∈F:=(_jN.mp hx1).1;have hyF : y∈F:=(_jN.mp hy1).1;have hwx:=(hw1 x hx1 ⟨u,huZ⟩).choose_spec;have hwy:=(hw1 y hy1 ⟨u,huZ⟩).choose_spec;set wp:=(hw1 x hx1 ⟨u,huZ⟩).choose
   have _gl:(hw1 y hy1 ⟨u,huZ⟩).choose=wp:=by
    have _fg:=(_jN.mp (_jN.mp hx).1).2.trans
     (_jN.mp (_jN.mp hy).1).2.symm
    simp only[_fe,Prod.mk.injEq] at _fg
    have:=congr_fun _fg.1 ⟨u,huZ⟩
    simp only[dif_pos hx1,dif_pos hy1] at this;exact this.symm
   rw[_gl] at hwy
   have hsub' : B₁c\Zp⊆(B₁\R₁)\Zp:=fun w hw=>by
    rcases _jP.mp hw with⟨h1,h2⟩
    rcases _jP.mp h1 with⟨hb,hrc⟩
    exact _jP.mpr ⟨_jP.mpr ⟨hb,
     fun h=>hrc (_jS _ h)⟩,h2⟩
   have h2z : x wp.2 z=y wp.2 z:=_cU wp.2 (hsub' hwx.2.1) z hz;obtain⟨_dk,_,_dR,_,_⟩:=hcf.agree x hxF y hyF;have _ij : wp.1∈B₁:=_jQ (_jQ hwx.1)
   have hstep : x wp.1 (y wp.2 z)=y wp.1 (y wp.2 z):=by
    by_cases htA : y wp.2 z∈A
    ·exact _cU wp.1 (hsub' hwx.1) _ htA
    ·by_cases htB : y wp.2 z∈B₀
     ·exact _dk wp.1 _ij _ htB
     ·exact _dR wp.1 _ij _ (_jP.mpr ⟨_j3.mpr htA,htB⟩)
   have hx_u : x wp.1 wp.2=u:=hwx.2.2;have hy_u : y wp.1 wp.2=u:=hwy.2.2
   calc
    x u z=x (x wp.1 wp.2) z:=by rw[hx_u]
    _=x wp.1 (x wp.2 z):=(hcf.mem x hxF).1 wp.1 wp.2 z
    _=y wp.1 (y wp.2 z):=by rw[h2z,hstep]
    _=y u z:=by rw[← (hcf.mem y hyF).1,hy_u]
  ·exact _cU u (_jP.mpr ⟨hu,huZ⟩) z hz
 let IntKept:=((A\_l fr)\ZR)×ˢ((A\_h fr)\ZC)
 let OmitSet:=((ZR\_l fr)×ˢ((A\_h fr)\ZC)) ∪
  ((A\_l fr)×ˢ(ZC\_h fr))
 have _fp:=(hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2;have hbdrR_c:(_l fr).card ≤ bd:=_aa _fp;have hbdrC_c:(_h fr).card ≤ bd:=_ab _fp
 have _dG : kept ≤ IntKept.card:=by
  rw[card_product]
  have h1 : a - bd - fL≤((A\_l fr)\ZR).card:=by
   have s1:=le_card_sdiff ZR (A\_l fr);have s2:=le_card_sdiff (_l fr) A;rw[_e7.2.1,hcf.cards.2.2.2.2.2.2.2.2] at *;omega
  have h2 : a - bd - fR≤((A\_h fr)\ZC).card:=by
   have s1:=le_card_sdiff ZC (A\_h fr);have s2:=le_card_sdiff (_h fr) A;rw[_eL.2.1,hcf.cards.2.2.2.2.2.2.2.2] at *;omega
  exact _ks h1 h2
 have _gq : omitA ≤ OmitSet.card:=by
  have _c9 : Disjoint ((ZR\_l fr)×ˢ((A\_h fr)\ZC))
    ((A\_l fr)×ˢ(ZC\_h fr)) :=
   _ka.mpr fun p h1 h2 =>
    (_jP.mp (_jO.mp h1).2).2
     (_jP.mp (_jO.mp h2).2).1
  rw[card_union_of_disjoint _c9,card_product,card_product]
  have r1 : fL - bd≤(ZR\_l fr).card:=by
   have:=le_card_sdiff (_l fr) ZR;rw[_e7.2.1] at this;omega
  have c1 : a - bd - fR≤((A\_h fr)\ZC).card:=by
   have s1:=le_card_sdiff ZC (A\_h fr);have s2:=le_card_sdiff (_h fr) A;rw[_eL.2.1,hcf.cards.2.2.2.2.2.2.2.2] at *;omega
  have r2 : a - bd≤(A\_l fr).card:=by
   have:=le_card_sdiff (_l fr) A
   rw[hcf.cards.2.2.2.2.2.2.2.2] at this;omega
  have c2 : fR - bd≤(ZC\_h fr).card:=by
   have:=le_card_sdiff (_h fr) ZC;rw[_eL.2.1] at this;omega
  exact Nat.add_le_add (_ks r1 c1) (_ks r2 c2)
 let Bdr:=_aH A fr
 have _cN : Bdr⊆A×ˢA:=by
  have hR : _l fr⊆A:=union_subset _fp.1 fun u hu=>by
   rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_fp.2.2.2.2.2.1 i).2.1
  have hC : _h fr⊆A:=union_subset
   (fun u hu=>by rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_fp.2.2.2.2.1 i).1)
   _fp.2.2.1
  exact union_subset (product_subset_product_left hR)
   (product_subset_product_right hC)
 have hpart_le : Bdr.card+IntKept.card+OmitSet.card ≤ a^2:=by
  have _gi : Bdr∪IntKept∪OmitSet⊆A×ˢA:=by
   refine union_subset (union_subset _cN ?_) ?_
   ·intro p hp;rcases _jO.mp hp with⟨h1,h2⟩
    exact _jO.mpr ⟨_jQ (_jQ h1),
     _jQ (_jQ h2)⟩
   ·intro p hp;rcases _jX.mp hp with h | h <;>
     rcases _jO.mp h with⟨h1,h2⟩
    ·exact _jO.mpr ⟨_e7.1 (_jQ h1),
      _jQ (_jQ h2)⟩
    ·exact _jO.mpr ⟨_jQ h1,_eL.1 (_jQ h2)⟩
  have hd1 : Disjoint Bdr IntKept:=_ka.mpr fun p h1 h2=>by
   rcases _jO.mp h2 with⟨hr,hc⟩
   rcases _jX.mp h1 with h | h
   ·exact (_jP.mp (_jQ hr)).2 (_jO.mp h).1
   ·exact (_jP.mp (_jQ hc)).2 (_jO.mp h).2
  have hd2 : Disjoint (Bdr∪IntKept) OmitSet:=_ka.mpr fun p h1 h2=>by
   rcases _jX.mp h1 with hb | hi
   ·rcases _jX.mp hb with hb | hb <;>
     rcases _jX.mp h2 with ho | ho
    ·exact (_jP.mp (_jO.mp ho).1).2 (_jO.mp hb).1
    ·exact (_jP.mp (_jO.mp ho).1).2 (_jO.mp hb).1
    ·exact (_jP.mp (_jQ (_jO.mp ho).2)).2
      (_jO.mp hb).2
    ·exact (_jP.mp (_jO.mp ho).2).2 (_jO.mp hb).2
   ·rcases _jO.mp hi with⟨hir,hic⟩
    rcases _jX.mp h2 with ho | ho
    ·exact (_jP.mp hir).2 (_jQ (_jO.mp ho).1)
    ·exact (_jP.mp hic).2 (_jQ (_jO.mp ho).2)
  have hc:=card_le_card _gi
  rw[card_union_of_disjoint hd2,card_union_of_disjoint hd1,
   card_product (s:=A) (t:=A),hcf.cards.2.2.2.2.2.2.2.2,← sq] at hc
  exact hc
 refine (_c F₃ Bdr (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
  ((P.m₁ - P.d)^IntKept.card)
  (fun op hop p hp=>by
   have _c6 : op∈F:=(_jN.mp (_jN.mp
    (_jN.mp hop).1).1).1
   rcases _jO.mp (_cN hp) with⟨hx,hy⟩
   exact (hcf.mem op _c6).2.2.1 ▸ _jR.mpr
    ⟨(p.1,p.2),_jO.mpr ⟨hx,hy⟩,rfl⟩)
  (fun _ _=>hcf.cards.1.le) fun op₃ hop₃=>?_).trans ?_
 ·have hop₃F : op₃∈F:=(_jN.mp (_jN.mp
   (_jN.mp hop₃).1).1).1
  let Cell:Fin N×Fin N → Finset (Fin N):=fun p=>B₀.filter fun b =>
   (∀ s∈fr.1,op₃ s b=op₃ (op₃ s p.1) p.2) ∧
   (∀ s∈fr.2.1,op₃ b s=op₃ p.1 (op₃ p.2 s))
  have h3s:=hcf.mem op₃ hop₃F;rw[filter_congr_decidable (s:=F₃)]
  refine (_d _ IntKept (fun (op:Fin N → Fin N →
   Fin N) p=>op p.1 p.2) Cell
   (fun _=>P.m₁ - P.d) (fun x hx y hy hag=>?_) (fun op hop p hp=>?_)
   (fun p hp=>?_)).trans (by rw[prod_const])
  ·rcases _jN.mp hx with⟨hx3,_gf⟩
   rcases _jN.mp hy with⟨hy3,_gd⟩
   have hx1 : x∈F₁:=(_jN.mp (_jN.mp hx3).1).1;have hy1 : y∈F₁:=(_jN.mp (_jN.mp hy3).1).1;have hxF : x∈F:=(_jN.mp hx1).1;have hyF : y∈F:=(_jN.mp hy1).1;have hsx:=hcf.mem x hxF;have hsy:=hcf.mem y hyF
   have _dz:∀ p∈Bdr,x p.1 p.2=y p.1 p.2:=fun p hp =>
    (_gf p hp).trans (_gd p hp).symm
   obtain⟨_dk,_ed,_dR,hAB1,_dx⟩:=hcf.agree x hxF y hyF;have _fs:=_dB x hx3 y hy3
   have _fg:=(_jN.mp (_jN.mp hx3).1).2.trans
    (_jN.mp (_jN.mp hy3).1).2.symm
   simp only[_fe,Prod.mk.injEq] at _fg
   have _jE:∀ u∈A,∀ z∈A\ZC,x u z=y u z:=by
    intro u hu z hz;have hzA : z∈A:=(_jP.mp hz).1
    have _cU:∀ r∈A\ZR,x r z=y r z:=fun r hr=>by
     by_cases hrB : r∈_l fr
     ·exact _dz (r,z) (_jS _ (_jO.mpr ⟨hrB,hzA⟩))
     ·by_cases hzB : z∈_h fr
      ·exact _dz (r,z) (_jT _
        (_jO.mpr ⟨(_jP.mp hr).1,hzB⟩))
      ·exact hag (r,z) (_jO.mpr
        ⟨_jP.mpr ⟨_jP.mpr ⟨(_jP.mp hr).1,hrB⟩,
         (_jP.mp hr).2⟩,
         _jP.mpr ⟨_jP.mpr ⟨hzA,hzB⟩,
         (_jP.mp hz).2⟩⟩)
    by_cases huZ : u∈ZR
    ·have hwx:=(hw2 x hx1 ⟨u,huZ⟩).choose_spec
     have hwy:=(hw2 y hy1 ⟨u,huZ⟩).choose_spec;set wp:=(hw2 x hx1 ⟨u,huZ⟩).choose
     have _gl:(hw2 y hy1 ⟨u,huZ⟩).choose=wp:=by
      have:=congr_fun _fg.2.1 ⟨u,huZ⟩
      simp only[dif_pos hx1,dif_pos hy1] at this;exact this.symm
     rw[_gl] at hwy;rcases hwx.1 with⟨hc1,hc2⟩ | ⟨hb1,ha2⟩
     ·have h1nr : wp.1∈B₁\R₁:=_jP.mpr ⟨_jQ hc1,
       fun h=>(_jP.mp hc1).2 (_jS _ h)⟩
      have h2nr : wp.2∈B₁\R₁:=_jP.mpr ⟨_jQ hc2,
       fun h=>(_jP.mp hc2).2 (_jS _ h)⟩
      have h2z : x wp.2 z=y wp.2 z:=_fs wp.2 h2nr z hzA
      have hst : x wp.1 (y wp.2 z)=y wp.1 (y wp.2 z):=by
       by_cases htA : y wp.2 z∈A
       ·exact _fs wp.1 h1nr _ htA
       ·by_cases htB : y wp.2 z∈B₀
        ·exact _dk wp.1 (_jP.mp h1nr).1 _ htB
        ·exact _dR wp.1 (_jP.mp h1nr).1 _
          (_jP.mpr ⟨_j3.mpr htA,htB⟩)
      have hex : x wp.1 wp.2=u:=hwx.2;have hey : y wp.1 wp.2=u:=hwy.2
      calc
       x u z=x (x wp.1 wp.2) z:=by rw[hex]
       _=y (y wp.1 wp.2) z:=by rw[hsx.1,h2z,hst,← hsy.1]
       _=y u z:=by rw[hey]
     ·have h2z : x wp.2 z=y wp.2 z:=_cU wp.2 ha2
      have h2zB : y wp.2 z∈B₀:=hsy.2.2.1 ▸ _jR.mpr
       ⟨(wp.2,z),_jO.mpr ⟨(_jP.mp ha2).1,hzA⟩,rfl⟩
      have hex : x wp.1 wp.2=u:=hwx.2;have hey : y wp.1 wp.2=u:=hwy.2
      calc
       x u z=x (x wp.1 wp.2) z:=by rw[hex]
       _=y (y wp.1 wp.2) z:=by rw[hsx.1,h2z,_dk wp.1 hb1 _ h2zB,← hsy.1]
       _=y u z:=by rw[hey]
    ·exact _cU u (_jP.mpr ⟨hu,huZ⟩)
   refine hcf.uniq x hxF y hyF _fs _dz fun u hu z hz=>?_
   by_cases hzZ : z∈ZC
   ·have hwx:=(hw3 x hx1 ⟨z,hzZ⟩).choose_spec
    have hwy:=(hw3 y hy1 ⟨z,hzZ⟩).choose_spec;set wp:=(hw3 x hx1 ⟨z,hzZ⟩).choose
    have _gl:(hw3 y hy1 ⟨z,hzZ⟩).choose=wp:=by
     have:=congr_fun _fg.2.2 ⟨z,hzZ⟩
     simp only[dif_pos hx1,dif_pos hy1] at this;exact this.symm
    rw[_gl] at hwy;have hux : x u wp.2=y u wp.2:=_jE u hu wp.2 hwx.2.1
    have huxB : y u wp.2∈B₀:=hsy.2.2.1 ▸ _jR.mpr
     ⟨(u,wp.2),_jO.mpr ⟨hu,(_jP.mp hwx.2.1).1⟩,rfl⟩
    have hex : x wp.2 wp.1=z:=hwx.2.2;have hey : y wp.2 wp.1=z:=hwy.2.2
    calc
     x u z=x u (x wp.2 wp.1):=by rw[hex]
     _=y u (y wp.2 wp.1):=by rw[← hsx.1,hux,_ed _ huxB wp.1 hwx.1,hsy.1]
     _=y u z:=by rw[hey]
   ·exact _jE u hu z (_jP.mpr ⟨hz,hzZ⟩)
  ·rcases _jN.mp hop with⟨hop3,hopBd⟩
   have _c6 : op∈F:=(_jN.mp (_jN.mp
    (_jN.mp hop3).1).1).1
   have hso:=hcf.mem op _c6
   obtain⟨_,_,hcell,_⟩:=_I hso.1 h3s.1 hso.2.2.1 h3s.2.2.1
    hso.2.2.2.2.2.2.2.2.2 h3s.2.2.2.2.2.2.2.2.2 (hcf.agree op _c6 op₃ hop₃F).2.2.2.2 hopBd
   rcases _jO.mp hp with⟨h1,h2⟩
   exact hcell p.1 (_jQ (_jQ h1))
    p.2 (_jQ (_jQ h2))
  ·obtain⟨_,_,_,hle⟩:=_I h3s.1 h3s.1 h3s.2.2.1 h3s.2.2.1
    h3s.2.2.2.2.2.2.2.2.2 h3s.2.2.2.2.2.2.2.2.2
    (fun _ _=>rfl) (fun _ _=>rfl)
   rcases _jO.mp hp with⟨h1,h2⟩
   exact hcf.cards.1 ▸ hle p.1 (_jQ (_jQ h1))
    p.2 (_jQ (_jQ h2))
 ·
  set d₁:=IntKept.card - kept;have hik : IntKept.card=kept+d₁:=by omega
  rw[mul_comm,hik,pow_add,mul_assoc];refine _kq ((P.m₁ - P.d)^kept) ?_
  calc
   (P.m₁ - P.d)^d₁*P.m₁^Bdr.card
    ≤ P.m₁^d₁*P.m₁^Bdr.card :=
     _kr _ (_kv (_kt _ _) d₁)
   _=P.m₁^(d₁+Bdr.card):=(pow_add _ _ _).symm
   _ ≤ P.m₁^(a^2 - omitA - kept):=_kw hm1 (by omega)
lemma _ci {N:ℕ}{P : SmallParams}{F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hid:∀ op∈F,P.q≤14*(_aq op A).card) :
  let a:=N - P.m₁ - P.q;let k:=(P.q+13)/14;let pL:=P.m₁+P.r₁+P.wL+1
  F.card≤2^P.q*2^(k*a)*pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁^(a^2):=by
 classical
 intro a k pL;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀
 have _cH:∀ op∈F,∃ U⊆B₁\R₁,U.card=k ∧
   ∀ u∈U,a/3≤(A.filter fun x=>op u x=x).card:=fun op hop=>by
  have hk : k≤(_aq op A).card:=by have:=hid op hop;omega
  obtain⟨U,hU,hUc⟩:=exists_subset_card_eq hk;have hs:=hcf.mem op hop
  refine⟨U,hU.trans ((_jV _ _).trans fun u hu=>by
   rcases _jP.mp hu with⟨h1,h2⟩
   exact Finset.mem_sdiff.mpr ⟨by simpa[_C,hs.2.2.1,B₁] using h1,
    fun h=>h2 (_jS _ (hs.2.2.2.1.symm ▸ h))⟩),hUc,
   fun u hu=>by simpa[hcf.cards.2.2.2.2.2.2.2.2] using (mem_filter.mp (hU hu)).2⟩
 let Uof:=fun op=>if h : op∈F then (_cH op h).choose else ∅
 rw[mul_assoc (2^P.q),mul_assoc (2^P.q)]
 refine _b F Uof (2^P.q) _
  ((_q F B₁ Uof fun op hop=>by
   dsimp only[Uof];rw[dif_pos hop];exact (_cH op hop).choose_spec.1.trans _jQ).trans
   (by rw[hcf.cards.2.1]))
  fun op₀ hop₀=>?_
 set U₀:=(_cH op₀ hop₀).choose;have hU0:=(_cH op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>Uof op=U₀
 have _dw:(F₁.image fun op (p : {p // p∈U₀×ˢA})=>_ag op p.1).card ≤
   2^(k*a)*pL^(k*a - k*(a/3)):=by
  have hka:(U₀×ˢA).card=k*a:=by
   rw[card_product,hU0.2.1,hcf.cards.2.2.2.2.2.2.2.2]
  have h:=_ao F₁ (U₀×ˢA) _ag
   (fun _=>PalL) (fun _=>{none}) pL 1 (k*(a/3))
   (by dsimp[pL];omega)
   (by rw[hka];exact Nat.mul_le_mul_left k (Nat.div_le_self a 3))
   (fun op hop=>by
    rcases _jN.mp hop with⟨_c6,hUeq⟩
    have heq:(_cH op _c6).choose=U₀:=by simpa[Uof,dif_pos _c6] using hUeq
    let J:=(U₀×ˢA).filter fun p=>op p.1 p.2=p.2
    have hJc : k*(a/3)≤J.card:=by
     have hJeq : J=U₀.biUnion fun u=>(A.filter fun x=>op u x=x).map
       ⟨fun x=>(u,x),fun _ _ h=>(Prod.mk.inj h).2⟩:=by
      ext ⟨u,x⟩
      simp only[J,mem_filter,mem_product,mem_biUnion,
       Finset.mem_map]
      constructor
      ·rintro⟨⟨hu,hx⟩,he⟩;exact⟨u,hu,x,⟨hx,he⟩,rfl⟩
      ·rintro⟨u',hu',x',⟨hx',he'⟩,hmk⟩
       rcases Prod.mk.inj hmk with⟨rfl,rfl⟩;exact⟨⟨hu',hx'⟩,he'⟩
     rw[hJeq,card_biUnion fun u₁ _ u₂ _ hne=>Finset.disjoint_left.mpr fun p h1 h2
      => by
      simp only[Finset.mem_map] at h1 h2;rcases h1 with⟨_,_,rfl⟩;rcases h2 with⟨_,_,e⟩
      exact hne (Prod.mk.inj e.symm).1]
     calc
      k*(a/3) = ∑ _u∈U₀,(a/3):=by rw[sum_const,smul_eq_mul,hU0.2.1]
      _ ≤ ∑ u∈U₀,_:=_j1 fun u hu=>by
        rw[card_map];exact (_cH op _c6).choose_spec.2.2 u (heq.symm ▸ hu)
    exact⟨J,_jV _ _,hJc,
     fun p hp=>by simp[_ag,(mem_filter.mp hp).2],
     fun p hp _e1=>by
      rcases _jO.mp hp with⟨hu,hx⟩
      have _:=_e1;exact hPalL_m op _c6 p.1 (_jP.mp (hU0.1 hu)).1 p.2 hx⟩)
   (fun _ _=>hPalL_c) (fun _ _=>by simp)
  simpa[hka] using h
 have hku : k ≤ P.q - P.r₁:=by
  have:=card_le_card hU0.1
  rwa [hU0.2.1,card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1] at this
 have _gF:(k*a - k*(a/3))+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a - k*(a/3):=by
  have h1 : k*(a/3) ≤ k*a:=_kq k (Nat.div_le_self a 3)
  have h2 : k*a+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a:=by
   rw[← Nat.add_mul,Nat.add_sub_of_le hku]
  omega
 refine le_trans ?_ (le_of_eq (show
  (2^(k*a)*pL^(k*a - k*(a/3))) *
   (pL^((P.q - P.r₁ - k)*a)*P.m₁^(a^2))=_ by
  rw[← _gF,pow_add];ring))
 have _dd:(F.filter fun op=>Uof op=Uof op₀)=F₁ :=
  filter_congr fun _ _=>by dsimp only[Uof];rw[dif_pos hop₀]
 rw[_dd]
 refine _b F₁ (fun op (p : {p // p∈U₀×ˢA})=>_ag op p.1) _ _
  _dw fun op₁ hop₁=>?_
 set F₂:=F₁.filter fun op =>
  (fun p : {p // p∈U₀×ˢA}=>_ag op p.1)=fun p=>_ag op₁ p.1
 refine (_c F₂ (((B₁\R₁)\U₀)×ˢA) _ag (fun _=>PalL) pL
  (P.m₁^(a^2))
  (fun op hop p hp=>hPalL_m op (_jN.mp (_jN.mp hop).1).1
   p.1 (_jQ (_jQ (_jO.mp hp).1))
   p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ _=>?_).trans
  (by rw[card_product,card_sdiff_of_subset hU0.1,
    card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hU0.2.1,
    hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable]
 refine _0 hcf
  (fun op h=>(_jN.mp (_jN.mp (_jN.mp h).1).1).1)
  fun x hx y hy u hu z hz=>?_
 by_cases huU : u∈U₀
 ·have h1:=(_jN.mp (_jN.mp hx).1).2
  have h2:=(_jN.mp (_jN.mp hy).1).2;exact _L (congr_fun (h1.trans h2.symm) ⟨(u,z),_jO.mpr ⟨huU,hz⟩⟩)
 ·have hp:(u,z)∈((B₁\R₁)\U₀)×ˢA :=
   _jO.mpr ⟨_jP.mpr ⟨hu,huU⟩,hz⟩
  exact _L (((_jN.mp hx).2 _ hp).trans
   ((_jN.mp hy).2 _ hp).symm)
lemma _cc {N:ℕ}{P : SmallParams}{F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hlow:∀ op∈F,P.q≤14*(_ah op A).card) :
  let a:=N - P.m₁ - P.q;let k:=(P.q+13)/14;let pL:=P.m₁+P.r₁+P.wL+1
  F.card≤2^P.q*2^(k*a)*(P.r₁+P.wL+1)^(k*(a/3)) *
   pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁^(a^2):=by
 classical
 intro a k pL;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);let PalQ:Finset (Option (Fin N)):=insert none ((R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf
 have _hT : PalQ.card ≤ P.r₁+P.wL+1:=by
  refine (_j7 _ _).trans ?_
  have c1:=_jZ (f:=(some:Fin N → Option (Fin N))) (s:=R₁∪WL);have u1:=_jU R₁ WL;have hc:=hcf.cards;omega
 set B₁:=Aᶜ\B₀
 have _cH:∀ op∈F,∃ U⊆B₁\R₁,U.card=k ∧
   ∀ u∈U,a/3≤(A.filter fun x=>op u x∈R₁∪WL).card:=fun op hop=>by
  have hk : k≤(_ah op A).card:=by have:=hlow op hop;omega
  obtain⟨U,hU,hUc⟩:=exists_subset_card_eq hk;have hs:=hcf.mem op hop
  refine⟨U,hU.trans ((_jV _ _).trans (_jQ.trans fun u hu=>by
   rcases _jP.mp hu with⟨h1,h2⟩
   exact Finset.mem_sdiff.mpr ⟨by simpa[_C,hs.2.2.1,B₁] using h1,
    fun h=>h2 (_jS _ (hs.2.2.2.1.symm ▸ h))⟩)),hUc,
   fun u hu=>by
    simpa[hcf.cards.2.2.2.2.2.2.2.2,hs.2.2.2.1,hs.2.2.2.2.2.2.1] using
     (_jN.mp (hU hu)).2⟩
 let Uof:=fun op=>if h : op∈F then (_cH op h).choose else ∅
 rw[mul_assoc (2^P.q),mul_assoc (2^P.q),mul_assoc (2^P.q)]
 refine _b F Uof (2^P.q) _
  ((_q F B₁ Uof fun op hop=>by
   dsimp only[Uof];rw[dif_pos hop];exact (_cH op hop).choose_spec.1.trans _jQ).trans
   (by rw[hcf.cards.2.1]))
  fun op₀ hop₀=>?_
 set U₀:=(_cH op₀ hop₀).choose;have hU0:=(_cH op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>Uof op=U₀
 have hka:(U₀×ˢA).card=k*a:=by
  rw[card_product,hU0.2.1,hcf.cards.2.2.2.2.2.2.2.2]
 have _dw:(F₁.image fun op (p : {p // p∈U₀×ˢA})=>_ag op p.1).card ≤
   2^(k*a)*((P.r₁+P.wL+1)^(k*(a/3))*pL^(k*a - k*(a/3))):=by
  have h:=_ao F₁ (U₀×ˢA) _ag
   (fun _=>PalL) (fun _=>PalQ) pL (P.r₁+P.wL+1) (k*(a/3))
   (by dsimp[pL];omega)
   (by rw[hka];exact Nat.mul_le_mul_left k (Nat.div_le_self a 3))
   (fun op hop=>by
    rcases _jN.mp hop with⟨_c6,hUeq⟩
    have heq:(_cH op _c6).choose=U₀:=by simpa[Uof,dif_pos _c6] using hUeq
    let J:=(U₀×ˢA).filter fun p=>op p.1 p.2∈R₁∪WL
    have hJc : k*(a/3)≤J.card:=by
     have hJeq : J=U₀.biUnion fun u=>(A.filter fun x=>op u x∈R₁∪WL).map
       ⟨fun x=>(u,x),fun _ _ h=>(Prod.mk.inj h).2⟩:=by
      ext ⟨u,x⟩
      simp only[J,mem_filter,mem_product,mem_biUnion,
       Finset.mem_map]
      constructor
      ·rintro⟨⟨hu,hx⟩,he⟩;exact⟨u,hu,x,⟨hx,he⟩,rfl⟩
      ·rintro⟨u',hu',x',⟨hx',he'⟩,hmk⟩
       rcases Prod.mk.inj hmk with⟨rfl,rfl⟩;exact⟨⟨hu',hx'⟩,he'⟩
     rw[hJeq,card_biUnion fun u₁ _ u₂ _ hne=>Finset.disjoint_left.mpr fun p h1 h2
      => by
      simp only[Finset.mem_map] at h1 h2;rcases h1 with⟨_,_,rfl⟩;rcases h2 with⟨_,_,e⟩
      exact hne (Prod.mk.inj e.symm).1]
     calc
      k*(a/3) = ∑ _u∈U₀,(a/3):=by rw[sum_const,smul_eq_mul,hU0.2.1]
      _ ≤ ∑ u∈U₀,_:=_j1 fun u hu=>by
        rw[card_map];exact (_cH op _c6).choose_spec.2.2 u (heq.symm ▸ hu)
    exact⟨J,_jV _ _,hJc,
     fun p hp=>by
      dsimp[_ag,PalQ];split_ifs
      ·exact _j9 _ _
      ·exact _j' (_jY _ (_jN.mp
       hp).2),
     fun p hp _e1=>by
      rcases _jO.mp hp with⟨hu,hx⟩
      have _:=_e1;exact hPalL_m op _c6 p.1 (_jP.mp (hU0.1 hu)).1 p.2 hx⟩)
   (fun _ _=>hPalL_c) (fun _ _=>_hT)
  simpa[hka] using h
 have hku : k ≤ P.q - P.r₁:=by
  have:=card_le_card hU0.1
  rwa [hU0.2.1,card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1] at this
 have _gF:(k*a - k*(a/3))+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a - k*(a/3):=by
  have h1 : k*(a/3) ≤ k*a:=_kq k (Nat.div_le_self a 3)
  have h2 : k*a+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a:=by
   rw[← Nat.add_mul,Nat.add_sub_of_le hku]
  omega
 refine le_trans ?_ (le_of_eq (show
  (2^(k*a)*((P.r₁+P.wL+1)^(k*(a/3))*pL^(k*a - k*(a/3)))) *
   (pL^((P.q - P.r₁ - k)*a)*P.m₁^(a^2))=_ by
  rw[← _gF,pow_add];ring))
 have _dd:(F.filter fun op=>Uof op=Uof op₀)=F₁ :=
  filter_congr fun _ _=>by dsimp only[Uof];rw[dif_pos hop₀]
 rw[_dd]
 refine _b F₁ (fun op (p : {p // p∈U₀×ˢA})=>_ag op p.1) _ _
  _dw fun op₁ _=>?_
 set F₂:=F₁.filter fun op =>
  (fun p : {p // p∈U₀×ˢA}=>_ag op p.1)=fun p=>_ag op₁ p.1
 refine (_c F₂ (((B₁\R₁)\U₀)×ˢA) _ag (fun _=>PalL) pL
  (P.m₁^(a^2))
  (fun op hop p hp=>hPalL_m op (_jN.mp (_jN.mp hop).1).1
   p.1 (_jQ (_jQ (_jO.mp hp).1))
   p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun _ _=>?_).trans
  (by rw[card_product,card_sdiff_of_subset hU0.1,
    card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hU0.2.1,
    hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable]
 refine _0 hcf
  (fun op h=>(_jN.mp (_jN.mp (_jN.mp h).1).1).1)
  fun x hx y hy u hu z hz=>?_
 by_cases huU : u∈U₀
 ·have h1:=(_jN.mp (_jN.mp hx).1).2
  have h2:=(_jN.mp (_jN.mp hy).1).2;exact _L (congr_fun (h1.trans h2.symm) ⟨(u,z),_jO.mpr ⟨huU,hz⟩⟩)
 ·have hp:(u,z)∈((B₁\R₁)\U₀)×ˢA :=
   _jO.mpr ⟨_jP.mpr ⟨hu,huU⟩,hz⟩
  exact _L (((_jN.mp hx).2 _ hp).trans
   ((_jN.mp hy).2 _ hp).symm)
lemma _ch {N:ℕ} (hN : 1≤N) {P : SmallParams} (ha3 : 3≤N - P.m₁ - P.q)
  {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hr2s:∀ op∈F,P.q≤14*(_an op A).card) :
  let a:=N - P.m₁ - P.q;let z₀:=((P.q+13)/14+2)/3;let pL:=P.m₁+P.r₁+P.wL+1
  F.card≤2^P.q*N^z₀*pL^((P.q - P.r₁)*a - z₀*(a/3))*P.m₁^(a^2):=by
 classical
 intro a z₀ pL;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀
 have _cH:∀ op∈F,∃ Z⊆B₁\R₁,Z.card=z₀ ∧
   ∀ v∈Z,∃ u∈(B₁\R₁)\Z,op v u=v ∧
    a/3≤(A.filter fun x=>op u x∈B₀).card:=fun op hop=>by
  have hs:=hcf.mem op hop
  have _fY : _J op A⊆B₁\R₁:=_jQ.trans fun u hu=>by
   rcases _jP.mp hu with⟨h1,h2⟩
   exact Finset.mem_sdiff.mpr ⟨by simpa[_C,hs.2.2.1,B₁] using h1,
    fun h=>h2 (_jS _ (hs.2.2.2.1.symm ▸ h))⟩
  have hw:∀ v∈_an op A,∃ u,u∈_J op A∧u≠v∧op v u=v :=
   fun v hv=>(_jN.mp hv).2
  let f:Fin N → Fin N:=fun v=>if hv : v∈_an op A then (hw v hv).choose else v
  obtain⟨Z',hZ'sub,hZ'c,hZ'i⟩:=_M f (_an op A) fun v hv=>by
   have heq : f v=(hw v hv).choose:=dif_pos hv;exact heq ▸ (hw v hv).choose_spec.2.1
  have hzle : z₀ ≤ Z'.card:=by have:=hr2s op hop;omega
  obtain⟨Z,hZZ',hZc⟩:=exists_subset_card_eq hzle
  refine⟨Z,(hZZ'.trans hZ'sub).trans ((_jV _ _).trans
   (_jQ.trans _fY)),hZc,fun v hv=>?_⟩
  have hvS:=hZ'sub (hZZ' hv);have hsp:=(hw v hvS).choose_spec
  have hi:(hw v hvS).choose∉Z:=fun h =>
   hZ'i v (hZZ' hv) (by rw[show f v=(hw v hvS).choose from dif_pos hvS];exact hZZ' h)
  refine⟨(hw v hvS).choose,_jP.mpr ⟨_fY hsp.1,hi⟩,hsp.2.2,?_⟩
  have hge:=_bV (hcf.cards.2.2.2.2.2.2.2.2.symm ▸ ha3) hsp.1
  rwa [hcf.cards.2.2.2.2.2.2.2.2,hs.2.2.1] at hge
 let Zof:=fun op=>if h : op∈F then (_cH op h).choose else ∅
 rw[mul_assoc (2^P.q),mul_assoc (2^P.q)]
 refine _b F Zof (2^P.q) _
  ((_q F B₁ Zof fun op hop=>by
   dsimp only[Zof];rw[dif_pos hop];exact (_cH op hop).choose_spec.1.trans _jQ).trans
   (by rw[hcf.cards.2.1]))
  fun op₀ hop₀=>?_
 set Z:=(_cH op₀ hop₀).choose;have hZ0:=(_cH op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>Zof op=Z
 have _cX:∀ op∈F₁,∀ v : {v // v∈Z},
   ∃ u∈(B₁\R₁)\Z,op v.1 u=v.1∧a/3≤(A.filter fun x=>op u x∈B₀).card:=by
  intro op hop v;rcases _jN.mp hop with⟨_c6,hZeq⟩
  have heq:(_cH op _c6).choose=Z:=by simpa[Zof,dif_pos _c6] using hZeq
  have hsp:=(_cH op _c6).choose_spec;rw[heq] at hsp;exact hsp.2.2 v.1 v.2
 let uOf:(Fin N → Fin N → Fin N)→({v // v∈Z} → Fin N):=fun op v =>
  if h : op∈F₁ then (_cX op h v).choose else ⟨0,hN⟩
 rw[mul_assoc]
 have _dd:(F.filter fun op=>Zof op=Zof op₀)=F₁ :=
  filter_congr fun _ _=>by dsimp only[Zof];rw[dif_pos hop₀]
 rw[_dd]
 refine _b F₁ uOf (N^z₀) _
  ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
   (by rw[card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,hZ0.2.1])) fun op₁ _=>?_
 set F₂:=F₁.filter fun op=>uOf op=uOf op₁
 have hzu : z₀ ≤ P.q - P.r₁:=by
  have:=card_le_card hZ0.1
  rwa [hZ0.2.1,card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1] at this
 have _gF:(P.q - P.r₁ - z₀)*a+z₀*(a - a/3)=(P.q - P.r₁)*a - z₀*(a/3):=by
  have h1 : z₀*(a - a/3)=z₀*a - z₀*(a/3):=Nat.mul_sub _ _ _;have h2 : z₀*(a/3) ≤ z₀*a:=_kq z₀ (Nat.div_le_self a 3)
  have h3:(P.q - P.r₁ - z₀)*a+z₀*a=(P.q - P.r₁)*a:=by
   rw[← Nat.add_mul,sub_add_cancel hzu]
  omega
 rw[← _gF,pow_add,mul_assoc]
 refine (_c F₂ (((B₁\R₁)\Z)×ˢA) _ag (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_jN.mp (_jN.mp hop).1).1
   p.1 (_jQ (_jQ (_jO.mp hp).1))
   p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ hop₂=>?_).trans
  (by rw[card_product,card_sdiff_of_subset hZ0.1,
    card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hZ0.2.1,
    hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable (s:=F₂)];set F₃:=F₂.filter fun op=>∀ p∈((B₁\R₁)\Z)×ˢA,_ag op p=_ag op₂ p;have _go : op₂∈F₁:=(_jN.mp hop₂).1
 let Irem:Finset (Fin N×Fin N):=Z.attach.biUnion fun v =>
  (A.filter fun x=>op₂ (uOf op₂ v) x∉B₀).map
   ⟨fun x=>(v.1,x),fun _ _ h=>(Prod.mk.inj h).2⟩
 have _h0 : Irem.card ≤ z₀*(a - a/3):=by
  refine card_biUnion_le.trans ?_
  calc
   ∑ v∈Z.attach,_ ≤ ∑ _v∈Z.attach,(a - a/3):=_j1 fun v _=>by
     rw[card_map]
     have hadd:=_j8 (s:=A)
      (fun x=>op₂ (uOf op₂ v) x∈B₀)
     have hge : a/3≤(A.filter fun x=>op₂ (uOf op₂ v) x∈B₀).card:=by
      have:=(_cX op₂ _go v).choose_spec.2.2
      simpa[uOf,dif_pos _go] using this
     rw[hcf.cards.2.2.2.2.2.2.2.2] at hadd;omega
   _=z₀*(a - a/3):=by rw[sum_const,smul_eq_mul,card_attach,hZ0.2.1]
 refine (_c F₃ Irem _ag (fun _=>PalL) pL (P.m₁^(a^2))
  (fun op hop p hp=>by
   simp only[Irem,mem_biUnion,Finset.mem_map] at hp;rcases hp with⟨v,_,x,hx,rfl⟩
   exact hPalL_m op (_jN.mp (_jN.mp
    (_jN.mp hop).1).1).1 v.1 (_jP.mp (hZ0.1 v.2)).1 x
     (_jN.mp hx).1)
  (fun _ _=>hPalL_c) fun _ _=>?_).trans
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp[pL];omega) _h0))
 rw[filter_congr_decidable]
 refine _0 hcf
  (fun op h=>(_jN.mp (_jN.mp (_jN.mp
   (_jN.mp h).1).1).1).1)
  fun x hx y hy v hv z hz=>?_
 rcases _jN.mp hx with⟨hx3,hxI⟩
 rcases _jN.mp hy with⟨hy3,hyI⟩
 by_cases hvZ : v∈Z
 ·have hx1 : x∈F₁:=(_jN.mp (_jN.mp hx3).1).1
  have hy1 : y∈F₁:=(_jN.mp (_jN.mp hy3).1).1;set u:=uOf op₂ ⟨v,hvZ⟩
  have _gP : u∈(B₁\R₁)\Z:=by
   simpa[u,uOf,dif_pos _go] using (_cX op₂ _go ⟨v,hvZ⟩).choose_spec.1
  have hux : x u z=op₂ u z:=_L
   ((_jN.mp hx3).2 (u,z) (_jO.mpr ⟨_gP,hz⟩))
  have huy : y u z=op₂ u z:=_L
   ((_jN.mp hy3).2 (u,z) (_jO.mpr ⟨_gP,hz⟩))
  by_cases hB : op₂ u z∈B₀
  ·have hxu:(_cX x hx1 ⟨v,hvZ⟩).choose=u:=by
    have h1:=(_jN.mp (_jN.mp hx3).1).2;have h2:=(_jN.mp hop₂).2
    have:=congr_fun (h1.trans h2.symm) ⟨v,hvZ⟩
    simp only[uOf,dif_pos hx1] at this;exact this
   have hyu:(_cX y hy1 ⟨v,hvZ⟩).choose=u:=by
    have h1:=(_jN.mp (_jN.mp hy3).1).2;have h2:=(_jN.mp hop₂).2
    have:=congr_fun (h1.trans h2.symm) ⟨v,hvZ⟩
    simp only[uOf,dif_pos hy1] at this;exact this
   have hxvu : x v u=v:=hxu ▸ (_cX x hx1 ⟨v,hvZ⟩).choose_spec.2.1;have hyvu : y v u=v:=hyu ▸ (_cX y hy1 ⟨v,hvZ⟩).choose_spec.2.1;have hxF:=(_jN.mp hx1).1;have hyF:=(_jN.mp hy1).1
   calc
    x v z=x (x v u) z:=by rw[hxvu]
    _=y (y v u) z:=by
      rw[(hcf.mem x hxF).1,hux,
       (hcf.agree x hxF y hyF).1 v (_jP.mp hv).1 _ hB,
       ← huy,← (hcf.mem y hyF).1]
    _=y v z:=by rw[hyvu]
  ·have hp:(v,z)∈Irem:=mem_biUnion.mpr ⟨⟨v,hvZ⟩,mem_attach _ _,
    Finset.mem_map.mpr ⟨z,_jN.mpr ⟨hz,hB⟩,rfl⟩⟩
   exact _L ((hxI _ hp).trans (hyI _ hp).symm)
 ·have hp:(v,z)∈((B₁\R₁)\Z)×ˢA :=
   _jO.mpr ⟨_jP.mpr ⟨hv,hvZ⟩,hz⟩
  exact _L (((_jN.mp hx3).2 _ hp).trans
   ((_jN.mp hy3).2 _ hp).symm)
lemma _cm {N:ℕ} (hN : 1≤N) {P : SmallParams}
  {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hel:∀ op∈F,P.q≤14*(_bj op A).card ∧
   ∀ u∈_J op A,(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth) :
  let a:=N - P.m₁ - P.q;let k:=(P.q+13)/14;let pL:=P.m₁+P.r₁+P.wL+1
  F.card≤2^P.q*N^k*(P.m₁/Mth+P.r₁+P.wL+1)^(k*a) *
   pL^((P.q - P.r₁ - k)*a)*P.m₁^(a^2):=by
 classical
 intro a k pL;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀
 have _cH:∀ op∈F,∃ E⊆B₁\R₁,E.card=k ∧
   ∀ v∈E,∃ u∈B₁,op u v=v∧(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth:=by
  intro op hop;have hs:=hcf.mem op hop
  obtain⟨E,hE,hEc⟩:=exists_subset_card_eq (show k≤(_bj op A).card by
   have:=(hel op hop).1;omega)
  refine⟨E,hE.trans ((_jV _ _).trans (_jQ.trans
   (_jQ.trans fun u hu=>by
    rcases _jP.mp hu with⟨h1,h2⟩
    exact Finset.mem_sdiff.mpr ⟨by simpa[_C,hs.2.2.1,B₁] using h1,
     fun h=>h2 (_jS _ (hs.2.2.2.1.symm ▸ h))⟩))),hEc,fun v hv=>?_⟩
  rcases (_jN.mp (hE hv)).2 with⟨u,hu,huv⟩
  exact⟨u,by simpa[_C,hs.2.2.1,B₁] using sdiff_subset (sdiff_subset hu),
   huv,(hel op hop).2 u hu⟩
 let Eof:=fun op=>if h : op∈F then (_cH op h).choose else ∅
 rw[mul_assoc (2^P.q),mul_assoc (2^P.q),mul_assoc (2^P.q)]
 refine _b F Eof (2^P.q) _
  ((_q F B₁ Eof fun op hop=>by
   dsimp only[Eof];rw[dif_pos hop];exact (_cH op hop).choose_spec.1.trans _jQ).trans
   (by rw[hcf.cards.2.1]))
  fun op₀ hop₀=>?_
 set E:=(_cH op₀ hop₀).choose;have hE0:=(_cH op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>Eof op=E
 have _cX:∀ op∈F₁,∀ v : {v // v∈E},
   ∃ u∈B₁,op u v.1=v.1∧(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth:=by
  intro op hop v;rcases _jN.mp hop with⟨_c6,hEeq⟩
  have heq:(_cH op _c6).choose=E:=by simpa[Eof,dif_pos _c6] using hEeq
  exact (_cH op _c6).choose_spec.2.2 v.1 (heq.symm ▸ v.2)
 let uOf:(Fin N → Fin N → Fin N)→({v // v∈E} → Fin N):=fun op v =>
  if h : op∈F₁ then (_cX op h v).choose else ⟨0,hN⟩
 rw[mul_assoc (N^k),mul_assoc (N^k)]
 have _dd:(F.filter fun op=>Eof op=Eof op₀)=F₁ :=
  filter_congr fun _ _=>by dsimp only[Eof];rw[dif_pos hop₀]
 rw[_dd]
 refine _b F₁ uOf (N^k) _
  ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
   (by rw[card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,hE0.2.1])) fun op₁ hop₁=>?_
 set F₂:=F₁.filter fun op=>uOf op=uOf op₁
 let PalE:Fin N×Fin N → Finset (Option (Fin N)):=fun p =>
  if hv : p.1∈E then
   insert none (((B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b=b)∪R₁∪WL).image some)
  else PalL
 have _hU:∀ p∈E×ˢA,(PalE p).card ≤ P.m₁/Mth+P.r₁+P.wL+1:=fun p hp=>by
  have hv:=(_jO.mp hp).1;simp only[PalE,dif_pos hv];refine (_j7 _ _).trans ?_
  have c1:=_jZ (f:=(some:Fin N → Option (Fin N)))
   (s:=(B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b=b)∪R₁∪WL)
  have u1:=_jU ((B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b=b)∪R₁) WL;have u2:=_jU (B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b=b) R₁
  have hfx:(B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b=b).card ≤ P.m₁/Mth:=by
   simpa[uOf,dif_pos hop₁] using (_cX op₁ hop₁ ⟨p.1,hv⟩).choose_spec.2.2
  have hc:=hcf.cards;omega
 rw[mul_assoc]
 refine (_c F₂ (E×ˢA) _ag PalE _ _
  (fun op hop p hp=>by
   rcases _jN.mp hop with⟨_dg,hu⟩
   have _c6:=(_jN.mp _dg).1;rcases _jO.mp hp with⟨hv,hx⟩
   simp only[PalE,dif_pos hv];have hm:=hPalL_m op _c6 p.1 (_jP.mp (hE0.1 hv)).1 p.2 hx;rcases _j5.mp hm with h | h
   ·rw[h];exact mem_insert_self _ _
   ·rcases _jR.mp h with⟨w,hw,heqw⟩
    refine _j' (_jR.mpr ⟨w,?_,heqw⟩)
    have hws : op p.1 p.2=w:=by
     dsimp[_ag] at heqw;split_ifs at heqw;exact Option.some.inj heqw.symm
    simp only[mem_union] at hw ⊢;rcases hw with (hB | hR) | hW
    ·left;left;refine _jN.mpr ⟨hB,?_⟩
     set u:=uOf op₁ ⟨p.1,hv⟩
     have hueq:(_cX op _dg ⟨p.1,hv⟩).choose=u:=by
      have:=congr_fun hu ⟨p.1,hv⟩;simp only[uOf,dif_pos _dg] at this;exact this
     have hsp:=(_cX op _dg ⟨p.1,hv⟩).choose_spec;rw[hueq] at hsp
     rw[← (hcf.agree op _c6 op₁ (mem_filter.mp hop₁).1).1 u hsp.1 w hB,
      ← hws,← (hcf.mem op _c6).1,hsp.2.1]
    ·exact Or.inl (Or.inr hR)
    ·exact Or.inr hW)
  _hU fun op₂ _=>?_).trans
  (by rw[card_product,hE0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable (s:=F₂)];set F₃:=F₂.filter fun op=>∀ p∈E×ˢA,_ag op p=_ag op₂ p
 refine (_c F₃ (((B₁\R₁)\E)×ˢA) _ag (fun _=>PalL) pL
  (P.m₁^(a^2))
  (fun op hop p hp=>hPalL_m op (_jN.mp (_jN.mp
   (_jN.mp hop).1).1).1
   p.1 (_jQ (_jQ (_jO.mp hp).1))
   p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun _ _=>?_).trans
  (by rw[card_product,card_sdiff_of_subset hE0.1,
    card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hE0.2.1,
    hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable]
 refine _0 hcf
  (fun op h=>(_jN.mp (_jN.mp (_jN.mp
   (_jN.mp h).1).1).1).1)
  fun x hx y hy u hu z hz=>?_
 by_cases huE : u∈E
 ·have hp:(u,z)∈E×ˢA:=_jO.mpr ⟨huE,hz⟩
  exact _L (((_jN.mp (_jN.mp hx).1).2 _ hp).trans
   ((_jN.mp (_jN.mp hy).1).2 _ hp).symm)
 ·have hp:(u,z)∈((B₁\R₁)\E)×ˢA :=
   _jO.mpr ⟨_jP.mpr ⟨hu,huE⟩,hz⟩
  exact _L (((_jN.mp hx).2 _ hp).trans
   ((_jN.mp hy).2 _ hp).symm)
lemma _cl {N:ℕ} (hN : 1≤N) {P : SmallParams} (_hm1 : 1≤P.m₁)
  {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hsL:∀ op∈F,P.q≤14*(_bb op A).card ∧
   ∀ u∈_J op A,(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth) :
  let a:=N - P.m₁ - P.q;let s₀:=(P.q+13)/14;let ts:=s₀*a;let pL:=P.m₁+P.r₁+P.wL+1
  F.card ≤ N^s₀*N^s₀*pL^((P.q - P.r₁)*a) *
   (max 1 (P.m₁/Mth))^ts*P.m₁^(a^2 - ts):=by
 classical
 intro a s₀ ts pL;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀
 have _cH:∀ op∈F,∃ Y⊆A,Y.card=s₀ ∧
   ∀ y∈Y,∃ u∈B₁,op u y=y∧(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth:=by
  intro op hop;have hs:=hcf.mem op hop
  obtain⟨Y,hY,hYc⟩:=exists_subset_card_eq (show s₀≤(_bb op A).card by
   have:=(hsL op hop).1;omega)
  refine⟨Y,hY.trans ((_jV _ _).trans _jQ),hYc,fun y hy=>?_⟩
  rcases (_jN.mp (hY hy)).2 with⟨u,hu,huy⟩
  exact⟨u,by simpa[_C,hs.2.2.1,B₁] using sdiff_subset (sdiff_subset hu),
   huy,(hsL op hop).2 u hu⟩
 let Yof:=fun op=>if h : op∈F then (_cH op h).choose else ∅
 rw[mul_assoc (N^s₀),mul_assoc (N^s₀),mul_assoc (N^s₀)]
 refine _b F Yof (N^s₀) _
  (_B F Yof s₀ fun op hop=>by
   dsimp only[Yof];rw[dif_pos hop];exact (_cH op hop).choose_spec.2.1)
  fun op₀ hop₀=>?_
 set Y:=(_cH op₀ hop₀).choose;have hY0:=(_cH op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>Yof op=Y
 have _cX:∀ op∈F₁,∀ y : {y // y∈Y},
   ∃ u∈B₁,op u y.1=y.1∧(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth:=by
  intro op hop y;rcases _jN.mp hop with⟨_c6,hYeq⟩
  have heq:(_cH op _c6).choose=Y:=by simpa[Yof,dif_pos _c6] using hYeq
  exact (_cH op _c6).choose_spec.2.2 y.1 (heq.symm ▸ y.2)
 let uOf:(Fin N → Fin N → Fin N)→({y // y∈Y} → Fin N):=fun op y =>
  if h : op∈F₁ then (_cX op h y).choose else ⟨0,hN⟩
 rw[mul_assoc (N^s₀),mul_assoc (N^s₀)]
 have _dd:(F.filter fun op=>Yof op=Yof op₀)=F₁ :=
  filter_congr fun _ _=>by dsimp only[Yof];rw[dif_pos hop₀]
 rw[_dd]
 refine _b F₁ uOf (N^s₀) _
  ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
   (by rw[card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,hY0.2.1])) fun op₁ hop₁=>?_
 set F₂:=F₁.filter fun op=>uOf op=uOf op₁;rw[mul_assoc]
 refine (_c F₂ ((B₁\R₁)×ˢA) _ag (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_jN.mp (_jN.mp hop).1).1
   p.1 (_jQ (_jO.mp hp).1) p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun _ _=>?_).trans
  (by rw[card_product,card_sdiff_of_subset hcf.subs.1,
    hcf.cards.2.1,hcf.cards.2.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 set qS:=max 1 (P.m₁/Mth)
 let Pal:Fin N×Fin N → Finset (Fin N):=fun p =>
  if hy : p.1∈Y then B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hy⟩) b=b else B₀
 let Bf:Fin N×Fin N → ℕ:=fun p=>if p.1∈Y then qS else P.m₁
 rw[filter_congr_decidable (s:=F₂)]
 refine (_d _ (A×ˢA) (fun (op:Fin N → Fin N →
  Fin N) p=>op p.1 p.2) Pal Bf
  (fun x hx y hy hag=>?_) (fun op hop p hp=>?_) (fun p _=>?_)).trans ?_
 ·have hxF:=(_jN.mp (_jN.mp (_jN.mp hx).1).1).1
  have hyF:=(_jN.mp (_jN.mp (_jN.mp hy).1).1).1
  have hAA:∀ u∈A,∀ v∈A,x u v=y u v:=fun u hu v hv =>
   hag (u,v) (_jO.mpr ⟨hu,hv⟩)
  refine hcf.uniq x hxF y hyF (fun u hu z hz=>_L
   (((_jN.mp hx).2 (u,z) (_jO.mpr ⟨hu,hz⟩)).trans
    ((_jN.mp hy).2 (u,z) (_jO.mpr ⟨hu,hz⟩)).symm))
   (fun p hp=>?_) hAA
  have hfr:=(hcf.mem x hxF).2.2.2.2.2.2.2.2.2;rcases _jX.mp hp with h | h <;> rcases _jO.mp h with⟨h1,h2⟩
  ·refine hAA p.1 (union_subset hfr.1 (fun u hu=>?_) h1) p.2 h2
   rcases _jR.mp hu with⟨i,_,rfl⟩;exact (hfr.2.2.2.2.2.1 i).2.1
  ·refine hAA p.1 h1 p.2 (union_subset (fun u hu=>?_) hfr.2.2.1 h2)
   rcases _jR.mp hu with⟨i,_,rfl⟩;exact (hfr.2.2.2.2.1 i).1
 ·rcases _jN.mp (_jN.mp hop).1 with⟨_dg,hu⟩
  have _c6:=(_jN.mp _dg).1;rcases _jO.mp hp with⟨hy,hz⟩
  have hB : op p.1 p.2∈B₀:=(hcf.mem op _c6).2.2.1 ▸ _jR.mpr
   ⟨(p.1,p.2),_jO.mpr ⟨hy,hz⟩,rfl⟩
  dsimp[Pal];split_ifs with hyY
  ·refine _jN.mpr ⟨hB,?_⟩
   set u:=uOf op₁ ⟨p.1,hyY⟩
   have hueq:(_cX op _dg ⟨p.1,hyY⟩).choose=u:=by
    have:=congr_fun hu ⟨p.1,hyY⟩;simp only[uOf,dif_pos _dg] at this;exact this
   have hsp:=(_cX op _dg ⟨p.1,hyY⟩).choose_spec;rw[hueq] at hsp
   rw[← (hcf.agree op _c6 op₁ (mem_filter.mp hop₁).1).1 u hsp.1 _ hB,
    ← (hcf.mem op _c6).1,hsp.2.1]
  ·exact hB
 ·dsimp[Pal,Bf];split_ifs with hyY
  ·have hfx:(B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hyY⟩) b=b).card ≤ P.m₁/Mth:=by
    simpa[uOf,dif_pos hop₁] using (_cX op₁ hop₁ ⟨p.1,hyY⟩).choose_spec.2.2
   exact hfx.trans (le_max_right _ _)
  ·exact hcf.cards.1.le
 ·have _c4 : A×ˢA=(Y×ˢA)∪((A\Y)×ˢA):=by
   ext ⟨u,v⟩;simp only[mem_product,mem_union,Finset.mem_sdiff]
   exact⟨fun⟨hu,hv⟩=>by by_cases h : u∈Y <;> tauto,
    fun h=>by rcases h with⟨hu,hv⟩ | ⟨⟨hu,_⟩,hv⟩;exacts [⟨hY0.1 hu,hv⟩,⟨hu,hv⟩]⟩
  have _c9 : Disjoint (Y×ˢA) ((A\Y)×ˢA):=_ka.mpr fun p h1 h2 =>
   (_jP.mp (_jO.mp h2).1).2 (_jO.mp h1).1
  rw[_c4,prod_union _c9]
  have p1 : ∏ p∈Y×ˢA,Bf p=qS^ts:=by
   calc
    ∏ p∈Y×ˢA,Bf p = ∏ _p∈Y×ˢA,qS :=
      prod_congr rfl fun p hp=>if_pos (_jO.mp hp).1
    _=qS^ts:=by rw[prod_const,card_product,hY0.2.1,
      hcf.cards.2.2.2.2.2.2.2.2]
  have p2 : ∏ p∈(A\Y)×ˢA,Bf p=P.m₁^(a^2 - ts):=by
   calc
    ∏ p∈(A\Y)×ˢA,Bf p = ∏ _p∈(A\Y)×ˢA,P.m₁ :=
      prod_congr rfl fun p hp =>
       if_neg (_jP.mp (_jO.mp hp).1).2
    _=P.m₁^(a^2 - ts):=by
      rw[prod_const,card_product,card_sdiff_of_subset hY0.1,
       hY0.2.1,hcf.cards.2.2.2.2.2.2.2.2,Nat.sub_mul,sq]
  rw[p1,p2]
lemma _b9 {N:ℕ} (hN : 1≤N) {P : SmallParams} (_hm1 : 1≤P.m₁)
  (ha3 : 3≤N - P.m₁ - P.q) {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (_ii:∀ op∈F,∃ u∈_J op A,P.m₁/Mth<(B₀.filter fun b=>op u b=b).card) :
  let a:=N - P.m₁ - P.q;let bd:=2*P.d+1;let tu:=(a/3 - bd)*(a - bd);let pL:=P.m₁+P.r₁+P.wL+1
  F.card ≤ N*pL^((P.q - P.r₁)*a) *
   (P.m₁ - P.m₁/Mth)^tu*P.m₁^(a^2 - tu):=by
 classical
 intro a bd tu pL;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀
 let uOf:(Fin N → Fin N → Fin N) → Fin N:=fun op =>
  if h : op∈F then (_ii op h).choose else ⟨0,hN⟩
 rw[show N*pL^((P.q - P.r₁)*a)*(P.m₁ - P.m₁/Mth)^tu*P.m₁^(a^2 - tu) =
  N*(pL^((P.q - P.r₁)*a)*((P.m₁ - P.m₁/Mth)^tu*P.m₁^(a^2 - tu))) by ring]
 refine _b F uOf N _
  ((card_le_card (t:=univ) (fun _ _=>mem_univ _)).trans (by simp))
  fun op₀ hop₀=>?_
 set us:=(_ii op₀ hop₀).choose;have hus0:=(_ii op₀ hop₀).choose_spec
 have _fy : us∈B₁\R₁:=by
  have hs:=hcf.mem op₀ hop₀;rcases _jP.mp (_jQ hus0.1) with⟨h1,h2⟩
  exact Finset.mem_sdiff.mpr ⟨by simpa[_C,hs.2.2.1,B₁] using h1,
   fun h=>h2 (_jS _ (hs.2.2.2.1.symm ▸ h))⟩
 set F₁:=F.filter fun op=>uOf op=us
 have _dd:(F.filter fun op=>uOf op=uOf op₀)=F₁ :=
  filter_congr fun _ _=>by dsimp only[uOf];rw[dif_pos hop₀]
 rw[_dd]
 refine (_c F₁ ((B₁\R₁)×ˢA) _ag (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_jN.mp hop).1
   p.1 (_jQ (_jO.mp hp).1) p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun op₁ hop₁=>?_).trans
  (by rw[card_product,card_sdiff_of_subset hcf.subs.1,
    hcf.cards.2.1,hcf.cards.2.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable (s:=F₁)];set F₂:=F₁.filter fun op=>∀ p∈(B₁\R₁)×ˢA,_ag op p=_ag op₁ p;let Bdr:=_aH A fr;have _fp:=(hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
 have _cN : Bdr⊆A×ˢA :=
  union_subset
   (product_subset_product_left (union_subset _fp.1 fun u hu=>by
    rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_fp.2.2.2.2.2.1 i).2.1))
   (product_subset_product_right (union_subset (fun u hu=>by
    rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_fp.2.2.2.2.1 i).1) _fp.2.2.1))
 let Ys:=(A.filter fun y=>op₁ us y∈B₀)\_l fr
 have hYs_c : a/3 - bd ≤ Ys.card:=by
  have _ek:=(_jN.mp hop₁).1
  have hus1 : us∈_J op₁ A:=by
   have heq:(_ii op₁ _ek).choose=us:=by
    simpa[uOf,dif_pos _ek] using (mem_filter.mp hop₁).2
   exact heq ▸ (_ii op₁ _ek).choose_spec.1
  have hge:=_bV (hcf.cards.2.2.2.2.2.2.2.2.symm ▸ ha3) hus1;rw[hcf.cards.2.2.2.2.2.2.2.2,(hcf.mem op₁ _ek).2.2.1] at hge;have hs:=le_card_sdiff (_l fr) (A.filter fun y=>op₁ us y∈B₀);have hbd:=_aa _fp;dsimp only[Ys];omega
 let IU:=Ys×ˢ(A\_h fr)
 have _gQ : tu ≤ IU.card:=by
  rw[card_product]
  have h2 : a - bd≤(A\_h fr).card:=by
   have hs:=le_card_sdiff (_h fr) A;have hbd:=_ab _fp;rw[hcf.cards.2.2.2.2.2.2.2.2] at hs;omega
  exact _ks hYs_c h2
 let Irest:=((A×ˢA)\Bdr)\IU
 have hsum_eq : Bdr.card+IU.card+Irest.card=a^2:=by
  have _h1 : IU⊆(A×ˢA)\Bdr:=fun p hp=>by
   rcases _jO.mp hp with⟨h1,h2⟩
   refine _jP.mpr ⟨_jO.mpr
    ⟨(_jN.mp (_jQ h1)).1,_jQ h2⟩,fun hb=>?_⟩
   rcases _jX.mp hb with h | h
   ·exact (_jP.mp h1).2 (_jO.mp h).1
   ·exact (_jP.mp h2).2 (_jO.mp h).2
  have h1:=_j6 _h1;have h2:=_j6 _cN;rw[card_product (s:=A) (t:=A),hcf.cards.2.2.2.2.2.2.2.2,← sq] at h2;have h1' : Irest.card+IU.card=((A×ˢA)\Bdr).card:=h1;have h2':((A×ˢA)\Bdr).card+Bdr.card=a^2:=h2;omega
 refine (_c F₂ Bdr (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
  ((P.m₁ - P.m₁/Mth)^IU.card*P.m₁^Irest.card)
  (fun op hop p hp=>by
   rcases _jO.mp (_cN hp) with⟨hx,hy⟩
   exact (hcf.mem op (_jN.mp (_jN.mp hop).1).1).2.2.1 ▸
    _jR.mpr ⟨(p.1,p.2),_jO.mpr ⟨hx,hy⟩,rfl⟩)
  (fun _ _=>hcf.cards.1.le) fun op₂ hop₂=>?_).trans ?_
 ·have _gn:=(_jN.mp (_jN.mp hop₂).1).1
  let Fib:Fin N×Fin N → Finset (Fin N):=fun p =>
   B₀.filter fun b=>op₂ us b=op₂ (op₁ us p.1) p.2
  let Pal:Fin N×Fin N → Finset (Fin N):=fun p=>if p∈IU then Fib p else B₀
  let Bf:Fin N×Fin N → ℕ:=fun p=>if p∈IU then P.m₁ - P.m₁/Mth else P.m₁
  rw[filter_congr_decidable (s:=F₂)]
  refine (_d _ (IU∪Irest)
   (fun (op:Fin N → Fin N → Fin N) p=>op p.1 p.2) Pal Bf
   (fun x hx y hy hag=>?_) (fun op hop p hp=>?_) (fun p _=>?_)).trans ?_
  ·rcases _jN.mp hx with⟨hx2,_gf⟩
   rcases _jN.mp hy with⟨hy2,_gd⟩
   have hxF:=(_jN.mp (_jN.mp hx2).1).1;have hyF:=(_jN.mp (_jN.mp hy2).1).1
   have _dz:∀ p∈Bdr,x p.1 p.2=y p.1 p.2:=fun p hp =>
    (_gf p hp).trans (_gd p hp).symm
   refine hcf.uniq x hxF y hyF (fun u hu z hz=>_L
    (((_jN.mp hx2).2 (u,z) (_jO.mpr ⟨hu,hz⟩)).trans
     ((_jN.mp hy2).2 (u,z) (_jO.mpr ⟨hu,hz⟩)).symm))
    _dz fun u hu v hv=>?_
   by_cases hbd:(u,v)∈Bdr
   ·exact _dz (u,v) hbd
   ·by_cases hiu:(u,v)∈IU
    ·exact hag (u,v) (_jS _ hiu)
    ·exact hag (u,v) (_jT _ (_jP.mpr
      ⟨_jP.mpr ⟨_jO.mpr ⟨hu,hv⟩,hbd⟩,hiu⟩))
  ·rcases _jN.mp hop with⟨hop2,hopBd⟩
   have _c6:=(_jN.mp (_jN.mp hop2).1).1;have hso:=hcf.mem op _c6;have hs2:=hcf.mem op₂ _gn;dsimp[Pal];split_ifs with hiu
   ·rcases _jO.mp hiu with⟨hy,hz⟩
    have hyA : p.1∈A:=(_jN.mp (_jQ hy)).1;have hzA : p.2∈A:=_jQ hz
    have hB : op p.1 p.2∈B₀:=hso.2.2.1 ▸ _jR.mpr
     ⟨(p.1,p.2),_jO.mpr ⟨hyA,hzA⟩,rfl⟩
    have husyB : op₁ us p.1∈B₀:=(_jN.mp (_jQ hy)).2
    have _he : op us p.1=op₁ us p.1:=_L
     ((_jN.mp hop2).2 (us,p.1) (_jO.mpr ⟨_fy,hyA⟩))
    obtain⟨_,_fa,_,_⟩:=_I hso.1 hs2.1 hso.2.2.1 hs2.2.2.1
     hso.2.2.2.2.2.2.2.2.2 hs2.2.2.2.2.2.2.2.2.2
     (hcf.agree op _c6 op₂ _gn).2.2.2.2 hopBd
    refine _jN.mpr ⟨hB,?_⟩
    rw[← (hcf.agree op _c6 op₂ _gn).1 us (Finset.mem_sdiff.mp _fy).1 _ hB,← hso.1,
     _he,
     _fa _ husyB p.2 hzA]
   ·rcases _jX.mp hp with h | h
    ·exact absurd h hiu
    ·rcases _jO.mp (_jQ (_jQ h)) with⟨hx,hy⟩
     exact hso.2.2.1 ▸ _jR.mpr ⟨(p.1,p.2),_jO.mpr ⟨hx,hy⟩,rfl⟩
  ·dsimp[Pal,Bf];split_ifs with hiu
   ·let Fix:=B₀.filter fun b=>op₂ us b=b
    have hfx : P.m₁/Mth+1≤Fix.card:=by
     have heq:∀ b∈B₀,op₂ us b=op₀ us b :=
      (hcf.agree op₂ _gn op₀ hop₀).1 us (_jP.mp _fy).1
     have : Fix=B₀.filter fun b=>op₀ us b=b:=filter_congr fun b hb=>by
      rw[heq b hb]
     rw[this];exact hus0.2
    have _f8:=_aU B₀ Fix (op₂ us) (op₂ (op₁ us p.1) p.2)
     (_jV _ _) (fun b hb=>(_jN.mp hb).2)
    rw[hcf.cards.1] at _f8;dsimp[Fib];omega
   ·exact hcf.cards.1.le
  ·have _c9 : Disjoint IU Irest:=_ka.mpr fun p h1 h2 =>
    (_jP.mp h2).2 h1
   rw[prod_union _c9]
   have p1 : ∏ p∈IU,Bf p=(P.m₁ - P.m₁/Mth)^IU.card:=by
    calc
     ∏ p∈IU,Bf p = ∏ _p∈IU,(P.m₁ - P.m₁/Mth) :=
       prod_congr rfl fun p hp=>if_pos hp
     _=_:=prod_const _
   have p2 : ∏ p∈Irest,Bf p=P.m₁^Irest.card:=by
    calc
     ∏ p∈Irest,Bf p = ∏ _p∈Irest,P.m₁ :=
       prod_congr rfl fun p hp=>if_neg (_jP.mp hp).2
     _=_:=prod_const _
   rw[p1,p2]
 ·set d₁:=IU.card - tu
  have hiu : IU.card=tu+d₁:=by omega
  rw[hiu,pow_add]
  calc
   P.m₁^Bdr.card*((P.m₁ - P.m₁/Mth)^tu*(P.m₁ - P.m₁/Mth)^d₁*P.m₁^Irest.card)
    = (P.m₁ - P.m₁/Mth)^tu *
     ((P.m₁ - P.m₁/Mth)^d₁*(P.m₁^Bdr.card*P.m₁^Irest.card)):=by ring
   _≤(P.m₁ - P.m₁/Mth)^tu *
     (P.m₁^d₁*(P.m₁^Bdr.card*P.m₁^Irest.card)) :=
     _kq _ (_kr _ (_kv (_kt _ _) d₁))
   _=(P.m₁ - P.m₁/Mth)^tu*P.m₁^(d₁+Bdr.card+Irest.card):=by
     simp only[pow_add,mul_assoc]
   _=(P.m₁ - P.m₁/Mth)^tu*P.m₁^(a^2 - tu):=by
     congr 2;omega
noncomputable def _a {N:ℕ} (op:Fin N → Fin N → Fin N):Finset (Fin N) :=
 letI:=Classical.decPred fun A:Finset (Fin N) =>
  _m op A∧A.card=_o op
 if h:∃ A:Finset (Fin N),_m op A∧A.card=_o op then h.choose else ∅
lemma _af {N:ℕ} (op:Fin N → Fin N → Fin N) :
  _m op (_a op)∧(_a op).card=_o op:=by
 have hex:=_aV op;dsimp only[_a];rw[dif_pos hex];exact hex.choose_spec
lemma _a7 {N:ℕ} (op:Fin N → Fin N → Fin N) :
  _a (_z op)=_a op:=by
 have hpred:(fun A:Finset (Fin N) =>
   _m (_z op) A∧A.card=_o (_z op)) =
  (fun A:Finset (Fin N)=>_m op A∧A.card=_o op):=by
  funext A;exact propext (by rw[isMulIndep_flipOp,_aX])
 dsimp only[_a]
 congr!
lemma _bM {N m₁ q x L:ℝ}
  (hN : 0 < N) (hm1 : 1 ≤ m₁) (hq0 : 0 ≤ q) (hq : q ≤ N/(Dε:ℝ)) (hx0 : 0 ≤ x)
  (hL : 100≤L) (hc' : 10≤N/(m₁*L)) :
  q*log (1+(x+2)/m₁) ≤
   3*(N/(Dε:ℝ))*log (N/(m₁*L))+1/20*x*L:=by
 set c':=N/(m₁*L);have hD:(1000:ℝ)≤(Dε:ℝ):=thousand_le_Dε
 have _gs:(2:ℝ) ≤ log c' :=
  (le_trans (by norm_num) log_ten_gt.le).trans (log_le_log (by norm_num) hc')
 rcases le_or_gt x m₁ with hxm | hxm
 ·have h1 : 1+(x+2)/m₁≤4:=by
   rw[← le_sub_iff_add_le',div_le_iff₀ (by linarith)];linarith
  have h2 : log (1+(x+2)/m₁)≤2 :=
   (log_le_log (by positivity) h1).trans (by
    rw[show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith[Real.log_two_lt_d9])
  have h3 : q*log (1+(x+2)/m₁)≤2*(N/(Dε:ℝ)) :=
   (_ky h2 hq0).trans (by linarith)
  nlinarith[show 0≤N/(Dε:ℝ) by positivity,show 0 ≤ x*L by positivity]
 ·have h1 : 1+(x+2)/m₁≤4*x/m₁:=by
   have : 1=m₁/m₁:=(div_self (by linarith)).symm
   rw[this,← add_div];exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hm1p : 0 < m₁:=by linarith
  have hLp : 0 < L:=by linarith
  have hxp : 0 < x:=by linarith
  have hDp:(0:ℝ)<(Dε:ℝ):=by linarith
  rcases eq_or_lt_of_le hq0 with rfl | hqp
  ·rw[zero_mul];positivity
  ·rcases le_or_gt (x*L) (20*q) with hxl | hxl
   ·have h2 : 4*x/m₁ ≤ c':=by
     dsimp[c'];rw[div_le_div_iff₀ (by linarith) (by positivity)]
     have hqD : q*(Dε:ℝ)≤N:=(_kF hDp).mp hq;have : 80*q ≤ N:=by nlinarith
     nlinarith
    have h3 : log (1+(x+2)/m₁) ≤ log c' :=
     log_le_log (by positivity) (h1.trans h2)
    have h4 : q*log (1+(x+2)/m₁)≤(N/(Dε:ℝ))*log c' :=
     (_ky h3 hqp.le).trans
      (_kz hq (by linarith))
    nlinarith[show 0≤N/(Dε:ℝ) by positivity,show 0 ≤ x*L by positivity]
   ·have _hI : 4*x/m₁=(80*q/(m₁*L))*(x*L/(20*q)):=by
     field_simp;ring
    have h80 : 80*q/(m₁*L) ≤ c':=by
     dsimp[c'];refine div_le_div_of_nonneg_right ?_ (by positivity)
     have:=(_kF hDp).mp hq;nlinarith
    have hlog1 : log (1+(x+2)/m₁) ≤ log c'+x*L/(20*q):=by
     refine (log_le_log (by positivity) h1).trans ?_
     rw[_hI,log_mul (by positivity) (by positivity)]
     have ha : log (80*q/(m₁*L)) ≤ log c' :=
      log_le_log (by positivity) h80
     have hb : log (x*L/(20*q)) ≤ x*L/(20*q):=by
      linarith[log_le_sub_one_of_pos (show 0 < x*L/(20*q) by positivity)]
     linarith
    have _iF:=_ky hlog1 hqp.le;have _gk : q*(x*L/(20*q))=x*L/20:=by field_simp
    rw[mul_add,_gk] at _iF
    have hmul2 : q*log c'≤(N/(Dε:ℝ))*log c' :=
     _kz hq (by linarith)
    nlinarith[show 0≤N/(Dε:ℝ) by positivity]
lemma _bz {N:ℕ} (hN : 100≤N)
  (hL : 10000 ≤ log (N:ℝ))
  (hF0:(N:ℝ)^2*(log (N:ℝ) - log (2*log (N:ℝ))-2) ≤
   log (F0 N:ℝ))
  (P : SmallParams) (hm1 : 1≤P.m₁)
  (hm1_sm:(P.m₁:ℝ)<(N:ℝ)/log (N:ℝ)^2)
  (_dU : Dε*(P.m₁+P.q)≤N)
  (S:Finset (Fin N → Fin N → Fin N))
  (hS:∀ op∈S,_m op (_a op)∧_j op (_a op)=P) :
  (S.card:ℝ) ≤ exp (-2*(N:ℝ)*log (N:ℝ))*(F0 N:ℝ):=by
 classical
 by_cases hne : S.card=0
 ·rw[hne,cast_zero];positivity
 set L:=log (N:ℝ);set a:=N - P.m₁ - P.q
 have _fj : S.card≤2^(2*N)*(P.m₁^(a^2)*N^(N^2 - a^2)):=by
  refine _b S (fun op=>(_a op,_f op (_a op)))
   (2^(2*N)) _
   ((card_le_card (t:=univ) (fun _ _=>_jW _)).trans
    (by simp[Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,two_mul,pow_add]))
   fun op₀ hop₀=>?_
  set A:=_a op₀;set B₀:=_f op₀ A;obtain⟨hi₀,hp₀⟩:=hS op₀ hop₀
  have hAc : A.card=a:=by
   have hcp:=_s hi₀;cases hp₀
   change A.card+(_f op₀ A).card+(_C op₀ A).card=N at hcp
   change A.card=N-(_f op₀ A).card-(_C op₀ A).card;omega
  have hBc : B₀.card=P.m₁:=by cases hp₀;rfl
  set S₁:=S.filter fun op=>(_a op,_f op (_a op))=(A,B₀)
  refine (_c S₁ (A×ˢA) (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
   (N^(N^2 - a^2))
   (fun op hop p hp=>by
    have hk:=(mem_filter.mp hop).2;simp only[Prod.mk.injEq] at hk;rw[← hk.2,hk.1];exact mem_image_of_mem _ hp)
   (fun _ _=>hBc.le) fun op₁ _=>?_).trans (by rw[card_product,hAc,← sq])
  rw[filter_congr_decidable (s:=S₁)];let Irest:=(univ:Finset (Fin N×Fin N))\(A×ˢA)
  refine (_d _ Irest (fun (op:Fin N → Fin N →
   Fin N) p=>op p.1 p.2) (fun _=>univ)
   (fun _=>N) (fun x hx y hy hag=>?_) (fun _ _ _ _=>_jW _)
   (fun _ _=>by simp)).trans ?_
  ·funext u v
   by_cases h : u∈A∧v∈A
   ·have hp:(u,v)∈A×ˢA:=_jO.mpr h
    rcases _jN.mp hx with⟨_,hxf⟩
    rcases _jN.mp hy with⟨_,hyf⟩
    exact (hxf (u,v) hp).trans (hyf (u,v) hp).symm
   ·refine hag (u,v) (_jP.mpr ⟨_jW _,
     fun hp=>h (_jO.mp hp)⟩)
  ·rw[prod_const,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_prod,Fintype.card_fin,card_product,hAc,sq,sq]
 have hpos:(0:ℝ)<(S.card:ℝ):=_kj.mpr (_km hne);have hF0p:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi (by omega))
 rw[← Real.log_le_log_iff hpos (by positivity),
  _kd (_kf _).ne' hF0p.ne',log_exp]
 refine (_kc hpos (_kk.mpr _fj)).trans ?_
 have _cL : a ≤ N:=by omega
 push_cast
 rw[log_mul (by positivity) (by positivity),
  log_mul (by positivity) (by positivity),
  _ke,_ke,_ke,
  _kl (_kv _cL 2)]
 push_cast
 have _fJ : log (P.m₁:ℝ)≤L-2*log L:=by
  refine (log_le_log (by positivity) hm1_sm.le).trans ?_
  rw[log_div (by positivity) (by positivity),log_pow];push_cast;rfl
 have hD:(1000:ℝ)≤(Dε:ℝ):=thousand_le_Dε
 have _cA : 99/100*(N:ℝ)≤(a:ℝ):=by
  have h1:(Dε:ℝ)*((P.m₁:ℝ)+(P.q:ℝ))≤(N:ℝ):=by exact_mod_cast _dU
  have h2:(a:ℝ)=(N:ℝ)-((P.m₁:ℝ)+(P.q:ℝ)):=by
   have : P.m₁+P.q ≤ N:=by nlinarith[Dε_pos']
   rw[show a=N-(P.m₁+P.q) by omega,cast_sub this];push_cast;rfl
  have h3:(P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/1000:=by nlinarith
  linarith
 have hdiff_a:(N:ℝ)^2-(a:ℝ)^2≤2*(N:ℝ)^2/1000:=by
  have h1:(Dε:ℝ)*((P.m₁:ℝ)+(P.q:ℝ))≤(N:ℝ):=by exact_mod_cast _dU
  have h2:(N:ℝ)-(a:ℝ)≤(N:ℝ)/1000:=by
   have : P.m₁+P.q ≤ N:=by nlinarith[Dε_pos']
   have ha':(a:ℝ)=(N:ℝ)-((P.m₁:ℝ)+(P.q:ℝ)):=by
    rw[show a=N-(P.m₁+P.q) by omega,cast_sub this];push_cast;rfl
   nlinarith
  have ha_n:(a:ℝ)≤(N:ℝ):=_kk.mpr _cL;nlinarith
 have _gX : log (2*L)=log 2+log L :=
  log_mul (by norm_num) (by linarith)
 have hlogL:(8:ℝ) ≤ log L:=by
  rw[Real.le_log_iff_exp_le (by linarith)]
  have he:=Real.exp_one_lt_d9
  have h2 : exp 2<8:=by
   rw[show (2:ℝ)=1+1 by norm_num,exp_add];nlinarith[exp_pos (1:ℝ)]
  have h8 : exp 8=(exp 2)^(4:ℕ):=by
   rw[← Real.exp_nat_mul];norm_num
  rw[h8];exact le_trans (_kK (_kf 2).le h2.le 4) (by linarith)
 have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have h2N : 2*(N:ℝ)*log 2≤1/10*(N:ℝ)^2:=by
  have:(100:ℝ)≤(N:ℝ):=by exact_mod_cast hN
  nlinarith[log_pos (by norm_num:(1:ℝ)<2)]
 have ha2_m:(a:ℝ)^2*log (P.m₁:ℝ) ≤
   (N:ℝ)^2*L-(a:ℝ)^2*(2*log L)-((N:ℝ)^2-(a:ℝ)^2)*L:=by
  have:=_ky _fJ (_kM (a:ℝ));linarith
 have _jo : 9/10*(N:ℝ)^2≤(a:ℝ)^2:=by
  have h0:=pow_le_pow_left₀ (by positivity) _cA 2
  have h1:(99/100*(N:ℝ))^2=9801/10000*(N:ℝ)^2:=by ring
  linarith[_kM (N:ℝ)]
 have h2L : 9/5*((N:ℝ)^2*log L)≤(a:ℝ)^2*(2*log L):=by
  have:=_kz _jo (show (0:ℝ)≤2*log L by linarith)
  linarith
 have hrl : 8*(N:ℝ)^2≤(N:ℝ)^2*log L:=by
  have:=_ky hlogL (_kM (N:ℝ));linarith
 have hF0':(N:ℝ)^2*L-(N:ℝ)^2*log 2-(N:ℝ)^2*log L -
   2*(N:ℝ)^2 ≤ log (F0 N:ℝ):=by rw[_gX] at hF0;linarith
 have hN2_log2:(N:ℝ)^2*log 2≤(N:ℝ)^2:=by
  have:=_ky hlog2.le (_kM (N:ℝ));linarith
 have hNL_N2:(N:ℝ)*L≤(N:ℝ)^2:=by
  have hLN : L≤(N:ℝ):=(log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  nlinarith[mul_le_mul_of_nonneg_left hLN (show (0:ℝ)≤(N:ℝ) by positivity)]
 have _eo : log (N:ℝ)=L:=rfl;rw[_eo];linarith[sq_nonneg (N:ℝ)]
def _4 (N:ℕ) (P : SmallParams):Prop :=
 let L:=log (N:ℝ)
 (P.m₁:ℝ)<9/20*(N:ℝ)/L ∨
 11/20*(N:ℝ)/L<(P.m₁:ℝ) ∨
 P.q=0 ∨
 P.q≤168*P.g ∨
 P.m₁<2*Mth*P.g ∨
 P.q≤56*P.d
lemma _b7 {N:ℕ} (P : SmallParams)
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hm1 : 1≤P.m₁) (hd_lt : P.d < P.m₁) (_dm : P.r₁ ≤ P.q) (_dy : P.c₁ ≤ P.q)
  (hm1_N : P.m₁ < N) (ha1 : 1≤N - P.m₁ - P.q)
  (_hd : P.wL+P.w₂ ≤ N - P.m₁ - P.q) (_hc : P.wR ≤ N - P.m₁ - P.q)
  (_di:((N - P.m₁ - P.q:ℕ):ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ)) :
  let L:=log (N:ℝ);let a:=N - P.m₁ - P.q;let kp:=(P.r₂p+4)/5;let fL:=max ((P.wL+2)/3) P.w₂;let fR:=(P.wR+2)/3;let bd:=2*P.d+1;let kept:=(a - bd - fL)*(a - bd - fR);let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  log (((_aF N P*(2^(3*N)*N^(2*(kp+fL+fR)) *
   (P.m₁+P.r₁+P.wL+1)^((P.q - P.r₁ - kp)*a) *
   (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept)):ℕ):ℝ)) ≤
   phi N P.m₁+13*(N:ℝ)+(2*(P.g:ℝ)+6*(P.d:ℝ)+18)*L +
   2*(P.q:ℝ)*(P.m₁:ℝ)*L+2*(P.q:ℝ)*((P.r₁:ℝ)+(P.c₁:ℝ))*L +
   2*(P.m₁:ℝ)*(2*(P.d:ℝ)+1)*L +
   (P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) -
   ((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ) *
    log (P.m₁:ℝ) -
   ((min (a^2) omitA:ℕ):ℝ)*log (P.m₁:ℝ) -
   (kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
 intro L a kp fL fR bd kept omitA
 set LHS:ℝ:=((_aF N P*(2^(3*N)*N^(2*(kp+fL+fR)) *
  (P.m₁+P.r₁+P.wL+1)^((P.q - P.r₁ - kp)*a) *
  (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept)):ℕ):ℝ)
 have _ey : 1≤P.m₁ - P.d:=Nat.sub_pos_of_lt hd_lt;have _c1:(0:ℝ)<((P.m₁ - P.d:ℕ):ℝ):=_kj.mpr _ey;have _hs:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1;have _:=_c1;have _:=_hs;dsimp[LHS,_aF]
 push_cast
 repeat rw[log_mul (by positivity) (by positivity)]
 simp only[log_pow];have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have _dv:∀ x:ℝ,0 ≤ x →
   log ((P.m₁:ℝ)+x)=log (P.m₁:ℝ)+log (1+x/(P.m₁:ℝ)):=by
  intro x hx;have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
  rw[show (P.m₁:ℝ)+x=(P.m₁:ℝ)*(1+x/(P.m₁:ℝ)) by field_simp,
   log_mul hm1p.ne' (by positivity)]
 have hl1:=_dv ((P.g:ℝ)+2) (by positivity)
 have hl2:=_dv ((P.c₁:ℝ)+(P.wR:ℝ)+1) (by positivity)
 have hl3:=_dv ((P.r₁:ℝ)+(P.wL:ℝ)+1) (by positivity)
 have _hq : log (((P.m₁ - P.d:ℕ):ℝ)) ≤
   log (P.m₁:ℝ)-(P.d:ℝ)/(P.m₁:ℝ):=by
  have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1;have hsub:((P.m₁ - P.d:ℕ):ℝ)=(P.m₁:ℝ)-(P.d:ℝ):=_kl hd_lt.le;have hmdp:(0:ℝ)<((P.m₁ - P.d:ℕ):ℝ):=_kj.mpr _ey;have h1:=_kh (div_pos hmdp hm1p);rw[log_div hmdp.ne' hm1p.ne'] at h1
  have h2:((P.m₁ - P.d:ℕ):ℝ)/(P.m₁:ℝ)=1-(P.d:ℝ)/(P.m₁:ℝ):=by
   rw[hsub,sub_div,div_self hm1p.ne']
  linarith only[h1,h2]
 have _fM:(kept:ℝ)*log (((P.m₁ - P.d:ℕ):ℝ)) ≤
   (kept:ℝ)*log (P.m₁:ℝ)-(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
  have:=_ky _hq (_ki (α:=ℝ) kept)
  rw[mul_sub,← mul_div_assoc] at this;exact this
 have _jl:(kept:ℝ)+((a^2 - omitA - kept:ℕ):ℝ) =
   (a:ℝ)^2-((min (a^2) omitA:ℕ):ℝ):=by
  rcases le_or_gt kept (a^2 - omitA) with hk | hk
  ·rw[cast_sub hk]
   rcases le_or_gt omitA (a^2) with ho | ho
   ·rw[min_eq_right ho,cast_sub ho,cast_pow];ring
   ·have : a^2 - omitA=0:=by omega
    rw[min_eq_left ho.le,this,cast_zero,cast_pow];ring
  ·exfalso
   have h1 : omitA+kept ≤ a^2:=by
    have hfLa : fL ≤ a:=by dsimp only[fL,a] at *;omega
    have hfRa : fR ≤ a:=by dsimp only[fR,a] at *;omega
    have p1 : fL - bd+(a - bd - fL) ≤ a - bd:=by omega
    have p2 : a - bd - fR+(fR - bd) ≤ a - bd:=by omega
    have p3 : a - bd ≤ a:=_kt a bd
    calc
     omitA+kept
      = (fL - bd+(a - bd - fL))*(a - bd - fR)+(a - bd)*(fR - bd):=by
       dsimp only[omitA,kept];ring
     _≤(a - bd)*(a - bd - fR)+(a - bd)*(fR - bd) :=
       _ku (_kr _ p1) _
     _=(a - bd)*(a - bd - fR+(fR - bd)):=(Nat.mul_add _ _ _).symm
     _≤(a - bd)*(a - bd):=_kq _ p2
     _ ≤ a^2:=by rw[sq];exact Nat.mul_le_mul p3 p3
   omega
 have _iu:((P.q - P.r₁ - kp:ℕ):ℝ) =
   (P.q:ℝ)-(P.r₁:ℝ)-((min (P.q - P.r₁) kp:ℕ):ℝ):=by
  rcases le_or_gt kp (P.q - P.r₁) with hk | hk
  ·rw[min_eq_right hk,cast_sub hk,cast_sub _dm]
  ·rw[min_eq_left hk.le,show P.q - P.r₁ - kp=0 by omega,cast_zero,
    _kl _dm];ring
 have _hn : phi N P.m₁=((a:ℝ)^2+2*(P.q:ℝ)*(a:ℝ)+(P.q:ℝ)^2) *
   log (P.m₁:ℝ):=by
  dsimp[phi];rw[cast_sub hm1_N.le,_di];ring
 have _i0 : 2*((P.r₁:ℝ)+(P.c₁:ℝ))+2*((kp:ℝ)+(fL:ℝ)+(fR:ℝ)) ≤
   2*(P.g:ℝ)+12:=by
  have h1 : kp ≤ P.r₂p+1:=by omega
  have h2 : fL ≤ P.wL+P.w₂+1:=by dsimp[fL];omega
  have h3 : fR ≤ P.wR+1:=by omega
  have : P.r₁+P.c₁+kp+fL+fR ≤ P.g+6:=by dsimp[SmallParams.g];omega
  have hr:(P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ)+(fL:ℝ)+(fR:ℝ)≤(P.g:ℝ)+6:=by
   exact_mod_cast this
  linarith
 have _is:((P.q - P.c₁:ℕ):ℝ)≤(P.q:ℝ):=by exact_mod_cast _kt P.q P.c₁
 have _ir:((P.q - P.r₁ - kp:ℕ):ℝ)≤(P.q:ℝ):=by exact_mod_cast (by omega)
 have hnn2 : 0 ≤ log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) :=
  _kb (by linarith[show (0:ℝ)≤((P.c₁:ℝ)+(P.wR:ℝ) +
   1)/(P.m₁:ℝ) by positivity])
 have hnn3 : 0 ≤ log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) :=
  _kb (by linarith[show (0:ℝ)≤((P.r₁:ℝ)+(P.wL:ℝ) +
   1)/(P.m₁:ℝ) by positivity])
 have hi2:((P.q - P.c₁:ℕ):ℝ)*(a:ℝ) *
   log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) ≤
   (P.q:ℝ)*(a:ℝ)*log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) :=
  _kz (_kz _is (_ki (α :=
   ℝ) a)) hnn2
 have hi3:((P.q - P.r₁ - kp:ℕ):ℝ)*(a:ℝ) *
   log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) ≤
   (P.q:ℝ)*(a:ℝ)*log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) :=
  _kz (_kz _ir (_ki (α :=
   ℝ) a)) hnn3
 have hl1' : log ((P.m₁:ℝ)+(P.g:ℝ)+2) =
   log (P.m₁:ℝ)+log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)):=by
  rw[add_assoc];exact hl1
 have hl2' : log ((P.m₁:ℝ)+(P.c₁:ℝ)+(P.wR:ℝ)+1) =
   log (P.m₁:ℝ)+log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)):=by
  rw[show (P.m₁:ℝ)+(P.c₁:ℝ)+(P.wR:ℝ)+1 =
   (P.m₁:ℝ)+((P.c₁:ℝ)+(P.wR:ℝ)+1) by ring];exact hl2
 have hl3' : log ((P.m₁:ℝ)+(P.r₁:ℝ)+(P.wL:ℝ)+1) =
   log (P.m₁:ℝ)+log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)):=by
  rw[show (P.m₁:ℝ)+(P.r₁:ℝ)+(P.wL:ℝ)+1 =
   (P.m₁:ℝ)+((P.r₁:ℝ)+(P.wL:ℝ)+1) by ring];exact hl3
 push_cast
 rw[hl1',hl2',hl3'];have _it:((P.q - P.c₁:ℕ):ℝ)=(P.q:ℝ)-(P.c₁:ℝ):=_kl _dy
 have _hV : 10*(N:ℝ)*log 2+3*(N:ℝ)*log 2≤13*(N:ℝ):=by
  have:=_ky hlog2.le hNpos.le;linarith
 have hgL:(2*((P.r₁:ℝ)+(P.c₁:ℝ))+2*((kp:ℝ)+(fL:ℝ)+(fR:ℝ)))*L ≤
   (2*(P.g:ℝ)+12)*L:=_kz _i0 hLpos.le
 have _dW:(P.q:ℝ)^2*log (P.m₁:ℝ) +
   ((P.q - P.c₁:ℕ):ℝ)*(a:ℝ)*log (P.m₁:ℝ) +
   ((P.q - P.r₁ - kp:ℕ):ℝ)*(a:ℝ)*log (P.m₁:ℝ) +
   ((kept:ℝ)+((a^2 - omitA - kept:ℕ):ℝ))*log (P.m₁:ℝ) =
   phi N P.m₁-((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ)) *
    (a:ℝ)*log (P.m₁:ℝ) -
   ((min (a^2) omitA:ℕ):ℝ)*log (P.m₁:ℝ):=by
  rw[_it,_iu,_jl,_hn];ring
 have _jm:((N - P.m₁ - P.q:ℕ):ℝ)=(a:ℝ):=rfl;rw[_jm];have hs:=_kI (_kI (_kI _hV hgL) (_kI hi2 hi3)) _fM
 have hs2:=add_le_add_right hs
  ((P.q:ℝ)^2*log (P.m₁:ℝ) +
   ((P.q - P.c₁:ℕ):ℝ)*(a:ℝ)*log (P.m₁:ℝ) +
   ((P.q - P.r₁ - kp:ℕ):ℝ)*(a:ℝ)*log (P.m₁:ℝ) +
   ((kept:ℝ)+((a^2 - omitA - kept:ℕ):ℝ))*log (P.m₁:ℝ) -
   (kept:ℝ)*log (P.m₁:ℝ) +
   (6*((P.d:ℝ)+1)+2*(P.q:ℝ)*(P.m₁:ℝ) +
    2*(P.q:ℝ)*((P.r₁:ℝ)+(P.c₁:ℝ)) +
    2*(P.m₁:ℝ)*(2*(P.d:ℝ)+1))*L +
   (P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)))
 have _f4 : log (N:ℝ)=L:=rfl;simp only[_f4] at hs hs2 _dW ⊢
 have _fP:((a - bd - fL:ℕ):ℝ)*((a - bd - fR:ℕ):ℝ)=(kept:ℝ):=by
  dsimp only[kept];push_cast;rfl
 refine (le_of_eq (by rw[← _fP];ring)).trans (hs2.trans ?_)
 rw[_dW,← _fP];push_cast;exact le_of_eq (by ring)
lemma _bE {N:ℕ} (P : SmallParams)
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_jx:(10000:ℝ)≤(N:ℝ))
  (hD:(1000:ℝ)≤(Dε:ℝ))
  (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (_hl : P.r₂p ≤ P.q - P.r₁)
  (_hd : P.wL+P.w₂ ≤ N - P.m₁ - P.q) (_hc : P.wR ≤ N - P.m₁ - P.q)
  (_cA : 99/100*(N:ℝ)≤((N - P.m₁ - P.q:ℕ):ℝ))
  (_cL:((N - P.m₁ - P.q:ℕ):ℝ)≤(N:ℝ))
  (_cG : 9/10*log (N:ℝ) ≤ log (P.m₁:ℝ))
  (_dr : log (P.m₁:ℝ) ≤ log (N:ℝ)) :
  let L:=log (N:ℝ);let a:=N - P.m₁ - P.q;let kp:=(P.r₂p+4)/5;let fL:=max ((P.wL+2)/3) P.w₂;let fR:=(P.wR+2)/3;let bd:=2*P.d+1;let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  ((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ) *
    log (P.m₁:ℝ) +
   ((min (a^2) omitA:ℕ):ℝ)*log (P.m₁:ℝ) ≥
   (1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L:=by
 intro L a kp fL fR bd omitA;have _de : 0 ≤ log (P.m₁:ℝ):=by linarith only[_cG,hLpos]
 have ha1 : 1 ≤ a:=Nat.one_le_cast.mp (show (1:ℝ)≤(a:ℝ) by linarith only[_cA,_jx])
 have _:=_hl
 have _hv:(P.r₂p:ℝ)/5≤((min (P.q - P.r₁) kp:ℕ):ℝ):=by
  have h0 : P.r₂p≤5*min (P.q - P.r₁) kp:=by dsimp[kp];omega
  have hr:(P.r₂p:ℝ)≤5*((min (P.q - P.r₁) kp:ℕ):ℝ):=by exact_mod_cast h0
  linarith only[hr]
 have _i6:((P.wL:ℝ)+(P.w₂:ℝ))/4≤(fL:ℝ):=by
  have h0 : P.wL+P.w₂≤4*fL:=by dsimp[fL];omega
  have hr:(P.wL:ℝ)+(P.w₂:ℝ)≤4*(fL:ℝ):=by exact_mod_cast h0
  linarith only[hr]
 have _gE:(P.wR:ℝ)/3≤(fR:ℝ):=by
  have h0 : P.wR≤3*fR:=by dsimp[fR];omega
  have hr:(P.wR:ℝ)≤3*(fR:ℝ):=by exact_mod_cast h0
  linarith only[hr]
 have _gp : omitA ≤ a^2:=by
  have h1:(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)≤(a - bd)*(a - bd):=by
   have hfLa : fL ≤ a:=by dsimp[fL];omega
   have hfb : fL - bd ≤ a - bd:=by omega
   calc
    (fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
     ≤ (a - bd)*(a - bd - fR)+(a - bd)*(fR - bd) :=
      _ku (_kr _ hfb) _
    _=(a - bd)*((a - bd - fR)+(fR - bd)):=(Nat.mul_add _ _ _).symm
    _≤(a - bd)*(a - bd):=_kq _ (by omega)
  exact h1.trans (by rw[sq];exact Nat.mul_le_mul (by omega) (by omega))
 rw[min_eq_right _gp]
 have _g4:(bd:ℝ)≤(N:ℝ)/400:=by
  have hd_r:(P.d:ℝ)≤(P.m₁:ℝ):=_kk.mpr hd_lt.le
  have h1:(N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
  have _fZ:(bd:ℝ)=2*(P.d:ℝ)+1:=by simp[bd]
  linarith only[hd_r,hm1_D,h1,_jx,_fZ]
 have _jk : 98/100*(N:ℝ)≤((a - bd:ℕ):ℝ):=by
  rw[cast_sub (cast_le.mp (show (bd:ℝ)≤(a:ℝ) by
   linarith only[_g4,_cA,hNpos]))]
  linarith only[_g4,_cA]
 have _g3:(fL:ℝ)-(bd:ℝ)≤((fL - bd:ℕ):ℝ):=by
  rcases le_or_gt bd fL with h | h
  ·rw[cast_sub h]
  ·rw[show fL - bd=0 by omega,cast_zero]
   linarith only[show (fL:ℝ)<(bd:ℝ) from cast_lt.mpr h]
 have _i5:(fR:ℝ)-(bd:ℝ)≤((fR - bd:ℕ):ℝ):=by
  rcases le_or_gt bd fR with h | h
  ·rw[cast_sub h]
  ·rw[show fR - bd=0 by omega,cast_zero]
   linarith only[show (fR:ℝ)<(bd:ℝ) from cast_lt.mpr h]
 have _iB:(19/100*((P.wL:ℝ)+(P.w₂:ℝ)+(P.wR:ℝ))-2*(bd:ℝ))*(N:ℝ) ≤
   (omitA:ℝ):=by
  dsimp only[omitA];push_cast
  have p2 : 98/100*(N:ℝ)*((fR:ℝ)-(bd:ℝ)) ≤
    ((a - bd:ℕ):ℝ)*((fR - bd:ℕ):ℝ) :=
   (mul_le_mul_of_nonneg_left _i5 (by positivity)).trans
    (_kz _jk (_ki (α:=ℝ) _))
  rcases le_or_gt (fR:ℝ) (20/100*(N:ℝ)) with hlo | hhi
  ·have hac : 78/100*(N:ℝ)≤((a - bd - fR:ℕ):ℝ):=by
    rw[cast_sub (cast_le.mp (show (fR:ℝ)≤((a - bd:ℕ):ℝ) by
     linarith only[hlo,_jk,hNpos]))]
    linarith only[hlo,_jk]
   have p1:((fL:ℝ)-(bd:ℝ))*(78/100*(N:ℝ)) ≤
     ((fL - bd:ℕ):ℝ)*((a - bd - fR:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_right _g3 (by positivity)).trans
     (_ky hac (_ki (α:=ℝ) _))
   have m1:=_kz _i6 hNpos.le;have m2:=_kz _gE hNpos.le
   nlinarith only[p1,p2,m1,m2,hNpos,
    _ki (α:=ℝ) P.wL,_ki (α:=ℝ) P.w₂,
    _ki (α:=ℝ) P.wR,_ki (α:=ℝ) bd]
  ·have p1_nn:(0:ℝ)≤((fL - bd:ℕ):ℝ)*((a - bd - fR:ℕ):ℝ):=by positivity
   have _ih:(P.wL:ℝ)+(P.w₂:ℝ)≤(N:ℝ) :=
    (show (P.wL:ℝ)+(P.w₂:ℝ)≤(a:ℝ) by exact_mod_cast _hd).trans _cL
   have hwr_N:(P.wR:ℝ)≤(N:ℝ):=(_kk.mpr _hc).trans _cL;rcases le_or_gt (fR:ℝ) (40/100*(N:ℝ)) with _iH | hbig
   ·have hac : 58/100*(N:ℝ)≤((a - bd - fR:ℕ):ℝ):=by
     rw[cast_sub (cast_le.mp (show (fR:ℝ)≤((a - bd:ℕ):ℝ) by
      linarith only[_iH,_jk,hNpos]))]
     linarith only[_iH,_jk]
    have p1:((fL:ℝ)-(bd:ℝ))*(58/100*(N:ℝ)) ≤
      ((fL - bd:ℕ):ℝ)*((a - bd - fR:ℕ):ℝ) :=
     (mul_le_mul_of_nonneg_right _g3 (by positivity)).trans
      (_ky hac (_ki (α:=ℝ) _))
    have m1:=_kz _i6 hNpos.le;have m2:=_kz _gE hNpos.le;have m3:=_kz hhi.le hNpos.le;have m4:=_kz _ih hNpos.le
    nlinarith only[p1,p2,m1,m2,m3,m4,hNpos,
     _ki (α:=ℝ) P.wL,_ki (α:=ℝ) P.w₂,
     _ki (α:=ℝ) P.wR,_ki (α:=ℝ) bd]
   ·have m3:=_kz hbig.le hNpos.le
    have m4:=_kz _ih hNpos.le;have m5:=_kz hwr_N hNpos.le;nlinarith only[p1_nn,p2,m3,m4,m5,hNpos,_ki (α:=ℝ) bd]
 have _fh : 19/100*(P.g:ℝ)*(N:ℝ)-2*(bd:ℝ)*(N:ℝ) ≤
   ((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ)+(omitA:ℝ):=by
  have hg_eq:(P.g:ℝ)=(P.r₁:ℝ)+(P.c₁:ℝ)+(P.r₂p:ℝ) +
    (P.wL:ℝ)+(P.w₂:ℝ)+(P.wR:ℝ):=by simp[SmallParams.g];ring
  have h1:(19/100)*((P.r₁:ℝ)+(P.c₁:ℝ)+(P.r₂p:ℝ))*(N:ℝ) ≤
    ((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ):=by
   have hm:=_kA
    (show (P.r₁:ℝ)+(P.c₁:ℝ)+(P.r₂p:ℝ)/5 ≤
     (P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ) by linarith only[_hv])
    _cA (by positivity) (by positivity)
   linarith only[hm,
    _kB (_ki (α:=ℝ) P.r₁) hNpos.le,
    _kB (_ki (α:=ℝ) P.c₁) hNpos.le,
    _kB (_ki (α:=ℝ) P.r₂p) hNpos.le]
  linarith only[_iB,h1,show (P.g:ℝ)*(N:ℝ) =
   ((P.r₁:ℝ)+(P.c₁:ℝ)+(P.r₂p:ℝ))*(N:ℝ) +
   ((P.wL:ℝ)+(P.w₂:ℝ)+(P.wR:ℝ))*(N:ℝ) by rw[hg_eq];ring]
 have hm1':=_kz _fh _de
 have hp1 : 19/100*(P.g:ℝ)*(N:ℝ)*(9/10*L) ≤
   19/100*(P.g:ℝ)*(N:ℝ)*log (P.m₁:ℝ) :=
  mul_le_mul_of_nonneg_left _cG (by positivity)
 have hp2 : 2*(bd:ℝ)*(N:ℝ)*log (P.m₁:ℝ)≤2*(bd:ℝ)*(N:ℝ)*L :=
  mul_le_mul_of_nonneg_left _dr (by positivity)
 have _ji : 2*(bd:ℝ)=4*(P.d:ℝ)+2:=by simp[bd];ring
 have _gC : 0≤(P.g:ℝ)*(N:ℝ)*L:=by positivity
 linarith only[hm1',hp1,hp2,_gC,
  show 2*(bd:ℝ)*(N:ℝ)*L=(4*(P.d:ℝ)+2)*(N:ℝ)*L by rw[_ji],
  show (19/100*(P.g:ℝ)*(N:ℝ)-2*(bd:ℝ)*(N:ℝ))*log (P.m₁:ℝ) =
   19/100*(P.g:ℝ)*(N:ℝ)*log (P.m₁:ℝ) -
   2*(bd:ℝ)*(N:ℝ)*log (P.m₁:ℝ) by ring,
  show (((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ)+(omitA:ℝ)) *
   log (P.m₁:ℝ) =
   ((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ) *
    log (P.m₁:ℝ)+(omitA:ℝ)*log (P.m₁:ℝ) by ring]
lemma _aY {N kept:ℕ} (P : SmallParams) {LHS Sav1:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (_cv : 100000 ≤ log (N:ℝ))
  (_c3 : 10000*log (N:ℝ)^2≤(N:ℝ))
  (_cT : 10000*log (N:ℝ)≤(N:ℝ))
  (_cu:(100000:ℝ)≤(N:ℝ))
  (hD:(1000:ℝ)≤(Dε:ℝ)) (hDpos:(0:ℝ)<(Dε:ℝ))
  (hm1p:(0:ℝ)<(P.m₁:ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_D:(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (_c7:(P.m₁:ℝ)<5*(N:ℝ)/log (N:ℝ))
  (_dE:(P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (_c2 : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ))
  (_cQ : phi N P.m₁ ≤ log (F0 N:ℝ))
  (_dS : 5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ)≤25*(P.d:ℝ)*(N:ℝ))
  (_et : 60*(P.q:ℝ)*log (N:ℝ)≤1/100*(P.q:ℝ)*(N:ℝ))
  (_dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ)≤11/10*(P.q:ℝ)*(N:ℝ))
  (_cJ : 0≤Sav1)
  (_cS : Sav1≥(1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*log (N:ℝ))
  (_cy : 4/5*(N:ℝ)^2≤(kept:ℝ)∨(N:ℝ)/25≤(P.g:ℝ))
  (_cE : log LHS ≤ phi N P.m₁+1/100*(N:ℝ)*log (N:ℝ) +
   60*(P.q:ℝ)*log (N:ℝ) +
   2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ) +
   5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) +
   1/5000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)))
  (_d4 : 120*log (N:ℝ)<(P.q:ℝ))
  (hc56 : P.m₁<2*Mth*P.g∨P.q≤56*P.d) :
  log LHS ≤ -(3:ℝ)*(N:ℝ)*log (N:ℝ)+log (F0 N:ℝ):=by
 set L:=log (N:ℝ);set Sav:=Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ);rcases hc56 with hg_m | hd_q
 ·have hM:(0:ℝ)<(Mth:ℝ):=_kj.mpr _aL
  have _i2 : 9/40*(N:ℝ)/((Mth:ℝ)*L)≤(P.g:ℝ):=by
   have h1:(P.m₁:ℝ)≤2*(Mth:ℝ)*(P.g:ℝ):=by exact_mod_cast hg_m.le
   rw[div_le_iff₀ (by positivity)]
   have h0:=(_kE hLpos).mp _c2;nlinarith only[h0,h1,hLpos]
  have _gC : 9/40*(N:ℝ)^2/(Mth:ℝ)≤(P.g:ℝ)*(N:ℝ)*L:=by
   have h0:=(div_le_iff₀ (show 0<(Mth:ℝ)*L by positivity)).mp _i2
   rw[div_le_iff₀ hM];nlinarith only[h0,hNpos]
  have _hK : 111/100*(P.q:ℝ)*(N:ℝ)≤3/2000*(N:ℝ)^2/(Mth:ℝ):=by
   have h1:=_ky
    (mul_le_mul_of_nonneg_right hq_D hNpos.le) (by norm_num:(0:ℝ)≤111/100)
   have h2 : 111/100*((N:ℝ)^2/(Dε:ℝ))≤3/2000*((N:ℝ)^2/(Mth:ℝ)):=by
    rw[← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hDpos hM];nlinarith only[eight_hundred_mul_Mth_le_Dε,_kM (N:ℝ)]
   linarith only[h1,h2,
    show 111/100*((P.q:ℝ)*(N:ℝ))=111/100*(P.q:ℝ)*(N:ℝ) by ring,
    show 111/100*((N:ℝ)/(Dε:ℝ)*(N:ℝ)) =
     111/100*((N:ℝ)^2/(Dε:ℝ)) by ring,
    show 3/2000*((N:ℝ)^2/(Mth:ℝ))=3/2000*(N:ℝ)^2/(Mth:ℝ) by ring]
  have _hW : 10000*((N:ℝ)*L)≤(N:ℝ)^2/(Mth:ℝ):=by
   rw[le_div_iff₀ hM];have t1 : 10000*(Mth:ℝ)≤L:=by linarith only[hL,hM]
   have t2:=_kz t1 hLpos.le;have t3 : 10000*(Mth:ℝ)*L≤(N:ℝ):=by linarith only[t2,_c3,_kM L]
   have t4:=_ky t3 hNpos.le
   linarith only[t4,show 10000*((N:ℝ)*L)*(Mth:ℝ) =
    (N:ℝ)*(10000*(Mth:ℝ)*L) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have _fE : 2/1000*((N:ℝ)^2/(Mth:ℝ)) ≤
    Sav-5*(P.m₁:ℝ)*(P.d:ℝ)*L-1/5000*(P.g:ℝ)*(N:ℝ)*L:=by
   rcases _cy with hkp | hgb
   ·rcases le_or_gt (40*(P.d:ℝ)) (P.g:ℝ) with hdg | hdg
    ·have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
       -(1/20)*(P.g:ℝ):=by linarith only[hdg]
     have hm:=_kz h1 (_kB hNpos.le hLpos.le)
     have h80:(80:ℝ)≤(P.g:ℝ):=by
      refine le_trans ?_ _i2
      rw[le_div_iff₀ (by positivity)]
      have t : 400*(Mth:ℝ)≤L:=by linarith only[hL,hM]
      have m:=_ky t hLpos.le
      linarith only[m,_c3,show L*(400*(Mth:ℝ))=400*((Mth:ℝ)*L) by ring,
       show L*L=L^2 by ring]
     have h2NL : 2*(N:ℝ)*L≤1/40*(P.g:ℝ)*(N:ℝ)*L:=by
      nlinarith only[h80,_kB hNpos.le hLpos.le]
     have hkd : 4/25*(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
      rw[le_div_iff₀ hm1p];have t1:(P.m₁:ℝ)*L≤5*(N:ℝ):=(_kH hLpos).mp _c7 |>.le;have t2:=mul_le_mul_of_nonneg_left t1 (show 0≤(P.d:ℝ)*(N:ℝ) by positivity)
      have t3:=_kz hkp (_ki (α:=ℝ) P.d);nlinarith only[t2,t3]
     have hd0 : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
      nlinarith only[_dS,hkd,_cv,_kB (_ki (α:=ℝ) P.d) hNpos.le]
     dsimp only[Sav]
     linarith only[_cS,hm,h2NL,hd0,_gC,_kB hNpos.le hLpos.le,
      show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
      show 9/40*(N:ℝ)^2/(Mth:ℝ)=9/40*((N:ℝ)^2/(Mth:ℝ)) by ring,
            show (1/5000*(P.g:ℝ) -
             (1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
       1/5000*(P.g:ℝ)*(N:ℝ)*L -
       ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
      show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) =
       -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
    ·have hkd : 3/5*(P.d:ℝ)*(N:ℝ)*L ≤
       1/2*(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
      rw[le_div_iff₀ hm1p];have t1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp _dE;have t2:=mul_le_mul_of_nonneg_left t1 (show 0≤(P.d:ℝ)*(N:ℝ) by positivity)
      have t3:=_kz hkp (_ki (α:=ℝ) P.d);nlinarith only[t2,t3]
     have _dL : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤1/100*(P.d:ℝ)*(N:ℝ)*L:=by
      nlinarith only[_dS,_cv,_kB (_ki (α:=ℝ) P.d) hNpos.le]
     have h1 : 3/1000*((N:ℝ)^2/(Mth:ℝ)) ≤
       (3/5-1/5000*40)*(P.d:ℝ)*(N:ℝ)*L:=by
      have t:(P.g:ℝ)/40≤(P.d:ℝ):=by linarith only[hdg]
      have m:=_kz t (_kB hNpos.le hLpos.le)
      linarith only[m,_gC,show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
       show 9/40*(N:ℝ)^2/(Mth:ℝ)=9/40*((N:ℝ)^2/(Mth:ℝ)) by ring,
       show (P.g:ℝ)/40*((N:ℝ)*L)=1/40*((P.g:ℝ)*(N:ℝ)*L) by ring,
       show (P.d:ℝ)*((N:ℝ)*L)=(P.d:ℝ)*(N:ℝ)*L by ring]
     have hgc : 1/5000*(P.g:ℝ)*(N:ℝ)*L ≤
       1/5000*40*(P.d:ℝ)*(N:ℝ)*L:=by
      nlinarith only[hdg,_kB hNpos.le hLpos.le]
     dsimp only[Sav]
     linarith only[_cJ,hkd,_dL,h1,hgc,_kB hNpos.le hLpos.le,
      show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
            show (0:ℝ)≤(P.d:ℝ)*(N:ℝ)*L by positivity,
      show 1/2*(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) =
       1/2*((kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)) by ring]
   ·have hd1:(P.d:ℝ)≤(N:ℝ)/1000:=(_kk.mpr hd_lt.le).trans
     (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
    have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
      -(1/20)*(P.g:ℝ):=by linarith only[hd1,hgb]
    have hm:=_kz h1 (_kB hNpos.le hLpos.le)
    have h3 : 25*(P.d:ℝ)*(N:ℝ)+2*(N:ℝ)*L ≤
      1/40*(P.g:ℝ)*(N:ℝ)*L:=by
     have h0 : 25*(P.d:ℝ)+2*L≤1/40*(P.g:ℝ)*L:=by
      have m1:=_kz hgb hLpos.le;have m2:=_ky _cv hNpos.le;linarith only[hd1,m1,m2,_cu,_cT,hLpos]
     nlinarith only[_kz h0 hNpos.le]
    dsimp only[Sav]
    linarith only[_cS,hm,_dS,h3,_gC,_kB hNpos.le hLpos.le,
     show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
     show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
     show 9/40*(N:ℝ)^2/(Mth:ℝ)=9/40*((N:ℝ)^2/(Mth:ℝ)) by ring,
          show (1/5000*(P.g:ℝ) -
           (1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
      1/5000*(P.g:ℝ)*(N:ℝ)*L -
      ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
     show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) = -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
  linarith only[_cE,_cQ,_et,_dV,_hK,_fE,_hW,
   _kB hNpos.le hLpos.le,
   show 3/2000*(N:ℝ)^2/(Mth:ℝ)=3/2000*((N:ℝ)^2/(Mth:ℝ)) by ring]
 ·have hqd:(P.q:ℝ)≤56*(P.d:ℝ):=by exact_mod_cast hd_q
  have _jb:(100:ℝ)≤(P.d:ℝ):=by linarith only[_d4,hqd,_cv]
  have _cC:=_kB hNpos.le hLpos.le;have _f9 : 100*((N:ℝ)*L)≤(P.d:ℝ)*(N:ℝ)*L:=by nlinarith only[_jb,_cC]
  rcases _cy with hkp | hgb
  ·have hkd : 6/5*(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
    rw[le_div_iff₀ hm1p];have h1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp _dE;have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤(P.d:ℝ)*(N:ℝ) by positivity)
    have h3:=_kz hkp (_ki (α:=ℝ) P.d);nlinarith only[h2,h3]
   have hqc : 111/100*(P.q:ℝ)*(N:ℝ)≤3/5*(P.d:ℝ)*(N:ℝ)*L:=by
    have t : 111/100*(P.q:ℝ)≤3/5*(P.d:ℝ)*L:=by
     nlinarith only[hqd,_cv,_jb]
    nlinarith only[_kz t hNpos.le]
   have _dL : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤1/10*(P.d:ℝ)*(N:ℝ)*L:=by
    nlinarith only[_dS,_cv,_kB (_ki (α:=ℝ) P.d) hNpos.le]
   rcases le_or_gt (40*(P.d:ℝ)) (P.g:ℝ) with hdg | hdg
   ·have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
      -(1/20)*(P.g:ℝ):=by linarith only[hdg]
    have hm:=_kz h1 _cC;dsimp only[Sav] at _cE
    linarith only[_cE,_cQ,_et,_dV,hqc,hkd,_dL,_cS,hm,_f9,_cC,
     show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
     show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
      1/5000*(P.g:ℝ)*(N:ℝ)*L -
      ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
     show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) =
      -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
   ·have hgc : 1/5000*(P.g:ℝ)*(N:ℝ)*L≤1/100*(P.d:ℝ)*(N:ℝ)*L:=by
     nlinarith only[hdg,_cC]
    dsimp only[Sav] at _cE;linarith only[_cE,_cQ,_et,_dV,hqc,hkd,_dL,hgc,_cJ,_f9,_cC]
  ·have hd1:(P.d:ℝ)≤(N:ℝ)/1000:=(_kk.mpr hd_lt.le).trans
    (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
   have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
     -(1/20)*(P.g:ℝ):=by linarith only[hd1,hgb]
   have hm:=_kz h1 _cC
   have h2 : 111/100*(P.q:ℝ)*(N:ℝ)+25*(P.d:ℝ)*(N:ℝ) ≤
     1/100*(P.g:ℝ)*(N:ℝ)*L:=by
    have t : 111/100*(P.q:ℝ)+25*(P.d:ℝ)≤1/100*(P.g:ℝ)*L:=by
     nlinarith only[hqd,hd1,hgb,_cv,_cu]
    nlinarith only[_kz t hNpos.le]
   have hg4k : 4000*((N:ℝ)*L)≤(P.g:ℝ)*(N:ℝ)*L:=by
    have t:(4000:ℝ)≤(P.g:ℝ):=by linarith only[hgb,_cu]
    nlinarith only[t,_cC]
   dsimp only[Sav] at _cE
   linarith only[_cE,_cQ,_et,_dV,_dS,_cS,hm,h2,hg4k,_cC,
    show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
    show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
     1/5000*(P.g:ℝ)*(N:ℝ)*L -
     ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
    show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) =
      -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
lemma _bN {N kept:ℕ} (P : SmallParams) {LHS Sav1:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_cv : 100000 ≤ log (N:ℝ)) (_cu:(100000:ℝ)≤(N:ℝ))
  (hD:(1000:ℝ)≤(Dε:ℝ)) (hm1p:(0:ℝ)<(P.m₁:ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (_dE:(P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (_cQ : phi N P.m₁ ≤ log (F0 N:ℝ))
  (_dS : 5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ)≤25*(P.d:ℝ)*(N:ℝ))
  (_et : 60*(P.q:ℝ)*log (N:ℝ)≤1/100*(P.q:ℝ)*(N:ℝ))
  (_dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ)≤11/10*(P.q:ℝ)*(N:ℝ))
  (_cJ : 0≤Sav1)
  (_cS : Sav1≥(1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*log (N:ℝ))
  (_cy : 4/5*(N:ℝ)^2≤(kept:ℝ)∨(N:ℝ)/25≤(P.g:ℝ))
  (_eH : 5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) -
    (kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)≤0∨(N:ℝ)/25≤(P.g:ℝ))
  (_cE : log LHS ≤ phi N P.m₁+1/100*(N:ℝ)*log (N:ℝ) +
   60*(P.q:ℝ)*log (N:ℝ)+2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ) +
   5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) +
   1/5000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)))
  (_d4 : 120*log (N:ℝ)<(P.q:ℝ))
  (hg_q : P.q≤168*P.g) :
  log LHS ≤ -(3:ℝ)*(N:ℝ)*log (N:ℝ)+log (F0 N:ℝ):=by
 set L:=log (N:ℝ);have _cC:=_kB hNpos.le hLpos.le;have hqr:(P.q:ℝ)≤168*(P.g:ℝ):=by exact_mod_cast hg_q
 have hg50:(1000:ℝ)<(P.g:ℝ):=by linarith only[_d4,hqr,_cv]
 rcases (Or.inr trivial : False∨True) with h | _
 ·exact h.elim
 ·rcases _cy with hkp | hgb
  ·rcases le_or_gt (40*(P.d:ℝ)) (P.g:ℝ) with hdg | hdg
   ·have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
      -(1/20)*(P.g:ℝ):=by linarith only[hdg]
    have hm:=_kz h1 _cC
    have h2 : 111/100*(P.q:ℝ)*(N:ℝ)≤1/100*(P.g:ℝ)*(N:ℝ)*L:=by
     have t : 111/100*(P.q:ℝ)≤1/100*(P.g:ℝ)*L:=by
      nlinarith only[hqr,_cv,hg50]
     nlinarith only[_kz t hNpos.le]
    have _gC : 1000*((N:ℝ)*L)≤(P.g:ℝ)*(N:ℝ)*L:=by
     nlinarith only[hg50,_cC]
    rcases _eH with hd0 | hgb2
    ·linarith only[_cE,_cQ,_et,_dV,_cS,hm,h2,hd0,_gC,_cC,
      show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
       1/5000*(P.g:ℝ)*(N:ℝ)*L -
       ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
      show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) =
       -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
    ·have hd1:(P.d:ℝ)≤(N:ℝ)/1000:=(_kk.mpr hd_lt.le).trans
      (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
     have h3 : 25*(P.d:ℝ)*(N:ℝ)≤1/100*(P.g:ℝ)*(N:ℝ)*L:=by
      have t : 25*(P.d:ℝ)≤1/100*(P.g:ℝ)*L:=by
       nlinarith only[hd1,hgb2,_cv,_cu]
      nlinarith only[_kz t hNpos.le]
     have hg4k : 4000*((N:ℝ)*L)≤(P.g:ℝ)*(N:ℝ)*L:=by
      have t:(4000:ℝ)≤(P.g:ℝ):=by linarith only[hgb2,_cu]
      nlinarith only[t,_cC]
     linarith only[_cE,_cQ,_et,_dV,_cS,hm,h2,_dS,h3,hg4k,_cC,
      show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
      show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
       1/5000*(P.g:ℝ)*(N:ℝ)*L -
       ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
      show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) =
       -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
   ·have hd2:(25:ℝ)≤(P.d:ℝ):=by linarith only[hg50,hdg]
    have hkd:(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
     rw[le_div_iff₀ hm1p];have h1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp _dE;have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤(P.d:ℝ)*(N:ℝ) by positivity)
     have h3:=_kz hkp (_ki (α:=ℝ) P.d);nlinarith only[h2,h3]
    have c1 : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤1/10*(P.d:ℝ)*(N:ℝ)*L:=by
     nlinarith only[_dS,_cv,_kB (_ki (α:=ℝ) P.d) hNpos.le]
    have c2 : 111/100*(P.q:ℝ)*(N:ℝ)≤1/2*(P.d:ℝ)*(N:ℝ)*L:=by
     have t : 111/100*(P.q:ℝ)≤1/2*(P.d:ℝ)*L:=by
      nlinarith only[hqr,hdg,_cv,hd2]
     nlinarith only[_kz t hNpos.le]
    have c3 : 1/5000*(P.g:ℝ)*(N:ℝ)*L≤1/100*(P.d:ℝ)*(N:ℝ)*L:=by
     nlinarith only[hdg,_cC]
    have _f9 : 25*((N:ℝ)*L)≤(P.d:ℝ)*(N:ℝ)*L:=by nlinarith only[hd2,_cC]
    linarith only[_cE,_cQ,_et,_dV,_cJ,hkd,c1,c2,c3,_f9,_cC]
  ·have hd1:(P.d:ℝ)≤(N:ℝ)/1000:=(_kk.mpr hd_lt.le).trans
    (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
   have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
     -(1/20)*(P.g:ℝ):=by linarith only[hd1,hgb]
   have hm:=_kz h1 _cC
   have h2 : 111/100*(P.q:ℝ)*(N:ℝ)+25*(P.d:ℝ)*(N:ℝ) ≤
     1/100*(P.g:ℝ)*(N:ℝ)*L:=by
    have t : 111/100*(P.q:ℝ)+25*(P.d:ℝ)≤1/100*(P.g:ℝ)*L:=by
     nlinarith only[hqr,hd1,hgb,_cv,_cu]
    nlinarith only[_kz t hNpos.le]
   have _gC : 1000*((N:ℝ)*L)≤(P.g:ℝ)*(N:ℝ)*L:=by nlinarith only[hg50,_cC]
   linarith only[_cE,_cQ,_et,_dV,_cS,hm,_dS,h2,_gC,_cC,
    show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
    show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
     1/5000*(P.g:ℝ)*(N:ℝ)*L -
     ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
    show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) = -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
lemma _bq {N kept:ℕ} (P : SmallParams) {Sav1:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_cv : 100000 ≤ log (N:ℝ)) (hD:(1000:ℝ)≤(Dε:ℝ))
  (hm1p:(0:ℝ)<(P.m₁:ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (_c7:(P.m₁:ℝ)<5*(N:ℝ)/log (N:ℝ))
  (_dS : 5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ)≤25*(P.d:ℝ)*(N:ℝ))
  (_cJ : 0≤Sav1)
  (_cS : Sav1≥(1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*log (N:ℝ))
  (_cy : 4/5*(N:ℝ)^2≤(kept:ℝ)∨(N:ℝ)/25≤(P.g:ℝ)) :
  5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) +
   1/5000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)) ≤
   -(1/1000)*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) -
   1/2*((kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ))+2*(N:ℝ)*log (N:ℝ):=by
 set L:=log (N:ℝ);have _cC:=_kB hNpos.le hLpos.le;rcases _cy with hkp | hgb
 ·have _gY : 4/25*(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
   rw[le_div_iff₀ hm1p];have h1:(P.m₁:ℝ)*L≤5*(N:ℝ):=(_kH hLpos).mp _c7 |>.le;have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤(P.d:ℝ)*(N:ℝ) by positivity)
   have h3:=_kz hkp (_ki (α:=ℝ) P.d);nlinarith only[h2,h3]
  have _dL : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤1/100*(P.d:ℝ)*(N:ℝ)*L:=by
   nlinarith only[_dS,_cv,_kB (_ki (α:=ℝ) P.d) hNpos.le]
  rcases le_or_gt (40*(P.d:ℝ)) (P.g:ℝ) with hdg | hdg
  ·have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
     -(1/20)*(P.g:ℝ):=by linarith only[hdg]
   have hm:=_kz h1 _cC
   linarith only[_cS,hm,_dL,_gY,
    show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
    show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
    show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
     1/5000*(P.g:ℝ)*(N:ℝ)*L -
     ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
    show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) = -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
  ·have h1:(1/5000+1/1000)*(P.g:ℝ)+1/100*(P.d:ℝ) ≤
     2/25*(P.d:ℝ):=by linarith only[hdg]
   have hm:=_kz h1 _cC
   linarith only[_cJ,hm,_dL,_gY,_cC,
    show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
    show ((1/5000+1/1000)*(P.g:ℝ)+1/100*(P.d:ℝ))*((N:ℝ)*L) =
     1/5000*(P.g:ℝ)*(N:ℝ)*L+1/1000*(P.g:ℝ)*(N:ℝ)*L +
     1/100*(P.d:ℝ)*(N:ℝ)*L by ring,
    show 2/25*(P.d:ℝ)*((N:ℝ)*L)=2/25*(P.d:ℝ)*(N:ℝ)*L by ring]
 ·have hd1:(P.d:ℝ)≤(N:ℝ)/1000:=(_kk.mpr hd_lt.le).trans
   (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
  have h1 : 1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)) ≤
    -(1/20)*(P.g:ℝ):=by linarith only[hd1,hgb]
  have hm:=_kz h1 _cC
  have h3 : 25*(P.d:ℝ)*(N:ℝ)≤1/100*(P.g:ℝ)*(N:ℝ)*L:=by
   have t : 25*(P.d:ℝ)≤1/100*(P.g:ℝ)*L:=by
    nlinarith only[hd1,hgb,_cv,hNpos]
   nlinarith only[_kz t hNpos.le]
  linarith only[_cS,hm,_dS,h3,
   show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
   show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity,
   show (1/5000*(P.g:ℝ)-(1/6*(P.g:ℝ)-4*(P.d:ℝ)))*((N:ℝ)*L) =
    1/5000*(P.g:ℝ)*(N:ℝ)*L -
    ((1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
   show -(1/20)*(P.g:ℝ)*((N:ℝ)*L) = -(1/20)*(P.g:ℝ)*(N:ℝ)*L by ring]
lemma _bQ {N kept:ℕ} (P : SmallParams) {LHS Sav1:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (_cv : 100000 ≤ log (N:ℝ))
  (_c3 : 10000*log (N:ℝ)^2≤(N:ℝ))
  (_cT : 10000*log (N:ℝ)≤(N:ℝ))
  (_cu:(100000:ℝ)≤(N:ℝ))
  (hD:(1000:ℝ)≤(Dε:ℝ)) (hDpos:(0:ℝ)<(Dε:ℝ))
  (hm1 : 1≤P.m₁) (hm1p:(0:ℝ)<(P.m₁:ℝ)) (hm1_N : P.m₁ < N) (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_D:(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq6:(P.q:ℝ)≤(N:ℝ)/1000000)
  (_c7:(P.m₁:ℝ)<5*(N:ℝ)/log (N:ℝ))
  (_d9:∀ m:ℕ,1 ≤ m→(m:ℝ)<9/20*(N:ℝ)/log (N:ℝ) →
   phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2)
  (_d':∀ m:ℕ,11/20*(N:ℝ)/log (N:ℝ)<(m:ℝ) → m < N →
   phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2)
  (_cJ : 0≤Sav1)
  (_cS : Sav1≥(1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*log (N:ℝ))
  (_cy : 4/5*(N:ℝ)^2≤(kept:ℝ)∨(N:ℝ)/25≤(P.g:ℝ))
  (_cE : log LHS ≤ phi N P.m₁+1/100*(N:ℝ)*log (N:ℝ) +
   60*(P.q:ℝ)*log (N:ℝ) +
   2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ) +
   5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) +
   1/5000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)))
  (_cU : _4 N P)
  (_d5:¬ (9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ) ∧
   (P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ) ∧
   (P.q:ℝ)≤120*log (N:ℝ))) :
  log LHS ≤ -(3:ℝ)*(N:ℝ)*log (N:ℝ)+log (F0 N:ℝ):=by
 set L:=log (N:ℝ);set Sav:=Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ);have _:=_cJ;have _:=_cS
 have _dS : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤25*(P.d:ℝ)*(N:ℝ):=by
  have h1:(P.m₁:ℝ)*L≤5*(N:ℝ):=(_kH hLpos).mp _c7 |>.le;nlinarith only[_kz h1 (_ki (α:=ℝ) P.d)]
 have _fo:=_bq P hNpos hLpos _cv hD hm1p hd_lt hm1_D _c7 _dS
  _cJ _cS _cy
 have _et : 60*(P.q:ℝ)*L≤1/100*(P.q:ℝ)*(N:ℝ):=by
  have t : 6000*L≤(N:ℝ):=by linarith only[_cT,hLpos]
  have m:=_ky t (_ki (α:=ℝ) P.q);linarith only[m,show (P.q:ℝ)*(6000*L)=6000*((P.q:ℝ)*L) by ring]
 have _dp:(phi N P.m₁ - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2) →
   log LHS ≤ -(3:ℝ)*(N:ℝ)*L+log (F0 N:ℝ):=fun _ia=>by
  have _dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*L≤1/1000*(N:ℝ)^2:=by
   have h1:(P.m₁:ℝ)*L≤5*(N:ℝ):=(_kH hLpos).mp _c7 |>.le;nlinarith only[mul_le_mul hq6 h1 (by positivity) (by positivity)]
  have h3NL : 6*(N:ℝ)*L≤1/1000*(N:ℝ)^2:=by
   have m:=_ky _cT hNpos.le
   linarith only[m,_kM (N:ℝ),
    show (N:ℝ)*(10000*L)=10000*((N:ℝ)*L) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have h60q' : 60*(P.q:ℝ)*L≤1/1000*(N:ℝ)^2:=by
   have m:=_kz hq6 hNpos.le;nlinarith only[_et,m,_kM (N:ℝ)]
  dsimp only[Sav] at _cE
  linarith only[_cE,_ia,_dV,h3NL,h60q',_fo,_kB hNpos.le hLpos.le,
   sq_nonneg (N:ℝ),show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
   show (0:ℝ)≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) by positivity]
 by_cases _dE:(P.m₁:ℝ)≤11/20*(N:ℝ)/L
 swap
 ·push Not at _dE;exact _dp (_d' P.m₁ _dE hm1_N)
 by_cases _c2 : 9/20*(N:ℝ)/L≤(P.m₁:ℝ)
 swap
 ·push Not at _c2;exact _dp (_d9 P.m₁ hm1 _c2)
 have _cQ : phi N P.m₁ ≤ log (F0 N:ℝ):=_az hm1 hm1_N
 have _dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*L≤11/10*(P.q:ℝ)*(N:ℝ):=by
  have h1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp _dE;nlinarith only[_ky h1 (_ki (α:=ℝ) P.q)]
 have _eH : 5*(P.m₁:ℝ)*(P.d:ℝ)*L-(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)≤0 ∨
   (N:ℝ)/25≤(P.g:ℝ):=by
  rcases _cy with hkp | hgb
  ·left
   have hkd : 4/25*(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
    rw[le_div_iff₀ hm1p];have h1:(P.m₁:ℝ)*L≤5*(N:ℝ):=(_kH hLpos).mp _c7 |>.le;have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤(P.d:ℝ)*(N:ℝ) by positivity)
    have h3:=_kz hkp (_ki (α:=ℝ) P.d);nlinarith only[h2,h3]
   nlinarith only[_dS,hkd,_cv,_kB (_ki (α:=ℝ) P.d) hNpos.le]
  ·exact Or.inr hgb
 have _d4 : 120*L<(P.q:ℝ):=by
  by_contra hle;push Not at hle;exact _d5 ⟨_c2,_dE,hle⟩
 rcases _cU with hlo | hhi | hq0 | hg_q | hg_m | hd_q
 ·exact _dp (_d9 P.m₁ hm1 hlo)
 ·exact _dp (_d' P.m₁ hhi hm1_N)
 ·exfalso;rw[hq0,cast_zero] at _d4;linarith only[_d4,hLpos]
 ·exact _bN P hNpos hLpos _cv _cu hD hm1p hd_lt hm1_D _dE _cQ
   _dS _et _dV _cJ _cS _cy _eH _cE _d4 hg_q
 ·exact _aY P hNpos hLpos hL _cv _c3 _cT _cu hD hDpos
   hm1p hd_lt hm1_D hq_D _c7 _dE _c2 _cQ _dS _et _dV _cJ _cS
   _cy _cE _d4 (Or.inl hg_m)
 ·exact _aY P hNpos hLpos hL _cv _c3 _cT _cu hD hDpos
   hm1p hd_lt hm1_D hq_D _c7 _dE _c2 _cQ _dS _et _dV _cJ _cS
   _cy _cE _d4 (Or.inr hd_q)
lemma _bS {N a kept:ℕ} (P : SmallParams) {LHS Sav1:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_cv : 100000 ≤ log (N:ℝ))
  (_cT : 10000*log (N:ℝ)≤(N:ℝ))
  (hD:(1000:ℝ)≤(Dε:ℝ))
  (hm1 : 1≤P.m₁) (hm1p:(0:ℝ)<(P.m₁:ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_D:(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_a:(P.q:ℝ)≤(a:ℝ)) (_cL:(a:ℝ)≤(N:ℝ))
  (_el:(P.m₁:ℝ)≤(N:ℝ)/(10*log (N:ℝ)))
  (_ia : phi N P.m₁ - log (F0 N:ℝ) ≤
   -(1/5)*(N:ℝ)^2*log ((N:ℝ)/((P.m₁:ℝ)*log (N:ℝ))))
  (_cS : Sav1≥(1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*log (N:ℝ))
  (_cy : 4/5*(N:ℝ)^2≤(kept:ℝ)∨(N:ℝ)/25≤(P.g:ℝ))
  (_ds : 0≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ))
  (hpre : log LHS ≤ phi N P.m₁+1/100*(N:ℝ)*log (N:ℝ) +
   1/10000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) +
   2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ) +
   5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) +
   (P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) -
   Sav1-(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)) :
  log LHS ≤ -(3:ℝ)*(N:ℝ)*log (N:ℝ)+log (F0 N:ℝ):=by
 set L:=log (N:ℝ);set c':=(N:ℝ)/((P.m₁:ℝ)*L)
 have _jh : 10 ≤ c':=by
  dsimp[c'];rw[le_div_iff₀ (by positivity)]
  have h0:=(le_div_iff₀ (show (0:ℝ)<10*L by positivity)).mp _el
  linarith only[h0,show 10*((P.m₁:ℝ)*L)=(P.m₁:ℝ)*(10*L) by ring]
 have _gs:(2:ℝ) ≤ log c' :=
  (le_trans (by norm_num) log_ten_gt.le).trans (log_le_log (by norm_num) _jh)
 have hsm:=_kz
  (_bM hNpos (Nat.one_le_cast.mpr hm1) (_ki (α:=ℝ) P.q)
   hq_D (_ki (α:=ℝ) P.g) (by linarith only[_cv]) _jh) hNpos.le
 have hnn : 0 ≤ log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) :=
  log_nonneg (by linarith[show (0:ℝ)≤((P.g:ℝ)+2)/(P.m₁:ℝ) by positivity])
 have _d8:∀ u x:ℝ,u≤(N:ℝ)→0 ≤ u→0 ≤ x → x≤(P.g:ℝ)+2 →
   (P.q:ℝ)*u*log (1+x/(P.m₁:ℝ)) ≤
    3*(N:ℝ)^2/(Dε:ℝ)*log c'+1/20*(P.g:ℝ)*(N:ℝ)*L:=by
  intro u x hu hu0 hx0 hx
  have hll : log (1+x/(P.m₁:ℝ)) ≤ log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) :=
   log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_right hx hm1p.le) 1)
  calc
   (P.q:ℝ)*u*log (1+x/(P.m₁:ℝ))
    ≤ (P.q:ℝ)*u*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) :=
     _ky hll (_kB (_ki (α:=ℝ) P.q) hu0)
   _≤(P.q:ℝ)*(N:ℝ)*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) :=
     _kz
      (_ky hu (_ki (α:=ℝ) P.q)) hnn
   _=(P.q:ℝ)*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ))*(N:ℝ):=by ring
   _ ≤ _:=hsm.trans (le_of_eq (by ring))
 have _iW:=_d8 (P.q:ℝ) ((P.g:ℝ)+2) (hq_a.trans _cL)
  (cast_nonneg (α:=ℝ) P.q) (by positivity) le_rfl
 rw[← sq] at _iW
 have hinf2:=_d8 (a:ℝ) ((P.c₁:ℝ)+(P.wR:ℝ)+1) _cL
  (cast_nonneg (α:=ℝ) a) (by positivity) (by
   dsimp[SmallParams.g];push_cast
   linarith only[_ki (α:=ℝ) P.r₁,_ki (α:=ℝ) P.r₂p,
    _ki (α:=ℝ) P.wL,_ki (α:=ℝ) P.w₂])
 have hinf3:=_d8 (a:ℝ) ((P.r₁:ℝ)+(P.wL:ℝ)+1) _cL
  (cast_nonneg (α:=ℝ) a) (by positivity) (by
   dsimp[SmallParams.g];push_cast
   linarith only[_ki (α:=ℝ) P.c₁,_ki (α:=ℝ) P.r₂p,
    _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂])
 have _hr:(P.m₁:ℝ)*L≤(N:ℝ)/10:=by
  have h0:=(le_div_iff₀ (show (0:ℝ)<10*L by positivity)).mp _el
  linarith only[h0,show (P.m₁:ℝ)*(10*L)=10*((P.m₁:ℝ)*L) by ring]
 have _dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*L≤1/5000*(N:ℝ)^2:=by
  have h2:(P.q:ℝ)≤(N:ℝ)/1000:=hq_D.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
  have hm:=mul_le_mul h2 _hr (by positivity) (by positivity)
  linarith only[hm,show (P.q:ℝ)*((P.m₁:ℝ)*L)=(P.q:ℝ)*(P.m₁:ℝ)*L by ring,
   show (N:ℝ)/1000*((N:ℝ)/10)=1/10000*(N:ℝ)^2 by ring]
 have _dS : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤1/2*(P.d:ℝ)*(N:ℝ):=by
  have hm:=_kz _hr (_ki (α:=ℝ) P.d)
  linarith only[hm,show (P.m₁:ℝ)*L*(P.d:ℝ)=(P.m₁:ℝ)*(P.d:ℝ)*L by ring,
   show (N:ℝ)/10*(P.d:ℝ)=1/10*((P.d:ℝ)*(N:ℝ)) by ring]
 have h9D : 9*((N:ℝ)^2/(Dε:ℝ)*log c') ≤
   1/100*((N:ℝ)^2*log c'):=by
  have h1:(N:ℝ)^2/(Dε:ℝ)≤(N:ℝ)^2/1000 :=
   div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hD
  have hcl : 0 ≤ log c':=by linarith only[_gs]
  have hm:=_kz h1 hcl
  linarith only[hm,_kB (_kM (N:ℝ)) hcl,
   show (N:ℝ)^2/1000*log c'=1/1000*((N:ℝ)^2*log c') by ring]
 have _hB : 1/10000*(P.g:ℝ)*(N:ℝ)*L+3/20*(P.g:ℝ)*(N:ℝ)*L +
   1/2*(P.d:ℝ)*(N:ℝ) - Sav1-(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) ≤
   2*(N:ℝ)*L:=by
  rcases _cy with hkp | hgb
  ·have hkd : 8*(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
    rw[le_div_iff₀ hm1p]
    have m1:=_ky _hr
     (_kB (_ki (α:=ℝ) P.d) hNpos.le)
    have m2:=_kz hkp (_ki (α:=ℝ) P.d)
    linarith only[m1,m2,
     show (P.d:ℝ)*(N:ℝ)*((P.m₁:ℝ)*L) =
      (P.d:ℝ)*(N:ℝ)*L*(P.m₁:ℝ) by ring,
     show (P.d:ℝ)*(N:ℝ)*((N:ℝ)/10)=1/10*((N:ℝ)^2*(P.d:ℝ)) by ring,
     show 4/5*(N:ℝ)^2*(P.d:ℝ)=4/5*((N:ℝ)^2*(P.d:ℝ)) by ring]
   have _f9:(P.d:ℝ)*(N:ℝ)≤(P.d:ℝ)*(N:ℝ)*L:=by
    have m:=_ky (show (1:ℝ)≤L by linarith only[_cv])
     (_kB (_ki (α:=ℝ) P.d) hNpos.le)
    linarith only[m,show (P.d:ℝ)*(N:ℝ)*1=(P.d:ℝ)*(N:ℝ) by ring]
   linarith only[_cS,hkd,_f9,show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
    show (0:ℝ)≤(P.d:ℝ)*(N:ℝ)*L by positivity]
  ·have hD6:(1000000:ℝ)≤(Dε:ℝ):=million_le_Dε
   have hd_sm:(P.d:ℝ)≤(N:ℝ)/1000000:=(_kk.mpr hd_lt.le).trans
    (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6))
   have hdg : 5*(P.d:ℝ)≤1/100*(P.g:ℝ):=by linarith only[hd_sm,hgb,hNpos]
   have hm:=_kz hdg (_kB hNpos.le hLpos.le)
   have _f9:(P.d:ℝ)*(N:ℝ)≤(P.d:ℝ)*(N:ℝ)*L:=by
    have m:=_ky (show (1:ℝ)≤L by linarith only[_cv])
     (_kB (_ki (α:=ℝ) P.d) hNpos.le)
    linarith only[m,show (P.d:ℝ)*(N:ℝ)*1=(P.d:ℝ)*(N:ℝ) by ring]
   linarith only[_cS,_ds,hm,_f9,
    show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
    show (0:ℝ)≤(P.d:ℝ)*(N:ℝ)*L by positivity]
 have h3NL : 3*(N:ℝ)*L≤1/100*(N:ℝ)^2:=by
  have m:=_ky _cT hNpos.le
  linarith only[m,_kM (N:ℝ),
   show (N:ℝ)*(10000*L)=10000*((N:ℝ)*L) by ring,
   show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
 have hc2:=_ky _gs (_kM (N:ℝ))
 change phi N P.m₁ - log (F0 N:ℝ) ≤ -(1/5)*(N:ℝ)^2*log c' at _ia
 linarith only[hpre,_iW,hinf2,hinf3,_dV,_dS,h9D,_hB,h3NL,hc2,_ia,
  _kM (N:ℝ),_kB hNpos.le hLpos.le,
  show 3*(N:ℝ)^2/(Dε:ℝ)*log c' =
   3*((N:ℝ)^2/(Dε:ℝ)*log c') by ring,
  show -(1/5)*(N:ℝ)^2*log c' = -(1/5)*((N:ℝ)^2*log c') by ring,
  show (N:ℝ)^2*2=2*(N:ℝ)^2 by ring]
lemma _bF {N a:ℕ} (P : SmallParams)
  (hLpos : 0 < log (N:ℝ)) (hm1p:(0:ℝ)<(P.m₁:ℝ))
  (hq6:(P.q:ℝ)≤(N:ℝ)/1000000) (hq_a:(P.q:ℝ)≤(a:ℝ))
  (_cL:(a:ℝ)≤(N:ℝ))
  (_ez:(N:ℝ)/(10*log (N:ℝ))<(P.m₁:ℝ)) :
  (P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) ≤
   1/10000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) +
   60*(P.q:ℝ)*log (N:ℝ):=by
 set L:=log (N:ℝ)
 have hll:∀ x:ℝ,0 ≤ x → log (1+x/(P.m₁:ℝ)) ≤ x/(P.m₁:ℝ):=fun x hx=>by
  linarith[log_le_sub_one_of_pos (show 0<1+x/(P.m₁:ℝ) by positivity)]
 have h1:=mul_le_mul_of_nonneg_left (hll ((P.g:ℝ)+2) (by positivity)) (sq_nonneg (P.q:ℝ))
 have h2:=mul_le_mul_of_nonneg_left (hll ((P.c₁:ℝ)+(P.wR:ℝ)+1) (by positivity))
  (by positivity : 0≤(P.q:ℝ)*(a:ℝ))
 have h3:=mul_le_mul_of_nonneg_left (hll ((P.r₁:ℝ)+(P.wL:ℝ)+1) (by positivity))
  (by positivity : 0≤(P.q:ℝ)*(a:ℝ))
 have hc_g:(P.c₁:ℝ)+(P.wR:ℝ)+1≤(P.g:ℝ)+2:=by
  dsimp only[SmallParams.g];push_cast
  linarith only[_ki (α:=ℝ) P.r₁,_ki (α:=ℝ) P.r₂p,
   _ki (α:=ℝ) P.wL,_ki (α:=ℝ) P.w₂]
 have hr_g:(P.r₁:ℝ)+(P.wL:ℝ)+1≤(P.g:ℝ)+2:=by
  dsimp only[SmallParams.g];push_cast
  linarith only[_ki (α:=ℝ) P.c₁,_ki (α:=ℝ) P.r₂p,
   _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
 have hsum:(P.q:ℝ)^2*(((P.g:ℝ)+2)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*(((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
   (P.q:ℝ)*(a:ℝ)*(((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) ≤
   3*(P.q:ℝ)*(N:ℝ)*((P.g:ℝ)+2)/(P.m₁:ℝ):=by
  rw[← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div];refine div_le_div_of_nonneg_right ?_ hm1p.le
  have hqN:(P.q:ℝ)≤(N:ℝ):=hq_a.trans _cL
  have s1:(P.q:ℝ)^2*((P.g:ℝ)+2)≤(P.q:ℝ)*(N:ℝ)*((P.g:ℝ)+2):=by
   rw[sq];exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hqN (cast_nonneg (α:=ℝ) P.q)) (by positivity)
  have s2:(P.q:ℝ)*(a:ℝ)*((P.c₁:ℝ)+(P.wR:ℝ)+1) ≤
    (P.q:ℝ)*(N:ℝ)*((P.g:ℝ)+2) :=
   _kA (_ky _cL (_ki (α:=ℝ) P.q)) hc_g
    (by positivity) (by positivity)
  have s3:(P.q:ℝ)*(a:ℝ)*((P.r₁:ℝ)+(P.wL:ℝ)+1) ≤
    (P.q:ℝ)*(N:ℝ)*((P.g:ℝ)+2) :=
   _kA (_ky _cL (_ki (α:=ℝ) P.q)) hr_g
    (by positivity) (by positivity)
  linarith only[s1,s2,s3]
 have hNm:(N:ℝ)/(P.m₁:ℝ)≤10*L:=by
  rw[div_le_iff₀ hm1p];have h0:=(div_lt_iff₀ (show (0:ℝ)<10*L by positivity)).mp _ez
  linarith only[h0,show 10*L*(P.m₁:ℝ)=(P.m₁:ℝ)*(10*L) by ring]
 have _c4 : 3*(P.q:ℝ)*(N:ℝ)*((P.g:ℝ)+2)/(P.m₁:ℝ) =
   (3*(P.q:ℝ)*(P.g:ℝ)+6*(P.q:ℝ))*((N:ℝ)/(P.m₁:ℝ)):=by ring
 have hstep:=_ky hNm
  (show 0≤3*(P.q:ℝ)*(P.g:ℝ)+6*(P.q:ℝ) by positivity)
 have hqg2 : 30*(P.q:ℝ)*(P.g:ℝ)*L≤1/10000*(P.g:ℝ)*(N:ℝ)*L:=by
  have hm:=_kz hq6
   (_kB (_ki (α:=ℝ) P.g) hLpos.le)
  linarith only[hm,show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
   show (P.q:ℝ)*((P.g:ℝ)*L)=(P.q:ℝ)*(P.g:ℝ)*L by ring,
   show (N:ℝ)/1000000*((P.g:ℝ)*L) =
    1/1000000*((P.g:ℝ)*(N:ℝ)*L) by ring]
 linarith only[h1,h2,h3,hsum,_c4,hstep,hqg2,
  show (3*(P.q:ℝ)*(P.g:ℝ)+6*(P.q:ℝ))*(10*L) =
   30*(P.q:ℝ)*(P.g:ℝ)*L+60*(P.q:ℝ)*L by ring]
lemma _bR {N:ℕ} (P : SmallParams) {LHS Sav:ℝ}
  (hNpos:(0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (_cT : 10000*log (N:ℝ)≤(N:ℝ)) (hD:(1000:ℝ)≤(Dε:ℝ))
  (hm1p:(0:ℝ)<(P.m₁:ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ)) (hq6:(P.q:ℝ)≤(N:ℝ)/1000000)
  (_e2 : 5*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ))
  (_gB:∀ m:ℕ,5*(N:ℝ)/log (N:ℝ)≤(m:ℝ) → m ≤ N/3 →
   phi N m - log (F0 N:ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*log (N:ℝ))
  (_hO : 0≤Sav)
  (_hQ:(1/6*(P.g:ℝ)-4*(P.d:ℝ)-2)*(N:ℝ)*log (N:ℝ)≤Sav)
  (_cE : log LHS ≤ phi N P.m₁+1/100*(N:ℝ)*log (N:ℝ) +
   60*(P.q:ℝ)*log (N:ℝ)+2*(P.q:ℝ)*(P.m₁:ℝ)*log (N:ℝ) +
   5*(P.m₁:ℝ)*(P.d:ℝ)*log (N:ℝ) +
   1/5000*(P.g:ℝ)*(N:ℝ)*log (N:ℝ) - Sav) :
  log LHS ≤ -(3:ℝ)*(N:ℝ)*log (N:ℝ)+log (F0 N:ℝ):=by
 set L:=log (N:ℝ)
 have hm3 : P.m₁ ≤ N/3:=by
  have h1:(P.m₁:ℝ)≤(N:ℝ)/1000:=hm1_D.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
  have h2 : 3*P.m₁ ≤ N:=_kk.mp (show ((3*P.m₁:ℕ):ℝ)≤(N:ℝ) by
   push_cast;linarith only[h1,hNpos])
  omega
 have _ia:=_gB P.m₁ _e2 hm3
 have _dS : 5*(P.m₁:ℝ)*(P.d:ℝ)*L≤1/200*(P.m₁:ℝ)*(N:ℝ)*L:=by
  have hd1:(P.d:ℝ)≤(N:ℝ)/1000:=(_kk.mpr hd_lt.le).trans
   (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
  have hm:=_ky hd1 (_kB hm1p.le hLpos.le)
  linarith only[hm,
   show (P.m₁:ℝ)*L*(P.d:ℝ)=(P.m₁:ℝ)*(P.d:ℝ)*L by ring,
   show (P.m₁:ℝ)*L*((N:ℝ)/1000)=1/1000*((P.m₁:ℝ)*(N:ℝ)*L) by ring]
 have _dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*L≤1/500*(P.m₁:ℝ)*(N:ℝ)*L:=by
  have hm:=_kz hq6 (_kB hm1p.le hLpos.le)
  linarith only[hm,show (0:ℝ)≤(P.m₁:ℝ)*(N:ℝ)*L by positivity,
   show (P.q:ℝ)*((P.m₁:ℝ)*L)=(P.q:ℝ)*(P.m₁:ℝ)*L by ring,
   show (N:ℝ)/1000000*((P.m₁:ℝ)*L) =
    1/1000000*((P.m₁:ℝ)*(N:ℝ)*L) by ring]
 have _et : 60*(P.q:ℝ)*L≤1/10*(N:ℝ)*L:=by
  have hm:=_kz hq6 hLpos.le
  linarith only[hm,_kB hNpos.le hLpos.le,
   show (N:ℝ)/1000000*L=1/1000000*((N:ℝ)*L) by ring]
 have _hC : 1/5000*(P.g:ℝ)*(N:ℝ)*L - Sav ≤
   1/100*(P.m₁:ℝ)*(N:ℝ)*L+2*(N:ℝ)*L:=by
  rcases le_or_gt (P.g:ℝ) (30*(P.m₁:ℝ)) with h30 | h30
  ·have hm:=_kz h30 (_kB hNpos.le hLpos.le)
   nlinarith only[_hO,hm,show (0:ℝ)≤(P.m₁:ℝ)*(N:ℝ)*L by positivity,
    _kB hNpos.le hLpos.le]
  ·have hd_m:(P.d:ℝ)≤(P.m₁:ℝ):=_kk.mpr hd_lt.le
   have h1 : 1/5000*(P.g:ℝ)-1/6*(P.g:ℝ)+4*(P.d:ℝ)≤0:=by
    linarith only[h30,hd_m]
   have hm:=_kz h1 (_kB hNpos.le hLpos.le)
   nlinarith only[_hQ,hm,show (0:ℝ)≤(P.m₁:ℝ)*(N:ℝ)*L by positivity,
    _kB hNpos.le hLpos.le]
 have hmNL : 5*(N:ℝ)^2≤(P.m₁:ℝ)*(N:ℝ)*L:=by
  have h0:=(_kE hLpos).mp _e2;have hm:=_kz h0 hNpos.le
  linarith only[hm,show (P.m₁:ℝ)*L*(N:ℝ)=(P.m₁:ℝ)*(N:ℝ)*L by ring,
   show 5*(N:ℝ)*(N:ℝ)=5*(N:ℝ)^2 by ring]
 have _ju:(N:ℝ)*L≤1/100*(N:ℝ)^2:=by
  have m:=_ky _cT hNpos.le
  linarith only[m,_kM (N:ℝ),
   show (N:ℝ)*(10000*L)=10000*((N:ℝ)*L) by ring,
   show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
 linarith only[_cE,_ia,_dS,_dV,_et,_hC,hmNL,_ju,_kM (N:ℝ),
  show (0:ℝ)≤(P.m₁:ℝ)*(N:ℝ)*L by positivity,mul_nonneg hNpos.le hLpos.le]
lemma _bP {N:ℕ}
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (_df : log (N:ℝ)^4≤(N:ℝ))
  (_eD :
   (∀ m:ℕ,1 ≤ m→(m:ℝ)<9/20*(N:ℝ)/log (N:ℝ) →
    phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
   (∀ m:ℕ,1 ≤ m→(m:ℝ)≤(N:ℝ)/(10*log (N:ℝ)) →
    phi N m - log (F0 N:ℝ) ≤
     -(1/5)*(N:ℝ)^2*log ((N:ℝ)/((m:ℝ)*log (N:ℝ)))) ∧
   (∀ m:ℕ,11/20*(N:ℝ)/log (N:ℝ)<(m:ℝ) → m < N →
    phi N m - log (F0 N:ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
   (∀ m:ℕ,5*(N:ℝ)/log (N:ℝ)≤(m:ℝ) → m ≤ N/3 →
    phi N m - log (F0 N:ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*log (N:ℝ)))
  (P : SmallParams) (hm1 : 1≤P.m₁)
  (_e3:(N:ℝ)/log (N:ℝ)^2≤(P.m₁:ℝ))
  (_dU : Dε*(P.m₁+P.q)≤N) (hd_lt : P.d < P.m₁)
  (_dm : P.r₁ ≤ P.q) (_dy : P.c₁ ≤ P.q)
  (_dJ : P.r₂p ≤ P.q - P.r₁∧P.wL+P.w₂ ≤ N - P.m₁ - P.q∧P.wR ≤ N - P.m₁ - P.q)
  (_cU : _4 N P)
  (_d5:¬ (9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ) ∧
   (P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ) ∧
   (P.q:ℝ)≤120*log (N:ℝ))) :
  let a:=N - P.m₁ - P.q;let kp:=(P.r₂p+4)/5;let fL:=max ((P.wL+2)/3) P.w₂;let fR:=(P.wR+2)/3;let bd:=2*P.d+1;let kept:=(a - bd - fL)*(a - bd - fR);let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  ((_aF N P*(2^(3*N)*N^(2*(kp+fL+fR)) *
   (P.m₁+P.r₁+P.wL+1)^((P.q - P.r₁ - kp)*a) *
   (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept)):ℕ):ℝ) ≤
   exp (-(3:ℝ)*(N:ℝ)*log (N:ℝ))*(F0 N:ℝ):=by
 intro a kp fL fR bd kept omitA;set L:=log (N:ℝ)
 have _cv : 100000≤L:=by
  have:(1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr _aL;nlinarith
 have hLpos : 0 < L:=by linarith only[_cv]
 have hNpos:(0:ℝ)<(N:ℝ):=_kJ (_kL hLpos 4) _df
 have _c3 : 10000*L^2≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^2:=by nlinarith only[_cv]
  have t2:=_kz t1 (_kM L);linarith only[t2,_df,show L^2*L^2=L^4 by ring]
 have _cT : 10000*L≤(N:ℝ):=by
  have t : L ≤ L^2:=by nlinarith only[_cv]
  linarith only[t,_c3]
 have _cu:(100000:ℝ)≤(N:ℝ):=by linarith only[_cT,_cv]
 have hN2 : 2≤N:=_kk.mp (show (2:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hD:(1000:ℝ)≤(Dε:ℝ):=thousand_le_Dε;have hDpos:(0:ℝ)<(Dε:ℝ):=by linarith
 have hmq_le:(P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ):=by
  rw[le_div_iff₀ hDpos];exact_mod_cast (by linarith:(P.m₁+P.q)*Dε ≤ N)
 have hm1_D:(P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ):=by linarith[_ki (α:=ℝ) P.q]
 have hq_D:(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ):=by linarith[_ki (α:=ℝ) P.m₁]
 have hm1_N : P.m₁ < N:=cast_lt.mp (lt_of_le_of_lt hm1_D
  (by rw[div_lt_iff₀ hDpos];nlinarith))
 have _di:(a:ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ):=by
  have hmqN : P.m₁+P.q ≤ N:=by
   have:(N:ℝ)/(Dε:ℝ)≤(N:ℝ) :=
    div_le_self hNpos.le (by linarith:(1:ℝ)≤(Dε:ℝ))
   exact_mod_cast hmq_le.trans this
  rw[show a=N-(P.m₁+P.q) by omega,cast_sub hmqN];push_cast;ring
 have _cA : 99/100*(N:ℝ)≤(a:ℝ):=by
  have:(N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
  linarith
 have _cL:(a:ℝ)≤(N:ℝ):=by
  linarith[_ki (α:=ℝ) P.m₁,_ki (α:=ℝ) P.q]
 have _cG : 9/10*L ≤ log (P.m₁:ℝ):=by
  have h1:=log_le_log (by positivity) _e3
  rw[log_div hNpos.ne' (by positivity),log_pow] at h1;push_cast at h1
  have h2 : log L ≤ L/20:=by
   have:=log_le_sub_one_of_pos (show 0 < L/100 by positivity)
   rw[log_div hLpos.ne' (by norm_num)] at this
   have : log (100:ℝ)<10:=by
    rw[Real.log_lt_iff_lt_exp (by norm_num)]
    have h:=Real.exp_one_gt_d9
    have h5:(100:ℝ) < exp 1^(10:ℕ):=by
     have:(2:ℝ)^(10:ℕ) ≤ exp 1^(10:ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 10
     linarith[show (2:ℝ)^(10:ℕ)=1024 by norm_num]
    rwa [← Real.exp_nat_mul,show ((10:ℕ):ℝ)*1=10 by norm_num] at h5
   linarith
  linarith
 have _de : 0 ≤ log (P.m₁:ℝ):=by linarith
 have _ey : 1≤P.m₁ - P.d:=by omega
 have hF0_pos:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi hN2)
 set LHS:ℝ:=((_aF N P*(2^(3*N)*N^(2*(kp+fL+fR)) *
  (P.m₁+P.r₁+P.wL+1)^((P.q - P.r₁ - kp)*a) *
  (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept)):ℕ):ℝ)
 have _gG : 0 < LHS:=by
  dsimp[LHS,_aF];push_cast;positivity
 rw[← Real.log_le_log_iff _gG (by positivity),
  log_mul (by positivity) hF0_pos.ne',log_exp]
 have ha1 : 1 ≤ a:=Nat.one_le_cast.mp (show (1:ℝ)≤(a:ℝ) by linarith only[_cA,_cu])
 have _d6:=_b7 P hNpos hLpos hm1 hd_lt _dm _dy hm1_N ha1
  _dJ.2.1 _dJ.2.2 _di
 dsimp only at _d6
 have _dr : log (P.m₁:ℝ)≤L :=
  _kc (_kj.mpr hm1) (_kk.mpr hm1_N.le)
 have _cS:=_bE P hNpos hLpos (by linarith only[_cu]) hD hd_lt hm1_D
  _dJ.1 _dJ.2.1 _dJ.2.2 _cA _cL _cG _dr
 dsimp only at _cS
 have _cy : 4/5*(N:ℝ)^2≤(kept:ℝ)∨(N:ℝ)/25≤(P.g:ℝ):=by
  by_cases hfg:(fL:ℝ)≤(N:ℝ)/20∧(fR:ℝ)≤(N:ℝ)/20
  ·left
   have _fq:(bd:ℝ)≤(N:ℝ)/400:=by
    have hd_r:(P.d:ℝ)≤(P.m₁:ℝ):=_kk.mpr hd_lt.le
    have h1:(N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
     div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
    have _fZ:(bd:ℝ)=2*(P.d:ℝ)+1:=by simp[bd]
    linarith only[hd_r,hm1_D,h1,_cu,_fZ]
   have h1 : 9/10*(N:ℝ)≤((a - bd - fL:ℕ):ℝ):=by
    have e1 : bd ≤ a:=_kk.mp (show (bd:ℝ)≤(a:ℝ) by
     linarith only[_fq,_cA,hNpos])
    have e2 : fL ≤ a - bd:=_kk.mp (show (fL:ℝ)≤((a - bd:ℕ):ℝ) by
     rw[cast_sub e1];linarith only[hfg.1,_fq,_cA,hNpos])
    rw[cast_sub e2,cast_sub e1];linarith only[hfg.1,_fq,_cA]
   have h2 : 9/10*(N:ℝ)≤((a - bd - fR:ℕ):ℝ):=by
    have e1 : bd ≤ a:=_kk.mp (show (bd:ℝ)≤(a:ℝ) by
     linarith only[_fq,_cA,hNpos])
    have e2 : fR ≤ a - bd:=_kk.mp (show (fR:ℝ)≤((a - bd:ℕ):ℝ) by
     rw[cast_sub e1];linarith only[hfg.2,_fq,_cA,hNpos])
    rw[cast_sub e2,cast_sub e1];linarith only[hfg.2,_fq,_cA]
   dsimp only[kept];push_cast
   have hm:=mul_le_mul h1 h2 (by positivity) (by positivity)
   linarith only[hm,_kM (N:ℝ),
    show 9/10*(N:ℝ)*(9/10*(N:ℝ))=81/100*(N:ℝ)^2 by ring]
  ·right
   have hsr:(fL:ℝ)+(fR:ℝ)≤(P.g:ℝ)+2:=by
    exact_mod_cast (show fL+fR ≤ P.g+2 by dsimp[fL,fR,SmallParams.g];omega)
   have hgt:(N:ℝ)/20<(fL:ℝ)+(fR:ℝ):=by
    by_cases h1:(fL:ℝ)≤(N:ℝ)/20
    ·have h2:(N:ℝ)/20<(fR:ℝ):=lt_of_not_ge fun h2=>hfg ⟨h1,h2⟩
     linarith only[h2,_ki (α:=ℝ) fL]
    ·linarith only[not_le.mp h1,_ki (α:=ℝ) fR]
   linarith only[hsr,hgt,_cu]
 have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
 have hq_a:(P.q:ℝ)≤(a:ℝ):=by
  have h1:(N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
  linarith only[hq_D,h1,_cA,hNpos]
 have _ej : 13*(N:ℝ)+18*L+2*(P.m₁:ℝ)*L≤1/100*(N:ℝ)*L:=by
  have h1:(P.m₁:ℝ)≤(N:ℝ)/1000:=hm1_D.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
  have c1:=_kz h1 hLpos.le;have c2:=_ky _cv hNpos.le;have c3:(18:ℝ)≤1/1000*(N:ℝ):=by linarith only[_cu]
  have c4:=_kz c3 hLpos.le
  linarith only[c1,c2,c4,
   show (N:ℝ)/1000*L=1/1000*((N:ℝ)*L) by ring,
   show (N:ℝ)*100000=100000*(N:ℝ) by ring,
   show (N:ℝ)*L=1*((N:ℝ)*L) by ring]
 have hD6:(1000000:ℝ)≤(Dε:ℝ):=million_le_Dε
 have hq6:(P.q:ℝ)≤(N:ℝ)/1000000:=hq_D.trans
  (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
 have _gm : 2*(P.g:ℝ)*L+2*(P.q:ℝ)*((P.r₁:ℝ)+(P.c₁:ℝ))*L ≤
   1/10000*(P.g:ℝ)*(N:ℝ)*L:=by
  have hrc:(P.r₁:ℝ)+(P.c₁:ℝ)≤(P.g:ℝ):=by
   dsimp[SmallParams.g];push_cast
   linarith only[_ki (α:=ℝ) P.r₂p,_ki (α:=ℝ) P.wL,
    _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
  have h1 : 2*(P.q:ℝ)*((P.r₁:ℝ)+(P.c₁:ℝ)) ≤
    2/1000000*(P.g:ℝ)*(N:ℝ):=by
   have hm:=mul_le_mul hq6 hrc (by positivity) (by positivity)
   linarith only[hm,
    show (N:ℝ)/1000000*(P.g:ℝ)=1/1000000*((P.g:ℝ)*(N:ℝ)) by ring]
  have m1:=_kz h1 hLpos.le;have h2:(2:ℝ)≤1/20000*(N:ℝ):=by linarith only[_cu]
  have m2:=_kz h2 (_kB (_ki (α:=ℝ) P.g) hLpos.le)
  linarith only[m1,m2,show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity,
   show 2*((P.g:ℝ)*L)=2*(P.g:ℝ)*L by ring,
   show 1/20000*(N:ℝ)*((P.g:ℝ)*L)=1/20000*(P.g:ℝ)*(N:ℝ)*L by ring]
 have h6d : 6*(P.d:ℝ)*L≤(P.m₁:ℝ)*(P.d:ℝ)*L:=by
  have h6m:(6:ℝ)≤(P.m₁:ℝ):=le_trans
   (by rw[le_div_iff₀ (sq_pos_of_pos hLpos)];linarith only[_c3,sq_nonneg L]) _e3
  exact _kz
   (_kz h6m (_ki (α:=ℝ) P.d)) hLpos.le
 have _eX : 0≤((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ) *
   log (P.m₁:ℝ)+((min (a^2) omitA:ℕ):ℝ)*log (P.m₁:ℝ):=by positivity
 have _ds : 0≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by positivity
 rcases le_or_gt (P.m₁:ℝ) ((N:ℝ)/(10*L)) with _el | _ez
 ·exact _bS P hNpos hLpos _cv _cT hD hm1 hm1p hd_lt hm1_D hq_D hq_a _cL
   _el (_eD.2.1 P.m₁ hm1 _el) _cS _cy _ds
   (by linarith only[_d6,_ej,_gm,h6d])
 have _gy:=_bF P hLpos hm1p hq6 hq_a _cL _ez
 set Sav:=((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ) *
   log (P.m₁:ℝ) +
  ((min (a^2) omitA:ℕ):ℝ)*log (P.m₁:ℝ) +
  (kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)
 have _cE : log LHS ≤ phi N P.m₁+1/100*(N:ℝ)*L+60*(P.q:ℝ)*L +
   2*(P.q:ℝ)*(P.m₁:ℝ)*L+5*(P.m₁:ℝ)*(P.d:ℝ)*L +
   1/5000*(P.g:ℝ)*(N:ℝ)*L - Sav:=by
  set Sav1:=((P.r₁:ℝ)+(P.c₁:ℝ)+((min (P.q - P.r₁) kp:ℕ):ℝ))*(a:ℝ) *
    log (P.m₁:ℝ)+((min (a^2) omitA:ℕ):ℝ)*log (P.m₁:ℝ)
  have _eN : Sav=Sav1+(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=rfl
  have he1:(2*(P.g:ℝ)+6*(P.d:ℝ)+18)*L =
    2*(P.g:ℝ)*L+6*(P.d:ℝ)*L+18*L:=by ring
  have he2 : 2*(P.m₁:ℝ)*(2*(P.d:ℝ)+1)*L =
    4*(P.m₁:ℝ)*(P.d:ℝ)*L+2*(P.m₁:ℝ)*L:=by ring
  linarith only[_d6,_eN,he1,he2,_ej,_gm,h6d,_gy]
 rcases le_or_gt (5*(N:ℝ)/L) (P.m₁:ℝ) with _e2 | _c7
 ·exact _bR P hNpos hLpos _cT hD hm1p hd_lt hm1_D hq6 _e2 _eD.2.2.2
   (add_nonneg _eX _ds) (by linarith only[_cS,_ds]) _cE
 exact _bQ P hNpos hLpos hL _cv _c3 _cT _cu hD hDpos
  hm1 hm1p hm1_N hd_lt hm1_D hq_D hq6 _c7 _eD.1 _eD.2.2.1 _eX _cS _cy
  _cE _cU _d5
lemma _aw {N:ℕ}{α : Type*}
  (T:Finset α) (f : α → SmallParams)
  (hb:∀ o∈T,(f o).m₁ ≤ N∧(f o).q ≤ N∧(f o).r₁ ≤ N∧(f o).c₁ ≤ N ∧
   (f o).r₂p ≤ N∧(f o).wL ≤ N∧(f o).wR ≤ N∧(f o).w₂ ≤ N∧(f o).d ≤ N) :
  (T.image f).card≤(N+1)^9:=by
 let g : SmallParams → Fin 9 → Fin (N+1):=fun P i =>
  let v:=match i.1 with
   | 0=>P.m₁ | 1=>P.q | 2=>P.r₁ | 3=>P.c₁ | 4=>P.r₂p
   | 5=>P.wL | 6=>P.wR | 7=>P.w₂ | _=>P.d
  if hv : v < N+1 then ⟨v,hv⟩ else ⟨0,Nat.zero_lt_succ N⟩
 have _gx : Set.InjOn g ((T.image f:Finset SmallParams) : Set SmallParams):=by
  intro P₁ h₁ P₂ h₂ heq;rcases _jR.mp h₁ with⟨o₁,ho₁,rfl⟩
  rcases _jR.mp h₂ with⟨o₂,ho₂,rfl⟩
  rcases hP₁ : f o₁ with⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩
  rcases hP₂ : f o₂ with⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩
  have b₁:=hb o₁ ho₁;have b₂:=hb o₂ ho₂;rw[hP₁] at b₁ heq;rw[hP₂] at b₂ heq
  have step:∀ (k:Fin 9) {u v:ℕ},u ≤ N → v ≤ N →
    (g ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ k =
     if h : u < N+1 then ⟨u,h⟩ else ⟨0,Nat.zero_lt_succ N⟩) →
    (g ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩ k =
     if h : v < N+1 then ⟨v,h⟩ else ⟨0,Nat.zero_lt_succ N⟩) →
    u=v:=fun k {u v} hu hv e₁ e₂=>by
   have hc:=congr_arg Fin.val ((e₁.symm.trans (congr_fun heq k)).trans e₂)
   rwa [dif_pos (Nat.lt_succ_of_le hu),dif_pos (Nat.lt_succ_of_le hv)] at hc
  have e0 : a0=c0:=step 0 b₁.1 b₂.1 rfl rfl;have e1 : a1=c1:=step 1 b₁.2.1 b₂.2.1 rfl rfl;have e2 : a2=c2:=step 2 b₁.2.2.1 b₂.2.2.1 rfl rfl;have e3 : a3=c3:=step 3 b₁.2.2.2.1 b₂.2.2.2.1 rfl rfl;have e4 : a4=c4:=step 4 b₁.2.2.2.2.1 b₂.2.2.2.2.1 rfl rfl;have e5 : a5=c5:=step 5 b₁.2.2.2.2.2.1 b₂.2.2.2.2.2.1 rfl rfl;have e6 : a6=c6:=step 6 b₁.2.2.2.2.2.2.1 b₂.2.2.2.2.2.2.1 rfl rfl;have e7 : a7=c7:=step 7 b₁.2.2.2.2.2.2.2.1 b₂.2.2.2.2.2.2.2.1 rfl rfl;have e8 : a8=c8:=step 8 b₁.2.2.2.2.2.2.2.2 b₂.2.2.2.2.2.2.2.2 rfl rfl
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8;rfl
 calc
  (T.image f).card=((T.image f).image g).card:=(card_image_of_injOn _gx).symm
  _ ≤ Fintype.card (Fin 9 → Fin (N+1)):=card_le_univ _
  _=(N+1)^9:=by simp
lemma _6 {α : Type*}{N:ℕ} (hN : 1≤N) (S:Finset α)
  (f : α → Finset (Fin N)) (k:ℕ) (hf:∀ x∈S,(f x).card ≤ k) :
  (S.image f).card≤2*N^k:=by
 classical
 have h1:((S.image f).filter fun T=>T = ∅).card≤1 :=
  (card_le_card (t:={∅}) fun T hT =>
   mem_singleton.mpr (mem_filter.mp hT).2).trans (by simp)
 have h2:((S.image f).filter fun T=>¬ T = ∅).card ≤ N^k:=by
  rcases k with _ | k'
  ·have hem:((S.image f).filter fun T=>¬ T = ∅) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun T hT=>by
     rcases _jN.mp hT with⟨hi,hne⟩
     rcases _jR.mp hi with⟨x,hx,rfl⟩
     exact hne (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hf x hx)))
   rw[hem];simp
  ·let imgFn:(Fin (k'+1) → Fin N) → Finset (Fin N):=fun g=>univ.image g
   have hsub:((S.image f).filter fun T=>¬ T = ∅)⊆univ.image imgFn:=by
    intro T hT;rcases _jN.mp hT with⟨hi,hne⟩
    rcases _jR.mp hi with⟨x,hx,rfl⟩
    have hTk : Fintype.card (f x) ≤ k'+1:=(Fintype.card_coe (f x)).trans_le (hf x hx);obtain⟨u₀,hu₀⟩:=nonempty_iff_ne_empty.mpr hne;obtain⟨e⟩:=Fintype.truncEquivFin (f x)
    let g:Fin (k'+1) → Fin N:=fun i =>
     if hi' : i.1 < Fintype.card (f x) then (e.symm ⟨i.1,hi'⟩).1 else u₀
    refine _jR.mpr ⟨g,_jW _,?_⟩
    ext v;simp only[imgFn,mem_image,mem_univ,true_and,g]
    constructor
    ·rintro⟨i,rfl⟩
     split_ifs with hi';exacts [(e.symm ⟨i.1,hi'⟩).2,hu₀]
    ·intro hv
     refine⟨⟨(e ⟨v,hv⟩).1,(e ⟨v,hv⟩).2.trans_le hTk⟩,?_⟩
     rw[dif_pos (e ⟨v,hv⟩).2];simp only[Fin.eta,Equiv.symm_apply_apply]
   calc
    ((S.image f).filter fun T=>¬ T = ∅).card
     ≤ (univ.image imgFn).card:=card_le_card hsub
    _≤(univ:Finset (Fin (k'+1) → Fin N)).card:=_jZ
    _=N^(k'+1):=by simp
 have hadd:=(_j8 (s:=S.image f) (fun T=>T = ∅)).symm;have hpos : 1≤N^k:=Nat.one_le_pow k N hN;omega
lemma _cb {N m:ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
  log (Nat.choose N m:ℝ)≤(m:ℝ)*(1+log ((N:ℝ)/(m:ℝ))):=by
 have hmp:(0:ℝ)<(m:ℝ):=_kj.mpr hm;have hNp:(0:ℝ)<(N:ℝ):=_kj.mpr (hm.trans hmN);have hfp:(0:ℝ)<(m.factorial:ℝ):=_kj.mpr (_ko m)
 have h1:(Nat.choose N m:ℝ)*(m.factorial:ℝ)≤(N:ℝ)^m:=by
  rw[mul_comm]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N m).symm.trans_le
   (descFactorial_le_pow N m)
 have h2:(m:ℝ)^m/(m.factorial:ℝ) ≤ exp (m:ℝ) :=
  Real.pow_div_factorial_le_exp (m:ℝ) hmp.le m
 have h3:(Nat.choose N m:ℝ) ≤ exp (m:ℝ)*((N:ℝ)/(m:ℝ))^m:=by
  rw[div_pow];have h2':(m:ℝ)^m ≤ exp (m:ℝ)*(m.factorial:ℝ):=(_kE hfp).mp h2;rw[← mul_div_assoc,le_div_iff₀ (pow_pos hmp m)];have hm1:=_ky h2' (_ki (α:=ℝ) (Nat.choose N m));have hm2:=_ky h1 (_kf (m:ℝ)).le
  linarith only[hm1,hm2,
   show (Nat.choose N m:ℝ)*(exp (m:ℝ)*(m.factorial:ℝ)) =
    exp (m:ℝ)*((Nat.choose N m:ℝ)*(m.factorial:ℝ)) by ring]
 have hcp:(0:ℝ)<(Nat.choose N m:ℝ):=_kj.mpr (Nat.choose_pos hmN);refine (_kc hcp h3).trans (le_of_eq ?_)
 rw[log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow];ring
lemma _a8 {N m:ℕ} (hL1 : 100000 ≤ log (N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (hNpos:(0:ℝ)<(N:ℝ)) (hm : 1 ≤ m)
  (_cI : 9/20*(N:ℝ)/log (N:ℝ)≤(m:ℝ))
  (hm_hi:(m:ℝ)≤11/20*(N:ℝ)/log (N:ℝ)) :
  log (Nat.choose N m:ℝ)≤1/1000*(N:ℝ):=by
 set L:=log (N:ℝ);have hLpos : 0 < L:=by linarith only[hL1]
 have hmp:(0:ℝ)<(m:ℝ):=_kj.mpr hm
 have hmN : m ≤ N:=_kk.mp (hm_hi.trans (by
  rw[div_le_iff₀ hLpos];linarith only[_ky (show (1:ℝ)≤L by linarith only[hL1]) hNpos.le]))
 have hNm:(N:ℝ)/(m:ℝ)≤4*L:=by
  rw[div_le_iff₀ hmp];have h0:=(_kE hLpos).mp _cI;linarith only[h0,_kB hmp.le hLpos.le]
 have _iK : 1+log ((N:ℝ)/(m:ℝ))≤1/600*L:=by
  have h1 : log ((N:ℝ)/(m:ℝ)) ≤ log 2+log (2*L):=by
   refine (log_le_log (by positivity) hNm).trans (le_of_eq ?_)
   rw[show 4*L=2*(2*L) by ring,log_mul (by norm_num) (by positivity)]
  have h2 : log (2*L)<1/40000*L:=(_kG hLpos).mp _c5;have h3 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith only[h1,h2,h3,hL1]
 have hstep:=(_cb hm hmN).trans
  (_ky _iK hmp.le)
 have hmL:(m:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi
 linarith only[hstep,hmL,hNpos,
  show (m:ℝ)*(1/600*L)=1/600*((m:ℝ)*L) by ring]
lemma _a9 {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  (ha : Assoc op) (hA : A.Nonempty) (hd : _ai op A=0) :
  ∃ z:Fin N,
   (∀ x∈A,∀ b∈_f op A,op x b=z) ∧
   (∀ b∈_f op A,∀ x∈A,op b x=z) ∧
   (∀ b₁∈_f op A,∀ b₂∈_f op A,∀ u∈A,op b₁ b₂=op u z):=by
 classical
 set B₀:=_f op A;rcases hA with⟨x₀,hx₀⟩
 have _fk:∀ u∈A,∀ v∈A,op u v∈B₀:=fun u hu v hv =>
  _jR.mpr ⟨(u,v),_jO.mpr ⟨hu,hv⟩,rfl⟩
 set b₀:=op x₀ x₀;have hb₀ : b₀∈B₀:=_fk x₀ hx₀ x₀ hx₀
 have hmx : max (B₀.image fun b (x : {x // x∈A})=>op x.1 b).card
   (B₀.image fun b (x : {x // x∈A})=>op b x.1).card≤1:=by
  have hd' : max (B₀.image fun b (x : {x // x∈A})=>op x.1 b).card
    (B₀.image fun b (x : {x // x∈A})=>op b x.1).card-1=0:=hd
  exact Nat.sub_eq_zero_iff_le.mp hd'
 have hcL:(B₀.image fun b (x : {x // x∈A})=>op x.1 b).card≤1 :=
  (le_max_left _ _).trans hmx
 have hcR:(B₀.image fun b (x : {x // x∈A})=>op b x.1).card≤1 :=
  (le_max_right _ _).trans hmx
 have hL:∀ x∈A,∀ b∈B₀,op x b=op x b₀:=fun x hx b hb =>
  congr_fun (card_le_one.mp hcL _ (_jY _ hb) _
   (_jY _ hb₀)) ⟨x,hx⟩
 have hR:∀ b∈B₀,∀ x∈A,op b x=op b₀ x:=fun b hb x hx =>
  congr_fun (card_le_one.mp hcR _ (_jY _ hb) _
   (_jY _ hb₀)) ⟨x,hx⟩
 refine⟨op b₀ x₀,?_,?_,?_⟩
 ·intro x hx b hb
  calc
   op x b=op x (op x₀ x₀):=hL x hx b hb
   _=op (op x x₀) x₀:=(ha x x₀ x₀).symm
   _=op b₀ x₀:=hR _ (_fk x hx x₀ hx₀) x₀ hx₀
 ·intro b hb x hx
  calc
   op b x=op (op x₀ x₀) x:=hR b hb x hx
   _=op x₀ (op x₀ x):=ha x₀ x₀ x
   _=op x₀ (op x₀ x₀):=hL x₀ hx₀ _ (_fk x₀ hx₀ x hx)
   _=op b₀ x₀:=(ha x₀ x₀ x₀).symm
 ·intro b₁ hb₁ b₂ hb₂ u hu
  have hAB:∀ x∈A,∀ b∈B₀,op x b=op b₀ x₀:=fun x hx b hb=>by
   rw[hL x hx b hb];change op x (op x₀ x₀)=_;rw[← ha]
   exact hR _ (_fk x hx x₀ hx₀) x₀ hx₀
  have huz:∀ v∈A,op v (op b₀ x₀)=op (op b₀ x₀) x₀:=fun v hv=>by
   rw[← ha v b₀ x₀,hAB v hv b₀ hb₀]
  rcases _jR.mp hb₁ with⟨⟨x,y⟩,hxy,rfl⟩
  rcases _jO.mp hxy with⟨hx,hy⟩
  rw[ha x y b₂,hAB y hy b₂ hb₂,huz x hx,huz u hu]
lemma _a' {N:ℕ}{op:Fin N → Fin N → Fin N}{A:Finset (Fin N)}
  {x₀ z:Fin N} (hx₀ : x₀∈A)
  (hAB:∀ x∈A,∀ b∈_f op A,op x b=z)
  (hBA:∀ b∈_f op A,∀ x∈A,op b x=z) :
  let fr : _g N 0 :=
   (∅,∅,fun _=>x₀,fun _=>x₀,fun _=>op x₀ x₀,
    fun _=>x₀,fun _=>x₀,fun _=>op x₀ x₀)
  _w op A fr∧∀ p∈_G (_f op A) fr,op p.1 p.2=z:=by
 have hb₀ : op x₀ x₀∈_f op A :=
  _jR.mpr ⟨(x₀,x₀),_jO.mpr ⟨hx₀,hx₀⟩,rfl⟩
 refine⟨⟨empty_subset _,le_rfl,empty_subset _,le_rfl,
  fun _=>⟨hx₀,hx₀,rfl,hb₀⟩,fun _=>⟨hx₀,hx₀,rfl,hb₀⟩,
  fun _ _=>⟨0,fun _ hs=>absurd hs (_j0 _)⟩,
  fun b₁ hb₁ b₂ hb₂ _ x hx=>(hAB x hx b₁ hb₁).trans (hAB x hx b₂ hb₂).symm,
  fun _ _=>⟨0,fun _ hs=>absurd hs (_j0 _)⟩,
  fun b₁ hb₁ b₂ hb₂ _ x hx=>(hBA b₁ hb₁ x hx).trans (hBA b₂ hb₂ x hx).symm,
  Or.inl (_j2.mpr ⟨_,_jY _ hb₀⟩)⟩,?_⟩
 intro p hp
 simp only[_G,empty_union,union_empty,mem_union,
  _jO,_jR,_jW,true_and] at hp
 rcases hp with⟨⟨_,h1⟩,hb⟩ | ⟨hb,⟨_,h2⟩⟩
 ·rw[← h1];exact hAB x₀ hx₀ p.2 hb
 ·rw[← h2];exact hBA p.1 hb x₀ hx₀
lemma _a2 {N:ℕ}
  (hL1 : 100000 ≤ log (N:ℝ)) (_df : log (N:ℝ)^4≤(N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (P : SmallParams) (_dU : Dε*(P.m₁+P.q)≤N)
  (_cI : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ))
  (hm_hi:(P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (hq0 : P.q=0)
  (S:Finset (Fin N → Fin N → Fin N))
  (hS:∀ op∈S,Assoc op∧_m op (_a op) ∧
   _j op (_a op)=P∧¬ Nil3 op) :
  (S.card:ℝ) ≤ exp (-(3/2)*(N:ℝ)*log (N:ℝ))*(F0 N:ℝ):=by
 classical
 by_cases hne : S.card=0
 ·rw[hne,cast_zero];positivity
 set L:=log (N:ℝ);have hLpos : 0 < L:=by linarith only[hL1]
 have hNpos:(0:ℝ)<(N:ℝ):=_kJ (_kL hLpos 4) _df
 have _cM : 10000*L^2≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^2:=by nlinarith only[hL1]
  linarith only[_kz t1 (_kM L),_df,
   show L^2*L^2=L^4 by ring]
 have _cu:(100000:ℝ)≤(N:ℝ):=by nlinarith only[_cM,hL1]
 have hN1 : 1≤N:=by exact_mod_cast (show (1:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hN2 : 2≤N:=_kk.mp (show (2:ℝ)≤(N:ℝ) by linarith only[_cu])
 have _fI:(1:ℝ)≤(P.m₁:ℝ):=le_trans
  (by rw[le_div_iff₀ hLpos];nlinarith only[_cM,hL1]) _cI
 have hm1 : 1≤P.m₁:=by exact_mod_cast _fI
 have hm1_D:(P.m₁:ℝ)≤(N:ℝ)/1000:=by
  have hD:(1000:ℝ)≤(Dε:ℝ):=thousand_le_Dε
  have h1:(Dε:ℝ)*(P.m₁:ℝ)≤(N:ℝ):=by
   have : Dε*P.m₁ ≤ N:=by rw[hq0,add_zero] at _dU;exact _dU
   exact_mod_cast this
  rw[le_div_iff₀ (by norm_num)]
  linarith only[h1,_kz hD (_ki (α:=ℝ) P.m₁)]
 have hm1_N : P.m₁ < N:=by
  exact_mod_cast (show (P.m₁:ℝ)<(N:ℝ) by linarith only[hm1_D,hNpos])
 set a:=N - P.m₁
 have _cA : 99/100*(N:ℝ)≤(a:ℝ):=by
  rw[cast_sub hm1_N.le];linarith only[hm1_D,hNpos]
 have ha2 : 2 ≤ a:=_kk.mp (show (2:ℝ)≤(a:ℝ) by linarith only[_cA,_cu])
 have _cG : 95/100*L ≤ log (P.m₁:ℝ):=by
  have h1:(N:ℝ)/(3*L)≤(P.m₁:ℝ):=le_trans
   (by rw[div_le_div_iff₀ (by positivity) hLpos];nlinarith only[hNpos,hLpos]) _cI
  refine le_trans ?_ (log_le_log (by positivity) h1)
  rw[log_div hNpos.ne' (by positivity),
   show 3*L=(3/2)*(2*L) by ring,log_mul (by norm_num) (by positivity)]
  have h2 : log (2*L)<1/40000*L:=(_kG hLpos).mp _c5
  have h3 : log (3/2:ℝ)≤1 :=
   (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have _eo : log (N:ℝ)=L:=rfl;linarith only[_eo,h2,h3,hL1]
 have hch:=_a8 hL1 _c5 hNpos hm1 _cI hm_hi
 have hphi:(a:ℝ)^2*log (P.m₁:ℝ) ≤ log (F0 N:ℝ):=by
  simpa only[phi,a,cast_sub hm1_N.le] using _az hm1 hm1_N
 have hF0p:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi hN2);have _eM:(0:ℝ)<(S.card:ℝ):=_kj.mpr (_km hne)
 have _dn:∀ op∈S,let B₀:=_f op (_a op)
   B₀.card=P.m₁∧_a op=B₀ᶜ∧(_a op).card=a ∧
   (∀ v:Fin N,v∈_a op∨v∈B₀):=fun op hop=>by
  obtain⟨_,hi,hp,_⟩:=hS op hop;set A:=_a op;set B₀:=_f op A;have hBc : B₀.card=P.m₁:=congr_arg SmallParams.m₁ hp
  have _gT : _C op A = ∅:=card_eq_zero.mp
   ((congr_arg SmallParams.q hp).trans hq0)
  have _c9:∀ v∈B₀,v∉A:=fun v hv hvA=>by
   rcases _jR.mp hv with⟨⟨x,y⟩,hxy,rfl⟩
   exact hi x (_jO.mp hxy).1 y (_jO.mp hxy).2 hvA
  have hor:∀ v:Fin N,v∈A∨v∈B₀:=fun v=>by
   by_cases hvA : v∈A;· exact Or.inl hvA
   ·right;by_contra hvB
    have : v∈_C op A:=_jP.mpr ⟨_j3.mpr hvA,hvB⟩;rw[_gT] at this;exact notMem_empty v this
  have hAeq : A=B₀ᶜ:=by
   ext v;rw[mem_compl]
   exact⟨fun h hB=>_c9 v hB h,fun h=>(hor v).resolve_right h⟩
  have hAc : A.card=a:=by
   have:=_s hi;rw[hBc,_gT,card_empty] at this;omega
  exact⟨hBc,hAeq,hAc,hor⟩
 have _jC:(S.image fun op=>_f op (_a op)).card ≤ Nat.choose N P.m₁:=by
  refine (card_le_card (t:=(univ:Finset (Fin N)).powersetCard P.m₁) ?_).trans
   (by rw[card_powersetCard,card_univ,Fintype.card_fin])
  intro B hB;rcases _jR.mp hB with⟨op,hop,rfl⟩
  exact _j4.mpr ⟨subset_univ _,(_dn op hop).1⟩
 rcases _kp P.d with hd0 | hd1
 ·
  have _fj : S.card ≤ Nat.choose N P.m₁*(N^2*P.m₁^((a-1)^2)):=by
   refine _b S (fun op=>_f op (_a op)) _ _ _jC
    fun op₀ hop₀=>?_
   set B₀:=_f op₀ (_a op₀);set A:=B₀ᶜ;have hp0:=_dn op₀ hop₀;have hAc : A.card=a:=(congr_arg Finset.card hp0.2.1).symm.trans hp0.2.2.1;have _gb : A.Nonempty:=_j2.mp (by omega)
   set S₁:=S.filter fun op=>_f op (_a op)=B₀
   have _eu:∀ op∈S₁,∃ zb:Fin N×Fin N,zb.1∈A∧zb.2∈B₀ ∧
     (∀ x∈A,∀ b∈B₀,op x b=zb.1)∧(∀ b∈B₀,∀ x∈A,op b x=zb.1) ∧
     (∀ b₁∈B₀,∀ b₂∈B₀,op b₁ b₂=zb.2) ∧
     (∀ v∈A,op v zb.1=zb.2∧op zb.1 v=zb.2):=fun op hop=>by
    rcases _jN.mp hop with⟨hopS,hBe⟩
    obtain⟨ha,_,hp,hnnil⟩:=hS op hopS;have hpo:=_dn op hopS;have hAe : _a op=A:=hpo.2.1.trans (congr_arg Compl.compl hBe);have hBo : _f op A=B₀:=hAe ▸ hBe
    have hd_op : _ai op A=0:=by
     rw[← hAe];exact (congr_arg SmallParams.d hp).trans hd0
    obtain⟨z,hAB,hBA,hBB⟩:=_a9 ha _gb hd_op;rw[hBo] at hAB hBA hBB;rcases _gb with⟨x₀,hx₀⟩
    have _fb:∀ t:Fin N,t∈A∨t∈B₀:=fun t=>by
     have ht:=hpo.2.2.2 t;rwa [hAe,hBo] at ht
    have hzA : z∈A:=by
     by_cases hzB : z∈B₀
     ·exfalso;refine hnnil ⟨ha,z,fun u v w=>?_⟩
      have huv : op u v∈B₀:=by
       rcases _fb u with hu | hu <;> rcases _fb v with hv | hv
       ·exact hBo ▸ _jR.mpr ⟨(u,v),_jO.mpr ⟨hu,hv⟩,rfl⟩
       ·rw[hAB u hu v hv];exact hzB
       ·rw[hBA u hu v hv];exact hzB
       ·rw[hBB u hu v hv x₀ hx₀,hAB x₀ hx₀ z hzB];exact hzB
      rcases _fb w with hw | hw
      ·exact hBA _ huv w hw
      ·rw[hBB _ huv w hw x₀ hx₀,hAB x₀ hx₀ z hzB]
     ·exact (_fb z).resolve_right hzB
    set bs:=op x₀ z
    have hbs : bs∈B₀ :=
     hBo ▸ _jR.mpr ⟨(x₀,z),_jO.mpr ⟨hx₀,hzA⟩,rfl⟩
    have hb₀ : op x₀ x₀∈B₀ :=
     hBo ▸ _jR.mpr ⟨(x₀,x₀),_jO.mpr ⟨hx₀,hx₀⟩,rfl⟩
    have hvz:∀ v∈A,op v z=bs:=fun v hv=>by
     have e1:=hBB (op x₀ x₀) hb₀ (op x₀ x₀) hb₀ v hv;have e2:=hBB (op x₀ x₀) hb₀ (op x₀ x₀) hb₀ x₀ hx₀;exact e1.symm.trans e2
    have hzv:∀ v∈A,op z v=bs:=fun v hv=>by
     calc
      op z v=op (op x₀ (op x₀ x₀)) v:=by rw[hAB x₀ hx₀ _ hb₀]
      _=op x₀ (op (op x₀ x₀) v):=ha _ _ _
      _=op x₀ z:=by rw[hBA _ hb₀ v hv]
    exact⟨(z,bs),hzA,hbs,hAB,hBA,fun b₁ h1 b₂ h2=>hBB b₁ h1 b₂ h2 x₀ hx₀,
     fun v hv=>⟨hvz v hv,hzv v hv⟩⟩
   let zbOf:(Fin N → Fin N → Fin N) → Fin N×Fin N:=fun op =>
    if h : op∈S₁ then (_eu op h).choose else (⟨0,hN1⟩,⟨0,hN1⟩)
   refine _b S₁ zbOf (N^2) _
    ((card_le_card (t:=univ) fun _ _=>_jW _).trans
     (by simp[sq])) fun op₁ hop₁=>?_
   set zb:=(_eu op₁ hop₁).choose;have hzb1:=(_eu op₁ hop₁).choose_spec;set S₂:=S₁.filter fun op=>zbOf op=zbOf op₁;let Dom:=(A.erase zb.1)×ˢ(A.erase zb.1)
   have hDom : Dom.card=(a-1)^2:=by
    rw[card_product,card_erase_of_mem hzb1.1,hAc,sq]
   refine (_d S₂ Dom (fun op p=>op p.1 p.2) (fun _=>B₀)
    (fun _=>P.m₁) (fun x hx y hy hag=>?_) (fun op hop p hp=>?_)
    (fun _ _=>hp0.1.le)).trans (by rw[prod_const,hDom])
   ·rcases _jN.mp hx with⟨hx1,hxe⟩
    rcases _jN.mp hy with⟨hy1,hye⟩
    have hzx:=(_eu x hx1).choose_spec;have hzy:=(_eu y hy1).choose_spec;have ex:(_eu x hx1).choose=zb:=by simpa[zbOf,dif_pos hx1,dif_pos hop₁] using hxe
    have ey:(_eu y hy1).choose=zb:=by simpa[zbOf,dif_pos hy1,dif_pos hop₁] using hye
    rw[ex] at hzx;rw[ey] at hzy
    funext u v
    by_cases huA : u∈A <;> by_cases hvA : v∈A
    ·by_cases huz : u=zb.1
     ·rw[huz,(hzx.2.2.2.2.2 v hvA).2,(hzy.2.2.2.2.2 v hvA).2]
     ·by_cases hvz : v=zb.1
      ·rw[hvz,(hzx.2.2.2.2.2 u huA).1,(hzy.2.2.2.2.2 u huA).1]
      ·exact hag (u,v) (_jO.mpr
        ⟨mem_erase.mpr ⟨huz,huA⟩,mem_erase.mpr ⟨hvz,hvA⟩⟩)
    ·have hvB : v∈B₀:=by simpa[A] using hvA
     rw[hzx.2.2.1 u huA v hvB,hzy.2.2.1 u huA v hvB]
    ·have huB : u∈B₀:=by simpa[A] using huA
     rw[hzx.2.2.2.1 u huB v hvA,hzy.2.2.2.1 u huB v hvA]
    ·have huB : u∈B₀:=by simpa[A] using huA
     have hvB : v∈B₀:=by simpa[A] using hvA
     rw[hzx.2.2.2.2.1 u huB v hvB,hzy.2.2.2.2.1 u huB v hvB]
   ·rcases _jN.mp hop with⟨_dg,_⟩
    rcases _jN.mp _dg with⟨hopS,hBe⟩
    have hAe : _a op=A:=(_dn op hopS).2.1.trans (congr_arg Compl.compl hBe);rw[← hBe,hAe]
    exact _jR.mpr ⟨p,_jO.mpr
     ⟨mem_of_mem_erase (_jO.mp hp).1,
      mem_of_mem_erase (_jO.mp hp).2⟩,rfl⟩
  rw[← Real.log_le_log_iff _eM (by positivity),
   _kd (_kf _).ne' hF0p.ne',log_exp]
  refine (_kc _eM (_kk.mpr _fj)).trans ?_
  have hchp:(0:ℝ)<(Nat.choose N P.m₁:ℝ) :=
   _kj.mpr (Nat.choose_pos hm1_N.le)
  push_cast
  rw[log_mul hchp.ne' (by positivity),log_mul (by positivity) (by positivity),
   _ke,_ke]
  push_cast;rw[cast_sub (by omega : 1 ≤ a)];push_cast
  have _d2 : 17/10*(N:ℝ)*L≤(2*(a:ℝ)-1)*log (P.m₁:ℝ):=by
   have h1 : 19/10*(N:ℝ)≤2*(a:ℝ)-1:=by linarith only[_cA,_cu]
   have hm:=mul_le_mul h1 _cG (by positivity) (by linarith only[h1,hNpos])
   linarith only[hm,_kB hNpos.le hLpos.le,
    show 19/10*(N:ℝ)*(95/100*L)=361/200*((N:ℝ)*L) by ring]
  have _gF:((a:ℝ)-1)^2*log (P.m₁:ℝ) =
    (a:ℝ)^2*log (P.m₁:ℝ)-(2*(a:ℝ)-1)*log (P.m₁:ℝ):=by ring
  have hd : log (N:ℝ)=L:=rfl
  have hov : 1/1000*(N:ℝ)+2*L≤1/10*(N:ℝ)*L:=by
   nlinarith only[hL1,_cu]
  linarith only[hch,hphi,_d2,_gF,hd,hov,_kB hNpos.le hLpos.le]
 ·
  obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne)
  have hd_lt : P.d < P.m₁:=by
   have hp:=(hS op_w hop_w).2.2.1
   have hneA:(_a op_w).Nonempty :=
    card_pos.mp (by rw[(_dn op_w hop_w).2.2.1];omega)
   have hd0:=_aP (op:=op_w) hneA;have e1 : _ai op_w (_a op_w)=P.d:=congr_arg SmallParams.d hp;have e2:(_f op_w (_a op_w)).card=P.m₁:=congr_arg SmallParams.m₁ hp;omega
  set bd:=2*P.d+1;set kept:=(a - bd)^2
  have _fj : S.card ≤ Nat.choose N P.m₁*(4*N^(8*P.d+6) *
    (N^(2*P.m₁*bd)*((P.m₁ - P.d)^kept*P.m₁^(a^2 - kept)))):=by
   refine _b S (fun op=>_f op (_a op)) _ _ _jC
    fun op₀ hop₀=>?_
   set B₀:=_f op₀ (_a op₀);set A:=B₀ᶜ;have hp0:=_dn op₀ hop₀;have hAc : A.card=a:=(congr_arg Finset.card hp0.2.1).symm.trans hp0.2.2.1;have _gb : A.Nonempty:=_j2.mp (by omega)
   set S₁:=S.filter fun op=>_f op (_a op)=B₀
   have hfr:∀ op∈S₁,∃ fr : _g N P.d,_w op A fr:=fun op hop=>by
    rcases _jN.mp hop with⟨hopS,hBe⟩
    have hAe : _a op=A:=(_dn op hopS).2.1.trans (congr_arg Compl.compl hBe);have hd : _ai op A=P.d:=hAe ▸ congr_arg SmallParams.d (hS op hopS).2.2.1;obtain⟨fr,hvf⟩:=_aI op A _gb;exact hd ▸ (⟨fr,hvf⟩:∃ fr : _g N (_ai op A),_w op A fr)
   let z0:Fin N:=⟨0,hN1⟩
   let dflt : _g N P.d :=
    (∅,∅,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0)
   let frOf:(Fin N → Fin N → Fin N) → _g N P.d:=fun op =>
    if h : op∈S₁ then (hfr op h).choose else dflt
   have _eE:(S₁.image frOf).card≤4*N^(8*P.d+6):=by
    have h1:(S₁.image fun op=>(frOf op).1).card≤2*N^P.d :=
     _6 hN1 S₁ _ P.d fun op hop=>by
      dsimp only[frOf];rw[dif_pos hop];exact (hfr op hop).choose_spec.2.1
    have h2:(S₁.image fun op=>(frOf op).2.1).card≤2*N^P.d :=
     _6 hN1 S₁ _ P.d fun op hop=>by
      dsimp only[frOf];rw[dif_pos hop];exact (hfr op hop).choose_spec.2.2.2.1
    have h3:(S₁.image fun op=>(frOf op).2.2).card ≤ N^(6*(P.d+1)) :=
     (card_le_card (t:=univ) fun _ _=>_jW _).trans (by
      simp only[card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin];exact le_of_eq (by simp only[← pow_add];congr 1;ring))
    have hsub : S₁.image frOf⊆(S₁.image fun op=>(frOf op).1) ×ˢ
      ((S₁.image fun op=>(frOf op).2.1)×ˢ(S₁.image fun op=>(frOf op).2.2)):=by
     intro x hx;rcases _jR.mp hx with⟨op,hop,rfl⟩
     exact _jO.mpr ⟨_jY _ hop,
      _jO.mpr ⟨_jY _ hop,_jY _ hop⟩⟩
    refine (card_le_card hsub).trans ?_
    rw[card_product,card_product];refine (_ks h1 (_ks h2 h3)).trans (le_of_eq ?_)
    rw[show 8*P.d+6=P.d+P.d+6*(P.d+1) by ring,pow_add,pow_add];ring
   refine _b S₁ frOf _ _ _eE fun op₁ hop₁=>?_
   set fr:=(hfr op₁ hop₁).choose;have _fx:=(hfr op₁ hop₁).choose_spec;set S₂:=S₁.filter fun op=>frOf op=frOf op₁
   have _ev:(_G B₀ fr).card≤2*P.m₁*bd:=by
    have hBo : _f op₁ A=B₀:=by
     rcases _jN.mp hop₁ with⟨hS',hBe⟩
     have hAe:=(_dn op₁ hS').2.1.trans (congr_arg Compl.compl hBe);exact (congr_arg (_f op₁) hAe.symm).trans hBe
    have hsc:=_aK _fx;rwa [hBo,hp0.1] at hsc
   refine (_c S₂ (_G B₀ fr) (fun op p=>op p.1 p.2)
    (fun _=>univ) N _ (fun _ _ _ _=>_jW _)
    (fun _ _=>by simp) fun op₂ hop₂=>?_).trans
    (_kr _ (_kw hN1 _ev))
   rw[filter_congr_decidable (s:=S₂)];set S₃:=S₂.filter fun op=>∀ p∈_G B₀ fr,op p.1 p.2=op₂ p.1 p.2
   have _fH:∀ op∈S₃,Assoc op∧_f op A=B₀∧_w op A fr:=fun op hop=>by
    rcases _jN.mp hop with⟨h2,_⟩
    rcases _jN.mp h2 with⟨h1,hfe⟩
    rcases _jN.mp h1 with⟨hS',hBe⟩
    have hAe:=(_dn op hS').2.1.trans (congr_arg Compl.compl hBe);have hfe':(hfr op h1).choose=fr:=by simpa[frOf,dif_pos h1,dif_pos hop₁] using hfe
    exact⟨(hS op hS').1,(congr_arg (_f op) hAe.symm).trans hBe,
     hfe' ▸ (hfr op h1).choose_spec⟩
   let Bdr:=_aH A fr;let IntK:=(A\_l fr)×ˢ(A\_h fr)
   have _gv : kept ≤ IntK.card:=by
    rw[card_product];dsimp only[kept];rw[sq]
    have r1 : a - bd≤(A\_l fr).card :=
     (Nat.sub_le_sub_left (_aa _fx) a).trans
      (hAc ▸ le_card_sdiff (_l fr) A)
    have c1 : a - bd≤(A\_h fr).card :=
     (Nat.sub_le_sub_left (_ab _fx) a).trans
      (hAc ▸ le_card_sdiff (_h fr) A)
    exact _ks r1 c1
   have _cN : Bdr⊆A×ˢA:=by
    have hR : _l fr⊆A:=union_subset _fx.1 fun u hu=>by
     rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_fx.2.2.2.2.2.1 i).2.1
    have hC : _h fr⊆A:=union_subset
     (fun u hu=>by
      rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_fx.2.2.2.2.1 i).1)
     _fx.2.2.1
    exact union_subset (product_subset_product_left hR)
     (product_subset_product_right hC)
   have _hH : Disjoint Bdr IntK:=_ka.mpr fun p h1 h2=>by
    rcases _jO.mp h2 with⟨hr,hc⟩
    rcases _jX.mp h1 with h | h
    ·exact (_jP.mp hr).2 (_jO.mp h).1
    ·exact (_jP.mp hc).2 (_jO.mp h).2
   have hsumBI : Bdr.card+IntK.card=a^2:=by
    rw[← card_union_of_disjoint _hH]
    have heq : Bdr∪IntK=A×ˢA:=by
     refine Subset.antisymm (union_subset _cN
      (product_subset_product _jQ _jQ)) fun p hp=>?_
     rcases _jO.mp hp with⟨hr,hc⟩
     by_cases h1 : p.1∈_l fr
     ·exact _jS _
       (_jS _ (_jO.mpr ⟨h1,hc⟩))
     ·by_cases h2 : p.2∈_h fr
      ·exact _jS _
        (_jT _ (_jO.mpr ⟨hr,h2⟩))
      ·exact _jT _ (_jO.mpr
        ⟨_jP.mpr ⟨hr,h1⟩,_jP.mpr ⟨hc,h2⟩⟩)
    rw[heq,card_product,hAc,sq]
   refine (_c S₃ Bdr (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
    ((P.m₁ - P.d)^IntK.card)
    (fun op hop p hp=>(_fH op hop).2.1 ▸ _jR.mpr ⟨p,_cN hp,rfl⟩)
    (fun _ _=>hp0.1.le) fun op₃ hop₃=>?_).trans ?_
   ·rw[filter_congr_decidable (s:=S₃)]
    set S₄:=S₃.filter fun op=>∀ p∈Bdr,op p.1 p.2=op₃ p.1 p.2;have hm3:=_fH op₃ hop₃
    have _jf:=(_I hm3.1 hm3.1 hm3.2.1 hm3.2.1 hm3.2.2 hm3.2.2
     (fun _ _=>rfl) (fun _ _=>rfl)).2.2.2
    have _do:∀ p∈IntK,p.1∈A∧p.2∈A:=fun p hp =>
     ⟨_jQ (_jO.mp hp).1,
      _jQ (_jO.mp hp).2⟩
    refine (_d S₄ IntK (fun op p=>op p.1 p.2)
     (fun p=>B₀.filter fun b =>
      (∀ s∈fr.1,op₃ s b=op₃ (op₃ s p.1) p.2) ∧
      (∀ s∈fr.2.1,op₃ b s=op₃ p.1 (op₃ p.2 s)))
     (fun _=>P.m₁ - P.d) ?_ ?_
     (fun p hp=>hp0.1 ▸ _jf p.1 (_do p hp).1 p.2 (_do p hp).2)).trans
     (by rw[prod_const])
    ·intro x hx y hy hag
     rcases _jN.mp hx with⟨hx3,hxb⟩
     rcases _jN.mp hy with⟨hy3,hyb⟩
     have hmx:=_fH x hx3;have hmy:=_fH y hy3
     have _dx:∀ p∈_G B₀ fr,x p.1 p.2=y p.1 p.2:=fun p hp =>
      ((_jN.mp hx3).2 p hp).trans ((_jN.mp hy3).2 p hp).symm
     have _dN:∀ p∈Bdr,x p.1 p.2=y p.1 p.2:=fun p hp =>
      (hxb p hp).trans (hyb p hp).symm
     obtain⟨hAB,hBA,_⟩:=_I hmx.1 hmy.1 hmx.2.1 hmy.2.1 hmx.2.2 hmy.2.2
      _dx _dN
     have hAA:∀ u∈A,∀ v∈A,x u v=y u v:=fun u hu v hv=>by
      by_cases h1 : u∈_l fr
      ·exact _dN (u,v) (_jS _ (_jO.mpr ⟨h1,hv⟩))
      ·by_cases h2 : v∈_h fr
       ·exact _dN (u,v) (_jT _ (_jO.mpr ⟨hu,h2⟩))
       ·exact hag (u,v) (_jO.mpr
         ⟨_jP.mpr ⟨hu,h1⟩,_jP.mpr ⟨hv,h2⟩⟩)
     have hAC : Aᶜ\B₀ = ∅:=by simp[A]
     exact _aG hmx.1 hmy.1 hmx.2.1 hmy.2.1
      (by simp[hAC]) (by simp[hAC]) (by simp[hAC]) (by simp[hAC]) (by simp[hAC])
      (fun _ hv=>absurd hv (_j0 _))
      (fun _ hv=>absurd hv (_j0 _)) hAB hBA hAA
    ·intro op hop p hp
     rcases _jN.mp hop with⟨hop3,hopb⟩
     have hmo:=_fH op hop3
     exact (_I hmo.1 hm3.1 hmo.2.1 hm3.2.1 hmo.2.2 hm3.2.2
      (fun q hq=>((_jN.mp hop3).2 q hq).trans
       ((_jN.mp hop₃).2 q hq).symm) hopb).2.2.1
      p.1 (_do p hp).1 p.2 (_do p hp).2
   ·rw[mul_comm (P.m₁^Bdr.card),show Bdr.card=a^2 - IntK.card by omega]
    obtain⟨t,ht⟩:=Nat.exists_eq_add_of_le _gv;have hka : kept+t ≤ a^2:=by omega
    rw[ht,pow_add,mul_assoc,
     show a^2 - kept=t+(a^2-(kept+t)) by omega,pow_add]
    exact _kq _
     (_kr _ (_kv (_kt _ _) t))
  rw[← Real.log_le_log_iff _eM (by positivity),
   _kd (_kf _).ne' hF0p.ne',log_exp]
  refine (_kc _eM (_kk.mpr _fj)).trans ?_
  have hchp:(0:ℝ)<(Nat.choose N P.m₁:ℝ):=_kj.mpr (Nat.choose_pos hm1_N.le);have hsubp:(0:ℝ)<((P.m₁ - P.d:ℕ):ℝ):=_kj.mpr (by omega)
  have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
  push_cast
  repeat rw[log_mul (by positivity) (by positivity)]
  simp only[log_pow];have hka : kept ≤ a^2:=_kv (_kt a bd) 2;rw[cast_sub hka]
  have _dG : 96/100*(N:ℝ)^2≤(kept:ℝ):=by
   have _cK:(bd:ℝ)≤1/200*(N:ℝ):=by
    have hd_m:(P.d:ℝ)≤(P.m₁:ℝ):=_kk.mpr hd_lt.le;have _dN:(bd:ℝ)=2*(P.d:ℝ)+1:=by dsimp[bd];push_cast;ring
    linarith only[hd_m,hm1_D,_cu,_dN]
   have hab : 98/100*(N:ℝ)≤((a - bd:ℕ):ℝ):=by
    have e : bd ≤ a:=_kk.mp (show (bd:ℝ)≤(a:ℝ) by
     linarith only[_cK,_cA,hNpos])
    rw[cast_sub e];linarith only[_cK,_cA]
   dsimp only[kept];push_cast
   have hm:=mul_le_mul hab hab (by positivity) (by positivity)
   linarith only[hm,_kM (N:ℝ),
    show 98/100*(N:ℝ)*(98/100*(N:ℝ))=9604/10000*(N:ℝ)^2 by ring]
  have _gt : log (((P.m₁ - P.d:ℕ):ℝ)) - log (P.m₁:ℝ) ≤
    -((P.d:ℝ)/(P.m₁:ℝ)):=by
   rw[← log_div hsubp.ne' hm1p.ne',cast_sub hd_lt.le,
    show ((P.m₁:ℝ)-(P.d:ℝ))/(P.m₁:ℝ)=1-(P.d:ℝ)/(P.m₁:ℝ) by field_simp]
   linarith[_kh
    (show 0<1-(P.d:ℝ)/(P.m₁:ℝ) by
     rw[sub_pos,div_lt_one hm1p];exact_mod_cast hd_lt)]
  have _d2 : 17/10*(P.d:ℝ)*(N:ℝ)*L ≤
    (kept:ℝ)*((P.d:ℝ)/(P.m₁:ℝ)):=by
   rw[← mul_div_assoc,le_div_iff₀ hm1p];have t1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi;have m1:=_ky t1 (_kB (_ki (α:=ℝ) P.d) hNpos.le);have m2:=_kz _dG (_ki (α:=ℝ) P.d);nlinarith only[m1,m2]
  have hsav':=_ky _gt (_ki (α:=ℝ) kept);have hd1r:(1:ℝ)≤(P.d:ℝ):=Nat.one_le_cast.mpr hd1;have hd : log (N:ℝ)=L:=rfl
  have hlog4 : log 4≤2:=by
   rw[show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,log_pow];push_cast
   linarith[Real.log_two_lt_d9]
  have hov : 1/1000*(N:ℝ)+2+(8*(P.d:ℝ)+6)*L +
    2*(P.m₁:ℝ)*(2*(P.d:ℝ)+1)*L≤1/10*(P.d:ℝ)*(N:ℝ)*L:=by
   have t1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi;have m1:=mul_le_mul_of_nonneg_left t1 (show 0≤2*(2*(P.d:ℝ)+1) by positivity)
   have m2:=_ky hd1r hNpos.le;have m3:=_ky hd1r hLpos.le;have m4:=_ky hL1 (_kB (_ki (α:=ℝ) P.d) hNpos.le);have hLN : 1000*L≤(N:ℝ):=by nlinarith only[_cM,hL1]
   have m5:=_ky hLN (_ki (α:=ℝ) P.d)
   linarith only[m1,m2,m3,m4,m5,_cu,hL1,
    show 2*(2*(P.d:ℝ)+1)*((P.m₁:ℝ)*L) =
     2*(P.m₁:ℝ)*(2*(P.d:ℝ)+1)*L by ring,
    show 2*(2*(P.d:ℝ)+1)*(11/20*(N:ℝ)) =
     11/5*((P.d:ℝ)*(N:ℝ))+11/10*(N:ℝ) by ring,
    show (P.d:ℝ)*(N:ℝ)*100000=100000*((P.d:ℝ)*(N:ℝ)) by ring,
    show (P.d:ℝ)*(1000*L)=1000*((P.d:ℝ)*L) by ring]
  have _fZ:(bd:ℝ)=2*(P.d:ℝ)+1:=by dsimp[bd];push_cast;ring
  have _f9:(N:ℝ)*L≤(P.d:ℝ)*(N:ℝ)*L:=by
   nlinarith only[hd1r,_kB hNpos.le hLpos.le]
  push_cast at *;rw[hd,_fZ]
  linarith only[hch,hlog4,hphi,_d2,hsav',hov,_f9,_kB hNpos.le hLpos.le]
def _e (N:ℕ) (P : SmallParams):ℕ :=
 let a:=N - P.m₁ - P.q
 Nat.choose N P.m₁ *
 N^(P.q+P.wL+P.wR+P.w₂+2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁)) *
 2^(3*P.q) *
 (if P.d=0 then N^2 else 4*N^(8*P.d+6+2*P.m₁*(2*P.d+1))) *
 (P.m₁+P.g+2)^(P.q^2) *
 (P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*a)
structure IsTightFiber {N:ℕ} (P : SmallParams) (F:Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d)
  (XR XC:Finset (Fin N)) (_cP:Fin N):Prop where
 cf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr
 xr_sub : XR⊆A
 xr_card : XR.card ≤ P.r₁
 xr_wit:∀ x∈F,∀ y∈F,∀ v∈R₁,∃ u∈Aᶜ\B₀,∃ z∈XR,x u z=v∧y u z=v
 xc_sub : XC⊆A
 xc_card : XC.card ≤ P.c₁
 xc_wit:∀ x∈F,∀ y∈F,∀ v∈C₁,∃ u∈Aᶜ\B₀,∃ z∈XC,x z u=v∧y z u=v
 d0_act : P.d=0 → ∀ op∈F,
  (∀ x∈A,∀ b∈B₀,op x b=_cP) ∧
  (∀ b∈B₀,∀ x∈A,op b x=_cP) ∧
  (∀ b₁∈B₀,∀ b₂∈B₀,∀ u∈A,op b₁ b₂=op u _cP)
lemma _av {N:ℕ} (hN : 1≤N) (P : SmallParams)
  (S:Finset (Fin N → Fin N → Fin N)) (w:(Fin N → Fin N → Fin N) → ℕ)
  (hS:∀ op∈S,Assoc op∧_m op (_a op) ∧
   (_a op).Nonempty∧_j op (_a op)=P)
  (M:ℕ)
  (_f8:∀ (F:Finset (Fin N → Fin N → Fin N))
   (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d)
   (XR XC:Finset (Fin N)) (_cP:Fin N),
   F⊆S→(∀ op∈F,_a op=A) →
   IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP → ∑ op∈F,w op ≤ M) :
  ∑ op∈S,w op ≤ _e N P*M:=by
 classical
 set a:=N - P.m₁ - P.q;let z0:Fin N:=⟨0,hN⟩
 let keyA (op:Fin N → Fin N → Fin N) :=
  let A:=_a op
  (_f op A,_C op A,_R op A,_ak op A,_ae op A)
 have hkeyA:(S.image keyA).card ≤ Nat.choose N P.m₁*N^(P.q+P.wL+P.wR+P.w₂):=by
  have c0:(S.image fun op=>(keyA op).1).card ≤ Nat.choose N P.m₁:=by
   refine (card_le_card (t:=(univ:Finset (Fin N)).powersetCard P.m₁) ?_).trans
    (by rw[card_powersetCard,card_univ,Fintype.card_fin])
   intro T hT;rcases _jR.mp hT with⟨op,hop,rfl⟩
   exact _j4.mpr ⟨subset_univ _,
    congr_arg SmallParams.m₁ (hS op hop).2.2.2⟩
  have c1:(S.image fun op=>(keyA op).2.1).card ≤ N^P.q :=
   _B S _ P.q fun op hop=>congr_arg SmallParams.q (hS op hop).2.2.2
  have c2:(S.image fun op=>(keyA op).2.2.1).card ≤ N^P.wL :=
   _B S _ P.wL fun op hop=>congr_arg SmallParams.wL (hS op hop).2.2.2
  have c3:(S.image fun op=>(keyA op).2.2.2.1).card ≤ N^P.wR :=
   _B S _ P.wR fun op hop=>congr_arg SmallParams.wR (hS op hop).2.2.2
  have c4:(S.image fun op=>(keyA op).2.2.2.2).card ≤ N^P.w₂ :=
   _B S _ P.w₂ fun op hop=>congr_arg SmallParams.w₂ (hS op hop).2.2.2
  have hsub : S.image keyA⊆(S.image fun op=>(keyA op).1) ×ˢ
    ((S.image fun op=>(keyA op).2.1)×ˢ((S.image fun op=>(keyA op).2.2.1) ×ˢ
    ((S.image fun op=>(keyA op).2.2.2.1)×ˢ(S.image fun op=>(keyA op).2.2.2.2)))):=by
   intro x hx;rcases _jR.mp hx with⟨op,hop,rfl⟩
   exact _jO.mpr ⟨_jY _ hop,_jO.mpr
    ⟨_jY _ hop,_jO.mpr ⟨_jY _ hop,
    _jO.mpr ⟨_jY _ hop,_jY _ hop⟩⟩⟩⟩
  refine (card_le_card hsub).trans ?_
  simp only[card_product]
  refine (_ks c0 (_ks c1 (_ks c2
   (_ks c3 c4)))).trans (le_of_eq ?_)
  simp only[pow_add];ring
 have _gZ:∀ (S₁:Finset (Fin N → Fin N → Fin N))
   (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d) (_cP:Fin N),
   S₁⊆S→(∀ op∈S₁,_a op=A) →
   (B₀.card=P.m₁∧(Aᶜ\B₀).card=P.q∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
    R₂p.card=P.r₂p∧WL.card=P.wL∧WR.card=P.wR∧W₂.card=P.w₂∧A.card=a) →
   (R₁⊆Aᶜ\B₀∧C₁⊆Aᶜ\B₀∧R₂p⊆(Aᶜ\B₀)\(R₁∪C₁) ∧
    WL⊆A∧WR⊆A∧W₂⊆A\WL) →
   (∀ op∈S₁,Assoc op∧_m op A∧_f op A=B₀ ∧
    _8 op A=R₁∧_7 op A=C₁∧_Q op A=R₂p ∧
    _R op A=WL∧_ak op A=WR∧_ae op A=W₂∧_w op A fr) →
   (∀ x∈S₁,∀ y∈S₁,∀ p∈_G B₀ fr,x p.1 p.2=y p.1 p.2) →
   (P.d=0 → ∀ op∈S₁,(∀ x∈A,∀ b∈B₀,op x b=_cP) ∧
    (∀ b∈B₀,∀ x∈A,op b x=_cP) ∧
    (∀ b₁∈B₀,∀ b₂∈B₀,∀ u∈A,op b₁ b₂=op u _cP)) →
   ∑ op∈S₁,w op ≤
    N^(2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁)) *
    ((P.m₁+P.g+2)^(P.q^2) *
     ((P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*a)*M)):=by
  intro S₁ A B₀ R₁ C₁ R₂p WL WR W₂ fr _cP hS1S hAS1 _cs _dT _cO _dx hd0;set B₁:=Aᶜ\B₀;set B₁c:=B₁\(R₁∪C₁)
  let Iraw0:Finset (Fin N×Fin N) :=
   (B₁×ˢB₀)∪(B₀×ˢB₁)∪((B₁×ˢB₁)\(B₁c×ˢB₁c))
  have _gJ : Iraw0.card≤2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁):=by
   have u1:=_jU ((B₁×ˢB₀)∪(B₀×ˢB₁)) ((B₁×ˢB₁)\(B₁c×ˢB₁c));have u2:=_jU (B₁×ˢB₀) (B₀×ˢB₁)
   have hrc:(R₁∪C₁).card ≤ P.r₁+P.c₁ :=
    (card_union_le R₁ C₁).trans (by rw[_cs.2.2.1,_cs.2.2.2.1])
   have _i':((B₁×ˢB₁)\(B₁c×ˢB₁c)).card≤2*P.q*(P.r₁+P.c₁):=by
    have hsub:(B₁×ˢB₁)\(B₁c×ˢB₁c)⊆(B₁×ˢ(R₁∪C₁))∪((R₁∪C₁)×ˢB₁):=by
     intro p hp;rcases _jP.mp hp with⟨h1,h2⟩
     rcases _jO.mp h1 with⟨ha1,ha2⟩
     by_cases hr : p.2∈R₁∪C₁
     ·exact _jS _ (_jO.mpr ⟨ha1,hr⟩)
     ·refine _jT _ (_jO.mpr ⟨?_,ha2⟩)
      by_contra hl
      exact h2 (_jO.mpr
       ⟨_jP.mpr ⟨ha1,hl⟩,_jP.mpr ⟨ha2,hr⟩⟩)
    refine (card_le_card hsub).trans ((_jU _ _).trans ?_)
    rw[card_product,card_product,_cs.2.1];have hm:=_kq P.q hrc;linarith
   rw[card_product,card_product,_cs.1,_cs.2.1] at u2;linarith
  have hwR:∀ op∈S₁,∀ v : {v // v∈R₁},
    ∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧op p.1 p.2=v.1:=fun op hop v=>by
   have hv : v.1∈_8 op A:=(_cO op hop).2.2.2.1.symm ▸ v.2;rcases (_jN.mp hv).2 with⟨u,hu,x,hx,hux⟩
   exact⟨(u,x),by rwa [_C,(_cO op hop).2.2.1] at hu,hx,hux⟩
  have hwC:∀ op∈S₁,∀ v : {v // v∈C₁},
    ∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧op p.2 p.1=v.1:=fun op hop v=>by
   have hv : v.1∈_7 op A:=(_cO op hop).2.2.2.2.1.symm ▸ v.2;rcases (_jN.mp hv).2 with⟨u,hu,x,hx,hux⟩
   exact⟨(u,x),by rwa [_D,_C,(_cO op hop).2.2.1] at hu,hx,hux⟩
  let rawKey:=fun op =>
   ((fun v : {v // v∈R₁}=>if h : op∈S₁ then (hwR op h v).choose else (z0,z0)),
    (fun v : {v // v∈C₁}=>if h : op∈S₁ then (hwC op h v).choose else (z0,z0)),
    (fun p : {p // p∈Iraw0}=>op p.1.1 p.1.2))
  have _d3:(S₁.image rawKey).card ≤
    N^(2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁)):=by
   simpa only[Nat.add_assoc] using
    _bA hN S₁ _cs.2.2.1 _cs.2.2.2.1 _gJ rawKey
  refine _Y S₁ w rawKey _ _ _d3 fun op₁ hop₁=>?_
  set S₂:=S₁.filter fun op=>rawKey op=rawKey op₁;have h21:∀ op∈S₂,op∈S₁:=fun _ h=>(_jN.mp h).1;let XR:Finset (Fin N):=R₁.attach.image fun v=>((hwR op₁ hop₁ v).choose).2;let XC:Finset (Fin N):=C₁.attach.image fun v=>((hwC op₁ hop₁ v).choose).2
  have _jr : XR⊆A:=fun z hz=>by
   rcases _jR.mp hz with⟨v,_,rfl⟩;exact (hwR op₁ hop₁ v).choose_spec.2.1
  have _js : XC⊆A:=fun z hz=>by
   rcases _jR.mp hz with⟨v,_,rfl⟩;exact (hwC op₁ hop₁ v).choose_spec.2.1
  have hXR_c : XR.card ≤ P.r₁ :=
   card_image_le.trans (by rw[card_attach,_cs.2.2.1])
  have hXC_c : XC.card ≤ P.c₁ :=
   card_image_le.trans (by rw[card_attach,_cs.2.2.2.1])
  have _eT:∀ x∈S₂,∀ y∈S₂,∀ v∈R₁,
    ∃ u∈B₁,∃ z∈XR,x u z=v∧y u z=v:=fun x hx y hy v hv=>by
   have hx':=(_jN.mp hx).2;have hy':=(_jN.mp hy).2;simp only[rawKey,Prod.mk.injEq] at hx' hy';have ex:=congr_fun hx'.1 ⟨v,hv⟩;have ey:=congr_fun hy'.1 ⟨v,hv⟩;simp only[dif_pos (h21 x hx),dif_pos (h21 y hy),dif_pos hop₁] at ex ey;have hpx:=(hwR x (h21 x hx) ⟨v,hv⟩).choose_spec;have hpy:=(hwC op₁ hop₁);have _:=hpy;have hpy':=(hwR y (h21 y hy) ⟨v,hv⟩).choose_spec;rw[ex] at hpx;rw[ey] at hpy'
   exact⟨_,hpx.1,_,_jY _ (mem_attach _ ⟨v,hv⟩),
    hpx.2.2,hpy'.2.2⟩
  have _eU:∀ x∈S₂,∀ y∈S₂,∀ v∈C₁,
    ∃ u∈B₁,∃ z∈XC,x z u=v∧y z u=v:=fun x hx y hy v hv=>by
   have hx':=(_jN.mp hx).2;have hy':=(_jN.mp hy).2;simp only[rawKey,Prod.mk.injEq] at hx' hy';have ex:=congr_fun hx'.2.1 ⟨v,hv⟩;have ey:=congr_fun hy'.2.1 ⟨v,hv⟩;simp only[dif_pos (h21 x hx),dif_pos (h21 y hy),dif_pos hop₁] at ex ey;have hpx:=(hwC x (h21 x hx) ⟨v,hv⟩).choose_spec;have hpy':=(hwC y (h21 y hy) ⟨v,hv⟩).choose_spec;rw[ex] at hpx;rw[ey] at hpy'
   exact⟨_,hpx.1,_,_jY _ (mem_attach _ ⟨v,hv⟩),
    hpx.2.2,hpy'.2.2⟩
  let PalB:Finset (Fin N ⊕ Bool) :=
   {Sum.inr true,Sum.inr false}∪(B₀∪R₁∪C₁∪R₂p∪WL∪W₂).image Sum.inl
  have _eQ : PalB.card ≤ P.m₁+P.g+2 :=
   _bY P B₀ R₁ C₁ R₂p WL W₂
    ⟨_cs.1,_cs.2.2.1,_cs.2.2.2.1,_cs.2.2.2.2.1,
     _cs.2.2.2.2.2.1,_cs.2.2.2.2.2.2.2.1⟩
  have hdomB:(B₁c×ˢB₁c).card ≤ P.q^2:=by
   rw[card_product,sq];have hq : B₁c.card ≤ P.q:=_cs.2.1 ▸ card_le_card _jQ;exact _ks hq hq
  refine (_5 S₂ w (B₁c×ˢB₁c) _b3 PalB (P.m₁+P.g+2) _
   (fun op hop p hp=>by
    have s:=_cO op (h21 op hop)
    exact _bL s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1
     s.2.2.2.2.2.2.2.2.1 hp) _eQ fun op₂ _=>?_).trans
   (_kr _ (_kw (by omega) hdomB))
  rw[filter_congr_decidable];set S₃:=S₂.filter fun op=>∀ p∈B₁c×ˢB₁c,_b3 op p=_b3 op₂ p;have h32:∀ op∈S₃,op∈S₂:=fun _ h=>(_jN.mp h).1;let PalR:Finset (Option (Fin N)):=insert none ((B₀∪C₁∪WR).image some)
  have _eP : PalR.card ≤ P.m₁+P.c₁+P.wR+1 :=
   _bX B₀ C₁ WR _cs.1 _cs.2.2.2.1 _cs.2.2.2.2.2.2.1
  have hdomR:(A×ˢ(B₁\C₁)).card=(P.q - P.c₁)*a:=by
   rw[card_product,card_sdiff_of_subset _dT.2.1,
    _cs.2.1,_cs.2.2.2.1,_cs.2.2.2.2.2.2.2.2,mul_comm]
  refine (_5 S₃ w (A×ˢ(B₁\C₁)) _b2 PalR (P.m₁+P.c₁+P.wR+1) M
   (fun op hop p hp=>by
    have s:=_cO op (h21 op (h32 op hop));exact _bK s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.2.2.1 hp) _eP
   fun op₃ _=>?_).trans (by rw[hdomR])
  rw[filter_congr_decidable];set F:=S₃.filter fun op=>∀ p∈A×ˢ(B₁\C₁),_b2 op p=_b2 op₃ p;have hF3:∀ op∈F,op∈S₃:=fun _ h=>(_jN.mp h).1;have hF2:∀ op∈F,op∈S₂:=fun op h=>h32 op (hF3 op h);have hF1:∀ op∈F,op∈S₁:=fun op h=>h21 op (hF2 op h)
  refine _f8 F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP
   (fun op h=>hS1S (hF1 op h)) (fun op h=>hAS1 op (hF1 op h))
   ⟨_aN P S₂ F A B₀ R₁ C₁ R₂p WL WR W₂ fr hF2 _cs _dT
    (fun op h=>_cO op (h21 op h))
    (fun x hx y hy p hp=>by
     rcases _jX.mp hp with hp0 | hps
     ·have he:=(_jN.mp hx).2.trans (_jN.mp hy).2.symm
      simp only[rawKey,Prod.mk.injEq] at he;exact congr_fun he.2.2 ⟨p,hp0⟩
     ·exact _dx x (h21 x hx) y (h21 y hy) p hps)
    (fun x hx y hy v hv=>by
     obtain⟨u,hu,z,hz,e1,e2⟩:=_eT x hx y hy v hv
     exact⟨u,hu,z,_jr hz,e1,e2⟩)
    (fun x hx y hy v hv=>by
     obtain⟨u,hu,z,hz,e1,e2⟩:=_eU x hx y hy v hv
     exact⟨u,hu,z,_js hz,e1,e2⟩)
    (fun x hx y hy p hp =>
     ((_jN.mp (hF3 x hx)).2 p hp).trans
      ((_jN.mp (hF3 y hy)).2 p hp).symm)
    (fun x hx y hy p hp =>
     ((_jN.mp hx).2 p hp).trans ((_jN.mp hy).2 p hp).symm),
    _jr,hXR_c,fun x hx y hy=>_eT x (hF2 x hx) y (hF2 y hy),
    _js,hXC_c,fun x hx y hy=>_eU x (hF2 x hx) y (hF2 y hy),
    fun h op hop=>hd0 h op (hF1 op hop)⟩
 set Krest:=N^(2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁)) *
  ((P.m₁+P.g+2)^(P.q^2)*((P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*a)*M))
 set Kd:=if P.d=0 then N^2 else 4*N^(8*P.d+6+2*P.m₁*(2*P.d+1))
 suffices hstepA:∀ op₀∈S,∑ op∈S.filter (fun op=>keyA op=keyA op₀),w op ≤
   2^(3*P.q)*(Kd*Krest) by
  refine (_Y S w keyA _ _ hkeyA hstepA).trans (le_of_eq ?_)
  dsimp only[_e,a,Kd,Krest];simp only[pow_add];ring
 intro op₀ hop₀;set A:=_a op₀;set B₀:=_f op₀ A;set B₁:=Aᶜ\B₀;set WL:=_R op₀ A;set WR:=_ak op₀ A;set W₂:=_ae op₀ A;set SA:=S.filter fun op=>keyA op=keyA op₀
 have _jF:∀ op∈SA,_a op=A:=fun op hop=>by
  rcases _jN.mp hop with⟨hopS,hk⟩
  simp only[keyA,Prod.mk.injEq] at hk
  have _c9:∀ {op':Fin N → Fin N → Fin N},_m op' (_a op') →
    _a op'=(_f op' (_a op')∪_C op' (_a op'))ᶜ:=by
   intro op' hi;ext v
   simp only[mem_compl,mem_union,_C,Finset.mem_sdiff,not_or,not_and,
    Decidable.not_not]
   refine⟨fun hv=>⟨fun hB=>?_,fun hnv=>absurd hv hnv⟩,
    fun⟨hB,h2⟩=>by by_contra hnv;exact hB (h2 hnv)⟩
   rcases _jR.mp hB with⟨⟨x,y⟩,hxy,rfl⟩
   exact hi x (_jO.mp hxy).1 y (_jO.mp hxy).2 hv
  calc
   _a op
    = (_f op (_a op)∪_C op (_a op))ᶜ :=
     _c9 (hS op hopS).2.1
   _=(B₀∪B₁)ᶜ:=congr_arg Compl.compl (congr_arg₂ Union.union hk.1 hk.2.1)
   _=A:=(_c9 (hS op₀ hop₀).2.1).symm
 have _h5 : B₁.card=P.q:=congr_arg SmallParams.q (hS op₀ hop₀).2.2.2;let keyB:=fun op=>(_8 op A,_7 op A,_Q op A)
 have hkeyB:(SA.image keyB).card≤2^(3*P.q):=by
  have hsub : SA.image keyB⊆B₁.powerset×ˢ(B₁.powerset×ˢB₁.powerset):=by
   intro x hx;rcases _jR.mp hx with⟨op,hop,rfl⟩
   rcases _jN.mp hop with⟨_,hk⟩
   have hAe:=_jF op hop;simp only[keyA,Prod.mk.injEq] at hk;rw[hAe] at hk;have hBo : _C op A=B₁:=hk.2.1
   refine _jO.mpr ⟨mem_powerset.mpr (hBo ▸ _jV _ _),
    _jO.mpr ⟨mem_powerset.mpr ?_,
     mem_powerset.mpr (hBo ▸ (_jV _ _).trans _jQ)⟩⟩
   intro v hv;have:=_jV _ _ hv;rwa [_D,hBo] at this
  refine (card_le_card hsub).trans ?_
  simp only[card_product,card_powerset,_h5];exact le_of_eq (by rw[show 3*P.q=P.q+P.q+P.q by ring,pow_add,pow_add];ring)
 refine _Y SA w keyB _ _ hkeyB fun op₁ hop₁=>?_
 set R₁:=_8 op₁ A;set C₁:=_7 op₁ A;set R₂p:=_Q op₁ A;set SB:=SA.filter fun op=>keyB op=keyB op₁
 have hSB:∀ op∈SB,op∈S∧_a op=A∧Assoc op∧_m op A ∧
   _f op A=B₀∧_8 op A=R₁∧_7 op A=C₁∧_Q op A=R₂p ∧
   _R op A=WL∧_ak op A=WR∧_ae op A=W₂:=fun op hop=>by
  rcases _jN.mp hop with⟨hSA,hkb⟩
  have hAe:=_jF op hSA;rcases _jN.mp hSA with⟨hopS,hka⟩
  simp only[keyA,Prod.mk.injEq] at hka;rw[hAe] at hka;simp only[keyB,Prod.mk.injEq] at hkb;obtain⟨ha,hi,_,_⟩:=hS op hopS;rw[hAe] at hi
  exact⟨hopS,hAe,ha,hi,hka.1,hkb.1,hkb.2.1,hkb.2.2,hka.2.2.1,hka.2.2.2.1,hka.2.2.2.2⟩
 have _dg:=hSB op₁ (_jN.mpr ⟨hop₁,rfl⟩)
 have _cs : B₀.card=P.m₁∧B₁.card=P.q∧R₁.card=P.r₁∧C₁.card=P.c₁ ∧
   R₂p.card=P.r₂p∧WL.card=P.wL∧WR.card=P.wR∧W₂.card=P.w₂∧A.card=a:=by
  have hp:=(hS op₁ _dg.1).2.2.2;rw[_dg.2.1] at hp;have hcp:=_s _dg.2.2.2.1;have hBo1 : _C op₁ A=B₁:=by unfold _C B₁;rw[_dg.2.2.2.2.1]
  have hm1e : B₀.card=P.m₁:=by
   rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.1.symm
  refine⟨hm1e,_h5,
   by rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.2.1.symm,
   by rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.2.2.1.symm,
   by rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.2.2.2.1.symm,
   by rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.2.2.2.2.1.symm,
   by rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.2.2.2.2.2.1.symm,
   by rw[← hp];exact congr_arg Finset.card _dg.2.2.2.2.2.2.2.2.2.2.symm,
   by rw[_dg.2.2.2.2.1,hBo1,hm1e,_h5] at hcp;omega⟩
 have _dT : R₁⊆B₁∧C₁⊆B₁∧R₂p⊆B₁\(R₁∪C₁)∧WL⊆A∧WR⊆A∧W₂⊆A\WL:=by
  have hBo : _C op₁ A=B₁:=by unfold _C B₁;rw[_dg.2.2.2.2.1]
  exact⟨hBo ▸ _dg.2.2.2.2.2.1 ▸ _jV _ _,
   fun v hv=>by
    have:=_jV _ _ (_dg.2.2.2.2.2.2.1 ▸ hv)
    rwa [_D,hBo] at this,
   fun v hv=>by
    have h1 : v∈_K op₁ A:=_jV _ _ (_dg.2.2.2.2.2.2.2.1 ▸ hv)
    simpa only[_K,hBo,_dg.2.2.2.2.2.1,_dg.2.2.2.2.2.2.1] using h1,
   _jV _ _,_jV _ _,_jV _ _⟩
 have _gb : A.Nonempty:=(hS op₀ hop₀).2.2.1;by_cases hd0 : P.d=0
 ·dsimp only[Kd];rw[if_pos hd0]
  obtain⟨x₀,hx₀⟩:=_gb
  have hz:∀ op∈SB,∃ z:Fin N,
    (∀ x∈A,∀ b∈B₀,op x b=z)∧(∀ b∈B₀,∀ x∈A,op b x=z) ∧
    (∀ b₁∈B₀,∀ b₂∈B₀,∀ u∈A,op b₁ b₂=op u z):=fun op hop=>by
   have s:=hSB op hop
   have hd : _ai op A=0:=by
    have:=congr_arg SmallParams.d (hS op s.1).2.2.2;rwa [s.2.1,hd0] at this
   simpa only[s.2.2.2.2.1] using _a9 s.2.2.1 ⟨x₀,hx₀⟩ hd
  let keyD0:(Fin N → Fin N → Fin N) → Fin N×Fin N:=fun op =>
   (op x₀ x₀,if h : op∈SB then (hz op h).choose else z0)
  refine _Y SB w keyD0 (N^2) Krest
   ((card_le_card (t:=univ) fun _ _=>_jW _).trans
    (by simp[sq])) fun op₂ hop₂=>?_
  set S₁:=SB.filter fun op=>keyD0 op=keyD0 op₂;set _cP:=(hz op₂ hop₂).choose
  let fr0 : _g N 0 :=
   (∅,∅,fun _=>x₀,fun _=>x₀,fun _=>op₂ x₀ x₀,
    fun _=>x₀,fun _=>x₀,fun _=>op₂ x₀ x₀)
  have _jj:∀ op∈S₁,op x₀ x₀=op₂ x₀ x₀ ∧
    (∀ x∈A,∀ b∈B₀,op x b=_cP)∧(∀ b∈B₀,∀ x∈A,op b x=_cP) ∧
    (∀ b₁∈B₀,∀ b₂∈B₀,∀ u∈A,op b₁ b₂=op u _cP):=fun op hop=>by
   rcases _jN.mp hop with⟨hB,hk⟩
   simp only[keyD0,dif_pos hB,dif_pos hop₂,Prod.mk.injEq] at hk;obtain⟨c1,c2,c3⟩:=(hz op hB).choose_spec;rw[hk.2] at c1 c2 c3
   exact⟨hk.1,c1,c2,c3⟩
  have _fx:∀ op∈S₁,_w op A (hd0 ▸ fr0) ∧
    ∀ p∈_G B₀ (hd0 ▸ fr0),op p.1 p.2=_cP:=fun op hop=>by
   obtain⟨hx0e,h1,h2,_⟩:=_jj op hop;have hBo:=(hSB op (_jN.mp hop).1).2.2.2.2.1;have hv:=_a' (op:=op) hx₀ (hBo.symm ▸ h1) (hBo.symm ▸ h2);rw[hx0e,hBo] at hv
   have hgen:∀ (d:ℕ) (hd : d=0),_w op A (hd ▸ fr0) ∧
     ∀ p∈_G B₀ (hd ▸ fr0),op p.1 p.2=_cP:=by
    rintro _ rfl;exact hv
   exact hgen P.d hd0
  exact _gZ S₁ A B₀ R₁ C₁ R₂p WL WR W₂ (hd0 ▸ fr0) _cP
   (fun op h=>(hSB op (_jN.mp h).1).1)
   (fun op h=>(hSB op (_jN.mp h).1).2.1) _cs _dT
   (fun op h=>by
    have s:=hSB op (_jN.mp h).1
    exact⟨s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1,
     s.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.2.1,
     s.2.2.2.2.2.2.2.2.2.2,(_fx op h).1⟩)
   (fun x hx y hy p hp=>((_fx x hx).2 p hp).trans ((_fx y hy).2 p hp).symm)
   (fun _ op h=>(_jj op h).2)
 ·dsimp only[Kd];rw[if_neg hd0,pow_add,mul_assoc]
  have hfr:∀ op∈SB,∃ fr : _g N P.d,_w op A fr:=fun op hop=>by
   have s:=hSB op hop;have hd : _ai op A=P.d:=s.2.1 ▸ congr_arg SmallParams.d (hS op s.1).2.2.2;obtain⟨fr,hvf⟩:=_aI op A _gb;exact hd ▸ (⟨fr,hvf⟩:∃ fr : _g N (_ai op A),_w op A fr)
  let dflt : _g N P.d :=
   (∅,∅,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0)
  let frOf:(Fin N → Fin N → Fin N) → _g N P.d:=fun op =>
   if h : op∈SB then (hfr op h).choose else dflt
  have _eE:(SB.image frOf).card≤4*N^(8*P.d+6):=by
   have c1:(SB.image fun op=>(frOf op).1).card≤2*N^P.d :=
    _6 hN SB _ P.d fun op hop=>by
     dsimp only[frOf];rw[dif_pos hop];exact (hfr op hop).choose_spec.2.1
   have c2:(SB.image fun op=>(frOf op).2.1).card≤2*N^P.d :=
    _6 hN SB _ P.d fun op hop=>by
     dsimp only[frOf];rw[dif_pos hop];exact (hfr op hop).choose_spec.2.2.2.1
   have c3:(SB.image fun op=>(frOf op).2.2).card ≤ N^(6*(P.d+1)) :=
    (card_le_card (t:=univ) fun _ _=>_jW _).trans (by
     simp only[card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin];exact le_of_eq (by simp only[← pow_add];congr 1;ring))
   have hsub : SB.image frOf⊆(SB.image fun op=>(frOf op).1) ×ˢ
     ((SB.image fun op=>(frOf op).2.1)×ˢ(SB.image fun op=>(frOf op).2.2)):=by
    intro x hx;rcases _jR.mp hx with⟨op,hop,rfl⟩
    exact _jO.mpr ⟨_jY _ hop,
     _jO.mpr ⟨_jY _ hop,_jY _ hop⟩⟩
   refine (card_le_card hsub).trans ?_
   rw[card_product,card_product];refine (_ks c1 (_ks c2 c3)).trans (le_of_eq ?_)
   rw[show 8*P.d+6=P.d+P.d+6*(P.d+1) by ring,pow_add,pow_add];ring
  let Ktail:=N^(2*(P.r₁+P.c₁)+2*P.q*P.m₁+2*P.q*(P.r₁+P.c₁)) *
   ((P.m₁+P.g+2)^(P.q^2)*((P.m₁+P.c₁+P.wR+1)^((P.q - P.c₁)*a)*M))
  refine (_Y SB w frOf (4*N^(8*P.d+6))
   (N^(2*P.m₁*(2*P.d+1))*Ktail) _eE fun op₂ hop₂=>?_).trans
   (le_of_eq (by dsimp only[Ktail,Krest];ring))
  set fr:=(hfr op₂ hop₂).choose;set SC:=SB.filter fun op=>frOf op=frOf op₂
  have _ev:(_G B₀ fr).card≤2*P.m₁*(2*P.d+1):=by
   have hBo:=(hSB op₂ hop₂).2.2.2.2.1;have hsc:=_aK (hfr op₂ hop₂).choose_spec
   rwa [hBo,_cs.1] at hsc
  refine (_5 SC w (_G B₀ fr) (fun op p=>op p.1 p.2)
   univ N Ktail (fun _ _ _ _=>mem_univ _) (by simp) fun op₃ _=>?_).trans
   (_kr _ (_kw hN _ev))
  rw[filter_congr_decidable];set S₁:=SC.filter fun op=>∀ p∈_G B₀ fr,op p.1 p.2=op₃ p.1 p.2
  exact _gZ S₁ A B₀ R₁ C₁ R₂p WL WR W₂ fr z0
   (fun op h=>(hSB op (_jN.mp (_jN.mp h).1).1).1)
   (fun op h=>(hSB op (_jN.mp (_jN.mp h).1).1).2.1) _cs _dT
   (fun op h=>by
    rcases _jN.mp (_jN.mp h).1 with⟨hB,hfe⟩
    have s:=hSB op hB;have hfe':(hfr op hB).choose=fr:=by simpa[frOf,dif_pos hB,dif_pos hop₂] using hfe
    exact⟨s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1,
     s.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.2.1,
     s.2.2.2.2.2.2.2.2.2.2,hfe' ▸ (hfr op hB).choose_spec⟩)
   (fun x hx y hy p hp =>
    ((_jN.mp hx).2 p hp).trans ((_jN.mp hy).2 p hp).symm)
   (fun h=>absurd h hd0)
lemma _A {N:ℕ} (hN : 1≤N) (P : SmallParams)
  (S:Finset (Fin N → Fin N → Fin N))
  (hS:∀ op∈S,Assoc op∧_m op (_a op) ∧
   (_a op).Nonempty∧_j op (_a op)=P)
  (M:ℕ)
  (_f8:∀ (F:Finset (Fin N → Fin N → Fin N))
   (A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)) (fr : _g N P.d)
   (XR XC:Finset (Fin N)) (_cP:Fin N),
   F⊆S→(∀ op∈F,_a op=A) →
   IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP → F.card ≤ M) :
  S.card ≤ _e N P*M:=by
 have h:=_av hN P S (fun _=>1) hS M
  (fun F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP hFS hFA htf=>by
   simpa only[sum_const,smul_eq_mul,mul_one] using
    _f8 F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP hFS hFA htf)
 simpa only[sum_const,smul_eq_mul,mul_one] using h
def _U {N:ℕ} (op:Fin N → Fin N → Fin N):Prop :=
 let A:=_a op;let B₀:=_f op A;let P:=_j op A;let L:=log (N:ℝ)
 9/20*(N:ℝ)/L≤(P.m₁:ℝ)∧(P.m₁:ℝ)≤11/20*(N:ℝ)/L ∧
 1≤P.q∧84*P.g < P.q∧Mth*P.g ≤ P.m₁∧56*P.d < P.q ∧
 (P.q≤14*(_aq op A).card ∨
  P.q≤14*(_ah op A).card ∨
  P.q≤14*(_an op A).card ∨
  (P.q≤14*(_bj op A).card ∧
   ∀ u∈_J op A,(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth) ∨
  (P.q≤14*(_bb op A).card ∧
   ∀ u∈_J op A,(B₀.filter fun b=>op u b=b).card ≤ P.m₁/Mth) ∨
  (∃ u∈_J op A,P.m₁/Mth<(B₀.filter fun b=>op u b=b).card))
lemma _aE {N:ℕ}{P : SmallParams} (hm1 : 1≤P.m₁) (hm1_N : P.m₁ ≤ N) :
  0 < _e N P:=by
 have hN : 0 < N:=hm1.trans hm1_N;have hch : 0 < Nat.choose N P.m₁:=Nat.choose_pos hm1_N
 have hd : 0<(if P.d=0 then N^2 else 4*N^(8*P.d+6+2*P.m₁*(2*P.d+1))):=by
  split_ifs <;> positivity
 dsimp only[_e];positivity
lemma _ay {N:ℕ} (P : SmallParams)
  (hNpos:(0:ℝ)<(N:ℝ)) (hL1 : 100000 ≤ log (N:ℝ))
  (_df : log (N:ℝ)^4≤(N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (hm1 : 1≤P.m₁) (hm1_N : P.m₁ < N) (_dm : P.r₁ ≤ P.q) (_dy : P.c₁ ≤ P.q)
  (_cI : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ))
  (hm_hi:(P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (_di:((N - P.m₁ - P.q:ℕ):ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ))
  (_cL:((N - P.m₁ - P.q:ℕ):ℝ)≤(N:ℝ))
  (_ex:(P.q:ℝ)≤(N:ℝ)) :
  let L:=log (N:ℝ);let a:=N - P.m₁ - P.q;let pL:=P.m₁+P.r₁+P.wL+1
  log ((_e N P:ℝ)*(pL:ℝ)^((P.q - P.r₁)*a)*(P.m₁:ℝ)^(a^2)) ≤
   log (F0 N:ℝ)+1/1000*(N:ℝ)+11/10*(P.q:ℝ)*(N:ℝ) +
   (20*(P.q:ℝ)+3*(P.g:ℝ)+10*(P.q:ℝ)*(P.g:ℝ))*L +
   (if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)) -
   ((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ):=by
 intro L a pL;have hLpos : 0 < L:=by linarith only[hL1]
 have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
 have _cM : 10000*L^2≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^2:=by nlinarith only[hL1]
  linarith only[_kz t1 (_kM L),_df,
   show L^2*L^2=L^4 by ring]
 have hch:=_a8 hL1 _c5 hNpos hm1 _cI hm_hi;set Dterm:ℕ:=if P.d=0 then N^2 else 4*N^(8*P.d+6+2*P.m₁*(2*P.d+1))
 have hdp:(0:ℝ)<(Dterm:ℝ):=by
  have : 0 < N:=Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hm1_N.le);dsimp only[Dterm];split_ifs <;> positivity
 have _iJ : log (Dterm:ℝ) ≤
   (if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)):=by
  dsimp only[Dterm];split_ifs with hd0
  ·push_cast;rw[log_pow];exact le_of_eq (by push_cast;rfl)
  ·have hd1:(1:ℝ)≤(P.d:ℝ):=Nat.one_le_cast.mpr (_km hd0)
   push_cast;rw[log_mul (by norm_num) (by positivity),log_pow]
   have hl4 : log 4≤2:=by
    rw[show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,log_pow];push_cast
    linarith[Real.log_two_lt_d9]
   have hmL:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi;have m1:=mul_le_mul_of_nonneg_left hmL (show 0≤2*(2*(P.d:ℝ)+1) by positivity)
   have m2:=_ky hd1 hNpos.le;have hLN : 10000*L≤(N:ℝ):=by nlinarith only[_cM,hL1]
   have m3:=_ky hLN (_ki (α:=ℝ) P.d);have m4:=_ky hd1 hLpos.le;have _eo : log (N:ℝ)=L:=rfl;rw[_eo];push_cast
   linarith only[hl4,m1,m2,m3,m4,hL1,
    show 2*(2*(P.d:ℝ)+1)*((P.m₁:ℝ)*L) =
     2*(P.m₁:ℝ)*(2*(P.d:ℝ)+1)*L by ring,
    show 2*(2*(P.d:ℝ)+1)*(11/20*(N:ℝ)) =
     220/100*((P.d:ℝ)*(N:ℝ))+110/100*(N:ℝ) by ring,
    show (P.d:ℝ)*(10000*L)=10000*((P.d:ℝ)*L) by ring]
 have hinf:(P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) +
   ((P.q - P.c₁:ℕ):ℝ)*(a:ℝ) *
    log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
   ((P.q - P.r₁:ℕ):ℝ)*(a:ℝ) *
    log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) ≤
   (15*(P.q:ℝ)+8*(P.q:ℝ)*(P.g:ℝ))*L:=by
  have hll:∀ x:ℝ,0 ≤ x → log (1+x/(P.m₁:ℝ)) ≤ x/(P.m₁:ℝ):=fun x hx=>by
   linarith[log_le_sub_one_of_pos (show 0<1+x/(P.m₁:ℝ) by positivity)]
  have hc_g:(P.c₁:ℝ)+(P.wR:ℝ)+1≤(P.g:ℝ)+2:=by
   dsimp only[SmallParams.g];push_cast
   linarith only[_ki (α:=ℝ) P.r₁,_ki (α:=ℝ) P.r₂p,
    _ki (α:=ℝ) P.wL,_ki (α:=ℝ) P.w₂]
  have hr_g:(P.r₁:ℝ)+(P.wL:ℝ)+1≤(P.g:ℝ)+2:=by
   dsimp only[SmallParams.g];push_cast
   linarith only[_ki (α:=ℝ) P.c₁,_ki (α:=ℝ) P.r₂p,
    _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
  have h1:=mul_le_mul_of_nonneg_left (hll _ (by positivity)) (sq_nonneg (P.q:ℝ))
  have h2:=_ky
   ((hll _ (by positivity)).trans (div_le_div_of_nonneg_right hc_g hm1p.le))
   (show 0≤((P.q - P.c₁:ℕ):ℝ)*(a:ℝ) by positivity)
  have h3:=_ky
   ((hll _ (by positivity)).trans (div_le_div_of_nonneg_right hr_g hm1p.le))
   (show 0≤((P.q - P.r₁:ℕ):ℝ)*(a:ℝ) by positivity)
  have s1:(P.q:ℝ)^2≤(P.q:ℝ)*(N:ℝ):=by
   rw[sq];exact mul_le_mul_of_nonneg_left _ex (cast_nonneg (α:=ℝ) P.q)
  have s2:((P.q - P.c₁:ℕ):ℝ)*(a:ℝ)≤(P.q:ℝ)*(N:ℝ) :=
   mul_le_mul (cast_le.mpr (Nat.sub_le _ _)) _cL (by positivity) (by positivity)
  have s3:((P.q - P.r₁:ℕ):ℝ)*(a:ℝ)≤(P.q:ℝ)*(N:ℝ) :=
   mul_le_mul (cast_le.mpr (Nat.sub_le _ _)) _cL (by positivity) (by positivity)
  have hstep:=_kz (_kI (_kI s1 s2) s3)
   (show 0≤((P.g:ℝ)+2)/(P.m₁:ℝ) by positivity)
  have hNm:(N:ℝ)/(P.m₁:ℝ)≤20/9*L:=by
   rw[div_le_iff₀ hm1p];have h0:=(_kE hLpos).mp _cI;linarith only[h0,show 20/9*L*(P.m₁:ℝ)=20/9*((P.m₁:ℝ)*L) by ring]
  have hstep2:=_ky hNm
   (show 0≤3*(P.q:ℝ)*((P.g:ℝ)+2) by positivity)
  have h1':(P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) ≤
    (P.q:ℝ)^2*(((P.g:ℝ)+2)/(P.m₁:ℝ)) :=
   mul_le_mul_of_nonneg_left (hll ((P.g:ℝ)+2) (by positivity)) (sq_nonneg _)
  clear h1
  have hsum1:(P.q:ℝ)^2*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) +
    ((P.q - P.c₁:ℕ):ℝ)*(a:ℝ) *
     log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
    ((P.q - P.r₁:ℕ):ℝ)*(a:ℝ) *
     log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) ≤
    3*(P.q:ℝ)*((P.g:ℝ)+2)*((N:ℝ)/(P.m₁:ℝ)) :=
   (_kI (_kI h1' h2) h3).trans
    ((le_of_eq (by ring)).trans (hstep.trans (le_of_eq (by ring))))
  have hsum2 : 3*(P.q:ℝ)*((P.g:ℝ)+2)*((N:ℝ)/(P.m₁:ℝ)) ≤
    (15*(P.q:ℝ)+8*(P.q:ℝ)*(P.g:ℝ))*L :=
   hstep2.trans (by
    nlinarith only[_kB (_ki (α:=ℝ) P.q) hLpos.le,
     show (0:ℝ)≤(P.q:ℝ)*(P.g:ℝ)*L by positivity])
  exact hsum1.trans hsum2
 have _eB:∀ x:ℝ,0 ≤ x →
   log ((P.m₁:ℝ)+x)=log (P.m₁:ℝ)+log (1+x/(P.m₁:ℝ)) :=
  fun x _=>by rw[← log_mul hm1p.ne' (by positivity)];congr 1;field_simp
 have hphi:((P.q:ℝ)^2+((P.q - P.c₁:ℕ):ℝ)*(a:ℝ) +
   ((P.q - P.r₁:ℕ):ℝ)*(a:ℝ)+(a:ℝ)^2)*log (P.m₁:ℝ) ≤
   log (F0 N:ℝ)-((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ):=by
  have h0:=_az hm1 hm1_N;dsimp only[phi] at h0;rw[cast_sub hm1_N.le] at h0;rw[cast_sub _dy,cast_sub _dm]
  linarith only[h0,show ((P.q:ℝ)^2+((P.q:ℝ)-(P.c₁:ℝ))*(a:ℝ) +
   ((P.q:ℝ)-(P.r₁:ℝ))*(a:ℝ)+(a:ℝ)^2)*log (P.m₁:ℝ) =
   ((N:ℝ)-(P.m₁:ℝ))^2*log (P.m₁:ℝ) -
   ((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ) by rw[_di];ring]
 have _dV : 2*(P.q:ℝ)*(P.m₁:ℝ)*L≤11/10*(P.q:ℝ)*(N:ℝ):=by
  have t1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi;have hm:=_ky t1 (_ki (α:=ℝ) P.q);linarith only[hm,show (P.q:ℝ)*((P.m₁:ℝ)*L)=(P.q:ℝ)*(P.m₁:ℝ)*L by ring]
 have _i1:(P.wL:ℝ)+(P.wR:ℝ)+(P.w₂:ℝ)+2*((P.r₁:ℝ)+(P.c₁:ℝ)) ≤
   2*(P.g:ℝ):=by
  dsimp only[SmallParams.g];push_cast
  linarith only[_ki (α:=ℝ) P.r₂p,_ki (α:=ℝ) P.wL,
   _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
 have hrc_g:(P.r₁:ℝ)+(P.c₁:ℝ)≤(P.g:ℝ):=by
  dsimp only[SmallParams.g];push_cast
  linarith only[_ki (α:=ℝ) P.r₂p,_ki (α:=ℝ) P.wL,
   _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
 have hchp:(0:ℝ)<(Nat.choose N P.m₁:ℝ):=_kj.mpr (Nat.choose_pos hm1_N.le)
 have _je:(_e N P:ℝ)=(Nat.choose N P.m₁:ℝ) *
   (N:ℝ)^(P.q+P.wL+P.wR+P.w₂+2*(P.r₁+P.c₁)+2*P.q*P.m₁ +
    2*P.q*(P.r₁+P.c₁)) *
   (2:ℝ)^(3*P.q)*(Dterm:ℝ)*((P.m₁+P.g+2:ℕ):ℝ)^(P.q^2) *
   ((P.m₁+P.c₁+P.wR+1:ℕ):ℝ)^((P.q - P.c₁)*a):=by
  dsimp only[_e,Dterm,a];push_cast;rfl
 change log ((_e N P:ℝ) *
  ((P.m₁+P.r₁+P.wL+1:ℕ):ℝ)^((P.q - P.r₁)*a)*(P.m₁:ℝ)^(a^2))≤_
 rw[_je]
 repeat rw[log_mul (by positivity) (by positivity)]
 simp only[log_pow]
 have e1 : log ((P.m₁+P.g+2:ℕ):ℝ) =
   log (P.m₁:ℝ)+log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)):=by
  rw[show ((P.m₁+P.g+2:ℕ):ℝ)=(P.m₁:ℝ)+((P.g:ℝ)+2) by push_cast;ring]
  exact _eB _ (by positivity)
 have e2 : log ((P.m₁+P.c₁+P.wR+1:ℕ):ℝ) =
   log (P.m₁:ℝ)+log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)):=by
  rw[show ((P.m₁+P.c₁+P.wR+1:ℕ):ℝ) =
   (P.m₁:ℝ)+((P.c₁:ℝ)+(P.wR:ℝ)+1) by push_cast;ring]
  exact _eB _ (by positivity)
 have e3 : log ((P.m₁+P.r₁+P.wL+1:ℕ):ℝ) =
   log (P.m₁:ℝ)+log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)):=by
  rw[show ((P.m₁+P.r₁+P.wL+1:ℕ):ℝ) =
   (P.m₁:ℝ)+((P.r₁:ℝ)+(P.wL:ℝ)+1) by push_cast;ring]
  exact _eB _ (by positivity)
 have h3q2 : 3*(P.q:ℝ)*log 2≤3*(P.q:ℝ)*L:=by
  have hl2 : log 2≤L:=by linarith[Real.log_two_lt_d9,hL1]
  exact mul_le_mul_of_nonneg_left hl2 (by positivity)
 have _eo : log (N:ℝ)=L:=rfl;rw[e1,e2,e3,_eo];have m_gs:=_kz _i1 hLpos.le
 have m_qrg:=_kz
  (_ky hrc_g (_ki (α:=ℝ) P.q)) hLpos.le
 have hql : 0≤(P.q:ℝ)*L:=_kB (_ki _) hLpos.le;have hgl : 0≤(P.g:ℝ)*L:=_kB (_ki _) hLpos.le
 have hpowN:((P.q+P.wL+P.wR+P.w₂+2*(P.r₁+P.c₁)+2*P.q*P.m₁ +
    2*P.q*(P.r₁+P.c₁):ℕ):ℝ)*L ≤
   (P.q:ℝ)*L+2*(P.g:ℝ)*L+11/10*(P.q:ℝ)*(N:ℝ) +
   2*(P.q:ℝ)*(P.g:ℝ)*L:=by
  push_cast;nlinarith only[m_gs,_dV,m_qrg]
 have h3q2':((3*P.q:ℕ):ℝ)*log 2≤3*(P.q:ℝ)*L:=by
  push_cast;exact h3q2
 have hcomb:((P.q^2:ℕ):ℝ)*log (P.m₁:ℝ) +
   (((P.q - P.c₁)*a:ℕ):ℝ)*log (P.m₁:ℝ) +
   (((P.q - P.r₁)*a:ℕ):ℝ)*log (P.m₁:ℝ) +
   ((a^2:ℕ):ℝ)*log (P.m₁:ℝ) ≤
   log (F0 N:ℝ)-((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ):=by
  refine le_trans (le_of_eq ?_) hphi;push_cast;ring
 have hinf':((P.q^2:ℕ):ℝ)*log (1+((P.g:ℝ)+2)/(P.m₁:ℝ)) +
   (((P.q - P.c₁)*a:ℕ):ℝ) *
    log (1+((P.c₁:ℝ)+(P.wR:ℝ)+1)/(P.m₁:ℝ)) +
   (((P.q - P.r₁)*a:ℕ):ℝ) *
    log (1+((P.r₁:ℝ)+(P.wL:ℝ)+1)/(P.m₁:ℝ)) ≤
   (15*(P.q:ℝ)+8*(P.q:ℝ)*(P.g:ℝ))*L:=by
  refine le_trans (le_of_eq ?_) hinf;push_cast;ring
 nlinarith only[hch,hpowN,h3q2',_iJ,hcomb,hinf',hql,hgl]
lemma _be {N:ℕ} (P : SmallParams)
  (hNpos:(0:ℝ)<(N:ℝ)) (hL1 : 100000 ≤ log (N:ℝ))
  (_df : log (N:ℝ)^4≤(N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (hm1 : 1≤P.m₁) (hm1_N : P.m₁ < N) (_dm : P.r₁ ≤ P.q) (_dy : P.c₁ ≤ P.q)
  (_cI : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ))
  (hm_hi:(P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (hq1 : 1≤P.q) (_fS : 84*P.g < P.q) (_g1 : Mth*P.g ≤ P.m₁) (hd_lt : 56*P.d < P.q)
  (_di:((N - P.m₁ - P.q:ℕ):ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ))
  (_cL:((N - P.m₁ - P.q:ℕ):ℝ)≤(N:ℝ))
  (_ex:(P.q:ℝ)≤(N:ℝ)) :
  let a:=N - P.m₁ - P.q;let pL:=P.m₁+P.r₁+P.wL+1
  log ((_e N P:ℝ)*(pL:ℝ)^((P.q - P.r₁)*a)*(P.m₁:ℝ)^(a^2)) ≤
   log (F0 N:ℝ)+117/100*(P.q:ℝ)*(N:ℝ):=by
 intro a pL;set L:=log (N:ℝ);have hLpos : 0 < L:=by linarith only[hL1]
 have h0:=_ay P hNpos hL1 _df _c5 hm1 hm1_N _dm _dy _cI hm_hi
  _di _cL _ex
 dsimp only at h0
 have hq1r:(1:ℝ)≤(P.q:ℝ):=Nat.one_le_cast.mpr hq1
 have _er : 10000*L≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^3:=by nlinarith only[hL1,_kM L]
  linarith only[_kz t1 hLpos.le,_df,
   show L^3*L=L^4 by ring]
 have c1 : 1/1000*(N:ℝ)≤1/1000*(P.q:ℝ)*(N:ℝ):=by
  nlinarith only[_kz hq1r hNpos.le]
 have c2:(20*(P.q:ℝ)+3*(P.g:ℝ))*L≤3/1000*(P.q:ℝ)*(N:ℝ):=by
  have hgq:(P.g:ℝ)≤(P.q:ℝ):=by exact_mod_cast (by omega : P.g ≤ P.q)
  have t : 20*(P.q:ℝ)+3*(P.g:ℝ)≤23*(P.q:ℝ):=by linarith only[hgq]
  have m1:=_kz t hLpos.le;have m2:=_ky _er (_ki (α:=ℝ) P.q);nlinarith only[m1,m2]
 have c3 : 10*(P.q:ℝ)*(P.g:ℝ)*L≤2/1000*(P.q:ℝ)*(N:ℝ):=by
  have hM10k:(10000:ℝ)≤(Mth:ℝ):=by
   have:(60:ℝ) ≤ log (Mth:ℝ):=_aO
   have hMp:(0:ℝ)<(Mth:ℝ):=_kj.mpr _aL;by_contra hlt;push Not at hlt
   have hl : log (Mth:ℝ) ≤ log 10000:=_kc hMp hlt.le
   have h10 : log (10000:ℝ)≤16:=by
    have:(10000:ℝ)≤(2:ℝ)^(14:ℕ):=by norm_num
    refine (log_le_log (by norm_num) this).trans ?_
    rw[log_pow];push_cast;linarith[Real.log_two_lt_d9]
   linarith only[this,hl,h10]
  have hgM:(Mth:ℝ)*(P.g:ℝ)≤(P.m₁:ℝ):=by exact_mod_cast _g1
  have hgm : 10000*(P.g:ℝ)≤(P.m₁:ℝ):=le_trans
   (_kz hM10k (_ki (α:=ℝ) P.g)) hgM
  have hmL:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi
  have hgL : 10000*((P.g:ℝ)*L)≤11/20*(N:ℝ) :=
   (by linarith only[_kz hgm hLpos.le] :
    10000*((P.g:ℝ)*L)≤(P.m₁:ℝ)*L).trans hmL
  have m:=_ky hgL (_ki (α:=ℝ) P.q)
  linarith only[m,show (0:ℝ)≤(P.q:ℝ)*(N:ℝ) by positivity,
   show (P.q:ℝ)*(10000*((P.g:ℝ)*L))=10000*((P.q:ℝ)*(P.g:ℝ)*L) by ring]
 have c4:(if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)) ≤
   60/1000*(P.q:ℝ)*(N:ℝ):=by
  split_ifs
  ·have m:=_kz hq1r hNpos.le;linarith only[_er,m,hLpos]
  ·have hdq : 56*(P.d:ℝ)≤(P.q:ℝ):=by exact_mod_cast hd_lt.le
   have m:=_kz hdq hNpos.le
   linarith only[m,show (0:ℝ)≤(P.q:ℝ)*(N:ℝ) by positivity,
    show 56*(P.d:ℝ)*(N:ℝ)=56*((P.d:ℝ)*(N:ℝ)) by ring]
 have _fC : 0≤((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ) :=
  mul_nonneg (by positivity) (log_nonneg (Nat.one_le_cast.mpr hm1))
 linarith only[h0,c1,c2,c3,c4,_fC,show (0:ℝ)≤(P.q:ℝ)*(N:ℝ) by positivity]
lemma _bu {N a:ℕ}{P : SmallParams}{BaseT F0l:ℝ}
  (_cu:(100000:ℝ)≤(N:ℝ)) (_hLpos : 0 < log (N:ℝ))
  (_er : 10000*log (N:ℝ)≤(N:ℝ))
  (_cA : 99/100*(N:ℝ)≤(a:ℝ)) (_dX : 32/100*(N:ℝ)≤((a/3:ℕ):ℝ))
  (hq1 : 1≤P.q) (hq_D:(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq6:(P.q:ℝ)≤(N:ℝ)/1000000) (_eI : 56*P.d < P.q)
  (hm1 : 1≤P.m₁) (_eA : 100*(Mth:ℝ)≤(P.m₁:ℝ))
  (_c1 : 0 < P.m₁ - P.m₁/Mth)
  (_cV : log BaseT ≤ F0l+117/100*(P.q:ℝ)*(N:ℝ)) :
  let tu:=(a/3-(2*P.d+1))*(a-(2*P.d+1))
  log BaseT+log (N:ℝ) +
   (tu:ℝ)*(log (((P.m₁ - P.m₁/Mth:ℕ):ℝ)) - log (P.m₁:ℝ)) ≤
   F0l-108/100*(P.q:ℝ)*(N:ℝ):=by
 intro tu;set L:=log (N:ℝ);set bd:=2*P.d+1;have hNpos:(0:ℝ)<(N:ℝ):=by linarith only[_cu]
 have hMpos:(0:ℝ)<(Mth:ℝ):=_kj.mpr _aL;have hDpos:(0:ℝ)<(Dε:ℝ):=_kj.mpr Dε_pos'
 have _cK:(bd:ℝ)≤1/100*(N:ℝ):=by
  have hdq:(P.d:ℝ)≤(P.q:ℝ):=_kk.mpr (by omega)
  have _dN:(bd:ℝ)=2*(P.d:ℝ)+1:=by dsimp[bd];push_cast;ring
  linarith only[hdq,hq6,_cu,_dN]
 have _im : 3/10*(N:ℝ)^2≤(tu:ℝ):=by
  have r1 : 31/100*(N:ℝ)≤((a/3 - bd:ℕ):ℝ):=by
   rw[cast_sub (cast_le.mp (show (bd:ℝ)≤((a/3:ℕ):ℝ) by
    linarith only[_cK,_dX,hNpos]))]
   linarith only[_cK,_dX]
  have r2 : 98/100*(N:ℝ)≤((a - bd:ℕ):ℝ):=by
   rw[cast_sub (cast_le.mp (show (bd:ℝ)≤(a:ℝ) by
    linarith only[_cK,_cA,hNpos]))]
   linarith only[_cK,_cA]
  change 3/10*(N:ℝ)^2≤(((a/3 - bd)*(a - bd):ℕ):ℝ);push_cast
  linarith only[mul_le_mul r1 r2 (by positivity) (cast_nonneg _),sq_nonneg (N:ℝ)]
 have _iI : log (((P.m₁ - P.m₁/Mth:ℕ):ℝ)) - log (P.m₁:ℝ) ≤
   -(1/(2*(Mth:ℝ))):=by
  have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
  have hdm:(P.m₁:ℝ)/(2*(Mth:ℝ))≤((P.m₁/Mth:ℕ):ℝ):=by
   have h0:(P.m₁:ℝ)<(Mth:ℝ)*(((P.m₁/Mth:ℕ):ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ P.m₁ _aL
   rw[div_le_iff₀ (by positivity)];nlinarith only[h0,_eA,hMpos]
  rw[← log_div (cast_pos.mpr _c1).ne' hm1p.ne',
   _kl (Nat.div_le_self _ _)]
  have h1:((P.m₁:ℝ)-((P.m₁/Mth:ℕ):ℝ))/(P.m₁:ℝ)≤1-1/(2*(Mth:ℝ)):=by
   rw[sub_div,div_self hm1p.ne']
   linarith[div_le_div_of_nonneg_right hdm hm1p.le,
    show (P.m₁:ℝ)/(2*(Mth:ℝ))/(P.m₁:ℝ)=1/(2*(Mth:ℝ)) by field_simp]
  have hpos : 0<((P.m₁:ℝ)-((P.m₁/Mth:ℕ):ℝ))/(P.m₁:ℝ):=by
   rw[← cast_sub (Nat.div_le_self _ _)];exact div_pos (cast_pos.mpr _c1) hm1p
  refine (_kc hpos h1).trans ?_
  refine (_kh (_kJ hpos h1)).trans (le_of_eq (by ring))
 have _d2:=_ky _iI (_ki (α:=ℝ) tu);have hsav2:=mul_le_mul_of_nonneg_right _im (show 0≤1/(2*(Mth:ℝ)) by positivity)
 have hcost : 226/100*(P.q:ℝ)*(N:ℝ)≤3/20*((N:ℝ)^2/(Mth:ℝ)):=by
  have m1:=_ky
   (mul_le_mul_of_nonneg_right hq_D hNpos.le) (by norm_num:(0:ℝ)≤226/100)
  have m2 : 226/100*((N:ℝ)^2/(Dε:ℝ))≤3/20*((N:ℝ)^2/(Mth:ℝ)):=by
   rw[← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hDpos hMpos];nlinarith only[eight_hundred_mul_Mth_le_Dε,_kM (N:ℝ)]
  linarith only[m1,m2,
   show 226/100*((P.q:ℝ)*(N:ℝ))=226/100*(P.q:ℝ)*(N:ℝ) by ring,
   show 226/100*((N:ℝ)/(Dε:ℝ)*(N:ℝ)) =
    226/100*((N:ℝ)^2/(Dε:ℝ)) by ring]
 have hL_qN : L≤1/100*(P.q:ℝ)*(N:ℝ):=by
  have m:=_kz (Nat.one_le_cast.mpr hq1:(1:ℝ)≤(P.q:ℝ)) hNpos.le;linarith only[_er,m,_hLpos]
 linarith only[_cV,_d2,hsav2,hcost,hL_qN,
  show (tu:ℝ) * -(1/(2*(Mth:ℝ))) = -((tu:ℝ)*(1/(2*(Mth:ℝ)))) by ring,
  show 3/10*(N:ℝ)^2*(1/(2*(Mth:ℝ))) =
   3/20*((N:ℝ)^2/(Mth:ℝ)) by ring]
lemma _ax {N:ℕ}
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (_df : log (N:ℝ)^4≤(N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (P : SmallParams) (_dU : Dε*(P.m₁+P.q)≤N)
  (S:Finset (Fin N → Fin N → Fin N))
  (hS:∀ op∈S,Assoc op∧_m op (_a op) ∧
   _j op (_a op)=P∧_U op) :
  (S.card:ℝ) ≤ exp (-(21/20)*(P.q:ℝ)*(N:ℝ))*(F0 N:ℝ):=by
 classical
 by_cases hne : S.card=0
 ·rw[hne,cast_zero];positivity
 obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);obtain⟨_,_,hp_w,hpb_w⟩:=hS op_w hop_w;dsimp only[_U] at hpb_w;rw[hp_w] at hpb_w;rcases hpb_w with⟨_cI,hm_hi,hq1,_fS,_g1,_eI,_⟩
 set L:=log (N:ℝ);have hMpos:(0:ℝ)<(Mth:ℝ):=_kj.mpr _aL;have hM1:(1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr _aL;have hL1 : 100000≤L:=by nlinarith only[hL,hM1]
 have hLpos : 0 < L:=by linarith only[hL1]
 have hNpos:(0:ℝ)<(N:ℝ):=_kJ (_kL hLpos 4) _df
 have _er : 10000*L≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^3:=by nlinarith only[hL1,_kM L]
  linarith only[_kz t1 hLpos.le,_df,
   show L^3*L=L^4 by ring]
 have _cu:(100000:ℝ)≤(N:ℝ):=by linarith only[_er,hL1]
 have hN1 : 1≤N:=by exact_mod_cast (show (1:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hN2 : 2≤N:=_kk.mp (show (2:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hDpos:(0:ℝ)<(Dε:ℝ):=_kj.mpr Dε_pos';have hD6:(1000000:ℝ)≤(Dε:ℝ):=million_le_Dε
 have hmq_D:(P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ):=by
  rw[le_div_iff₀ hDpos];exact_mod_cast (by linarith only[_dU]:(P.m₁+P.q)*Dε ≤ N)
 have hq_D:(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ):=by
  linarith only[hmq_D,_ki (α:=ℝ) P.m₁]
 have hq6:(P.q:ℝ)≤(N:ℝ)/1000000 :=
  hq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
 have _eA : 100*(Mth:ℝ)≤(P.m₁:ℝ):=by
  refine le_trans ?_ _cI
  rw[le_div_iff₀ hLpos];have t1 : 1000*(Mth:ℝ)≤L:=by linarith only[hL,hMpos]
  have t2:=_kA t1 (show L ≤ L^3 by nlinarith only[hL1,_kM L])
   hLpos.le (by positivity)
  linarith only[t2,_df,show 1000*(Mth:ℝ)*L=1000*((Mth:ℝ)*L) by ring,
   show L*L^3=L^4 by ring]
 have hm1 : 1≤P.m₁:=by
  exact_mod_cast (show (1:ℝ)≤(P.m₁:ℝ) by linarith only[_eA,hM1])
 have hm1_N : P.m₁ < N:=by
  have:(P.m₁:ℝ)≤(N:ℝ)/1000000 :=
   (show (P.m₁:ℝ)≤(N:ℝ)/(Dε:ℝ) by
    linarith only[hmq_D,_ki (α:=ℝ) P.q]).trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
  exact_mod_cast (show (P.m₁:ℝ)<(N:ℝ) by linarith only[this,hNpos])
 set a:=N - P.m₁ - P.q
 have _di:(a:ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ):=by
  have hle : P.m₁+P.q ≤ N:=by
   have:=hmq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
   exact_mod_cast (show (P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ) by linarith only[this,hNpos])
  rw[show a=N-(P.m₁+P.q) by omega,cast_sub hle];push_cast;ring
 have _cA : 99/100*(N:ℝ)≤(a:ℝ):=by
  have:=hmq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
  linarith only[_di,this,hNpos]
 have _cL:(a:ℝ)≤(N:ℝ):=_kk.mpr (by omega)
 have ha3 : 3 ≤ a:=_kk.mp (show (3:ℝ)≤(a:ℝ) by linarith only[_cA,_cu])
 have _dX : 32/100*(N:ℝ)≤((a/3:ℕ):ℝ):=by
  have h0:(a:ℝ)<3*(((a/3:ℕ):ℝ)+1):=by
   exact_mod_cast Nat.lt_mul_div_succ a (by norm_num : 0<3)
  linarith only[h0,_cA,_cu]
 have _dm : P.r₁ ≤ P.q:=by
  have : P.r₁ ≤ P.g:=by dsimp[SmallParams.g];omega
  omega
 have _dy : P.c₁ ≤ P.q:=by
  have : P.c₁ ≤ P.g:=by dsimp[SmallParams.g];omega
  omega
 set pL:=P.m₁+P.r₁+P.wL+1;have _e0 : P.m₁ ≤ pL:=by omega
 have _ht : L/2 ≤ log (pL:ℝ):=by
  refine le_trans ?_ (_kc (_kj.mpr hm1) (_kk.mpr _e0))
  have hsq:(N:ℝ)≤(P.m₁:ℝ)^2:=by
   have h1:(N:ℝ)/(3*L)≤(P.m₁:ℝ):=le_trans
    (by rw[div_le_div_iff₀ (by positivity) hLpos];nlinarith only[hNpos,hLpos]) _cI
   have h0:=(div_le_iff₀ (show (0:ℝ)<3*L by positivity)).mp h1
   have hm:=mul_le_mul h0 h0 (by positivity) (by positivity)
   have h9L2 : 9*L^2≤(N:ℝ):=by
    have t1:(9:ℝ)≤L^2:=by nlinarith only[hL1]
    linarith only[_kz t1 (_kM L),_df,
     show L^2*L^2=L^4 by ring]
   have hm2:=_kz h9L2 (_kM (P.m₁:ℝ));nlinarith only[hm,hm2,hNpos]
  have:=log_le_log hNpos hsq;rw[log_pow] at this;push_cast at this
  have hd : log (N:ℝ)=L:=rfl;linarith only[this,hd]
 have _g' : 1000*(N:ℝ)≤((a/3:ℕ):ℝ)*log (pL:ℝ):=by
  have hm:=mul_le_mul _dX _ht (by positivity) (by positivity)
  have hm2:=_ky hL1 hNpos.le
  linarith only[hm,hm2,
   show 32/100*(N:ℝ)*(L/2)=4/25*((N:ℝ)*L) by ring,
   show (N:ℝ)*100000=100000*(N:ℝ) by ring]
 have hcm_pos:(0:ℝ)<(_e N P:ℝ) :=
  _kj.mpr (_aE hm1 hm1_N.le)
 set BaseT:ℝ:=(_e N P:ℝ)*(pL:ℝ)^((P.q - P.r₁)*a)*(P.m₁:ℝ)^(a^2)
 have _cV : log BaseT ≤ log (F0 N:ℝ)+117/100*(P.q:ℝ)*(N:ℝ) :=
  _be P hNpos hL1 _df _c5 hm1 hm1_N _dm _dy _cI hm_hi
   hq1 _fS _g1 _eI _di _cL (by linarith only[hq6,hNpos])
 set k:=(P.q+13)/14
 have _fO:(P.q:ℝ)/14≤(k:ℝ):=by
  have:(P.q:ℝ)≤14*(k:ℝ):=by exact_mod_cast (show P.q≤14*k by omega)
  linarith only[this]
 have hk_le_q : k ≤ P.q:=by omega
 have _dH : k ≤ P.q - P.r₁:=by
  have : P.r₁ ≤ P.g:=by dsimp[SmallParams.g];omega
  omega
 have _eh:(P.q:ℝ)*log 2+2*(k:ℝ)*L≤1/100*(P.q:ℝ)*(N:ℝ):=by
  have hl2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
  have hkq:(k:ℝ)≤(P.q:ℝ):=_kk.mpr hk_le_q;have m1:=_ky hl2.le (_ki (α:=ℝ) P.q);have m2:=_kz hkq hLpos.le;have m3:=_ky _er (_ki (α:=ℝ) P.q);have m4:=_ky hL1 (_ki (α:=ℝ) P.q)
  linarith only[m1,m2,m3,m4,
   show (P.q:ℝ)*(10000*L)=10000*((P.q:ℝ)*L) by ring]
 have _ib:∀ T:Finset (Fin N → Fin N → Fin N),T⊆S →
   ∀ op∈T,Assoc op∧_m op (_a op) ∧
    (_a op).Nonempty∧_j op (_a op)=P:=fun T hTS op hop=>by
  obtain⟨ha,hi,hp,_⟩:=hS op (hTS hop);have hcp:=_s hi;have e1:(_f op (_a op)).card=P.m₁:=congr_arg SmallParams.m₁ hp;have e2:(_C op (_a op)).card=P.q:=congr_arg SmallParams.q hp
  exact⟨ha,hi,_j2.mp (by omega),hp⟩
 set Tgt:ℝ:=exp (log (F0 N:ℝ)-108/100*(P.q:ℝ)*(N:ℝ))
 have _fn:∀ (T:Finset (Fin N → Fin N → Fin N)) (M:ℕ),
   T.card ≤ _e N P*M→0 < M →
   log ((_e N P:ℝ)*(M:ℝ)) ≤
    log (F0 N:ℝ)-108/100*(P.q:ℝ)*(N:ℝ)→(T.card:ℝ)≤Tgt :=
  fun T M hle hMp hlog =>
   (_kk.mpr hle).trans (by
    rw[cast_mul];exact (Real.log_le_iff_le_exp (by positivity)).mp hlog)
 let S1:=S.filter fun op=>P.q≤14*(_aq op (_a op)).card;let S2:=S.filter fun op=>P.q≤14*(_ah op (_a op)).card;let S3:=S.filter fun op=>P.q≤14*(_an op (_a op)).card
 let S4:=S.filter fun op=>P.q≤14*(_bj op (_a op)).card ∧
  ∀ u∈_J op (_a op),
   ((_f op (_a op)).filter fun b=>op u b=b).card ≤ P.m₁/Mth
 let S5:=S.filter fun op=>P.q≤14*(_bb op (_a op)).card ∧
  ∀ u∈_J op (_a op),
   ((_f op (_a op)).filter fun b=>op u b=b).card ≤ P.m₁/Mth
 let S6:=S.filter fun op=>∃ u∈_J op (_a op),
  P.m₁/Mth<((_f op (_a op)).filter fun b=>op u b=b).card
 have _jd : S⊆S1∪S2∪S3∪S4∪S5∪S6:=fun op hop=>by
  have h6:=(hS op hop).2.2.2.2.2.2.2.2.2;rw[(hS op hop).2.2.1] at h6;simp only[S1,S2,S3,S4,S5,S6,mem_union,mem_filter];rcases h6 with h | h | h | h | h | h
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hop,h⟩))))
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hop,h⟩))))
  ·exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hop,h⟩)))
  ·exact Or.inl (Or.inl (Or.inr ⟨hop,h⟩))
  ·exact Or.inl (Or.inr ⟨hop,h⟩)
  ·exact Or.inr ⟨hop,h⟩
 have _eg : 0≤(P.q:ℝ)*(N:ℝ):=by positivity
 have _e4 : 0≤(k:ℝ)*L:=by positivity
 have _iy : 0≤(P.q:ℝ)*log 2:=by positivity
 have hl2_7 : log 2<7/10:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have _gW:(P.m₁:ℝ)≠0:=(_kj.mpr hm1).ne';have _fF:(pL:ℝ)≠0:=(_kj.mpr (_kJ hm1 _e0)).ne';have _d0:∀ e:ℕ,((2:ℝ)^e)≠0:=fun e=>pow_ne_zero e (by norm_num)
 have _e':∀ e:ℕ,((N:ℝ)^e)≠0:=fun e=>pow_ne_zero e hNpos.ne'
 have _c8 : log BaseT=log (_e N P:ℝ) +
   (((P.q - P.r₁)*a:ℕ):ℝ)*log (pL:ℝ) +
   ((a^2:ℕ):ℝ)*log (P.m₁:ℝ):=by
  dsimp only[BaseT]
  rw[log_mul (mul_ne_zero hcm_pos.ne' (pow_ne_zero _ _fF)) (pow_ne_zero _ _gW),
   _kd hcm_pos.ne' (pow_ne_zero _ _fF),_ke,_ke]
 have _em:∀ x y z:ℝ,x≠0 → y≠0 → z≠0 → ∀ e₁ e₂:ℕ,
   log ((_e N P:ℝ)*(x*y*z*(pL:ℝ)^e₁*(P.m₁:ℝ)^e₂)) =
   log (_e N P:ℝ)+log x+log y+log z +
   (e₁:ℝ)*log (pL:ℝ)+(e₂:ℝ)*log (P.m₁:ℝ) :=
  fun x y z hx hy hz e₁ e₂=>by
   have p1:=pow_ne_zero e₁ _fF;have p2:=pow_ne_zero e₂ _gW;have xy:=mul_ne_zero hx hy;have xyz:=mul_ne_zero xy hz
   rw[log_mul hcm_pos.ne' (mul_ne_zero (mul_ne_zero xyz p1) p2),
    _kd (mul_ne_zero xyz p1) p2,_kd xyz p1,_kd xy hz,
    _kd hx hy,_ke,_ke]
   ring
 have hb1:(S1.card:ℝ)≤Tgt:=by
  refine _fn S1 _ (_A hN1 P S1 (_ib S1 (_jV _ _)) _
   fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
    _ci htf.cf fun op h=>hFA op h ▸ (_jN.mp (hFS h)).2)
   (by positivity) ?_
  have hsub : k*(a/3)≤(P.q - P.r₁)*a :=
   _ks _dH (Nat.div_le_self a 3)
  have heq : log ((_e N P:ℝ) *
    ((2^P.q*2^(k*a) *
     pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁^(a^2):ℕ):ℝ)) =
    log BaseT+(P.q:ℝ)*log 2+(k:ℝ)*(a:ℝ)*log 2 -
    (k:ℝ)*((a/3:ℕ):ℝ)*log (pL:ℝ):=by
   have h0:=_em ((2:ℝ)^P.q) ((2:ℝ)^(k*a)) 1 (_d0 _) (_d0 _) one_ne_zero
    ((P.q - P.r₁)*a - k*(a/3)) (a^2)
   rw[mul_one,log_one,log_pow,log_pow,cast_sub hsub] at h0
   push_cast at h0 _c8 ⊢;linarith only[h0,_c8]
  rw[heq]
  have h1:(k:ℝ)*(a:ℝ)*log 2≤(k:ℝ)*(N:ℝ):=by
   have m1:=_ky _cL (_ki (α:=ℝ) k);have m2:=mul_le_mul_of_nonneg_left hl2_7.le (show 0≤(k:ℝ)*(a:ℝ) by positivity)
   linarith only[m1,m2,show 0≤(k:ℝ)*(a:ℝ) by positivity]
  have h2:=_ky _g' (_ki (α:=ℝ) k);have h3:=_kz _fO hNpos.le
  linarith only[_cV,_eh,_e4,h1,h2,h3,_eg,
   show (k:ℝ)*(1000*(N:ℝ))=1000*((k:ℝ)*(N:ℝ)) by ring,
   show (k:ℝ)*(((a/3:ℕ):ℝ)*log (pL:ℝ)) =
    (k:ℝ)*((a/3:ℕ):ℝ)*log (pL:ℝ) by ring,
   show (P.q:ℝ)/14*(N:ℝ)=1/14*((P.q:ℝ)*(N:ℝ)) by ring]
 have hb2:(S2.card:ℝ)≤Tgt:=by
  refine _fn S2 _ (_A hN1 P S2 (_ib S2 (_jV _ _)) _
   fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
    _cc htf.cf fun op h=>hFA op h ▸ (_jN.mp (hFS h)).2)
   (by positivity) ?_
  have hsub : k*(a/3)≤(P.q - P.r₁)*a :=
   _ks _dH (Nat.div_le_self a 3)
  have heq : log ((_e N P:ℝ) *
    ((2^P.q*2^(k*a)*(P.r₁+P.wL+1)^(k*(a/3)) *
     pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁^(a^2):ℕ):ℝ)) =
    log BaseT+(P.q:ℝ)*log 2+(k:ℝ)*(a:ℝ)*log 2 +
    (k:ℝ)*((a/3:ℕ):ℝ) *
     (log ((P.r₁:ℝ)+(P.wL:ℝ)+1) - log (pL:ℝ)):=by
   have h0:=_em ((2:ℝ)^P.q) ((2:ℝ)^(k*a))
    (((P.r₁+P.wL+1:ℕ):ℝ)^(k*(a/3))) (_d0 _) (_d0 _)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    ((P.q - P.r₁)*a - k*(a/3)) (a^2)
   rw[log_pow,log_pow,log_pow,cast_sub hsub] at h0
   push_cast at h0 _c8 ⊢;linarith only[h0,_c8]
  rw[heq]
  have _hj : log ((P.r₁:ℝ)+(P.wL:ℝ)+1) - log (pL:ℝ) ≤ -102:=by
   set u:=(P.r₁:ℝ)+(P.wL:ℝ)+1;have hu : 0 < u:=by positivity
   have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
   have hle : u≤2*(P.m₁:ℝ)/(Mth:ℝ):=by
    rw[le_div_iff₀ hMpos];have hgM:(Mth:ℝ)*(P.g:ℝ)≤(P.m₁:ℝ):=by exact_mod_cast _g1
    have hrg:(P.r₁:ℝ)+(P.wL:ℝ)≤(P.g:ℝ):=by
     dsimp only[SmallParams.g];push_cast
     linarith only[_ki (α:=ℝ) P.c₁,_ki (α:=ℝ) P.r₂p,
      _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
    dsimp only[u];linarith only[hgM,_ky hrg hMpos.le,_eA,hMpos]
   rw[← log_div hu.ne' (by positivity)]
   have h1 : u/(pL:ℝ)≤2/(Mth:ℝ) :=
    (div_le_div_of_nonneg_left hu.le hm1p (_kk.mpr _e0)).trans
     ((div_le_div_of_nonneg_right hle hm1p.le).trans (le_of_eq (by field_simp)))
   refine (log_le_log (by positivity) h1).trans ?_
   rw[log_div (by norm_num) hMpos.ne']
   linarith only[_aB,hl2_7]
  have h1:=_ky _hj
   (show 0≤(k:ℝ)*((a/3:ℕ):ℝ) by positivity)
  have h2:(k:ℝ)*(a:ℝ)*log 2≤7/10*((k:ℝ)*(N:ℝ)):=by
   have m1:=_ky _cL (_ki (α:=ℝ) k);have m2:=mul_le_mul_of_nonneg_left hl2_7.le (show 0≤(k:ℝ)*(a:ℝ) by positivity)
   linarith only[m1,m2,
    show (k:ℝ)*(a:ℝ)*(7/10)=7/10*((k:ℝ)*(a:ℝ)) by ring]
  have h3:=_ky _dX (_ki (α:=ℝ) k);have h4:=_kz _fO hNpos.le
  linarith only[_cV,_eh,_e4,h1,h2,h3,h4,_eg,
   show (k:ℝ)*(32/100*(N:ℝ))=32/100*((k:ℝ)*(N:ℝ)) by ring,
   show (P.q:ℝ)/14*(N:ℝ)=1/14*((P.q:ℝ)*(N:ℝ)) by ring]
 have hb3:(S3.card:ℝ)≤Tgt:=by
  refine _fn S3 _ (_A hN1 P S3 (_ib S3 (_jV _ _)) _
   fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
    _ch hN1 ha3 htf.cf fun op h=>hFA op h ▸ (_jN.mp (hFS h)).2)
   (by positivity) ?_
  set z₀:=(k+2)/3
  have hz_ge:(P.q:ℝ)/42≤(z₀:ℝ):=by
   have:(k:ℝ)≤3*(z₀:ℝ):=by exact_mod_cast (show k≤3*z₀ by omega)
   linarith only[this,_fO]
  have hz_k : z₀ ≤ k:=by omega
  have hsub : z₀*(a/3)≤(P.q - P.r₁)*a :=
   _ks (hz_k.trans _dH) (Nat.div_le_self a 3)
  have heq : log ((_e N P:ℝ) *
    ((2^P.q*N^z₀*pL^((P.q - P.r₁)*a - z₀*(a/3))*P.m₁^(a^2):ℕ):ℝ)) =
    log BaseT+(P.q:ℝ)*log 2+(z₀:ℝ)*L -
    (z₀:ℝ)*((a/3:ℕ):ℝ)*log (pL:ℝ):=by
   have h0:=_em ((2:ℝ)^P.q) ((N:ℝ)^z₀) 1 (_d0 _) (_e' _) one_ne_zero
    ((P.q - P.r₁)*a - z₀*(a/3)) (a^2)
   rw[mul_one,log_one,log_pow,log_pow,cast_sub hsub] at h0;have hd : log (N:ℝ)=L:=rfl;rw[hd] at h0;push_cast at h0 _c8 ⊢;linarith only[h0,_c8]
  rw[heq];have h1:=_kz (_kk.mpr hz_k) hLpos.le;have h2:=_ky _g' (_ki (α:=ℝ) z₀);have h3:=_kz hz_ge hNpos.le
  linarith only[_cV,_eh,_e4,h1,h2,h3,_eg,
   show (z₀:ℝ)*(1000*(N:ℝ))=1000*((z₀:ℝ)*(N:ℝ)) by ring,
   show (z₀:ℝ)*(((a/3:ℕ):ℝ)*log (pL:ℝ)) =
    (z₀:ℝ)*((a/3:ℕ):ℝ)*log (pL:ℝ) by ring,
   show (P.q:ℝ)/42*(N:ℝ)=1/42*((P.q:ℝ)*(N:ℝ)) by ring]
 have hb4:(S4.card:ℝ)≤Tgt:=by
  refine _fn S4 _ (_A hN1 P S4 (_ib S4 (_jV _ _)) _
   fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
    _cm hN1 htf.cf fun op h=>by
     have hf:=(_jN.mp (hFS h)).2
     rwa [hFA op h,(htf.cf.mem op h).2.2.1] at hf)
   (by positivity) ?_
  set qE:=P.m₁/Mth+P.r₁+P.wL+1
  have heq : log ((_e N P:ℝ) *
    ((2^P.q*N^k*qE^(k*a)*pL^((P.q - P.r₁ - k)*a)*P.m₁^(a^2):ℕ):ℝ)) =
    log BaseT+(P.q:ℝ)*log 2+(k:ℝ)*L +
    (k:ℝ)*(a:ℝ)*(log (qE:ℝ) - log (pL:ℝ)):=by
   have h0:=_em ((2:ℝ)^P.q) ((N:ℝ)^k) ((qE:ℝ)^(k*a))
    (_d0 _) (_e' _) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
    ((P.q - P.r₁ - k)*a) (a^2)
   rw[log_pow,log_pow,log_pow,
    cast_mul (P.q - P.r₁ - k) a,_kl _dH] at h0
   have hd : log (N:ℝ)=L:=rfl;rw[hd] at h0;push_cast at h0 _c8 ⊢;linarith only[h0,_c8]
  rw[heq]
  have hratE : log (qE:ℝ) - log (pL:ℝ) ≤ -50:=by
   have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
   have _ix:(qE:ℝ)≤3*(P.m₁:ℝ)/(Mth:ℝ):=by
    rw[le_div_iff₀ hMpos]
    have hdiv:((P.m₁/Mth:ℕ):ℝ)*(Mth:ℝ)≤(P.m₁:ℝ):=by
     exact_mod_cast div_mul_le_self P.m₁ Mth
    have hgM:(Mth:ℝ)*(P.g:ℝ)≤(P.m₁:ℝ):=by exact_mod_cast _g1
    have hrg:(P.r₁:ℝ)+(P.wL:ℝ)≤(P.g:ℝ):=by
     dsimp only[SmallParams.g];push_cast
     linarith only[_ki (α:=ℝ) P.c₁,_ki (α:=ℝ) P.r₂p,
      _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
    dsimp only[qE];push_cast
    linarith only[hdiv,hgM,_ky hrg hMpos.le,_eA,hMpos]
   rw[← log_div (by positivity) (by positivity)]
   have h1:(qE:ℝ)/(pL:ℝ)≤3/(Mth:ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) hm1p (cast_le.mpr _e0)).trans
     ((div_le_div_of_nonneg_right _ix hm1p.le).trans (le_of_eq (by field_simp)))
   refine (log_le_log (by positivity) h1).trans ?_
   rw[log_div (by norm_num) hMpos.ne']
   have hl3 : log (3:ℝ)≤2 :=
    (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
   linarith only[_aO,hl3]
  have h1:=mul_le_mul_of_nonneg_left hratE (show 0≤(k:ℝ)*(a:ℝ) by positivity)
  have h2:=_ky _cA (_ki (α:=ℝ) k);have h3:=_kz _fO hNpos.le
  linarith only[_cV,_eh,_e4,h1,h2,h3,_eg,
   show (k:ℝ)*(99/100*(N:ℝ))=99/100*((k:ℝ)*(N:ℝ)) by ring,
   show (P.q:ℝ)/14*(N:ℝ)=1/14*((P.q:ℝ)*(N:ℝ)) by ring]
 have hb5:(S5.card:ℝ)≤Tgt:=by
  refine _fn S5 _ (_A hN1 P S5 (_ib S5 (_jV _ _)) _
   fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
    _cl hN1 hm1 htf.cf fun op h=>by
     have hf:=(_jN.mp (hFS h)).2
     rwa [hFA op h,(htf.cf.mem op h).2.2.1] at hf)
   (by positivity) ?_
  set qS:=max 1 (P.m₁/Mth)
  have _iU : k*a ≤ a^2:=by
   rw[sq];refine Nat.mul_le_mul_right a (hk_le_q.trans ?_)
   exact _kk.mp (show (P.q:ℝ)≤(a:ℝ) by linarith only[hq6,_cA,hNpos])
  have heq : log ((_e N P:ℝ) *
    ((N^k*N^k*pL^((P.q - P.r₁)*a) *
     qS^(k*a)*P.m₁^(a^2 - k*a):ℕ):ℝ)) =
    log BaseT+2*(k:ℝ)*L +
    (k:ℝ)*(a:ℝ)*(log (qS:ℝ) - log (P.m₁:ℝ)):=by
   have _iv:(qS:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have h0:=_em ((N:ℝ)^k) ((N:ℝ)^k) ((qS:ℝ)^(k*a))
    (_e' _) (_e' _) (pow_ne_zero _ _iv) ((P.q - P.r₁)*a) (a^2 - k*a)
   rw[show (N:ℝ)^k*(N:ℝ)^k*(qS:ℝ)^(k*a)*(pL:ℝ)^((P.q - P.r₁)*a) =
    (N:ℝ)^k*(N:ℝ)^k*(pL:ℝ)^((P.q - P.r₁)*a)*(qS:ℝ)^(k*a) by ring,
    _ke,_ke,_kl _iU] at h0
   have hd : log (N:ℝ)=L:=rfl;rw[hd] at h0;push_cast at h0 _c8 ⊢;linarith only[h0,_c8]
  rw[heq]
  have hratS : log (qS:ℝ) - log (P.m₁:ℝ) ≤ -50:=by
   have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1
   have _iw : qS=P.m₁/Mth:=max_eq_right ((Nat.le_div_iff_mul_le _aL).mpr
    (by rw[one_mul];exact_mod_cast (show (Mth:ℝ)≤(P.m₁:ℝ) by
     linarith only[_eA,hMpos])))
   have hle:(qS:ℝ)/(P.m₁:ℝ)≤1/(Mth:ℝ):=by
    rw[_iw,div_le_div_iff₀ hm1p hMpos,one_mul];exact_mod_cast div_mul_le_self P.m₁ Mth
   rw[← log_div (by positivity) hm1p.ne']
   refine (log_le_log (by positivity) hle).trans ?_
   rw[one_div,log_inv];linarith only[_aO]
  have h1:=mul_le_mul_of_nonneg_left hratS (show 0≤(k:ℝ)*(a:ℝ) by positivity)
  have h2:=_ky _cA (_ki (α:=ℝ) k);have h3:=_kz _fO hNpos.le
  linarith only[_cV,_eh,_iy,h1,h2,h3,_eg,
   show (k:ℝ)*(99/100*(N:ℝ))=99/100*((k:ℝ)*(N:ℝ)) by ring,
   show (P.q:ℝ)/14*(N:ℝ)=1/14*((P.q:ℝ)*(N:ℝ)) by ring]
 have hb6:(S6.card:ℝ)≤Tgt:=by
  set bd:=2*P.d+1;set tu:=(a/3 - bd)*(a - bd)
  have _c1 : 0 < P.m₁ - P.m₁/Mth :=
   Nat.sub_pos_of_lt (Nat.div_lt_self (by omega) (by rw[_bZ];norm_num))
  refine _fn S6 _ (_A hN1 P S6 (_ib S6 (_jV _ _)) _
   fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
    _b9 hN1 hm1 ha3 htf.cf fun op h=>by
     have hf:=(_jN.mp (hFS h)).2
     rwa [hFA op h,(htf.cf.mem op h).2.2.1] at hf)
   (by positivity) ?_
  have _gQ : tu ≤ a^2:=by
   rw[sq];exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (Nat.div_le_self a 3)) (Nat.sub_le _ _)
  have heq : log ((_e N P:ℝ) *
    ((N*pL^((P.q - P.r₁)*a)*(P.m₁ - P.m₁/Mth)^tu*P.m₁^(a^2 - tu):ℕ):ℝ)) =
    log BaseT+L +
    (tu:ℝ)*(log (((P.m₁ - P.m₁/Mth:ℕ):ℝ)) - log (P.m₁:ℝ)):=by
   set sm:=P.m₁ - P.m₁/Mth
   have h0:=_em (N:ℝ) 1 ((sm:ℝ)^tu) hNpos.ne' one_ne_zero
    (pow_ne_zero _ (_kj.mpr _c1).ne') ((P.q - P.r₁)*a) (a^2 - tu)
   rw[show (N:ℝ)*1*(sm:ℝ)^tu*(pL:ℝ)^((P.q - P.r₁)*a) =
    (N:ℝ)*(pL:ℝ)^((P.q - P.r₁)*a)*(sm:ℝ)^tu by ring,
    log_one,_ke,_kl _gQ] at h0
   have hd : log (N:ℝ)=L:=rfl;rw[hd] at h0;dsimp only[sm] at h0;push_cast at h0 _c8 ⊢;linarith only[h0,_c8]
  rw[heq]
  exact _bu _cu hLpos _er _cA _dX hq1 hq_D hq6 _eI
   hm1 _eA _c1 _cV
 have hsum:(S.card:ℝ)≤6*Tgt:=by
  have _fj : S.card ≤ S1.card+S2.card+S3.card+S4.card+S5.card+S6.card:=by
   have c:=card_le_card _jd;have u1:=_jU (S1∪S2∪S3∪S4∪S5) S6;have u2:=_jU (S1∪S2∪S3∪S4) S5;have u3:=_jU (S1∪S2∪S3) S4;have u4:=_jU (S1∪S2) S3;have u5:=_jU S1 S2;omega
  refine (cast_le.mpr _fj).trans ?_;push_cast
  exact (_kI (_kI (_kI (_kI (_kI hb1 hb2) hb3) hb4) hb5)
   hb6).trans (le_of_eq (by ring))
 have h6:(6:ℝ) ≤ exp (3/100*(P.q:ℝ)*(N:ℝ)):=by
  have h10:(10:ℝ)≤3/100*(P.q:ℝ)*(N:ℝ):=by
   have m:=_kz (Nat.one_le_cast.mpr hq1:(1:ℝ)≤(P.q:ℝ)) hNpos.le;linarith only[m,_cu]
  refine le_trans ?_ (_kg.mpr h10)
  have:(6:ℝ)≤(exp 1)^(10:ℕ):=le_trans (by norm_num:(6:ℝ)≤(2:ℝ)^10)
   (pow_le_pow_left₀ (by norm_num) (by linarith[Real.exp_one_gt_d9]) 10)
  rwa [← Real.exp_nat_mul,show ((10:ℕ):ℝ)*1=10 by norm_num] at this
 have hF0p:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi hN2)
 calc
  (S.card:ℝ) ≤ exp (3/100*(P.q:ℝ)*(N:ℝ))*Tgt :=
    hsum.trans (_kz h6 (_kf _).le)
  _=exp (-(21/20)*(P.q:ℝ)*(N:ℝ))*exp (log (F0 N:ℝ)):=by
    dsimp only[Tgt];rw[← exp_add,← exp_add];congr 1;ring
  _=exp (-(21/20)*(P.q:ℝ)*(N:ℝ))*(F0 N:ℝ):=by rw[Real.exp_log hF0p]
lemma _bG {N:ℕ} (hN : 1≤N) {P : SmallParams} (hm1 : 1≤P.m₁)
  {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  {XR XC:Finset (Fin N)}{_cP:Fin N}
  (htf : IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP) :
  let a:=N - P.m₁ - P.q;let kp:=(P.r₂p+4)/5;let fL:=max ((P.wL+2)/3) P.w₂;let fR:=(P.wR+2)/3;let bd:=if P.d=0 then 0 else 2*P.d+1
  let kept:=(a - bd - fL)*(a - bd - fR);let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  F.card ≤ N^(3*(kp+fL+fR)) *
   (P.m₁+P.r₁+P.wL+1)^((P.q - P.r₁ - kp)*a) *
   (P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept):=by
 classical
 intro a kp fL fR bd kept omitA;have hcf:=htf.cf;set pL:=P.m₁+P.r₁+P.wL+1;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀;set B₁c:=B₁\(R₁∪C₁);let z0:Fin N:=⟨0,hN⟩
 have hZp:∀ op∈F,∃ Z⊆R₂p,Z.card=kp ∧
   ∀ v∈Z,∃ p:Fin N×Fin N,
    p.1∈B₁c\Z∧p.2∈B₁c\Z∧op p.1 p.2=v:=fun op hop=>by
  have hs:=hcf.mem op hop
  have hbc : _K op A=B₁c:=by
   simp[_K,_C,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,B₁c,B₁]
  have _cO:∀ v∈R₂p,∃ p:Fin N×Fin N,
    p.1∈B₁c∧p.2∈B₁c∧p.1≠v∧p.2≠v∧op p.1 p.2=v:=fun v hv=>by
   have:=(mem_filter.mp (hs.2.2.2.2.2.1.symm ▸ hv)).2;rw[hbc] at this
   rcases this with⟨u₁,h1,u₂,h2,n1,n2,e⟩;exact⟨(u₁,u₂),h1,h2,n1,n2,e⟩
  let wp:Fin N → Fin N×Fin N:=fun v=>if h : v∈R₂p then (_cO v h).choose else (z0,z0)
  obtain⟨Z,hZR,hZc,hZi⟩:=_aM (fun v=>(wp v).1) (fun v=>(wp v).2)
   R₂p fun v hv=>by
    simp only[wp,dif_pos hv]
    exact⟨(_cO v hv).choose_spec.2.2.1,(_cO v hv).choose_spec.2.2.2.1⟩
  rw[hcf.cards.2.2.2.2.1] at hZc
  refine⟨Z,hZR,hZc,fun v hv=>?_⟩
  have hsp:=(_cO v (hZR hv)).choose_spec;have hi:=hZi v hv;simp only[wp,dif_pos (hZR hv)] at hi
  exact⟨_,_jP.mpr ⟨hsp.1,hi.1⟩,_jP.mpr ⟨hsp.2.1,hi.2⟩,
   hsp.2.2.2.2⟩
 have _f':∀ op∈F,∃ Z⊆A,Z.card=fL∧∀ y∈Z,∃ p:Fin N×Fin N,
   ((p.1∈B₁c∧p.2∈B₁c)∨(p.1∈B₁∧p.2∈A\Z))∧op p.1 p.2=y:=fun op hop=>by
  have hs:=hcf.mem op hop
  have hbc : _K op A=B₁c:=by
   simp[_K,_C,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,B₁c,B₁]
  rcases le_total P.w₂ ((P.wL+2)/3) with hle | hle
  ·have hfL : fL=(P.wL+2)/3:=max_eq_left hle
   have _cO:∀ y∈WL,∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧p.2≠y∧op p.1 p.2=y :=
    fun y hy=>by
     rcases (_jN.mp (hs.2.2.2.2.2.2.1.symm ▸ hy)).2 with⟨u,hu,x,hx,ne,e⟩
     exact⟨(u,x),by simpa[_C,hs.2.2.1,B₁] using hu,hx,ne,e⟩
   let wp:Fin N → Fin N×Fin N:=fun y=>if h : y∈WL then (_cO y h).choose else (z0,z0)
   obtain⟨Z,hZW,hZc,hZi⟩:=_M (fun y=>(wp y).2) WL fun y hy=>by
    simp only[wp,dif_pos hy];exact (_cO y hy).choose_spec.2.2.1
   rw[hcf.cards.2.2.2.2.2.1,← hfL] at hZc
   refine⟨Z,hZW.trans hcf.subs.2.2.2.1,hZc,fun y hy=>?_⟩
   have hsp:=(_cO y (hZW hy)).choose_spec;have hi:=hZi y hy;simp only[wp,dif_pos (hZW hy)] at hi
   exact⟨_,Or.inr ⟨hsp.1,_jP.mpr ⟨hsp.2.1,hi⟩⟩,hsp.2.2.2⟩
  ·have hfL : fL=P.w₂:=max_eq_right hle
   refine⟨W₂,hcf.subs.2.2.2.2.2.trans _jQ,
    hcf.cards.2.2.2.2.2.2.2.1.trans hfL.symm,fun y hy=>?_⟩
   rcases (_jN.mp (hs.2.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with⟨u₁,h1,u₂,h2,e⟩
   rw[hbc] at h1 h2;exact⟨(u₁,u₂),Or.inl ⟨h1,h2⟩,e⟩
 have _ga:∀ op∈F,∃ Z⊆A,Z.card=fR∧∀ y∈Z,∃ p:Fin N×Fin N,
   p.1∈B₁∧p.2∈A\Z∧op p.2 p.1=y:=fun op hop=>by
  have hs:=hcf.mem op hop
  have _cO:∀ y∈WR,∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A∧p.2≠y∧op p.2 p.1=y :=
   fun y hy=>by
    rcases (_jN.mp (hs.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with⟨u,hu,x,hx,ne,e⟩
    exact⟨(u,x),by simpa[_D,_am,_C,hs.2.2.1,B₁] using hu,
     hx,ne,e⟩
  let wp:Fin N → Fin N×Fin N:=fun y=>if h : y∈WR then (_cO y h).choose else (z0,z0)
  obtain⟨Z,hZW,hZc,hZi⟩:=_M (fun y=>(wp y).2) WR fun y hy=>by
   simp only[wp,dif_pos hy];exact (_cO y hy).choose_spec.2.2.1
  rw[hcf.cards.2.2.2.2.2.2.1] at hZc
  refine⟨Z,hZW.trans hcf.subs.2.2.2.2.1,hZc,fun y hy=>?_⟩
  have hsp:=(_cO y (hZW hy)).choose_spec;have hi:=hZi y hy;simp only[wp,dif_pos (hZW hy)] at hi
  exact⟨_,hsp.1,_jP.mpr ⟨hsp.2.1,hi⟩,hsp.2.2.2⟩
 let _dD:=fun op =>
  if h : op∈F then ((hZp op h).choose,(_f' op h).choose,(_ga op h).choose) else (∅,∅,∅)
 have hsub3:(F.image _dD).card ≤ N^(kp+fL+fR):=by
  have c1:(F.image fun op=>(_dD op).1).card ≤ N^kp :=
   _B F _ kp fun op h=>by
    dsimp only[_dD];rw[dif_pos h];exact (hZp op h).choose_spec.2.1
  have c2:(F.image fun op=>(_dD op).2.1).card ≤ N^fL :=
   _B F _ fL fun op h=>by
    dsimp only[_dD];rw[dif_pos h];exact (_f' op h).choose_spec.2.1
  have c3:(F.image fun op=>(_dD op).2.2).card ≤ N^fR :=
   _B F _ fR fun op h=>by
    dsimp only[_dD];rw[dif_pos h];exact (_ga op h).choose_spec.2.1
  have hsub : F.image _dD⊆(F.image fun op=>(_dD op).1) ×ˢ
    ((F.image fun op=>(_dD op).2.1)×ˢ(F.image fun op=>(_dD op).2.2)):=by
   intro x hx;rcases _jR.mp hx with⟨op,h,rfl⟩
   exact _jO.mpr ⟨_jY _ h,
    _jO.mpr ⟨_jY _ h,_jY _ h⟩⟩
  refine (card_le_card hsub).trans ?_
  rw[card_product,card_product];exact (Nat.mul_le_mul c1 (Nat.mul_le_mul c2 c3)).trans (by simp only[pow_add];ring_nf;rfl)
 rw[show 3*(kp+fL+fR)=(kp+fL+fR)+2*(kp+fL+fR) by ring,pow_add,
  mul_assoc (N^(kp+fL+fR)),mul_assoc (N^(kp+fL+fR)),
  mul_assoc (N^(kp+fL+fR))]
 refine _b F _dD _ _ hsub3 fun op₀ hop₀=>?_
 set Zp:=(hZp op₀ hop₀).choose;set ZR:=(_f' op₀ hop₀).choose;set ZC:=(_ga op₀ hop₀).choose;have _hN:=(hZp op₀ hop₀).choose_spec;have _e7:=(_f' op₀ hop₀).choose_spec;have _eL:=(_ga op₀ hop₀).choose_spec;set F₁:=F.filter fun op=>_dD op=_dD op₀
 have hw1:∀ op∈F₁,∀ v : {v // v∈Zp},
   ∃ p:Fin N×Fin N,p.1∈B₁c\Zp∧p.2∈B₁c\Zp∧op p.1 p.2=v.1:=fun op h v=>by
  rcases _jN.mp h with⟨hF,hk⟩
  simp only[_dD,dif_pos hF,dif_pos hop₀,Prod.mk.injEq] at hk;have hsp:=(hZp op hF).choose_spec;rw[hk.1] at hsp;exact hsp.2.2 v.1 v.2
 have hw2:∀ op∈F₁,∀ y : {y // y∈ZR},∃ p:Fin N×Fin N,
   ((p.1∈B₁c∧p.2∈B₁c)∨(p.1∈B₁∧p.2∈A\ZR))∧op p.1 p.2=y.1:=fun op h y=>by
  rcases _jN.mp h with⟨hF,hk⟩
  simp only[_dD,dif_pos hF,dif_pos hop₀,Prod.mk.injEq] at hk;have hsp:=(_f' op hF).choose_spec;rw[hk.2.1] at hsp;exact hsp.2.2 y.1 y.2
 have hw3:∀ op∈F₁,∀ y : {y // y∈ZC},
   ∃ p:Fin N×Fin N,p.1∈B₁∧p.2∈A\ZC∧op p.2 p.1=y.1:=fun op h y=>by
  rcases _jN.mp h with⟨hF,hk⟩
  simp only[_dD,dif_pos hF,dif_pos hop₀,Prod.mk.injEq] at hk;have hsp:=(_ga op hF).choose_spec;rw[hk.2.2] at hsp;exact hsp.2.2 y.1 y.2
 let _fe:=fun op =>
  ((fun v : {v // v∈Zp}=>if h : op∈F₁ then (hw1 op h v).choose else (z0,z0)),
   (fun y : {y // y∈ZR}=>if h : op∈F₁ then (hw2 op h y).choose else (z0,z0)),
   (fun y : {y // y∈ZC}=>if h : op∈F₁ then (hw3 op h y).choose else (z0,z0)))
 have hwit3:(F₁.image _fe).card ≤ N^(2*(kp+fL+fR)):=by
  refine (card_le_card (t:=univ) fun _ _=>_jW _).trans ?_
  rw[card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
   Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
   Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,_hN.2.1,_e7.2.1,_eL.2.1]
  exact le_of_eq (by simp only[mul_add,pow_add,pow_mul,sq];ring)
 rw[mul_assoc (N^(2*(kp+fL+fR))),mul_assoc (N^(2*(kp+fL+fR)))];refine _b F₁ _fe _ _ hwit3 fun op₁ _=>?_
 set F₂:=F₁.filter fun op=>_fe op=_fe op₁
 have _eK : Zp⊆B₁\R₁:=_hN.1.trans (hcf.subs.2.2.1.trans fun u hu =>
  _jP.mpr ⟨(_jP.mp hu).1,
   fun h=>(_jP.mp hu).2 (_jS _ h)⟩)
 rw[mul_assoc]
 refine (_c F₂ (((B₁\R₁)\Zp)×ˢA) _ag (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_jN.mp (_jN.mp hop).1).1
   p.1 (_jQ (_jQ (_jO.mp hp).1))
   p.2 (_jO.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ _=>?_).trans
  (by rw[card_product,card_sdiff_of_subset _eK,
    card_sdiff_of_subset hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,_hN.2.1,
    hcf.cards.2.2.2.2.2.2.2.2])
 rw[filter_congr_decidable (s:=F₂)];set F₃:=F₂.filter fun op=>∀ p∈((B₁\R₁)\Zp)×ˢA,_ag op p=_ag op₂ p
 have _dZ:∀ op∈F₃,op∈F:=fun _ h =>
  (_jN.mp (_jN.mp (_jN.mp h).1).1).1
 have _dB:∀ x∈F₃,∀ y∈F₃,∀ u∈B₁\R₁,∀ z∈A,x u z=y u z:=by
  intro x hx y hy u hu z hz
  have _cU:∀ w∈(B₁\R₁)\Zp,∀ t∈A,x w t=y w t:=fun w hw t ht =>
   _L (((_jN.mp hx).2 (w,t) (_jO.mpr ⟨hw,ht⟩)).trans
    ((_jN.mp hy).2 (w,t) (_jO.mpr ⟨hw,ht⟩)).symm)
  by_cases huZ : u∈Zp
  ·have hx1 : x∈F₁:=(_jN.mp (_jN.mp hx).1).1
   have hy1 : y∈F₁:=(_jN.mp (_jN.mp hy).1).1;have hwx:=(hw1 x hx1 ⟨u,huZ⟩).choose_spec;have hwy:=(hw1 y hy1 ⟨u,huZ⟩).choose_spec
   have _gl:(hw1 y hy1 ⟨u,huZ⟩).choose=(hw1 x hx1 ⟨u,huZ⟩).choose:=by
    have _fg:=(_jN.mp (_jN.mp hx).1).2.trans
     (_jN.mp (_jN.mp hy).1).2.symm
    simp only[_fe,Prod.mk.injEq] at _fg
    have:=congr_fun _fg.1 ⟨u,huZ⟩;simp only[dif_pos hx1,dif_pos hy1] at this
    exact this.symm
   rw[_gl] at hwy;set wp:=(hw1 x hx1 ⟨u,huZ⟩).choose
   have hsub' : B₁c\Zp⊆(B₁\R₁)\Zp:=fun w hw =>
    _jP.mpr ⟨_jP.mpr
     ⟨(_jP.mp (_jP.mp hw).1).1,
     fun h=>(_jP.mp (_jP.mp hw).1).2 (_jS _ h)⟩,
     (_jP.mp hw).2⟩
   obtain⟨_dk,_,_dR,_,_⟩:=hcf.agree x (_dZ x hx) y (_dZ y hy);have _ij : wp.1∈B₁:=_jQ (_jQ hwx.1)
   have hstep : x wp.1 (y wp.2 z)=y wp.1 (y wp.2 z):=by
    by_cases htA : y wp.2 z∈A;· exact _cU wp.1 (hsub' hwx.1) _ htA
    ·by_cases htB : y wp.2 z∈B₀;· exact _dk wp.1 _ij _ htB
     ·exact _dR wp.1 _ij _ (_jP.mpr ⟨_j3.mpr htA,htB⟩)
   calc
    x u z=x (x wp.1 wp.2) z:=by rw[hwx.2.2]
    _=x wp.1 (x wp.2 z):=(hcf.mem x (_dZ x hx)).1 _ _ _
    _=x wp.1 (y wp.2 z):=by rw[_cU wp.2 (hsub' hwx.2.1) z hz]
    _=y wp.1 (y wp.2 z):=hstep
    _=y (y wp.1 wp.2) z:=((hcf.mem y (_dZ y hy)).1 _ _ _).symm
    _=y u z:=by rw[hwy.2.2]
  ·exact _cU u (_jP.mpr ⟨hu,huZ⟩) z hz
 have _f6:∀ x∈F₃,∀ y∈F₃,
   (∀ u∈A,∀ b∈B₀,x u b=y u b)→(∀ b∈B₀,∀ u∈A,x b u=y b u) →
   (∀ u∈A,∀ v∈A\ZC,u∉ZR → x u v=y u v) →
   (∀ u∈A,∀ v∈A,x u v=y u v):=by
  intro x hx y hy _ft _fa hkeptAA;have hxF:=_dZ x hx;have hyF:=_dZ y hy;have hx1 : x∈F₁:=(_jN.mp (_jN.mp hx).1).1;have hy1 : y∈F₁:=(_jN.mp (_jN.mp hy).1).1;have hax:=(hcf.mem x hxF).1;have hay:=(hcf.mem y hyF).1;have hBx:=(hcf.mem x hxF).2.2.1;have hBy:=(hcf.mem y hyF).2.2.1;obtain⟨_dk,_ed,_dR,hAB1_nc,_⟩:=hcf.agree x hxF y hyF
  have _fg:=(_jN.mp (_jN.mp hx).1).2.trans
   (_jN.mp (_jN.mp hy).1).2.symm
  simp only[_fe,Prod.mk.injEq] at _fg
  have _gV:∀ u∈A,∀ v∈A\ZC,x u v=y u v:=fun u hu v hv=>by
   by_cases huR : u∈ZR
   ·have hwx:=(hw2 x hx1 ⟨u,huR⟩).choose_spec;have hwy:=(hw2 y hy1 ⟨u,huR⟩).choose_spec
    have hpe:(hw2 y hy1 ⟨u,huR⟩).choose=(hw2 x hx1 ⟨u,huR⟩).choose:=by
     have:=congr_fun _fg.2.1 ⟨u,huR⟩;simp only[dif_pos hx1,dif_pos hy1] at this
     exact this.symm
    rw[hpe] at hwy;set wp:=(hw2 x hx1 ⟨u,huR⟩).choose;rcases hwx.1 with⟨hb1,hb2⟩ | ⟨hb1,ha2⟩
    ·have h2B : wp.2∈B₁\R₁:=_jP.mpr ⟨(_jP.mp hb2).1,
      fun h=>(_jP.mp hb2).2 (_jS _ h)⟩
     have h1B : wp.1∈B₁\R₁:=_jP.mpr ⟨(_jP.mp hb1).1,
      fun h=>(_jP.mp hb1).2 (_jS _ h)⟩
     have hvA : v∈A:=(_jP.mp hv).1;have e2 : x wp.2 v=y wp.2 v:=_dB x hx y hy wp.2 h2B v hvA
     have e1 : x wp.1 (y wp.2 v)=y wp.1 (y wp.2 v):=by
      by_cases tA : y wp.2 v∈A;· exact _dB x hx y hy wp.1 h1B _ tA
      ·by_cases tB : y wp.2 v∈B₀;· exact _dk wp.1 (_jP.mp h1B).1 _ tB
       ·exact _dR wp.1 (_jP.mp h1B).1 _
         (_jP.mpr ⟨_j3.mpr tA,tB⟩)
     calc
      x u v=x (x wp.1 wp.2) v:=by rw[hwx.2]
      _=x wp.1 (x wp.2 v):=hax _ _ _
      _=y wp.1 (y wp.2 v):=by rw[e2,e1]
      _=y (y wp.1 wp.2) v:=(hay _ _ _).symm
      _=y u v:=by rw[hwy.2]
    ·rcases _jP.mp ha2 with⟨h2A,h2nR⟩
     have e2 : x wp.2 v=y wp.2 v:=hkeptAA wp.2 h2A v hv h2nR
     have h2vB : y wp.2 v∈B₀:=hBy ▸ _jR.mpr
      ⟨(wp.2,v),_jO.mpr ⟨h2A,(_jP.mp hv).1⟩,rfl⟩
     calc
      x u v=x (x wp.1 wp.2) v:=by rw[hwx.2]
      _=x wp.1 (x wp.2 v):=hax _ _ _
      _=y wp.1 (y wp.2 v):=by rw[e2,_dk wp.1 hb1 _ h2vB]
      _=y (y wp.1 wp.2) v:=(hay _ _ _).symm
      _=y u v:=by rw[hwy.2]
   ·exact hkeptAA u hu v hv huR
  intro u hu v hv;by_cases hvC : v∈ZC
  ·have hwx:=(hw3 x hx1 ⟨v,hvC⟩).choose_spec;have hwy:=(hw3 y hy1 ⟨v,hvC⟩).choose_spec
   have hpe:(hw3 y hy1 ⟨v,hvC⟩).choose=(hw3 x hx1 ⟨v,hvC⟩).choose:=by
    have:=congr_fun _fg.2.2 ⟨v,hvC⟩;simp only[dif_pos hx1,dif_pos hy1] at this
    exact this.symm
   rw[hpe] at hwy;set wp:=(hw3 x hx1 ⟨v,hvC⟩).choose;have e2 : x u wp.2=y u wp.2:=_gV u hu wp.2 hwx.2.1
   have hu2B : y u wp.2∈B₀:=hBy ▸ _jR.mpr
    ⟨(u,wp.2),_jO.mpr ⟨hu,(_jP.mp hwx.2.1).1⟩,rfl⟩
   calc
    x u v=x u (x wp.2 wp.1):=by rw[hwx.2.2]
    _=x (x u wp.2) wp.1:=(hax _ _ _).symm
    _=y (y u wp.2) wp.1:=by rw[e2,_ed _ hu2B wp.1 hwx.1]
    _=y u (y wp.2 wp.1):=hay _ _ _
    _=y u v:=by rw[hwy.2.2]
  ·exact _gV u hu v (_jP.mpr ⟨hv,hvC⟩)
 by_cases hd0 : P.d=0
 ·
  have hbd0 : bd=0:=if_pos hd0;let IntK:=(A\ZR)×ˢ(A\ZC);have hAc : A.card=a:=hcf.cards.2.2.2.2.2.2.2.2;have _jp : fL ≤ a:=by rw[← _e7.2.1,← hAc];exact card_le_card _e7.1
  have _jq : fR ≤ a:=by rw[← _eL.2.1,← hAc];exact card_le_card _eL.1
  have _f5 : IntK.card=a^2 - omitA:=by
   rw[card_product,card_sdiff_of_subset _e7.1,
    card_sdiff_of_subset _eL.1,hAc,_e7.2.1,_eL.2.1]
   simp only[omitA,hbd0,Nat.sub_zero]
   have h1:(a - fL)*(a - fR)+(fL*(a - fR)+a*fR)=a^2:=by
    zify [_jp,_jq];ring
   omega
  have _gw : kept=a^2 - omitA:=by
   rw[← _f5,card_product,card_sdiff_of_subset _e7.1,
    card_sdiff_of_subset _eL.1,hAc,_e7.2.1,_eL.2.1]
   simp only[kept,hbd0,Nat.sub_zero]
  rw[hd0,Nat.sub_zero,_gw,Nat.sub_self,pow_zero,mul_one]
  refine (_d F₃ IntK (fun op p=>op p.1 p.2) (fun _=>B₀) (fun _=>P.m₁)
   (fun x hx y hy hag=>?_)
   (fun op hop p hp=>(hcf.mem op (_dZ op hop)).2.2.1 ▸ _jR.mpr
    ⟨p,_jO.mpr ⟨_jQ (_jO.mp hp).1,
     _jQ (_jO.mp hp).2⟩,rfl⟩)
   (fun _ _=>hcf.cards.1.le)).trans (by rw[prod_const,_f5])
  have hxF:=_dZ x hx;have hyF:=_dZ y hy;have hdx:=htf.d0_act hd0 x hxF;have hdy:=htf.d0_act hd0 y hyF
  have _ft:∀ u∈A,∀ b∈B₀,x u b=y u b:=fun u hu b hb =>
   (hdx.1 u hu b hb).trans (hdy.1 u hu b hb).symm
  have _fa:∀ b∈B₀,∀ u∈A,x b u=y b u:=fun b hb u hu =>
   (hdx.2.1 b hb u hu).trans (hdy.2.1 b hb u hu).symm
  have hAA:=_f6 x hx y hy _ft _fa fun u hu v hv huR =>
   hag (u,v) (_jO.mpr ⟨_jP.mpr ⟨hu,huR⟩,hv⟩)
  have _ee:=(hcf.mem x hxF).2.2.2.2.2.2.2.2.2
  have _jD : _aH A fr⊆A×ˢA:=union_subset
   (product_subset_product_left (union_subset _ee.1 fun u hu=>by
    rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_ee.2.2.2.2.2.1 i).2.1))
   (product_subset_product_right (union_subset
    (fun u hu=>by rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_ee.2.2.2.2.1 i).1)
    _ee.2.2.1))
  exact hcf.uniq x hxF y hyF (_dB x hx y hy)
   (fun p hp=>hAA p.1 (_jO.mp (_jD hp)).1
    p.2 (_jO.mp (_jD hp)).2) hAA
 ·
  have hbd1 : bd=2*P.d+1:=if_neg hd0;let Bdr:=_aH A fr;let IntK:=((A\_l fr)\ZR)×ˢ((A\_h fr)\ZC)
  let OmitS:=((ZR\_l fr)×ˢ((A\_h fr)\ZC)) ∪
   ((A\_l fr)×ˢ(ZC\_h fr))
  have _ee:=(hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2;have hbR:(_l fr).card ≤ bd:=hbd1 ▸ _aa _ee;have hbC:(_h fr).card ≤ bd:=hbd1 ▸ _ab _ee;have hAc : A.card=a:=hcf.cards.2.2.2.2.2.2.2.2;have hZRc : ZR.card=fL:=_e7.2.1;have hZCc : ZC.card=fR:=_eL.2.1
  have _dG : kept ≤ IntK.card:=by
   rw[card_product]
   have r1 : a - bd - fL≤((A\_l fr)\ZR).card:=by
    have:=le_card_sdiff ZR (A\_l fr)
    have:=le_card_sdiff (_l fr) A;omega
   have r2 : a - bd - fR≤((A\_h fr)\ZC).card:=by
    have:=le_card_sdiff ZC (A\_h fr)
    have:=le_card_sdiff (_h fr) A;omega
   exact _ks r1 r2
  have _gq : omitA ≤ OmitS.card:=by
   have _c9 : Disjoint ((ZR\_l fr)×ˢ((A\_h fr)\ZC))
     ((A\_l fr)×ˢ(ZC\_h fr)) :=
    _ka.mpr fun p h1 h2 =>
     (_jP.mp (_jO.mp h1).2).2
      (_jP.mp (_jO.mp h2).2).1
   rw[card_union_of_disjoint _c9,card_product,card_product];have s1:=le_card_sdiff (_l fr) ZR;have s2:=le_card_sdiff ZC (A\_h fr);have s3:=le_card_sdiff (_h fr) A;have s4:=le_card_sdiff (_l fr) A;have s5:=le_card_sdiff (_h fr) ZC
   exact Nat.add_le_add (_ks (by omega) (by omega))
    (_ks (by omega) (by omega))
  have _cN : Bdr⊆A×ˢA:=by
   have hR : _l fr⊆A:=union_subset _ee.1 fun u hu=>by
    rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_ee.2.2.2.2.2.1 i).2.1
   have hC : _h fr⊆A:=union_subset
    (fun u hu=>by rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_ee.2.2.2.2.1 i).1)
    _ee.2.2.1
   exact union_subset (product_subset_product_left hR)
    (product_subset_product_right hC)
  have hsum3 : Bdr.card+IntK.card+OmitS.card=a^2:=by
   have hd1 : Disjoint Bdr IntK:=_ka.mpr fun p h1 h2=>by
    rcases _jX.mp h1 with h | h
    ·exact (_jP.mp (_jP.mp (_jO.mp h2).1).1).2
      (_jO.mp h).1
    ·exact (_jP.mp (_jP.mp (_jO.mp h2).2).1).2
      (_jO.mp h).2
   have hd2 : Disjoint (Bdr∪IntK) OmitS:=_ka.mpr fun p h1 h2=>by
    rcases _jX.mp h1 with hb | hi
    ·rcases _jX.mp hb with hb | hb <;>
      rcases _jX.mp h2 with ho | ho
     ·exact (_jP.mp (_jO.mp ho).1).2 (_jO.mp hb).1
     ·exact (_jP.mp (_jO.mp ho).1).2 (_jO.mp hb).1
     ·exact (_jP.mp (_jP.mp (_jO.mp ho).2).1).2
       (_jO.mp hb).2
     ·exact (_jP.mp (_jO.mp ho).2).2 (_jO.mp hb).2
    ·rcases _jX.mp h2 with ho | ho
     ·exact (_jP.mp (_jO.mp hi).1).2
       (_jP.mp (_jO.mp ho).1).1
     ·exact (_jP.mp (_jO.mp hi).2).2
       (_jP.mp (_jO.mp ho).2).1
   rw[← card_union_of_disjoint hd1,← card_union_of_disjoint hd2]
   have heq : Bdr∪IntK∪OmitS=A×ˢA:=by
    refine Subset.antisymm (union_subset (union_subset _cN
     (fun p hp=>_jO.mpr
      ⟨_jQ (_jQ (_jO.mp hp).1),
       _jQ (_jQ (_jO.mp hp).2)⟩))
     (fun p hp=>by
      rcases _jX.mp hp with h | h
      ·exact _jO.mpr
        ⟨_e7.1 (_jQ (_jO.mp h).1),
        _jQ (_jQ (_jO.mp h).2)⟩
      ·exact _jO.mpr ⟨_jQ (_jO.mp h).1,
        _eL.1 (_jQ (_jO.mp h).2)⟩)) fun p hp=>?_
    rcases _jO.mp hp with⟨hu,hv⟩
    by_cases hr : p.1∈_l fr
    ·exact _jS _ (_jS _
      (_jS _ (_jO.mpr ⟨hr,hv⟩)))
    by_cases hc : p.2∈_h fr
    ·exact _jS _ (_jS _
      (_jT _ (_jO.mpr ⟨hu,hc⟩)))
    by_cases hC : p.2∈ZC
    ·exact _jT _ (_jT _ (_jO.mpr
      ⟨_jP.mpr ⟨hu,hr⟩,_jP.mpr ⟨hC,hc⟩⟩))
    by_cases hR : p.1∈ZR
    ·exact _jT _ (_jS _ (_jO.mpr
      ⟨_jP.mpr ⟨hR,hr⟩,
       _jP.mpr ⟨_jP.mpr ⟨hv,hc⟩,hC⟩⟩))
    ·exact _jS _ (_jT _ (_jO.mpr
      ⟨_jP.mpr ⟨_jP.mpr ⟨hu,hr⟩,hR⟩,
       _jP.mpr ⟨_jP.mpr ⟨hv,hc⟩,hC⟩⟩))
   rw[heq,card_product,hAc,sq]
  refine (_c F₃ Bdr (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
   ((P.m₁ - P.d)^IntK.card)
   (fun op hop p hp =>
    (hcf.mem op (_dZ op hop)).2.2.1 ▸ _jR.mpr ⟨p,_cN hp,rfl⟩)
   (fun _ _=>hcf.cards.1.le) fun op₃ hop₃=>?_).trans ?_
  ·rw[filter_congr_decidable (s:=F₃)]
   set F₄:=F₃.filter fun op=>∀ p∈Bdr,op p.1 p.2=op₃ p.1 p.2;have hs3:=hcf.mem op₃ (_dZ op₃ hop₃)
   have hinj4:∀ x∈F₄,∀ y∈F₄,(∀ p∈IntK,x p.1 p.2=y p.1 p.2) → x=y:=by
    intro x hx y hy hag;rcases _jN.mp hx with⟨hx3,hxb⟩
    rcases _jN.mp hy with⟨hy3,hyb⟩
    have _dN:∀ p∈Bdr,x p.1 p.2=y p.1 p.2:=fun p hp =>
     (hxb p hp).trans (hyb p hp).symm
    have hsx:=hcf.mem x (_dZ x hx3);have hsy:=hcf.mem y (_dZ y hy3)
    obtain⟨_ft,_fa,_⟩:=_I hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
     hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2
     (hcf.agree x (_dZ x hx3) y (_dZ y hy3)).2.2.2.2 _dN
    exact hcf.uniq x (_dZ x hx3) y (_dZ y hy3) (_dB x hx3 y hy3) _dN
     (_f6 x hx3 y hy3 _ft _fa fun u hu v hv huR=>by
      have hvA:=(_jP.mp hv).1;have hvnC:=(_jP.mp hv).2;by_cases hr : u∈_l fr
      ·exact _dN (u,v) (_jS _ (_jO.mpr ⟨hr,hvA⟩))
      by_cases hc : v∈_h fr
      ·exact _dN (u,v) (_jT _ (_jO.mpr ⟨hu,hc⟩))
      exact hag (u,v) (_jO.mpr
       ⟨_jP.mpr ⟨_jP.mpr ⟨hu,hr⟩,huR⟩,
        _jP.mpr ⟨_jP.mpr ⟨hvA,hc⟩,hvnC⟩⟩))
   have _hM:=(_I hs3.1 hs3.1 hs3.2.2.1 hs3.2.2.1 hs3.2.2.2.2.2.2.2.2.2
    hs3.2.2.2.2.2.2.2.2.2 (fun _ _=>rfl) (fun _ _=>rfl)).2.2.2
   have _do:∀ p∈IntK,p.1∈A∧p.2∈A:=fun p hp =>
    ⟨_jQ (_jQ (_jO.mp hp).1),
     _jQ (_jQ (_jO.mp hp).2)⟩
   refine (_d F₄ IntK (fun op p=>op p.1 p.2)
    (fun p=>B₀.filter fun b =>
     (∀ s∈fr.1,op₃ s b=op₃ (op₃ s p.1) p.2) ∧
     (∀ s∈fr.2.1,op₃ b s=op₃ p.1 (op₃ p.2 s)))
    (fun _=>P.m₁ - P.d) hinj4 (fun op hop p hp=>?_)
    (fun p hp=>hcf.cards.1 ▸ _hM p.1 (_do p hp).1 p.2 (_do p hp).2)).trans
    (by rw[prod_const])
   rcases _jN.mp hop with⟨hop3,hopb⟩
   have hso:=hcf.mem op (_dZ op hop3)
   exact (_I hso.1 hs3.1 hso.2.2.1 hs3.2.2.1
    hso.2.2.2.2.2.2.2.2.2 hs3.2.2.2.2.2.2.2.2.2
    (hcf.agree op (_dZ op hop3) op₃ (_dZ op₃ hop₃)).2.2.2.2 hopb).2.2.1
    p.1 (_do p hp).1 p.2 (_do p hp).2
  ·rw[mul_comm (P.m₁^Bdr.card)]
   have _h4 : Bdr.card ≤ a^2 - omitA - IntK.card:=by omega
   obtain⟨t,ht⟩:=Nat.exists_eq_add_of_le _dG
   calc
    (P.m₁ - P.d)^IntK.card*P.m₁^Bdr.card
     ≤ (P.m₁ - P.d)^(kept+t)*P.m₁^(a^2 - omitA-(kept+t)):=by
      rw[← ht];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 _h4)
    _≤(P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept):=by
      rw[pow_add,mul_assoc,
       show a^2 - omitA - kept=t+(a^2 - omitA-(kept+t)) by omega,pow_add]
      exact _kq _
       (_kr _ (_kv (_kt _ _) t))
lemma _bv {N a bd fL fR:ℕ}{P : SmallParams}{SavG:ℝ}
  (_cu:(100000:ℝ)≤(N:ℝ)) (hL1 : 100000 ≤ log (N:ℝ))
  (_cA : 99/100*(N:ℝ)≤(a:ℝ)) (_cL:(a:ℝ)≤(N:ℝ))
  (_dq:(P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/1000000) (hd_lt : P.d < P.m₁)
  (hg_le : P.g≤2*P.q+2*a)
  (_cK:(bd:ℝ)≤(N:ℝ)/1000)
  (_cG : 95/100*log (N:ℝ) ≤ log (P.m₁:ℝ))
  (hfg:¬ ((fL:ℝ)≤(N:ℝ)/20∧(fR:ℝ)≤(N:ℝ)/20))
  (_hP:(((fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd):ℕ):ℝ) *
   log (P.m₁:ℝ)≤SavG) :
  let L:=log (N:ℝ);let kept:=(a - bd - fL)*(a - bd - fR)
  1/1000*(P.g:ℝ)*(N:ℝ)*L +
   (if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)) -
   SavG-(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) ≤
   -((1/80*(P.g:ℝ)+(P.d:ℝ))*(N:ℝ)*L)+1/100*(P.q:ℝ)*(N:ℝ):=by
 intro L kept;have hNpos:(0:ℝ)<(N:ℝ):=by linarith only[_cu]
 have hLpos : 0 < L:=by linarith only[hL1]
 have _cC : 0≤(N:ℝ)*L:=_kB hNpos.le hLpos.le
 have ho : 35/1000*(N:ℝ)^2 ≤
   (((fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd):ℕ):ℝ):=by
  by_cases hfR_sm:(fR:ℝ)≤(N:ℝ)/20
  ·have _g2:(N:ℝ)/20<(fL:ℝ):=by
    by_contra h;push Not at h;exact hfg ⟨h,hfR_sm⟩
   have r1 : 4/100*(N:ℝ)≤((fL - bd:ℕ):ℝ):=by
    rw[cast_sub (by
     exact_mod_cast (show (bd:ℝ)≤(fL:ℝ) by linarith only[_cK,_g2,hNpos]))]
    linarith only[_cK,_g2]
   have r2 : 9/10*(N:ℝ)≤((a - bd - fR:ℕ):ℝ):=by
    have e1 : bd ≤ a:=by
     exact_mod_cast (show (bd:ℝ)≤(a:ℝ) by linarith only[_cK,_cA,hNpos])
    have e2 : fR ≤ a - bd:=by
     exact_mod_cast (show (fR:ℝ)≤((a - bd:ℕ):ℝ) by
      rw[cast_sub e1];linarith only[hfR_sm,_cK,_cA,hNpos])
    rw[cast_sub e2,cast_sub e1];linarith only[hfR_sm,_cK,_cA]
   push_cast
   linarith only[mul_le_mul r1 r2 (by positivity) (cast_nonneg _),sq_nonneg (N:ℝ),
    _kB (_ki (α:=ℝ) (a - bd)) (_ki (α:=ℝ) (fR - bd))]
  ·push Not at hfR_sm
   have r1 : 9/10*(N:ℝ)≤((a - bd:ℕ):ℝ):=by
    rw[cast_sub (by
     exact_mod_cast (show (bd:ℝ)≤(a:ℝ) by linarith only[_cK,_cA,hNpos]))]
    linarith only[_cK,_cA]
   have r2 : 4/100*(N:ℝ)≤((fR - bd:ℕ):ℝ):=by
    rw[cast_sub (by
     exact_mod_cast (show (bd:ℝ)≤(fR:ℝ) by linarith only[_cK,hfR_sm,hNpos]))]
    linarith only[_cK,hfR_sm]
   push_cast
   linarith only[mul_le_mul r1 r2 (by positivity) (cast_nonneg _),sq_nonneg (N:ℝ),
    _kB (_ki (α:=ℝ) (fL - bd))
     (_ki (α:=ℝ) (a - bd - fR))]
 have hSav2 : 33/1000*((N:ℝ)^2*L)≤SavG:=by
  have m:=_kA ho _cG (by linarith only[hLpos]) (_ki _)
  linarith only[m,_hP,_kB (_kM (N:ℝ)) hLpos.le,
   show 35/1000*(N:ℝ)^2*(95/100*L)=133/4000*((N:ℝ)^2*L) by ring]
 have hg_2N:(P.g:ℝ)≤21/10*(N:ℝ):=by
  have hr:(P.g:ℝ)≤2*(P.q:ℝ)+2*(a:ℝ):=by exact_mod_cast hg_le
  linarith only[hr,_cL,_dq,_ki (α:=ℝ) P.m₁,hNpos]
 have hd_6:(P.d:ℝ)≤(N:ℝ)/1000000:=(_kk.mpr hd_lt.le).trans
  (by linarith only[_dq,_ki (α:=ℝ) P.q])
 have _hJ:(if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)) ≤
   1/1000*((N:ℝ)^2*L):=by
  split_ifs
  ·linarith only[_kz
    (show (2000:ℝ)≤(N:ℝ)^2 by nlinarith only[_cu]) hLpos.le]
  ·have m1:=_kz hd_6 hNpos.le
   have m2:=_ky (show (1:ℝ)≤L by linarith only[hL1])
    (_kM (N:ℝ))
   linarith only[m1,m2,_kM (N:ℝ),
    show (N:ℝ)/1000000*(N:ℝ)=1/1000000*(N:ℝ)^2 by ring]
 have mg:=_kz hg_2N _cC;have md:=_kz hd_6 _cC;have hqnn : 0≤(P.q:ℝ)*(N:ℝ):=_kB (_ki _) hNpos.le
 have _iT : 0≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) :=
  _kD (_kB (_ki _) (_ki _)) (_ki _)
 have hn2l : 0≤(N:ℝ)^2*L:=_kB (_kM _) hLpos.le
 linarith only[hSav2,_hJ,mg,md,hqnn,_iT,hn2l,
  show (P.g:ℝ)*((N:ℝ)*L)=(P.g:ℝ)*(N:ℝ)*L by ring,
  show (P.d:ℝ)*((N:ℝ)*L)=(P.d:ℝ)*(N:ℝ)*L by ring,
  show 21/10*(N:ℝ)*((N:ℝ)*L)=21/10*((N:ℝ)^2*L) by ring,
  show (N:ℝ)/1000000*((N:ℝ)*L)=1/1000000*((N:ℝ)^2*L) by ring]
lemma _aj {N:ℕ}
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (_df : log (N:ℝ)^4≤(N:ℝ))
  (_c5 : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (P : SmallParams) (_dU : Dε*(P.m₁+P.q)≤N)
  (_cI : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁:ℝ))
  (hm_hi:(P.m₁:ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (hq1 : 1≤P.q) (_ef:(P.q:ℝ)≤120*log (N:ℝ))
  (_fT : 1≤P.g∨1≤P.d)
  (S:Finset (Fin N → Fin N → Fin N))
  (hS:∀ op∈S,Assoc op∧_m op (_a op) ∧
   _j op (_a op)=P) :
  let L:=log (N:ℝ)
  (S.card:ℝ) ≤ exp (112/100*(P.q:ℝ)*(N:ℝ) -
   (1/80*(P.g:ℝ)+(P.d:ℝ))*(N:ℝ)*L)*(F0 N:ℝ):=by
 classical
 intro L;by_cases hne : S.card=0
 ·rw[hne,cast_zero];positivity
 obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);obtain⟨_,hi_w,hp_w⟩:=hS op_w hop_w;have hM1:(1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr _aL;have hL1 : 100000≤L:=by nlinarith only[hL,hM1]
 have hLpos : 0 < L:=by linarith only[hL1]
 have hNpos:(0:ℝ)<(N:ℝ):=_kJ (_kL hLpos 4) _df
 have _cM : 10000*L^2≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^2:=by nlinarith only[hL1]
  linarith only[_kz t1 (_kM L),_df,
   show L^2*L^2=L^4 by ring]
 have _cu:(100000:ℝ)≤(N:ℝ):=by nlinarith only[_cM,hL1]
 have hN1 : 1≤N:=by exact_mod_cast (show (1:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hN2 : 2≤N:=_kk.mp (show (2:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hDpos:(0:ℝ)<(Dε:ℝ):=_kj.mpr Dε_pos';have hD6:(1000000:ℝ)≤(Dε:ℝ):=million_le_Dε
 have _dq:(P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/1000000 :=
  (show (P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ) by
   rw[le_div_iff₀ hDpos];exact_mod_cast (by linarith only[_dU]:(P.m₁+P.q)*Dε ≤ N)).trans
  (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
 have hm1 : 1≤P.m₁:=by
  exact_mod_cast (show (1:ℝ)≤(P.m₁:ℝ) from
   le_trans (by rw[le_div_iff₀ hLpos];nlinarith only[_cM,hL1]) _cI)
 have hm1_N : P.m₁ < N:=by
  exact_mod_cast (show (P.m₁:ℝ)<(N:ℝ) by
   linarith only[_dq,_ki (α:=ℝ) P.q,hNpos])
 set a:=N - P.m₁ - P.q
 have _di:(a:ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ):=by
  have hle : P.m₁+P.q ≤ N:=by
      exact_mod_cast (show (P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ) by
       linarith only[_dq,hNpos])
  rw[show a=N-(P.m₁+P.q) by omega,cast_sub hle];push_cast;ring
 have _cA : 99/100*(N:ℝ)≤(a:ℝ):=by linarith only[_di,_dq,hNpos]
 have _cL:(a:ℝ)≤(N:ℝ):=_kk.mpr (by omega)
 have _dJ : P.r₁ ≤ P.q∧P.c₁ ≤ P.q∧P.r₂p ≤ P.q - P.r₁ ∧
   P.wL+P.w₂ ≤ a∧P.wR ≤ a∧P.d < P.m₁:=by
  set Aw:=_a op_w
  have hAw : Aw.card=a:=by
   have:=_s hi_w
   have e1:=congr_arg SmallParams.m₁ hp_w;have e2:=congr_arg SmallParams.q hp_w;dsimp[_j] at e1 e2;omega
  have hr1 : P.r₁ ≤ P.q:=by
   rw[← hp_w];exact card_le_card (filter_subset _ _)
  have hc1 : P.c₁ ≤ P.q:=by
   rw[← hp_w];dsimp[_j,_7,_8];exact (card_le_card (filter_subset _ _)).trans (by rw[_D])
  have hr2 : P.r₂p ≤ P.q - P.r₁:=by
   rw[← hp_w];dsimp[_j,_Q,_K]
   refine (card_le_card ((_jV _ _).trans fun u hu =>
    _jP.mpr ⟨(_jP.mp hu).1,
     fun h=>(_jP.mp hu).2 (_jS _ h)⟩)).trans ?_
   exact le_of_eq (card_sdiff_of_subset (_jV _ _))
  have hwl : P.wL+P.w₂ ≤ a:=by
   rw[← hAw,← hp_w];dsimp[_j]
   have hd : Disjoint (_R op_w Aw) (_ae op_w Aw):=_ka.mpr fun u h1 h2 =>
    (_jP.mp (_jV _ _ h2)).2 h1
   rw[← card_union_of_disjoint hd]
   exact card_le_card (union_subset (_jV _ _)
    ((_jV _ _).trans _jQ))
  have hwr : P.wR ≤ a:=by
   rw[← hAw,← hp_w];exact card_le_card (filter_subset _ _)
  have hd_lt : P.d < P.m₁:=by
   have hneA : Aw.Nonempty:=_j2.mp (by
    rw[hAw];exact_mod_cast (show (1:ℝ)≤(a:ℝ) by linarith only[_cA,_cu]))
   have hd0:=_aP (op:=op_w) hneA;have e1 : _ai op_w Aw=P.d:=congr_arg SmallParams.d hp_w;have e2:(_f op_w Aw).card=P.m₁:=congr_arg SmallParams.m₁ hp_w;omega
  exact⟨hr1,hc1,hr2,hwl,hwr,hd_lt⟩
 rcases _dJ with⟨_dm,_dy,hr2_qr,_hd,_hc,hd_lt⟩
 have _cG : 95/100*L ≤ log (P.m₁:ℝ):=by
  have h1:(N:ℝ)/(3*L)≤(P.m₁:ℝ):=le_trans
   (by rw[div_le_div_iff₀ (by positivity) hLpos];nlinarith only[hNpos,hLpos]) _cI
  refine le_trans ?_ (log_le_log (by positivity) h1)
  rw[log_div hNpos.ne' (by positivity),
   show 3*L=(3/2)*(2*L) by ring,log_mul (by norm_num) (by positivity)]
  have h2 : log (2*L)<1/40000*L:=(_kG hLpos).mp _c5
  have h3 : log (3/2:ℝ)≤1 :=
   (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have _eo : log (N:ℝ)=L:=rfl;linarith only[_eo,h2,h3,hL1]
 set kp:=(P.r₂p+4)/5;set fL:=max ((P.wL+2)/3) P.w₂;set fR:=(P.wR+2)/3;set bd:=if P.d=0 then 0 else 2*P.d+1
 set kept:=(a - bd - fL)*(a - bd - fR);set omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd);set pL:=P.m₁+P.r₁+P.wL+1
 have _fj : S.card ≤ _e N P*(N^(3*(kp+fL+fR)) *
   pL^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept*P.m₁^(a^2 - omitA - kept)) :=
  _A hN1 P S (fun op hop=>by
   obtain⟨ha,hi,hp⟩:=hS op hop
   have:=_s hi
   have e1:(_f op (_a op)).card=P.m₁:=congr_arg SmallParams.m₁ hp;have e2:(_C op (_a op)).card=P.q:=congr_arg SmallParams.q hp
   have ha1 : 1 ≤ a:=by
    exact_mod_cast (show (1:ℝ)≤(a:ℝ) by linarith only[_cA,_cu])
   exact⟨ha,hi,_j2.mp (by omega),hp⟩) _
  fun F _ _ _ _ _ _ _ _ _ _ _ _ _ _ htf=>_bG hN1 hm1 htf
 have _eM:(0:ℝ)<(S.card:ℝ):=_kj.mpr (_km hne);have hF0p:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi hN2)
 rw[← Real.log_le_log_iff _eM (by positivity),
  _kd (_kf _).ne' hF0p.ne',log_exp]
 refine (_kc _eM (_kk.mpr _fj)).trans ?_
 have hcm_p:(0:ℝ)<(_e N P:ℝ) :=
  _kj.mpr (_aE hm1 hm1_N.le)
 have hsub_p:(0:ℝ)<((P.m₁ - P.d:ℕ):ℝ):=_kj.mpr (by omega)
 have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1;have _iR : kp ≤ P.q - P.r₁:=by omega
 have _iC : omitA+kept ≤ a^2:=by
  have hfL_a : fL ≤ a:=by omega
  have hfR_a : fR ≤ a:=by omega
  by_cases hbd_a : bd ≤ a
  ·have s1:(fL - bd+(a - bd - fL))*(a - bd - fR)≤(a - bd)*(a - bd - fR) :=
    _kr _ (by omega)
   have s2:(a - bd)*(a - bd - fR)+(a - bd)*(fR - bd)≤(a - bd)*(a - bd):=by
    rw[← mul_add];exact Nat.mul_le_mul_left _ (by omega)
   have s3:(a - bd)*(a - bd) ≤ a^2:=by
    rw[sq];exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
   dsimp only[omitA,kept];linarith only[s1,s2,s3]
  ·have : a - bd=0:=by omega
   simp[omitA,kept,this]
 have _fK : log (((_e N P*(N^(3*(kp+fL+fR)) *
   pL^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept *
   P.m₁^(a^2 - omitA - kept)):ℕ):ℝ)) ≤
   log ((_e N P:ℝ)*(pL:ℝ)^((P.q - P.r₁)*a)*(P.m₁:ℝ)^(a^2)) +
   3*(P.g:ℝ)*L -
   ((kp:ℝ)*(a:ℝ)+(omitA:ℝ))*log (P.m₁:ℝ) -
   (kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
  push_cast
  repeat rw[log_mul (by positivity) (by positivity)]
  simp only[log_pow,cast_mul];rw[cast_sub _iR,Nat.sub_sub,cast_sub _iC];push_cast
  have hkfg:(kp:ℝ)+(fL:ℝ)+(fR:ℝ)≤(P.g:ℝ):=by
   exact_mod_cast (show kp+fL+fR ≤ P.g by dsimp[SmallParams.g,kp,fL,fR];omega)
  have h1:=_kz hkfg hLpos.le
  have h2:(kp:ℝ)*(a:ℝ)*log (P.m₁:ℝ)≤(kp:ℝ)*(a:ℝ)*log (pL:ℝ) :=
   mul_le_mul_of_nonneg_left (log_le_log hm1p (cast_le.mpr (by omega))) (by positivity)
  have h3:(kept:ℝ)*(log (((P.m₁ - P.d:ℕ):ℝ)) - log (P.m₁:ℝ)) ≤
    -((kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)):=by
   have hl : log (((P.m₁ - P.d:ℕ):ℝ)) - log (P.m₁:ℝ) ≤
     -((P.d:ℝ)/(P.m₁:ℝ)):=by
    rw[← log_div hsub_p.ne' hm1p.ne',cast_sub hd_lt.le,
     show ((P.m₁:ℝ)-(P.d:ℝ))/(P.m₁:ℝ)=1-(P.d:ℝ)/(P.m₁:ℝ) by field_simp]
    linarith[_kh (show 0<1-(P.d:ℝ)/(P.m₁:ℝ) by
     rw[sub_pos,div_lt_one hm1p];exact_mod_cast hd_lt)]
   have hm:=_ky hl (_ki (α:=ℝ) kept)
   linarith only[hm,show (kept:ℝ) * -((P.d:ℝ)/(P.m₁:ℝ)) =
    -((kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ)) by ring]
  have hd : log (N:ℝ)=L:=rfl;rw[hd];linarith only[h1,h2,h3]
 have _ep:=_ay P hNpos hL1 _df _c5 hm1 hm1_N _dm _dy _cI hm_hi
  _di _cL (by linarith only[_dq,_ki (α:=ℝ) P.m₁,hNpos])
 dsimp only at _ep
 have hov_q : 1/1000*(N:ℝ)+20*(P.q:ℝ)*L≤1/100*(P.q:ℝ)*(N:ℝ):=by
  have m1:=_kz (Nat.one_le_cast.mpr hq1:(1:ℝ)≤(P.q:ℝ)) hNpos.le;have hLN : 10000*L≤(N:ℝ):=by nlinarith only[_cM,hL1]
  have m2:=_ky hLN (_ki (α:=ℝ) P.q);nlinarith only[m1,m2]
 have _gm:(6*(P.g:ℝ)+10*(P.q:ℝ)*(P.g:ℝ))*L ≤
   1/1000*(P.g:ℝ)*(N:ℝ)*L:=by
  have t1 : 6+10*(P.q:ℝ)≤1/1000*(N:ℝ):=by
   nlinarith only[_ef,_cM,hL1]
  have m:=_ky t1 (_kB (_ki (α:=ℝ) P.g) hLpos.le)
  linarith only[m,
   show (P.g:ℝ)*L*(6+10*(P.q:ℝ)) =
    (6*(P.g:ℝ)+10*(P.q:ℝ)*(P.g:ℝ))*L by ring,
   show (P.g:ℝ)*L*(1/1000*(N:ℝ))=1/1000*(P.g:ℝ)*(N:ℝ)*L by ring]
 set SavG:=((P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ))*(a:ℝ)*log (P.m₁:ℝ) +
  (omitA:ℝ)*log (P.m₁:ℝ)
 have _e9 : 0≤SavG:=by
  have : 0 ≤ log (P.m₁:ℝ):=by linarith only[_cG,hLpos]
  dsimp only[SavG];positivity
 have _hv:(P.r₂p:ℝ)/5≤(kp:ℝ):=by
  have:(P.r₂p:ℝ)≤5*(kp:ℝ):=by exact_mod_cast (show P.r₂p≤5*kp by omega)
  linarith only[this]
 have _hE:(P.wL:ℝ)/4+(P.w₂:ℝ)/4≤(fL:ℝ):=by
  have h1:(P.wL:ℝ)≤3*(fL:ℝ):=by exact_mod_cast (show P.wL≤3*fL by omega)
  have h2:(P.w₂:ℝ)≤(fL:ℝ):=by exact_mod_cast (show P.w₂ ≤ fL by omega)
  linarith only[h1,h2]
 have _gE:(P.wR:ℝ)/3≤(fR:ℝ):=by
  have:(P.wR:ℝ)≤3*(fR:ℝ):=by exact_mod_cast (show P.wR≤3*fR by omega)
  linarith only[this]
 have _in : 1/5*(P.g:ℝ)≤(P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ)+(fL:ℝ)+(fR:ℝ):=by
  dsimp only[SmallParams.g];push_cast
  linarith only[_hv,_hE,_gE,_ki (α:=ℝ) P.r₁,
   _ki (α:=ℝ) P.c₁,_ki (α:=ℝ) P.wL,
   _ki (α:=ℝ) P.wR,_ki (α:=ℝ) P.w₂]
 have _de : 0 ≤ log (P.m₁:ℝ):=by linarith only[_cG,hLpos]
 have _cC : 0≤(N:ℝ)*L:=_kB hNpos.le hLpos.le
 have _cK:(bd:ℝ)≤(N:ℝ)/1000:=by
  dsimp only[bd];split_ifs
  ·push_cast;positivity
  ·have:(P.d:ℝ)≤(P.m₁:ℝ):=_kk.mpr hd_lt.le
   push_cast;linarith only[this,_dq,cast_nonneg (α:=ℝ) P.q,_cu]
 have _gz : 1/1000*(P.g:ℝ)*(N:ℝ)*L +
   (if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)) -
   SavG-(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ) ≤
   -((1/80*(P.g:ℝ)+(P.d:ℝ))*(N:ℝ)*L)+1/100*(P.q:ℝ)*(N:ℝ):=by
  have hqN1:(N:ℝ)≤(P.q:ℝ)*(N:ℝ):=by
   simpa using mul_le_mul_of_nonneg_right
    (Nat.one_le_cast.mpr hq1:(1:ℝ)≤(P.q:ℝ)) hNpos.le
  by_cases hfg:(fL:ℝ)≤(N:ℝ)/20∧(fR:ℝ)≤(N:ℝ)/20
  ·
   have habfL : 9/10*(N:ℝ)≤((a - bd - fL:ℕ):ℝ):=by
    have e1 : bd ≤ a:=by
      exact_mod_cast (show (bd:ℝ)≤(a:ℝ) by linarith only[_cK,_cA,hNpos])
    have e2 : fL ≤ a - bd:=by
     exact_mod_cast (show (fL:ℝ)≤((a - bd:ℕ):ℝ) by
      rw[cast_sub e1];linarith only[hfg.1,_cK,_cA,hNpos])
    rw[cast_sub e2,cast_sub e1];linarith only[hfg.1,_cK,_cA]
   have habfR : 9/10*(N:ℝ)≤((a - bd - fR:ℕ):ℝ):=by
    have e1 : bd ≤ a:=by
      exact_mod_cast (show (bd:ℝ)≤(a:ℝ) by linarith only[_cK,_cA,hNpos])
    have e2 : fR ≤ a - bd:=by
     exact_mod_cast (show (fR:ℝ)≤((a - bd:ℕ):ℝ) by
      rw[cast_sub e1];linarith only[hfg.2,_cK,_cA,hNpos])
    rw[cast_sub e2,cast_sub e1];linarith only[hfg.2,_cK,_cA]
   have hkd : 147/100*(P.d:ℝ)*(N:ℝ)*L≤(kept:ℝ)*(P.d:ℝ)/(P.m₁:ℝ):=by
    rw[le_div_iff₀ hm1p]
    have hk : 81/100*(N:ℝ)^2≤(kept:ℝ):=by
     dsimp only[kept];push_cast
     linarith only[mul_le_mul habfL habfR (by positivity) (by positivity),sq_nonneg (N:ℝ)]
    have t1:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi;have m1:=_ky t1 (_kB (_ki (α:=ℝ) P.d) hNpos.le);have m2:=_kz hk (_ki (α:=ℝ) P.d);nlinarith only[m1,m2]
   have _hR:(1/6*(P.g:ℝ)-9/5*(bd:ℝ))*(N:ℝ)*L ≤ SavG:=by
    rcases le_or_gt (1/5*(P.g:ℝ)-2*(bd:ℝ)) 0 with hneg | hpos
    ·have m:=_kz
      (show 1/6*(P.g:ℝ)-9/5*(bd:ℝ)≤0 by
       linarith only[hneg,_ki (α:=ℝ) P.g]) _cC
     linarith only[_e9,m,
      show (1/6*(P.g:ℝ)-9/5*(bd:ℝ))*((N:ℝ)*L) =
       (1/6*(P.g:ℝ)-9/5*(bd:ℝ))*(N:ℝ)*L by ring]
    ·have hab : 9/10*(N:ℝ)≤((a - bd:ℕ):ℝ) :=
      habfR.trans (_kk.mpr (_kt _ _))
     have r1:(fL:ℝ)-(bd:ℝ)≤((fL - bd:ℕ):ℝ):=by
      rcases le_or_gt bd fL with h | h;· rw[cast_sub h]
      ·linarith only[show (fL:ℝ)≤(bd:ℝ) from _kk.mpr h.le,
        _ki (α:=ℝ) (fL - bd)]
     have r2:(fR:ℝ)-(bd:ℝ)≤((fR - bd:ℕ):ℝ):=by
      rcases le_or_gt bd fR with h | h;· rw[cast_sub h]
      ·linarith only[show (fR:ℝ)≤(bd:ℝ) from _kk.mpr h.le,
        _ki (α:=ℝ) (fR - bd)]
     have ho:((fL:ℝ)+(fR:ℝ)-2*(bd:ℝ))*(9/10*(N:ℝ))≤(omitA:ℝ):=by
      dsimp only[omitA];push_cast
      linarith only[_ky habfR (_ki (α:=ℝ) (fL - bd)),
       _ky hab (_ki (α:=ℝ) (fR - bd)),
       _kz (_kI r1 r2)
        (show 0≤9/10*(N:ℝ) by positivity)]
     have htot:(1/5*(P.g:ℝ)-2*(bd:ℝ))*(9/10*(N:ℝ)) ≤
       ((P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ))*(a:ℝ)+(omitA:ℝ):=by
      linarith only[ho,_kz _in
       (show 0≤9/10*(N:ℝ) by positivity),
       _ky (show 9/10*(N:ℝ)≤(a:ℝ) by
        linarith only[_cA,hNpos])
        (show 0≤(P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ) by positivity)]
     have m3:=mul_le_mul htot _cG (by positivity)
      (by linarith only[htot,mul_pos hpos (show 0<9/10*(N:ℝ) by positivity)])
     have m4:=_kz
      (show 1/6*(P.g:ℝ)-9/5*(bd:ℝ) ≤
       171/200*(1/5*(P.g:ℝ)-2*(bd:ℝ)) by
       linarith only[_ki (α:=ℝ) P.g,_ki (α:=ℝ) bd]) _cC
     dsimp only[SavG]
     linarith only[m3,m4,
      show (((P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ))*(a:ℝ)+(omitA:ℝ)) *
       log (P.m₁:ℝ)=((P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ))*(a:ℝ) *
       log (P.m₁:ℝ)+(omitA:ℝ)*log (P.m₁:ℝ) by ring,
      show (1/5*(P.g:ℝ)-2*(bd:ℝ))*(9/10*(N:ℝ))*(95/100*L) =
       171/200*(1/5*(P.g:ℝ)-2*(bd:ℝ))*((N:ℝ)*L) by ring,
      show (1/6*(P.g:ℝ)-9/5*(bd:ℝ))*((N:ℝ)*L) =
       (1/6*(P.g:ℝ)-9/5*(bd:ℝ))*(N:ℝ)*L by ring]
   split_ifs with hd0
   ·have hbd0:(bd:ℝ)=0:=by simp[bd,hd0]
    rw[hd0,cast_zero] at hkd ⊢;rw[hbd0] at _hR
    have h2L : 2*L≤1/100*(P.q:ℝ)*(N:ℝ):=by
     have : 1000*L≤(N:ℝ):=by nlinarith only[_cM,hL1]
     linarith only[this,hqN1,hLpos]
    linarith only[_hR,h2L,show (0:ℝ)≤(kept:ℝ)*0/(P.m₁:ℝ) by positivity,
     show (0:ℝ)≤(P.g:ℝ)*(N:ℝ)*L by positivity]
   ·have hd1:(1:ℝ)≤(P.d:ℝ):=Nat.one_le_cast.mpr (_km hd0)
    have hbd1:(bd:ℝ)=2*(P.d:ℝ)+1:=by dsimp[bd];rw[if_neg hd0];push_cast;ring
    have hdn : 332/100*(P.d:ℝ)*(N:ℝ)≤1/100*(P.d:ℝ)*(N:ℝ)*L:=by
     have m:=_ky hL1
      (_kB (_ki (α:=ℝ) P.d) hNpos.le)
     nlinarith only[m,_kB (_ki (α:=ℝ) P.d) hNpos.le]
    have hqnn : 0≤(P.q:ℝ)*(N:ℝ):=_kB (_ki _) hNpos.le;rcases le_or_gt (P.g:ℝ) (34*(P.d:ℝ)) with hgd | hgd
    ·have mg:=_kz hgd _cC
     have hdnl : 0≤(P.d:ℝ)*(N:ℝ)*L :=
      _kB (_kB (_ki _) hNpos.le) hLpos.le
     linarith only[_e9,hkd,hdn,mg,hqnn,hdnl,
      show 34*(P.d:ℝ)*((N:ℝ)*L)=34*((P.d:ℝ)*(N:ℝ)*L) by ring,
      show (P.g:ℝ)*((N:ℝ)*L)=(P.g:ℝ)*(N:ℝ)*L by ring]
    ·have hg35:(35:ℝ)≤(P.g:ℝ):=by
      have hlt : 34 < P.g:=by
       exact_mod_cast (show (34:ℝ)<(P.g:ℝ) by linarith only[hgd,hd1])
      exact_mod_cast succ_le_of_lt hlt
     have hlin:(1/1000+1/80)*(P.g:ℝ)-46/100*(P.d:ℝ) -
       (1/6*(P.g:ℝ)-9/5*(bd:ℝ))≤0:=by
      rw[hbd1];linarith only[hgd,hg35,hd1]
     have m:=_kz hlin _cC
     linarith only[_hR,hkd,hdn,m,hqnn,
      show ((1/1000+1/80)*(P.g:ℝ)-46/100*(P.d:ℝ) -
       (1/6*(P.g:ℝ)-9/5*(bd:ℝ)))*((N:ℝ)*L) =
       (1/1000+1/80)*(P.g:ℝ)*(N:ℝ)*L -
       46/100*(P.d:ℝ)*(N:ℝ)*L -
       (1/6*(P.g:ℝ)-9/5*(bd:ℝ))*(N:ℝ)*L by ring]
  ·have _:=_fT
   refine _bv _cu hL1 _cA _cL _dq hd_lt
    (by dsimp only[SmallParams.g];omega) _cK _cG hfg ?_
   have h0 : 0≤((P.r₁:ℝ)+(P.c₁:ℝ)+(kp:ℝ))*(a:ℝ)*log (P.m₁:ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (cast_nonneg _)) _de
   dsimp only[SavG,omitA];linarith only[h0]
 have _eN:((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ) +
   ((kp:ℝ)*(a:ℝ)+(omitA:ℝ))*log (P.m₁:ℝ)=SavG:=by dsimp[SavG];ring
 linarith only[_fK,_ep,hov_q,_gm,_gz,_eN]
noncomputable def _n (N:ℕ):Finset (Fin N → Fin N → Fin N):=by
 classical exact (_aC N).filter fun op=>¬ Nil3 op
noncomputable def _V (N:ℕ) (op:Fin N → Fin N → Fin N):Prop :=
 let P:=_j op (_a op);let L:=log (N:ℝ)
 (Dε-1)*N ≤ Dε*_o op ∧
 9/20*(N:ℝ)/L≤(P.m₁:ℝ)∧(P.m₁:ℝ)≤11/20*(N:ℝ)/L ∧
 1≤P.q∧(P.q:ℝ)≤2*L
lemma _by {N:ℕ} (op:Fin N → Fin N → Fin N)
  (hnb:¬ _4 N (_j op (_a op))) :
  _U op∨_U (_z op):=by
 by_cases hpb : _U op;· exact Or.inl hpb
 right
 set A:=_a op;set P:=_j op A;dsimp only[_4] at hnb;push Not at hnb
 rcases hnb with⟨_cI,hm_hi,hq_ne,_fS,_g1,hd_lt⟩
 have hAf : _a (_z op)=A:=_a7 op;have hm1e:(_j (_z op) A).m₁=P.m₁:=by simp[_j,_am,P]
 have hqe:(_j (_z op) A).q=P.q:=by simp[_j,_D,P]
 have hde:(_j (_z op) A).d=P.d:=by simp[_j,_ce,P]
 have hgle:(_j (_z op) A).g≤2*P.g:=_b0 op A;dsimp only[_U];rw[hAf,hm1e,hqe,hde,_am]
 refine⟨_cI,hm_hi,_km hq_ne,by omega,
  le_trans (by have:=_kq Mth hgle;linarith) _g1,hd_lt,?_⟩
 obtain⟨hi,_h'⟩:=_af op;have h14:=_bI hi _h';have hPq:(_C op A).card=P.q:=rfl
 have _e1:¬ (P.q≤14*(_aq op A).card∨P.q≤14*(_ah op A).card ∨
   P.q≤14*(_an op A).card ∨
   (P.q≤14*(_bj op A).card ∧
    ∀ u∈_J op A,((_f op A).filter fun b=>op u b=b).card ≤ P.m₁/Mth) ∨
   (P.q≤14*(_bb op A).card ∧
    ∀ u∈_J op A,((_f op A).filter fun b=>op u b=b).card ≤ P.m₁/Mth) ∨
   (∃ u∈_J op A,P.m₁/Mth<((_f op A).filter fun b=>op u b=b).card)) :=
  fun h=>hpb ⟨_cI,hm_hi,_km hq_ne,
   by linarith only[_fS],by linarith only[_g1],hd_lt,h⟩
 have _f1:∀ u∈_J op A,
   ((_f op A).filter fun b=>op u b=b).card ≤ P.m₁/Mth:=fun u hu=>by
  by_contra h;push Not at h
  exact _e1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u,hu,h⟩)))))
 have h1 : 14*(_aq op A).card < P.q:=by
  by_contra h;push Not at h;exact _e1 (Or.inl h)
 have h2 : 14*(_ah op A).card < P.q:=by
  by_contra h;push Not at h;exact _e1 (Or.inr (Or.inl h))
 have h3 : 14*(_an op A).card < P.q:=by
  by_contra h;push Not at h;exact _e1 (Or.inr (Or.inr (Or.inl h)))
 have h4 : 14*(_bj op A).card < P.q:=by
  by_contra h;push Not at h;exact _e1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,_f1⟩))))
 have h5 : 14*(_bb op A).card < P.q:=by
  by_contra h;push Not at h
  exact _e1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,_f1⟩)))))
 have hgdef : P.g=(_8 op A).card+(_7 op A).card+(_Q op A).card +
   (_R op A).card+(_ak op A).card+(_ae op A).card:=rfl
 have hor : P.q≤14*(_a5 op A).card∨P.q≤14*(_a0 op A).card ∨
   P.q≤14*(_b8 op A).card:=by
  rw[hPq] at h14
  have h14g : P.q ≤ P.g+(_aq op A).card+(_ah op A).card+(_an op A).card +
    (_bj op A).card+(_bb op A).card +
    ((_a5 op A).card+(_a0 op A).card+(_b8 op A).card):=by
   rw[hgdef];linarith only[h14]
  by_contra hnr;push Not at hnr
  linarith only[h14g,_fS,h1,h2,h3,h4,h5,hnr.1,hnr.2.1,hnr.2.2]
 rcases hor with h | h | h
 ·exact Or.inl h
 ·exact Or.inr (Or.inl h)
 ·by_cases hex:∃ u∈_J (_z op) A,
    P.m₁/Mth<((_f op A).filter fun b=>_z op u b=b).card
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hex))))
  ·push Not at hex
   exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hex⟩))))
lemma _b5 {N:ℕ} (hN1 : 1≤N) {op:Fin N → Fin N → Fin N}
  (hnn : op∈_n N) (hm:(Dε-1)*N ≤ Dε*_o op) :
  let A:=_a op;let P:=_j op A
  Assoc op∧_m op A∧¬ Nil3 op∧Dε*(P.m₁+P.q)≤N ∧
  1≤P.m₁∧P.d < P.m₁∧P.r₁ ≤ P.q∧P.c₁ ≤ P.q ∧
  (P.r₂p ≤ P.q - P.r₁∧P.wL+P.w₂ ≤ N - P.m₁ - P.q∧P.wR ≤ N - P.m₁ - P.q) ∧
  (P.m₁ ≤ N∧P.q ≤ N∧P.r₁ ≤ N∧P.c₁ ≤ N∧P.r₂p ≤ N ∧
   P.wL ≤ N∧P.wR ≤ N∧P.w₂ ≤ N∧P.d ≤ N):=by
 classical
 intro A P;rcases _jN.mp hnn with⟨hall,hnnil⟩
 have ha : Assoc op:=(_jN.mp hall).2;have hi : _m op A:=(_af op).1;have hcp : A.card+P.m₁+P.q=N:=_s hi;have hAc : _o op=A.card:=(_af op).2.symm
 have hdm : Dε*(P.m₁+P.q)≤N:=by
  have h1 : Dε*A.card+Dε*(P.m₁+P.q)=Dε*N:=by
   rw[← mul_add,show A.card+(P.m₁+P.q)=N by omega]
  have h2:(Dε-1)*N+N=Dε*N:=by
   have:=Dε_pos';cases h : Dε with | zero=>omega | succ k=>simp[Nat.succ_mul]
  rw[hAc] at hm;omega
 have _gb : A.Nonempty:=_j2.mp (by
  have hD2 : 2≤Dε:=by
   exact_mod_cast (show (2:ℝ)≤(Dε:ℝ) by linarith[thousand_le_Dε])
  have : P.m₁+P.q < N:=by nlinarith only[hdm,hD2,hN1]
  omega)
 have hm1 : 1≤P.m₁:=by
  rcases _gb with⟨x₀,hx₀⟩
  exact _j2.mpr ⟨op x₀ x₀,
   _jR.mpr ⟨(x₀,x₀),_jO.mpr ⟨hx₀,hx₀⟩,rfl⟩⟩
 have hd_lt : P.d < P.m₁:=_aP _gb;have hr1 : P.r₁ ≤ P.q:=card_le_card (_jV _ _)
 have hc1 : P.c₁ ≤ P.q:=(card_le_card (_jV _ _)).trans
  (le_of_eq (congr_arg Finset.card (_D op A)))
 have hr2 : P.r₂p ≤ P.q - P.r₁ :=
  (card_le_card ((_jV _ _).trans fun u hu =>
   _jP.mpr ⟨(_jP.mp hu).1,
    fun h=>(_jP.mp hu).2 (_jS _ h)⟩)).trans
  (le_of_eq (card_sdiff_of_subset (_jV _ _)))
 have hwl : P.wL+P.w₂ ≤ N - P.m₁ - P.q:=by
  have : A.card=N - P.m₁ - P.q:=by omega
  rw[← this];dsimp only[P,_j]
  have hd : Disjoint (_R op A) (_ae op A):=_ka.mpr fun u h1 h2 =>
   (_jP.mp (_jV _ _ h2)).2 h1
  rw[← card_union_of_disjoint hd]
  exact card_le_card (union_subset (_jV _ _)
   ((_jV _ _).trans _jQ))
 have hwr : P.wR ≤ N - P.m₁ - P.q:=by
  have : A.card=N - P.m₁ - P.q:=by omega
  rw[← this];exact card_le_card (filter_subset _ _)
 exact⟨ha,hi,hnnil,hdm,hm1,hd_lt,hr1,hc1,⟨hr2,hwl,hwr⟩,
  by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
open scoped Classical in
theorem _aS:∀ᶠ N:ℕ in atTop,
  (((_n N).filter fun op=>¬ _V N op).card:ℝ) ≤
   exp (-(5/4)*(N:ℝ)*log (N:ℝ))*(F0 N:ℝ) ∧
  (((_n N).filter fun op=>_V N op).card:ℝ) ≤
   exp (-(N:ℝ))*(F0 N:ℝ):=by
 filter_upwards[_aW,_at,_aZ,
  tendsto_log_nat.eventually_gt_atTop (100000*(Mth:ℝ)),
  tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/40000)),
  (_X 4).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))]
  with N hlarge hF0_ge _eD hL _c5 hL4
 classical
 dsimp only at hlarge hF0_ge _eD hL _c5 hL4 ⊢
 set L:=log (N:ℝ);have hM1:(1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr _aL;have hL1 : 100000≤L:=by nlinarith only[hL,hM1]
 have hLpos : 0 < L:=by linarith only[hL1]
 have hNpos:(0:ℝ)<(N:ℝ):=by
  rcases _kp N with rfl | h
  ·simp[L] at hL1;linarith
  ·exact _kj.mpr h
 have _df : L^4≤(N:ℝ):=by linarith[(_kG hNpos).mp hL4]
 have _cM : 10000*L^2≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^2:=by nlinarith only[hL1]
  linarith only[_kz t1 (_kM L),_df,
   show L^2*L^2=L^4 by ring]
 have _cu:(100000:ℝ)≤(N:ℝ):=by nlinarith only[_cM,hL1]
 have hN100 : 100≤N:=by
  exact_mod_cast (show (100:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hN1 : 1≤N:=by omega
 have hN2 : 2≤N:=by omega
 have hF0p:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi hN2);set Ssm:=(_n N).filter fun op=>(Dε-1)*N ≤ Dε*_o op
 have _cF:∀ op∈Ssm,let A:=_a op;let P:=_j op A
   Assoc op∧_m op A∧¬ Nil3 op∧Dε*(P.m₁+P.q)≤N ∧
   1≤P.m₁∧P.d < P.m₁∧P.r₁ ≤ P.q∧P.c₁ ≤ P.q ∧
   (P.r₂p ≤ P.q - P.r₁∧P.wL+P.w₂ ≤ N - P.m₁ - P.q∧P.wR ≤ N - P.m₁ - P.q) ∧
   (P.m₁ ≤ N∧P.q ≤ N∧P.r₁ ≤ N∧P.c₁ ≤ N∧P.r₂p ≤ N ∧
    P.wL ≤ N∧P.wR ≤ N∧P.w₂ ≤ N∧P.d ≤ N):=fun op hop =>
  _b5 hN1 (_jN.mp hop).1 (_jN.mp hop).2
 have _da:∀ op∈Ssm,¬ _4 N (_j op (_a op)) →
   _U op∨_U (_z op):=fun op _ hnb=>_by op hnb
 have _en:∀ op∈Ssm,_z op∈Ssm:=fun op hop=>by
  rcases _jN.mp hop with⟨hnn,hm⟩
  rcases _jN.mp hnn with⟨hall,hnnil⟩
  have ha : Assoc op:=(_jN.mp hall).2
  refine _jN.mpr ⟨_jN.mpr
   ⟨_jN.mpr ⟨_jW _,_ck ha⟩,fun⟨_,z,hz⟩ =>
    hnnil ⟨ha,z,fun a b c=>by rw[ha];exact hz c b a⟩⟩,
   by rwa [_aX]⟩
 have _eV:∀ (T:Finset (Fin N → Fin N → Fin N)) (B:ℝ),T⊆Ssm→0≤B →
   (∀ P : SmallParams,((T.filter fun op=>_j op (_a op)=P).card:ℝ)≤B) →
   (T.card:ℝ)≤((N+1:ℝ)^9)*B:=fun T B hTS hB _iA=>by
  have h1 : T.card = ∑ P∈T.image (fun op=>_j op (_a op)),
    (T.filter fun op=>_j op (_a op)=P).card :=
   card_eq_sum_card_image _ T
  have h2:(T.image fun op=>_j op (_a op)).card≤(N+1)^9 :=
   _aw T _ fun op hop=>(_cF op (hTS hop)).2.2.2.2.2.2.2.2.2
  rw[h1,Nat.cast_sum];refine (_j1 fun P _=>_iA P).trans ?_
  rw[sum_const,nsmul_eq_mul];exact _kz (by exact_mod_cast h2) hB
 let Tbase:=Ssm.filter fun op =>
  _4 N (_j op (_a op))∧¬ _V N op
 have _jt:(Tbase.card:ℝ) ≤
   ((N+1:ℝ)^9)*(exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ)):=by
  refine _eV Tbase _ (filter_subset _ _) (by positivity) fun P=>?_
  set TP:=Tbase.filter fun op=>_j op (_a op)=P;by_cases hne : TP.card=0;· rw[hne,cast_zero];positivity
  obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);rcases _jN.mp hop_w with⟨hTb,hp_w⟩
  rcases _jN.mp hTb with⟨hSw,hbw,hncw⟩
  have sp:=_cF op_w hSw;dsimp only at sp;rw[hp_w] at sp hbw
  have _fV:∀ c:ℝ,c ≤ -(3/2) →
    exp (c*(N:ℝ)*L)*(F0 N:ℝ) ≤
     exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ):=fun c hc =>
   _kz (_kg.mpr
    (by nlinarith only[hc,_kB hNpos.le hLpos.le])) hF0p.le
  rcases lt_or_ge (P.m₁:ℝ) ((N:ℝ)/L^2) with hvs | _e3
  ·have hF0_2:(N:ℝ)^2*(L - log (2*L)-2) ≤ log (F0 N:ℝ):=by
    have h1 : L - log (2*L)-2 ≤
      L - log (2*L)-1-4*log (2*L)/L:=by
     linarith only[_c5,show 4*log (2*L)/L=4*(log (2*L)/L) by ring]
    exact (_ky h1 (_kM (N:ℝ))).trans hF0_ge
   refine (_bz hN100 (by linarith only[hL1]) hF0_2 P sp.2.2.2.2.1
    hvs sp.2.2.2.1 TP
    fun op h=>by
     rcases _jN.mp h with⟨ht,hp⟩
     exact⟨(_cF op (_jN.mp ht).1).2.1,hp⟩).trans
    (_fV (-2) (by norm_num))
  by_cases hpk120 : 9/20*(N:ℝ)/L≤(P.m₁:ℝ) ∧
    (P.m₁:ℝ)≤11/20*(N:ℝ)/L∧(P.q:ℝ)≤120*L
  ·rcases hpk120 with⟨_cI,hm_hi,_ef⟩
   rcases _kp P.q with hq0 | hq1
   ·exact _a2 hL1 _df _c5 P sp.2.2.2.1 _cI hm_hi hq0 TP
     fun op h=>by
     rcases _jN.mp h with⟨ht,hp⟩
     have s:=_cF op (_jN.mp ht).1
     exact⟨s.1,s.2.1,hp,s.2.2.1⟩
   ·have _fD : 2*L<(P.q:ℝ):=by
     by_contra hle;push Not at hle
     exact hncw ⟨(_jN.mp hSw).2,
      by simpa only[hp_w] using _cI,by simpa only[hp_w] using hm_hi,
      by simpa only[hp_w] using succ_le_of_lt hq1,by simpa only[hp_w] using hle⟩
    have _gA : P.q≤168*P.g∨P.m₁<2*Mth*P.g∨P.q≤56*P.d:=by
     rcases hbw with h | h | h | h | h | h
     ·exfalso;linarith only[h,_cI]
     ·exfalso;linarith only[h,hm_hi]
     ·omega
     ·exact Or.inl h
     ·exact Or.inr (Or.inl h)
     ·exact Or.inr (Or.inr h)
    have _fR : 112/100*(P.q:ℝ)+2*L ≤
      (1/80*(P.g:ℝ)+(P.d:ℝ))*L:=by
     rcases _gA with h | h | h
     ·have hr:(P.q:ℝ)≤168*(P.g:ℝ):=by exact_mod_cast h
      have hg1k:(1000:ℝ)≤(P.g:ℝ):=by linarith only[hr,_fD,hL1]
      have m1:=_ky hL1 (_ki (α:=ℝ) P.g);have m2:=_kz hg1k hLpos.le;linarith only[hr,m1,m2,_kB (_ki (α:=ℝ) P.d) hLpos.le]
     ·have hr:(P.m₁:ℝ)≤2*(Mth:ℝ)*(P.g:ℝ):=by exact_mod_cast h.le
      have h0:=(_kE hLpos).mp _cI;have hm:=_kz hr hLpos.le
      have hML : 2*(Mth:ℝ)*L≤1/30000*(N:ℝ):=by
       have t : 60000*(Mth:ℝ)≤L^3 :=
        (show 60000*(Mth:ℝ)≤L by linarith only[hL,hM1]).trans
         (by nlinarith only[hL1,_kM L])
       linarith only[_kz t hLpos.le,_df,
        show L^3*L=L^4 by ring]
      have hg12k:(12000:ℝ)≤(P.g:ℝ):=by
       have hm2:=_kz hML (_ki (α:=ℝ) P.g);by_contra hlt;push Not at hlt
       nlinarith only[h0,hm,hm2,hlt,hNpos]
      linarith only[_kz hg12k hLpos.le,_ef,
       _kB (_ki (α:=ℝ) P.d) hLpos.le]
     ·have hr:(P.q:ℝ)≤56*(P.d:ℝ):=by exact_mod_cast h
      have hd200:(200:ℝ)≤(P.d:ℝ):=by linarith only[hr,_fD,hL1]
      linarith only[_kz hd200 hLpos.le,_ef,
       _kB (_ki (α:=ℝ) P.g) hLpos.le]
    refine (_aj hL.le _df _c5 P sp.2.2.2.1 _cI hm_hi hq1 _ef
     (by
       by_contra h;push Not at h
       have g0 : P.g=0:=by omega
       have d0 : P.d=0:=by omega
       simp[g0,d0] at _fR;linarith only[_fR,_fD,hLpos]) TP fun op h=>by
      rcases _jN.mp h with⟨ht,hp⟩
      have s:=_cF op (_jN.mp ht).1
      exact⟨s.1,s.2.1,hp⟩).trans ?_
    refine _kz (_kg.mpr ?_) hF0p.le
    have m:=_kz _fR hNpos.le;nlinarith only[m,_kB hNpos.le hLpos.le]
  ·
   have hn:=_bs hN1 P TP _a (fun op h=>by
    rcases _jN.mp h with⟨ht,hp⟩
    have s:=_cF op (_jN.mp ht).1;have hcp:=_s s.2.1
    have : P.m₁+P.q < N:=by
     have : 2≤Dε:=by
      exact_mod_cast (show (2:ℝ)≤(Dε:ℝ) by linarith[thousand_le_Dε])
     nlinarith[sp.2.2.2.1]
    have e1:(_f op (_a op)).card=P.m₁:=congr_arg SmallParams.m₁ hp;have e2:(_C op (_a op)).card=P.q:=congr_arg SmallParams.q hp
    exact⟨s.1,s.2.1,_j2.mp (by omega),hp⟩) _
    fun F _ _ _ _ _ _ _ _ _ _ _ hcf=>_cd hN1 sp.2.2.2.2.1 hcf
   have hlog:=_bP hL.le _df _eD P sp.2.2.2.2.1 _e3 sp.2.2.2.1
    sp.2.2.2.2.2.1 sp.2.2.2.2.2.2.1 sp.2.2.2.2.2.2.2.1 sp.2.2.2.2.2.2.2.2.1 hbw hpk120
   exact ((cast_le.mpr hn).trans hlog).trans (_fV (-3) (by norm_num))
 let Tbr_hi:=Ssm.filter fun op =>
  _U op∧2*L<((_j op (_a op)).q:ℝ)
 have hTbr_hi:(Tbr_hi.card:ℝ) ≤
   ((N+1:ℝ)^9)*(exp (-2*(N:ℝ)*L)*(F0 N:ℝ)):=by
  refine _eV Tbr_hi _ (filter_subset _ _) (by positivity) fun P=>?_
  set TP:=Tbr_hi.filter fun op=>_j op (_a op)=P;by_cases hne : TP.card=0;· rw[hne,cast_zero];positivity
  obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);rcases _jN.mp hop_w with⟨hTb,hp_w⟩
  rcases _jN.mp hTb with⟨hSw,_,hq2⟩
  rw[hp_w] at hq2;have hdm:=(_cF op_w hSw).2.2.2.1;rw[hp_w] at hdm
  refine (_ax hL.le _df _c5 P hdm TP fun op h=>by
   rcases _jN.mp h with⟨ht,hp⟩
   rcases _jN.mp ht with⟨hs,hpb,_⟩
   exact⟨(_cF op hs).1,(_cF op hs).2.1,hp,hpb⟩).trans ?_
  refine _kz (_kg.mpr ?_) hF0p.le
  have m:=_kz hq2.le hNpos.le
  linarith only[m,_kB hNpos.le hLpos.le,
   show 2*L*(N:ℝ)=2*((N:ℝ)*L) by ring]
 have _ei:(4:ℝ)*((N+1:ℝ)^9) ≤ exp (1/100*(N:ℝ)):=by
  rw[← Real.log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),
   _ke]
  have hl4 : log 4≤2:=by
   rw[show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,log_pow];push_cast
   linarith[Real.log_two_lt_d9]
  have hlN1 : log ((N:ℝ)+1)≤2*L:=by
   refine (log_le_log (by positivity) (show (N:ℝ)+1≤2*(N:ℝ) by
    linarith only[_cu])).trans ?_
   rw[log_mul (by norm_num) hNpos.ne']
   have hd : log (N:ℝ)=L:=rfl;linarith only[hd,Real.log_two_lt_d9,hL1]
  push_cast;nlinarith only[hl4,hlN1,_cM,hL1]
 constructor
 ·
  let Slg:=(_aC N).filter fun op=>Dε*_o op<(Dε-1)*N
  have hcov1:((_n N).filter fun op=>¬ _V N op) ⊆
    Slg∪Tbase∪Tbr_hi∪Tbr_hi.image _z:=fun op hop=>by
   rcases _jN.mp hop with⟨hnn,hnc⟩
   by_cases hsm:(Dε-1)*N ≤ Dε*_o op
   ·have hS : op∈Ssm:=_jN.mpr ⟨hnn,hsm⟩
    by_cases hb : _4 N (_j op (_a op))
    ·exact _jS _ (_jS _
      (_jT _ (_jN.mpr ⟨hS,hb,hnc⟩)))
    ·have hq2 : 2*L<((_j op (_a op)).q:ℝ):=by
      dsimp only[_4] at hb;push Not at hb
      by_contra hle;push Not at hle
      exact hnc ⟨hsm,hb.1,hb.2.1,_km hb.2.2.1,hle⟩
     rcases _da op hS hb with hpb | hpbf
     ·exact _jS _ (_jT _
       (_jN.mpr ⟨hS,hpb,hq2⟩))
     ·refine _jT _ (_jR.mpr ⟨_z op,
       _jN.mpr ⟨_en op hS,hpbf,?_⟩,_9 op⟩)
      rwa [_a7,show (_j (_z op) (_a op)).q =
       (_j op (_a op)).q by simp[_j,_D]]
   ·exact _jS _ (_jS _ (_jS _
     (_jN.mpr ⟨(_jN.mp hnn).1,Nat.lt_of_not_ge hsm⟩)))
  have _fj:((_n N).filter fun op=>¬ _V N op).card ≤
    Slg.card+Tbase.card+Tbr_hi.card+Tbr_hi.card:=by
   have c:=card_le_card hcov1;have u1:=_jU (Slg∪Tbase∪Tbr_hi) (Tbr_hi.image _z);have u2:=_jU (Slg∪Tbase) Tbr_hi;have u3:=_jU Slg Tbase;have ui:=_jZ (s:=Tbr_hi) (f:=_z);omega
  have hlg':(Slg.card:ℝ) ≤ exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ):=by
   have h0:=hlarge;rw[filter_congr_decidable] at h0
   exact h0.trans (_kz (_kg.mpr
    (by nlinarith only[_kB hNpos.le hLpos.le])) hF0p.le)
  have hbr':(Tbr_hi.card:ℝ) ≤
    ((N+1:ℝ)^9)*(exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ)) :=
   hTbr_hi.trans (_ky (_kz (_kg.mpr
    (by nlinarith only[mul_nonneg hNpos.le hLpos.le])) hF0p.le) (by positivity))
  have h1p:(1:ℝ)≤(N+1:ℝ)^9:=one_le_pow₀ (by linarith only[hNpos])
  have hsum1:(((_n N).filter fun op=>¬ _V N op).card:ℝ) ≤
    (4*((N+1:ℝ)^9))*(exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ)):=by
   refine (cast_le.mpr _fj).trans ?_;push_cast
   have hlg2:(Slg.card:ℝ) ≤
     (N+1:ℝ)^9*(exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ)) :=
    hlg'.trans (le_mul_of_one_le_left (by positivity) h1p)
   linarith only[hlg2,_jt,hbr',
    show 4*(N+1:ℝ)^9*(exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ)) =
     4*((N+1:ℝ)^9*(exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ))) by ring]
  rw[filter_congr_decidable]
  calc
   _ ≤ exp (1/100*(N:ℝ)) *
     (exp (-(3/2)*(N:ℝ)*L)*(F0 N:ℝ)) :=
     hsum1.trans (mul_le_mul_of_nonneg_right _ei (by positivity))
   _=exp (1/100*(N:ℝ)-3/2*(N:ℝ)*L)*(F0 N:ℝ):=by
     rw[← mul_assoc,← exp_add];ring_nf
   _ ≤ exp (-(5/4)*(N:ℝ)*L)*(F0 N:ℝ) :=
     _kz (_kg.mpr
      (by nlinarith only[_ky hL1 hNpos.le])) hF0p.le
 ·
  let Scrit:=(_n N).filter fun op=>_V N op;let Cbase:=Scrit.filter fun op=>_4 N (_j op (_a op));let Cbr:=Ssm.filter fun op=>_U op
  have hcov2 : Scrit⊆Cbase∪Cbr∪Cbr.image _z:=fun op hop=>by
   have hS : op∈Ssm:=_jN.mpr
    ⟨(_jN.mp hop).1,(_jN.mp hop).2.1⟩
   by_cases hb : _4 N (_j op (_a op))
   ·exact _jS _ (_jS _ (_jN.mpr ⟨hop,hb⟩))
   ·rcases _da op hS hb with hpb | hpbf
    ·exact _jS _ (_jT _ (_jN.mpr ⟨hS,hpb⟩))
    ·exact _jT _ (_jR.mpr
      ⟨_z op,_jN.mpr ⟨_en op hS,hpbf⟩,_9 op⟩)
  have _jA:(Cbase.card:ℝ) ≤
    ((N+1:ℝ)^9)*(exp (-(21/20)*(N:ℝ))*(F0 N:ℝ)):=by
   refine _eV Cbase _ (fun op h=>_jN.mpr
    ⟨(_jN.mp (_jN.mp h).1).1,
     (mem_filter.mp (mem_filter.mp h).1).2.1⟩) (by positivity) fun P=>?_
   set TP:=Cbase.filter fun op=>_j op (_a op)=P;by_cases hne : TP.card=0;· rw[hne,cast_zero];positivity
   obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);rcases _jN.mp hop_w with⟨hCb,hp_w⟩
   rcases _jN.mp hCb with⟨hCr,hbw⟩
   rcases _jN.mp hCr with⟨hnn,hsm_w,_cI,hm_hi,hq1,hq2⟩
   rw[hp_w] at hbw _cI hm_hi hq1 hq2;have hdm:=(_cF op_w (mem_filter.mpr ⟨hnn,hsm_w⟩)).2.2.2.1;rw[hp_w] at hdm
   have hgd1 : 1≤P.g∨1≤P.d:=by
    rcases hbw with h | h | h | h | h | h
    ·exfalso;linarith only[h,_cI]
    ·exfalso;linarith only[h,hm_hi]
    ·omega
    ·left;omega
    ·left;by_contra hg0;push Not at hg0
     have : P.g=0:=by omega
     rw[this,mul_zero] at h;exact Nat.not_lt_zero _ h
    ·right;omega
   refine (_aj hL.le _df _c5 P hdm _cI hm_hi hq1
    (by linarith only[hq2,hLpos]) hgd1 TP fun op h=>by
     rcases _jN.mp h with⟨hc,hp⟩
     have s:=_cF op (_jN.mpr
      ⟨(_jN.mp (_jN.mp hc).1).1,
       (_jN.mp (_jN.mp hc).1).2.1⟩)
     exact⟨s.1,s.2.1,hp⟩).trans ?_
   refine _kz (_kg.mpr ?_) hF0p.le
   have _iY:(1/80:ℝ)≤1/80*(P.g:ℝ)+(P.d:ℝ):=by
    rcases hgd1 with h | h
    ·linarith only[(Nat.one_le_cast.mpr h:(1:ℝ)≤(P.g:ℝ)),
      _ki (α:=ℝ) P.d]
    ·linarith only[(Nat.one_le_cast.mpr h:(1:ℝ)≤(P.d:ℝ)),
      _ki (α:=ℝ) P.g]
   have hq_gd:(P.q:ℝ)≤168*(P.g:ℝ)+56*(P.d:ℝ):=by
    rcases hbw with h | h | h | h | h | h
    ·exfalso;linarith only[h,_cI]
    ·exfalso;linarith only[h,hm_hi]
    ·omega
    ·have:(P.q:ℝ)≤168*(P.g:ℝ):=by exact_mod_cast h
     linarith only[this,_ki (α:=ℝ) P.d]
    ·have hr:(P.m₁:ℝ)≤2*(Mth:ℝ)*(P.g:ℝ):=by exact_mod_cast h.le
     have h0:=(_kE hLpos).mp _cI;have hm:=_kz hr hLpos.le
     have hML : 2*(Mth:ℝ)*L^2≤1/1000*(N:ℝ):=by
      have t : 2000*(Mth:ℝ)≤L^2:=by nlinarith only[hL,hM1]
      linarith only[_kz t (_kM L),_df,
       show L^2*L^2=L^4 by ring]
     have hgL : L≤(P.g:ℝ):=by
      by_contra hlt;push Not at hlt
      have t:=mul_le_mul_of_nonneg_left hlt.le (show 0≤2*(Mth:ℝ)*L by positivity)
      nlinarith only[h0,hm,hML,t,hL1,hNpos]
     linarith only[hq2,hgL,hLpos,_ki (α:=ℝ) P.d]
    ·have:(P.q:ℝ)≤56*(P.d:ℝ):=by exact_mod_cast h
     linarith only[this,_ki (α:=ℝ) P.g]
   have hgd_q : 112/100*(P.q:ℝ)+21/20≤(1/80*(P.g:ℝ)+(P.d:ℝ))*L:=by
    have mg:=_kz hL1 (_ki (α:=ℝ) P.g);have md:=_kz hL1 (_ki (α:=ℝ) P.d);have ml:=_ky _iY hLpos.le;linarith only[hq_gd,mg,md,ml,hL1]
   have m:=_kz hgd_q hNpos.le;have hd : log (N:ℝ)=L:=rfl
   rw[hd];linarith only[m,
    show (112/100*(P.q:ℝ)+21/20)*(N:ℝ) =
     112/100*(P.q:ℝ)*(N:ℝ)+21/20*(N:ℝ) by ring,
    show (1/80*(P.g:ℝ)+(P.d:ℝ))*L*(N:ℝ) =
     (1/80*(P.g:ℝ)+(P.d:ℝ))*(N:ℝ)*L by ring]
  have hCbr:(Cbr.card:ℝ) ≤
    ((N+1:ℝ)^9)*(exp (-(21/20)*(N:ℝ))*(F0 N:ℝ)):=by
   refine _eV Cbr _ (filter_subset _ _) (by positivity) fun P=>?_
   set TP:=Cbr.filter fun op=>_j op (_a op)=P;by_cases hne : TP.card=0;· rw[hne,cast_zero];positivity
   obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);rcases _jN.mp hop_w with⟨hCb,hp_w⟩
   rcases _jN.mp hCb with⟨hSw,hpb⟩
   have hq1:(1:ℝ)≤(P.q:ℝ):=Nat.one_le_cast.mpr (by rw[← hp_w];exact hpb.2.2.1)
   have hdm:=(_cF op_w hSw).2.2.2.1;rw[hp_w] at hdm
   refine (_ax hL.le _df _c5 P hdm TP fun op h=>by
    rcases _jN.mp h with⟨hc,hp⟩
    rcases _jN.mp hc with⟨hs,hb⟩
    exact⟨(_cF op hs).1,(_cF op hs).2.1,hp,hb⟩).trans ?_
   exact _kz (_kg.mpr
    (by nlinarith only[_kz hq1 hNpos.le])) hF0p.le
  have _fj : Scrit.card ≤ Cbase.card+Cbr.card+Cbr.card:=by
   have c:=card_le_card hcov2;have u1:=_jU (Cbase∪Cbr) (Cbr.image _z);have u2:=_jU Cbase Cbr;have ui:=_jZ (s:=Cbr) (f:=_z);omega
  have hsum2:(Scrit.card:ℝ) ≤
    (4*((N+1:ℝ)^9))*(exp (-(21/20)*(N:ℝ))*(F0 N:ℝ)):=by
   refine (cast_le.mpr _fj).trans ?_;push_cast
   linarith only[_jA,hCbr,
    show 0≤((N+1:ℝ)^9)*(exp (-(21/20)*(N:ℝ))*(F0 N:ℝ)) by positivity]
  rw[filter_congr_decidable]
  calc
   (Scrit.card:ℝ)
    ≤ exp (1/100*(N:ℝ))*(exp (-(21/20)*(N:ℝ))*(F0 N:ℝ)) :=
     hsum2.trans (mul_le_mul_of_nonneg_right _ei (by positivity))
   _=exp (-(104/100)*(N:ℝ))*(F0 N:ℝ):=by
     rw[← mul_assoc,← exp_add];congr 2;ring
   _ ≤ exp (-(N:ℝ))*(F0 N:ℝ) :=
     _kz (_kg.mpr (by linarith only[hNpos])) hF0p.le
noncomputable def _a1 (n:ℕ):ℕ:=Nat.card {m:Fin n → Fin n → Fin n // Nil3 m}
lemma _bO {n:ℕ} (hn : 2 ≤ n) : F0 n ≤ _a1 n:=by
 classical
 have h1:∃ m∈Ico 1 n,F0 n=m^((n - m)^2):=by
  have hne:(Ico 1 n).Nonempty:=⟨1,mem_Ico.mpr ⟨le_rfl,hn⟩⟩;obtain⟨m,hm,hsup⟩:=exists_mem_eq_sup' hne (fun m=>m^((n - m)^2))
  refine⟨m,hm,?_⟩
  unfold F0;rw[← sup'_eq_sup hne];exact hsup
 rcases h1 with⟨m,hm,hF0⟩
 rcases mem_Ico.mp hm with⟨hm1,hmn⟩
 have _gr : 0 < n:=by omega
 let A:Finset (Fin n):=univ.filter fun x=>m ≤ x.1
 have hAc : A.card=n - m:=by
  have : A=(Ico m n).attach.image fun k=>⟨k.1,(mem_Ico.mp k.2).2⟩:=by
   ext x;simp only[A,mem_filter,mem_univ,true_and,mem_image,
    mem_attach,Subtype.exists,mem_Ico]
   exact⟨fun h=>⟨x.1,⟨h,x.2⟩,rfl⟩,fun⟨_,⟨h,_⟩,hx⟩=>hx ▸ h⟩
  rw[this,card_image_of_injective _ fun a b h =>
   Subtype.ext (congr_arg Fin.val h),card_attach,Nat.card_Ico]
 let mk:(({x // x∈A}×{x // x∈A}) → Fin m)→(Fin n → Fin n → Fin n):=fun g a b =>
  if h : a∈A∧b∈A then ⟨(g (⟨a,h.1⟩,⟨b,h.2⟩)).1,(g _).2.trans hmn⟩ else ⟨0,_gr⟩
 have hnil:∀ g,Nil3 (mk g):=fun g=>by
  have h3:∀ a b c,mk g (mk g a b) c=⟨0,_gr⟩:=fun a b c=>by
   have _e1 : mk g a b∉A:=by
    dsimp only[mk];split_ifs with h
    ·simp[A]
    ·simp[A];omega
   dsimp only[mk];exact dif_neg fun h=>_e1 h.1
  have h3':∀ a b c,mk g a (mk g b c)=⟨0,_gr⟩:=fun a b c=>by
   have _e1 : mk g b c∉A:=by
    dsimp only[mk];split_ifs with h
    ·simp[A]
    ·simp[A];omega
   dsimp only[mk];exact dif_neg fun h=>_e1 h.2
  exact⟨fun a b c=>(h3 a b c).trans (h3' a b c).symm,⟨0,_gr⟩,h3⟩
 have _gx : Function.Injective mk:=fun g₁ g₂ heq=>by
  funext ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have hc:=congr_arg Fin.val (congr_fun (congr_fun heq a) b);simp only[mk,dif_pos (⟨ha,hb⟩ : a∈A∧b∈A)] at hc;exact Fin.ext hc
 let emb:(({x // x∈A}×{x // x∈A}) → Fin m) ↪ {op:Fin n → Fin n → Fin n // Nil3 op} :=
  ⟨fun g=>⟨mk g,hnil g⟩,fun g₁ g₂ h=>_gx (congr_arg Subtype.val h)⟩
 have hle:=card_le_card_of_injective emb emb.injective
 simpa only[_a1,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
  Fintype.card_fin,Fintype.card_coe,hAc,← sq,← hF0] using hle
noncomputable def _H {n:ℕ} (op:Fin n → Fin n → Fin n):Finset (Perm (Fin n)):=by
 classical exact univ.filter fun σ=>∀ a b,σ (op a b)=op (σ a) (σ b)
lemma _F {n:ℕ} (P:(Fin n → Fin n → Fin n) → Prop)
  (hinv:∀ {m₁ m₂},P m₁ → Iso m₁ m₂ → P m₂) :
  letI:=Classical.decPred P
  classes n P*n.factorial = ∑ op∈univ.filter P,(_H op).card:=by
 classical
 let act : Perm (Fin n) → {m // P m} → {m // P m}:=fun σ m =>
  ⟨fun a b=>σ (m.1 (σ.symm a) (σ.symm b)),
   hinv m.2 ⟨σ,fun a b=>by simp⟩⟩
 let rel : {m // P m} → {m // P m} → Prop:=fun m₁ m₂ =>
  ∃ σ : Perm (Fin n),∀ a b,σ (m₁.1 a b)=m₂.1 (σ a) (σ b)
 have _eY:∀ m₁ m₂,rel m₁ m₂↔∃ σ,act σ m₁=m₂:=fun m₁ m₂=>by
  constructor
  ·rintro⟨σ,h⟩;refine⟨σ,Subtype.ext (funext fun a=>funext fun b=>?_)⟩
   simp only[act,h,Equiv.apply_symm_apply]
  ·rintro⟨σ,rfl⟩;exact⟨σ,fun a b=>by simp[act]⟩
 have heqv : Equivalence rel :=
  ⟨fun m=>⟨1,fun _ _=>rfl⟩,
   fun⟨σ,h⟩=>⟨σ.symm,fun a b=>σ.injective (by simpa using (h (σ.symm a) (σ.symm b)).symm)⟩,
   fun⟨σ,h₁⟩ ⟨τ,h₂⟩=>⟨σ.trans τ,fun a b=>by simp only[Equiv.trans_apply,h₁,h₂]⟩⟩
 let s : Setoid {m // P m}:=⟨rel,heqv⟩
 have hq : classes n P=Fintype.card (Quotient s):=by
  change Nat.card (Quotient s)=Fintype.card (Quotient s)
  exact Nat.card_eq_fintype_card
 have horb:∀ q : Quotient s,
   ∑ m∈univ.filter (fun m : {m // P m}=>Quotient.mk s m=q),
    (_H m.1).card=n.factorial:=fun q=>by
  obtain⟨m₀,rfl⟩:=Quotient.exists_rep q;let O:=univ.filter fun m : {m // P m}=>Quotient.mk s m=Quotient.mk s m₀;let toO : Perm (Fin n) → {m // P m}:=fun σ=>act σ m₀
  have hmaps:∀ σ∈(univ:Finset (Perm (Fin n))),toO σ∈O:=fun σ _ =>
   _jN.mpr
    ⟨_jW _,Quotient.sound (heqv.symm ((_eY m₀ _).mpr ⟨σ,rfl⟩))⟩
  have _f8:∀ m∈O,(univ.filter fun σ : Perm (Fin n)=>toO σ=m).card =
    (_H m.1).card:=fun m hm=>by
   have hrm : rel m₀ m:=Quotient.exact (_jN.mp hm).2.symm;obtain⟨σ₀,hσ₀⟩:=(_eY m₀ m).mp hrm
   refine card_bij (fun σ _=>σ * σ₀⁻¹) (fun σ hσ=>?_)
    (fun _ _ _ _ h=>mul_right_cancel h) (fun τ hτ=>?_)
   ·have he : act σ m₀=m:=(_jN.mp hσ).2
    unfold _H;rw[filter_congr_decidable]
    refine _jN.mpr ⟨_jW _,fun a b=>?_⟩
    have _fl:=congr_fun (congr_fun (congr_arg Subtype.val he)
     (σ (σ₀.symm a))) (σ (σ₀.symm b))
    have h0:=congr_fun (congr_fun (congr_arg Subtype.val hσ₀) a) b;dsimp only[act,Perm.mul_apply,Perm.inv_def] at _fl h0 ⊢;simp only[Equiv.symm_apply_apply] at _fl;rw[← h0,Equiv.symm_apply_apply];exact _fl
   ·unfold _H at hτ;rw[filter_congr_decidable] at hτ
    have hta:=(_jN.mp hτ).2
    refine⟨τ * σ₀,_jN.mpr ⟨_jW _,?_⟩,by group⟩
    refine Subtype.ext (funext fun a=>funext fun b=>?_)
    have h0:=congr_fun (congr_fun (congr_arg Subtype.val hσ₀) (τ.symm a)) (τ.symm b);dsimp only[toO,act,Perm.mul_apply] at h0 ⊢;have h1:=hta (τ.symm a) (τ.symm b);simp only[Equiv.apply_symm_apply] at h1;have es:∀ x,(τ * σ₀).symm x = σ₀.symm (τ.symm x):=fun x=>rfl;rw[es a,es b,h0,h1]
  have hsum:=Finset.card_eq_sum_card_fiberwise hmaps;rw[card_univ,Fintype.card_perm,Fintype.card_fin] at hsum;rw[hsum];exact sum_congr rfl fun m hm=>(_f8 m hm).symm
 rw[hq]
 have hpart : ∑ m : {m // P m},(_H m.1).card =
   ∑ q : Quotient s,∑ m∈univ.filter (fun m=>Quotient.mk s m=q),
    (_H m.1).card :=
  (sum_fiberwise_of_maps_to (fun _ _=>_jW _) _).symm
 have _gh : ∑ m : {m // P m},(_H m.1).card =
   ∑ op∈univ.filter P,(_H op).card :=
  sum_bij (fun m _=>m.1) (fun m _=>_jN.mpr ⟨_jW _,m.2⟩)
   (fun _ _ _ _ h=>Subtype.ext h)
   (fun op h=>⟨⟨op,(_jN.mp h).2⟩,_jW _,rfl⟩)
   (fun _ _=>rfl)
 rw[← _gh,hpart,sum_congr rfl fun q _=>horb q,sum_const,
  card_univ,smul_eq_mul]
lemma _ad {n:ℕ} (hn : 2 ≤ n) :
  F0 n ≤ classes n Nil3*n.factorial:=by
 classical
 have hinv:∀ {m₁ m₂:Fin n → Fin n → Fin n},Nil3 m₁ → Iso m₁ m₂ → Nil3 m₂:=by
  rintro m₁ m₂ ⟨ha,z,hz⟩ ⟨σ,hσ⟩
  refine⟨fun a b c=>?_,σ z,fun a b c=>?_⟩
  ·obtain⟨a,rfl⟩:=σ.surjective a;obtain⟨b,rfl⟩:=σ.surjective b
   obtain⟨c,rfl⟩:=σ.surjective c;rw[← hσ,← hσ,ha,hσ,hσ]
  ·obtain⟨a,rfl⟩:=σ.surjective a;obtain⟨b,rfl⟩:=σ.surjective b
   obtain⟨c,rfl⟩:=σ.surjective c;rw[← hσ,← hσ,hz]
 have h1:=_F (n:=n) Nil3 hinv;rw[h1]
 have _jM:∀ op∈univ.filter (Nil3 (n:=n)),1≤(_H op).card:=fun op _=>by
  unfold _H;rw[filter_congr_decidable]
  exact _j2.mpr ⟨1,_jN.mpr ⟨_jW _,fun _ _=>rfl⟩⟩
 have _c' : _a1 n=(univ.filter (Nil3 (n:=n))).card:=by
  simp[_a1,Nat.card_eq_fintype_card,Fintype.card_subtype]
 exact (_bO hn).trans (by
  rw[_c']
  exact (by simp:(univ.filter (Nil3 (n:=n))).card =
   ∑ _op∈univ.filter (Nil3 (n:=n)),1).trans_le (_j1 _jM))
noncomputable def _W {N:ℕ} (op:Fin N → Fin N → Fin N) (σ : Perm (Fin N)) :
  Finset (Fin N):=by
 classical exact (_a op).filter fun x=>σ x≠x
open scoped Classical in
lemma _b4 {N:ℕ} (hN : 1≤N) {op:Fin N → Fin N → Fin N} :
  let P:=_j op (_a op)
  ((_H op).filter fun σ=>(_W op σ).card≤600).card ≤
   601*N^(1200+P.m₁+P.q):=by
 intro P;set A:=_a op;set B₀:=_f op A;set B₁:=_C op A;let SA:=(_H op).filter fun σ=>(_W op σ).card≤600
 have hpart : SA.card ≤ ∑ t∈range 601,
   (SA.filter fun σ=>(_W op σ).card=t).card :=
  le_of_eq (Finset.card_eq_sum_card_fiberwise fun _ hσ =>
   mem_range.mpr (Nat.lt_succ_of_le (_jN.mp hσ).2))
 have _iA:∀ t∈range 601,
   (SA.filter fun σ=>(_W op σ).card=t).card ≤ N^(1200+P.m₁+P.q):=fun t ht=>by
  have ht6 : t≤600:=Nat.lt_succ_iff.mp (mem_range.mp ht);set St:=SA.filter fun σ=>(_W op σ).card=t
  refine (_b St (_W op) (N^t) (N^(t+P.m₁+P.q))
   (_B St _ t fun _ h=>(_jN.mp h).2)
   fun σ₀ hσ₀=>?_).trans ?_
  ·set M:=_W op σ₀
   have hMc : M.card=t:=(_jN.mp hσ₀).2;let Dom:=M∪B₀∪B₁
   have hDom : Dom.card ≤ t+P.m₁+P.q:=by
    have u1 : Dom.card≤(M∪B₀).card+B₁.card:=_jU (M∪B₀) B₁;have u2:=_jU M B₀;have e1 : B₀.card=P.m₁:=rfl;have e2 : B₁.card=P.q:=rfl;omega
   refine (_d (St.filter fun σ=>_W op σ=M) Dom
    (fun σ v=>σ v) (fun _=>univ) (fun _=>N)
    (fun σ₁ h1 σ₂ h2 hag=>?_) (fun _ _ _ _=>_jW _)
    (fun _ _=>by simp)).trans
    (by rw[prod_const];exact Nat.pow_le_pow_right hN hDom)
   refine Equiv.ext fun v=>?_
   by_cases hv : v∈Dom;· exact hag v hv
   have hvA : v∈A:=by
    by_contra hnA
    by_cases hB : v∈B₀
    ·exact hv (_jS _ (_jT _ hB))
    ·exact hv (_jT _ (_jP.mpr ⟨_j3.mpr hnA,hB⟩))
   have _gU : v∉M:=fun h=>hv (_jS _ (_jS _ h))
   have hf1 : σ₁ v=v:=by
    have hm:=(mem_filter.mp h1).2;rw[← hm] at _gU
    unfold _W at _gU;rw[filter_congr_decidable] at _gU
    by_contra hne;exact _gU (_jN.mpr ⟨hvA,hne⟩)
   have hf2 : σ₂ v=v:=by
    have hm:=(mem_filter.mp h2).2;rw[← hm] at _gU
    unfold _W at _gU;rw[filter_congr_decidable] at _gU
    by_contra hne;exact _gU (_jN.mpr ⟨hvA,hne⟩)
   rw[hf1,hf2]
  ·rw[← pow_add];exact Nat.pow_le_pow_right hN (by omega)
 rw[filter_congr_decidable];exact hpart.trans ((sum_le_sum _iA).trans (by simp))
open scoped Classical in
lemma _bo {N:ℕ} (hN : 1≤N) {P : SmallParams}
  (hm1 : 1≤P.m₁) (hg_sm : P.g<500) (hd_sm : P.d<10) (_jn : 1000≤N - P.m₁ - P.q)
  {F:Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂:Finset (Fin N)}{fr : _g N P.d}
  {XR XC:Finset (Fin N)}{_cP:Fin N}
  (hFA:∀ op∈F,_a op=A)
  (htf : IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC _cP) :
  let a:=N - P.m₁ - P.q;let pL:=P.m₁+P.r₁+P.wL+1
  ∑ op∈F,((_H op).filter fun σ=>600<(_W op σ).card).card ≤
   N.factorial*N^10*pL^((P.q - P.r₁)*a)*P.m₁^(a^2-10*(a-530)):=by
 classical
 intro a pL;by_cases hFne : F.Nonempty
 swap
 ·rw[not_nonempty_iff_eq_empty.mp hFne];simp
 obtain⟨op₀,hop₀⟩:=hFne;have hcf:=htf.cf;have _ee:=(hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2;have hAc : A.card=a:=hcf.cards.2.2.2.2.2.2.2.2;let GuardR:Finset (Fin N):=XR∪_l fr∪univ.image fr.2.2.2.2.2.1;let GuardC:Finset (Fin N):=XC∪_h fr
 have hGR_c : GuardR.card≤532:=by
  have u1 : GuardR.card≤(XR∪_l fr).card +
    (univ.image fr.2.2.2.2.2.1).card :=
   _jU (XR∪_l fr) (univ.image fr.2.2.2.2.2.1)
  have u2:=_jU XR (_l fr);have c1:=htf.xr_card;have c2:=_aa _ee
  have c3:(univ.image fr.2.2.2.2.2.1).card ≤ P.d+1 :=
   card_image_le.trans (by simp)
  have : P.r₁ ≤ P.g:=by dsimp[SmallParams.g];omega
  omega
 have hGC_c : GuardC.card≤530:=by
  have u : GuardC.card ≤ XC.card+(_h fr).card :=
   _jU XC (_h fr)
  have c1:=htf.xc_card;have c2:=_ab _ee;have : P.c₁ ≤ P.g:=by dsimp[SmallParams.g];omega
  omega
 let Tset (σ : Perm (Fin N)):Finset (Finset (Fin N)) :=
  ((A\GuardR).powersetCard 10).filter fun T=>∀ x∈T,σ x∉T
 have hex_T:∀ op∈F,∀ σ∈_H op,600<(_W op σ).card → ∃ T∈Tset σ,True:=by
  intro op hop σ _ hgt;let M':=_W op σ\GuardR
  have _hY : M'⊆A\GuardR:=sdiff_subset_sdiff
   (by
     unfold _W;rw[filter_congr_decidable,hFA op hop]
     exact _jV _ _) (fun _ h=>h)
  have hM'_c : 30≤M'.card:=by
   have:(_W op σ).card - GuardR.card ≤ M'.card :=
    le_card_sdiff GuardR (_W op σ)
   omega
  have _dh:∀ x∈M',σ x≠x:=fun x hx=>by
   have hm:=(_jP.mp hx).1
   unfold _W at hm;rw[filter_congr_decidable] at hm
   exact (_jN.mp hm).2
  obtain⟨Z,hZM,hZc,hZi⟩:=_M σ M' _dh;obtain⟨T,hTZ,hTc⟩:=exists_subset_card_eq (s:=Z) (n:=10) (by omega)
  exact⟨T,_jN.mpr
   ⟨_j4.mpr ⟨hTZ.trans (hZM.trans _hY),hTc⟩,
   fun x hx hxT=>hZi x (hTZ hx) (hTZ hxT)⟩,trivial⟩
 set Mfib:=pL^((P.q - P.r₁)*a)*P.m₁^(a^2-10*(a-530))
 have hfib_σT:∀ (σ : Perm (Fin N)) (T:Finset (Fin N)),T∈Tset σ →
   (F.filter fun op=>σ∈_H op).card ≤ Mfib:=fun σ T hT=>by
  rcases _jN.mp hT with⟨hTpc,hTind⟩
  rcases _j4.mp hTpc with⟨hTsub,hTc⟩
  have hTA : T⊆A:=hTsub.trans _jQ;have _f2:∀ x∈T,x∉GuardR:=fun x hx=>(_jP.mp (hTsub hx)).2;set Fσ:=F.filter fun op=>σ∈_H op;let PalL:Finset (Option (Fin N)):=insert none ((B₀∪R₁∪WL).image some);obtain⟨hPalL_c,hPalL_m⟩:=_2 hcf;set B₁:=Aᶜ\B₀
  refine (_c Fσ ((B₁\R₁)×ˢA) _ag (fun _=>PalL) pL _
   (fun op hop p hp=>hPalL_m op (_jN.mp hop).1 p.1
    (_jQ (_jO.mp hp).1) p.2 (_jO.mp hp).2)
   (fun _ _=>hPalL_c) fun op₁ _=>?_).trans
   (by rw[card_product,card_sdiff_of_subset hcf.subs.1,
     hcf.cards.2.1,hcf.cards.2.2.1,hAc])
  rw[filter_congr_decidable (s:=Fσ)];set F₁:=Fσ.filter fun op=>∀ p∈(B₁\R₁)×ˢA,_ag op p=_ag op₁ p;let Omit:=T×ˢ(A\GuardC);let Kept:=(A×ˢA)\Omit
  have _f3 : Omit⊆A×ˢA :=
   product_subset_product hTA _jQ
  have _gH : Kept.card ≤ a^2-10*(a-530):=by
   rw[card_sdiff_of_subset _f3,card_product,card_product,
    hAc,hTc,sq]
   have : a-530≤(A\GuardC).card:=by
    have:=le_card_sdiff GuardC A;omega
   have hm:=_kq 10 this;omega
  refine (_d F₁ Kept (fun op p=>op p.1 p.2) (fun _=>B₀) (fun _=>P.m₁)
   (fun x hx y hy hag=>?_)
   (fun op hop p hp=>(hcf.mem op (_jN.mp (_jN.mp hop).1).1).2.2.1
    ▸ _jR.mpr ⟨p,_jQ hp,rfl⟩)
   (fun _ _=>hcf.cards.1.le)).trans
   (by rw[prod_const];exact Nat.pow_le_pow_right hm1 _gH)
  rcases _jN.mp hx with⟨hxσ,hxL⟩
  rcases _jN.mp hy with⟨hyσ,hyL⟩
  rcases _jN.mp hxσ with⟨hxF,hxaut⟩
  rcases _jN.mp hyσ with⟨hyF,hyaut⟩
  unfold _H at hxaut hyaut;rw[filter_congr_decidable] at hxaut hyaut
  have hσx:=(_jN.mp hxaut).2;have hσy:=(_jN.mp hyaut).2;have hsx:=hcf.mem x hxF;have hsy:=hcf.mem y hyF;obtain⟨_dk,_ed,_dR,hAB1_nc,_dx⟩:=hcf.agree x hxF y hyF
  have _fN:∀ u∈A,∀ v∈A,(u,v)∉Omit → x u v=y u v:=fun u hu v hv hno =>
   hag (u,v) (_jP.mpr ⟨_jO.mpr ⟨hu,hv⟩,hno⟩)
  have _h6:∀ u∈B₁\R₁,∀ v∈A,x u v=y u v:=fun u hu v hv =>
   _L ((hxL (u,v) (_jO.mpr ⟨hu,hv⟩)).trans
    (hyL (u,v) (_jO.mpr ⟨hu,hv⟩)).symm)
  have _dN:∀ p∈_aH A fr,x p.1 p.2=y p.1 p.2:=fun p hp=>by
   rcases _jX.mp hp with h | h <;> rcases _jO.mp h with⟨h1,h2⟩
   ·have h1A : p.1∈A:=(union_subset _ee.1 fun u hu=>by
     rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_ee.2.2.2.2.2.1 i).2.1) h1
    exact _fN p.1 h1A p.2 h2 fun ho=>_f2 p.1 (_jO.mp ho).1
     (_jS _ (_jT _ h1))
   ·have h2A : p.2∈A:=(union_subset (fun u hu=>by
     rcases _jR.mp hu with⟨i,_,rfl⟩;exact (_ee.2.2.2.2.1 i).1) _ee.2.2.1) h2
    exact _fN p.1 h1 p.2 h2A fun ho =>
     (_jP.mp (_jO.mp ho).2).2 (_jT _ h2)
  obtain⟨_ft,_fa,_⟩:=_I hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
   hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2 _dx _dN
  have _fs:∀ u∈B₁,∀ v∈A,x u v=y u v:=fun u hu v hv=>by
   by_cases hR : u∈R₁
   ·obtain⟨w,hw,z,hz,ex,ey⟩:=htf.xr_wit x hxF y hyF u hR
    have hzA:=htf.xr_sub hz
    have ezv : x z v=y z v:=_fN z hzA v hv fun ho =>
     _f2 z (_jO.mp ho).1
      (_jS _ (_jS _ hz))
    have hzvB : y z v∈B₀:=hsy.2.2.1 ▸ _jR.mpr
     ⟨(z,v),_jO.mpr ⟨hzA,hv⟩,rfl⟩
    calc
     x u v=x (x w z) v:=by rw[← ex]
     _=x w (x z v):=hsx.1 w z v
     _=y w (y z v):=by rw[ezv];exact _dk w hw _ hzvB
     _=y (y w z) v:=(hsy.1 w z v).symm
     _=y u v:=by rw[ey]
   ·exact _h6 u (_jP.mpr ⟨hu,hR⟩) v hv
  have hAB1:∀ u∈A,∀ v∈B₁,x u v=y u v:=fun u hu v hv=>by
   by_cases hC : v∈C₁
   ·obtain⟨w,hw,z,hz,ex,ey⟩:=htf.xc_wit x hxF y hyF v hC
    have hzA:=htf.xc_sub hz
    have euz : x u z=y u z:=_fN u hu z hzA fun ho =>
     (_jP.mp (_jO.mp ho).2).2 (_jS _ hz)
    have huzB : y u z∈B₀:=hsy.2.2.1 ▸ _jR.mpr
     ⟨(u,z),_jO.mpr ⟨hu,hzA⟩,rfl⟩
    calc
     x u v=x u (x z w):=by rw[← ex]
     _=x (x u z) w:=(hsx.1 u z w).symm
     _=y (y u z) w:=by rw[euz];exact _ed _ huzB w hw
     _=y u (y z w):=hsy.1 u z w
     _=y u v:=by rw[ey]
   ·exact hAB1_nc u hu v (_jP.mpr ⟨hv,hC⟩)
  have _dK:∀ u∈A,u∉T → ∀ t:Fin N,x u t=y u t:=fun u hu hunT t=>by
   by_cases htA : t∈A
   ·exact _fN u hu t htA fun ho=>hunT (_jO.mp ho).1
   ·by_cases htB : t∈B₀;· exact _ft u hu t htB
    ·exact hAB1 u hu t (_jP.mpr ⟨_j3.mpr htA,htB⟩)
  have _h7:∀ b₁∈B₀,∀ b₂∈B₀,x b₁ b₂=y b₁ b₂:=fun b₁ hb₁ b₂ hb₂=>by
   by_cases hd0 : P.d=0
   ·obtain⟨u₀,hu₀⟩:(A\T).Nonempty:=_j2.mp (by
     have:=le_card_sdiff T A;omega)
    rcases _jP.mp hu₀ with⟨huA,hunT⟩
    rw[(htf.d0_act hd0 x hxF).2.2 b₁ hb₁ b₂ hb₂ u₀ huA,
     (htf.d0_act hd0 y hyF).2.2 b₁ hb₁ b₂ hb₂ u₀ huA]
    exact _dK u₀ huA hunT _cP
   ·rcases hfx : hsx.2.2.2.2.2.2.2.2.2 with⟨_,_,hSRA,_,_,hbRx,_,_,hcovRx,hsepRx,_⟩
    rcases hfy : hsy.2.2.2.2.2.2.2.2.2 with⟨_,_,_,_,_,hbRy,_,_,_,hsepRy,_⟩
    set SR:=fr.2.1;set yR:=fr.2.2.2.2.2.1;set zR:=fr.2.2.2.2.2.2.1;set bR:=fr.2.2.2.2.2.2.2;obtain⟨i,hi⟩:=hcovRx b₁ (hsx.2.2.1.symm ▸ hb₁);have hbi : bR i∈B₀:=hsx.2.2.1 ▸ (hbRx i).2.2.2
    have hiy:∀ s∈SR,y b₁ s=y (bR i) s:=fun s hs =>
     (_fa b₁ hb₁ s (hSRA hs)).symm.trans ((hi s hs).trans (_fa (bR i) hbi s (hSRA hs)))
    have hyRnT : yR i∉T:=fun h=>_f2 (yR i) h
     (_jT _ (_jY _ (_jW i)))
    have h1 : x b₁ b₂=x (bR i) b₂:=by
     rcases _jR.mp (hsx.2.2.1.symm ▸ hb₂) with⟨⟨w₁,w₂⟩,hw,rfl⟩
     rw[← hsx.1,hsepRx b₁ (hsx.2.2.1.symm ▸ hb₁) (bR i) (hbRx i).2.2.2 hi w₁
      (_jO.mp hw).1,hsx.1]
    have h2 : y b₁ b₂=y (bR i) b₂:=by
     rcases _jR.mp (hsy.2.2.1.symm ▸ hb₂) with⟨⟨w₁,w₂⟩,hw,rfl⟩
     rw[← hsy.1,hsepRy b₁ (hsy.2.2.1.symm ▸ hb₁) (bR i) (hbRy i).2.2.2 hiy w₁
      (_jO.mp hw).1,hsy.1]
    rw[h1,(hbRx i).2.2.1,hsx.1,h2,(hbRy i).2.2.1,hsy.1,
     _ft (zR i) (hbRx i).2.1 b₂ hb₂]
    exact _dK (yR i) (hbRx i).1 hyRnT (y (zR i) b₂)
  have _iD:∀ u v:Fin N,u∉T → x u v=y u v:=fun u v hunT=>by
   by_cases huA : u∈A;· exact _dK u huA hunT v
   by_cases huB : u∈B₀
   ·by_cases hvA : v∈A;· exact _fa u huB v hvA
    by_cases hvB : v∈B₀;· exact _h7 u huB v hvB
    exact _ed u huB v (_jP.mpr ⟨_j3.mpr hvA,hvB⟩)
   ·have hu1 : u∈B₁:=_jP.mpr ⟨_j3.mpr huA,huB⟩
    by_cases hvA : v∈A;· exact _fs u hu1 v hvA
    by_cases hvB : v∈B₀;· exact _dk u hu1 v hvB
    exact _dR u hu1 v (_jP.mpr ⟨_j3.mpr hvA,hvB⟩)
  funext u v
  by_cases huT : u∈T
  ·exact σ.injective ((hσx u v).trans ((_iD (σ u) (σ v) (hTind u huT)).trans (hσy u v).symm))
  ·exact _iD u v huT
 have hstep1 : ∑ op∈F,((_H op).filter fun σ=>600<(_W op σ).card).card =
   ∑ σ : Perm (Fin N),
    (F.filter fun op=>σ∈_H op∧600<(_W op σ).card).card:=by
  have he:∀ op∈F,((_H op).filter fun σ=>600<(_W op σ).card).card =
    ∑ σ : Perm (Fin N),
     (if σ∈_H op∧600<(_W op σ).card then (1:ℕ) else 0):=fun op _=>by
   rw[sum_boole,Nat.cast_id];congr 1;ext σ
   simp only[mem_filter,mem_univ,true_and]
  rw[sum_congr rfl he,sum_comm];refine sum_congr rfl fun σ _=>?_
  rw[sum_boole,Nat.cast_id]
 have hstep2:∀ σ : Perm (Fin N),
   (F.filter fun op=>σ∈_H op∧600<(_W op σ).card).card ≤
    N^10*Mfib:=fun σ=>by
  set G:=F.filter fun op=>σ∈_H op∧600<(_W op σ).card;rcases eq_empty_or_nonempty G with h0 | ⟨opw,hopw⟩
  ·rw[h0,card_empty];exact Nat.zero_le _
  ·rcases _jN.mp hopw with⟨hFw,haw,hgtw⟩
   obtain⟨Tw,hTw,_⟩:=hex_T opw hFw σ haw hgtw
   have hG : G.card ≤ Mfib:=(card_le_card fun op h =>
    _jN.mpr ⟨(_jN.mp h).1,(_jN.mp h).2.1⟩).trans
    (hfib_σT σ Tw hTw)
   exact hG.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 10 N hN))
 have hstep3 : ∑ _σ : Perm (Fin N),N^10*Mfib=N.factorial*N^10*Mfib:=by
  rw[sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
   smul_eq_mul,mul_assoc]
 exact (hstep1.trans_le ((_j1 fun σ _=>hstep2 σ).trans hstep3.le)).trans
  (le_of_eq (by dsimp only[Mfib];ring))
theorem _aR:∀ᶠ N:ℕ in atTop,
  ((∑ op∈_n N,(_H op).card:ℕ):ℝ) ≤
   exp (-(1/3)*(N:ℝ))*(F0 N:ℝ):=by
 filter_upwards[_aS,
  tendsto_log_nat.eventually_gt_atTop (100000*(Mth:ℝ)),
  tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/40000)),
  (_X 4).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))]
  with N _c4 hL _c5 hL4
 classical
 set L:=log (N:ℝ);have hM1:(1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr _aL;have hL1 : 100000≤L:=by nlinarith only[hL,hM1]
 have hLpos : 0 < L:=by linarith only[hL1]
 have hNpos:(0:ℝ)<(N:ℝ):=by
  rcases _kp N with rfl | h
  ·simp[L] at hL1;linarith
  ·exact _kj.mpr h
 have _df : L^4≤(N:ℝ):=by linarith[(_kG hNpos).mp hL4]
 have _cM : 10000*L^2≤(N:ℝ):=by
  have t1:(10000:ℝ)≤L^2:=by nlinarith only[hL1]
  linarith only[_kz t1 (_kM L),_df,
   show L^2*L^2=L^4 by ring]
 have _cu:(100000:ℝ)≤(N:ℝ):=by nlinarith only[_cM,hL1]
 have hN1 : 1≤N:=by exact_mod_cast (show (1:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hN2 : 2≤N:=by exact_mod_cast (show (2:ℝ)≤(N:ℝ) by linarith only[_cu])
 have hF0p:(0:ℝ)<(F0 N:ℝ):=_kj.mpr (_bi hN2)
 have _eG:(N.factorial:ℝ) ≤ exp ((N:ℝ)*L):=by
  have h1:(N.factorial:ℝ)≤(N:ℝ)^N:=by exact_mod_cast Nat.factorial_le_pow N
  exact h1.trans (le_of_eq (by
   rw[← Real.exp_log (pow_pos hNpos N),log_pow]))
 have _e5:∀ op:Fin N → Fin N → Fin N,(_H op).card ≤ N.factorial:=fun op =>
  (card_le_univ _).trans (by rw[Fintype.card_perm,Fintype.card_fin])
 let Snc:=(_n N).filter fun op=>¬ _V N op;let Scrit:=(_n N).filter fun op=>_V N op
 have hP1:((∑ op∈Snc,(_H op).card:ℕ):ℝ) ≤ exp (-(N:ℝ))*(F0 N:ℝ):=by
  have h1:(∑ op∈Snc,(_H op).card:ℕ)≤Snc.card*N.factorial :=
   (sum_le_sum fun op _=>_e5 op).trans (by simp)
  have hs1:=_c4.1;rw[filter_congr_decidable] at hs1
  calc
   ((∑ op∈Snc,(_H op).card:ℕ):ℝ)
    ≤ (Snc.card:ℝ)*(N.factorial:ℝ):=by exact_mod_cast h1
   _≤(exp (-(5/4)*(N:ℝ)*L)*(F0 N:ℝ))*exp ((N:ℝ)*L) :=
     mul_le_mul hs1 _eG (by positivity) (by positivity)
   _=exp (-(1/4)*(N:ℝ)*L)*(F0 N:ℝ):=by
     rw[mul_right_comm,← exp_add];congr 2;ring
   _ ≤ exp (-(N:ℝ))*(F0 N:ℝ) :=
     _kz (_kg.mpr
      (by nlinarith only[_ky hL1 hNpos.le])) hF0p.le
 let wSm (op:Fin N → Fin N → Fin N):ℕ :=
  ((_H op).filter fun σ=>(_W op σ).card≤600).card
 let wLg (op:Fin N → Fin N → Fin N):ℕ :=
  ((_H op).filter fun σ=>600<(_W op σ).card).card
 have hP2:((∑ op∈Scrit,wSm op:ℕ):ℝ) ≤ exp (-(2/5)*(N:ℝ))*(F0 N:ℝ):=by
  have _iA:∀ op∈Scrit,((wSm op:ℕ):ℝ) ≤ exp (56/100*(N:ℝ)):=fun op hop=>by
   rcases (_jN.mp hop).2 with⟨_,_,hm_hi,_,hq2⟩
   set P:=_j op (_a op);have hc:=_b4 hN1 (op:=op);dsimp only at hc
   rw[filter_congr_decidable] at hc;refine (_kk.mpr hc).trans ?_
   rw[← Real.log_le_iff_le_exp (by positivity)];push_cast
   rw[log_mul (by norm_num) (by positivity),log_pow]
   have hl6 : log 601≤10:=by
    have:(601:ℝ)≤(2:ℝ)^(10:ℕ):=by norm_num
    refine (log_le_log (by norm_num) this).trans ?_
    rw[log_pow];push_cast;linarith[Real.log_two_lt_d9]
   have hmL:(P.m₁:ℝ)*L≤11/20*(N:ℝ):=(_kF hLpos).mp hm_hi
   have hqL:(P.q:ℝ)*L≤2*L^2:=by
    nlinarith only[_kz hq2 hLpos.le]
   have hd : log (N:ℝ)=L:=rfl;rw[hd];push_cast
   nlinarith only[hl6,hmL,hqL,_cM,hL1]
  have hs2:=_c4.2;rw[filter_congr_decidable] at hs2;rw[Nat.cast_sum]
  calc
   ∑ op∈Scrit,((wSm op:ℕ):ℝ)
    ≤ ∑ _op∈Scrit,exp (56/100*(N:ℝ)):=_j1 _iA
   _=(Scrit.card:ℝ)*exp (56/100*(N:ℝ)):=by simp[nsmul_eq_mul]
   _≤(exp (-(N:ℝ))*(F0 N:ℝ))*exp (56/100*(N:ℝ)) :=
     _kz hs2 (_kf _).le
   _=exp (-(44/100)*(N:ℝ))*(F0 N:ℝ):=by
     rw[mul_right_comm,← exp_add];congr 2;ring
   _ ≤ exp (-(2/5)*(N:ℝ))*(F0 N:ℝ) :=
     _kz (_kg.mpr (by linarith only[hNpos])) hF0p.le
 have hP3:((∑ op∈Scrit,wLg op:ℕ):ℝ) ≤ exp (-(N:ℝ))*(F0 N:ℝ):=by
  have hperP:∀ P : SmallParams,
    ((∑ op∈Scrit.filter (fun op=>_j op (_a op)=P),wLg op:ℕ):ℝ) ≤
     exp (-2*(N:ℝ)*L)*(F0 N:ℝ):=fun P=>by
   set TP:=Scrit.filter fun op=>_j op (_a op)=P;by_cases hne : TP.card=0
   ·rw[card_eq_zero.mp hne,sum_empty,cast_zero];positivity
   obtain⟨op_w,hop_w⟩:=_j2.mp (_km hne);rcases _jN.mp hop_w with⟨hCw,hp_w⟩
   rcases _jN.mp hCw with⟨hnn_w,hsm_w,_cI,hm_hi,hq1,hq2⟩
   rw[hp_w] at _cI hm_hi hq1 hq2
   have _dO:∀ op∈TP,Assoc op∧_m op (_a op) ∧
     (_a op).Nonempty∧_j op (_a op)=P ∧
     Dε*(P.m₁+P.q)≤N∧P.r₁ ≤ P.q∧P.c₁ ≤ P.q:=fun op hop=>by
    rcases _jN.mp hop with⟨hc,hp⟩
    rcases _jN.mp hc with⟨hnn,hsm⟩
    have ha : Assoc op:=(_jN.mp (_jN.mp hnn).1).2;have hi : _m op (_a op):=(_af op).1;have hcp:=_s hi
    have hdm : Dε*(P.m₁+P.q)≤N:=by
     have e1:(_f op (_a op)).card=P.m₁:=congr_arg SmallParams.m₁ hp;have e2:(_C op (_a op)).card=P.q:=congr_arg SmallParams.q hp
     have h1 : Dε*(_a op).card+Dε*(P.m₁+P.q)=Dε*N:=by
      rw[← mul_add,show (_a op).card+(P.m₁+P.q)=N by omega]
     have h2:(Dε-1)*N+N=Dε*N:=by
      rw[Nat.sub_mul,one_mul,sub_add_cancel (Nat.le_mul_of_pos_left N Dε_pos')]
     have h3:(Dε-1)*N ≤ Dε*(_a op).card:=(_af op).2 ▸ hsm.1;omega
    have hlt : P.m₁+P.q < N:=by
     have : 2≤Dε:=by
      exact_mod_cast (show (2:ℝ)≤(Dε:ℝ) by linarith[thousand_le_Dε])
     nlinarith
    have e1:(_f op (_a op)).card=P.m₁:=congr_arg SmallParams.m₁ hp;have e2:(_C op (_a op)).card=P.q:=congr_arg SmallParams.q hp;have hr1 : P.r₁ ≤ P.q:=by rw[← hp];exact card_le_card (filter_subset _ _)
    have hc1 : P.c₁ ≤ P.q:=by
     rw[← hp];dsimp only[_j,_7]
     exact (card_le_card (_jV _ _)).trans
      (le_of_eq (congr_arg Finset.card (_D op (_a op))))
    exact⟨ha,hi,_j2.mp (by omega),hp,hdm,hr1,hc1⟩
   obtain⟨_,_,_,_,hdm,_dm,_dy⟩:=_dO op_w hop_w;by_cases hgd_big : 500≤P.g∨10≤P.d
   ·
    have _io:(∑ op∈TP,wLg op:ℕ)≤TP.card*N.factorial :=
     (_j1 fun op _=>(card_le_card (_jV _ _)).trans
      (_e5 op)).trans (by simp)
    have _c':=_aj hL.le _df _c5 P hdm _cI hm_hi hq1
     (by linarith only[hq2,hLpos]) (by omega) TP fun op h=>by
      have s:=_dO op h;exact⟨s.1,s.2.1,s.2.2.2.1⟩
    dsimp only at _c'
    have hgd6:(6:ℝ)≤1/80*(P.g:ℝ)+(P.d:ℝ):=by
     rcases hgd_big with h | h
     ·have:(500:ℝ)≤(P.g:ℝ):=by exact_mod_cast h
      linarith only[this,_ki (α:=ℝ) P.d]
     ·have:(10:ℝ)≤(P.d:ℝ):=by exact_mod_cast h
      linarith only[this,_ki (α:=ℝ) P.g]
    calc
     ((∑ op∈TP,wLg op:ℕ):ℝ)
      ≤ (TP.card:ℝ)*(N.factorial:ℝ):=by exact_mod_cast _io
     _≤(exp (112/100*(P.q:ℝ)*(N:ℝ) -
        (1/80*(P.g:ℝ)+(P.d:ℝ))*(N:ℝ)*L)*(F0 N:ℝ)) *
       exp ((N:ℝ)*L):=mul_le_mul _c' _eG (by positivity) (by positivity)
     _=exp (112/100*(P.q:ℝ)*(N:ℝ)+(N:ℝ)*L -
        (1/80*(P.g:ℝ)+(P.d:ℝ))*(N:ℝ)*L)*(F0 N:ℝ):=by
       rw[mul_right_comm,← exp_add];congr 2;ring
     _ ≤ exp (-2*(N:ℝ)*L)*(F0 N:ℝ):=by
       refine _kz (_kg.mpr ?_) hF0p.le
       have m1:=_kz hq2 hNpos.le;have m2:=_kz hgd6 (_kB hNpos.le hLpos.le)
       linarith only[m1,m2,_kB hNpos.le hLpos.le,
        show 2*L*(N:ℝ)=2*((N:ℝ)*L) by ring]
   ·
    push Not at hgd_big;rcases hgd_big with⟨hg_sm,hd_sm⟩
    have hm1 : 1≤P.m₁:=by
     exact_mod_cast (show (1:ℝ)≤(P.m₁:ℝ) from
      le_trans (by rw[le_div_iff₀ hLpos];nlinarith only[_cM,hL1]) _cI)
    have _dq:(P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/1000000 :=
     (show (P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ)/(Dε:ℝ) by
      rw[le_div_iff₀ (cast_pos.mpr Dε_pos')];exact_mod_cast (by linarith only[hdm]:(P.m₁+P.q)*Dε ≤ N)).trans
     (div_le_div_of_nonneg_left hNpos.le (by norm_num) million_le_Dε)
    have hm1_N : P.m₁ < N:=by
     exact_mod_cast (show (P.m₁:ℝ)<(N:ℝ) by
      linarith only[_dq,_ki (α:=ℝ) P.q,hNpos])
    set a:=N - P.m₁ - P.q
    have _di:(a:ℝ)=(N:ℝ)-(P.m₁:ℝ)-(P.q:ℝ):=by
     have hle : P.m₁+P.q ≤ N:=by
      exact_mod_cast (show (P.m₁:ℝ)+(P.q:ℝ)≤(N:ℝ) by
       linarith only[_dq,hNpos])
     rw[show a=N-(P.m₁+P.q) by omega,cast_sub hle];push_cast;ring
    have _cA : 99/100*(N:ℝ)≤(a:ℝ):=by linarith only[_di,_dq,hNpos]
    have _cL:(a:ℝ)≤(N:ℝ):=_kk.mpr (by omega)
    have _jn : 1000 ≤ a:=by
     exact_mod_cast (show (1000:ℝ)≤(a:ℝ) by linarith only[_cA,_cu])
    set pL:=P.m₁+P.r₁+P.wL+1
    have _gg : ∑ op∈TP,wLg op ≤ _e N P *
      (N.factorial*N^10*pL^((P.q - P.r₁)*a)*P.m₁^(a^2-10*(a-530))) :=
     _av hN1 P TP wLg
      (fun op h=>by have s:=_dO op h;exact⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩) _
      fun F _ _ _ _ _ _ _ _ _ _ _ _ _ hFA htf=>by
       have h0:=_bo hN1 hm1 hg_sm hd_sm _jn hFA htf;refine le_trans (_j1 fun op _=>?_) h0
       dsimp only[wLg];rw[filter_congr_decidable]
    have hsub : 10*(a-530) ≤ a^2:=by
     rw[sq];exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    have hcm_p:(0:ℝ)<(_e N P:ℝ) :=
     _kj.mpr (_aE hm1 hm1_N.le)
    have hm1p:(0:ℝ)<(P.m₁:ℝ):=_kj.mpr hm1;have hpLp:(0:ℝ)<(pL:ℝ):=cast_pos.mpr (by dsimp[pL];omega)
    have hfacp:(0:ℝ)<(N.factorial:ℝ):=_kj.mpr (_ko N)
    have _ip:(0:ℝ)<((_e N P*(N.factorial*N^10 *
      pL^((P.q - P.r₁)*a)*P.m₁^(a^2-10*(a-530))):ℕ):ℝ):=by
     push_cast
     exact _kC hcm_p (_kC (_kC (_kC hfacp (_kL hNpos _))
      (_kL hpLp _)) (_kL hm1p _))
    have _fL : log (((_e N P*(N.factorial*N^10 *
       pL^((P.q - P.r₁)*a)*P.m₁^(a^2-10*(a-530))):ℕ):ℝ)) ≤
      -2*(N:ℝ)*L+log (F0 N:ℝ):=by
     have _cU:=_ay P hNpos hL1 _df _c5 hm1 hm1_N _dm _dy _cI hm_hi
      _di _cL (by linarith only[_dq,_ki (α:=ℝ) P.m₁,hNpos])
     have _cG : 95/100*L ≤ log (P.m₁:ℝ):=by
      have h1:(N:ℝ)/(3*L)≤(P.m₁:ℝ):=le_trans
       (by rw[div_le_div_iff₀ (by positivity) hLpos];nlinarith only[hNpos,hLpos]) _cI
      refine le_trans ?_ (log_le_log (by positivity) h1)
      rw[log_div hNpos.ne' (by positivity),
       show 3*L=(3/2)*(2*L) by ring,log_mul (by norm_num) (by positivity)]
      have h2 : log (2*L)<1/40000*L:=(_kG hLpos).mp _c5
      have h3 : log (3/2:ℝ)≤1 :=
       (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hd : log (N:ℝ)=L:=rfl;linarith only[hd,h2,h3,hL1]
     have _d2 : 9*(N:ℝ)*L≤((10*(a-530):ℕ):ℝ)*log (P.m₁:ℝ):=by
      have r1 : 98/10*(N:ℝ)≤((10*(a-530):ℕ):ℝ):=by
       push_cast;rw[cast_sub (by omega : 530 ≤ a)];push_cast
       linarith only[_cA,_cu]
      linarith only[mul_le_mul r1 _cG (mul_nonneg (by norm_num) hLpos.le)
        (_ki _),
       _kB hNpos.le hLpos.le,
       show 98/10*(N:ℝ)*(95/100*L)=931/100*((N:ℝ)*L) by ring]
     have _gu : log (N.factorial:ℝ)≤(N:ℝ)*L :=
      (Real.log_le_iff_le_exp (_kj.mpr (_ko N))).mpr _eG
     have heq : log (((_e N P *
       (N.factorial*N^10*pL^((P.q - P.r₁)*a) *
       P.m₁^(a^2-10*(a-530))):ℕ):ℝ)) =
       log ((_e N P:ℝ) *
        (pL:ℝ)^((P.q - P.r₁)*a)*(P.m₁:ℝ)^(a^2)) +
       log (N.factorial:ℝ)+10*L -
       ((10*(a-530):ℕ):ℝ)*log (P.m₁:ℝ):=by
      have hp1:(0:ℝ)<(N:ℝ)^10:=_kL hNpos _;have hp2:(0:ℝ)<(pL:ℝ)^((P.q - P.r₁)*a):=_kL hpLp _;have hp3:(0:ℝ)<(P.m₁:ℝ)^(a^2-10*(a-530)):=_kL hm1p _;have hp4:(0:ℝ)<(P.m₁:ℝ)^(a^2):=_kL hm1p _
      push_cast
      rw[log_mul hcm_p.ne' (mul_pos (mul_pos (mul_pos hfacp hp1) hp2) hp3).ne',
       _kd (_kC (_kC hfacp hp1) hp2).ne' hp3.ne',
       _kd (_kC hfacp hp1).ne' hp2.ne',
       _kd hfacp.ne' hp1.ne',
       _kd (_kC hcm_p hp2).ne' hp4.ne',
       _kd hcm_p.ne' hp2.ne']
      simp only[log_pow];rw[cast_sub hsub];push_cast
      have hd : log (N:ℝ)=L:=rfl;rw[hd];ring
     rw[heq]
     have hov : 1/1000*(N:ℝ)+11/10*(P.q:ℝ)*(N:ℝ) +
       (20*(P.q:ℝ)+3*(P.g:ℝ)+10*(P.q:ℝ)*(P.g:ℝ))*L +
       (if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ))+10*L ≤
       5/2*(N:ℝ)*L:=by
      have hg5:(P.g:ℝ)≤500:=by exact_mod_cast hg_sm.le
      have hd10:(P.d:ℝ)≤10:=by exact_mod_cast hd_sm.le
      have hd_c:(if P.d=0 then 2*L else 332/100*(P.d:ℝ)*(N:ℝ)) ≤
        40*(N:ℝ):=by
       split_ifs
       ·nlinarith only[_cM,hL1]
       ·nlinarith only[_kz hd10 hNpos.le]
      have m1:=_kz hq2 hNpos.le;have m2:=_ky hL1 hNpos.le
      have m3:(P.q:ℝ)*(P.g:ℝ)*L≤1000*L^2:=by
       have t:(P.q:ℝ)*(P.g:ℝ)≤1000*L:=by
        nlinarith only[hq2,hg5,hLpos,_ki (α:=ℝ) P.q]
       nlinarith only[_kz t hLpos.le]
      nlinarith only[hd_c,m1,m2,m3,hg5,hq2,_cM,hL1,hNpos]
     have _fC : 0≤((P.r₁:ℝ)+(P.c₁:ℝ))*(a:ℝ)*log (P.m₁:ℝ) :=
      _kB (_kB (add_nonneg (_ki _) (_ki _))
       (_ki _)) (by linarith only[_cG,hLpos])
     linarith only[_cU,_gu,_d2,hov,_fC,_kB hNpos.le hLpos.le]
    exact (_kk.mpr _gg).trans (((Real.log_le_iff_le_exp _ip).mp
     _fL).trans (le_of_eq (by rw[exp_add,Real.exp_log hF0p])))
  have _gD : ∑ op∈Scrit,wLg op =
    ∑ P∈Scrit.image (fun op=>_j op (_a op)),
     ∑ op∈Scrit.filter (fun op=>_j op (_a op)=P),wLg op :=
   (sum_fiberwise_of_maps_to (fun _ h=>_jY _ h) _).symm
  have _hz:(Scrit.image fun op=>_j op (_a op)).card≤(N+1)^9 :=
   _aw Scrit _ fun op _=>by
    have hle:∀ s:Finset (Fin N),s.card ≤ N:=fun s =>
     (card_le_univ s).trans (by simp)
    exact⟨hle _,hle _,hle _,hle _,hle _,hle _,hle _,hle _,
     (_kt _ _).trans (max_le (_jZ.trans (hle _))
      (_jZ.trans (hle _)))⟩
  have hpoly:((N+1:ℝ)^9) ≤ exp ((N:ℝ)*L):=by
   have:(N+1:ℝ)^9≤(N:ℝ)^(18:ℕ):=by
    rw[show (18:ℕ)=2*9 by norm_num,pow_mul]
    exact _kK (by linarith only[hNpos]:(0:ℝ)≤(N:ℝ)+1)
     (show (N:ℝ)+1≤(N:ℝ)^2 by nlinarith only[_cu]) 9
   refine this.trans ?_
   rw[← Real.log_le_iff_le_exp (by positivity),log_pow]
   have hd : log (N:ℝ)=L:=rfl;rw[hd];push_cast;nlinarith only[_cu,hLpos]
  rw[_gD,Nat.cast_sum]
  calc
   _ ≤ ∑ _P∈Scrit.image (fun op=>_j op (_a op)),
      (exp (-2*(N:ℝ)*L)*(F0 N:ℝ)):=_j1 fun P _=>hperP P
   _≤((N+1:ℝ)^9)*(exp (-2*(N:ℝ)*L)*(F0 N:ℝ)):=by
     rw[sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast _hz) (by positivity)
   _ ≤ exp ((N:ℝ)*L)*(exp (-2*(N:ℝ)*L)*(F0 N:ℝ)) :=
     mul_le_mul_of_nonneg_right hpoly (by positivity)
   _=exp (-((N:ℝ)*L))*(F0 N:ℝ):=by
     rw[← mul_assoc,← exp_add];congr 2;ring
   _ ≤ exp (-(N:ℝ))*(F0 N:ℝ) :=
     _kz (_kg.mpr
      (by nlinarith only[_ky hL1 hNpos.le])) hF0p.le
 have _fz : ∑ op∈_n N,(_H op).card =
   (∑ op∈Snc,(_H op).card)+(∑ op∈Scrit,wSm op)+(∑ op∈Scrit,wLg op):=by
  have h1 : ∑ op∈_n N,(_H op).card =
    (∑ op∈Scrit,(_H op).card)+(∑ op∈Snc,(_H op).card) :=
   (sum_filter_add_sum_filter_not (_n N) (_V N) _).symm
  have h2:∀ op∈Scrit,(_H op).card=wSm op+wLg op:=fun op _=>by
   have:=(_j8 (s:=_H op)
    (fun σ=>(_W op σ).card≤600)).symm
   simpa only[not_le,wSm,wLg] using this
  rw[h1,sum_congr rfl h2,sum_add_distrib];ring
 rw[_fz,cast_add,cast_add]
 have _i9 : 2*exp (-(N:ℝ))+exp (-(2/5)*(N:ℝ)) ≤
   exp (-(1/3)*(N:ℝ)):=by
  have h1 : exp (-(N:ℝ)) ≤ exp (-(2/5)*(N:ℝ)) :=
   _kg.mpr (by linarith only[hNpos])
  have h2:(3:ℝ) ≤ exp ((2/5-1/3)*(N:ℝ)):=by
   have:(3:ℝ)≤(exp 1)^(2:ℕ):=by nlinarith[Real.exp_one_gt_d9]
   rw[← Real.exp_nat_mul] at this;exact this.trans (_kg.mpr (by linarith only[_cu]))
  calc
   2*exp (-(N:ℝ))+exp (-(2/5)*(N:ℝ))
    ≤ 3*exp (-(2/5)*(N:ℝ)):=by linarith only[h1]
   _ ≤ exp ((2/5-1/3)*(N:ℝ))*exp (-(2/5)*(N:ℝ)) :=
     _kz h2 (_kf _).le
   _=exp (-(1/3)*(N:ℝ)):=by rw[← exp_add];congr 1;ring
 linarith only[hP1,hP2,hP3,_kz _i9 hF0p.le]
lemma _aT (n:ℕ) :
  classes n Assoc=classes n Nil3+classes n (fun m=>Assoc m∧¬ Nil3 m):=by
 classical
 have _hy:∀ {m₁ m₂:Fin n → Fin n → Fin n},Assoc m₁ → Iso m₁ m₂ → Assoc m₂:=by
  rintro m₁ m₂ ha ⟨σ,hσ⟩ a b c
  obtain⟨a,rfl⟩:=σ.surjective a;obtain⟨b,rfl⟩:=σ.surjective b;obtain⟨c,rfl⟩:=σ.surjective c;rw[← hσ,← hσ,ha,hσ,hσ]
 have _iV:∀ {m₁ m₂:Fin n → Fin n → Fin n},Nil3 m₁ → Iso m₁ m₂ → Nil3 m₂:=by
  rintro m₁ m₂ ⟨ha,z,hz⟩ ⟨σ,hσ⟩
  refine⟨_hy ha ⟨σ,hσ⟩,σ z,fun a b c=>?_⟩
  obtain⟨a,rfl⟩:=σ.surjective a;obtain⟨b,rfl⟩:=σ.surjective b;obtain⟨c,rfl⟩:=σ.surjective c;rw[← hσ,← hσ,hz]
 have _hw:∀ {m₁ m₂:Fin n → Fin n → Fin n},
   (Assoc m₁∧¬ Nil3 m₁) → Iso m₁ m₂→(Assoc m₂∧¬ Nil3 m₂):=by
  rintro m₁ m₂ ⟨ha,hn⟩ ⟨σ,hσ⟩
  refine⟨_hy ha ⟨σ,hσ⟩,fun h2=>hn (_iV h2 ⟨σ.symm,fun a b=>σ.injective ?_⟩)⟩
  simpa using (hσ (σ.symm a) (σ.symm b)).symm
 have eA:=_F (n:=n) Assoc _hy;have eN:=_F (n:=n) Nil3 _iV;have eC:=_F (n:=n) (fun m=>Assoc m∧¬ Nil3 m) _hw
 have _iF : classes n Assoc*n.factorial =
   (classes n Nil3+classes n (fun m=>Assoc m∧¬ Nil3 m))*n.factorial:=by
  rw[filter_congr_decidable] at eA eN eC;rw[add_mul,eA,eN,eC]
  have h1:(univ.filter (Nil3 (n:=n))) =
    (univ.filter (Assoc (n:=n))).filter Nil3:=by
   ext m;simp only[mem_filter,mem_univ,true_and]
   exact⟨fun h=>⟨h.1,h⟩,fun h=>h.2⟩
  have h2:(univ.filter fun m:Fin n → Fin n → Fin n=>Assoc m∧¬ Nil3 m) =
    (univ.filter (Assoc (n:=n))).filter (fun m=>¬ Nil3 m):=by
   ext m;simp only[mem_filter,mem_univ,true_and]
  rw[h1,h2,sum_filter_add_sum_filter_not]
 exact Nat.eq_of_mul_eq_mul_right (_ko n) _iF
theorem _aJ:∀ᶠ n:ℕ in atTop,
  ((classes n Assoc - classes n Nil3:ℕ):ℝ)/(classes n Nil3:ℝ) ≤
   exp (-(1/3)*(n:ℝ)):=by
 filter_upwards[_aR,eventually_ge_atTop 2] with n hsum hn
 classical
 have _hw:∀ {m₁ m₂:Fin n → Fin n → Fin n},
   (Assoc m₁∧¬ Nil3 m₁) → Iso m₁ m₂→(Assoc m₂∧¬ Nil3 m₂):=by
  rintro m₁ m₂ ⟨ha,hnn⟩ ⟨σ,hσ⟩
  have ha2 : Assoc m₂:=fun a b c=>by
   obtain⟨a,rfl⟩:=σ.surjective a;obtain⟨b,rfl⟩:=σ.surjective b;obtain⟨c,rfl⟩:=σ.surjective c;rw[← hσ,← hσ,ha,hσ,hσ]
  refine⟨ha2,fun⟨_,z,hz⟩=>hnn ⟨ha,σ.symm z,fun a b c=>σ.injective ?_⟩⟩
  rw[Equiv.apply_symm_apply,hσ,hσ,hz]
 have eC:=_F (n:=n) (fun m=>Assoc m∧¬ Nil3 m) _hw
 have hset:(univ.filter fun m:Fin n → Fin n → Fin n=>Assoc m∧¬ Nil3 m) =
   _n n:=by
  unfold _n;ext m;simp[_aC]
 rw[filter_congr_decidable,hset] at eC
 have hsub : classes n Assoc - classes n Nil3=classes n (fun m=>Assoc m∧¬ Nil3 m):=by
  rw[_aT];omega
 have _g8:(F0 n:ℝ)≤(classes n Nil3:ℝ)*(n.factorial:ℝ):=by
  exact_mod_cast _ad hn
 have hfp:(0:ℝ)<(n.factorial:ℝ):=_kj.mpr (_ko n);have hF0p:(0:ℝ)<(F0 n:ℝ):=_kj.mpr (_bi hn)
 have hclp:(0:ℝ)<(classes n Nil3:ℝ):=by
  by_contra h;push Not at h
  nlinarith only[_g8,hF0p,mul_nonpos_of_nonpos_of_nonneg h hfp.le]
 rw[hsub,div_le_iff₀ hclp]
 have _iF:(classes n (fun m=>Assoc m∧¬ Nil3 m):ℝ)*(n.factorial:ℝ) ≤
   (exp (-(1/3)*(n:ℝ))*(classes n Nil3:ℝ))*(n.factorial:ℝ):=by
  have h1:(classes n (fun m=>Assoc m∧¬ Nil3 m):ℝ)*(n.factorial:ℝ) =
    ((∑ op∈_n n,(_H op).card:ℕ):ℝ):=by exact_mod_cast eC
  rw[h1,mul_assoc];exact hsum.trans (_ky _g8 (_kf _).le)
 exact le_of_mul_le_mul_right _iF hfp
theorem _cn :
  Tendsto (fun n:ℕ=>(classes n Nil3:ℝ)/(classes n Assoc:ℝ)) atTop (𝓝 1):=by
 have hsq:∀ᶠ n:ℕ in atTop,
   1/(1+exp (-(1/3)*(n:ℝ))) ≤
    (classes n Nil3:ℝ)/(classes n Assoc:ℝ) ∧
   (classes n Nil3:ℝ)/(classes n Assoc:ℝ)≤1:=by
  filter_upwards[_aJ,eventually_ge_atTop 2] with n hle hn
  have hleN : classes n Nil3 ≤ classes n Assoc:=by rw[_aT];omega
  have hclp:(0:ℝ)<(classes n Nil3:ℝ):=_kj.mpr (by
   have h1:=_ad hn;have h2:=_bi hn;rcases _kp (classes n Nil3) with h0 | hp
   ·rw[h0,zero_mul] at h1;omega
   ·exact hp)
  have hap:(0:ℝ)<(classes n Assoc:ℝ):=_kJ hclp (_kk.mpr hleN);rw[cast_sub hleN,div_le_iff₀ hclp] at hle
  refine⟨?_,(div_le_one hap).mpr (_kk.mpr hleN)⟩
  rw[div_le_div_iff₀ (by positivity) hap];linarith only[hle]
 have hlim : Tendsto (fun n:ℕ=>1/(1+exp (-(1/3)*(n:ℝ)))) atTop (𝓝 1):=by
  have he : Tendsto (fun n:ℕ=>exp (-(1/3)*(n:ℝ))) atTop (𝓝 0) :=
   tendsto_exp_atBot.comp
    ((Filter.tendsto_neg_atTop_atBot.comp
     (Filter.Tendsto.const_mul_atTop (by norm_num:(0:ℝ)<1/3)
      _kN)).congr fun n=>by
       simp only[Function.comp_apply];ring)
  simpa only[one_div,add_zero,inv_one] using
   ((tendsto_const_nhds (x:=(1:ℝ))).add he).inv₀ (by norm_num)
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  (hsq.mono fun _ h=>h.1) (hsq.mono fun _ h=>h.2)
end _Z
theorem OMA.solution : type_of% @OMA.S_mo_357489.main := _Z._cn
