import OMAStatements.S_mo_476254
namespace Mathoverflow476254
open Finset Filter Topology
open Real (log exp)
open OMA.S_mo_476254 (Assoc HasZero Iso classes classesWithZero)
private alias _mf := Finset.mem_filter
private alias _mp := Finset.mem_product
private alias _mi := Finset.mem_image
private alias _ms := Finset.mem_sdiff
private alias _mu := Finset.mem_univ
private alias _ss := Finset.sdiff_subset
private alias _cu := Finset.card_union_le
private alias _cc := Finset.card_le_card
private alias _ul := Finset.mem_union_left
private alias _ur := Finset.mem_union_right
private alias _fs := Finset.filter_subset
private alias _un := Finset.mem_union
private alias _cp := Finset.card_product
private alias _mn := Finset.mem_inter
private alias _cs := Finset.card_sdiff_of_subset
private alias _ci := Finset.card_image_le
private alias _cf := Finset.card_filter_le
private alias _mr := Finset.mem_range
private alias _mc := Finset.mem_Icc
private alias _mo := Finset.mem_Ico
private alias _il := Finset.inter_subset_left
private alias _ir := Finset.inter_subset_right
private alias _sl := Finset.subset_union_left
private alias _sr := Finset.subset_union_right
private alias _su := Finset.sum_le_sum
private alias _dj := Finset.disjoint_left
private alias _ll := mul_le_mul_of_nonneg_left
private alias _lr := mul_le_mul_of_nonneg_right
private alias _lp := Real.log_pos
private alias _ln := Real.log_nonneg
private alias _lm := Real.log_mul
private alias _ld := Real.log_div
private alias _le := Real.log_le_log
private alias _ep := Real.exp_pos
private alias _nc := Nat.cast_nonneg
private alias _np := Nat.cast_pos
section Combinatorics
lemma card_le_mul_of_key {α κ : Type*} [DecidableEq κ] (S : Finset α) (key : α → κ)
  (K M : ℕ) (hK : (S.image key).card ≤ K)
  (hM : ∀ x₀ ∈ S,(S.filter fun x=>key x = key x₀).card ≤ M) :
  S.card ≤ K * M:=by
 have h1 : S.card ≤ ∑ _k ∈ S.image key,M:=by
  rw [Finset.card_eq_sum_card_image key S]
  refine _su fun k hk => ?_
  rcases _mi.mp hk with ⟨x₀, hx₀, rfl⟩
  exact hM x₀ hx₀
 rw [Finset.sum_const,smul_eq_mul] at h1
 exact h1.trans (Nat.mul_le_mul_right M hK)
lemma card_le_prod_of_palette {α ι γ : Type*}
  (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ι → ℕ)
  (hinj : ∀ x ∈ S, ∀ y ∈ S,(∀ i ∈ I,g x i = g y i) → x = y)
  (hmem : ∀ x ∈ S, ∀ i ∈ I,g x i ∈ P i)
  (hB : ∀ i ∈ I,(P i).card ≤ B i) :
  S.card ≤ ∏ i ∈ I,B i:=by
 classical
 let g' : α → ∀ i ∈ I, γ := fun x i _=>g x i
 have hsub : S.image g' ⊆ I.pi P:=by
  intro f hf
  rcases _mi.mp hf with ⟨x,hx,rfl⟩
  exact Finset.mem_pi.mpr (hmem x hx)
 have hinj' : Set.InjOn g' S:=fun x hx y hy hxy =>
  hinj x hx y hy fun i hi=>congr_fun (congr_fun hxy i) hi
 calc
  S.card=(S.image g').card:=(Finset.card_image_of_injOn hinj').symm
  _≤(I.pi P).card:=_cc hsub
  _ = ∏ i ∈ I,(P i).card:=Finset.card_pi I P
  _ ≤ ∏ i ∈ I,B i:=Finset.prod_le_prod' hB
lemma card_image_restrict_prod_le {α ι γ : Type*} [DecidableEq γ]
  (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ι → ℕ)
  (hmem : ∀ x ∈ S, ∀ i ∈ I,g x i ∈ P i) (hB : ∀ i ∈ I,(P i).card ≤ B i) :
  (S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)).card ≤ ∏ i ∈ I,B i:=by
 classical
 let g' : α → ∀ i ∈ I, γ := fun x i _=>g x i
 have h1 : (S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)).card ≤
   (S.image g').card:=by
  have heq : S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1) =
    (S.image g').image (fun (f : ∀ i ∈ I, γ) (i : {i // i ∈ I})=>f i.1 i.2):=by
   rw [Finset.image_image]; rfl
  rw [heq]; exact _ci
 have hsub : S.image g' ⊆ I.pi P:=by
  intro f hf
  rcases _mi.mp hf with ⟨x,hx,rfl⟩
  exact Finset.mem_pi.mpr (hmem x hx)
 calc
  (S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)).card
   ≤ (I.pi P).card:=h1.trans (_cc hsub)
  _ = ∏ i ∈ I,(P i).card:=Finset.card_pi I P
  _ ≤ ∏ i ∈ I,B i:=Finset.prod_le_prod' hB
lemma card_image_restrict_le {α ι γ : Type*} [DecidableEq γ]
  (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B:ℕ)
  (hmem : ∀ x ∈ S, ∀ i ∈ I,g x i ∈ P i) (hB : ∀ i ∈ I,(P i).card ≤ B) :
  (S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)).card ≤ B ^ I.card :=
 (card_image_restrict_prod_le S I g P (fun _=>B) hmem hB).trans (by rw [Finset.prod_const])
lemma card_image_restrict_fintype_le {α ι γ : Type*} [DecidableEq γ] [Fintype γ]
  (S : Finset α) (I : Finset ι) (g : α → ι → γ) :
  (S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)).card ≤
   (Fintype.card γ)^I.card :=
 card_image_restrict_le S I g (fun _=>Finset.univ) (Fintype.card γ)
  (fun _ _ _ _=>_mu _) (fun _ _=>by simp)
lemma card_le_pow_mul_of_restrict {α ι γ : Type*} [DecidableEq γ]
  (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B M : ℕ)
  (hmem : ∀ x ∈ S, ∀ i ∈ I,g x i ∈ P i) (hB : ∀ i ∈ I,(P i).card ≤ B)
  (hM : ∀ x₀ ∈ S,(S.filter fun x => ∀ i ∈ I,g x i = g x₀ i).card ≤ M) :
  S.card ≤ B ^ I.card * M:=by
 classical
 refine card_le_mul_of_key S (fun x : α => fun i : {i // i ∈ I}=>g x i.1)
  (B ^ I.card) M (card_image_restrict_le S I g P B hmem hB) fun x₀ hx₀ => ?_
 refine (_cc fun x hx => ?_).trans (hM x₀ hx₀)
 rcases _mf.mp hx with ⟨hxS,hfeq⟩
 exact _mf.mpr ⟨hxS,fun i hi=>congr_fun hfeq ⟨i,hi⟩⟩
lemma card_image_subset_le {α β : Type*} [DecidableEq β] (S : Finset α) (U : Finset β)
  (f : α → Finset β) (hf : ∀ x ∈ S,f x ⊆ U) :
  (S.image f).card≤2^U.card:=by
 have hsub : S.image f ⊆ U.powerset:=by
  intro A hA
  rcases _mi.mp hA with ⟨x,hx,rfl⟩
  exact Finset.mem_powerset.mpr (hf x hx)
 exact (_cc hsub).trans (by rw [Finset.card_powerset])
lemma card_image_split_palette_le {α ι γ : Type*} [DecidableEq γ]
  (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P Q : ι → Finset γ) (p q t : ℕ)
  (hpq : q ≤ p) (ht : t ≤ I.card)
  (hsplit : ∀ x ∈ S, ∃ J ⊆ I,t ≤ J.card∧(∀ i ∈ J,g x i ∈ Q i)∧(∀ i ∈ I,i ∉ J → g x i ∈ P i))
  (hP : ∀ i ∈ I,(P i).card ≤ p) (hQ : ∀ i ∈ I,(Q i).card ≤ q) :
  (S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)).card ≤
   2^I.card*(q ^ t * p^(I.card - t)):=by
 classical
 set R:=S.image (fun x : α => fun i : {i // i ∈ I}=>g x i.1)
 have hR : ∀ r ∈ R, ∃ J ⊆ I,t ≤ J.card∧(∀ (i : ι) (hi : i ∈ I),i ∈ J → r ⟨i,hi⟩ ∈ Q i)∧(∀ (i : ι) (hi : i ∈ I),i ∉ J → r ⟨i,hi⟩ ∈ P i):=by
  intro r hr
  rcases _mi.mp hr with ⟨x,hx,rfl⟩
  rcases hsplit x hx with ⟨J,hJI,hJt,hJQ,hJP⟩
  exact ⟨J,hJI,hJt,fun i _ hij=>hJQ i hij,fun i hi hij=>hJP i hi hij⟩
 let Jof : ({i // i ∈ I} → γ) → Finset ι := fun r =>
  if hr : r ∈ R then (hR r hr).choose else ∅
 refine card_le_mul_of_key R Jof (2^I.card) (q ^ t * p^(I.card - t))
  (card_image_subset_le R I Jof fun r hr=>by
   simp only [Jof,dif_pos hr]; exact (hR r hr).choose_spec.1) ?_
 intro r₀ hr₀
 set J₀ := Jof r₀ with hJ₀_def
 have hspec₀ := (hR r₀ hr₀).choose_spec
 have hJ₀_eq : J₀ = (hR r₀ hr₀).choose:=by simp [hJ₀_def,Jof,dif_pos hr₀]
 have hsub : J₀ ⊆ I:=hJ₀_eq ▸ hspec₀.1
 have htj : t ≤ J₀.card:=hJ₀_eq ▸ hspec₀.2.1
 have hji : J₀.card ≤ I.card:=_cc hsub
 let Pal : ι → Finset γ := fun i=>if i ∈ J₀ then Q i else P i
 let B : ι → ℕ:=fun i=>if i ∈ J₀ then q else p
 have hle : (R.filter fun r=>Jof r = J₀).card ≤ ∏ i ∈ I.attach,B i.1:=by
  refine card_le_prod_of_palette _ I.attach (fun r i=>r i) (fun i=>Pal i.1)
   (fun i=>B i.1)
   (fun r₁ _ r₂ _ h=>funext fun i=>h i (Finset.mem_attach I i))
   (fun r hr i _ => ?_)
   (fun i _=>by dsimp [Pal,B]; split_ifs; exacts [hQ i.1 i.2,hP i.1 i.2])
  rcases _mf.mp hr with ⟨hrR,hJr⟩
  have hsp:=(hR r hrR).choose_spec
  have heq : (hR r hrR).choose = J₀ := by simpa [Jof,dif_pos hrR] using hJr
  dsimp [Pal]
  split_ifs with hij
  ·exact hsp.2.2.1 i.1 i.2 (heq.symm ▸ hij)
  ·exact hsp.2.2.2 i.1 i.2 (heq.symm ▸ hij)
 rw [Finset.prod_attach I B] at hle
 refine hle.trans ?_
 have hprod : ∏ i ∈ I,B i = q ^ J₀.card * p^(I.card - J₀.card):=by
  rw [← Finset.prod_sdiff hsub,mul_comm]
  congr 1
  ·calc ∏ i ∈ J₀, B i = ∏ _i ∈ J₀, q:=Finset.prod_congr rfl fun i hi=>if_pos hi
    _ = q ^ J₀.card:=Finset.prod_const q
  ·calc ∏ i ∈ I \ J₀, B i = ∏ _i ∈ I \ J₀, p :=
      Finset.prod_congr rfl fun i hi=>if_neg (_ms.mp hi).2
    _ = p^(I.card - J₀.card):=by
      rw [Finset.prod_const,_cs hsub]
 rw [hprod]
 set d₁ := J₀.card - t
 set d₂ := I.card - J₀.card
 have h1 : J₀.card = t + d₁ := by omega
 have h2 : I.card - t = d₁ + d₂ := by omega
 rw [h1,h2,pow_add,pow_add,mul_assoc]
 exact Nat.mul_le_mul_left (q ^ t)
  (Nat.mul_le_mul_right (p ^ d₂) (Nat.pow_le_pow_left hpq d₁))
lemma card_fiber_le_of_fix {β : Type*} [DecidableEq β] (B F : Finset β) (g : β → β) (v : β)
  (hFB : F ⊆ B) (hfix : ∀ u ∈ F,g u = u) :
  (B.filter fun u=>g u = v).card ≤ B.card+1 - F.card:=by
 have hdisj : Disjoint (B.filter fun u=>g u = v) (F.erase v):=by
  rw [_dj]
  intro u hu1 hu2
  exact (Finset.mem_erase.mp hu2).1
   ((hfix u (Finset.mem_of_mem_erase hu2)).symm.trans (_mf.mp hu1).2)
 have hcard:=_cc
  (Finset.union_subset (_fs (fun u=>g u = v) B)
   ((Finset.erase_subset v F).trans hFB))
 rw [Finset.card_union_of_disjoint hdisj] at hcard
 have her : F.card - 1≤(F.erase v).card:=Finset.pred_card_le_card_erase
 omega
lemma card_fiber_le_of_card_image {β σ : Type*} [DecidableEq σ]
  (B : Finset β) (sig : β → σ) (k:ℕ) (hk : k+1≤(B.image sig).card) (s : σ) :
  (B.filter fun b=>sig b = s).card ≤ B.card - k:=by
 classical
 have h1 : ((B.image sig).erase s).card≤(B.filter fun b=>sig b ≠ s).card:=by
  have hsub : (B.image sig).erase s ⊆ (B.filter fun b=>sig b ≠ s).image sig:=by
   intro t ht
   rcases _mi.mp (Finset.mem_of_mem_erase ht) with ⟨b,hb,rfl⟩
   exact _mi.mpr ⟨b,_mf.mpr ⟨hb,(Finset.mem_erase.mp ht).1⟩, rfl⟩
  exact (_cc hsub).trans _ci
 have h2 : (B.filter fun b=>sig b = s).card+(B.filter fun b=>sig b ≠ s).card = B.card :=
  Finset.card_filter_add_card_filter_not (fun b=>sig b = s)
 have h3 : (B.image sig).card - 1≤((B.image sig).erase s).card :=
  Finset.pred_card_le_card_erase
 omega
lemma exists_indep_one_aux {α : Type*} (f : α → α) :
  ∀ (k:ℕ) (S : Finset α),(∀ v ∈ S,f v ≠ v) → (k=0 ∨ 3*(k - 1)+1 ≤ S.card) →
   ∃ Z ⊆ S,Z.card = k ∧ ∀ z ∈ Z,f z ∉ Z
 | 0,_,_,_=>⟨∅, Finset.empty_subset _,rfl,fun _ h=>absurd h (Finset.notMem_empty _)⟩
 | k+1,S,hloop,hcard' => by
  classical
  have hcard : 3*k+1 ≤ S.card:=by rcases hcard' with h | h; exacts [by omega,h]
  have hne : S.Nonempty:=Finset.card_pos.mp (by omega)
  let outd : α → ℕ:=fun v=>if f v ∈ S then 1 else 0
  let ind : α → ℕ:=fun v=>(S.filter fun w=>f w = v).card
  have hout : ∑ v ∈ S,outd v ≤ S.card :=
   (_su (g:=fun _=>1) fun v _=>by dsimp [outd]; split_ifs <;> omega).trans
    (by simp)
  have hin : ∑ v ∈ S,ind v ≤ S.card:=by
   have heq : ∑ v ∈ S,ind v=(S.filter fun w=>f w ∈ S).card:=by
    have hfb:=Finset.card_eq_sum_card_fiberwise (f:=f) (s:=S.filter fun w=>f w ∈ S)
     (t:=S) (fun w hw=>(_mf.mp hw).2)
    rw [hfb]
    refine Finset.sum_congr rfl fun v hv=>congr_arg Finset.card ?_
    ext w; simp only [_mf]
    exact ⟨fun ⟨hw,hfw⟩ => ⟨⟨hw,hfw ▸ hv⟩, hfw⟩, fun ⟨⟨hw,_⟩, hfw⟩ => ⟨hw,hfw⟩⟩
   rw [heq]; exact _cf _ _
  have hsum : ∑ v ∈ S,(outd v + ind v) < ∑ _v ∈ S,3:=by
   rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
   have:=hne.card_pos; omega
  obtain ⟨v,hvS,hvdeg⟩ : ∃ v ∈ S,outd v + ind v≤2:=by
   by_contra! hall
   exact absurd (_su fun u hu=>hall u hu) (not_le.mpr hsum)
  let bad : Finset α := insert v ((if f v ∈ S then {f v} else ∅) ∪ S.filter fun w=>f w = v)
  have hbad : bad.card≤3:=by
   refine (Finset.card_insert_le _ _).trans ?_
   have hu:=_cu (if f v ∈ S then ({f v} : Finset α) else ∅)
    (S.filter fun w=>f w = v)
   have ho : (if f v ∈ S then ({f v} : Finset α) else ∅).card = outd v:=by
    dsimp [outd]; split_ifs <;> simp
   rw [ho] at hu; dsimp [ind] at hvdeg; omega
  let S' := S \ bad
  have hS'card : k=0 ∨ 3*(k - 1)+1 ≤ S'.card:=by
   have hs : S.card - bad.card ≤ S'.card:=Finset.le_card_sdiff bad S
   rcases k with _ | k'
   ·exact Or.inl rfl
   ·exact Or.inr (by simp only [Nat.add_sub_cancel]; omega)
  obtain ⟨Z', hZ'sub,hZ'card,hZ'ind⟩ :=
   exists_indep_one_aux f k S' (fun u hu=>hloop u (_ss hu)) hS'card
  have hvnotZ' : v ∉ Z' := fun hv =>
   (_ms.mp (hZ'sub hv)).2 (Finset.mem_insert_self _ _)
  refine ⟨insert v Z', Finset.insert_subset hvS (hZ'sub.trans _ss),
   by rw [Finset.card_insert_of_notMem hvnotZ', hZ'card], ?_⟩
  intro z hz hfz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  ·rcases Finset.mem_insert.mp hfz with hfv | hfv'
   ·exact hloop z hvS hfv
   ·have hm:=_ms.mp (hZ'sub hfv')
    exact hm.2 (Finset.mem_insert_of_mem
     (_ul _ (by rw [if_pos hm.1]; simp)))
  ·rcases Finset.mem_insert.mp hfz with hfv | hfv'
   ·have hm:=_ms.mp (hZ'sub hz')
    exact hm.2 (Finset.mem_insert_of_mem
     (_ur _ (_mf.mpr ⟨hm.1,hfv⟩)))
   ·exact hZ'ind z hz' hfv'
lemma exists_indep_one {α : Type*} (f : α → α) (k:ℕ) (S : Finset α)
  (hloop : ∀ v ∈ S,f v ≠ v) (hcard : 3*k ≤ S.card) :
  ∃ Z ⊆ S,Z.card = k ∧ ∀ z ∈ Z,f z ∉ Z :=
 exists_indep_one_aux f k S hloop (by omega)
lemma exists_indep_one_ceil {α : Type*} (f : α → α) (S : Finset α)
  (hloop : ∀ v ∈ S,f v ≠ v) :
  ∃ Z ⊆ S,Z.card=(S.card+2)/3 ∧ ∀ z ∈ Z,f z ∉ Z :=
 exists_indep_one_aux f ((S.card+2)/3) S hloop (by omega)
lemma exists_indep_two_aux {α : Type*} (f₁ f₂ : α → α) :
  ∀ (k:ℕ) (S : Finset α),(∀ v ∈ S,f₁ v ≠ v ∧ f₂ v ≠ v) →
   (k=0 ∨ 5*(k - 1)+1 ≤ S.card) →
   ∃ Z ⊆ S,Z.card = k ∧ ∀ z ∈ Z,f₁ z ∉ Z ∧ f₂ z ∉ Z
 | 0,_,_,_=>⟨∅, Finset.empty_subset _,rfl,fun _ h=>absurd h (Finset.notMem_empty _)⟩
 | k+1,S,hloop,hcard' => by
  classical
  have hcard : 5*k+1 ≤ S.card:=by rcases hcard' with h | h; exacts [by omega,h]
  have hne : S.Nonempty:=Finset.card_pos.mp (by omega)
  let out1 : α → ℕ:=fun v=>if f₁ v ∈ S then 1 else 0
  let out2 : α → ℕ:=fun v=>if f₂ v ∈ S then 1 else 0
  let in1 : α → ℕ:=fun v=>(S.filter fun w=>f₁ w = v).card
  let in2 : α → ℕ:=fun v=>(S.filter fun w=>f₂ w = v).card
  have ho : ∀ g : α → α, ∑ v ∈ S,(if g v ∈ S then 1 else 0) ≤ S.card:=fun g =>
   (_su (g:=fun _=>1) fun v _=>by split_ifs <;> omega).trans (by simp)
  have hi : ∀ g : α → α, ∑ v ∈ S,(S.filter fun w=>g w = v).card ≤ S.card:=fun g=>by
   have heq : ∑ v ∈ S,(S.filter fun w=>g w = v).card =
     (S.filter fun w=>g w ∈ S).card:=by
    have hfb:=Finset.card_eq_sum_card_fiberwise (f:=g) (s:=S.filter fun w=>g w ∈ S)
     (t:=S) (fun w hw=>(_mf.mp hw).2)
    rw [hfb]
    refine Finset.sum_congr rfl fun v hv=>congr_arg Finset.card ?_
    ext w; simp only [_mf]
    exact ⟨fun ⟨hw,hgw⟩ => ⟨⟨hw,hgw ▸ hv⟩, hgw⟩, fun ⟨⟨hw,_⟩, hgw⟩ => ⟨hw,hgw⟩⟩
   rw [heq]; exact _cf _ _
  have hsum : ∑ v ∈ S,(out1 v + out2 v + in1 v + in2 v) < ∑ _v ∈ S,5:=by
   simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
   have h1:=ho f₁; have h2:=ho f₂; have h3:=hi f₁; have h4:=hi f₂
   have:=hne.card_pos; dsimp [out1,out2,in1,in2]; omega
  obtain ⟨v,hvS,hvdeg⟩ : ∃ v ∈ S,out1 v + out2 v + in1 v + in2 v≤4:=by
   by_contra! hall
   exact absurd (_su fun u hu=>hall u hu) (not_le.mpr hsum)
  let o1 : Finset α := if f₁ v ∈ S then {f₁ v} else ∅
  let o2 : Finset α := if f₂ v ∈ S then {f₂ v} else ∅
  let i1 : Finset α := S.filter fun w=>f₁ w = v
  let i2 : Finset α := S.filter fun w=>f₂ w = v
  let bad : Finset α := insert v (o1 ∪ o2 ∪ i1 ∪ i2)
  have hbad : bad.card≤5:=by
   have hc1 : o1.card = out1 v:=by dsimp [o1,out1]; split_ifs <;> simp
   have hc2 : o2.card = out2 v:=by dsimp [o2,out2]; split_ifs <;> simp
   have hu1:=_cu (o1 ∪ o2 ∪ i1) i2
   have hu2:=_cu (o1 ∪ o2) i1
   have hu3:=_cu o1 o2
   have hins:=Finset.card_insert_le v (o1 ∪ o2 ∪ i1 ∪ i2)
   rw [← hc1,← hc2] at hvdeg
   have hvd : o1.card + o2.card + i1.card + i2.card≤4:=hvdeg
   change (insert v (o1 ∪ o2 ∪ i1 ∪ i2)).card≤5; omega
  let S' := S \ bad
  have hS'card : k=0 ∨ 5*(k - 1)+1 ≤ S'.card:=by
   have hs : S.card - bad.card ≤ S'.card:=Finset.le_card_sdiff bad S
   rcases k with _ | k'
   ·exact Or.inl rfl
   ·exact Or.inr (by simp only [Nat.add_sub_cancel]; omega)
  obtain ⟨Z', hZ'sub,hZ'card,hZ'ind⟩ :=
   exists_indep_two_aux f₁ f₂ k S' (fun u hu=>hloop u (_ss hu)) hS'card
  have hvnotZ' : v ∉ Z' := fun hv =>
   (_ms.mp (hZ'sub hv)).2 (Finset.mem_insert_self _ _)
  refine ⟨insert v Z', Finset.insert_subset hvS (hZ'sub.trans _ss),
   by rw [Finset.card_insert_of_notMem hvnotZ', hZ'card], ?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  ·constructor <;> intro hfz <;> rcases Finset.mem_insert.mp hfz with hfv | hfv'
   ·exact (hloop z hvS).1 hfv
   ·have hm:=_ms.mp (hZ'sub hfv')
    have : f₁ z ∈ o1:=by dsimp [o1]; rw [if_pos hm.1]; simp
    exact hm.2 (Finset.mem_insert_of_mem (by simp only [_un]; tauto))
   ·exact (hloop z hvS).2 hfv
   ·have hm:=_ms.mp (hZ'sub hfv')
    have : f₂ z ∈ o2:=by dsimp [o2]; rw [if_pos hm.1]; simp
    exact hm.2 (Finset.mem_insert_of_mem (by simp only [_un]; tauto))
  ·have hm:=_ms.mp (hZ'sub hz')
   constructor <;> intro hfz <;> rcases Finset.mem_insert.mp hfz with hfv | hfv'
   ·have : z ∈ i1:=_mf.mpr ⟨hm.1,hfv⟩
    exact hm.2 (Finset.mem_insert_of_mem (by simp only [_un]; tauto))
   ·exact (hZ'ind z hz').1 hfv'
   ·have : z ∈ i2:=_mf.mpr ⟨hm.1,hfv⟩
    exact hm.2 (Finset.mem_insert_of_mem (by simp only [_un]; tauto))
   ·exact (hZ'ind z hz').2 hfv'
lemma exists_indep_two {α : Type*} (f₁ f₂ : α → α) (k:ℕ) (S : Finset α)
  (hloop : ∀ v ∈ S,f₁ v ≠ v ∧ f₂ v ≠ v) (hcard : 5*k ≤ S.card) :
  ∃ Z ⊆ S,Z.card = k ∧ ∀ z ∈ Z,f₁ z ∉ Z ∧ f₂ z ∉ Z :=
 exists_indep_two_aux f₁ f₂ k S hloop (by omega)
lemma exists_indep_two_ceil {α : Type*} (f₁ f₂ : α → α) (S : Finset α)
  (hloop : ∀ v ∈ S,f₁ v ≠ v ∧ f₂ v ≠ v) :
  ∃ Z ⊆ S,Z.card=(S.card+4)/5 ∧ ∀ z ∈ Z,f₁ z ∉ Z ∧ f₂ z ∉ Z :=
 exists_indep_two_aux f₁ f₂ ((S.card+4)/5) S hloop (by omega)
end Combinatorics
section AsymptoticsF0
def F0 (N:ℕ) : ℕ :=
 (Finset.Ico 1 N).sup fun m=>m^((N - m)^2)
noncomputable def phi (N m : ℕ) : ℝ :=
 ((N - m : ℕ) : ℝ)^2*log (m:ℝ)
lemma pow_le_F0 {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
  m^((N - m)^2) ≤ F0 N :=
 Finset.le_sup (f:=fun k=>k^((N - k)^2)) (_mo.mpr ⟨hm1,hmN⟩)
lemma F0_pos {N : ℕ} (hN : 2 ≤ N) : 0 < F0 N :=
 lt_of_lt_of_le (by positivity : 0<1^((N - 1)^2)) (pow_le_F0 (le_refl 1) (by omega))
lemma phi_le_log_F0 {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
  phi N m ≤ log (F0 N : ℝ):=by
 have hle : ((m^((N - m)^2) : ℕ) : ℝ)≤(F0 N : ℝ):=Nat.cast_le.mpr (pow_le_F0 hm1 hmN)
 calc
  phi N m = log (((m^((N - m)^2) : ℕ) : ℝ)):=by simp [phi,Real.log_pow]
  _ ≤ log (F0 N : ℝ):=_le (by positivity) hle
lemma tendsto_log_nat : Tendsto (fun N : ℕ=>log (N:ℝ)) atTop atTop :=
 Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma tendsto_log_two_log_div_log :
  Tendsto (fun N : ℕ=>log (2*log (N:ℝ))/log (N:ℝ)) atTop (nhds 0):=by
 have h1 : Tendsto (fun x : ℝ=>log x / x) atTop (nhds 0) :=
  (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x=>by simp
 have h2 : Tendsto (fun x : ℝ=>2*(log (2*x)/(2*x))) atTop (nhds (2*0)) :=
  (h1.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) tendsto_id)).const_mul 2
 rw [mul_zero] at h2
 refine (h2.comp tendsto_log_nat).congr' ?_
 filter_upwards [tendsto_log_nat.eventually_gt_atTop 1] with N hN
 dsimp at hN ⊢; field_simp
lemma tendsto_pow_log_div_nat (k:ℕ) :
  Tendsto (fun N : ℕ=>log (N:ℝ)^k/(N:ℝ)) atTop (nhds 0):=by
 have h1 : Tendsto (fun x : ℝ=>log x ^ k / x) atTop (nhds 0) :=
  (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).congr fun x=>by simp
 exact h1.comp tendsto_natCast_atTop_atTop
lemma eventually_log_F0_ge : ∀ᶠ N : ℕ in atTop,(N:ℝ)^2*(log (N:ℝ) - log (2*log (N:ℝ)) - 1 -
   4*log (2*log (N:ℝ))/log (N:ℝ)) ≤ log (F0 N : ℝ):=by
 filter_upwards [tendsto_log_nat.eventually_gt_atTop 100,tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),(tendsto_pow_log_div_nat 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
  with N hL hrat hL2
 set L:=log (N:ℝ)
 have hNpos : (0:ℝ)<(N:ℝ):=by
  rcases Nat.eq_zero_or_pos N with rfl | h
  ·simp [L] at hL; linarith
  ·exact _np.mpr h
 have h2L : 0<2*L:=by linarith
 have hNL2 : 4*L^2<(N:ℝ):=by
  have:=(div_lt_iff₀ hNpos).mp hL2; linarith
 set m : ℕ:=Nat.floor ((N:ℝ)/(2*L))
 have hm_le : (m:ℝ)≤(N:ℝ)/(2*L):=Nat.floor_le (by positivity)
 have hm_gt : (N:ℝ)/(2*L) - 1<(m:ℝ):=Nat.sub_one_lt_floor _
 have hm_ge : (N:ℝ)/(2*L)*(1 - 1/L)≤(m:ℝ):=by
  have h1 : (1:ℝ)≤(N:ℝ)/(2*L^2):=by
   rw [one_le_div (by positivity)]; nlinarith
  have heq : (N:ℝ)/(2*L)*(1 - 1/L)=(N:ℝ)/(2*L) - (N:ℝ)/(2*L^2):=by
   field_simp
  linarith
 have hm1 : 1 ≤ m:=by
  have : (2:ℝ)≤(N:ℝ)/(2*L):=by rw [le_div_iff₀ h2L]; nlinarith
  exact_mod_cast (by linarith : (1:ℝ)≤(m:ℝ))
 have hmN : m < N:=by
  have : (m:ℝ)<(N:ℝ):=lt_of_le_of_lt hm_le (by rw [div_lt_iff₀ h2L]; nlinarith)
  exact_mod_cast this
 refine le_trans ?_ (phi_le_log_F0 hm1 hmN)
 have hlogm : L - log (2*L) - 2/L ≤ log (m:ℝ):=by
  have hx : 1/2≤1 - 1/L:=by
   have : 1/L≤1/2:=by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
   linarith
  have hxp : 0<1 - 1/L:=by linarith
  have h1 : log ((N:ℝ)/(2*L)*(1 - 1/L)) ≤ log (m:ℝ) :=
   _le (mul_pos (div_pos hNpos h2L) hxp) hm_ge
  rw [_lm (div_pos hNpos h2L).ne' hxp.ne', _ld hNpos.ne' h2L.ne'] at h1
  have h2:=Real.log_le_sub_one_of_pos (inv_pos.mpr hxp)
  rw [Real.log_inv] at h2
  have h3 : (1 - 1/L)⁻¹ - 1≤2/L:=by
   rw [sub_le_iff_le_add', inv_le_iff_one_le_mul₀ hxp]
   have hLne : L ≠ 0:=by linarith
   have hprod : (1+2/L)*(1 - 1/L)=1+(L - 2)/L^2:=by field_simp; ring
   rw [hprod]; linarith [show (0:ℝ)≤(L - 2)/L^2 from
    div_nonneg (by linarith) (sq_nonneg L)]
  linarith
 have hlog2L : 2 ≤ log (2*L):=by
  rw [Real.le_log_iff_exp_le h2L]
  have he:=Real.exp_one_lt_d9
  have hsq : exp 2=exp 1*exp 1:=by rw [← Real.exp_add]; norm_num
  nlinarith [_ep (1:ℝ)]
 have hlogm_nn : 0 ≤ L - log (2*L) - 2/L:=by
  have h1:=(div_lt_iff₀ (show (0:ℝ) < L by linarith)).mp hrat
  have h2 : 2/L≤1:=by rw [div_le_one (by linarith)]; linarith
  linarith
 have hnm2 : (N:ℝ)^2*(1 - 1/L)≤((N:ℝ) - (m:ℝ))^2:=by
  have hnm : (N:ℝ)*(1 - 1/(2*L))≤(N:ℝ) - (m:ℝ):=by
   have : (N:ℝ)*(1 - 1/(2*L))=(N:ℝ) - (N:ℝ)/(2*L):=by ring
   linarith
  have hnn : 0≤1 - 1/(2*L):=by
   have : 1/(2*L)≤1/2:=by rw [div_le_div_iff₀ h2L (by norm_num)]; linarith
   linarith
  have h1 : ((N:ℝ)*(1 - 1/(2*L)))^2≤((N:ℝ) - (m:ℝ))^2 :=
   pow_le_pow_left₀ (by positivity) hnm 2
  have hid : ((N:ℝ)*(1 - 1/(2*L)))^2 =
    (N:ℝ)^2*(1 - 1/L)+(N:ℝ)^2/(4*L^2):=by field_simp; ring
  linarith [show (0:ℝ)≤(N:ℝ)^2/(4*L^2) by positivity]
 dsimp [phi]
 calc
  (N:ℝ)^2*(L - log (2*L) - 1 - 4*log (2*L)/L)
   ≤ (N:ℝ)^2*(1 - 1/L)*(L - log (2*L) - 2/L):=by
    suffices h : L - log (2*L) - 1 - 4*log (2*L)/L ≤
      (1 - 1/L)*(L - log (2*L) - 2/L) by
     nlinarith [sq_nonneg (N:ℝ)]
    have heq : (1 - 1/L)*(L - log (2*L) - 2/L) =
      L - log (2*L) - 1+(log (2*L) - 2)/L+2/L^2:=by
     field_simp; ring
    rw [heq]
    have hpos1 : 0≤(log (2*L) - 2)/L:=div_nonneg (by linarith) (by linarith)
    have hpos2 : 0≤4*log (2*L)/L:=div_nonneg (by linarith) (by linarith)
    have hpos3 : 0≤2/L^2:=by positivity
    linarith
  _≤((N - m : ℕ) : ℝ)^2*(L - log (2*L) - 2/L) :=
    by rw [Nat.cast_sub hmN.le]; exact _lr hnm2 hlogm_nn
  _≤((N - m : ℕ) : ℝ)^2*log (m:ℝ) :=
    _ll hlogm (sq_nonneg _)
private lemma phi_le_of_ratio {N m : ℕ} (hNpos : (0:ℝ)<(N:ℝ))
  (hLpos : 0 < log (N:ℝ)) (hm1 : 1 ≤ m) (hmN : m < N) :
  let L:=log (N:ℝ)
  let c:=(m:ℝ)*L/(N:ℝ)
  phi N m≤(N:ℝ)^2*(L - log (2*L)+log (2*c) - 2*c+2*c*(log (2*L)/L) - 2*c * log (2*c)/L + c^2/L):=by
 intro L c
 have hmpos : (0:ℝ)<(m:ℝ):=_np.mpr hm1
 have hcpos : 0 < c:=by positivity
 have hm_eq : (m:ℝ)=c*(N:ℝ)/L:=by
  have : L ≠ 0:=hLpos.ne'; dsimp [c]; field_simp
 have hlogm : log (m:ℝ)=L - log (2*L)+log (2*c):=by
  have : (m:ℝ)=(N:ℝ)/(2*L)*(2*c):=by rw [hm_eq]; field_simp
  rw [this,_lm (by positivity) (by positivity),_ld hNpos.ne' (by positivity)]
 have hlogm_le : log (m:ℝ) ≤ L:=_le hmpos (Nat.cast_le.mpr hmN.le)
 have hsub : ((N - m : ℕ) : ℝ)=(N:ℝ)*(1 - c / L):=by
  rw [Nat.cast_sub hmN.le,hm_eq]; field_simp
 dsimp [phi]; rw [hsub]
 rw [show ((N:ℝ)*(1 - c / L))^2*log (m:ℝ) =
  (N:ℝ)^2*((1 - 2*c / L)*log (m:ℝ)+(c / L)^2*log (m:ℝ)) by ring]
 refine _ll ?_ (sq_nonneg (N:ℝ))
 have hcsq : (c / L)^2*log (m:ℝ) ≤ c^2/L :=
  (_ll hlogm_le (sq_nonneg _)).trans
   (le_of_eq (by have : L ≠ 0:=hLpos.ne'; field_simp))
 have hlin : (1 - 2*c / L)*log (m:ℝ) =
   L - log (2*L)+log (2*c) - 2*c +
   2*c*(log (2*L)/L) - 2*c * log (2*c)/L:=by
  have : L ≠ 0:=hLpos.ne'; rw [hlogm]; field_simp; ring
 linarith
private lemma neg_mul_log_le_one {u : ℝ} (hu : 0 < u) : -u * log u≤1:=by
 rcases le_or_gt u 1 with hu1 | hu1
 ·have h1:=Real.log_le_sub_one_of_pos (one_div_pos.mpr hu)
  rw [one_div,Real.log_inv] at h1
  have h2:=_ll h1 hu.le
  rw [mul_sub,mul_inv_cancel₀ hu.ne', mul_one] at h2; linarith
 ·nlinarith [_ln hu1.le]
private lemma log_le_half_sub_two {u : ℝ} (hu : 10 ≤ u) : log u ≤ u/2 - 2:=by
 have hsu : (3:ℝ) < Real.sqrt u:=by rw [Real.lt_sqrt (by norm_num)]; linarith
 have h1:=Real.log_le_sub_one_of_pos (show 0 < Real.sqrt u/3 by positivity)
 rw [_ld (by positivity) (by norm_num)] at h1
 have hlog3 : log 3<6/5:=by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have:=Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤6/5) 4
  simp [Finset.sum_range_succ,Nat.factorial] at this; linarith
 have h2 : log u=2*log (Real.sqrt u):=by
  rw [Real.log_sqrt (by linarith)]; ring
 have hsq : Real.sqrt u * Real.sqrt u = u:=Real.mul_self_sqrt (by linarith)
 nlinarith [sq_nonneg (Real.sqrt u - 2)]
private lemma log_nine_tenths_bound : log (9/10 : ℝ)+1/10 ≤ -(1/200):=by
 rw [show log (9/10 : ℝ) = -log (10/9) by rw [← Real.log_inv]; norm_num]
 suffices h : exp (21/200)≤10/9 by
  have:=_le (_ep _) h; rw [Real.log_exp] at this; linarith
 have hb:=Real.exp_bound (x:=(21/200 : ℝ)) (by norm_num) (n:=3) (by norm_num)
 rw [abs_le] at hb
 simp [Finset.sum_range_succ,Nat.factorial,abs_of_pos] at hb; linarith
private lemma log_eleven_tenths_bound : log (11/10 : ℝ) - 1/10 ≤ -(1/250):=by
 suffices h : (11/10 : ℝ) ≤ exp (24/250) by
  have:=_le (by norm_num) h; rw [Real.log_exp] at this; linarith
 have:=Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤24/250) 3
 simp [Finset.sum_range_succ,Nat.factorial] at this; linarith
private lemma log_ten_gt : (22/10 : ℝ) < log 10:=by
 rw [Real.lt_log_iff_exp_lt (by norm_num)]
 have h1 : exp (11/10)<31/10:=by
  have hhalf : exp (11/20 : ℝ)<175/100:=by
   have hb:=Real.exp_bound (x:=(11/20 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num) (n:=5) (by norm_num)
   rw [abs_of_pos (by norm_num : (0:ℝ)<11/20),abs_le] at hb
   simp [Finset.sum_range_succ,Nat.factorial] at hb; norm_num at hb; linarith
  have hsq : exp (11/10 : ℝ)=exp (11/20)*exp (11/20):=by
   rw [← Real.exp_add]; norm_num
  nlinarith [_ep (11/20 : ℝ)]
 have hsq : exp (22/10)=exp (11/10)*exp (11/10):=by
  rw [← Real.exp_add]; norm_num
 nlinarith [_ep (11/10 : ℝ)]
private lemma phi_gap_hi {N m : ℕ} (hNpos : (0:ℝ)<(N:ℝ))
  (hL : 100000 < log (N:ℝ))
  (hrat : log (2*log (N:ℝ))/log (N:ℝ)<1/40000)
  (hF0 : (N:ℝ)^2*(log (N:ℝ) - log (2*log (N:ℝ)) - 1 -
   4*log (2*log (N:ℝ))/log (N:ℝ)) ≤ log (F0 N : ℝ))
  (hpart4 : ∀ k : ℕ,5*(N:ℝ)/log (N:ℝ)≤(k:ℝ) → k ≤ N/3 →
   phi N k - log (F0 N : ℝ) ≤ -(1/2)*(k:ℝ)*(N:ℝ)*log (N:ℝ))
  (hm : 11/20*(N:ℝ)/log (N:ℝ)<(m:ℝ)) (hmN : m < N) :
  phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2:=by
 set L:=log (N:ℝ)
 have hLpos : 0 < L:=by linarith only [hL]
 have herr : 4*log (2*L)/L<1/10000:=by
  rw [mul_div_assoc]; linarith only [hrat]
 rcases le_or_gt (m:ℝ) (5*(N:ℝ)/L) with hm5 | hm5
 ·have hm1 : 1 ≤ m:=by
   rcases Nat.eq_zero_or_pos m with rfl | h
   ·simp at hm; linarith [show (0:ℝ)<11/20*(N:ℝ)/L by positivity]
   ·exact h
  have hp:=phi_le_of_ratio hNpos hLpos hm1 hmN
  dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ)
  have hc_lo : 11/20 < c:=by
   dsimp [c]; rw [lt_div_iff₀ hNpos]; linarith only [(div_lt_iff₀ hLpos).mp hm]
  have hc_hi : c≤5:=by
   dsimp [c]; rw [div_le_iff₀ hNpos]; linarith only [(le_div_iff₀ hLpos).mp hm5]
  have hmono : log (2*c) - 2*c ≤ log (11/10) - 11/10:=by
   have h1:=Real.log_le_sub_one_of_pos (show 0<(2*c)/(11/10) by positivity)
   rw [_ld (by positivity) (by norm_num)] at h1; linarith only [h1,hc_lo]
  have he1 : 2*c*(log (2*L)/L)≤1/4000:=by
   have hrl : 0 ≤ log (2*L)/L :=
    div_nonneg (_ln (by linarith only [hL])) hLpos.le
   nlinarith only [hc_hi,hc_lo,hrat,hrl]
  have he2 : 0≤2*c * log (2*c)/L :=
   div_nonneg (mul_nonneg (by linarith only [hc_lo])
    (_ln (by linarith only [hc_lo]))) hLpos.le
  have he3 : c^2/L≤1/4000:=by
   have hc25 : c^2≤5^2:=pow_le_pow_left₀ (by linarith only [hc_lo]) hc_hi 2
   rw [div_le_iff₀ hLpos]; linarith only [hc25,hL]
  have hcore : L - log (2*L)+log (2*c) - 2*c+2*c*(log (2*L)/L) - 2*c * log (2*c)/L + c^2/L -
    (L - log (2*L) - 1 - 4*log (2*L)/L) ≤ -(1/300):=by
   linarith only [hmono,he1,he2,he3,herr,log_eleven_tenths_bound]
  have hm2:=_ll hcore (sq_nonneg (N:ℝ))
  have hd:=sub_le_sub hp hF0
  rw [← mul_sub] at hd
  exact (hd.trans hm2).trans (le_of_eq (by ring))
 ·rcases le_or_gt m (N/3) with hm3 | hm3
  ·have h4:=hpart4 m hm5.le hm3
   have h5N : (5:ℝ)*(N:ℝ)^2≤(m:ℝ)*(N:ℝ)*L:=by
    have h1:=(div_lt_iff₀ hLpos).mp hm5
    have h2:=_lr h1.le hNpos.le
    linarith only [h2,show 5*(N:ℝ)*(N:ℝ)=5*(N:ℝ)^2 by ring,
     show (m:ℝ)*L*(N:ℝ)=(m:ℝ)*(N:ℝ)*L by ring]
   linarith only [h4,h5N,sq_nonneg (N:ℝ)]
  ·have hnm : ((N - m : ℕ) : ℝ)≤2/3*(N:ℝ):=by
    rw [Nat.cast_sub hmN.le]
    have h3m : N≤3*m:=by omega
    have h3mr : (N:ℝ)≤3*(m:ℝ):=by exact_mod_cast h3m
    linarith only [h3mr]
   have hphi_49 : phi N m≤4/9*(N:ℝ)^2*L:=by
    have h1 : ((N - m : ℕ) : ℝ)^2≤4/9*(N:ℝ)^2:=by
     have hp:=pow_le_pow_left₀ (_nc (α := ℝ) _) hnm 2
     linarith only [hp,show (2/3*(N:ℝ))^2=4/9*(N:ℝ)^2 by ring]
    have h2 : log (m:ℝ) ≤ L:=by
     rcases Nat.eq_zero_or_pos m with rfl | hmpos
     ·simp; linarith only [hLpos]
     ·exact _le (_np.mpr hmpos) (Nat.cast_le.mpr hmN.le)
    rcases le_or_gt (log (m:ℝ)) 0 with hneg | hpos
    ·have h0 : phi N m≤0:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
     have hnn : 0≤4/9*(N:ℝ)^2*L:=by positivity
     linarith only [h0,hnn]
    ·have hm2:=mul_le_mul h1 h2 hpos.le (by positivity)
     dsimp [phi]; linarith only [hm2]
   have hF0' : 1/2*(N:ℝ)^2*L ≤ log (F0 N : ℝ):=by
    have h1 : log (2*L)<1/40000*L:=(div_lt_iff₀ hLpos).mp hrat
    have hcore : 1/2*L ≤ L - log (2*L) - 1 - 4*log (2*L)/L:=by
     linarith only [h1,herr,hL]
    have hm2:=_ll hcore (sq_nonneg (N:ℝ))
    linarith only [hm2,hF0,
     show (N:ℝ)^2*(1/2*L)=1/2*(N:ℝ)^2*L by ring]
   have hN2L : (N:ℝ)^2*100000≤(N:ℝ)^2*L :=
    _ll hL.le (sq_nonneg (N:ℝ))
   linarith only [hphi_49,hF0', hN2L,sq_nonneg (N:ℝ)]
lemma eventually_phi_gaps : ∀ᶠ N : ℕ in atTop,
  let L:=log (N:ℝ)
  (∀ m : ℕ,1 ≤ m → (m:ℝ)<9/20*(N:ℝ)/L →
   phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
  (∀ m : ℕ,1 ≤ m → (m:ℝ)≤(N:ℝ)/(10*L) →
   phi N m - log (F0 N : ℝ) ≤
    -(1/5)*(N:ℝ)^2*log ((N:ℝ)/((m:ℝ)*L))) ∧
  (∀ m : ℕ,11/20*(N:ℝ)/L<(m:ℝ) → m < N →
   phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
  (∀ m : ℕ,5*(N:ℝ)/L≤(m:ℝ) → m ≤ N/3 →
   phi N m - log (F0 N : ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*L):=by
 filter_upwards [eventually_log_F0_ge,tendsto_log_nat.eventually_gt_atTop 100000,tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/40000))]
  with N hF0 hL hrat
 dsimp only at hF0 hL hrat ⊢
 set L:=log (N:ℝ)
 have hN1 : 1 ≤ N:=by
  rcases Nat.eq_zero_or_pos N with rfl | h
  ·simp [L] at hL; linarith
  ·exact h
 have hNpos : (0:ℝ)<(N:ℝ):=_np.mpr hN1
 have hLpos : 0 < L:=by linarith
 have herr : 4*log (2*L)/L<1/10000:=by rw [mul_div_assoc]; linarith
 have hlog2 : log 2<7/10:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hrat_nn : 0 ≤ log (2*L)/L:=div_nonneg (_ln (by linarith)) hLpos.le
 have hpart4 : ∀ m : ℕ,5*(N:ℝ)/L≤(m:ℝ) → m ≤ N/3 →
   phi N m - log (F0 N : ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*L:=by
  intro m hm hm3
  have hm1 : 1 ≤ m:=by
   rcases Nat.eq_zero_or_pos m with rfl | h
   ·simp at hm; linarith [show (0:ℝ)<5*(N:ℝ)/L by positivity]
   ·exact h
  have hmN : m < N:=by omega
  have hp:=phi_le_of_ratio hNpos hLpos hm1 hmN
  dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ)
  have hc5 : 5 ≤ c:=by dsimp [c]; rw [le_div_iff₀ hNpos]; linarith [(div_le_iff₀ hLpos).mp hm]
  have hcL : c ≤ L/3:=by
   dsimp [c]; rw [div_le_div_iff₀ hNpos (by norm_num)]
   have : (3:ℝ)*(m:ℝ)≤(N:ℝ):=by exact_mod_cast (show 3*m ≤ N by omega)
   nlinarith
  have hg : log (2*c) ≤ c - 2:=by
   linarith [log_le_half_sub_two (u:=2*c) (by linarith)]
  have he1 : 2*c*(log (2*L)/L) ≤ c/1000:=by nlinarith
  have he2 : 0≤2*c * log (2*c)/L :=
   div_nonneg (by nlinarith [_ln (show (1:ℝ)≤2*c by linarith)]) hLpos.le
  have he3 : c^2/L ≤ c/3:=by rw [div_le_iff₀ hLpos]; nlinarith
  have hcore : L - log (2*L)+log (2*c) - 2*c+2*c*(log (2*L)/L) - 2*c * log (2*c)/L + c^2/L -
    (L - log (2*L) - 1 - 4*log (2*L)/L) ≤ -(1/2)*c:=by linarith
  have hm2:=_ll hcore (sq_nonneg (N:ℝ))
  have heq : (N:ℝ)^2*(-(1/2)*c) = -(1/2)*(m:ℝ)*(N:ℝ)*L:=by
   dsimp [c]; field_simp
  linarith
 refine ⟨?_, ?_, ?_,hpart4⟩
 ·intro m hm1 hm
  have hmN : m < N:=Nat.cast_lt.mp
   (lt_of_lt_of_le hm (by rw [div_le_iff₀ hLpos]; nlinarith))
  have hp:=phi_le_of_ratio hNpos hLpos hm1 hmN
  dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ)
  have hcpos : 0 < c:=by positivity
  have hc : c<9/20:=by
   dsimp [c]; rw [div_lt_iff₀ hNpos]; linarith [(lt_div_iff₀ hLpos).mp hm]
  have hmono : log (2*c) - 2*c ≤ log (9/10) - 9/10:=by
   have h1:=Real.log_le_sub_one_of_pos (show 0<(2*c)/(9/10) by positivity)
   rw [_ld (by positivity) (by norm_num)] at h1; linarith
  have he1 : 2*c*(log (2*L)/L)≤1/4000:=by nlinarith
  have he2 : -(2*c * log (2*c)/L)≤1/10000:=by
   rw [← neg_div,div_le_iff₀ hLpos]
   have:=neg_mul_log_le_one (show 0<2*c by positivity); linarith
  have he3 : c^2/L≤1/10000:=by rw [div_le_iff₀ hLpos]; nlinarith
  have hcore : L - log (2*L)+log (2*c) - 2*c+2*c*(log (2*L)/L) - 2*c * log (2*c)/L + c^2/L -
    (L - log (2*L) - 1 - 4*log (2*L)/L) ≤ -(1/300):=by
   linarith [log_nine_tenths_bound]
  have hm2:=_ll hcore (sq_nonneg (N:ℝ))
  linarith
 ·intro m hm1 hm
  have hmN : m < N:=Nat.cast_lt.mp
   (lt_of_le_of_lt hm (by rw [div_lt_iff₀ (by positivity)]; nlinarith))
  have hp:=phi_le_of_ratio hNpos hLpos hm1 hmN
  dsimp only at hp
  set c:=(m:ℝ)*L/(N:ℝ)
  have hcpos : 0 < c:=by positivity
  have hc : c≤1/10:=by
   dsimp [c]; rw [div_le_iff₀ hNpos]
   have:=(le_div_iff₀ (show (0:ℝ)<10*L by positivity)).mp hm; linarith
  rw [show (N:ℝ)/((m:ℝ)*L)=c⁻¹ by dsimp [c]; rw [inv_div]]
  have hcinv : 10 ≤ c⁻¹ := by
   rw [show (10:ℝ)=(1/10 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hcpos hc
  have hlogc : (22/10 : ℝ) ≤ log c⁻¹ :=
   log_ten_gt.le.trans (_le (by norm_num) hcinv)
  have hlog2c : log (2*c)=log 2 - log c⁻¹ := by
   rw [_lm (by norm_num) hcpos.ne', Real.log_inv]; ring
  have he1 : 2*c*(log (2*L)/L)≤1/4000:=by nlinarith
  have he2 : -(2*c * log (2*c)/L)≤1/1000:=by
   rw [← neg_div,div_le_iff₀ hLpos]
   have:=neg_mul_log_le_one (show 0<2*c by positivity); linarith
  have he3 : c^2/L≤1/1000:=by rw [div_le_iff₀ hLpos]; nlinarith
  have hcore : L - log (2*L)+log (2*c) - 2*c+2*c*(log (2*L)/L) - 2*c * log (2*c)/L + c^2/L -
    (L - log (2*L) - 1 - 4*log (2*L)/L) ≤ -(1/5)*log c⁻¹ := by
   have : log (2*c) - 2*c - (-(1/5)*log c⁻¹) ≤ -(106/100):=by linarith
   linarith
  have hm2:=_ll hcore (sq_nonneg (N:ℝ))
  linarith
 ·exact fun m hm hmN=>phi_gap_hi hNpos hL hrat hF0 hpart4 hm hmN
end AsymptoticsF0
section LargeM
noncomputable def allSemigroups (N:ℕ) : Finset (Fin N → Fin N → Fin N) :=
 letI:=Classical.decPred (@Assoc N)
 Finset.univ.filter Assoc
def IsMulIndep {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Prop :=
 ∀ x ∈ A, ∀ y ∈ A,op x y ∉ A
noncomputable def maxIndepCard {N : ℕ} (op : Fin N → Fin N → Fin N) : ℕ :=
 letI:=Classical.decPred (IsMulIndep op)
 ((Finset.univ : Finset (Fin N)).powerset.filter (IsMulIndep op)).sup Finset.card
lemma exists_maxIndep {N : ℕ} (op : Fin N → Fin N → Fin N) :
  ∃ A : Finset (Fin N),IsMulIndep op A ∧ A.card = maxIndepCard op:=by
 classical
 let fam:=((Finset.univ : Finset (Fin N)).powerset.filter (IsMulIndep op))
 have hne : fam.Nonempty:=⟨∅, _mf.mpr
  ⟨Finset.empty_mem_powerset _,fun _ h=>absurd h (Finset.notMem_empty _)⟩⟩
 obtain ⟨A,hA,hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
 exact ⟨A,(_mf.mp hA).2,hsup.symm⟩
lemma card_le_maxIndepCard {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (hA : IsMulIndep op A) : A.card ≤ maxIndepCard op:=by
 classical
 exact Finset.le_sup (f:=Finset.card)
  (_mf.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),hA⟩)
def Dε : ℕ:=10^30
noncomputable def epsR : ℝ:=1/(10:ℝ)^30
lemma epsR_pos : 0 < epsR:=by unfold epsR; positivity
def leftHit {N : ℕ} (op : Fin N → Fin N → Fin N) (g : Fin N)
  (R : Finset (Fin N)) : Finset (Fin N) :=
 R.filter fun z => ∃ y ∈ R,y ≠ z ∧ op g y = z
def rightHit {N : ℕ} (op : Fin N → Fin N → Fin N) (g : Fin N)
  (R : Finset (Fin N)) : Finset (Fin N) :=
 R.filter fun z => ∃ y ∈ R,y ≠ z ∧ op y g = z
lemma mem_compl_or_leftHit_or_self {N : ℕ} (op : Fin N → Fin N → Fin N)
  (R : Finset (Fin N)) {x y : Fin N} (_hx : x ∈ R) (hy : y ∈ R) :
  op x y ∈ Rᶜ ∪ leftHit op x R ∪ {y}:=by
 classical
 by_cases hR : op x y ∈ R
 ·by_cases heq : y = op x y
  ·exact _ur _ (Finset.mem_singleton.mpr heq.symm)
  ·refine _ul _ (_ur _ ?_)
   simp only [leftHit,_mf]
   exact ⟨hR,y,hy,heq,rfl⟩
 ·exact _ul _ (_ul _ (Finset.mem_compl.mpr hR))
abbrev CompStep (N:ℕ):=Fin N × Finset (Fin N) × (Fin N → Fin N) × (Fin N → Fin N)
def ValidSteps {N : ℕ} (op : Fin N → Fin N → Fin N) (K:ℕ) :
  Finset (Fin N) → List (CompStep N) → Finset (Fin N) → Prop
 | R,[],R_end=>R_end = R ∧ ∀ g : Fin N,(leftHit op g R).card<3*K
 | R,(g,Z,row,col) :: rest,R_end =>
   Z ⊆ R ∧ Z.card = K ∧ row = op g ∧ col=(fun a=>op a g) ∧
   (∀ z ∈ Z, ∃ y ∈ R \ Z,op g y = z) ∧ ValidSteps op K (R \ Z) rest R_end
lemma exists_validSteps {N : ℕ} (op : Fin N → Fin N → Fin N) {K : ℕ} (hK : 1 ≤ K) :
  ∀ R : Finset (Fin N), ∃ (steps : List (CompStep N)) (R_end : Finset (Fin N)),ValidSteps op K R steps R_end ∧ R_end ⊆ R ∧ steps.length * K + R_end.card = R.card:=by
 classical
 intro R
 induction hn : R.card using Nat.strong_induction_on generalizing R with
 | _ n ih =>
  classical
  by_cases hex : ∃ g : Fin N,3*K≤(leftHit op g R).card
  ·obtain ⟨g,hg⟩ := hex
   have hf_all : ∀ z : Fin N, ∃ y : Fin N,z ∈ leftHit op g R → y ∈ R ∧ y ≠ z ∧ op g y = z:=fun z=>by
    by_cases h : ∃ y ∈ R,y ≠ z ∧ op g y = z
    ·rcases h with ⟨y,hy⟩; exact ⟨y,fun _=>hy⟩
    ·exact ⟨z,fun hz=>absurd (_mf.mp hz).2 h⟩
   choose f hf using hf_all
   obtain ⟨Z,hZsub,hZcard,hZind⟩ :=
    exists_indep_one f K (leftHit op g R) (fun z hz=>(hf z hz).2.1) hg
   have hZR : Z ⊆ R:=hZsub.trans (_fs _ _)
   have hcard' : (R \ Z).card = n - K:=by
    rw [_cs hZR,hn,hZcard]
   have hlt_n : n - K < n:=by have:=_cc hZR; omega
   obtain ⟨rest,R_end,hv,hsub,hlen⟩ := ih (n - K) hlt_n (R \ Z) hcard'
   refine ⟨(g,Z,fun z=>op g z,fun u=>op u g) :: rest,R_end,⟨hZR,hZcard,rfl,rfl,fun z hz =>
     ⟨f z,_ms.mpr ⟨(hf z (hZsub hz)).1,hZind z hz⟩, (hf z (hZsub hz)).2.2⟩, hv⟩,
    hsub.trans _ss, ?_⟩
   ·simp only [List.length_cons]
    have hsd : (R \ Z).card + K = R.card:=by
     rw [_cs hZR,hZcard]
     have : K ≤ R.card:=hZcard ▸ _cc hZR
     omega
    rw [← hn]; nlinarith
  ·push Not at hex
   exact ⟨[],R,⟨rfl,fun x=>hex x⟩, Finset.Subset.rfl,by simp [hn]⟩
lemma eq_of_validSteps {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂) {K : ℕ} :
  ∀ {R R₁ R₂ : Finset (Fin N)} {steps : List (CompStep N)},ValidSteps op₁ K R steps R₁ → ValidSteps op₂ K R steps R₂ →
   (∀ x ∈ R₁, ∀ y ∈ R₁, op₁ x y = op₂ x y) →
   R₁ = R₂ ∧ (∀ x ∈ R, ∀ y ∈ R₁, op₁ x y = op₂ x y)∧((∀ c : Fin N, ∀ u ∈ R₁, op₁ c u = op₂ c u) → ∀ a : Fin N, ∀ y ∈ R,op₁ a y = op₂ a y)
 | R,R₁, R₂, [],hv₁, hv₂, hagree=>by
  rcases hv₁ with ⟨rfl,_⟩; rcases hv₂ with ⟨rfl,_⟩
  exact ⟨rfl,hagree,fun hall a y hy=>hall a y hy⟩
 | R,R₁, R₂, (g,Z,row,col) :: rest,hv₁, hv₂, hagree=>by
  rcases hv₁ with ⟨_,_,hrow₁, hcol₁, hwit₁, hrest₁⟩
  rcases hv₂ with ⟨_,_,hrow₂, hcol₂, _,hrest₂⟩
  obtain ⟨hReq,hphase1,hphase2⟩ := eq_of_validSteps ha₁ ha₂ hrest₁ hrest₂ hagree
  have hp1 : ∀ x ∈ R, ∀ y ∈ R₁, op₁ x y = op₂ x y:=by
   intro x hx y hy
   by_cases hxZ : x ∈ Z
   ·obtain ⟨w,hw,hgw⟩ := hwit₁ x hxZ
    have hgw₂ : op₂ g w = x:=by rw [← hrow₂, hrow₁, hgw]
    calc
     op₁ x y = op₁ (op₁ g w) y:=by rw [hgw]
     _ = op₁ g (op₁ w y):=ha₁ g w y
     _ = op₂ g (op₁ w y):=by rw [← hrow₁, hrow₂]
     _ = op₂ g (op₂ w y):=by rw [hphase1 w hw y hy]
     _ = op₂ (op₂ g w) y:=(ha₂ g w y).symm
     _ = op₂ x y:=by rw [hgw₂]
   ·exact hphase1 x (_ms.mpr ⟨hx,hxZ⟩) y hy
  refine ⟨hReq,hp1,fun hall a y hy => ?_⟩
  by_cases hyZ : y ∈ Z
  ·obtain ⟨w,hw,hgw⟩ := hwit₁ y hyZ
   have hgw₂ : op₂ g w = y:=by rw [← hrow₂, hrow₁, hgw]
   have hcol_eq : op₁ a g = op₂ a g:=congr_fun (hcol₁.symm.trans hcol₂) a
   calc
    op₁ a y = op₁ a (op₁ g w):=by rw [hgw]
    _ = op₁ (op₁ a g) w:=(ha₁ a g w).symm
    _ = op₂ (op₁ a g) w:=hphase2 hall (op₁ a g) w hw
    _ = op₂ (op₂ a g) w:=by rw [hcol_eq]
    _ = op₂ a (op₂ g w):=ha₂ a g w
    _ = op₂ a y:=by rw [hgw₂]
  ·exact hphase2 hall a y (_ms.mpr ⟨hy,hyZ⟩)
lemma op_eq_of_validSteps_univ {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂) {K : ℕ} {R₁ R₂ : Finset (Fin N)}
  {steps : List (CompStep N)}
  (hv₁ : ValidSteps op₁ K Finset.univ steps R₁)
  (hv₂ : ValidSteps op₂ K Finset.univ steps R₂)
  (hagree : ∀ x ∈ R₁, ∀ y ∈ R₁, op₁ x y = op₂ x y) : op₁ = op₂ := by
 obtain ⟨_,hp1,hp2⟩ := eq_of_validSteps ha₁ ha₂ hv₁ hv₂ hagree
 exact funext fun a=>funext fun b =>
  hp2 (fun c u hu=>hp1 c (_mu c) u hu) a b (_mu b)
lemma card_compSteps_len_le (N t : ℕ) :
  Fintype.card (Fin t → CompStep N)≤(N*2^N * N^(2*N))^t:=by
 have hstep : Fintype.card (CompStep N)=N*2^N * N^(2*N):=by
  simp only [CompStep,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun]
  rw [two_mul,pow_add]; ring
 rw [Fintype.card_fun,Fintype.card_fin,hstep]
lemma card_small_subsets_le (N s : ℕ) :
  ((Finset.univ : Finset (Finset (Fin N))).filter fun E=>E.card ≤ s).card ≤
   (N+1)^s:=by
 classical
 let decode : (Fin s → Option (Fin N)) → Finset (Fin N):=fun f =>
  (Finset.univ.image f).biUnion fun o=>match o with | none => ∅ | some x=>{x}
 have hsurj : ((Finset.univ : Finset (Finset (Fin N))).filter fun E=>E.card ≤ s) ⊆
   Finset.univ.image decode:=by
  intro E hE
  have hEs : E.card ≤ s:=(_mf.mp hE).2
  let l:=E.toList
  have hlen : l.length ≤ s:=by simpa [l] using hEs
  let f : Fin s → Option (Fin N):=fun i=>l[i.1]?
  refine _mi.mpr ⟨f,_mu _, ?_⟩
  ext x
  simp only [decode,Finset.mem_biUnion,_mi,_mu,true_and]
  constructor
  ·rintro ⟨o,⟨i,rfl⟩, hxo⟩
   cases hfi : f i with
   | none=>simp [hfi] at hxo
   | some y =>
    simp only [hfi,Finset.mem_singleton] at hxo
    have hmem : x ∈ l:=List.mem_of_getElem? (hxo ▸ hfi)
    exact Finset.mem_toList.mp hmem
  ·intro hx
   have hxl : x ∈ l:=Finset.mem_toList.mpr hx
   obtain ⟨idx,hidx,hget⟩ := List.getElem_of_mem hxl
   refine ⟨some x,⟨⟨idx,by omega⟩, ?_⟩, Finset.mem_singleton_self x⟩
   simp [f,List.getElem?_eq_getElem hidx,hget]
 calc
  ((Finset.univ : Finset (Finset (Fin N))).filter fun E=>E.card ≤ s).card
   ≤ (Finset.univ.image decode).card:=_cc hsurj
  _≤(Finset.univ : Finset (Fin s → Option (Fin N))).card:=_ci
  _=(N+1)^s:=by simp [Fintype.card_option]
lemma card_leftHit_family_le {N : ℕ} (S : Finset (Fin N → Fin N → Fin N))
  (R : Finset (Fin N)) (K:ℕ)
  (hsmall : ∀ op ∈ S, ∀ x : Fin N,(leftHit op x R).card≤3*K) :
  (S.image (fun op : Fin N → Fin N → Fin N=>fun x : Fin N=>leftHit op x R)).card ≤
   (N+1)^(3*K * N):=by
 let small:=(Finset.univ : Finset (Finset (Fin N))).filter fun E=>E.card≤3*K
 have h1:=card_image_restrict_le S Finset.univ
  (fun op x=>leftHit op x R) (fun _=>small) ((N+1)^(3*K))
  (fun op hop x _=>_mf.mpr ⟨_mu _,hsmall op hop x⟩)
  (fun _ _=>card_small_subsets_le N (3*K))
 let e : ({x // x ∈ (Finset.univ : Finset (Fin N))} → Finset (Fin N)) ≃
   (Fin N → Finset (Fin N)) :=
  {toFun:=fun f x=>f ⟨x,_mu x⟩
   invFun:=fun f x=>f x.1
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl }
 have heq : S.image (fun op=>fun x : Fin N=>leftHit op x R) =
   (S.image fun op=>fun x : {x // x ∈ (Finset.univ : Finset (Fin N))} =>
    leftHit op x.1 R).image e:=by rw [Finset.image_image]; rfl
 rw [heq,Finset.card_image_of_injective _ e.injective]
 exact h1.trans (by rw [Finset.card_univ,Fintype.card_fin,← pow_mul])
lemma card_fiber_basic_le {N K : ℕ} (F : Finset (Fin N → Fin N → Fin N))
  (steps : List (CompStep N)) (R : Finset (Fin N)) (E : Fin N → Finset (Fin N))
  (hF : ∀ op ∈ F,Assoc op ∧ ValidSteps op K Finset.univ steps R∧(∀ x,leftHit op x R = E x))
  (hE : ∀ x,(E x).card≤3*K) :
  F.card≤(Rᶜ.card+3*K+1)^(R.card^2):=by
 let I:=R ×ˢ R
 let P : Fin N × Fin N → Finset (Fin N):=fun p=>Rᶜ ∪ E p.1 ∪ {p.2}
 have hB : ∀ p ∈ I,(P p).card ≤ Rᶜ.card+3*K+1:=fun p _=>by
  have h1:=_cu (Rᶜ ∪ E p.1) {p.2}
  have h2:=_cu Rᶜ (E p.1)
  have h3:=hE p.1
  rw [Finset.card_singleton] at h1; dsimp only [P]; omega
 calc
  F.card ≤ ∏ _p ∈ I,(Rᶜ.card+3*K+1):=by
    refine card_le_prod_of_palette F I (fun op p=>op p.1 p.2) P _
     (fun op₁ h₁ op₂ h₂ hag=>op_eq_of_validSteps_univ (hF op₁ h₁).1 (hF op₂ h₂).1
      (hF op₁ h₁).2.1 (hF op₂ h₂).2.1
      (fun x hx y hy=>hag (x,y) (_mp.mpr ⟨hx,hy⟩)))
     (fun op hop p hp=>by
      rcases _mp.mp hp with ⟨hx,hy⟩
      simpa [P,(hF op hop).2.2 p.1] using mem_compl_or_leftHit_or_self op R hx hy)
     hB
  _=(Rᶜ.card+3*K+1)^(R.card^2):=by
    rw [Finset.prod_const,_cp,sq]
private lemma card_fiber_largeM_c4a_le {N K : ℕ}
  (F F_C4a : Finset (Fin N → Fin N → Fin N))
  (R W : Finset (Fin N)) (E : Fin N → Finset (Fin N))
  (Pal0 : Fin N × Fin N → Finset (Fin N))
  (k₄ : ℕ)
  (hassoc : ∀ op ∈ F,Assoc op)
  (heqF : ∀ a ∈ F, ∀ b ∈ F,(∀ x ∈ R, ∀ y ∈ R,a x y = b x y) → a = b)
  (hPal0_mem : ∀ op ∈ F, ∀ x ∈ R, ∀ y ∈ R,op x y ∈ Pal0 (x,y))
  (hPal0_def : ∀ p,Pal0 p = W ∪ E p.1 ∪ {p.2})
  (hPal0_card : ∀ p,(Pal0 p).card ≤ W.card+3*K+1)
  (hE : ∀ x,(E x).card≤3*K)
  (hC4a_sub : ∀ op ∈ F_C4a,op ∈ F)
  (hsel : ∀ op ∈ F_C4a, ∃ E' ⊆ R,E'.card = k₄ ∧ ∀ e ∈ E', op e e = e∧(W.filter fun u=>op e u = u).card≤9*W.card/10) :
  F_C4a.card≤2^N*2^(k₄ * W.card)*(9*W.card/10+3*K+1)^(k₄ * R.card)*(W.card+3*K+1)^((R.card - k₄)*R.card):=by
 set w:=W.card; set r:=R.card; set B:=w+3*K+1
 let Fe : (Fin N → Fin N → Fin N) → Fin N → Finset (Fin N):=fun op e =>
  W.filter fun u=>op e u = u
 let E'of : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  if h : op ∈ F_C4a then (hsel op h).choose else ∅
 rw [mul_assoc (2^N),mul_assoc (2^N)]
 refine card_le_mul_of_key F_C4a E'of (2^N) _
  ((card_image_subset_le F_C4a Finset.univ E'of fun _ _=>Finset.subset_univ _).trans
   (by simp)) fun op₀ hop₀ => ?_
 set E₀ := E'of op₀
 have hE0 : E₀ ⊆ R ∧ E₀.card = k₄ := by
  have hs:=(hsel op₀ hop₀).choose_spec
  have heq : E₀ = (hsel op₀ hop₀).choose:=by simp [E₀, E'of,dif_pos hop₀]
  exact ⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
 let S₁ := F_C4a.filter fun op=>E'of op = E₀
 let Feof : (Fin N → Fin N → Fin N) → ({e // e ∈ E₀} → Finset (Fin N)):=fun op e =>
  Fe op e.1
 rw [mul_assoc]
 refine card_le_mul_of_key S₁ Feof (2^(k₄ * w)) _ ?_ fun op₁ hop₁ => ?_
 ·have h1:=card_image_restrict_le S₁ E₀ Fe (fun _=>W.powerset) (2^w)
   (fun _ _ _ _=>Finset.mem_powerset.mpr (_fs _ _))
   (fun _ _=>by rw [Finset.card_powerset])
  rwa [hE0.2,← pow_mul,mul_comm w k₄] at h1
 ·rcases _mf.mp hop₁ with ⟨hop₁C,hE₁⟩
  have hsp₁ := (hsel op₁ hop₁C).choose_spec
  have heq₁ : (hsel op₁ hop₁C).choose = E₀ := by simpa [E'of,dif_pos hop₁C] using hE₁
  let Bsmall:=9*w/10+3*K+1
  let Pal : Fin N × Fin N → Finset (Fin N):=fun p =>
   if p.1 ∈ E₀ then Fe op₁ p.1 ∪ E p.1 ∪ {p.2} else Pal0 p
  let Bf : Fin N × Fin N → ℕ:=fun p=>if p.1 ∈ E₀ then Bsmall else B
  refine (card_le_prod_of_palette _ (R ×ˢ R) (fun op p=>op p.1 p.2) Pal Bf
   (fun a ha b hb hag=>heqF a
    (hC4a_sub a (_mf.mp (_mf.mp ha).1).1)
    b (hC4a_sub b (_mf.mp (_mf.mp hb).1).1)
    fun x hx y hy=>hag (x,y) (_mp.mpr ⟨hx,hy⟩)) ?_ ?_).trans ?_
  ·intro a ha p hp
   rcases _mf.mp ha with ⟨ha1,haFe⟩
   rcases _mf.mp ha1 with ⟨haC,haE⟩
   have haF : a ∈ F:=hC4a_sub a haC
   rcases _mp.mp hp with ⟨hx,hy⟩
   dsimp [Pal]
   split_ifs with hxE
   ·have hm:=hPal0_mem a haF p.1 hx p.2 hy
    rw [hPal0_def] at hm
    simp only [_un] at hm ⊢
    rcases hm with (hW | hEx) | hself
    ·have hspa:=(hsel a haC).choose_spec
     have heqa : (hsel a haC).choose = E₀ := by
      dsimp only [E'of] at haE; rwa [dif_pos haC] at haE
     have hidem : a p.1 p.1=p.1:=(hspa.2.2 p.1 (heqa.symm ▸ hxE)).1
     have hfix : a p.1 (a p.1 p.2)=a p.1 p.2:=by
      rw [← hassoc a haF,hidem]
     have hmem : a p.1 p.2 ∈ Fe op₁ p.1:=by
      have hfeq : Fe a p.1=Fe op₁ p.1:=congr_fun haFe ⟨p.1,hxE⟩
      rw [← hfeq]; exact _mf.mpr ⟨hW,hfix⟩
     exact Or.inl (Or.inl hmem)
    ·exact Or.inl (Or.inr hEx)
    ·exact Or.inr hself
   ·exact hPal0_mem a haF p.1 hx p.2 hy
  ·intro p _
   dsimp [Pal,Bf]
   split_ifs with hxE
   ·have h1:=_cu (Fe op₁ p.1 ∪ E p.1) {p.2}
    have h2:=_cu (Fe op₁ p.1) (E p.1)
    have h3 : (Fe op₁ p.1).card≤9*w/10:=(hsp₁.2.2 p.1 (heq₁.symm ▸ hxE)).2
    have h4:=hE p.1; rw [Finset.card_singleton] at h1; dsimp [Bsmall]; omega
   ·exact hPal0_card p
  ·have hsplit : R ×ˢ R=(E₀ ×ˢ R) ∪ ((R \ E₀) ×ˢ R):=by
    ext p; simp only [_mp,_un,_ms]
    exact ⟨fun ⟨hx,hy⟩ => if h : p.1 ∈ E₀ then Or.inl ⟨h,hy⟩ else Or.inr ⟨⟨hx,h⟩, hy⟩,
     fun h=>by rcases h with ⟨hx,hy⟩ | ⟨⟨hx,_⟩, hy⟩; exacts [⟨hE0.1 hx,hy⟩, ⟨hx,hy⟩]⟩
   have hdisj : Disjoint (E₀ ×ˢ R) ((R \ E₀) ×ˢ R) :=
    _dj.mpr fun p hp1 hp2 =>
     (_ms.mp (_mp.mp hp2).1).2 (_mp.mp hp1).1
   rw [hsplit,Finset.prod_union hdisj]
   have hp1 : ∏ p ∈ E₀ ×ˢ R,Bf p = Bsmall^(k₄ * r):=by
    calc
     ∏ p ∈ E₀ ×ˢ R,Bf p = ∏ _p ∈ E₀ ×ˢ R,Bsmall :=
       Finset.prod_congr rfl fun p hp=>if_pos (_mp.mp hp).1
     _ = Bsmall^(k₄ * r):=by rw [Finset.prod_const,_cp,hE0.2]
   have hp2 : ∏ p ∈ (R \ E₀) ×ˢ R,Bf p = B^((r - k₄)*r):=by
    calc
     ∏ p ∈ (R \ E₀) ×ˢ R,Bf p = ∏ _p ∈ (R \ E₀) ×ˢ R,B :=
       Finset.prod_congr rfl fun p hp =>
        if_neg (_ms.mp (_mp.mp hp).1).2
     _ = B^((r - k₄)*r):=by
       rw [Finset.prod_const,_cp,_cs hE0.1,hE0.2]
   rw [hp1,hp2]
private lemma card_fiber_largeM_c4b_le {N K : ℕ} (hN : 1 ≤ N)
  (F F_C4b : Finset (Fin N → Fin N → Fin N))
  (R : Finset (Fin N)) (E : Fin N → Finset (Fin N))
  (Pal0 : Fin N × Fin N → Finset (Fin N))
  (hassoc : ∀ op ∈ F,Assoc op)
  (heqF : ∀ a ∈ F, ∀ b ∈ F,(∀ x ∈ R, ∀ y ∈ R,a x y = b x y) → a = b)
  (hPal0_mem : ∀ op ∈ F, ∀ x ∈ R, ∀ y ∈ R,op x y ∈ Pal0 (x,y))
  (hPal0_def : ∀ p,Pal0 p = Rᶜ ∪ E p.1 ∪ {p.2})
  (hPal0_card : ∀ p,(Pal0 p).card ≤ Rᶜ.card+3*K+1)
  (hE : ∀ x,(E x).card≤3*K)
  (hsub : ∀ op ∈ F_C4b,op ∈ F)
  (hsel : ∀ op ∈ F_C4b, ∃ e ∈ R,op e e = e∧(R.filter fun x=>op e x = x).card ≤ N/10∧9*Rᶜ.card/10<(Rᶜ.filter fun u=>op e u = u).card) :
  F_C4b.card ≤ N * N ^ N * N^(Rᶜ.card * R.card)*(Rᶜ.card - 9*Rᶜ.card/10+3*K+2)^((R.card - N/10 - 3*K)*R.card)*(Rᶜ.card+3*K+1)^(R.card^2 - (R.card - N/10 - 3*K)*R.card):=by
 classical
 set W:=Rᶜ; set w:=W.card; set r:=R.card; set B:=w+3*K+1
 let Fe : (Fin N → Fin N → Fin N) → Fin N → Finset (Fin N):=fun op e =>
  W.filter fun u=>op e u = u
 let z0 : Fin N:=⟨0,hN⟩
 let eof : (Fin N → Fin N → Fin N) → Fin N:=fun op =>
  if h : op ∈ F_C4b then (hsel op h).choose else z0
 let key : (Fin N → Fin N → Fin N) →
   Fin N × (Fin N → Fin N) × ({p // p ∈ W ×ˢ R} → Fin N):=fun op =>
  (eof op,op (eof op),fun p=>op p.1.1 p.1.2)
 rw [mul_assoc (N * N ^ N * N^(w * r))]
 refine card_le_mul_of_key F_C4b key (N * N ^ N * N^(w * r)) _
  ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans (le_of_eq (by
   rw [Finset.card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,_cp,← mul_assoc])))
  fun op₀ hop₀ => ?_
 have hsp₀ := (hsel op₀ hop₀).choose_spec
 set e₀ := eof op₀
 have he₀_eq : e₀ = (hsel op₀ hop₀).choose:=by simp [e₀, eof,dif_pos hop₀]
 have hidem₀ : op₀ e₀ e₀ = e₀ := he₀_eq ▸ hsp₀.2.1
 have hfix : (R.filter fun x=>op₀ e₀ x = x).card ≤ N/10:=he₀_eq ▸ hsp₀.2.2.1
 have hFe₀ : 9*w/10+1≤(Fe op₀ e₀).card:=he₀_eq ▸ hsp₀.2.2.2
 have hop₀F : op₀ ∈ F:=hsub op₀ hop₀
 set Fix₀ := R.filter fun z=>op₀ e₀ z = z
 have hFixR : Fix₀ ⊆ R:=_fs _ _
 have himg : ∀ x ∈ R,op₀ e₀ x ∈ W ∨ op₀ e₀ x ∈ Fix₀ := fun x _=>by
  by_cases hW : op₀ e₀ x ∈ W
  ·exact Or.inl hW
  ·refine Or.inr (_mf.mpr ⟨Finset.notMem_compl.mp hW, ?_⟩)
   rw [← hassoc op₀ hop₀F e₀ e₀ x,hidem₀]
 set Bsm:=w - 9*w/10+3*K+1
 set S₁ := F_C4b.filter fun op=>key op = key op₀
 refine (card_le_pow_mul_of_restrict S₁ (Fix₀ ×ˢ R) (fun op p=>op p.1 p.2) Pal0 B
  (Bsm^((r - Fix₀.card)*r))
  (fun a ha p hp=>hPal0_mem a (hsub a (_mf.mp ha).1)
   p.1 (hFixR (_mp.mp hp).1) p.2 (_mp.mp hp).2)
  (fun p _=>hPal0_card p) fun op₁ hop₁ => ?_).trans ?_
 ·rw [Finset.filter_congr_decidable]
  set S₂ := S₁.filter fun op => ∀ p ∈ Fix₀ ×ˢ R,op p.1 p.2=op₁ p.1 p.2
  let Pal : Fin N × Fin N → Finset (Fin N):=fun p =>
   (W.filter fun u=>op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2) ∪ E p.1 ∪ {p.2}
  have hkey₁ := (_mf.mp hop₁).2
  simp only [key,Prod.mk.injEq] at hkey₁
  refine (card_le_prod_of_palette S₂ ((R \ Fix₀) ×ˢ R) (fun op p=>op p.1 p.2) Pal
   (fun _=>Bsm)
   (fun a ha b hb hag=>heqF a (hsub a (_mf.mp (_mf.mp ha).1).1)
    b (hsub b (_mf.mp (_mf.mp hb).1).1) fun x hx y hy=>by
     by_cases hxF : x ∈ Fix₀
     ·have hp : (x,y) ∈ Fix₀ ×ˢ R:=_mp.mpr ⟨hxF,hy⟩
      exact ((_mf.mp ha).2 _ hp).trans ((_mf.mp hb).2 _ hp).symm
     ·exact hag (x,y) (_mp.mpr ⟨_ms.mpr ⟨hx,hxF⟩, hy⟩))
   ?_ ?_).trans (by
    rw [Finset.prod_const,_cp,_cs hFixR])
  ·intro a ha p hp
   rcases _mf.mp ha with ⟨ha1,haFix⟩
   rcases _mf.mp ha1 with ⟨haC,haK⟩
   have haF : a ∈ F:=hsub a haC
   rcases _mp.mp hp with ⟨hx,hy⟩
   have hxR : p.1 ∈ R:=(_ms.mp hx).1
   simp only [key,Prod.mk.injEq] at haK
   rcases haK with ⟨hae,harow,haWR⟩
   have hrow : ∀ u,a e₀ u = op₀ e₀ u:=fun u=>by have:=congr_fun harow u; rwa [hae] at this
   have hm:=hPal0_mem a haF p.1 hxR p.2 hy; rw [hPal0_def] at hm
   simp only [Pal,_un] at hm ⊢
   rcases hm with (hW | hEx) | hself
   ·refine Or.inl (Or.inl (_mf.mpr ⟨hW, ?_⟩))
    calc
     op₀ e₀ (a p.1 p.2)=a e₀ (a p.1 p.2):=(hrow _).symm
     _ = a (a e₀ p.1) p.2:=(hassoc a haF e₀ p.1 p.2).symm
     _ = a (op₀ e₀ p.1) p.2:=by rw [hrow]
     _ = op₁ (op₀ e₀ p.1) p.2:=by
       rcases himg p.1 hxR with huW | huF
       ·exact (congr_fun haWR ⟨(op₀ e₀ p.1,p.2),_mp.mpr ⟨huW,hy⟩⟩).trans
         (congr_fun hkey₁.2.2 ⟨(op₀ e₀ p.1,p.2),_mp.mpr ⟨huW,hy⟩⟩).symm
       ·exact haFix (op₀ e₀ p.1,p.2) (_mp.mpr ⟨huF,hy⟩)
   ·exact Or.inl (Or.inr hEx)
   ·exact Or.inr hself
  ·intro p _
   have hfib : (W.filter fun u=>op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2).card ≤
     w+1 - (Fe op₀ e₀).card :=
    card_fiber_le_of_fix W (Fe op₀ e₀) (op₀ e₀) _
     (_fs _ _) (fun u hu=>(_mf.mp hu).2)
   have h1:=_cu
    ((W.filter fun u=>op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2) ∪ E p.1) {p.2}
   have h2:=_cu
    (W.filter fun u=>op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2) (E p.1)
   have h3:=hE p.1; rw [Finset.card_singleton] at h1
   dsimp only [Pal,Bsm]
   omega
 ·
  rw [_cp]
  set t₀ := r - N/10 - 3*K
  set d:=(r - Fix₀.card) - t₀
  have hsplit : r - Fix₀.card = t₀ + d:=by omega
  have hsum : Fix₀.card * r + d * r = r^2 - t₀ * r:=by
   have hf_le : Fix₀.card ≤ r:=_cc hFixR
   have ht_le : t₀ ≤ r - Fix₀.card:=by omega
   have hfd : Fix₀.card + d = r - t₀ := by omega
   calc
    Fix₀.card * r + d * r=(Fix₀.card + d)*r:=(Nat.add_mul _ _ _).symm
    _=(r - t₀)*r:=by rw [hfd]
    _ = r^2 - t₀ * r:=by rw [Nat.sub_mul,sq]
  have hBsm_le : Bsm ≤ B:=by dsimp only [Bsm,B]; omega
  calc
   B^(Fix₀.card * r)*Bsm^((r - Fix₀.card)*r)
    = B^(Fix₀.card * r)*(Bsm^(t₀ * r)*Bsm^(d * r)):=by
      rw [hsplit,Nat.add_mul,pow_add]
   _ ≤ B^(Fix₀.card * r)*(Bsm^(t₀ * r)*B^(d * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBsm_le _))
   _ = Bsm^(t₀ * r)*B^(r^2 - t₀ * r):=by
      rw [← hsum,pow_add]; ring
   _≤(w - 9*w/10+3*K+2)^(t₀ * r)*B^(r^2 - t₀ * r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp only [Bsm]; omega) _)
lemma card_fiber_largeM_middle_le {N K : ℕ} (F : Finset (Fin N → Fin N → Fin N))
  (steps : List (CompStep N)) (R : Finset (Fin N)) (E : Fin N → Finset (Fin N))
  (hN : 1 ≤ N)
  (hF : ∀ op ∈ F,Assoc op ∧ ValidSteps op K Finset.univ steps R∧(∀ x,leftHit op x R = E x) ∧ Dε * maxIndepCard op<(Dε - 1)*N)
  (hE : ∀ x,(E x).card≤3*K)
  (hw_small : 10*Dε * Rᶜ.card ≤ N)
  (_hK_small : 30*K ≤ N) :
  let w:=Rᶜ.card
  let r:=R.card
  let B:=w+3*K+1
  let h_thr:=N/(10*Dε)
  let c_thr:=N/(6*Dε)
  F.card ≤
   2*(2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10))) +
   (2^N * N^(2*(c_thr/5))*N^(2*w * N)*B^((r - c_thr/5)*r)) +
   (2^N * N^(c_thr/3)*N^(2*w * N)*B^((r - c_thr/3)*r+(c_thr/3)*(N/10+3*K))) +
   (N*2^N * N ^ N * B^(r*(r - N/30))) +
   (2^N * N^(c_thr/3)*N^(2*w * N)*B^(r*(r - c_thr/3)+(c_thr/3)*(2*(N/10)))) +
   (2^N*2^((c_thr/2)*w)*(9*w/10+3*K+1)^((c_thr/2)*r)*B^((r - c_thr/2)*r)) +
   (N * N ^ N * N^(w * r)*(w - 9*w/10+3*K+2)^((r - N/10 - 3*K)*r)*B^(r^2 - (r - N/10 - 3*K)*r)):=by
 classical
 intro w r B h_thr c_thr
 have hwr : w + r = N:=by
  dsimp [w,r]; simp [Finset.card_compl_add_card]
 have hBpos : 1 ≤ B:=by dsimp [B]; omega
 let W:=Rᶜ
 have hWcard : W.card = w:=rfl
 let border : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ W) ∪ (W ×ˢ Finset.univ)
 have hborder_card : border.card≤2*w * N:=by
  refine (_cu _ _).trans ?_
  simp only [_cp,Finset.card_univ,Fintype.card_fin,hWcard]
  linarith
 let HLof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  R.filter fun y=>N/10<(R.filter fun z=>op y z = z).card
 let HRof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  R.filter fun x=>N/10<(R.filter fun z=>op z x = z).card
 let F_HL:=F.filter fun op=>h_thr≤(HLof op).card
 let F_HR:=F.filter fun op=>h_thr≤(HRof op).card
 let F' := F.filter fun op=>(HLof op).card < h_thr∧(HRof op).card < h_thr
 let R1of : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op=>R \ (HLof op ∪ HRof op)
 let Pof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (R1of op).filter fun v => ∃ x ∈ R1of op, ∃ y ∈ R1of op,x ≠ v ∧ y ≠ v ∧ op x y = v
 let Lof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (R1of op).filter fun v => ∃ y ∈ R1of op,y ≠ v ∧ op v y = v
 let Mof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (R1of op).filter fun v => ∃ x ∈ R1of op,x ≠ v ∧ op x v = v
 let Eof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  (R1of op).filter fun v=>op v v = v
 let F_C1:=F'.filter fun op=>c_thr≤(Pof op).card
 let F_C2:=F'.filter fun op=>c_thr≤(Lof op).card
 let F_C3a:=F'.filter fun op => ∃ g : Fin N,N/10<(rightHit op g R).card
 let F_C3b:=F'.filter fun op =>
  c_thr≤(Mof op).card ∧ ∀ g : Fin N,(rightHit op g R).card ≤ N/10
 let Fe : (Fin N → Fin N → Fin N) → Fin N → Finset (Fin N):=fun op e =>
  W.filter fun u=>op e u = u
 let F_C4a:=F'.filter fun op =>
  c_thr/2≤((Eof op).filter fun e=>(Fe op e).card≤9*w/10).card
 let F_C4b:=F'.filter fun op => ∃ e ∈ Eof op,9*w/10<(Fe op e).card
 have hcov : F ⊆ F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a ∪ F_C3b ∪ F_C4a ∪ F_C4b:=by
  intro op hop
  simp only [_un]
  by_cases h1 : h_thr≤(HLof op).card
  ·have : op ∈ F_HL:=_mf.mpr ⟨hop,h1⟩; tauto
  by_cases h2 : h_thr≤(HRof op).card
  ·have : op ∈ F_HR:=_mf.mpr ⟨hop,h2⟩; tauto
  have hop' : op ∈ F' := _mf.mpr ⟨hop,Nat.lt_of_not_le h1,Nat.lt_of_not_le h2⟩
  let A0:=R1of op \ (Pof op ∪ Lof op ∪ Mof op ∪ Eof op)
  have hind : IsMulIndep op A0:=by
   intro x hx y hy hxy
   have hxR : x ∈ R1of op:=(_ms.mp hx).1
   have hyR : y ∈ R1of op:=(_ms.mp hy).1
   rcases _ms.mp hxy with ⟨hvR,hvnot⟩
   apply hvnot; simp only [_un]
   by_cases hxv : x = op x y
   ·by_cases hyv : y = op x y
    ·right; exact _mf.mpr ⟨hvR,by
      have h1 : op (op x y) (op x y)=op x y:=by
       nth_rw 1 [← hxv]; nth_rw 1 [← hyv]
      exact h1⟩
    ·left; left; right
     exact _mf.mpr ⟨hvR,y,hyR,hyv,by
      have h1 : op (op x y) y = op x y:=by nth_rw 1 [← hxv]
      exact h1⟩
   ·by_cases hyv : y = op x y
    ·left; right
     exact _mf.mpr ⟨hvR,x,hxR,hxv,by
      have h1 : op x (op x y)=op x y:=by nth_rw 1 [← hyv]
      exact h1⟩
    ·left; left; left
     exact _mf.mpr ⟨hvR,x,hxR,y,hyR,hxv,hyv,rfl⟩
  have hA0 : Dε * A0.card<(Dε - 1)*N :=
   lt_of_le_of_lt (Nat.mul_le_mul_left Dε (card_le_maxIndepCard hind)) (hF op hop).2.2.2
  have hR1 : r - 2*h_thr≤(R1of op).card:=by
   have hs:=Finset.le_card_sdiff (HLof op ∪ HRof op) R
   have hu:=_cu (HLof op) (HRof op)
   dsimp [R1of,r] at *; omega
  have h4 : c_thr≤(Pof op).card ∨ c_thr≤(Lof op).card ∨ c_thr≤(Mof op).card ∨ c_thr≤(Eof op).card:=by
   have hs:=Finset.le_card_sdiff (Pof op ∪ Lof op ∪ Mof op ∪ Eof op) (R1of op)
   have hu1:=_cu (Pof op ∪ Lof op ∪ Mof op) (Eof op)
   have hu2:=_cu (Pof op ∪ Lof op) (Mof op)
   have hu3:=_cu (Pof op) (Lof op)
   have hr2 : r≤2*h_thr+(R1of op).card:=by
    have:=hR1; omega
   have ha2 : (R1of op).card ≤
     (Pof op).card+(Lof op).card+(Mof op).card+(Eof op).card + A0.card:=by
    have h1 : (R1of op).card - (Pof op ∪ Lof op ∪ Mof op ∪ Eof op).card ≤ A0.card:=hs
    have h2 : (Pof op ∪ Lof op ∪ Mof op ∪ Eof op).card ≤
      (Pof op).card+(Lof op).card+(Mof op).card+(Eof op).card:=by
     linarith [hu1,hu2,hu3]
    exact (Nat.le_add_of_sub_le h1).trans (by linarith)
   have hDε : 10 ≤ Dε := by unfold Dε; norm_num
   have hht : 10*Dε * h_thr ≤ N:=Nat.mul_div_le N (10*Dε)
   have hct : 6*Dε * c_thr ≤ N:=Nat.mul_div_le N (6*Dε)
   by_contra! hlt
   have hbd : ∀ x,x < c_thr → 6*Dε * x ≤ N:=fun x hx =>
    (Nat.mul_le_mul_left (6*Dε) hx.le).trans hct
   have hp:=hbd _ hlt.1; have hl:=hbd _ hlt.2.1
   have hm:=hbd _ hlt.2.2.1; have he:=hbd _ hlt.2.2.2
   have hsum : 30*Dε * r≤30*(2*(Dε * h_thr))+5*(6*Dε * (Pof op).card+6*Dε * (Lof op).card+6*Dε * (Mof op).card+6*Dε * (Eof op).card)+30*(Dε * A0.card):=by
    have:=Nat.mul_le_mul_left (30*Dε) (hr2.trans (Nat.add_le_add_left ha2 _))
    exact this.trans (le_of_eq (by ring))
   have hht' : 10*(Dε * h_thr) ≤ N:=by rwa [mul_assoc] at hht
   have hsub1 : (Dε - 1)*N + N = Dε * N:=by
    have hd1 : 1 ≤ Dε := le_trans (by norm_num) hDε
    have h0:=Nat.add_mul (Dε - 1) 1 N
    rw [one_mul,Nat.sub_add_cancel hd1] at h0; exact h0.symm
   have hrw : r + Rᶜ.card = N:=by
    have:=Finset.card_add_card_compl R; dsimp only [r]; omega
   have hDr : Dε * r + Dε * Rᶜ.card = Dε * N:=by rw [← mul_add,hrw]
   have hw' : 10*(Dε * Rᶜ.card) ≤ N:=by have:=hw_small; rwa [mul_assoc] at this
   have hmulr : 30*(Dε * r)=30*Dε * r:=(mul_assoc 30 Dε r).symm
   linarith
  rcases h4 with hP | hL | hM | hE4
  ·have : op ∈ F_C1:=_mf.mpr ⟨hop', hP⟩; tauto
  ·have : op ∈ F_C2:=_mf.mpr ⟨hop', hL⟩; tauto
  ·by_cases h3a : ∃ g : Fin N,N/10<(rightHit op g R).card
   ·have : op ∈ F_C3a:=_mf.mpr ⟨hop', h3a⟩; tauto
   ·push Not at h3a
    have : op ∈ F_C3b:=_mf.mpr ⟨hop', hM,h3a⟩; tauto
  ·by_cases h4b : ∃ e ∈ Eof op,9*w/10<(Fe op e).card
   ·have : op ∈ F_C4b:=_mf.mpr ⟨hop', h4b⟩; tauto
   ·push Not at h4b
    have hfilt : (Eof op).filter (fun e=>(Fe op e).card≤9*w/10)=Eof op :=
     Finset.filter_true_of_mem h4b
    have : op ∈ F_C4a:=_mf.mpr ⟨hop', by rw [hfilt]; omega⟩
    tauto
 have heqF : ∀ op₁ ∈ F, ∀ op₂ ∈ F,(∀ x ∈ R, ∀ y ∈ R,op₁ x y = op₂ x y) → op₁ = op₂ :=
  fun op₁ h₁ op₂ h₂ => op_eq_of_validSteps_univ (hF op₁ h₁).1 (hF op₂ h₂).1
   (hF op₁ h₁).2.1 (hF op₂ h₂).2.1
 let Pal0 : Fin N × Fin N → Finset (Fin N):=fun p=>W ∪ E p.1 ∪ {p.2}
 have hPal0_mem : ∀ op ∈ F, ∀ x ∈ R, ∀ y ∈ R,op x y ∈ Pal0 (x,y):=fun op hop x hx y hy=>by
  simpa [Pal0,W,(hF op hop).2.2.1 x] using mem_compl_or_leftHit_or_self op R hx hy
 have hPal0_card : ∀ p : Fin N × Fin N,(Pal0 p).card ≤ B:=fun p=>by
  have h1:=_cu (W ∪ E p.1) {p.2}
  have h2:=_cu W (E p.1)
  have h3:=hE p.1; rw [Finset.card_singleton] at h1
  dsimp only [Pal0]; change (W ∪ E p.1 ∪ {p.2}).card ≤ w+3*K+1; omega
 have hb_HL : F_HL.card≤2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10)):=by
  have hsel : ∀ op ∈ F_HL, ∃ H ⊆ R,H.card = h_thr ∧ ∀ y ∈ H,N/10≤(R.filter fun z=>op y z = z).card:=fun op hop=>by
   obtain ⟨H,hHsub,hHc⟩ := Finset.exists_subset_card_eq (_mf.mp hop).2
   exact ⟨H,hHsub.trans (_fs _ _),hHc,
    fun y hy=>Nat.le_of_lt (_mf.mp (hHsub hy)).2⟩
  let Hof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op ∈ F_HL then (hsel op h).choose else ∅
  rw [mul_assoc]
  refine card_le_mul_of_key F_HL Hof (2^N) _
   ((card_image_subset_le F_HL Finset.univ Hof fun _ _=>Finset.subset_univ _).trans
    (by simp)) fun op₀ hop₀ => ?_
  set H₀ := Hof op₀
  have hH0 : H₀ ⊆ R ∧ H₀.card = h_thr ∧ ∀ op ∈ F_HL,Hof op = H₀ → ∀ y ∈ H₀, N/10≤(R.filter fun z=>op y z = z).card:=by
   have hs0:=(hsel op₀ hop₀).choose_spec
   have heq0 : H₀ = (hsel op₀ hop₀).choose:=by simp [H₀, Hof,dif_pos hop₀]
   refine ⟨heq0 ▸ hs0.1,heq0 ▸ hs0.2.1,fun op hop hH => ?_⟩
   have hsp:=(hsel op hop).choose_spec
   have : (hsel op hop).choose = H₀ := by simpa [Hof,dif_pos hop] using hH
   exact this ▸ hsp.2.2
  let Fixof : (Fin N → Fin N → Fin N) → ({y // y ∈ H₀} → Finset (Fin N)):=fun op y =>
   R.filter fun z=>op y.1 z = z
  let S₁ := F_HL.filter fun op=>Hof op = H₀
  refine card_le_mul_of_key S₁ Fixof (2^(h_thr * N)) (B^(r^2 - h_thr*(N/10))) ?_ ?_
  ·have : (S₁.image Fixof).card≤(2^N)^H₀.card:=by
    refine (_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans ?_
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,Fintype.card_coe]
   rwa [hH0.2.1,← pow_mul,mul_comm N h_thr] at this
  ·intro op₁ hop₁
   rcases _mf.mp hop₁ with ⟨hop₁F,hHop₁⟩
   let Z : Finset (Fin N × Fin N):=H₀.biUnion fun y =>
    (R.filter fun z=>op₁ y z = z).map
     ⟨fun z=>(y,z),fun _ _ h=>(Prod.mk.inj h).2⟩
   have hZsub : Z ⊆ R ×ˢ R:=by
    intro p hp
    simp only [Z,Finset.mem_biUnion,Finset.mem_map] at hp
    rcases hp with ⟨y,hy,z,hz,rfl⟩
    exact _mp.mpr ⟨hH0.1 hy,(_mf.mp hz).1⟩
   have hZcard : h_thr*(N/10) ≤ Z.card:=by
    rw [Finset.card_biUnion (fun y₁ _ y₂ _ hne=>_dj.mpr fun p hp1 hp2=>by
     simp only [Finset.mem_map] at hp1 hp2
     rcases hp1 with ⟨_,_,rfl⟩; rcases hp2 with ⟨_,_,h⟩
     exact hne (Prod.mk.inj h.symm).1)]
    calc
     h_thr*(N/10) = ∑ _y ∈ H₀, (N/10):=by
       rw [Finset.sum_const,smul_eq_mul,hH0.2.1]
     _ ≤ ∑ y ∈ H₀, ((R.filter fun z=>op₁ y z = z).map _).card :=
       _su fun y hy=>by
        rw [Finset.card_map]; exact hH0.2.2 op₁ hop₁F hHop₁ y hy
   let I:=(R ×ˢ R) \ Z
   refine (card_le_prod_of_palette _ I (fun op p=>op p.1 p.2) Pal0 (fun _=>B) ?_ ?_
    (fun p _=>hPal0_card p)).trans ?_
   ·intro a ha b hb hag
    rcases _mf.mp ha with ⟨ha1,haFix⟩
    rcases _mf.mp hb with ⟨hb1,hbFix⟩
    have haF : a ∈ F:=(_mf.mp (_mf.mp ha1).1).1
    have hbF : b ∈ F:=(_mf.mp (_mf.mp hb1).1).1
    refine heqF a haF b hbF fun x hx y hy => ?_
    by_cases hxy : (x,y) ∈ Z
    ·simp only [Z,Finset.mem_biUnion,Finset.mem_map] at hxy
     rcases hxy with ⟨x', hx', y', hy', heqp⟩
     rcases Prod.mk.inj heqp with ⟨rfl,rfl⟩
     have hay : y' ∈ Fixof a ⟨x', hx'⟩ := by rw [congr_fun haFix ⟨x', hx'⟩]; exact hy'
     have hby : y' ∈ Fixof b ⟨x', hx'⟩ := by rw [congr_fun hbFix ⟨x', hx'⟩]; exact hy'
     exact (_mf.mp hay).2.trans (_mf.mp hby).2.symm
    ·exact hag (x,y) (_ms.mpr ⟨_mp.mpr ⟨hx,hy⟩, hxy⟩)
   ·intro a ha p hp
    have haF : a ∈ F:=(_mf.mp (_mf.mp
     (_mf.mp ha).1).1).1
    rcases _mp.mp (_ss hp) with ⟨hx,hy⟩
    exact hPal0_mem a haF p.1 hx p.2 hy
   ·rw [Finset.prod_const,_cs hZsub,_cp,← sq]
    exact Nat.pow_le_pow_right hBpos (by dsimp [r]; omega)
 have hb_HR : F_HR.card≤2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10)):=by
  have hsel : ∀ op ∈ F_HR, ∃ H ⊆ R,H.card = h_thr ∧ ∀ x ∈ H,N/10≤(R.filter fun z=>op z x = z).card:=fun op hop=>by
   obtain ⟨H,hHsub,hHc⟩ := Finset.exists_subset_card_eq (_mf.mp hop).2
   exact ⟨H,hHsub.trans (_fs _ _),hHc,
    fun x hx=>Nat.le_of_lt (_mf.mp (hHsub hx)).2⟩
  let Hof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op ∈ F_HR then (hsel op h).choose else ∅
  rw [mul_assoc]
  refine card_le_mul_of_key F_HR Hof (2^N) _
   ((card_image_subset_le F_HR Finset.univ Hof fun _ _=>Finset.subset_univ _).trans
    (by simp)) fun op₀ hop₀ => ?_
  set H₀ := Hof op₀
  have hH0 : H₀ ⊆ R ∧ H₀.card = h_thr ∧ ∀ op ∈ F_HR,Hof op = H₀ → ∀ x ∈ H₀, N/10≤(R.filter fun z=>op z x = z).card:=by
   have hs0:=(hsel op₀ hop₀).choose_spec
   have heq0 : H₀ = (hsel op₀ hop₀).choose:=by simp [H₀, Hof,dif_pos hop₀]
   refine ⟨heq0 ▸ hs0.1,heq0 ▸ hs0.2.1,fun op hop hH => ?_⟩
   have hsp:=(hsel op hop).choose_spec
   have : (hsel op hop).choose = H₀ := by simpa [Hof,dif_pos hop] using hH
   exact this ▸ hsp.2.2
  let Fixof : (Fin N → Fin N → Fin N) → ({x // x ∈ H₀} → Finset (Fin N)):=fun op x =>
   R.filter fun z=>op z x.1=z
  let S₁ := F_HR.filter fun op=>Hof op = H₀
  refine card_le_mul_of_key S₁ Fixof (2^(h_thr * N)) (B^(r^2 - h_thr*(N/10))) ?_ ?_
  ·have : (S₁.image Fixof).card≤(2^N)^H₀.card :=
    (_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
     (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,Fintype.card_coe])
   rwa [hH0.2.1,← pow_mul,mul_comm N h_thr] at this
  ·intro op₁ hop₁
   rcases _mf.mp hop₁ with ⟨hop₁F,hHop₁⟩
   let Z : Finset (Fin N × Fin N):=H₀.biUnion fun x =>
    (R.filter fun z=>op₁ z x = z).map
     ⟨fun z=>(z,x),fun _ _ h=>(Prod.mk.inj h).1⟩
   have hZsub : Z ⊆ R ×ˢ R:=by
    intro p hp
    simp only [Z,Finset.mem_biUnion,Finset.mem_map] at hp
    rcases hp with ⟨x,hx,z,hz,rfl⟩
    exact _mp.mpr ⟨(_mf.mp hz).1,hH0.1 hx⟩
   have hZcard : h_thr*(N/10) ≤ Z.card:=by
    rw [Finset.card_biUnion (fun x₁ _ x₂ _ hne=>_dj.mpr fun p hp1 hp2=>by
     simp only [Finset.mem_map] at hp1 hp2
     rcases hp1 with ⟨_,_,rfl⟩; rcases hp2 with ⟨_,_,h⟩
     exact hne (Prod.mk.inj h.symm).2)]
    calc
     h_thr*(N/10) = ∑ _x ∈ H₀, (N/10):=by
       rw [Finset.sum_const,smul_eq_mul,hH0.2.1]
     _ ≤ ∑ x ∈ H₀, ((R.filter fun z=>op₁ z x = z).map _).card :=
       _su fun x hx=>by
        rw [Finset.card_map]; exact hH0.2.2 op₁ hop₁F hHop₁ x hx
   let I:=(R ×ˢ R) \ Z
   refine (card_le_prod_of_palette _ I (fun op p=>op p.1 p.2) Pal0 (fun _=>B) ?_ ?_
    (fun p _=>hPal0_card p)).trans ?_
   ·intro a ha b hb hag
    rcases _mf.mp ha with ⟨ha1,haFix⟩
    rcases _mf.mp hb with ⟨hb1,hbFix⟩
    have haF : a ∈ F:=(_mf.mp (_mf.mp ha1).1).1
    have hbF : b ∈ F:=(_mf.mp (_mf.mp hb1).1).1
    refine heqF a haF b hbF fun x hx y hy => ?_
    by_cases hxy : (x,y) ∈ Z
    ·simp only [Z,Finset.mem_biUnion,Finset.mem_map] at hxy
     rcases hxy with ⟨y', hy', x', hx', heqp⟩
     rcases Prod.mk.inj heqp with ⟨rfl,rfl⟩
     have hax : x' ∈ Fixof a ⟨y', hy'⟩ := by rw [congr_fun haFix ⟨y', hy'⟩]; exact hx'
     have hbx : x' ∈ Fixof b ⟨y', hy'⟩ := by rw [congr_fun hbFix ⟨y', hy'⟩]; exact hx'
     exact (_mf.mp hax).2.trans (_mf.mp hbx).2.symm
    ·exact hag (x,y) (_ms.mpr ⟨_mp.mpr ⟨hx,hy⟩, hxy⟩)
   ·intro a ha p hp
    have haF : a ∈ F:=(_mf.mp (_mf.mp
     (_mf.mp ha).1).1).1
    rcases _mp.mp (_ss hp) with ⟨hx,hy⟩
    exact hPal0_mem a haF p.1 hx p.2 hy
   ·rw [Finset.prod_const,_cs hZsub,_cp,← sq]
    exact Nat.pow_le_pow_right hBpos (by dsimp [r]; omega)
 have hb_C1 : F_C1.card ≤
   2^N * N^(2*(c_thr/5))*N^(2*w * N)*B^((r - c_thr/5)*r):=by
  set k₁ := c_thr/5
  have hsel : ∀ op ∈ F_C1, ∃ Z ⊆ R,Z.card = k₁ ∧ ∀ v ∈ Z, ∃ x ∈ R \ Z, ∃ y ∈ R \ Z,op x y = v:=fun op hop=>by
   have hcard : 5*k₁ ≤ (Pof op).card :=
    (Nat.mul_div_le c_thr 5).trans (_mf.mp hop).2
   have hex : ∀ v,(∃ x ∈ R1of op, ∃ y ∈ R1of op,x ≠ v ∧ y ≠ v ∧ op x y = v) →
     ∃ p : Fin N × Fin N,p.1 ∈ R1of op ∧ p.2 ∈ R1of op ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ op p.1 p.2=v:=fun v ⟨x,hx,y,hy,h1,h2,h3⟩ => ⟨(x,y),hx,hy,h1,h2,h3⟩
   let z0 : Fin N:=⟨0,hN⟩
   let wp : Fin N → Fin N × Fin N:=fun v =>
    if h : ∃ x ∈ R1of op, ∃ y ∈ R1of op,x ≠ v ∧ y ≠ v ∧ op x y = v
    then (hex v h).choose else (z0,z0)
   obtain ⟨Z,hZP,hZc,hZind⟩ := exists_indep_two (fun v=>(wp v).1) (fun v=>(wp v).2)
    k₁ (Pof op) (fun v hv=>by
     have h:=(_mf.mp hv).2
     simp only [wp,dif_pos h]
     exact ⟨(hex v h).choose_spec.2.2.1,(hex v h).choose_spec.2.2.2.1⟩) hcard
   have hZR : Z ⊆ R:=hZP.trans ((_fs _ _).trans _ss)
   refine ⟨Z,hZR,hZc,fun v hv => ?_⟩
   have h:=(_mf.mp (hZP hv)).2
   have hsp:=(hex v h).choose_spec
   have hind:=hZind v hv
   simp only [wp,dif_pos h] at hind
   exact ⟨(hex v h).choose.1,_ms.mpr ⟨_ss hsp.1,hind.1⟩, (hex v h).choose.2,_ms.mpr ⟨_ss hsp.2.1,hind.2⟩, hsp.2.2.2.2⟩
  let Zof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op ∈ F_C1 then (hsel op h).choose else ∅
  rw [mul_assoc (2^N),mul_assoc (2^N)]
  refine card_le_mul_of_key F_C1 Zof (2^N) _
   ((card_image_subset_le F_C1 Finset.univ Zof fun _ _=>Finset.subset_univ _).trans
    (by simp)) fun op₀ hop₀ => ?_
  set Z₀ := Zof op₀
  have hZ0 : Z₀ ⊆ R ∧ Z₀.card = k₁ := by
   have hs:=(hsel op₀ hop₀).choose_spec
   have heq : Z₀ = (hsel op₀ hop₀).choose:=by simp [Z₀, Zof,dif_pos hop₀]
   exact ⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
  let S₁ := F_C1.filter fun op=>Zof op = Z₀
  have hwit : ∀ op ∈ S₁, ∀ v : {v // v ∈ Z₀}, ∃ p : Fin N × Fin N,p.1 ∈ R \ Z₀ ∧ p.2 ∈ R \ Z₀ ∧ op p.1 p.2=v.1:=by
   intro op hop v
   rcases _mf.mp hop with ⟨hopC,hZeq⟩
   have hs:=(hsel op hopC).choose_spec
   have heq : (hsel op hopC).choose = Z₀ := by simpa [Zof,dif_pos hopC] using hZeq
   obtain ⟨x,hx,y,hy,hxy⟩ := hs.2.2 v.1 (heq.symm ▸ v.2)
   exact ⟨(x,y),heq ▸ hx,heq ▸ hy,hxy⟩
  let z0 : Fin N:=⟨0,hN⟩
  let Wof : (Fin N → Fin N → Fin N) → ({v // v ∈ Z₀} → Fin N × Fin N):=fun op v =>
   if h : op ∈ S₁ then (hwit op h v).choose else (z0,z0)
  rw [mul_assoc]
  refine card_le_mul_of_key S₁ Wof (N^(2*k₁)) _ ?_ fun op₁ hop₁ => ?_
  ·refine (_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans ?_
   rw [Finset.card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,hZ0.2,two_mul,pow_add,← mul_pow]
  ·let S₂ := S₁.filter fun op=>Wof op = Wof op₁
   refine card_le_mul_of_key S₂
    (fun op=>fun p : {p // p ∈ border}=>op p.1.1 p.1.2)
    (N^(2*w * N)) (B^((r - k₁)*r))
    ((card_image_restrict_fintype_le S₂ border (fun op p=>op p.1 p.2)).trans
     (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right hN hborder_card))
    fun op₂ hop₂ => ?_
   let I:=(R \ Z₀) ×ˢ R
   refine (card_le_prod_of_palette _ I (fun op p=>op p.1 p.2) Pal0 (fun _=>B) ?_ ?_
    (fun p _=>hPal0_card p)).trans ?_
   ·intro a ha b hb hag
    rcases _mf.mp ha with ⟨ha2,haBd⟩
    rcases _mf.mp hb with ⟨hb2,hbBd⟩
    rcases _mf.mp ha2 with ⟨ha1,haW⟩
    rcases _mf.mp hb2 with ⟨hb1,hbW⟩
    have haF : a ∈ F :=
     (_mf.mp (_mf.mp (_mf.mp ha1).1).1).1
    have hbF : b ∈ F :=
     (_mf.mp (_mf.mp (_mf.mp hb1).1).1).1
    have hbd : ∀ p ∈ border,a p.1 p.2=b p.1 p.2:=fun p hp =>
     congr_fun (haBd.trans hbBd.symm) ⟨p,hp⟩
    have hbase : ∀ x ∈ R \ Z₀, ∀ y ∈ R,a x y = b x y:=fun x hx y hy =>
     hag (x,y) (_mp.mpr ⟨hx,hy⟩)
    refine heqF a haF b hbF fun x hx y hy => ?_
    by_cases hxZ : x ∈ Z₀
    ·have hwa:=(hwit a ha1 ⟨x,hxZ⟩).choose_spec
     have hwb:=(hwit b hb1 ⟨x,hxZ⟩).choose_spec
     set p:=(hwit a ha1 ⟨x,hxZ⟩).choose
     have hpeq : (hwit b hb1 ⟨x,hxZ⟩).choose = p:=by
      have:=congr_fun (hbW.trans haW.symm) ⟨x,hxZ⟩
      simp only [Wof,dif_pos ha1,dif_pos hb1] at this; exact this
     rw [hpeq] at hwb
     have hyz : a p.2 y = b p.2 y:=hbase p.2 hwa.2.1 y hy
     calc
      a x y = a (a p.1 p.2) y:=by rw [hwa.2.2]
      _ = a p.1 (a p.2 y):=(hF a haF).1 p.1 p.2 y
      _ = a p.1 (b p.2 y):=by rw [hyz]
      _ = b p.1 (b p.2 y):=by
        by_cases hu : b p.2 y ∈ R
        ·exact hbase p.1 hwa.1 (b p.2 y) hu
        ·exact hbd (p.1,b p.2 y) (_ul _
          (_mp.mpr ⟨_mu _,Finset.mem_compl.mpr hu⟩))
      _ = b (b p.1 p.2) y:=((hF b hbF).1 p.1 p.2 y).symm
      _ = b x y:=by rw [hwb.2.2]
    ·exact hbase x (_ms.mpr ⟨hx,hxZ⟩) y hy
   ·intro a ha p hp
    have haF : a ∈ F:=(_mf.mp (_mf.mp (_mf.mp
     (_mf.mp (_mf.mp ha).1).1).1).1).1
    rcases _mp.mp hp with ⟨hx,hy⟩
    exact hPal0_mem a haF p.1 (_ss hx) p.2 hy
   ·rw [Finset.prod_const,_cp,_cs hZ0.1,hZ0.2]
 have hb_C2 : F_C2.card≤2^N * N^(c_thr/3)*N^(2*w * N)*B^((r - c_thr/3)*r+(c_thr/3)*(N/10+3*K)):=by
  set k₂ := c_thr/3
  have hsel : ∀ op ∈ F_C2, ∃ Z ⊆ R,Z.card = k₂ ∧ ∀ v ∈ Z, ∃ y ∈ R \ Z,y ∉ HLof op ∧ op v y = v:=fun op hop=>by
   have hcard : 3*k₂ ≤ (Lof op).card :=
    (Nat.mul_div_le c_thr 3).trans (_mf.mp hop).2
   let yof : Fin N → Fin N:=fun v =>
    if h : ∃ y ∈ R1of op,y ≠ v ∧ op v y = v then h.choose else v
   obtain ⟨Z,hZL,hZc,hZind⟩ := exists_indep_one yof k₂ (Lof op) (fun v hv=>by
    have h:=(_mf.mp hv).2
    simp only [yof,dif_pos h]; exact h.choose_spec.2.1) hcard
   refine ⟨Z,hZL.trans ((_fs _ _).trans _ss),hZc,
    fun v hv => ?_⟩
   have h:=(_mf.mp (hZL hv)).2
   have hsp:=h.choose_spec
   have hind:=hZind v hv; simp only [yof,dif_pos h] at hind
   rcases _ms.mp hsp.1 with ⟨hyR,hynot⟩
   exact ⟨h.choose,_ms.mpr ⟨hyR,hind⟩,
    fun hyH=>hynot (_ul _ hyH),hsp.2.2⟩
  let Zof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op ∈ F_C2 then (hsel op h).choose else ∅
  rw [mul_assoc (2^N),mul_assoc (2^N)]
  refine card_le_mul_of_key F_C2 Zof (2^N) _
   ((card_image_subset_le F_C2 Finset.univ Zof fun _ _=>Finset.subset_univ _).trans
    (by simp)) fun op₀ hop₀ => ?_
  set Z₀ := Zof op₀
  have hZ0 : Z₀ ⊆ R ∧ Z₀.card = k₂ := by
   have hs:=(hsel op₀ hop₀).choose_spec
   have heq : Z₀ = (hsel op₀ hop₀).choose:=by simp [Z₀, Zof,dif_pos hop₀]
   exact ⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
  let S₁ := F_C2.filter fun op=>Zof op = Z₀
  have hwit : ∀ op ∈ S₁, ∀ v : {v // v ∈ Z₀}, ∃ y : Fin N,y ∈ R \ Z₀ ∧ y ∉ HLof op ∧ op v.1 y = v.1:=by
   intro op hop v
   rcases _mf.mp hop with ⟨hopC,hZeq⟩
   have hs:=(hsel op hopC).choose_spec
   have heq : (hsel op hopC).choose = Z₀ := by simpa [Zof,dif_pos hopC] using hZeq
   rw [heq] at hs; exact hs.2.2 v.1 v.2
  let z0 : Fin N:=⟨0,hN⟩
  let Yof : (Fin N → Fin N → Fin N) → ({v // v ∈ Z₀} → Fin N):=fun op v =>
   if h : op ∈ S₁ then (hwit op h v).choose else z0
  rw [mul_assoc]
  refine card_le_mul_of_key S₁ Yof (N ^ k₂) _
   ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
    (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hZ0.2])) fun op₁ hop₁ => ?_
  let S₂ := S₁.filter fun op=>Yof op = Yof op₁
  refine card_le_mul_of_key S₂
   (fun op=>fun p : {p // p ∈ border}=>op p.1.1 p.1.2)
   (N^(2*w * N)) _
   ((card_image_restrict_fintype_le S₂ border (fun op p=>op p.1 p.2)).trans
    (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right hN hborder_card))
   fun op₂ hop₂ => ?_
  let S₃ := S₂.filter fun op =>
   (fun p : {p // p ∈ border}=>op p.1.1 p.1.2) =
   (fun p : {p // p ∈ border}=>op₂ p.1.1 p.1.2)
  rw [pow_add]
  let Ibase:=(R \ Z₀) ×ˢ R
  refine (card_le_pow_mul_of_restrict S₃ Ibase (fun op p=>op p.1 p.2) Pal0 B
   (B^(k₂ * (N/10+3*K)))
   (fun a ha p hp=>by
    have haF : a ∈ F:=(_mf.mp (_mf.mp (_mf.mp
     (_mf.mp (_mf.mp ha).1).1).1).1).1
    rcases _mp.mp hp with ⟨hx,hy⟩
    exact hPal0_mem a haF p.1 (_ss hx) p.2 hy)
   (fun p _=>hPal0_card p) fun op₃ hop₃ => ?_).trans
   (by rw [_cp,_cs hZ0.1,hZ0.2])
  have hop₃_1 : op₃ ∈ S₁ := (_mf.mp (_mf.mp hop₃).1).1
  have hop₃F : op₃ ∈ F:=(_mf.mp (_mf.mp
   (_mf.mp hop₃_1).1).1).1
  let Imv : Fin N → Finset (Fin N):=fun v =>
   if hv : v ∈ Z₀ then (R.image (op₃ (Yof op₃ ⟨v,hv⟩))) ∩ R else ∅
  have hImv_card : ∀ v ∈ Z₀, (Imv v).card ≤ N/10+3*K:=by
   intro v hv
   have hsp:=(hwit op₃ hop₃_1 ⟨v,hv⟩).choose_spec
   set y:=(hwit op₃ hop₃_1 ⟨v,hv⟩).choose
   have hy_eq : Yof op₃ ⟨v,hv⟩ = y:=by simp only [Yof,dif_pos hop₃_1]; rfl
   have hsub : Imv v ⊆ (R.filter fun z=>op₃ y z = z) ∪ E y:=by
    intro u hu
    simp only [Imv,dif_pos hv,hy_eq,_mn,_mi] at hu
    rcases hu with ⟨⟨z,hz,rfl⟩, huR⟩
    by_cases hzu : z = op₃ y z
    ·exact _ul _ (_mf.mpr ⟨huR,congr_arg (op₃ y) hzu.symm⟩)
    ·refine _ur _ ?_
     rw [← (hF op₃ hop₃F).2.2.1 y]
     exact _mf.mpr ⟨huR,z,hz,hzu,rfl⟩
   have hfix : (R.filter fun z=>op₃ y z = z).card ≤ N/10:=by
    by_contra hlt; push Not at hlt
    exact hsp.2.1 (_mf.mpr ⟨_ss hsp.1,hlt⟩)
   exact (_cc hsub).trans
    ((_cu _ _).trans (Nat.add_le_add hfix (hE y)))
  let Iextra : Finset (Fin N × Fin N):=Z₀.biUnion fun v =>
   (Imv v).map ⟨fun u=>(v,u),fun _ _ h=>(Prod.mk.inj h).2⟩
  have hIextra_card : Iextra.card ≤ k₂ * (N/10+3*K):=by
   refine Finset.card_biUnion_le.trans ?_
   calc
    ∑ v ∈ Z₀, ((Imv v).map _).card
     ≤ ∑ _v ∈ Z₀, (N/10+3*K) :=
      _su fun v hv=>by rw [Finset.card_map]; exact hImv_card v hv
    _ = k₂ * (N/10+3*K):=by rw [Finset.sum_const,smul_eq_mul,hZ0.2]
  rw [Finset.filter_congr_decidable (s:=S₃)]
  refine (card_le_prod_of_palette _ Iextra (fun (op : Fin N → Fin N →
   Fin N) p=>op p.1 p.2) Pal0 (fun _=>B) ?_ ?_
   (fun p _=>hPal0_card p)).trans
   (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hBpos hIextra_card)
  ·intro a ha b hb hag
   rcases _mf.mp ha with ⟨ha3,haBase⟩
   rcases _mf.mp hb with ⟨hb3,hbBase⟩
   rcases _mf.mp ha3 with ⟨ha2,haBd⟩
   rcases _mf.mp hb3 with ⟨hb2,hbBd⟩
   rcases _mf.mp ha2 with ⟨ha1,haY⟩
   rcases _mf.mp hb2 with ⟨hb1,hbY⟩
   have haF : a ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp ha1).1).1).1
   have hbF : b ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp hb1).1).1).1
   refine heqF a haF b hbF fun v hv z hz => ?_
   by_cases hvZ : v ∈ Z₀
   ·have hY3 : Yof op₃ = Yof op₁ := (_mf.mp (_mf.mp hop₃).1).2
    set y:=Yof op₃ ⟨v,hvZ⟩
    have hya : (hwit a ha1 ⟨v,hvZ⟩).choose = y:=by
     have:=congr_fun (haY.trans hY3.symm) ⟨v,hvZ⟩
     simp only [Yof,dif_pos ha1] at this; exact this
    have hyb : (hwit b hb1 ⟨v,hvZ⟩).choose = y:=by
     have:=congr_fun (hbY.trans hY3.symm) ⟨v,hvZ⟩
     simp only [Yof,dif_pos hb1] at this; exact this
    have hsp3:=(hwit op₃ hop₃_1 ⟨v,hvZ⟩).choose_spec
    have hy3 : (hwit op₃ hop₃_1 ⟨v,hvZ⟩).choose = y:=by
     simp only [y,Yof,dif_pos hop₃_1]
    have hyR : y ∈ R \ Z₀ := hy3 ▸ hsp3.1
    have havy : a v y = v:=hya ▸ (hwit a ha1 ⟨v,hvZ⟩).choose_spec.2.2
    have hbvy : b v y = v:=hyb ▸ (hwit b hb1 ⟨v,hvZ⟩).choose_spec.2.2
    have hayz : a y z = op₃ y z:=haBase (y,z) (_mp.mpr ⟨hyR,hz⟩)
    have hbyz : b y z = op₃ y z:=hbBase (y,z) (_mp.mpr ⟨hyR,hz⟩)
    calc
     a v z = a (a v y) z:=by rw [havy]
     _ = a v (a y z):=(hF a haF).1 v y z
     _ = a v (op₃ y z):=by rw [hayz]
     _ = b v (op₃ y z):=by
       by_cases hu : op₃ y z ∈ R
       ·refine hag (v,op₃ y z) (Finset.mem_biUnion.mpr ⟨v,hvZ,Finset.mem_map.mpr
         ⟨op₃ y z, ?_,rfl⟩⟩)
        simp only [Imv,dif_pos hvZ,_mn,_mi]
        exact ⟨⟨z,hz,rfl⟩, hu⟩
       ·exact congr_fun (haBd.trans hbBd.symm) ⟨(v,op₃ y z),_ul _
         (_mp.mpr ⟨_mu _,Finset.mem_compl.mpr hu⟩)⟩
     _ = b v (b y z):=by rw [hbyz]
     _ = b (b v y) z:=((hF b hbF).1 v y z).symm
     _ = b v z:=by rw [hbvy]
   ·have hp : (v,z) ∈ Ibase:=_mp.mpr ⟨_ms.mpr ⟨hv,hvZ⟩, hz⟩
    exact (haBase (v,z) hp).trans (hbBase (v,z) hp).symm
  ·intro a ha p hp
   have haF : a ∈ F:=(_mf.mp (_mf.mp (_mf.mp
    (_mf.mp (_mf.mp (_mf.mp ha).1).1).1).1).1).1
   simp only [Iextra,Finset.mem_biUnion,Finset.mem_map] at hp
   rcases hp with ⟨v,hvZ,u,hu,rfl⟩
   have huR : u ∈ R:=by simp only [Imv,dif_pos hvZ,_mn] at hu; exact hu.2
   exact hPal0_mem a haF v (hZ0.1 hvZ) u huR
 have hb_C3a : F_C3a.card ≤ N*2^N * N ^ N * B^(r*(r - N/30)):=by
  set k₃ := N/30
  have hsel : ∀ op ∈ F_C3a, ∃ (g : Fin N) (Z : Finset (Fin N)),Z ⊆ R ∧ Z.card = k₃ ∧ ∀ z ∈ Z, ∃ y ∈ R \ Z,op y g = z:=fun op hop=>by
   obtain ⟨g,hg⟩ := (_mf.mp hop).2
   have hcard : 3*k₃ ≤ (rightHit op g R).card:=by omega
   have yof_ex : ∀ z,(∃ y ∈ R,y ≠ z ∧ op y g = z) → ∃ y,y ∈ R ∧ y ≠ z ∧ op y g = z :=
    fun _ h=>h
   have hy_all : ∀ z : Fin N, ∃ y : Fin N,z ∈ rightHit op g R → y ∈ R ∧ y ≠ z ∧ op y g = z:=fun z=>by
    by_cases h : ∃ y ∈ R,y ≠ z ∧ op y g = z
    ·rcases h with ⟨y,hy⟩; exact ⟨y,fun _=>hy⟩
    ·exact ⟨z,fun hz=>absurd (_mf.mp hz).2 h⟩
   choose yof hyof using hy_all
   obtain ⟨Z,hZR', hZc,hZind⟩ :=
    exists_indep_one yof k₃ (rightHit op g R) (fun z hz=>(hyof z hz).2.1) hcard
   exact ⟨g,Z,hZR'.trans (_fs _ _),hZc,fun z hz =>
    ⟨yof z,_ms.mpr ⟨(hyof z (hZR' hz)).1,hZind z hz⟩, (hyof z (hZR' hz)).2.2⟩⟩
  let z0 : Fin N:=⟨0,hN⟩
  let key : (Fin N → Fin N → Fin N) → Fin N × Finset (Fin N) × (Fin N → Fin N):=fun op =>
   if h : op ∈ F_C3a then
    let g:=(hsel op h).choose
    (g,(hsel op h).choose_spec.choose,fun a=>op a g)
   else (z0, ∅, fun _=>z0)
  refine card_le_mul_of_key F_C3a key (N*2^N * N ^ N) (B^(r*(r - k₃)))
   ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
    (by rw [Finset.card_univ]; simp [Fintype.card_finset,mul_assoc])) fun op₀ hop₀ => ?_
  set g₀ := (hsel op₀ hop₀).choose
  set Z₀ := (hsel op₀ hop₀).choose_spec.choose
  have hZ0:=(hsel op₀ hop₀).choose_spec.choose_spec
  let I:=R ×ˢ (R \ Z₀)
  refine (card_le_prod_of_palette _ I (fun op p=>op p.1 p.2) Pal0 (fun _=>B) ?_ ?_
   (fun p _=>hPal0_card p)).trans
   (by rw [Finset.prod_const,_cp,_cs hZ0.1,hZ0.2.1])
  ·intro a ha b hb hag
   rcases _mf.mp ha with ⟨haC,haK⟩
   rcases _mf.mp hb with ⟨hbC,hbK⟩
   have haF : a ∈ F:=(_mf.mp (_mf.mp haC).1).1
   have hbF : b ∈ F:=(_mf.mp (_mf.mp hbC).1).1
   simp only [key,dif_pos haC,dif_pos hop₀, Prod.mk.injEq] at haK
   simp only [key,dif_pos hbC,dif_pos hop₀, Prod.mk.injEq] at hbK
   have hcol : ∀ u,a u g₀ = b u g₀ := fun u=>by
    have h1:=congr_fun haK.2.2 u; have h2:=congr_fun hbK.2.2 u
    simp only [haK.1] at h1; simp only [hbK.1] at h2; exact h1.trans h2.symm
   refine heqF a haF b hbF fun x hx z hz => ?_
   by_cases hzZ : z ∈ Z₀
   ·have hspa:=(hsel a haC).choose_spec.choose_spec
    obtain ⟨y,hy,hayg⟩ := hspa.2.2 z (haK.2.1.symm ▸ hzZ)
    rw [haK.1] at hayg; rw [haK.2.1] at hy
    have hby : b y g₀ = z:=by rw [← hcol y,hayg]
    calc
     a x z = a x (a y g₀):=by rw [hayg]
     _ = a (a x y) g₀ := ((hF a haF).1 x y g₀).symm
     _ = b (a x y) g₀ := hcol (a x y)
     _ = b (b x y) g₀ := by rw [hag (x,y) (_mp.mpr ⟨hx,hy⟩)]
     _ = b x (b y g₀):=(hF b hbF).1 x y g₀
     _ = b x z:=by rw [hby]
   ·exact hag (x,z) (_mp.mpr ⟨hx,_ms.mpr ⟨hz,hzZ⟩⟩)
  ·intro a ha p hp
   have haF : a ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp ha).1).1).1
   rcases _mp.mp hp with ⟨hx,hy⟩
   exact hPal0_mem a haF p.1 hx p.2 (_ss hy)
 have hb_C3b : F_C3b.card≤2^N * N^(c_thr/3)*N^(2*w * N)*B^(r*(r - c_thr/3)+(c_thr/3)*(2*(N/10))):=by
  set k₂ := c_thr/3
  have hsel : ∀ op ∈ F_C3b, ∃ Z ⊆ R,Z.card = k₂ ∧ ∀ v ∈ Z, ∃ x ∈ R \ Z,x ∉ HRof op ∧ op x v = v:=fun op hop=>by
   have hcard : 3*k₂ ≤ (Mof op).card :=
    (Nat.mul_div_le c_thr 3).trans (_mf.mp hop).2.1
   let xof : Fin N → Fin N:=fun v =>
    if h : ∃ x ∈ R1of op,x ≠ v ∧ op x v = v then h.choose else v
   obtain ⟨Z,hZM,hZc,hZind⟩ := exists_indep_one xof k₂ (Mof op) (fun v hv=>by
    have h:=(_mf.mp hv).2
    simp only [xof,dif_pos h]; exact h.choose_spec.2.1) hcard
   refine ⟨Z,hZM.trans ((_fs _ _).trans _ss),hZc,
    fun v hv => ?_⟩
   have h:=(_mf.mp (hZM hv)).2
   have hsp:=h.choose_spec
   have hind:=hZind v hv; simp only [xof,dif_pos h] at hind
   rcases _ms.mp hsp.1 with ⟨hxR,hxnot⟩
   exact ⟨h.choose,_ms.mpr ⟨hxR,hind⟩,
    fun hxH=>hxnot (_ur _ hxH),hsp.2.2⟩
  let Zof : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
   if h : op ∈ F_C3b then (hsel op h).choose else ∅
  rw [mul_assoc (2^N),mul_assoc (2^N)]
  refine card_le_mul_of_key F_C3b Zof (2^N) _
   ((card_image_subset_le F_C3b Finset.univ Zof fun _ _=>Finset.subset_univ _).trans
    (by simp)) fun op₀ hop₀ => ?_
  set Z₀ := Zof op₀
  have hZ0 : Z₀ ⊆ R ∧ Z₀.card = k₂ := by
   have hs:=(hsel op₀ hop₀).choose_spec
   have heq : Z₀ = (hsel op₀ hop₀).choose:=by simp [Z₀, Zof,dif_pos hop₀]
   exact ⟨heq ▸ hs.1,heq ▸ hs.2.1⟩
  let S₁ := F_C3b.filter fun op=>Zof op = Z₀
  have hwit : ∀ op ∈ S₁, ∀ v : {v // v ∈ Z₀}, ∃ x : Fin N,x ∈ R \ Z₀ ∧ x ∉ HRof op ∧ op x v.1=v.1:=by
   intro op hop v
   rcases _mf.mp hop with ⟨hopC,hZeq⟩
   have hs:=(hsel op hopC).choose_spec
   have heq : (hsel op hopC).choose = Z₀ := by simpa [Zof,dif_pos hopC] using hZeq
   rw [heq] at hs; exact hs.2.2 v.1 v.2
  let z0 : Fin N:=⟨0,hN⟩
  let Xof : (Fin N → Fin N → Fin N) → ({v // v ∈ Z₀} → Fin N):=fun op v =>
   if h : op ∈ S₁ then (hwit op h v).choose else z0
  rw [mul_assoc]
  refine card_le_mul_of_key S₁ Xof (N ^ k₂) _
   ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
    (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hZ0.2])) fun op₁ hop₁ => ?_
  let S₂ := S₁.filter fun op=>Xof op = Xof op₁
  refine card_le_mul_of_key S₂
   (fun op=>fun p : {p // p ∈ border}=>op p.1.1 p.1.2)
   (N^(2*w * N)) _
   ((card_image_restrict_fintype_le S₂ border (fun op p=>op p.1 p.2)).trans
    (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right hN hborder_card))
   fun op₂ hop₂ => ?_
  let S₃ := S₂.filter fun op =>
   (fun p : {p // p ∈ border}=>op p.1.1 p.1.2) =
   (fun p : {p // p ∈ border}=>op₂ p.1.1 p.1.2)
  rw [pow_add]
  let Ibase:=R ×ˢ (R \ Z₀)
  refine (card_le_pow_mul_of_restrict S₃ Ibase (fun op p=>op p.1 p.2) Pal0 B
   (B^(k₂ * (2*(N/10))))
   (fun a ha p hp=>by
    have haF : a ∈ F:=(_mf.mp (_mf.mp (_mf.mp
     (_mf.mp (_mf.mp ha).1).1).1).1).1
    rcases _mp.mp hp with ⟨hx,hy⟩
    exact hPal0_mem a haF p.1 hx p.2 (_ss hy))
   (fun p _=>hPal0_card p) fun op₃ hop₃ => ?_).trans
   (by rw [_cp,_cs hZ0.1,hZ0.2])
  have hop₃_1 : op₃ ∈ S₁ := (_mf.mp (_mf.mp hop₃).1).1
  have hop₃C : op₃ ∈ F_C3b:=(_mf.mp hop₃_1).1
  let Imv : Fin N → Finset (Fin N):=fun v =>
   if hv : v ∈ Z₀ then (R.image (fun z=>op₃ z (Xof op₃ ⟨v,hv⟩))) ∩ R else ∅
  have hImv_card : ∀ v ∈ Z₀, (Imv v).card≤2*(N/10):=by
   intro v hv
   have hsp:=(hwit op₃ hop₃_1 ⟨v,hv⟩).choose_spec
   set x:=(hwit op₃ hop₃_1 ⟨v,hv⟩).choose
   have hx_eq : Xof op₃ ⟨v,hv⟩ = x:=by simp only [Xof,dif_pos hop₃_1]; rfl
   have hsub : Imv v ⊆ (R.filter fun z=>op₃ z x = z) ∪ rightHit op₃ x R:=by
    intro u hu
    simp only [Imv,dif_pos hv,hx_eq,_mn,_mi] at hu
    rcases hu with ⟨⟨z,hz,rfl⟩, huR⟩
    by_cases hzu : z = op₃ z x
    ·refine _ul _ (_mf.mpr ⟨huR, ?_⟩)
     exact congr_arg (fun t=>op₃ t x) hzu.symm
    ·exact _ur _ (_mf.mpr ⟨huR,z,hz,hzu,rfl⟩)
   have hfix : (R.filter fun z=>op₃ z x = z).card ≤ N/10:=by
    by_contra hlt; push Not at hlt
    exact hsp.2.1 (_mf.mpr ⟨_ss hsp.1,hlt⟩)
   have hrh : (rightHit op₃ x R).card ≤ N/10:=(_mf.mp hop₃C).2.2 x
   have hu:=(_cc hsub).trans (_cu _ _)
   omega
  let Iextra : Finset (Fin N × Fin N):=Z₀.biUnion fun v =>
   (Imv v).map ⟨fun u=>(u,v),fun _ _ h=>(Prod.mk.inj h).1⟩
  have hIextra_card : Iextra.card ≤ k₂ * (2*(N/10)):=by
   refine Finset.card_biUnion_le.trans ?_
   calc
    ∑ v ∈ Z₀, ((Imv v).map _).card
     ≤ ∑ _v ∈ Z₀, 2*(N/10) :=
      _su fun v hv=>by rw [Finset.card_map]; exact hImv_card v hv
    _ = k₂ * (2*(N/10)):=by rw [Finset.sum_const,smul_eq_mul,hZ0.2]
  rw [Finset.filter_congr_decidable (s:=S₃)]
  refine (card_le_prod_of_palette _ Iextra (fun (op : Fin N → Fin N →
   Fin N) p=>op p.1 p.2) Pal0 (fun _=>B) ?_ ?_
   (fun p _=>hPal0_card p)).trans
   (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hBpos hIextra_card)
  ·intro a ha b hb hag
   rcases _mf.mp ha with ⟨ha3,haBase⟩
   rcases _mf.mp hb with ⟨hb3,hbBase⟩
   rcases _mf.mp ha3 with ⟨ha2,haBd⟩
   rcases _mf.mp hb3 with ⟨hb2,hbBd⟩
   rcases _mf.mp ha2 with ⟨ha1,haX⟩
   rcases _mf.mp hb2 with ⟨hb1,hbX⟩
   have haF : a ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp ha1).1).1).1
   have hbF : b ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp hb1).1).1).1
   refine heqF a haF b hbF fun z hz v hv => ?_
   by_cases hvZ : v ∈ Z₀
   ·have hX3 : Xof op₃ = Xof op₁ := (_mf.mp (_mf.mp hop₃).1).2
    set x:=Xof op₃ ⟨v,hvZ⟩
    have hxa : (hwit a ha1 ⟨v,hvZ⟩).choose = x:=by
     have:=congr_fun (haX.trans hX3.symm) ⟨v,hvZ⟩
     simp only [Xof,dif_pos ha1] at this; exact this
    have hxb : (hwit b hb1 ⟨v,hvZ⟩).choose = x:=by
     have:=congr_fun (hbX.trans hX3.symm) ⟨v,hvZ⟩
     simp only [Xof,dif_pos hb1] at this; exact this
    have hx3 : (hwit op₃ hop₃_1 ⟨v,hvZ⟩).choose = x:=by
     simp only [x,Xof,dif_pos hop₃_1]
    have hxR : x ∈ R \ Z₀ := hx3 ▸ (hwit op₃ hop₃_1 ⟨v,hvZ⟩).choose_spec.1
    have haxv : a x v = v:=hxa ▸ (hwit a ha1 ⟨v,hvZ⟩).choose_spec.2.2
    have hbxv : b x v = v:=hxb ▸ (hwit b hb1 ⟨v,hvZ⟩).choose_spec.2.2
    have hazx : a z x = op₃ z x:=haBase (z,x) (_mp.mpr ⟨hz,hxR⟩)
    have hbzx : b z x = op₃ z x:=hbBase (z,x) (_mp.mpr ⟨hz,hxR⟩)
    calc
     a z v = a z (a x v):=by rw [haxv]
     _ = a (a z x) v:=((hF a haF).1 z x v).symm
     _ = a (op₃ z x) v:=by rw [hazx]
     _ = b (op₃ z x) v:=by
       by_cases hu : op₃ z x ∈ R
       ·refine hag (op₃ z x,v) (Finset.mem_biUnion.mpr ⟨v,hvZ,Finset.mem_map.mpr
         ⟨op₃ z x, ?_,rfl⟩⟩)
        simp only [Imv,dif_pos hvZ,_mn,_mi]
        exact ⟨⟨z,hz,rfl⟩, hu⟩
       ·exact congr_fun (haBd.trans hbBd.symm) ⟨(op₃ z x,v),_ur _
         (_mp.mpr ⟨Finset.mem_compl.mpr hu,_mu _⟩)⟩
     _ = b (b z x) v:=by rw [hbzx]
     _ = b z (b x v):=(hF b hbF).1 z x v
     _ = b z v:=by rw [hbxv]
   ·have hp : (z,v) ∈ Ibase:=_mp.mpr ⟨hz,_ms.mpr ⟨hv,hvZ⟩⟩
    exact (haBase (z,v) hp).trans (hbBase (z,v) hp).symm
  ·intro a ha p hp
   have haF : a ∈ F:=(_mf.mp (_mf.mp (_mf.mp
    (_mf.mp (_mf.mp (_mf.mp ha).1).1).1).1).1).1
   simp only [Iextra,Finset.mem_biUnion,Finset.mem_map] at hp
   rcases hp with ⟨v,hvZ,u,hu,rfl⟩
   have huR : u ∈ R:=by simp only [Imv,dif_pos hvZ,_mn] at hu; exact hu.2
   exact hPal0_mem a haF u huR v (hZ0.1 hvZ)
 have hb_C4a : F_C4a.card≤2^N*2^((c_thr/2)*w)*(9*w/10+3*K+1)^((c_thr/2)*r)*B^((r - c_thr/2)*r):=by
  have h:=card_fiber_largeM_c4a_le F F_C4a R W E Pal0 (c_thr/2)
   (fun op hop=>(hF op hop).1) heqF hPal0_mem (fun _=>rfl)
   (fun p=>by simpa only [hWcard] using hPal0_card p) hE
   (fun op hop=>(_mf.mp (_mf.mp hop).1).1)
   (fun op hop=>by
    obtain ⟨E', hE'sub,hE'c⟩ := Finset.exists_subset_card_eq (_mf.mp hop).2
    refine ⟨E', hE'sub.trans ((_fs _ _).trans
     ((_fs _ _).trans _ss)),hE'c,fun e he => ?_⟩
    rcases _mf.mp (hE'sub he) with ⟨heE,hFe⟩
    exact ⟨(_mf.mp heE).2,by simpa only [hWcard] using hFe⟩)
  simpa only [hWcard] using h
 have hb_C4b : F_C4b.card ≤ N * N ^ N * N^(w * r)*(w - 9*w/10+3*K+2)^((r - N/10 - 3*K)*r)*B^(r^2 - (r - N/10 - 3*K)*r) :=
  card_fiber_largeM_c4b_le hN F F_C4b R E Pal0
   (fun op hop=>(hF op hop).1)
   heqF hPal0_mem (fun _=>rfl) hPal0_card hE
   (fun op hop=>(_mf.mp (_mf.mp hop).1).1)
   (fun op hop=>by
    obtain ⟨e,heE,hFe⟩ := (_mf.mp hop).2
    rcases _mf.mp heE with ⟨heR1,hidem⟩
    have heR : e ∈ R:=_ss heR1
    refine ⟨e,heR,hidem, ?_,hFe⟩
    by_contra hlt; push Not at hlt
    exact (_ms.mp heR1).2
     (_ul _ (_mf.mpr ⟨heR,hlt⟩)))
 have htot:=_cc hcov
 have u1:=_cu (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a ∪ F_C3b ∪ F_C4a) F_C4b
 have u2:=_cu (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a ∪ F_C3b) F_C4a
 have u3:=_cu (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a) F_C3b
 have u4:=_cu (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2) F_C3a
 have u5:=_cu (F_HL ∪ F_HR ∪ F_C1) F_C2
 have u6:=_cu (F_HL ∪ F_HR) F_C1
 have u7:=_cu F_HL F_HR
 omega
lemma log_nat_pow_le {a k : ℕ} (ha : 1 ≤ a) :
  log (((a ^ k : ℕ) : ℝ))=(k:ℝ)*log (a:ℝ):=by
 have : 0 < a:=ha
 simp [Real.log_pow]
private lemma largeM_term_c2_c3_le {N K w r B c_thr : ℕ} {M : ℝ}
  (hN1 : 1 ≤ N)
  (hL : 100000*(Dε:ℝ) < log (N:ℝ))
  (hL2N : log (N:ℝ)^2≤(N:ℝ))
  (hB1 : 1 ≤ B) (hlogB_ge : log (N:ℝ)/2 ≤ log (B:ℝ))
  (hr_ge : 9/10*(N:ℝ)≤(r:ℝ)) (hr_le : (r:ℝ)≤(N:ℝ))
  (hwNL : 2*(w:ℝ)*(N:ℝ)*log (N:ℝ)≤6/5*(N:ℝ)^2)
  (h3K_le : 3*(K:ℝ)≤(N:ℝ)/100)
  (hct_ge : (N:ℝ)/(7*(Dε:ℝ))≤(c_thr : ℝ))
  (hct_le : 6*(Dε:ℝ)*(c_thr : ℝ)≤(N:ℝ))
  (hM_from_r2 : ∀ X : ℝ,0 < X →
   log X≤(r:ℝ)^2*log (B:ℝ) - 30*(N:ℝ)^2/log (N:ℝ) →
   X ≤ exp M) :
  let k₂ := c_thr/3
  ((2^N * N ^ k₂ * N^(2*w * N)*B^((r - k₂)*r + k₂ * (N/10+3*K)) : ℕ) : ℝ) ≤ exp M ∧
  ((N*2^N * N ^ N * B^(r*(r - N/30)) : ℕ) : ℝ) ≤ exp M ∧
  ((2^N * N ^ k₂ * N^(2*w * N)*B^(r*(r - k₂)+k₂ * (2*(N/10))) : ℕ) : ℝ) ≤ exp M:=by
 intro k₂
 set L:=log (N:ℝ)
 have hD1 : (1000 : ℝ)≤(Dε:ℝ):=by
  exact_mod_cast (show 1000 ≤ Dε by unfold Dε; norm_num)
 have hDpos : (0:ℝ)<(Dε:ℝ):=by linarith only [hD1]
 have hL_num : 100000 < L:=by nlinarith only [hL,hD1]
 have hLpos : 0 < L:=by linarith only [hL_num]
 have hNpos : (0:ℝ)<(N:ℝ):=_np.mpr hN1
 have hBpos : (0:ℝ)<(B:ℝ):=_np.mpr hB1
 have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hN_ge_L : 100000*L≤(N:ℝ):=by nlinarith only [hL2N,hL_num]
 have hNL_le : (N:ℝ)*L≤1/100*(N:ℝ)^2:=by
  have hm:=_ll (show L≤1/100*(N:ℝ) by
   linarith only [hN_ge_L,hLpos]) hNpos.le
  linarith only [hm,show (N:ℝ)*(1/100*(N:ℝ))=1/100*(N:ℝ)^2 by ring]
 have h30L : 30*(N:ℝ)^2/L≤1/10*(N:ℝ)^2:=by
  rw [div_le_iff₀ hLpos]
  linarith only [_ll
   (show (300 : ℝ) ≤ L by linarith only [hL_num]) (sq_nonneg (N:ℝ))]
 have hN10_le : ((N/10 : ℕ) : ℝ)≤(N:ℝ)/10:=by
  have h : 10*((N/10 : ℕ) : ℝ)≤(N:ℝ):=by exact_mod_cast Nat.mul_div_le N 10
  linarith only [h]
 have hk₂_ge : (N:ℝ)/(25*(Dε:ℝ))≤(k₂ : ℝ):=by
  have h1 : (c_thr : ℝ)<3*((k₂ : ℝ)+1):=by
   exact_mod_cast Nat.lt_mul_div_succ c_thr (by norm_num : 0<3)
  have h2 : (N:ℝ)≤(c_thr : ℝ)*(7*(Dε:ℝ)) :=
   (div_le_iff₀ (mul_pos (by norm_num) hDpos)).mp hct_ge
  have h3 : 21*(Dε:ℝ)≤1/100*(N:ℝ):=by nlinarith only [hN_ge_L,hL,hDpos]
  rw [div_le_iff₀ (mul_pos (by norm_num) hDpos)]
  have hm:=_ll h1.le hDpos.le
  nlinarith only [h2,h3,hm,hDpos]
 have hk₂_r : k₂ ≤ r:=by
  have hk_ct : (k₂ : ℝ)≤(c_thr : ℝ):=by exact_mod_cast Nat.div_le_self c_thr 3
  have hcr : (c_thr : ℝ)≤(r:ℝ):=by nlinarith only [hct_le,hr_ge,hD1,hNpos]
  exact_mod_cast hk_ct.trans hcr
 have hov : (N:ℝ)*log 2+(k₂ : ℝ)*L+2*(w:ℝ)*(N:ℝ)*L ≤
   2*(N:ℝ)^2:=by
  have hkN : (k₂ : ℝ)≤(N:ℝ):=le_trans (by exact_mod_cast hk₂_r) hr_le
  have h1 : (N:ℝ)*log 2≤(N:ℝ)*L :=
   _ll (by linarith only [hlog2,hL_num]) hNpos.le
  have h2 : (k₂ : ℝ)*L≤(N:ℝ)*L:=_lr hkN hLpos.le
  linarith only [h1,h2,hNL_le,hwNL,sq_nonneg (N:ℝ)]
 have hsav_k2 : 3*(N:ℝ)^2≤(k₂ : ℝ)*((N:ℝ)/2)*log (B:ℝ):=by
  have h1 : (N:ℝ)^2/(50*(Dε:ℝ))≤(k₂ : ℝ)*((N:ℝ)/2):=by
   have hm:=_lr hk₂_ge (show 0≤(N:ℝ)/2 by positivity)
   exact (le_of_eq (by ring)).trans hm
  have h2 : 3*(N:ℝ)^2≤((N:ℝ)^2/(50*(Dε:ℝ)))*(L/2):=by
   rw [div_mul_div_comm,le_div_iff₀ (mul_pos (mul_pos (by norm_num) hDpos) (by norm_num))]
   linarith only [_ll (show 300*(Dε:ℝ) ≤ L by
    linarith only [hL,hDpos]) (sq_nonneg (N:ℝ)),
    show (N:ℝ)^2*(300*(Dε:ℝ))=3*(N:ℝ)^2*(50*(Dε:ℝ)*2) by ring]
  exact h2.trans (mul_le_mul h1 hlogB_ge (by positivity)
   (mul_nonneg (_nc (α := ℝ) k₂) (by positivity)))
 have hlogB_nn : 0 ≤ log (B:ℝ):=by linarith only [hlogB_ge,hLpos]
 refine ⟨?_, ?_, ?_⟩
 ·refine hM_from_r2 _ (by positivity) ?_
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast; rw [Nat.cast_sub hk₂_r]
  have hrem : (N:ℝ)/2≤(r:ℝ) - ((N/10 : ℕ) : ℝ) - 3*(K:ℝ):=by
   linarith only [hr_ge,hN10_le,h3K_le]
  have hsav:=hsav_k2.trans (_lr
   (_ll hrem (_nc (α := ℝ) k₂)) hlogB_nn)
  have hdef : log (N:ℝ)=L:=rfl
  linarith only [hov,hsav,h30L,hdef,sq_nonneg (N:ℝ),
   show (((r:ℝ) - (k₂ : ℝ))*(r:ℝ)+(k₂ : ℝ)*(((N/10 : ℕ) : ℝ)+3*(K:ℝ)))*log (B:ℝ)=(r:ℝ)^2*log (B:ℝ) -
    (k₂ : ℝ)*((r:ℝ) - ((N/10 : ℕ) : ℝ) - 3*(K:ℝ))*log (B:ℝ) by ring]
 ·refine hM_from_r2 _ (by positivity) ?_
  have h30_ge : (N:ℝ)/35≤((N/30 : ℕ) : ℝ):=by
   have h : (N:ℝ)<30*(((N/30 : ℕ) : ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ N (by norm_num : 0<30)
   linarith only [h,hN_ge_L,hL_num]
  have h30_le : ((N/30 : ℕ) : ℝ)≤(N:ℝ)/30:=by
   have h : 30*((N/30 : ℕ) : ℝ)≤(N:ℝ):=by exact_mod_cast Nat.mul_div_le N 30
   linarith only [h]
  have h30_r : N/30 ≤ r:=by exact_mod_cast (show ((N/30 : ℕ) : ℝ)≤(r:ℝ) by
   linarith only [h30_le,hr_ge,hNpos])
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast; rw [Nat.cast_sub h30_r]
  have h1 : 1/40*(N:ℝ)^2≤(r:ℝ)*((N/30 : ℕ) : ℝ):=by
   have hm:=mul_le_mul hr_ge h30_ge (by positivity) (by linarith only [hr_ge,hNpos])
   linarith only [hm,sq_nonneg (N:ℝ)]
  have h2 : 3*(N:ℝ)^2≤(r:ℝ)*((N/30 : ℕ) : ℝ)*log (B:ℝ):=by
   have hm:=mul_le_mul h1 hlogB_ge (by positivity) (by linarith only [h1,sq_nonneg (N:ℝ)])
   have h3:=_ll (show (240 : ℝ) ≤ L by linarith only [hL_num])
    (sq_nonneg (N:ℝ))
   linarith only [hm,h3]
  have hdef : log (N:ℝ)=L:=rfl
  have hL1 : L≤(N:ℝ)*L:=le_mul_of_one_le_left hLpos.le (by exact_mod_cast hN1)
  have h2l : (N:ℝ)*log 2≤(N:ℝ)*L :=
   _ll (by linarith only [hlog2,hL_num]) hNpos.le
  linarith only [h2,hL1,h2l,hNL_le,h30L,hdef,sq_nonneg (N:ℝ),
   show (r:ℝ)*((r:ℝ) - ((N/30 : ℕ) : ℝ))*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) -
    (r:ℝ)*((N/30 : ℕ) : ℝ)*log (B:ℝ) by ring]
 ·refine hM_from_r2 _ (by positivity) ?_
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast; rw [Nat.cast_sub hk₂_r]
  have hrem : (N:ℝ)/2≤(r:ℝ) - 2*((N/10 : ℕ) : ℝ):=by
   linarith only [hr_ge,hN10_le]
  have hsav:=hsav_k2.trans (_lr
   (_ll hrem (_nc (α := ℝ) k₂)) hlogB_nn)
  have hdef : log (N:ℝ)=L:=rfl
  linarith only [hov,hsav,h30L,hdef,sq_nonneg (N:ℝ),
   show ((r:ℝ)*((r:ℝ) - (k₂ : ℝ))+(k₂ : ℝ)*(2*((N/10 : ℕ) : ℝ)))*log (B:ℝ)=(r:ℝ)^2*log (B:ℝ) -
    (k₂ : ℝ)*((r:ℝ) - 2*((N/10 : ℕ) : ℝ))*log (B:ℝ) by ring]
private lemma largeM_term_c4_le {N K w r B c_thr : ℕ} {M : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hN1 : 1 ≤ N)
  (hDε_pos : 0 < Dε) (hDε_rpos : (0:ℝ)<(Dε:ℝ)) (hDε_ge : (1000 : ℝ)≤(Dε:ℝ))
  (hL : 100000*(Dε:ℝ) < log (N:ℝ))
  (hL_num : 10000 ≤ log (N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL2_N : 100*log (N:ℝ)^2≤(N:ℝ))
  (hNL5 : log (N:ℝ)^5<(N:ℝ))
  (hNDε : (1000 : ℝ)*(Dε:ℝ)≤(N:ℝ))
  (hBpos : (0:ℝ)<(B:ℝ)) (hBr : (B:ℝ)=(w:ℝ)+3*(K:ℝ)+1)
  (hwr_r : (w:ℝ)+(r:ℝ)=(N:ℝ))
  (hr_ge : 99/100*(N:ℝ)≤(r:ℝ))
  (hw_lo : 2/5*(N:ℝ)/log (N:ℝ)≤(w:ℝ))
  (hw_hi : (w:ℝ)≤3/5*(N:ℝ)/log (N:ℝ))
  (h3K1 : 3*(K:ℝ)+1≤4*(N:ℝ)/log (N:ℝ)^2)
  (h4L : 4*(N:ℝ)/log (N:ℝ)^2≤1/100*(N:ℝ)/log (N:ℝ))
  (hN10_le : ((N/10 : ℕ) : ℝ)≤(N:ℝ)/10)
  (h3K_le : 3*(K:ℝ)≤(N:ℝ)/100)
  (hct_ge : (N:ℝ)/(7*(Dε:ℝ))≤(c_thr : ℝ))
  (hct_mul : 6*(Dε:ℝ)*(c_thr : ℝ)≤(N:ℝ))
  (hlog2 : log 2<1)
  (hM_from_r2 : ∀ X : ℝ,0 < X →
   log X≤(r:ℝ)^2*log (B:ℝ) - 30*(N:ℝ)^2/log (N:ℝ) →
   X ≤ exp M) :
  ((2^N*2^((c_thr/2)*w)*(9*w/10+3*K+1)^((c_thr/2)*r)*B^((r - c_thr/2)*r) : ℕ) : ℝ) ≤ exp M ∧
  ((N * N ^ N * N^(w * r)*(w - 9*w/10+3*K+2)^((r - N/10 - 3*K)*r)*B^(r^2 - (r - N/10 - 3*K)*r) : ℕ) : ℝ) ≤ exp M:=by
 set L:=log (N:ℝ)
 have _:=hN1; have _:=hDε_pos; have _:=hDε_rpos; have _:=hDε_ge
 have _:=hL2_N; have _:=hNL5; have _:=hNDε; have _:=hw_lo
 have _:=h3K1; have _:=h4L; have _:=hlog2
 have h7D : (0:ℝ)<7*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h15D : (0:ℝ)<15*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h20D : (0:ℝ)<20*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h3K_L : 3*(K:ℝ)+1≤1/100*(N:ℝ)/L:=h3K1.trans h4L
 have ht6 : ((2^N*2^((c_thr/2)*w)*(9*w/10+3*K+1)^((c_thr/2)*r)*B^((r - c_thr/2)*r) : ℕ) : ℝ) ≤ exp M:=by
  have hB1 : 1 ≤ B:=Nat.pos_of_ne_zero (fun h=>by simp [h] at hBpos)
  have hp6 : (0:ℝ)<((2^N*2^((c_thr/2)*w)*(9*w/10+3*K+1)^((c_thr/2)*r)*B^((r - c_thr/2)*r) : ℕ) : ℝ) :=
   _np.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)))
    (Nat.pow_pos (by omega))) (Nat.pow_pos hB1))
  refine hM_from_r2 _ hp6 ?_
  set k₄ := c_thr/2
  have hk₄_ge : (N:ℝ)/(15*(Dε:ℝ))≤(k₄ : ℝ):=by
   have hc : (c_thr : ℝ)<2*((k₄ : ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ c_thr (by norm_num : 0<2)
   rw [div_le_iff₀ h15D]
   have h0:=(div_le_iff₀ h7D).mp hct_ge; nlinarith only [hc,h0,hNDε, hDε_rpos]
  have hk₄_r : k₄ ≤ r:=by
   have : (k₄ : ℝ)≤(r:ℝ):=by
    have hk : (k₄ : ℝ)≤(c_thr : ℝ):=by exact_mod_cast Nat.div_le_self c_thr 2
    nlinarith only [hk,hct_mul,hr_ge,hDε_ge,hNpos]
   exact_mod_cast this
  set Bs:=9*w/10+3*K+1
  have hBs_pos : (0:ℝ)<(Bs : ℝ):=_np.mpr (by omega)
  have hlog_diff : log (Bs : ℝ) - log (B:ℝ) ≤ -(1/20):=by
   rw [← _ld hBs_pos.ne' hBpos.ne']
   refine (Real.log_le_sub_one_of_pos (div_pos hBs_pos hBpos)).trans ?_
   rw [sub_le_iff_le_add,div_le_iff₀ hBpos]
   have hw9 : ((9*w/10 : ℕ) : ℝ)≤9/10*(w:ℝ):=by
    have h9 : 10*((9*w/10 : ℕ) : ℝ)≤9*(w:ℝ):=by
     exact_mod_cast Nat.mul_div_le (9*w) 10
    linarith only [h9]
   have hBs_r : (Bs : ℝ)=((9*w/10 : ℕ) : ℝ)+3*(K:ℝ)+1:=by
    simp [Bs,add_assoc]
   have hKw : 3*(K:ℝ)+1≤1/10*(w:ℝ):=by
    have a1:=h3K_L; have a2:=hw_lo
    rw [mul_div_assoc] at a1 a2
    linarith only [a1,a2,show (0:ℝ)≤(N:ℝ)/L from div_nonneg hNpos.le hLpos.le]
   linarith only [hw9,hBs_r,hBr,hKw]
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity)]
  simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub hk₄_r]
  have hkr : (N:ℝ)^2/(20*(Dε:ℝ))≤(k₄ : ℝ)*(r:ℝ):=by
   rw [div_le_iff₀ h20D]
   have h0:=(div_le_iff₀ h15D).mp hk₄_ge
   nlinarith only [h0,hr_ge,hNpos,hDε_rpos]
  have hsav : (k₄ : ℝ)*(r:ℝ)*(log (Bs : ℝ) - log (B:ℝ)) ≤
    -(N:ℝ)^2/(400*(Dε:ℝ)):=by
   calc
    (k₄ : ℝ)*(r:ℝ)*(log (Bs : ℝ) - log (B:ℝ))
     ≤ (k₄ : ℝ)*(r:ℝ)*(-(1/20)) :=
      _ll hlog_diff (by positivity)
    _≤((N:ℝ)^2/(20*(Dε:ℝ)))*(-(1/20)):=by linarith only [hkr]
    _ = -(N:ℝ)^2/(400*(Dε:ℝ)):=by ring
  have hov : (N:ℝ)*log 2+(k₄ : ℝ)*(w:ℝ)*log 2 ≤
    (N:ℝ)^2/L:=by
   have hk₄_N : (k₄ : ℝ)≤(N:ℝ) :=
    le_trans (Nat.cast_le.mpr hk₄_r) (by linarith only [hwr_r,_nc (α := ℝ) w])
   have hkw : (k₄ : ℝ)*(w:ℝ)≤3/5*(N:ℝ)^2/L:=by
    calc
     (k₄ : ℝ)*(w:ℝ)≤(N:ℝ)*(3/5*(N:ℝ)/L) :=
       mul_le_mul hk₄_N hw_hi (_nc (α := ℝ) _) (by positivity)
     _=3/5*(N:ℝ)^2/L:=by ring
   have hN_sm : (N:ℝ)≤1/5*(N:ℝ)^2/L:=by
    rw [le_div_iff₀ hLpos]
    have t : 5*L≤(N:ℝ):=by nlinarith only [hL2_N,hL_num]
    nlinarith only [_ll t hNpos.le]
   have hl2p : 0 ≤ log 2:=(_lp (by norm_num : (1:ℝ)<2)).le
   have c1 : (N:ℝ)*log 2≤(N:ℝ):=by nlinarith only [hlog2,hNpos]
   have c2 : (k₄ : ℝ)*(w:ℝ)*log 2≤(k₄ : ℝ)*(w:ℝ):=by
    nlinarith only [hlog2,show (0:ℝ)≤(k₄ : ℝ)*(w:ℝ) by positivity]
   have c3 : 1/5*(N:ℝ)^2/L+3/5*(N:ℝ)^2/L≤(N:ℝ)^2/L:=by
    have : (0:ℝ)≤(N:ℝ)^2/L:=by positivity
    linarith only [this,show 1/5*(N:ℝ)^2/L+3/5*(N:ℝ)^2/L =
     4/5*((N:ℝ)^2/L) by ring]
   have _:=hl2p; linarith only [c1,c2,hN_sm,hkw,c3]
  have hgap31 : 31*((N:ℝ)^2/L)≤(N:ℝ)^2/(400*(Dε:ℝ)):=by
   rw [← mul_div_assoc,div_le_div_iff₀ hLpos (mul_pos (by norm_num) hDε_rpos)]
   have t : 12400*(Dε:ℝ) ≤ L:=by linarith only [hL,hDε_rpos]
   have m:=_ll t (sq_nonneg (N:ℝ))
   linarith only [m,show 31*(N:ℝ)^2*(400*(Dε:ℝ)) =
    (N:ℝ)^2*(12400*(Dε:ℝ)) by ring]
  linarith only [hsav,hov,hgap31,
   show 30*(N:ℝ)^2/L=30*((N:ℝ)^2/L) by ring,
   show (k₄ : ℝ)*(r:ℝ)*log (Bs : ℝ)+((r:ℝ) - (k₄ : ℝ))*(r:ℝ)*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) +
    (k₄ : ℝ)*(r:ℝ)*(log (Bs : ℝ) - log (B:ℝ)) by ring,
   show -(N:ℝ)^2/(400*(Dε:ℝ)) = -((N:ℝ)^2/(400*(Dε:ℝ))) by ring]
 have ht7 : ((N * N ^ N * N^(w * r)*(w - 9*w/10+3*K+2)^((r - N/10 - 3*K)*r)*B^(r^2 - (r - N/10 - 3*K)*r) : ℕ) : ℝ) ≤ exp M:=by
  have hB1 : 1 ≤ B:=Nat.pos_of_ne_zero (fun h=>by simp [h] at hBpos)
  have hp7 : (0:ℝ)<((N * N ^ N * N^(w * r)*(w - 9*w/10+3*K+2)^((r - N/10 - 3*K)*r)*B^(r^2 - (r - N/10 - 3*K)*r) : ℕ) : ℝ) :=
   _np.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN1
    (Nat.pow_pos hN1)) (Nat.pow_pos hN1)) (Nat.pow_pos (by omega))) (Nat.pow_pos hB1))
  refine hM_from_r2 _ hp7 ?_
  set t₀ := r - N/10 - 3*K
  have ht₀_le : t₀ ≤ r:=by omega
  have ht₀_sub : t₀ * r ≤ r^2:=by rw [sq]; exact Nat.mul_le_mul_right r ht₀_le
  have hsub1 : N/10+3*K ≤ r:=by
   have : ((N/10 : ℕ) : ℝ)+3*(K:ℝ)≤(r:ℝ):=by
    linarith only [hN10_le,h3K_le,hr_ge,hNpos]
   exact_mod_cast this
  have ht₀_ge : 4/5*(N:ℝ)≤(t₀ : ℝ):=by
   have he : (t₀ : ℝ)=(r:ℝ) - ((N/10 : ℕ) : ℝ) - 3*(K:ℝ):=by
    rw [show t₀ = r - (N/10+3*K) by omega,Nat.cast_sub hsub1]; push_cast; ring
   linarith only [he,hN10_le,h3K_le,hr_ge,hNpos]
  set Bsm:=w - 9*w/10+3*K+2
  have hBsm_pos : (0:ℝ)<(Bsm : ℝ):=_np.mpr (by omega)
  have hrat_sm : (Bsm : ℝ)/(B:ℝ)≤1/5:=by
   rw [div_le_iff₀ hBpos]
   have h9w_le : 9*w/10 ≤ w:=by omega
   have h9w_ge : 9/10*(w:ℝ) - 1≤((9*w/10 : ℕ) : ℝ):=by
    have h9 : (9:ℝ)*(w:ℝ)<10*(((9*w/10 : ℕ) : ℝ)+1):=by
     exact_mod_cast Nat.lt_mul_div_succ (9*w) (by norm_num : 0<10)
    linarith only [h9]
   have hBsm_r : (Bsm : ℝ)=(w:ℝ) - ((9*w/10 : ℕ) : ℝ)+3*(K:ℝ)+2:=by
    simp [Bsm,Nat.cast_sub h9w_le,add_assoc]
   have h2_small : (3:ℝ)≤1/100*(N:ℝ)/L:=by
    rw [le_div_iff₀ hLpos]; nlinarith only [hL2_N,hL_num]
   have hwl:=hw_lo; have h3k:=h3K_L; have h2s:=h2_small
   rw [mul_div_assoc] at hwl h3k h2s
   linarith only [h9w_ge,hBsm_r,hBr,hwl,h3k,h2s,_nc (α := ℝ) K,
    show (0:ℝ)≤(N:ℝ)/L by positivity]
  have hlog5 : (3/2 : ℝ) ≤ log 5:=by
   rw [Real.le_log_iff_exp_le (by norm_num)]
   have he1 : exp 1<2.72:=lt_trans Real.exp_one_lt_d9 (by norm_num)
   have he3 : exp (3/2)*exp (3/2)=exp 1*exp 1*exp 1:=by
    simp only [← Real.exp_add]; norm_num
   have ep1:=_ep 1
   have ep2:=_ep (3/2)
   have h25 : exp (3/2)*exp (3/2)<25:=by nlinarith only [he1,he3,ep1]
   nlinarith only [h25,ep2]
  have hlog_diff : log (Bsm : ℝ) - log (B:ℝ) ≤ -(3/2):=by
   rw [← _ld hBsm_pos.ne' hBpos.ne']
   refine (_le (div_pos hBsm_pos hBpos) hrat_sm).trans ?_
   rw [one_div,Real.log_inv]; linarith only [hlog5]
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity)]
  simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub ht₀_sub]; push_cast
  have htr : 7/10*(N:ℝ)^2≤(t₀ : ℝ)*(r:ℝ):=by
   have hm:=mul_le_mul ht₀_ge hr_ge (by positivity) (by positivity)
   linarith only [hm,sq_nonneg (N:ℝ),
    show 4/5*(N:ℝ)*(99/100*(N:ℝ))=99/125*(N:ℝ)^2 by ring]
  have hsav : (t₀ : ℝ)*(r:ℝ)*(log (Bsm : ℝ) - log (B:ℝ)) ≤
    -(1:ℝ)*(N:ℝ)^2:=by
   have hm:=_ll hlog_diff (show 0≤(t₀ : ℝ)*(r:ℝ) by positivity)
   linarith only [hm,htr,sq_nonneg (N:ℝ)]
  have hwrL : (w:ℝ)*(r:ℝ)*L≤3/5*(N:ℝ)^2:=by
   have hr_N : (r:ℝ)≤(N:ℝ):=by linarith only [hwr_r,_nc (α := ℝ) w]
   have hwL : (w:ℝ)*L≤3/5*(N:ℝ):=(le_div_iff₀ hLpos).mp hw_hi
   have m1:=_lr hr_N (mul_nonneg (_nc (α := ℝ) w) hLpos.le)
   have m2:=_lr hwL hNpos.le
   linarith only [m1,m2,show (r:ℝ)*((w:ℝ)*L)=(w:ℝ)*(r:ℝ)*L by ring,
    show (N:ℝ)*((w:ℝ)*L)=(w:ℝ)*L*(N:ℝ) by ring,
    show 3/5*(N:ℝ)*(N:ℝ)=3/5*(N:ℝ)^2 by ring]
  have h30L : 30*(N:ℝ)^2/L≤1/10*(N:ℝ)^2:=by
   rw [div_le_iff₀ hLpos]
   have m:=_ll hL_num (sq_nonneg (N:ℝ))
   linarith only [m,sq_nonneg (N:ℝ),
    show 1/10*(N:ℝ)^2*L=1/10*((N:ℝ)^2*L) by ring]
  have hNL : L+(N:ℝ)*L≤1/10*(N:ℝ)^2:=by
   have t1 : 20*L≤(N:ℝ):=by nlinarith only [hL2_N,hL_num]
   have t2:=_ll t1 hNpos.le
   have t3 : (1:ℝ)≤(N:ℝ):=by linarith only [t1,hL_num]
   have t4:=_lr t3 hLpos.le
   linarith only [t2,t4,show (N:ℝ)*(20*L)=20*((N:ℝ)*L) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have hLdef : log (N:ℝ)=L:=rfl
  simp only [hLdef]
  linarith only [hsav,hwrL,h30L,hNL,sq_nonneg (N:ℝ),
   show (t₀ : ℝ)*(r:ℝ)*log (Bsm : ℝ)+((r:ℝ)^2 - (t₀ : ℝ)*(r:ℝ))*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) +
    (t₀ : ℝ)*(r:ℝ)*(log (Bsm : ℝ) - log (B:ℝ)) by ring]
 exact ⟨ht6,ht7⟩
private lemma largeM_term_hl_c1_le {N w r B h_thr c_thr : ℕ} {M : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ))
  (hDε_pos : 0 < Dε) (hDε_rpos : (0:ℝ)<(Dε:ℝ)) (hDε_ge : (1000 : ℝ)≤(Dε:ℝ))
  (hL : 100000*(Dε:ℝ) < log (N:ℝ))
  (hL_num : 10000 ≤ log (N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL2_N : 100*log (N:ℝ)^2≤(N:ℝ))
  (hNDε : (1000 : ℝ)*(Dε:ℝ)≤(N:ℝ))
  (hBpos : (0:ℝ)<(B:ℝ))
  (hlogB_ge : log (N:ℝ)/2 ≤ log (B:ℝ))
  (hwr_r : (w:ℝ)+(r:ℝ)=(N:ℝ))
  (hr_ge : 99/100*(N:ℝ)≤(r:ℝ))
  (hw_hi : (w:ℝ)≤3/5*(N:ℝ)/log (N:ℝ))
  (hN10_le : ((N/10 : ℕ) : ℝ)≤(N:ℝ)/10)
  (hN10_ge : (N:ℝ)/12≤((N/10 : ℕ) : ℝ))
  (hht_ge : (N:ℝ)/(11*(Dε:ℝ))≤(h_thr : ℝ))
  (hht_le : (h_thr : ℝ)≤(N:ℝ)/(10*(Dε:ℝ)))
  (hct_ge : (N:ℝ)/(7*(Dε:ℝ))≤(c_thr : ℝ))
  (hct_mul : 6*(Dε:ℝ)*(c_thr : ℝ)≤(N:ℝ))
  (hlog2 : log 2<1)
  (hM_from_r2 : ∀ X : ℝ,0 < X →
   log X≤(r:ℝ)^2*log (B:ℝ) - 30*(N:ℝ)^2/log (N:ℝ) →
   X ≤ exp M) :
  ((2*(2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10))) : ℕ) : ℝ) ≤ exp M ∧
  ((2^N * N^(2*(c_thr/5))*N^(2*w * N)*B^((r - c_thr/5)*r) : ℕ) : ℝ) ≤ exp M:=by
 set L:=log (N:ℝ)
 have _:=hDε_pos
 have hB1 : 1 ≤ B:=Nat.pos_of_ne_zero (fun h=>by simp [h] at hBpos)
 have hN1 : 1 ≤ N:=Nat.pos_of_ne_zero (fun h=>by simp [h] at hNpos)
 have h7D : (0:ℝ)<7*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h40D : (0:ℝ)<40*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h50D : (0:ℝ)<50*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h132D : (0:ℝ)<132*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h300D : (0:ℝ)<300*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
 have h30L : 30*(N:ℝ)^2/L≤(N:ℝ)^2:=by
  rw [div_le_iff₀ hLpos]
  have m:=_ll hL_num (sq_nonneg (N:ℝ))
  linarith only [m,sq_nonneg (N:ℝ)]
 have h10L_N : 10*L≤(N:ℝ):=by nlinarith only [hL2_N,hL_num]
 have hlogB_nn : 0 ≤ log (B:ℝ):=by linarith only [hlogB_ge,hLpos]
 have hl2_nn : 0 ≤ log 2:=(_lp (by norm_num : (1:ℝ)<2)).le
 have ht1 : ((2*(2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10))) : ℕ) : ℝ) ≤
   exp M:=by
  have hp1 : (0:ℝ) <
    ((2*(2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10))) : ℕ) : ℝ) :=
   _np.mpr (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))) (Nat.pow_pos hB1)))
  refine hM_from_r2 _ hp1 ?_
  have hht_10 : (h_thr : ℝ)≤(N:ℝ)/10:=hht_le.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith only [hDε_ge]))
  have hsub_le : h_thr*(N/10) ≤ r^2:=by
   have hm:=mul_le_mul hht_10 hN10_le (_nc (α := ℝ) _) (by positivity)
   have hr2:=mul_le_mul hr_ge hr_ge (by positivity) (_nc (α := ℝ) r)
   exact_mod_cast (show (h_thr : ℝ)*((N/10 : ℕ) : ℝ)≤(r:ℝ)^2 by
    linarith only [hm,hr2,sq_nonneg (N:ℝ),
     show (N:ℝ)/10*((N:ℝ)/10)=1/100*(N:ℝ)^2 by ring,
     show 99/100*(N:ℝ)*(99/100*(N:ℝ)) =
      9801/10000*(N:ℝ)^2 by ring,
     show (r:ℝ)*(r:ℝ)=(r:ℝ)^2 by ring])
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity)]
  simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub hsub_le]; push_cast
  have hsav : (N:ℝ)^2*L/(300*(Dε:ℝ)) ≤
    (h_thr : ℝ)*((N/10 : ℕ) : ℝ)*log (B:ℝ):=by
   have h1 : (N:ℝ)^2/(132*(Dε:ℝ))≤(h_thr : ℝ)*((N/10 : ℕ) : ℝ):=by
    calc
     (N:ℝ)^2/(132*(Dε:ℝ))
      = ((N:ℝ)/(11*(Dε:ℝ)))*((N:ℝ)/12):=by ring
     _≤(h_thr : ℝ)*((N/10 : ℕ) : ℝ) :=
       mul_le_mul hht_ge hN10_ge (by positivity) (_nc (α := ℝ) _)
   calc
    (N:ℝ)^2*L/(300*(Dε:ℝ))
     ≤ ((N:ℝ)^2/(132*(Dε:ℝ)))*(L/2):=by
      rw [div_mul_div_comm,div_le_div_iff₀ h300D (mul_pos h132D (by norm_num))]
      have m:=_ll hDε_rpos.le
       (mul_nonneg (sq_nonneg (N:ℝ)) hLpos.le)
      linarith only [m,
       show (N:ℝ)^2*L*(132*(Dε:ℝ)*2) =
        264*((Dε:ℝ)*((N:ℝ)^2*L)) by ring,
       show (N:ℝ)^2*L*(300*(Dε:ℝ)) =
        300*((Dε:ℝ)*((N:ℝ)^2*L)) by ring]
    _≤(h_thr : ℝ)*((N/10 : ℕ) : ℝ)*log (B:ℝ) :=
      mul_le_mul h1 hlogB_ge (by positivity) (by positivity)
  have hov : log 2+(N:ℝ)*log 2+(h_thr : ℝ)*(N:ℝ)*log 2 ≤
    (N:ℝ)^2:=by
   have c1 : log 2+(N:ℝ)*log 2≤1/2*(N:ℝ)^2:=by
    have t1 : (10:ℝ)≤(N:ℝ):=by linarith only [h10L_N,hL_num]
    have t2:=_ll t1 hNpos.le
    nlinarith only [hlog2,hl2_nn,t1,t2]
   have c2 : (h_thr : ℝ)*(N:ℝ)*log 2≤1/10*(N:ℝ)^2:=by
    have m1:=_lr hht_10 hNpos.le
    have m2 : (h_thr : ℝ)*(N:ℝ)*log 2≤(h_thr : ℝ)*(N:ℝ):=by
     nlinarith only [hlog2,show (0:ℝ)≤(h_thr : ℝ)*(N:ℝ) by positivity]
    linarith only [m1,m2,show (N:ℝ)/10*(N:ℝ)=1/10*(N:ℝ)^2 by ring]
   linarith only [c1,c2,sq_nonneg (N:ℝ)]
  have h2sav : 2*(N:ℝ)^2≤(N:ℝ)^2*L/(300*(Dε:ℝ)):=by
   rw [le_div_iff₀ h300D]
   have t : 600*(Dε:ℝ) ≤ L:=by linarith only [hL,hDε_rpos]
   have m:=_ll t (sq_nonneg (N:ℝ))
   linarith only [m,
    show 2*(N:ℝ)^2*(300*(Dε:ℝ))=(N:ℝ)^2*(600*(Dε:ℝ)) by ring]
  have _:=hlogB_nn
  linarith only [hsav,hov,h2sav,h30L,
   show ((r:ℝ)^2 - (h_thr : ℝ)*((N/10 : ℕ) : ℝ))*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) -
    (h_thr : ℝ)*((N/10 : ℕ) : ℝ)*log (B:ℝ) by ring]
 have ht2 : ((2^N * N^(2*(c_thr/5))*N^(2*w * N)*B^((r - c_thr/5)*r) : ℕ) : ℝ) ≤ exp M:=by
  have hp2 : (0:ℝ)<((2^N * N^(2*(c_thr/5))*N^(2*w * N)*B^((r - c_thr/5)*r) : ℕ) : ℝ) :=
   _np.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by norm_num)) (Nat.pow_pos hN1)) (Nat.pow_pos hN1)) (Nat.pow_pos hB1))
  refine hM_from_r2 _ hp2 ?_
  set k₁ := c_thr/5
  have hk₁_ge : (N:ℝ)/(40*(Dε:ℝ))≤(k₁ : ℝ):=by
   have hc : (c_thr : ℝ)<5*((k₁ : ℝ)+1):=by
    exact_mod_cast Nat.lt_mul_div_succ c_thr (by norm_num : 0<5)
   rw [div_le_iff₀ h40D]
   have h0:=(div_le_iff₀ h7D).mp hct_ge; nlinarith only [hc,h0,hNDε, hDε_rpos]
  have hk₁_r : k₁ ≤ r:=by
   have : (k₁ : ℝ)≤(r:ℝ):=by
    have hk : (k₁ : ℝ)≤(c_thr : ℝ):=by exact_mod_cast Nat.div_le_self c_thr 5
    nlinarith only [hk,hct_mul,hr_ge,hDε_ge,hNpos]
   exact_mod_cast this
  push_cast
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity)]
  simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub hk₁_r]
  have hLdef : log (N:ℝ)=L:=rfl
  simp only [hLdef]
  have hov : (N:ℝ)*log 2+2*(k₁ : ℝ)*L+2*(w:ℝ)*(N:ℝ)*L ≤
    2*(N:ℝ)^2:=by
   have hk₁_N : (k₁ : ℝ)≤(N:ℝ) :=
    le_trans (Nat.cast_le.mpr hk₁_r) (by linarith only [hwr_r,_nc (α := ℝ) w])
   have c1 : (N:ℝ)*log 2≤1/10*(N:ℝ)^2:=by
    have t1 : (10:ℝ)≤(N:ℝ):=by linarith only [h10L_N,hL_num]
    have t2:=_ll t1 hNpos.le
    nlinarith only [hlog2,t2]
   have c2 : 2*(k₁ : ℝ)*L≤1/5*(N:ℝ)^2:=by
    have m1:=_lr hk₁_N hLpos.le
    have m2:=_ll h10L_N hNpos.le
    linarith only [m1,m2,show (N:ℝ)*(10*L)=10*((N:ℝ)*L) by ring,
     show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
   have c3 : 2*(w:ℝ)*(N:ℝ)*L≤6/5*(N:ℝ)^2:=by
    have hwL : (w:ℝ)*L≤3/5*(N:ℝ):=(le_div_iff₀ hLpos).mp hw_hi
    have m:=_lr hwL hNpos.le
    linarith only [m,show (w:ℝ)*L*(N:ℝ)=(w:ℝ)*(N:ℝ)*L by ring,
     show 3/5*(N:ℝ)*(N:ℝ)=3/5*(N:ℝ)^2 by ring]
   linarith only [c1,c2,c3,sq_nonneg (N:ℝ)]
  have hsav : 3*(N:ℝ)^2≤(k₁ : ℝ)*(r:ℝ)*log (B:ℝ):=by
   have h1 : (N:ℝ)^2/(50*(Dε:ℝ))≤(k₁ : ℝ)*(r:ℝ):=by
    rw [div_le_iff₀ h50D]
    have h0:=(div_le_iff₀ h40D).mp hk₁_ge
    nlinarith only [h0,hr_ge,hNpos,hDε_rpos]
   have h2 : 3*(N:ℝ)^2≤((N:ℝ)^2/(50*(Dε:ℝ)))*(L/2):=by
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos h50D (by norm_num))]
    have t : 300*(Dε:ℝ) ≤ L:=by linarith only [hL,hDε_rpos]
    have m:=_ll t (sq_nonneg (N:ℝ))
    linarith only [m,
     show 3*(N:ℝ)^2*(50*(Dε:ℝ)*2) =
      (N:ℝ)^2*(300*(Dε:ℝ)) by ring]
   exact h2.trans (mul_le_mul h1 hlogB_ge (by positivity) (by positivity))
  linarith only [hov,hsav,h30L,
   show ((r:ℝ) - (k₁ : ℝ))*(r:ℝ)*log (B:ℝ) =
    (r:ℝ)^2*log (B:ℝ) - (k₁ : ℝ)*(r:ℝ)*log (B:ℝ) by ring]
 exact ⟨ht1,ht2⟩
theorem eventually_card_largeM_le_F0 : ∀ᶠ N : ℕ in atTop,
  letI:=Classical.decPred fun op : Fin N → Fin N → Fin N =>
   Dε * maxIndepCard op<(Dε - 1)*N
  (((allSemigroups N).filter fun op=>Dε * maxIndepCard op<(Dε - 1)*N).card : ℝ) ≤
   (F0 N : ℝ):=by
 have hDε_pos : 0 < Dε := by unfold Dε; positivity
 have hDε_rpos : (0:ℝ)<(Dε:ℝ):=_np.mpr hDε_pos
 filter_upwards [eventually_log_F0_ge,eventually_phi_gaps,tendsto_log_nat.eventually_gt_atTop (100000*(Dε:ℝ)),tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/40000)),(tendsto_pow_log_div_nat 5).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
  with N hF0_ge haps hL hrat hL5
 classical
 dsimp only at hF0_ge haps hL hrat hL5 ⊢
 rcases haps with ⟨hgap_lo,_,hgap_hi,_⟩
 set L:=log (N:ℝ)
 have hDε_ge : (1000 : ℝ)≤(Dε:ℝ):=by
  have : 10^3 ≤ Dε := by unfold Dε; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact_mod_cast this
 have hL_num : 10000 ≤ L:=by nlinarith
 have hLpos : 0 < L:=by linarith
 have hNpos : (0:ℝ)<(N:ℝ):=by
  rcases Nat.eq_zero_or_pos N with rfl | h
  ·simp [L] at hL_num; linarith
  ·exact _np.mpr h
 have hNL5 : L^5<(N:ℝ):=by simpa using (div_lt_iff₀ hNpos).mp hL5
 have hL2_N : 100*L^2≤(N:ℝ):=by
  have hL2 : (100 : ℝ) ≤ L^2:=by nlinarith only [hL_num]
  have hL3 : (100 : ℝ) ≤ L^3:=by
   linarith only [_lr hL2 hLpos.le,hL_num,
    show L^2*L = L^3 by ring]
  have hm : 100*L^2 ≤ L^3*L^2:=_lr hL3 (sq_nonneg L)
  linarith only [hm,hNL5,show L^3*L^2=L^5 by ring]
 have hN_ge : 1000 ≤ N:=Nat.cast_le.mp (show (1000 : ℝ)≤(N:ℝ) by
  nlinarith only [hL2_N,hL_num])
 have hN1 : 1 ≤ N:=by omega
 set K : ℕ:=Nat.floor ((N:ℝ)/L^2)
 have hK_le : (K:ℝ)≤(N:ℝ)/L^2:=Nat.floor_le (by positivity)
 have hK_gt : (N:ℝ)/L^2 - 1<(K:ℝ):=Nat.sub_one_lt_floor _
 have h1_2L2 : (1:ℝ)≤(N:ℝ)/(2*L^2) :=
  (one_le_div (by positivity)).mpr (by linarith only [hL2_N,sq_nonneg L])
 have hK_ge : (N:ℝ)/(2*L^2)≤(K:ℝ):=by
  have heq : (N:ℝ)/L^2 - (N:ℝ)/(2*L^2)=(N:ℝ)/(2*L^2):=by
   field_simp; ring
  linarith only [hK_gt,h1_2L2,heq]
 have hK_pos : 0 < K:=_np.mp (lt_of_lt_of_le zero_lt_one (h1_2L2.trans hK_ge))
 have hK_small : 30*K ≤ N:=by
  have h1 : (K:ℝ)*L^2≤(N:ℝ):=(le_div_iff₀ (sq_pos_of_pos hLpos)).mp hK_le
  have h2 : (30 : ℝ) ≤ L^2:=by nlinarith only [hL_num]
  have h3:=_ll h2 (_nc (α := ℝ) K)
  exact_mod_cast (show (30 : ℝ)*(K:ℝ)≤(N:ℝ) by
   linarith only [h1,h3,show (K:ℝ)*30=30*(K:ℝ) by ring])
 have h3K1 : 3*(K:ℝ)+1≤4*(N:ℝ)/L^2:=by
  have h1 : (1:ℝ)≤(N:ℝ)/L^2 :=
   (one_le_div (by positivity)).mpr (by linarith only [hL2_N,sq_nonneg L])
  have h2 : 3*((N:ℝ)/L^2)+(N:ℝ)/L^2=4*(N:ℝ)/L^2:=by ring
  linarith only [hK_le,h1,h2]
 rw [Finset.filter_congr_decidable]
 set S:=(allSemigroups N).filter fun op=>Dε * maxIndepCard op<(Dε - 1)*N
 have hfiber_real : ∀ (steps : List (CompStep N)) (R : Finset (Fin N))
   (E : Fin N → Finset (Fin N)),
   (∀ x,(E x).card≤3*K) →
   let F:=S.filter fun op=>ValidSteps op K Finset.univ steps R ∧ ∀ x,leftHit op x R = E x
   (F.card : ℝ) ≤ exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
  intro steps R E hE F
  by_cases hFne : F.card=0
  ·rw [hFne,Nat.cast_zero]; exact (_ep _).le
  have hF_prop : ∀ op ∈ F,Assoc op ∧ ValidSteps op K Finset.univ steps R∧(∀ x,leftHit op x R = E x) ∧ Dε * maxIndepCard op<(Dε - 1)*N:=by
   intro op hop
   rcases _mf.mp hop with ⟨hopS,hv,hleft⟩
   rcases _mf.mp hopS with ⟨hopA,hmax⟩
   exact ⟨(_mf.mp hopA).2,hv,hleft,hmax⟩
  set w:=Rᶜ.card
  set r:=R.card
  have hwr : w + r = N:=by dsimp [w,r]; simp [Finset.card_compl_add_card]
  have hwr_r : (w:ℝ)+(r:ℝ)=(N:ℝ):=by exact_mod_cast hwr
  set B:=w+3*K+1
  have hB1 : 1 ≤ B:=by omega
  have hBpos : (0:ℝ)<(B:ℝ):=by positivity
  have hBr : (B:ℝ)=(w:ℝ)+3*(K:ℝ)+1:=by simp [B,add_assoc]
  have hlogB_nn : 0 ≤ log (B:ℝ):=_ln (by exact_mod_cast hB1)
  have hr2_phi : B < N → (r:ℝ)^2*log (B:ℝ) ≤
    phi N B+8*(N:ℝ)^2/L:=by
   intro hBN
   have hlogB_le : log (B:ℝ) ≤ L :=
    _le hBpos (by exact_mod_cast hBN.le)
   have hsub : (r:ℝ)≤((N - B : ℕ) : ℝ)+(3*(K:ℝ)+1):=by
    rw [Nat.cast_sub hBN.le]; linarith only [hwr_r,hBr]
   have hnb_le : ((N - B : ℕ) : ℝ)≤(N:ℝ):=by
    rw [Nat.cast_sub hBN.le]; linarith only [hBpos]
   have hr_le : (r:ℝ)≤(N:ℝ):=by linarith only [hwr_r,_nc (α := ℝ) w]
   have hdiff : (r:ℝ)^2 - ((N - B : ℕ) : ℝ)^2≤2*(N:ℝ)*(3*(K:ℝ)+1):=by
    have h1 : (r:ℝ) - ((N - B : ℕ) : ℝ)≤3*(K:ℝ)+1:=by linarith only [hsub]
    have h2 : (r:ℝ)+((N - B : ℕ) : ℝ)≤2*(N:ℝ):=by linarith only [hr_le,hnb_le]
    have hnn : 0≤(r:ℝ)+((N - B : ℕ) : ℝ):=by positivity
    rcases le_or_gt ((r:ℝ) - ((N - B : ℕ) : ℝ)) 0 with hn | hp
    ·have hle : (r:ℝ)^2 - ((N - B : ℕ) : ℝ)^2≤0:=by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hnn hn,
       show ((r:ℝ)+((N - B : ℕ) : ℝ))*((r:ℝ) - ((N - B : ℕ) : ℝ)) =
        (r:ℝ)^2 - ((N - B : ℕ) : ℝ)^2 by ring]
     exact hle.trans (by positivity)
    ·calc (r:ℝ)^2 - ((N - B : ℕ) : ℝ)^2
       = ((r:ℝ)+((N - B : ℕ) : ℝ))*((r:ℝ) - ((N - B : ℕ) : ℝ)):=by ring
      _≤(2*(N:ℝ))*(3*(K:ℝ)+1):=mul_le_mul h2 h1 hp.le (by positivity)
   have h2 : (3:ℝ)*(K:ℝ)+1≤4*(N:ℝ)/L^2:=h3K1
   have h3 : 2*(N:ℝ)*(3*(K:ℝ)+1)≤2*(N:ℝ)*(4*(N:ℝ)/L^2) :=
    _ll h2 (by positivity)
   have herr : 2*(N:ℝ)*(3*(K:ℝ)+1)*log (B:ℝ) ≤
     8*(N:ℝ)^2/L :=
    (mul_le_mul h3 hlogB_le hlogB_nn (by positivity)).trans
     (le_of_eq (by field_simp; ring))
   dsimp [phi]
   have hm:=_lr hdiff hlogB_nn
   linarith only [hm,herr,
    show ((r:ℝ)^2 - ((N - B : ℕ) : ℝ)^2)*log (B:ℝ) =
     (r:ℝ)^2*log (B:ℝ) - ((N - B : ℕ) : ℝ)^2*log (B:ℝ) by ring]
  have hlog_basic : ((F.card : ℝ) > 0) →
    (log (F.card : ℝ) ≤ log (F0 N : ℝ) - 20*(N:ℝ)^2/L) →
    (F.card : ℝ) ≤ exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L) :=
   fun hpos hle=>(Real.log_le_iff_le_exp hpos).mp hle
  have hFc_pos : (0:ℝ)<(F.card : ℝ):=_np.mpr (Nat.pos_of_ne_zero hFne)
  refine hlog_basic hFc_pos ?_
  have hbasic_log : log (F.card : ℝ)≤(r:ℝ)^2*log (B:ℝ):=by
   have hb : (F.card : ℝ)≤((B^(r^2) : ℕ) : ℝ):=Nat.cast_le.mpr
    (card_fiber_basic_le F steps R E (fun op hop=>⟨(hF_prop op hop).1,(hF_prop op hop).2.1,(hF_prop op hop).2.2.1⟩) hE)
   exact (_le hFc_pos hb).trans (by rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow])
  have h28L : 28*(N:ℝ)^2/L≤1/300*(N:ℝ)^2:=by
   rw [div_le_iff₀ hLpos,mul_assoc,mul_comm ((N:ℝ)^2) L,← mul_assoc]
   exact _lr (by linarith only [hL_num]) (sq_nonneg (N:ℝ))
  rcases lt_or_ge (B:ℝ) (9/20*(N:ℝ)/L) with hBlo | hBge
  ·
   have hBN : B < N:=by
    have h1 : 9/20*(N:ℝ)/L≤(N:ℝ):=by
     rw [div_le_iff₀ hLpos]
     linarith only [hNpos,_ll
      (show (1:ℝ) ≤ L by linarith only [hL_num]) hNpos.le]
    exact Nat.cast_lt.mp (lt_of_lt_of_le hBlo h1)
   have h1:=hr2_phi hBN; have h2:=hgap_lo B hB1 hBlo
   rw [mul_div_assoc] at h1 h28L ⊢
   linarith only [hbasic_log,h1,h2,h28L]
  rcases lt_or_ge (11/20*(N:ℝ)/L) (B:ℝ) with hBhi | hBmid
  ·
   rcases lt_or_ge B N with hBN | hBN
   ·have h1:=hr2_phi hBN; have h2:=hgap_hi B hBhi hBN
    rw [mul_div_assoc] at h1 h28L ⊢
    linarith only [hbasic_log,h1,h2,h28L]
   ·
    have hK3 : 4*(N:ℝ)/L^2≤(N:ℝ)/3:=by
     rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num)]
     have hL2 : (12 : ℝ) ≤ L^2:=by nlinarith only [hL_num]
     linarith only [_ll hL2 hNpos.le]
    have hr_small : (r:ℝ)≤(N:ℝ)/3:=by
     have hNB : (N:ℝ)≤(B:ℝ):=by exact_mod_cast hBN
     linarith only [hNB,hBr,hwr_r,h3K1,hK3]
    have hB2N : (B:ℝ)≤2*(N:ℝ):=by
     have hwN : (w:ℝ)≤(N:ℝ):=by linarith only [hwr_r,_nc (α := ℝ) r]
     linarith only [hBr,hwN,h3K1,hK3,hNpos]
    have hlogB2 : log (B:ℝ)≤2*L:=by
     refine (_le hBpos hB2N).trans ?_
     rw [_lm (by norm_num) hNpos.ne']
     have hdef : log (N:ℝ)=L:=rfl
     rw [hdef]; linarith only [Real.log_two_lt_d9,hL_num]
    have hr2B : (r:ℝ)^2*log (B:ℝ)≤2/9*(N:ℝ)^2*L:=by
     have h1 : (r:ℝ)^2≤((N:ℝ)/3)^2 :=
      pow_le_pow_left₀ (_nc (α := ℝ) _) hr_small 2
     have hm:=mul_le_mul h1 hlogB2 hlogB_nn (by positivity)
     linarith only [hm,
      show ((N:ℝ)/3)^2*(2*L)=2/9*(N:ℝ)^2*L by ring]
    have hF0_half : 1/2*(N:ℝ)^2*L ≤ log (F0 N : ℝ):=by
     have h1 : log (2*L)<1/40000*L:=(div_lt_iff₀ hLpos).mp hrat
     have h2 : 4*log (2*L)/L<4/40000:=by
      rw [mul_div_assoc]; linarith only [hrat]
     have hc : 1/2*L ≤ L - log (2*L) - 1 - 4*log (2*L)/L:=by
      linarith only [h1,h2,hL_num]
     linarith only [hF0_ge,_ll hc (sq_nonneg (N:ℝ)),
      show (N:ℝ)^2*(1/2*L)=1/2*(N:ℝ)^2*L by ring]
    have hgapN : 20*(N:ℝ)^2/L≤1/4*(N:ℝ)^2*L:=by
     have h1 : 20*(N:ℝ)^2/L≤(N:ℝ)^2:=by
      rw [div_le_iff₀ hLpos]
      linarith only [_ll
       (show (20 : ℝ) ≤ L by linarith only [hL_num]) (sq_nonneg (N:ℝ))]
     have h2 : (N:ℝ)^2*4≤(N:ℝ)^2*L :=
      _ll (by linarith only [hL_num]) (sq_nonneg (N:ℝ))
     linarith only [h1,h2,sq_nonneg (N:ℝ)]
    have hN2L : 0≤(N:ℝ)^2*L:=by positivity
    linarith only [hbasic_log,hr2B,hF0_half,hgapN,hN2L]
  ·
   have hBN : B < N:=Nat.cast_lt.mp (lt_of_le_of_lt hBmid (by
    rw [div_lt_iff₀ hLpos]
    linarith only [hNpos,_ll
     (show (1:ℝ) ≤ L by linarith only [hL_num]) hNpos.le]))
   have hr2_F0 : (r:ℝ)^2*log (B:ℝ) ≤
     log (F0 N : ℝ)+8*(N:ℝ)^2/L :=
    (hr2_phi hBN).trans (add_le_add_left (phi_le_log_F0 hB1 hBN) _)
   have h4L : 4*(N:ℝ)/L^2≤1/100*(N:ℝ)/L:=by
    rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]
    have hm:=_ll (show (400 : ℝ) ≤ L by linarith only [hL_num])
     (mul_nonneg hNpos.le hLpos.le)
    linarith only [hm,
     show 400*((N:ℝ)*L)=400*(N:ℝ)*L by ring,
     show L*((N:ℝ)*L)=(N:ℝ)*L^2 by ring]
   have hw_lo : 2/5*(N:ℝ)/L≤(w:ℝ):=by
    have h3K_L : 3*(K:ℝ)+1≤1/100*((N:ℝ)/L):=by
     simpa only [mul_div_assoc] using h3K1.trans h4L
    have hb : 9/20*((N:ℝ)/L)≤(B:ℝ):=by rwa [mul_div_assoc] at hBge
    rw [mul_div_assoc]
    linarith only [hb,hBr,h3K_L,show (0:ℝ)≤(N:ℝ)/L by positivity]
   have hw_hi : (w:ℝ)≤3/5*(N:ℝ)/L:=by
    have hb:=hBmid
    rw [mul_div_assoc] at hb ⊢
    linarith only [hb,hBr,_nc (α := ℝ) K,
     show (0:ℝ)≤(N:ℝ)/L by positivity]
   have hw_small : 10*Dε * w ≤ N:=by
    have h1 : (w:ℝ)*L≤3/5*(N:ℝ):=(le_div_iff₀ hLpos).mp hw_hi
    have h2:=_ll h1 (show (0:ℝ)≤10*(Dε:ℝ) by positivity)
    have h3:=_lr
     (show 6*(Dε:ℝ) ≤ L by linarith only [hL,hDε_rpos]) hNpos.le
    have h4 : (10*(Dε:ℝ)*(w:ℝ))*L≤(N:ℝ)*L:=by
     linarith only [h2,h3,
      show 10*(Dε:ℝ)*((w:ℝ)*L)=(10*(Dε:ℝ)*(w:ℝ))*L by ring,
      show 10*(Dε:ℝ)*(3/5*(N:ℝ))=6*(Dε:ℝ)*(N:ℝ) by ring,
      show L*(N:ℝ)=(N:ℝ)*L by ring]
    exact_mod_cast (mul_le_mul_iff_left₀ hLpos).mp h4
   have hr_ge : 99/100*(N:ℝ)≤(r:ℝ):=by
    have hw1 : (w:ℝ)≤1/100*(N:ℝ):=hw_hi.trans (by
     rw [div_le_iff₀ hLpos]
     linarith only [_ll
      (show (60 : ℝ) ≤ L by linarith only [hL_num]) hNpos.le])
    linarith only [hwr_r,hw1]
   have hlogB_le : log (B:ℝ) ≤ L :=
    _le hBpos (by exact_mod_cast hBN.le)
   have hlogB_ge : L/2 ≤ log (B:ℝ):=by
    have hBsq : (N:ℝ)≤(B:ℝ)^2:=by
     have h1 : (N:ℝ)/(3*L)≤(B:ℝ):=le_trans (by
      rw [div_le_div_iff₀ (by positivity) hLpos]
      have hnl : 0≤(N:ℝ)*L:=by positivity
      linarith only [hnl,show 9/20*(N:ℝ)*(3*L)=27/20*((N:ℝ)*L) by ring])
      hBge
     have h2 : 9*L^2≤(N:ℝ):=by linarith only [hL2_N,sq_nonneg L]
     calc
      (N:ℝ)≤((N:ℝ)/(3*L))^2:=by
        rw [div_pow,le_div_iff₀ (by positivity)]
        linarith only [_ll h2 hNpos.le,
         show (3*L)^2=9*L^2 by ring,
         show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
      _≤(B:ℝ)^2:=pow_le_pow_left₀ (by positivity) h1 2
    have:=_le hNpos hBsq
    rw [Real.log_pow] at this; push_cast at this; linarith
   have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
   have hmid:=card_fiber_largeM_middle_le F steps R E hN1 hF_prop hE hw_small hK_small
   dsimp only at hmid
   set h_thr:=N/(10*Dε)
   set c_thr:=N/(6*Dε)
   have hNDε : (1000 : ℝ)*(Dε:ℝ)≤(N:ℝ):=by
    have t1 : (1000 : ℝ)*(Dε:ℝ) ≤ L:=by linarith only [hL,hDε_rpos]
    have t2 : L ≤ L^2:=by nlinarith only [hL_num]
    linarith only [t1,t2,hL2_N,sq_nonneg L]
   have hht_ge : (N:ℝ)/(11*(Dε:ℝ))≤(h_thr : ℝ):=by
    have h10p : (0:ℝ)<10*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
    have h110p : (0:ℝ)<110*(Dε:ℝ):=mul_pos (by norm_num) hDε_rpos
    have t0 : (N:ℝ)/(10*(Dε:ℝ)) - 1≤(h_thr : ℝ):=by
     have h:=Nat.lt_mul_div_succ N (Nat.mul_pos (by norm_num : 0<10) hDε_pos)
     have hr : (N:ℝ)<10*(Dε:ℝ)*((h_thr : ℝ)+1):=by exact_mod_cast h
     rw [sub_le_iff_le_add,div_le_iff₀ h10p]
     linarith only [hr,show ((h_thr : ℝ)+1)*(10*(Dε:ℝ)) =
      10*(Dε:ℝ)*((h_thr : ℝ)+1) by ring]
    have h1 : (1:ℝ)≤(N:ℝ)/(110*(Dε:ℝ)) :=
     (one_le_div h110p).mpr (by linarith only [hNDε, hDε_rpos])
    have hDne : (Dε:ℝ) ≠ 0:=hDε_rpos.ne'
    have heq : (N:ℝ)/(10*(Dε:ℝ)) - (N:ℝ)/(110*(Dε:ℝ)) =
      (N:ℝ)/(11*(Dε:ℝ)):=by field_simp; ring
    linarith only [t0,h1,heq]
   have hht_le : (h_thr : ℝ)≤(N:ℝ)/(10*(Dε:ℝ)):=by
    rw [le_div_iff₀ (mul_pos (by norm_num) hDε_rpos)]
    have hm : 10*(Dε:ℝ)*(h_thr : ℝ)≤(N:ℝ):=by
     exact_mod_cast Nat.mul_div_le N (10*Dε)
    linarith only [hm,show (h_thr : ℝ)*(10*(Dε:ℝ)) =
     10*(Dε:ℝ)*(h_thr : ℝ) by ring]
   have hct_ge : (N:ℝ)/(7*(Dε:ℝ))≤(c_thr : ℝ):=by
    have h:=Nat.lt_mul_div_succ N (Nat.mul_pos (by norm_num : 0<6) hDε_pos)
    have hr : (N:ℝ)<6*(Dε:ℝ)*((c_thr : ℝ)+1):=by exact_mod_cast h
    rw [div_le_iff₀ (mul_pos (by norm_num) hDε_rpos)]
    nlinarith only [hr,hNDε, hDε_rpos]
   have hN10_le' : ((N/10 : ℕ) : ℝ)≤(N:ℝ)/10:=by
    have h : 10*((N/10 : ℕ) : ℝ)≤(N:ℝ):=by exact_mod_cast Nat.mul_div_le N 10
    linarith only [h]
   have hN10_ge' : (N:ℝ)/12≤((N/10 : ℕ) : ℝ):=by
    have h : (N:ℝ)<10*(((N/10 : ℕ) : ℝ)+1):=by
     exact_mod_cast Nat.lt_mul_div_succ N (by norm_num : 0<10)
    nlinarith only [h,hL2_N,hL_num]
   have h3K_le' : 3*(K:ℝ)≤(N:ℝ)/100:=by
    have h1 : 4*(N:ℝ)/L^2≤(N:ℝ)/100:=by
     rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num)]
     have h2 : (400 : ℝ) ≤ L^2:=by nlinarith only [hL_num]
     linarith only [_ll h2 hNpos.le]
    linarith only [h3K1,h1]
   have hct_mul' : 6*(Dε:ℝ)*(c_thr : ℝ)≤(N:ℝ):=by
    exact_mod_cast Nat.mul_div_le N (6*Dε)
   set M:=log (F0 N : ℝ) - 20*(N:ℝ)^2/L - 3
   have hM_from_r2 : ∀ x : ℝ,0 < x →
     log x≤(r:ℝ)^2*log (B:ℝ) - 30*(N:ℝ)^2/L →
     x ≤ exp M:=fun x hx hle=>by
    rw [← Real.log_le_iff_le_exp hx]
    have h3le : 3≤2*(N:ℝ)^2/L:=by
     rw [le_div_iff₀ hLpos]
     have t1 : 3*L≤(N:ℝ):=by nlinarith only [hL2_N,hL_num]
     have t2 : (1:ℝ)≤(N:ℝ):=by linarith only [t1,hL_num]
     have t3:=mul_le_mul t1 t2 (by positivity) hNpos.le
     linarith only [t3,hLpos,show 3*L*1=3*L by ring,
      show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
    have _:=hlogB_le
    linarith only [hle,hr2_F0,h3le,show (0:ℝ)≤(N:ℝ)^2/L by positivity,
     show 8*(N:ℝ)^2/L=8*((N:ℝ)^2/L) by ring,
     show 20*(N:ℝ)^2/L=20*((N:ℝ)^2/L) by ring,
     show 30*(N:ℝ)^2/L=30*((N:ℝ)^2/L) by ring,
     show 2*(N:ℝ)^2/L=2*((N:ℝ)^2/L) by ring]
   obtain ⟨ht1,ht2⟩ := largeM_term_hl_c1_le hNpos hDε_pos hDε_rpos hDε_ge hL hL_num hLpos
    hL2_N hNDε hBpos hlogB_ge hwr_r hr_ge hw_hi hN10_le' hN10_ge' hht_ge hht_le hct_ge
    hct_mul' hlog2 hM_from_r2
   obtain ⟨ht3,ht4,ht5⟩ := largeM_term_c2_c3_le (w:=w) hN1 hL
    (by linarith only [hL2_N,sq_nonneg L]) hB1 hlogB_ge
    (by linarith only [hr_ge,hNpos])
    (by linarith only [hwr_r,_nc (α := ℝ) w])
    (by
     have h2:=_lr ((le_div_iff₀ hLpos).mp hw_hi) hNpos.le
     change 2*(w:ℝ)*(N:ℝ)*L≤6/5*(N:ℝ)^2
     linarith only [h2,
      show 2*(w:ℝ)*(N:ℝ)*L=2*((w:ℝ)*L*(N:ℝ)) by ring,
      show 3/5*(N:ℝ)*(N:ℝ)=3/5*(N:ℝ)^2 by ring])
    h3K_le' hct_ge hct_mul' hM_from_r2
   obtain ⟨ht6,ht7⟩ := largeM_term_c4_le hNpos hN1 hDε_pos hDε_rpos hDε_ge hL hL_num hLpos
    hL2_N hNL5 hNDε hBpos hBr hwr_r hr_ge hw_lo hw_hi h3K1 h4L hN10_le' h3K_le' hct_ge
    hct_mul' hlog2 hM_from_r2
   have hcast : (F.card : ℝ)≤7*exp M:=by
    have hmid' : F.card ≤
      2*(2^N*2^(h_thr * N)*B^(r^2 - h_thr*(N/10))) +
      2^N * N^(2*(c_thr/5))*N^(2*w * N)*B^((r - c_thr/5)*r) +
      2^N * N^(c_thr/3)*N^(2*w * N)*B^((r - c_thr/3)*r+(c_thr/3)*(N/10+3*K)) +
      N*2^N * N ^ N * B^(r*(r - N/30)) +
      2^N * N^(c_thr/3)*N^(2*w * N)*B^(r*(r - c_thr/3)+(c_thr/3)*(2*(N/10))) +
      2^N*2^((c_thr/2)*w)*(9*w/10+3*K+1)^((c_thr/2)*r)*B^((r - c_thr/2)*r) +
      N * N ^ N * N^(w * r)*(w - 9*w/10+3*K+2)^((r - N/10 - 3*K)*r)*B^(r^2 - (r - N/10 - 3*K)*r):=hmid
    refine (Nat.cast_le.mpr hmid').trans ?_
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
     (add_le_add ht1 ht2) ht3) ht4) ht5) ht6) ht7).trans (le_of_eq (by ring))
   have h7 : (7:ℝ) ≤ exp 3:=by
    have he:=Real.exp_one_gt_d9
    have h3 : exp 3=exp 1*exp 1*exp 1:=by
     rw [← Real.exp_add,← Real.exp_add]; norm_num
    have ep:=_ep (1:ℝ)
    nlinarith only [he,h3,ep]
   have hexp : (F.card : ℝ) ≤ exp (M+3):=by
    rw [Real.exp_add]
    exact hcast.trans (by
     simpa only [mul_comm (exp M)] using
      _lr h7 (_ep M).le)
   have hlogF:=(Real.log_le_iff_le_exp hFc_pos).mpr hexp
   dsimp only [M] at hlogF; linarith only [hlogF]
 have hex_steps : ∀ op ∈ S, ∃ (steps : List (CompStep N)) (R : Finset (Fin N)),ValidSteps op K Finset.univ steps R ∧ steps.length ≤ N / K:=by
  intro op _
  obtain ⟨steps,R,hv,_,hlen⟩ := exists_validSteps op hK_pos Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hlen
  exact ⟨steps,R,hv,(Nat.le_div_iff_mul_le hK_pos).mpr (Nat.le.intro hlen)⟩
 let stepsOf : (Fin N → Fin N → Fin N) → List (CompStep N):=fun op =>
  if h : op ∈ S then (hex_steps op h).choose else []
 let ROf : (Fin N → Fin N → Fin N) → Finset (Fin N):=fun op =>
  if h : op ∈ S then (hex_steps op h).choose_spec.choose else ∅
 have hS_part : S.card ≤ ∑ t ∈ Finset.range (N / K+1),(S.filter fun op=>(stepsOf op).length = t).card:=by
  refine (_cc (t:=(Finset.range (N / K+1)).biUnion
   fun t=>S.filter fun op=>(stepsOf op).length = t) ?_).trans Finset.card_biUnion_le
  intro op hop
  refine Finset.mem_biUnion.mpr ⟨(stepsOf op).length,_mr.mpr ?_,_mf.mpr ⟨hop,rfl⟩⟩
  simp only [stepsOf,dif_pos hop]
  exact Nat.lt_succ_of_le (hex_steps op hop).choose_spec.choose_spec.2
 have hterm : ∀ t ∈ Finset.range (N / K+1),(((S.filter fun op=>(stepsOf op).length = t).card : ℕ) : ℝ) ≤
    ((N*2^N * N^(2*N))^t : ℝ)*(2:ℝ)^N *
    ((N+1 : ℝ)^(3*K * N)) *
    exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
  intro t _
  set St:=S.filter fun op=>(stepsOf op).length = t
  let vecOf : (Fin N → Fin N → Fin N) → (Fin t → CompStep N):=fun op i =>
   if h : i.1<(stepsOf op).length then (stepsOf op)[i.1]
   else (⟨0,hN1⟩, ∅, fun _=>⟨0,hN1⟩, fun _=>⟨0,hN1⟩)
  have hkey1 : (St.image fun op=>(vecOf op,ROf op)).card ≤
    (N*2^N * N^(2*N))^t*2^N:=by
   refine (_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans ?_
   rw [Finset.card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
   exact Nat.mul_le_mul_right (2^N) (card_compSteps_len_le N t)
  have hfib1 : ∀ op₀ ∈ St,(((St.filter fun op=>(vecOf op,ROf op)=(vecOf op₀, ROf op₀)).card : ℕ) : ℝ) ≤
     ((N+1 : ℝ)^(3*K * N)) *
     exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
   intro op₀ hop₀
   set S₁ := St.filter fun op=>(vecOf op,ROf op)=(vecOf op₀, ROf op₀)
   set s₀ := stepsOf op₀
   set R₀ := ROf op₀
   have hS₁_valid : ∀ op ∈ S₁, ValidSteps op K Finset.univ s₀ R₀ := by
    intro op hop
    rcases _mf.mp hop with ⟨hopSt,heq⟩
    rcases _mf.mp hopSt with ⟨hopS,hlen⟩
    have hlen₀ : (stepsOf op₀).length = t:=(_mf.mp hop₀).2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hv_eq,hR⟩
    have hs : stepsOf op = s₀ := List.ext_getElem (hlen.trans hlen₀.symm) fun i hi1 hi2=>by
     have hc:=congr_fun hv_eq ⟨i,hlen ▸ hi1⟩
     dsimp only [vecOf] at hc
     have hi2' : i<(stepsOf op₀).length:=hi2
     rw [dif_pos hi1,dif_pos hi2'] at hc; exact hc
    have hv:=(hex_steps op hopS).choose_spec.choose_spec.1
    have hs' : (hex_steps op hopS).choose = s₀ := by
     dsimp only [stepsOf] at hs; rwa [dif_pos hopS] at hs
    have hR' : (hex_steps op hopS).choose_spec.choose = R₀ := by
     dsimp only [ROf] at hR; rwa [dif_pos hopS] at hR
    rwa [← hs', ← hR']
   have hsmall : ∀ op ∈ S₁, ∀ x : Fin N,(leftHit op x R₀).card≤3*K:=by
    intro op hop x
    have h:=hS₁_valid op hop
    have hterm_step : ∀ {Rinit : Finset (Fin N)} {st : List (CompStep N)},ValidSteps op K Rinit st R₀ → (leftHit op x R₀).card≤3*K:=by
     intro Rinit st hv
     induction st generalizing Rinit with
     | nil=>exact hv.1 ▸ (hv.2 x).le
     | cons hd tl ih =>
      rcases hd with ⟨g,Z,row,col⟩
      exact ih hv.2.2.2.2.2
    exact hterm_step h
   have hE_img : (S₁.image fun op=>fun x : Fin N=>leftHit op x R₀).card ≤
     (N+1)^(3*K * N):=card_leftHit_family_le S₁ R₀ K hsmall
   rw [Finset.card_eq_sum_card_image (fun op=>fun x : Fin N=>leftHit op x R₀) S₁, Nat.cast_sum]
   calc
    ∑ E ∈ S₁.image (fun op=>fun x : Fin N=>leftHit op x R₀),(((S₁.filter fun op=>(fun x=>leftHit op x R₀)=E).card : ℕ) : ℝ)
     ≤ ∑ _E ∈ S₁.image (fun op=>fun x : Fin N=>leftHit op x R₀),exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
       refine _su fun E hE => ?_
       rcases _mi.mp hE with ⟨op₁, hop₁, rfl⟩
       refine le_trans (Nat.cast_le.mpr (_cc fun op hop => ?_))
        (hfiber_real s₀ R₀ (fun x=>leftHit op₁ x R₀) (hsmall op₁ hop₁))
       rcases _mf.mp hop with ⟨hop1,hEeq⟩
       exact _mf.mpr
        ⟨(_mf.mp (_mf.mp hop1).1).1,hS₁_valid op hop1,fun x=>congr_fun hEeq x⟩
    _=((S₁.image fun op=>fun x : Fin N=>leftHit op x R₀).card : ℝ)*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
       rw [Finset.sum_const,nsmul_eq_mul]
    _≤((N+1 : ℝ)^(3*K * N))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
       refine _lr ?_ (_ep _).le
       exact_mod_cast hE_img
  rw [Finset.card_eq_sum_card_image (fun op=>(vecOf op,ROf op)) St,Nat.cast_sum]
  calc
   ∑ k ∈ St.image (fun op=>(vecOf op,ROf op)),(((St.filter fun op=>(vecOf op,ROf op)=k).card : ℕ) : ℝ)
    ≤ ∑ _k ∈ St.image (fun op=>(vecOf op,ROf op)),((N+1 : ℝ)^(3*K * N))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
      refine _su fun k hk => ?_
      rcases _mi.mp hk with ⟨op₀, hop₀, rfl⟩
      exact hfib1 op₀ hop₀
   _=((St.image fun op=>(vecOf op,ROf op)).card : ℝ)*(((N+1 : ℝ)^(3*K * N))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L)):=by
      rw [Finset.sum_const,nsmul_eq_mul]
   _≤(((N*2^N * N^(2*N))^t : ℝ)*(2:ℝ)^N)*(((N+1 : ℝ)^(3*K * N))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L)):=by
      refine _lr ?_ (by positivity)
      exact_mod_cast hkey1
   _ = _:=by ring
 have ht_max : ((N / K : ℕ) : ℝ)≤2*L^2:=by
  have h1 : (K:ℝ)*((N / K : ℕ) : ℝ)≤(N:ℝ):=by exact_mod_cast Nat.mul_div_le N K
  have h2 : ((N:ℝ)/(2*L^2))*((N / K : ℕ) : ℝ)≤(N:ℝ) :=
   le_trans (_lr hK_ge (_nc (α := ℝ) _)) h1
  rw [div_mul_eq_mul_div] at h2
  have h3:=(div_le_iff₀ (show (0:ℝ)<2*L^2 by positivity)).mp h2
  exact (mul_le_mul_iff_right₀ hNpos).mp (by
   linarith only [h3,show (N:ℝ)*(2*L^2)=2*L^2*(N:ℝ) by ring])
 have hoverhead : ((N / K+1 : ℕ) : ℝ)*(((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N / K)*(2:ℝ)^N*((N+1 : ℝ)^(3*K * N))) ≤ exp (20*(N:ℝ)^2/L):=by
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
  have hN1r : (1:ℝ)≤(N:ℝ):=by exact_mod_cast hN1
  have hlogN1 : log ((N:ℝ)+1) ≤ L+1:=by
   refine (_le (by positivity)
    (show (N:ℝ)+1≤2*(N:ℝ) by linarith only [hN1r])).trans ?_
   rw [_lm (by norm_num) hNpos.ne']
   have hd : log (N:ℝ)=L:=rfl
   linarith only [hd,hlog2]
  have h1 : log (((N / K : ℕ) : ℝ)+1) ≤ L :=
   _le (by positivity) (by nlinarith only [ht_max,hL2_N,hL_num])
  have h2l : (N:ℝ)*log 2≤(N:ℝ)*L :=
   _ll (by linarith only [hlog2,hL_num]) hNpos.le
  have h2 : ((N / K : ℕ) : ℝ)*(L+(N:ℝ)*log 2+2*(N:ℝ)*L) ≤
    8*(N:ℝ)*L^3:=by
   have hL1 : L≤(N:ℝ)*L:=le_mul_of_one_le_left hLpos.le hN1r
   have hbase : L+(N:ℝ)*log 2+2*(N:ℝ)*L≤4*(N:ℝ)*L:=by
    linarith only [hL1,h2l]
   exact (mul_le_mul ht_max hbase (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hL4N : L^4≤(N:ℝ):=by
   have hm:=_ll (show (1:ℝ) ≤ L by linarith only [hL_num])
    (show 0 ≤ L^4 by positivity)
   linarith only [hm,hNL5,show L^4*L = L^5 by ring]
  have h3 : 8*(N:ℝ)*L^3≤8*(N:ℝ)^2/L:=by
   rw [le_div_iff₀ hLpos]
   linarith only [_ll hL4N hNpos.le,
    show 8*(N:ℝ)*L^3*L=8*((N:ℝ)*L^4) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have h4 : 3*(K:ℝ)*(N:ℝ)*log ((N:ℝ)+1)≤6*(N:ℝ)^2/L:=by
   have hlp : L+1≤2*L:=by linarith only [hL_num]
   calc
    3*(K:ℝ)*(N:ℝ)*log ((N:ℝ)+1)
     ≤ 3*((N:ℝ)/L^2)*(N:ℝ)*(2*L) :=
      mul_le_mul (_lr
       (_ll hK_le (by norm_num)) hNpos.le)
       (hlogN1.trans hlp) (_ln (by linarith only [hN1r])) (by positivity)
    _=6*(N:ℝ)^2/L:=by field_simp; ring
  have h5 : L+(N:ℝ)*log 2≤(N:ℝ)^2/L:=by
   rw [le_div_iff₀ hLpos]
   have hL1 : L≤(N:ℝ)*L:=le_mul_of_one_le_left hLpos.le hN1r
   have hm:=_ll (show 2*L^2≤(N:ℝ) by
    linarith only [hL2_N,sq_nonneg L]) hNpos.le
   linarith only [_lr (add_le_add hL1 h2l) hLpos.le,hm,
    show ((N:ℝ)*L+(N:ℝ)*L)*L=(N:ℝ)*(2*L^2) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have hd : log (N:ℝ)=L:=rfl
  have hN2L : 0≤(N:ℝ)^2/L:=by positivity
  rw [mul_div_assoc] at h3 h4 ⊢
  linarith only [h1,h2,h3,h4,h5,hd,hN2L]
 have hbase_ge1 : (1:ℝ)≤(N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N) :=
  one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN1) (one_le_pow₀ (by norm_num)))
   (one_le_pow₀ (by exact_mod_cast hN1))
 have hsum : (S.card : ℝ)≤((N / K+1 : ℕ) : ℝ)*(((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N / K)*(2:ℝ)^N*((N+1 : ℝ)^(3*K * N)))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
  refine le_trans (Nat.cast_le.mpr hS_part) ?_
  rw [Nat.cast_sum]
  calc
   ∑ t ∈ Finset.range (N / K+1),(((S.filter fun op=>(stepsOf op).length = t).card : ℕ) : ℝ)
    ≤ ∑ _t ∈ Finset.range (N / K+1),(((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N / K)*(2:ℝ)^N*((N+1 : ℝ)^(3*K * N)))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by
      refine _su fun t ht=>(hterm t ht).trans ?_
      have htle : t ≤ N / K:=Nat.lt_succ_iff.mp (_mr.mp ht)
      have hpow : ((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^t ≤
        ((N:ℝ)*(2:ℝ)^N*(N:ℝ)^(2*N))^(N / K) :=
       pow_le_pow_right₀ hbase_ge1 htle
      have hnn : 0≤(2:ℝ)^N*((N+1 : ℝ)^(3*K * N))*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L):=by positivity
      have:=_lr hpow hnn
      simpa only [mul_assoc] using this
   _ = _:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
 have hF0_pos : (0:ℝ)<(F0 N : ℝ):=_np.mpr (F0_pos (by omega))
 calc
  (S.card : ℝ)
   ≤ exp (20*(N:ℝ)^2/L)*exp (log (F0 N : ℝ) - 20*(N:ℝ)^2/L) :=
    hsum.trans (_lr hoverhead (_ep _).le)
  _ = exp (log (F0 N : ℝ)):=by rw [← Real.exp_add]; ring_nf
  _=(F0 N : ℝ):=Real.exp_log hF0_pos
end LargeM
section SmallM
def Mth : ℕ:=2^90
lemma Mth_pos : 0 < Mth:=by unfold Mth; positivity
lemma sixty_le_log_Mth : (60 : ℝ) ≤ log (Mth:ℝ):=by
 have : (Mth:ℝ)=(2:ℝ)^(90 : ℕ):=by unfold Mth; norm_num
 rw [this,Real.log_pow]
 have h2 : (69/100 : ℝ) < log 2:=lt_trans (by norm_num) Real.log_two_gt_d9
 norm_num; linarith
lemma eight_hundred_mul_Mth_le_Dε : (800 : ℝ)*(Mth:ℝ)≤(Dε:ℝ):=by
 have h1 : (2:ℝ)^(10:ℕ)=1024:=by norm_num
 have h2 : (Mth:ℝ)=((2:ℝ)^(10:ℕ))^(9:ℕ):=by unfold Mth; ring
 have h3 : (Dε:ℝ)=(10:ℝ)^(30 : ℕ):=by unfold Dε; norm_num
 rw [h2,h1,h3]; norm_num
lemma million_le_Dε : (1000000 : ℝ)≤(Dε:ℝ):=by
 have h1 : (2:ℝ)^(10:ℕ)=1024:=by norm_num
 have h2 : (Mth:ℝ)=((2:ℝ)^(10:ℕ))^(9:ℕ):=by unfold Mth; ring
 have h3 : (10000 : ℝ)≤(Mth:ℝ):=by rw [h2,h1]; norm_num
 linarith [eight_hundred_mul_Mth_le_Dε]
lemma Dε_pos' : 0 < Dε := by unfold Dε; positivity
lemma thousand_le_Dε : (1000 : ℝ)≤(Dε:ℝ):=by linarith [million_le_Dε]
def flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) : Fin N → Fin N → Fin N:=fun a b=>op b a
lemma flipOp_involutive {N : ℕ} (op : Fin N → Fin N → Fin N) : flipOp (flipOp op)=op:=rfl
lemma flipOp_injective (N:ℕ) : Function.Injective (@flipOp N) :=
 Function.Involutive.injective flipOp_involutive
lemma assoc_flipOp {N : ℕ} {op : Fin N → Fin N → Fin N} (h : Assoc op) : Assoc (flipOp op) :=
 fun a b c=>(h c b a).symm
lemma isMulIndep_flipOp {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)} :
  IsMulIndep (flipOp op) A ↔ IsMulIndep op A :=
 ⟨fun h x hx y hy=>h y hy x hx,fun h x hx y hy=>h y hy x hx⟩
lemma maxIndepCard_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) :
  maxIndepCard (flipOp op)=maxIndepCard op:=by
 classical
 refine le_antisymm ?_ ?_
 ·obtain ⟨A,hA,hc⟩ := exists_maxIndep (flipOp op)
  rw [← hc]; exact card_le_maxIndepCard (isMulIndep_flipOp.mp hA)
 ·obtain ⟨A,hA,hc⟩ := exists_maxIndep op
  rw [← hc]; exact card_le_maxIndepCard (isMulIndep_flipOp.mpr hA)
def coreB0 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (A ×ˢ A).image fun p=>op p.1 p.2
def remB1 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 Aᶜ \ coreB0 op A
def setR1 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (remB1 op A).filter fun v => ∃ u ∈ remB1 op A, ∃ x ∈ A,op u x = v
def setC1 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 setR1 (flipOp op) A
def setWL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 A.filter fun y => ∃ u ∈ remB1 op A, ∃ x ∈ A,x ≠ y ∧ op u x = y
def setWR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 setWL (flipOp op) A
def setB1c {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 remB1 op A \ (setR1 op A ∪ setC1 op A)
def setR2p {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (setB1c op A).filter fun v =>
  ∃ u₁ ∈ setB1c op A, ∃ u₂ ∈ setB1c op A,u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v
def setW2 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (A \ setWL op A).filter fun y => ∃ u₁ ∈ setB1c op A, ∃ u₂ ∈ setB1c op A,op u₁ u₂ = y
def setIdL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (setB1c op A).filter fun u=>A.card/3≤(A.filter fun x=>op u x = x).card
def setIdR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 setIdL (flipOp op) A
def setLowL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (setB1c op A \ setIdL op A).filter fun u =>
  A.card/3≤(A.filter fun x=>op u x ∈ setR1 op A ∪ setWL op A).card
def setLowR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 setLowL (flipOp op) A
def setB1d {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 setB1c op A \ (setIdL op A ∪ setIdR op A ∪ setLowL op A ∪ setLowR op A)
def setSL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (A \ setWL op A).filter fun x => ∃ u ∈ setB1d op A,op u x = x
def setSR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 setSL (flipOp op) A
def setR2s {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (setB1d op A \ setR2p op A).filter fun v => ∃ u₂ ∈ setB1d op A,u₂ ≠ v ∧ op v u₂ = v
def setEl {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
 (setB1d op A \ (setR2p op A ∪ setR2s op A)).filter fun v => ∃ u₁ ∈ setB1d op A,op u₁ v = v
def gParam {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : ℕ :=
 (setR1 op A).card+(setC1 op A).card+(setR2p op A).card +
 (setWL op A).card+(setWR op A).card+(setW2 op A).card
lemma coreB0_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  coreB0 (flipOp op) A = coreB0 op A:=by
 ext v; simp only [coreB0,flipOp,_mi,_mp,Prod.exists]
 exact ⟨fun ⟨a,b,⟨ha,hb⟩, h⟩ => ⟨b,a,⟨hb,ha⟩, h⟩,
  fun ⟨a,b,⟨ha,hb⟩, h⟩ => ⟨b,a,⟨hb,ha⟩, h⟩⟩
lemma remB1_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  remB1 (flipOp op) A = remB1 op A:=by simp [remB1,coreB0_flipOp]
lemma setB1c_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  setB1c (flipOp op) A = setB1c op A:=by
 simp [setB1c,setC1,flipOp_involutive,remB1_flipOp,Finset.union_comm]
lemma setR2p_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  setR2p (flipOp op) A = setR2p op A:=by
 ext v; simp only [setR2p,setB1c_flipOp,_mf,flipOp]
 exact ⟨fun ⟨hv,u₁, h1,u₂, h2,n1,n2,he⟩ => ⟨hv,u₂, h2,u₁, h1,n2,n1,he⟩,
  fun ⟨hv,u₁, h1,u₂, h2,n1,n2,he⟩ => ⟨hv,u₂, h2,u₁, h1,n2,n1,he⟩⟩
lemma setB1d_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  setB1d (flipOp op) A = setB1d op A:=by
 ext u
 simp only [setB1d,setB1c_flipOp,setIdR,setLowR,flipOp_involutive,_ms,_un]
 tauto
lemma gParam_flipOp_le {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  gParam (flipOp op) A≤2*gParam op A:=by
 have hw2 : setW2 (flipOp op) A ⊆ setWL op A ∪ setW2 op A:=by
  intro y hy
  rcases _mf.mp hy with ⟨hyA,u₁, h1,u₂, h2,heq⟩
  rw [setB1c_flipOp] at h1 h2
  by_cases hL : y ∈ setWL op A
  ·exact _ul _ hL
  ·exact _ur _
    (_mf.mpr ⟨_ms.mpr ⟨(_ms.mp hyA).1,hL⟩, u₂, h2,u₁, h1,heq⟩)
 have hc:=(_cc hw2).trans (_cu _ _)
 simp only [gParam,setC1,setWR,flipOp_involutive,setR2p_flipOp] at hc ⊢
 omega
lemma coreB0_subset_compl {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (hA : IsMulIndep op A) : coreB0 op A ⊆ Aᶜ := by
 intro v hv
 rcases _mi.mp hv with ⟨⟨x,y⟩, hxy,rfl⟩
 rcases _mp.mp hxy with ⟨hx,hy⟩
 exact Finset.mem_compl.mpr (hA x hx y hy)
lemma card_partition_smallM {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (hA : IsMulIndep op A) :
  A.card+(coreB0 op A).card+(remB1 op A).card = N:=by
 have hsub:=coreB0_subset_compl hA
 have h1 : (remB1 op A).card+(coreB0 op A).card = Aᶜ.card :=
  Finset.card_sdiff_add_card_eq_card hsub
 have h2 : Aᶜ.card + A.card = N:=by simp [Finset.card_compl_add_card]
 omega
lemma mem_b1_mul_A {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
  {u x : Fin N} (hu : u ∈ remB1 op A) (hx : x ∈ A) :
  op u x = x ∨ op u x ∈ coreB0 op A ∪ setR1 op A ∪ setWL op A:=by
 by_cases heq : op u x = x
 ·exact Or.inl heq
 ·right
  by_cases hA : op u x ∈ A
  ·exact _ur _ (_mf.mpr ⟨hA,u,hu,x,hx,Ne.symm heq,rfl⟩)
  ·by_cases hB0 : op u x ∈ coreB0 op A
   ·exact _ul _ (_ul _ hB0)
   ·exact _ul _ (_ur _
     (_mf.mpr ⟨_ms.mpr ⟨Finset.mem_compl.mpr hA,hB0⟩, u,hu,x,hx,rfl⟩))
lemma mem_b1c_mul_b1c {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
  {u₁ u₂ : Fin N} (h₁ : u₁ ∈ setB1c op A) (h₂ : u₂ ∈ setB1c op A) :
  op u₁ u₂ = u₁ ∨ op u₁ u₂ = u₂ ∨ op u₁ u₂ ∈ coreB0 op A ∪ setR1 op A ∪ setC1 op A ∪ setR2p op A ∪
    setWL op A ∪ setW2 op A:=by
 by_cases he1 : op u₁ u₂ = u₁
 ·exact Or.inl he1
 by_cases he2 : op u₁ u₂ = u₂
 ·exact Or.inr (Or.inl he2)
 refine Or.inr (Or.inr ?_)
 by_cases hA : op u₁ u₂ ∈ A
 ·by_cases hWL : op u₁ u₂ ∈ setWL op A
  ·simp only [_un]; tauto
  ·have : op u₁ u₂ ∈ setW2 op A:=_mf.mpr
    ⟨_ms.mpr ⟨hA,hWL⟩, u₁, h₁, u₂, h₂, rfl⟩
   simp only [_un]; tauto
 ·by_cases hB0 : op u₁ u₂ ∈ coreB0 op A
  ·simp only [_un]; tauto
  ·have hB1 : op u₁ u₂ ∈ remB1 op A:=_ms.mpr ⟨Finset.mem_compl.mpr hA,hB0⟩
   by_cases hRC : op u₁ u₂ ∈ setR1 op A ∪ setC1 op A
   ·rcases _un.mp hRC with h | h <;> (simp only [_un]; tauto)
   ·have hBc : op u₁ u₂ ∈ setB1c op A:=_ms.mpr ⟨hB1,hRC⟩
    have : op u₁ u₂ ∈ setR2p op A:=_mf.mpr
     ⟨hBc,u₁, h₁, u₂, h₂, Ne.symm he1,Ne.symm he2,rfl⟩
    simp only [_un]; tauto
lemma card_toB0_ge {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (_ha3 : 3 ≤ A.card) {u : Fin N} (hu : u ∈ setB1d op A) :
  A.card/3≤(A.filter fun x=>op u x ∈ coreB0 op A).card:=by
 rcases _ms.mp hu with ⟨huBc,hunot⟩
 simp only [_un,not_or] at hunot
 rcases hunot with ⟨⟨⟨hnId,_⟩, hnLow⟩, _⟩
 have hlt1 : (A.filter fun x=>op u x = x).card < A.card/3:=by
  by_contra hge; push Not at hge; exact hnId (_mf.mpr ⟨huBc,hge⟩)
 have hlt2 : (A.filter fun x=>op u x ∈ setR1 op A ∪ setWL op A).card < A.card/3:=by
  by_contra hge; push Not at hge
  exact hnLow (_mf.mpr ⟨_ms.mpr ⟨huBc,hnId⟩, hge⟩)
 have hcov : A ⊆ (A.filter fun x=>op u x = x) ∪
   (A.filter fun x=>op u x ∈ setR1 op A ∪ setWL op A) ∪
   (A.filter fun x=>op u x ∈ coreB0 op A):=by
  intro x hx
  rcases mem_b1_mul_A op A (_ss huBc) hx with heq | hmem
  ·exact _ul _ (_ul _ (_mf.mpr ⟨hx,heq⟩))
  ·simp only [_un] at hmem ⊢
   rcases hmem with (h0 | hr1) | hwl
   ·right; exact _mf.mpr ⟨hx,h0⟩
   ·left; right; exact _mf.mpr ⟨hx,Or.inl hr1⟩
   ·left; right; exact _mf.mpr ⟨hx,Or.inr hwl⟩
 have hc:=(_cc hcov).trans
  ((_cu _ _).trans (Nat.add_le_add_right (_cu _ _) _))
 omega
lemma card_remB1_le_sum14 {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (hind : IsMulIndep op A) (hmax : A.card = maxIndepCard op) :
  (remB1 op A).card ≤
   (setR1 op A).card+(setC1 op A).card+(setIdL op A).card+(setIdR op A).card +
   (setLowL op A).card+(setLowR op A).card+(setR2p op A).card+(setR2s op A).card +
   (setEl op A).card+(setWL op A).card+(setWR op A).card+(setW2 op A).card +
   (setSL op A).card+(setSR op A).card:=by
 let Adrop:=setWL op A ∪ setWR op A ∪ setW2 op A ∪ setSL op A ∪ setSR op A
 let Akeep:=A \ Adrop
 let Badd:=setB1d op A \ (setR2p op A ∪ setR2s op A ∪ setEl op A)
 have hnew : IsMulIndep op (Akeep ∪ Badd):=by
  intro x hx y hy hxy
  have hxy_split:=_un.mp hxy
  rcases _un.mp hx with hxA | hxB <;> rcases _un.mp hy with hyA | hyB
  ·have h0 : op x y ∈ coreB0 op A:=_mi.mpr
    ⟨(x,y),_mp.mpr ⟨(_ms.mp hxA).1,(_ms.mp hyA).1⟩, rfl⟩
   rcases hxy_split with h1 | h2
   ·exact hind _ (_ms.mp hxA).1 _ (_ms.mp hyA).1
     (_ms.mp h1).1
   ·exact (_ms.mp (_ss (_ss
     (_ss h2)))).2 h0
  ·have hx0 : x ∈ A:=(_ms.mp hxA).1
   have hxnot : x ∉ Adrop:=(_ms.mp hxA).2
   have hyBd : y ∈ setB1d op A:=(_ms.mp hyB).1
   have hyB1 : y ∈ remB1 op A:=_ss (_ss hyBd)
   rcases hxy_split with h1 | h2
   ·rcases _ms.mp h1 with ⟨hzA,hznot⟩
    by_cases heq : op x y = x
    ·have hxWR : x ∉ setWR op A :=
     fun h=>hxnot (by simp only [Adrop,_un]; tauto)
     have hSR : x ∈ setSR op A:=_mf.mpr
      ⟨_ms.mpr ⟨hx0,hxWR⟩, y,(setB1d_flipOp op A).symm ▸ hyBd,heq⟩
     exact hxnot (by simp only [Adrop,_un]; tauto)
    ·have hWR : op x y ∈ setWR op A:=_mf.mpr
      ⟨hzA,y,(remB1_flipOp op A).symm ▸ hyB1,x,hx0,fun h=>heq h.symm,rfl⟩
     exact hznot (_ul _ (_ul _
      (_ul _ (_ur _ hWR))))
   ·have hzBc : op x y ∈ setB1c op A:=_ss (_ss h2)
    have hC1 : op x y ∈ setC1 op A :=
     _mf.mpr ⟨(remB1_flipOp op A).symm ▸ _ss hzBc,y,(remB1_flipOp op A).symm ▸ hyB1,x,hx0,rfl⟩
    exact (_ms.mp hzBc).2 (_ur _ hC1)
  ·have hy0 : y ∈ A:=(_ms.mp hyA).1
   have hynot : y ∉ Adrop:=(_ms.mp hyA).2
   have hxBd : x ∈ setB1d op A:=(_ms.mp hxB).1
   have hxB1 : x ∈ remB1 op A:=_ss (_ss hxBd)
   rcases hxy_split with h1 | h2
   ·rcases _ms.mp h1 with ⟨hzA,hznot⟩
    by_cases heq : op x y = y
    ·have hyWL : y ∉ setWL op A :=
     fun h=>hynot (by simp only [Adrop,_un]; tauto)
     have hSL : y ∈ setSL op A:=_mf.mpr
      ⟨_ms.mpr ⟨hy0,hyWL⟩, x,hxBd,heq⟩
     exact hynot (by simp only [Adrop,_un]; tauto)
    ·have hWL : op x y ∈ setWL op A :=
      _mf.mpr ⟨hzA,x,hxB1,y,hy0,fun h=>heq h.symm,rfl⟩
     exact hznot (by simp only [Adrop,_un]; tauto)
   ·have hzBc : op x y ∈ setB1c op A:=_ss (_ss h2)
    have hR1 : op x y ∈ setR1 op A :=
     _mf.mpr ⟨_ss hzBc,x,hxB1,y,hy0,rfl⟩
    exact (_ms.mp hzBc).2 (_ul _ hR1)
  ·have hxBd : x ∈ setB1d op A:=(_ms.mp hxB).1
   have hyBd : y ∈ setB1d op A:=(_ms.mp hyB).1
   have hxBc : x ∈ setB1c op A:=_ss hxBd
   have hyBc : y ∈ setB1c op A:=_ss hyBd
   rcases hxy_split with h1 | h2
   ·rcases _ms.mp h1 with ⟨hzA,hznot⟩
    by_cases hWL : op x y ∈ setWL op A
    ·exact hznot (_ul _ (_ul _
      (_ul _ (_ul _ hWL))))
    ·have hW2 : op x y ∈ setW2 op A:=_mf.mpr
      ⟨_ms.mpr ⟨hzA,hWL⟩, x,hxBc,y,hyBc,rfl⟩
     exact hznot (_ul _ (_ul _
      (_ur _ hW2)))
   ·rcases _ms.mp h2 with ⟨hzBd,hznot⟩
    simp only [_un,not_or] at hznot
    rcases hznot with ⟨⟨hnP,hnS⟩, hnE⟩
    by_cases hyz : y = op x y
    ·have hnr : op x y ∉ setR2p op A ∪ setR2s op A:=fun hu =>
      (_un.mp hu).elim hnP hnS
     have hid : op x (op x y)=op x y:=congr_arg (op x) hyz.symm
     exact hnE (_mf.mpr ⟨_ms.mpr ⟨hzBd,hnr⟩, x,hxBd,hid⟩)
    ·by_cases hxz : x = op x y
     ·exact hnS (_mf.mpr ⟨_ms.mpr ⟨hzBd,hnP⟩, y,hyBd,hyz,congr_arg (fun t=>op t y) hxz.symm⟩)
     ·exact hnP (_mf.mpr ⟨_ss hzBd,x,hxBc,y,hyBc,hxz,hyz,rfl⟩)
 have hdisj : Disjoint Akeep Badd:=_dj.mpr fun z hzA hzB =>
  Finset.mem_compl.mp (_ms.mp (_ss (_ss
   (_ss hzB)))).1 (_ss hzA)
 have hle : Akeep.card + Badd.card ≤ A.card:=by
  rw [← Finset.card_union_of_disjoint hdisj,hmax]; exact card_le_maxIndepCard hnew
 have hsA:=Finset.le_card_sdiff Adrop A
 have huA : Adrop.card≤(setWL op A).card+(setWR op A).card+(setW2 op A).card+(setSL op A).card+(setSR op A).card:=by
  have h1:=_cu (setWL op A ∪ setWR op A ∪ setW2 op A ∪ setSL op A) (setSR op A)
  have h2:=_cu (setWL op A ∪ setWR op A ∪ setW2 op A) (setSL op A)
  have h3:=_cu (setWL op A ∪ setWR op A) (setW2 op A)
  have h4:=_cu (setWL op A) (setWR op A)
  dsimp only [Adrop]; omega
 have hs1:=Finset.le_card_sdiff (setR1 op A ∪ setC1 op A) (remB1 op A)
 have hu1:=_cu (setR1 op A) (setC1 op A)
 have hs2:=Finset.le_card_sdiff
  (setIdL op A ∪ setIdR op A ∪ setLowL op A ∪ setLowR op A) (setB1c op A)
 have hu2 : (setIdL op A ∪ setIdR op A ∪ setLowL op A ∪ setLowR op A).card ≤
   (setIdL op A).card+(setIdR op A).card+(setLowL op A).card+(setLowR op A).card:=by
  have a1:=_cu (setIdL op A ∪ setIdR op A ∪ setLowL op A) (setLowR op A)
  have a2:=_cu (setIdL op A ∪ setIdR op A) (setLowL op A)
  have a3:=_cu (setIdL op A) (setIdR op A)
  omega
 have hs3:=Finset.le_card_sdiff (setR2p op A ∪ setR2s op A ∪ setEl op A) (setB1d op A)
 have hu3 : (setR2p op A ∪ setR2s op A ∪ setEl op A).card ≤
   (setR2p op A).card+(setR2s op A).card+(setEl op A).card:=by
  have a1:=_cu (setR2p op A ∪ setR2s op A) (setEl op A)
  have a2:=_cu (setR2p op A) (setR2s op A)
  omega
 change (setB1c op A).card ≥ _ at hs1
 change (setB1d op A).card ≥ _ at hs2
 change Badd.card ≥ _ at hs3
 change Akeep.card ≥ _ at hsA
 omega
lemma exists_sep_subset {α β γ : Type*} [DecidableEq γ]
  (B : Finset β) (A : Finset α) (f : β → α → γ) (hB : B.Nonempty) :
  let c:=(B.image fun b (x : {x // x ∈ A})=>f b x.1).card
  ∃ S ⊆ A,S.card ≤ c - 1 ∧ c≤(B.image fun b (x : {x // x ∈ S})=>f b x.1).card ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B,(∀ x ∈ S,f b₁ x = f b₂ x) → ∀ x ∈ A,f b₁ x = f b₂ x:=by
 classical
 intro c
 let cnt : Finset α → ℕ:=fun S=>(B.image fun b (x : {x // x ∈ S})=>f b x.1).card
 have hcnt_le : ∀ S ⊆ A,cnt S ≤ c:=fun S hSA=>by
  let proj : ({x // x ∈ A} → γ) → ({x // x ∈ S} → γ):=fun g x=>g ⟨x.1,hSA x.2⟩
  have : B.image (fun b (x : {x // x ∈ S})=>f b x.1) =
    (B.image fun b (x : {x // x ∈ A})=>f b x.1).image proj:=by
   rw [Finset.image_image]; rfl
  dsimp only [cnt]; rw [this]; exact _ci
 have hstep : ∀ (rem : ℕ) (S : Finset α),S ⊆ A → S.card+1 ≤ cnt S → c - cnt S ≤ rem →
   ∃ T ⊆ A,T.card ≤ c - 1 ∧ c ≤ cnt T ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B,(∀ x ∈ T,f b₁ x = f b₂ x) → ∀ x ∈ A,f b₁ x = f b₂ x:=by
  intro rem
  induction rem with
  | zero =>
   intro S hSA hSc hrem
   by_cases hsep : ∀ b₁ ∈ B, ∀ b₂ ∈ B,(∀ x ∈ S,f b₁ x = f b₂ x) → ∀ x ∈ A,f b₁ x = f b₂ x
   ·have:=hcnt_le S hSA; exact ⟨S,hSA,by omega,by omega,hsep⟩
   ·push Not at hsep
    rcases hsep with ⟨b₁, hb₁, b₂, hb₂, hag,x,hxA,hne⟩
    exfalso
    have hlt : cnt S < c:=by
     let proj : ({u // u ∈ A} → γ) → ({u // u ∈ S} → γ):=fun g u=>g ⟨u.1,hSA u.2⟩
     set IA:=B.image fun b (u : {u // u ∈ A})=>f b u.1
     have himg : B.image (fun b (u : {u // u ∈ S})=>f b u.1)=IA.image proj:=by
      rw [Finset.image_image]; rfl
     dsimp only [cnt]; rw [himg]
     refine Nat.lt_of_not_ge fun hge => ?_
     have hinj:=Finset.injOn_of_card_image_eq (le_antisymm _ci hge)
     have heq:=hinj (Finset.mem_image_of_mem _ hb₁) (Finset.mem_image_of_mem _ hb₂)
      (funext fun u=>hag u.1 u.2)
     exact hne (congr_fun heq ⟨x,hxA⟩)
    omega
  | succ rem ih =>
   intro S hSA hSc hrem
   by_cases hsep : ∀ b₁ ∈ B, ∀ b₂ ∈ B,(∀ x ∈ S,f b₁ x = f b₂ x) → ∀ x ∈ A,f b₁ x = f b₂ x
   ·have hge : c ≤ cnt S:=by
     set IS:=B.image fun b (u : {u // u ∈ S})=>f b u.1
     have hpick : ∀ g ∈ IS, ∃ b ∈ B,(fun u : {u // u ∈ S}=>f b u.1)=g :=
      fun g hg=>_mi.mp hg
     let lift : ({u // u ∈ S} → γ) → ({u // u ∈ A} → γ):=fun g u =>
      if hg : g ∈ IS then f (hpick g hg).choose u.1 else f hB.choose u.1
     have hsub : (B.image fun b (u : {u // u ∈ A})=>f b u.1) ⊆ IS.image lift:=by
      intro h hh
      rcases _mi.mp hh with ⟨b,hb,rfl⟩
      have hg : (fun u : {u // u ∈ S}=>f b u.1) ∈ IS:=Finset.mem_image_of_mem _ hb
      refine _mi.mpr ⟨_,hg,funext fun u => ?_⟩
      simp only [lift,dif_pos hg]
      have hsp:=(hpick _ hg).choose_spec
      exact hsep _ hsp.1 b hb (fun s hs=>congr_fun hsp.2 ⟨s,hs⟩) u.1 u.2
     exact (_cc hsub).trans _ci
    have hle:=hcnt_le S hSA
    exact ⟨S,hSA,by omega,hge,hsep⟩
   ·push Not at hsep
    rcases hsep with ⟨b₁, hb₁, b₂, hb₂, hag,x,hxA,hne⟩
    have hxnot : x ∉ S:=fun hxS=>hne (hag x hxS)
    let S' := insert x S
    have hS'A : S' ⊆ A:=Finset.insert_subset hxA hSA
    have hlt : cnt S < cnt S' := by
     let proj : ({u // u ∈ S'} → γ) → ({u // u ∈ S} → γ):=fun g u =>
      g ⟨u.1,Finset.mem_insert_of_mem u.2⟩
     set IS' := B.image fun b (u : {u // u ∈ S'})=>f b u.1
     have himg : B.image (fun b (u : {u // u ∈ S})=>f b u.1)=IS'.image proj:=by
      rw [Finset.image_image]; rfl
     dsimp only [cnt]; rw [himg]
     refine Nat.lt_of_not_ge fun hge => ?_
     have hinj:=Finset.injOn_of_card_image_eq (le_antisymm _ci hge)
     have heq:=hinj (Finset.mem_image_of_mem _ hb₁) (Finset.mem_image_of_mem _ hb₂)
      (funext fun u=>hag u.1 u.2)
     exact hne (congr_fun heq ⟨x,Finset.mem_insert_self x S⟩)
    refine ih S' hS'A (by rw [Finset.card_insert_of_notMem hxnot]; omega) (by omega)
 have h0 : cnt ∅ = 1:=by
  rcases hB with ⟨b₀, hb₀⟩
  refine le_antisymm ?_ (Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _ hb₀⟩)
  have hsub : (B.image fun b (u : {u // u ∈ (∅ : Finset α)})=>f b u.1) ⊆
    {fun u=>f b₀ u.1}:=fun g hg=>by
   rcases _mi.mp hg with ⟨b,_,rfl⟩
   exact Finset.mem_singleton.mpr (funext fun u=>absurd u.2 (Finset.notMem_empty _))
  exact (_cc hsub).trans (by simp)
 exact hstep c ∅ (Finset.empty_subset A) (by simp [h0]) (by omega)
noncomputable def dParam {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : ℕ :=
 let cL:=((coreB0 op A).image fun b (x : {x // x ∈ A})=>op x.1 b).card
 let cR:=((coreB0 op A).image fun b (x : {x // x ∈ A})=>op b x.1).card
 max cL cR - 1
lemma dParam_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  dParam (flipOp op) A = dParam op A:=by
 simp only [dParam,coreB0_flipOp,flipOp,max_comm]
lemma dParam_lt_coreB0 {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (hA : A.Nonempty) : dParam op A<(coreB0 op A).card:=by
 rcases hA with ⟨x₀, hx₀⟩
 have hB : 1≤(coreB0 op A).card:=Finset.card_pos.mpr
  ⟨op x₀ x₀, _mi.mpr ⟨(x₀, x₀),_mp.mpr ⟨hx₀, hx₀⟩, rfl⟩⟩
 have h1 : ((coreB0 op A).image fun b (x : {x // x ∈ A})=>op x.1 b).card≤(coreB0 op A).card :=
  _ci
 have h2 : ((coreB0 op A).image fun b (x : {x // x ∈ A})=>op b x.1).card≤(coreB0 op A).card :=
  _ci
 have hmax : max ((coreB0 op A).image fun b (x : {x // x ∈ A})=>op x.1 b).card
   ((coreB0 op A).image fun b (x : {x // x ∈ A})=>op b x.1).card≤(coreB0 op A).card :=
  max_le h1 h2
 dsimp [dParam]; omega
abbrev ClassFrame (N d : ℕ) :=
 Finset (Fin N) × Finset (Fin N) ×
 (Fin (d+1) → Fin N) × (Fin (d+1) → Fin N) × (Fin (d+1) → Fin N) ×
 (Fin (d+1) → Fin N) × (Fin (d+1) → Fin N) × (Fin (d+1) → Fin N)
def ValidFrame {N d : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
  (fr : ClassFrame N d) : Prop :=
 let (SL,SR,yL,zL,bL,yR,zR,bR):=fr
 let B₀ := coreB0 op A
 SL ⊆ A ∧ SL.card ≤ d ∧ SR ⊆ A ∧ SR.card ≤ d ∧
 (∀ i,yL i ∈ A ∧ zL i ∈ A ∧ bL i = op (yL i) (zL i) ∧ bL i ∈ B₀) ∧
 (∀ i,yR i ∈ A ∧ zR i ∈ A ∧ bR i = op (yR i) (zR i) ∧ bR i ∈ B₀) ∧
 (∀ b ∈ B₀, ∃ i, ∀ s ∈ SL,op s b = op s (bL i)) ∧
 (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, (∀ s ∈ SL,op s b₁ = op s b₂) → ∀ x ∈ A,op x b₁ = op x b₂) ∧
 (∀ b ∈ B₀, ∃ i, ∀ s ∈ SR,op b s = op (bR i) s) ∧
 (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, (∀ s ∈ SR,op b₁ s = op b₂ s) → ∀ x ∈ A,op b₁ x = op b₂ x) ∧
 (d+1≤(B₀.image fun b (s : {s // s ∈ SL})=>op s.1 b).card ∨ d+1≤(B₀.image fun b (s : {s // s ∈ SR})=>op b s.1).card)
lemma exists_validFrame {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
  (hA : A.Nonempty) : ∃ fr : ClassFrame N (dParam op A),ValidFrame op A fr:=by
 classical
 set B₀ := coreB0 op A
 set d:=dParam op A
 rcases hA with ⟨x₀, hx₀⟩
 have hB : B₀.Nonempty :=
  ⟨op x₀ x₀, _mi.mpr ⟨(x₀, x₀),_mp.mpr ⟨hx₀, hx₀⟩, rfl⟩⟩
 set cL:=(B₀.image fun b (x : {x // x ∈ A})=>op x.1 b).card
 set cR:=(B₀.image fun b (x : {x // x ∈ A})=>op b x.1).card
 have hcL_pos : 1 ≤ cL:=Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _ hB.choose_spec⟩
 have hcR_pos : 1 ≤ cR:=Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _ hB.choose_spec⟩
 have hd_eq : d+1=max cL cR:=by change max cL cR - 1+1=max cL cR; omega
 obtain ⟨SL,hSLA,hSLc,hSLimg,hSLsep⟩ := exists_sep_subset B₀ A (fun b x=>op x b) hB
 obtain ⟨SR,hSRA,hSRc,hSRimg,hSRsep⟩ := exists_sep_subset B₀ A (fun b x=>op b x) hB
 have hmk : ∀ (f : Fin N → Fin N → Fin N) (S : Finset (Fin N)),(B₀.image fun b (s : {s // s ∈ S})=>f b s.1).card ≤ d+1 →
   ∃ y z bv : Fin (d+1) → Fin N,(∀ i,y i ∈ A ∧ z i ∈ A ∧ bv i = op (y i) (z i) ∧ bv i ∈ B₀)∧(∀ b ∈ B₀, ∃ i, ∀ s ∈ S,f b s = f (bv i) s):=by
  intro f S hle
  set IS:=B₀.image fun b (s : {s // s ∈ S})=>f b s.1
  let il:=IS.toList
  have hlen : il.length ≤ d+1:=by simpa [il] using hle
  have hrep : ∀ g ∈ IS, ∃ p : Fin N × Fin N,p.1 ∈ A ∧ p.2 ∈ A∧(fun s : {s // s ∈ S}=>f (op p.1 p.2) s.1)=g:=fun g hg=>by
   rcases _mi.mp hg with ⟨b,hb,rfl⟩
   rcases _mi.mp hb with ⟨⟨u,v⟩, huv,rfl⟩
   rcases _mp.mp huv with ⟨hu,hv⟩
   exact ⟨(u,v),hu,hv,rfl⟩
  let pOf : Fin (d+1) → Fin N × Fin N:=fun i =>
   if hi : i.1 < il.length then
    (hrep il[i.1] (Finset.mem_toList.mp (List.getElem_mem hi))).choose
   else (x₀, x₀)
  refine ⟨fun i=>(pOf i).1,fun i=>(pOf i).2,fun i=>op (pOf i).1 (pOf i).2,
   fun i => ?_,fun b hb => ?_⟩
  ·have h12 : (pOf i).1 ∈ A∧(pOf i).2 ∈ A:=by
    dsimp [pOf]; split_ifs with hi
    ·have hs:=(hrep il[i.1] (Finset.mem_toList.mp (List.getElem_mem hi))).choose_spec
     exact ⟨hs.1,hs.2.1⟩
    ·exact ⟨hx₀, hx₀⟩
   exact ⟨h12.1,h12.2,rfl,_mi.mpr ⟨_,_mp.mpr ⟨h12.1,h12.2⟩, rfl⟩⟩
  ·have hg : (fun s : {s // s ∈ S}=>f b s.1) ∈ il :=
    Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hb)
   obtain ⟨idx,hidx,hget⟩ := List.getElem_of_mem hg
   refine ⟨⟨idx,by omega⟩, fun s hs => ?_⟩
   dsimp [pOf]; rw [dif_pos hidx]
   have hsp:=(hrep il[idx] (Finset.mem_toList.mp (List.getElem_mem hidx))).choose_spec
   exact (congr_fun (hsp.2.2.trans hget) ⟨s,hs⟩).symm
 have hSL_le : (B₀.image fun b (s : {s // s ∈ SL})=>op s.1 b).card ≤ cL:=by
  let proj : ({x // x ∈ A} → Fin N) → ({s // s ∈ SL} → Fin N):=fun g s=>g ⟨s.1,hSLA s.2⟩
  have : (B₀.image fun b (s : {s // s ∈ SL})=>op s.1 b) =
    (B₀.image fun b (x : {x // x ∈ A})=>op x.1 b).image proj:=by
   rw [Finset.image_image]; rfl
  rw [this]; exact _ci
 have hSR_le : (B₀.image fun b (s : {s // s ∈ SR})=>op b s.1).card ≤ cR:=by
  let proj : ({x // x ∈ A} → Fin N) → ({s // s ∈ SR} → Fin N):=fun g s=>g ⟨s.1,hSRA s.2⟩
  have : (B₀.image fun b (s : {s // s ∈ SR})=>op b s.1) =
    (B₀.image fun b (x : {x // x ∈ A})=>op b x.1).image proj:=by
   rw [Finset.image_image]; rfl
  rw [this]; exact _ci
 have hcL_le : cL ≤ d+1:=by rw [hd_eq]; exact le_max_left cL cR
 have hcR_le : cR ≤ d+1:=by rw [hd_eq]; exact le_max_right cL cR
 obtain ⟨yL,zL,bL,hbL,hcovL⟩ := hmk (fun b x=>op x b) SL (by omega)
 obtain ⟨yR,zR,bR,hbR,hcovR⟩ := hmk (fun b x=>op b x) SR (by omega)
 refine ⟨(SL,SR,yL,zL,bL,yR,zR,bR),hSLA,by omega,hSRA,by omega,hbL,hbR,hcovL,hSLsep,hcovR,hSRsep, ?_⟩
 have hleL : cL≤(B₀.image fun b (s : {s // s ∈ SL})=>op s.1 b).card:=hSLimg
 have hleR : cR≤(B₀.image fun b (s : {s // s ∈ SR})=>op b s.1).card:=hSRimg
 change d+1≤(B₀.image fun b (s : {s // s ∈ SL})=>op s.1 b).card ∨ d+1≤(B₀.image fun b (s : {s // s ∈ SR})=>op b s.1).card
 rcases le_total cR cL with h | h
 ·left; have : max cL cR = cL:=max_eq_left h; omega
 ·right; have : max cL cR = cR:=max_eq_right h; omega
def frameBdrR {N d : ℕ} (fr : ClassFrame N d) : Finset (Fin N) :=
 fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.2.1
def frameBdrC {N d : ℕ} (fr : ClassFrame N d) : Finset (Fin N) :=
 Finset.univ.image fr.2.2.1 ∪ fr.2.1
def frameBdr {N d : ℕ} (A : Finset (Fin N)) (fr : ClassFrame N d) : Finset (Fin N × Fin N) :=
 (frameBdrR fr ×ˢ A) ∪ (A ×ˢ frameBdrC fr)
def frameSide {N d : ℕ} (B₀ : Finset (Fin N)) (fr : ClassFrame N d) : Finset (Fin N × Fin N) :=
 ((fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.1) ×ˢ B₀) ∪
 (B₀ ×ˢ (Finset.univ.image fr.2.2.2.1 ∪ fr.2.1))
lemma card_frameBdrR_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  {fr : ClassFrame N d} (h : ValidFrame op A fr) : (frameBdrR fr).card≤2*d+1:=by
 have h1:=_cu fr.1 (Finset.univ.image fr.2.2.2.2.2.2.1)
 have h2 : (Finset.univ.image fr.2.2.2.2.2.2.1).card ≤ d+1 :=
  _ci.trans (by rw [Finset.card_univ,Fintype.card_fin])
 have h3:=h.2.1; dsimp [frameBdrR]; omega
lemma card_frameBdrC_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  {fr : ClassFrame N d} (h : ValidFrame op A fr) : (frameBdrC fr).card≤2*d+1:=by
 have h1:=_cu (Finset.univ.image fr.2.2.1) fr.2.1
 have h2 : (Finset.univ.image fr.2.2.1).card ≤ d+1 :=
  _ci.trans (by rw [Finset.card_univ,Fintype.card_fin])
 have h3 : fr.2.1.card ≤ d:=h.2.2.2.1; dsimp [frameBdrC]; omega
lemma card_frameSide_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  {fr : ClassFrame N d} (h : ValidFrame op A fr) :
  (frameSide (coreB0 op A) fr).card≤2*(coreB0 op A).card*(2*d+1):=by
 set B₀ := coreB0 op A
 have hu:=_cu
  ((fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.1) ×ˢ B₀)
  (B₀ ×ˢ (Finset.univ.image fr.2.2.2.1 ∪ fr.2.1))
 rw [_cp,_cp] at hu
 have h1 : (fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.1).card≤2*d+1:=by
  have:=_cu fr.1 (Finset.univ.image fr.2.2.2.2.2.1)
  have : (Finset.univ.image fr.2.2.2.2.2.1).card ≤ d+1 :=
   _ci.trans (by rw [Finset.card_univ,Fintype.card_fin])
  have:=h.2.1; omega
 have h2 : (Finset.univ.image fr.2.2.2.1 ∪ fr.2.1).card≤2*d+1:=by
  have:=_cu (Finset.univ.image fr.2.2.2.1) fr.2.1
  have : (Finset.univ.image fr.2.2.2.1).card ≤ d+1 :=
   _ci.trans (by rw [Finset.card_univ,Fintype.card_fin])
  have : fr.2.1.card ≤ d:=h.2.2.2.1; omega
 have hm1:=Nat.mul_le_mul_right B₀.card h1
 have hm2:=Nat.mul_le_mul_left B₀.card h2
 dsimp only [frameSide]; linarith
lemma ab0_eq_and_cell {N d : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {A B₀ : Finset (Fin N)}
  {fr : ClassFrame N d}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂)
  (hB₁ : coreB0 op₁ A = B₀) (hB₂ : coreB0 op₂ A = B₀)
  (hfr₁ : ValidFrame op₁ A fr) (hfr₂ : ValidFrame op₂ A fr)
  (hside : ∀ p ∈ frameSide B₀ fr,op₁ p.1 p.2=op₂ p.1 p.2)
  (hbdr : ∀ p ∈ frameBdr A fr,op₁ p.1 p.2=op₂ p.1 p.2) :
  (∀ x ∈ A, ∀ b ∈ B₀, op₁ x b = op₂ x b) ∧
  (∀ b ∈ B₀, ∀ x ∈ A,op₁ b x = op₂ b x) ∧
  (∀ y ∈ A, ∀ z ∈ A,op₁ y z ∈ B₀.filter fun b =>
   (∀ s ∈ fr.1,op₂ s b = op₂ (op₂ s y) z) ∧
   (∀ s ∈ fr.2.1,op₂ b s = op₂ y (op₂ z s))) ∧
  (∀ y ∈ A, ∀ z ∈ A,(B₀.filter fun b =>
   (∀ s ∈ fr.1,op₂ s b = op₂ (op₂ s y) z) ∧
   (∀ s ∈ fr.2.1,op₂ b s = op₂ y (op₂ z s))).card ≤ B₀.card - d):=by
 rcases fr with ⟨SL,SR,yL,zL,bL,yR,zR,bR⟩
 rcases hfr₁ with ⟨hSLA,_,hSRA,_,hbL₁, hbR₁, hcovL₁, hsepL₁, hcovR₁, hsepR₁, _⟩
 rcases hfr₂ with ⟨_,_,_,_,hbL₂, hbR₂, _,hsepL₂, _,hsepR₂, hcard₂⟩
 have hAB : ∀ x ∈ A, ∀ b ∈ B₀, op₁ x b = op₂ x b:=by
  intro x hx b hb
  obtain ⟨i,hi⟩ := hcovL₁ b (hB₁.symm ▸ hb)
  have hbi : bL i ∈ B₀ := hB₁ ▸ (hbL₁ i).2.2.2
  have hi₂ : ∀ s ∈ SL,op₂ s b = op₂ s (bL i):=fun s hs=>by
   have h1:=hside (s,b) (_ul _
    (_mp.mpr ⟨_ul _ hs,hb⟩))
   have h2:=hside (s,bL i) (_ul _
    (_mp.mpr ⟨_ul _ hs,hbi⟩))
   rw [← h1,← h2,hi s hs]
  have hxy : op₁ x (yL i)=op₂ x (yL i):=hbdr (x,yL i) (_ur _
   (_mp.mpr ⟨hx,_ul _ (Finset.mem_image_of_mem _
    (_mu i))⟩))
  have hxyB : op₂ x (yL i) ∈ B₀ := hB₂ ▸ _mi.mpr
   ⟨(x,yL i),_mp.mpr ⟨hx,(hbL₁ i).1⟩, rfl⟩
  calc
   op₁ x b = op₁ x (bL i):=hsepL₁ b (hB₁.symm ▸ hb) (bL i) (hbL₁ i).2.2.2 hi x hx
   _ = op₁ (op₁ x (yL i)) (zL i):=by rw [(hbL₁ i).2.2.1,← ha₁]
   _ = op₁ (op₂ x (yL i)) (zL i):=by rw [hxy]
   _ = op₂ (op₂ x (yL i)) (zL i):=hside (op₂ x (yL i),zL i) (_ur _
     (_mp.mpr ⟨hxyB,_ul _
      (Finset.mem_image_of_mem _ (_mu i))⟩))
   _ = op₂ x (bL i):=by rw [ha₂, ← (hbL₂ i).2.2.1]
   _ = op₂ x b:=(hsepL₂ b (hB₂.symm ▸ hb) (bL i) (hbL₂ i).2.2.2 hi₂ x hx).symm
 have hBA : ∀ b ∈ B₀, ∀ x ∈ A,op₁ b x = op₂ b x:=by
  intro b hb x hx
  obtain ⟨i,hi⟩ := hcovR₁ b (hB₁.symm ▸ hb)
  have hbi : bR i ∈ B₀ := hB₁ ▸ (hbR₁ i).2.2.2
  have hi₂ : ∀ s ∈ SR,op₂ b s = op₂ (bR i) s:=fun s hs=>by
   have h1:=hside (b,s) (_ur _
    (_mp.mpr ⟨hb,_ur _ hs⟩))
   have h2:=hside (bR i,s) (_ur _
    (_mp.mpr ⟨hbi,_ur _ hs⟩))
   rw [← h1,← h2,hi s hs]
  have hzx : op₁ (zR i) x = op₂ (zR i) x:=hbdr (zR i,x) (_ul _
   (_mp.mpr ⟨_ur _
    (Finset.mem_image_of_mem _ (_mu i)),hx⟩))
  have hzxB : op₂ (zR i) x ∈ B₀ := hB₂ ▸ _mi.mpr
   ⟨(zR i,x),_mp.mpr ⟨(hbR₁ i).2.1,hx⟩, rfl⟩
  calc
   op₁ b x = op₁ (bR i) x:=hsepR₁ b (hB₁.symm ▸ hb) (bR i) (hbR₁ i).2.2.2 hi x hx
   _ = op₁ (yR i) (op₁ (zR i) x):=by rw [(hbR₁ i).2.2.1,ha₁]
   _ = op₁ (yR i) (op₂ (zR i) x):=by rw [hzx]
   _ = op₂ (yR i) (op₂ (zR i) x):=hside (yR i,op₂ (zR i) x) (_ul _
     (_mp.mpr ⟨_ur _
      (Finset.mem_image_of_mem _ (_mu i)),hzxB⟩))
   _ = op₂ (bR i) x:=by rw [← ha₂, ← (hbR₂ i).2.2.1]
   _ = op₂ b x:=(hsepR₂ b (hB₂.symm ▸ hb) (bR i) (hbR₂ i).2.2.2 hi₂ x hx).symm
 refine ⟨hAB,hBA,fun y hy z hz => ?_,fun y _ z _ => ?_⟩
 ·have hyzB : op₁ y z ∈ B₀ := hB₁ ▸ _mi.mpr
   ⟨(y,z),_mp.mpr ⟨hy,hz⟩, rfl⟩
  refine _mf.mpr ⟨hyzB,fun s hs => ?_,fun s hs => ?_⟩
  ·have hsy : op₁ s y = op₂ s y:=hbdr (s,y) (_ul _
    (_mp.mpr ⟨_ul _ hs,hy⟩))
   have hsyB : op₂ s y ∈ B₀ := hB₂ ▸ _mi.mpr
    ⟨(s,y),_mp.mpr ⟨hSLA hs,hy⟩, rfl⟩
   rw [← hAB s (hSLA hs) (op₁ y z) hyzB,← ha₁, hsy,hBA _ hsyB z hz]
  ·have hzs : op₁ z s = op₂ z s:=hbdr (z,s) (_ur _
    (_mp.mpr ⟨hz,_ur _ hs⟩))
   have hzsB : op₂ z s ∈ B₀ := hB₂ ▸ _mi.mpr
    ⟨(z,s),_mp.mpr ⟨hz,hSRA hs⟩, rfl⟩
   rw [← hBA (op₁ y z) hyzB s (hSRA hs),ha₁, hzs,hAB y hy _ hzsB]
 ·rw [hB₂] at hcard₂
  rcases hcard₂ with hcL | hcR
  ·refine (_cc (t:=B₀.filter fun b =>
     (fun s : {s // s ∈ SL}=>op₂ s.1 b)=fun s=>op₂ (op₂ s.1 y) z) fun b hb => ?_).trans
    (card_fiber_le_of_card_image B₀ _ d hcL _)
   rcases _mf.mp hb with ⟨hbB,h1,_⟩
   exact _mf.mpr ⟨hbB,funext fun s=>h1 s.1 s.2⟩
  ·refine (_cc (t:=B₀.filter fun b =>
     (fun s : {s // s ∈ SR}=>op₂ b s.1)=fun s=>op₂ y (op₂ z s.1)) fun b hb => ?_).trans
    (card_fiber_le_of_card_image B₀ _ d hcR _)
   rcases _mf.mp hb with ⟨hbB,_,h2⟩
   exact _mf.mpr ⟨hbB,funext fun s=>h2 s.1 s.2⟩
lemma op_eq_of_smallM_blocks {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N}
  {A B₀ R₁ C₁ : Finset (Fin N)}
  (ha₁ : Assoc op₁) (ha₂ : Assoc op₂)
  (hB₁ : coreB0 op₁ A = B₀) (hB₂ : coreB0 op₂ A = B₀)
  (hB1B0 : ∀ u ∈ Aᶜ \ B₀, ∀ b ∈ B₀, op₁ u b = op₂ u b)
  (hB0B1 : ∀ b ∈ B₀, ∀ u ∈ Aᶜ \ B₀, op₁ b u = op₂ b u)
  (hB1B1 : ∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, op₁ u v = op₂ u v)
  (hB1A : ∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ x ∈ A,op₁ u x = op₂ u x)
  (hAB1 : ∀ x ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, op₁ x u = op₂ x u)
  (hwR1 : ∀ v ∈ R₁, ∃ u ∈ Aᶜ \ B₀, ∃ x ∈ A,op₁ u x = v ∧ op₂ u x = v)
  (hwC1 : ∀ v ∈ C₁, ∃ u ∈ Aᶜ \ B₀, ∃ x ∈ A,op₁ x u = v ∧ op₂ x u = v)
  (hAB0 : ∀ x ∈ A, ∀ b ∈ B₀, op₁ x b = op₂ x b)
  (hBA0 : ∀ b ∈ B₀, ∀ x ∈ A,op₁ b x = op₂ b x)
  (hAA : ∀ x ∈ A, ∀ y ∈ A,op₁ x y = op₂ x y) : op₁ = op₂ := by
 have hB1A_all : ∀ u ∈ Aᶜ \ B₀, ∀ z ∈ A,op₁ u z = op₂ u z:=fun u hu z hz=>by
  by_cases hR : u ∈ R₁
  ·obtain ⟨w,hw,x,hx,h1,h2⟩ := hwR1 u hR
   have hxz : op₁ x z = op₂ x z:=hAA x hx z hz
   have hxzB : op₂ x z ∈ B₀ := hB₂ ▸ _mi.mpr
    ⟨(x,z),_mp.mpr ⟨hx,hz⟩, rfl⟩
   calc
    op₁ u z = op₁ (op₁ w x) z:=by rw [h1]
    _ = op₁ w (op₁ x z):=ha₁ w x z
    _ = op₂ w (op₂ x z):=by rw [hxz,hB1B0 w hw _ hxzB]
    _ = op₂ u z:=by rw [← ha₂, h2]
  ·exact hB1A u (_ms.mpr ⟨hu,hR⟩) z hz
 have hAB1_all : ∀ z ∈ A, ∀ u ∈ Aᶜ \ B₀, op₁ z u = op₂ z u:=fun z hz u hu=>by
  by_cases hC : u ∈ C₁
  ·obtain ⟨w,hw,x,hx,h1,h2⟩ := hwC1 u hC
   have hzx : op₁ z x = op₂ z x:=hAA z hz x hx
   have hzxB : op₂ z x ∈ B₀ := hB₂ ▸ _mi.mpr
    ⟨(z,x),_mp.mpr ⟨hz,hx⟩, rfl⟩
   calc
    op₁ z u = op₁ z (op₁ x w):=by rw [h1]
    _ = op₁ (op₁ z x) w:=(ha₁ z x w).symm
    _ = op₂ (op₂ z x) w:=by rw [hzx,hB0B1 _ hzxB w hw]
    _ = op₂ z u:=by rw [ha₂, h2]
  ·exact hAB1 z hz u (_ms.mpr ⟨hu,hC⟩)
 have hB0B0 : ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, op₁ b₁ b₂ = op₂ b₁ b₂ := fun b₁ hb₁ b₂ hb₂ => by
  rcases _mi.mp (hB₁.symm ▸ hb₁) with ⟨⟨x,y⟩, hxy,rfl⟩
  rcases _mp.mp hxy with ⟨hx,hy⟩
  have hxy_eq : op₁ x y = op₂ x y:=hAA x hx y hy
  have hyb : op₁ y b₂ = op₂ y b₂ := hAB0 y hy b₂ hb₂
  have hA_all : ∀ w : Fin N,op₁ x w = op₂ x w:=fun w=>by
   by_cases hwA : w ∈ A
   ·exact hAA x hx w hwA
   ·by_cases hwB : w ∈ B₀
    ·exact hAB0 x hx w hwB
    ·exact hAB1_all x hx w (_ms.mpr ⟨Finset.mem_compl.mpr hwA,hwB⟩)
  calc
   op₁ (op₁ x y) b₂ = op₁ x (op₁ y b₂):=ha₁ x y b₂
   _ = op₂ x (op₂ y b₂):=by rw [hyb,hA_all]
   _ = op₂ (op₁ x y) b₂ := by rw [← ha₂, ← hxy_eq]
 funext u v
 by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
 ·exact hAA u huA v hvA
 ·by_cases hvB : v ∈ B₀
  ·exact hAB0 u huA v hvB
  ·exact hAB1_all u huA v (_ms.mpr ⟨Finset.mem_compl.mpr hvA,hvB⟩)
 ·by_cases huB : u ∈ B₀
  ·exact hBA0 u huB v hvA
  ·exact hB1A_all u (_ms.mpr ⟨Finset.mem_compl.mpr huA,huB⟩) v hvA
 ·by_cases huB : u ∈ B₀ <;> by_cases hvB : v ∈ B₀
  ·exact hB0B0 u huB v hvB
  ·exact hB0B1 u huB v (_ms.mpr ⟨Finset.mem_compl.mpr hvA,hvB⟩)
  ·exact hB1B0 u (_ms.mpr ⟨Finset.mem_compl.mpr huA,huB⟩) v hvB
  ·exact hB1B1 u (_ms.mpr ⟨Finset.mem_compl.mpr huA,huB⟩)
    v (_ms.mpr ⟨Finset.mem_compl.mpr hvA,hvB⟩)
def encL {N : ℕ} (op : Fin N → Fin N → Fin N) (p : Fin N × Fin N) : Option (Fin N) :=
 if op p.1 p.2=p.2 then none else some (op p.1 p.2)
def encR {N : ℕ} (op : Fin N → Fin N → Fin N) (p : Fin N × Fin N) : Option (Fin N) :=
 if op p.1 p.2=p.1 then none else some (op p.1 p.2)
def encB {N : ℕ} (op : Fin N → Fin N → Fin N) (p : Fin N × Fin N) : Fin N ⊕ Bool :=
 if op p.1 p.2=p.1 then Sum.inr true
 else if op p.1 p.2=p.2 then Sum.inr false
 else Sum.inl (op p.1 p.2)
lemma eq_of_encL {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {p : Fin N × Fin N}
  (h : encL op₁ p = encL op₂ p) : op₁ p.1 p.2=op₂ p.1 p.2:=by
 dsimp only [encL] at h
 by_cases h1 : op₁ p.1 p.2=p.2 <;> by_cases h2 : op₂ p.1 p.2=p.2 <;>
  simp only [h1,h2, ↓reduceIte,reduceCtorEq,Option.some.injEq] at h
 ·exact h1.trans h2.symm
 ·exact h
lemma eq_of_encR {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {p : Fin N × Fin N}
  (h : encR op₁ p = encR op₂ p) : op₁ p.1 p.2=op₂ p.1 p.2:=by
 dsimp only [encR] at h
 by_cases h1 : op₁ p.1 p.2=p.1 <;> by_cases h2 : op₂ p.1 p.2=p.1 <;>
  simp only [h1,h2, ↓reduceIte,reduceCtorEq,Option.some.injEq] at h
 ·exact h1.trans h2.symm
 ·exact h
lemma eq_of_encB {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {p : Fin N × Fin N}
  (h : encB op₁ p = encB op₂ p) : op₁ p.1 p.2=op₂ p.1 p.2:=by
 dsimp [encB] at h
 split_ifs at h with h1 h2 h3 h4 h2 h3 <;> try (cases h; done)
 ·exact h1.trans h2.symm
 ·exact h4.trans h3.symm
 ·exact Sum.inl.inj h
structure SmallParams where
 m₁ : ℕ
 q : ℕ
 r₁ : ℕ
 c₁ : ℕ
 r₂p : ℕ
 wL : ℕ
 wR : ℕ
 w₂ : ℕ
 d : ℕ
 deriving DecidableEq
def SmallParams.g (P : SmallParams) : ℕ:=P.r₁ + P.c₁ + P.r₂p + P.wL + P.wR + P.w₂
noncomputable def paramsOf {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
  SmallParams :=
 ⟨(coreB0 op A).card,(remB1 op A).card,(setR1 op A).card,(setC1 op A).card,(setR2p op A).card,(setWL op A).card,(setWR op A).card,(setW2 op A).card,dParam op A⟩
structure IsCommonFiber {N : ℕ} (P : SmallParams) (F : Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d) : Prop where
 cards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧ R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧ A.card = N - P.m₁ - P.q
 subs : R₁ ⊆ Aᶜ \ B₀ ∧ C₁ ⊆ Aᶜ \ B₀ ∧ R₂p ⊆ (Aᶜ \ B₀) \ (R₁ ∪ C₁) ∧ WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL
 mem : ∀ op ∈ F,Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧ setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧ setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr
 agree : ∀ a ∈ F, ∀ b ∈ F,(∀ u ∈ Aᶜ \ B₀, ∀ v ∈ B₀, a u v = b u v)∧(∀ v ∈ B₀, ∀ u ∈ Aᶜ \ B₀, a v u = b v u)∧(∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, a u v = b u v)∧(∀ x ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, a x u = b x u)∧(∀ p ∈ frameSide B₀ fr,a p.1 p.2=b p.1 p.2)
 uniq : ∀ a ∈ F, ∀ b ∈ F,(∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ x ∈ A,a u x = b u x) →
  (∀ p ∈ frameBdr A fr,a p.1 p.2=b p.1 p.2) →
  (∀ x ∈ A, ∀ y ∈ A,a x y = b x y) → a = b
def commonMul (N:ℕ) (P : SmallParams) : ℕ :=
 let a:=N - P.m₁ - P.q
 2^(10*N) *
 N^(2*(P.r₁ + P.c₁)+6*(P.d+1)+2*P.q * P.m₁ + 2*P.q*(P.r₁ + P.c₁)+2*P.m₁ * (2*P.d+1)) *
 (P.m₁ + P.g+2)^(P.q^2) *
 (P.m₁ + P.c₁ + P.wR+1)^((P.q - P.c₁)*a)
private lemma card_setsKey_type (N d : ℕ) :
  Fintype.card (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N) ×
   Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × ClassFrame N d) =
   2^(10*N)*N^(6*(d+1)):=by
 have hcf : Fintype.card (ClassFrame N d)=2^(2*N)*N^(6*(d+1)):=by
  simp only [ClassFrame,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun]
  rw [show 2*N = N + N by ring,
   show 6*(d+1)=(d+1)+((d+1)+((d+1)+((d+1)+((d+1)+(d+1))))) by ring]
  simp only [pow_add,mul_assoc]
 simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,hcf]
 rw [show 10*N = N+(N+(N+(N+(N+(N+(N+(N+2*N))))))) by ring]
 simp only [pow_add,mul_assoc]
private lemma card_Iraw_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
  (B₀ B₁ R₁ C₁ : Finset (Fin N)) (fr : ClassFrame N d)
  (hvf : ValidFrame op A fr) (hB : coreB0 op A = B₀) :
  (((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪
   ((B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁)))) ∪ frameSide B₀ fr).card) ≤
   2*B₁.card * B₀.card+2*B₁.card*(R₁.card + C₁.card)+2*B₀.card*(2*d+1):=by
 classical
 have u1:=_cu
  ((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪ ((B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁)))))
  (frameSide B₀ fr)
 have u2:=_cu ((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁))
  ((B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁))))
 have u3:=_cu (B₁ ×ˢ B₀) (B₀ ×ˢ B₁)
 have hsub : (B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁))) ⊆
   ((R₁ ∪ C₁) ×ˢ B₁) ∪ (B₁ ×ˢ (R₁ ∪ C₁)):=fun p hp=>by
  rcases _ms.mp hp with ⟨hp1,hp2⟩
  rcases _mp.mp hp1 with ⟨h1,h2⟩
  by_cases hr : p.1 ∈ R₁ ∪ C₁
  ·exact _ul _ (_mp.mpr ⟨hr,h2⟩)
  ·have hc : p.2 ∈ R₁ ∪ C₁ := by
    by_contra h
    exact hp2 (_mp.mpr
     ⟨_ms.mpr ⟨h1,hr⟩, _ms.mpr ⟨h2,h⟩⟩)
   exact _ur _ (_mp.mpr ⟨h1,hc⟩)
 have hd:=(_cc hsub).trans (_cu _ _)
 have hrc:=_cu R₁ C₁
 have hfs : (frameSide B₀ fr).card≤2*B₀.card*(2*d+1):=by
  rw [← hB]; exact card_frameSide_le hvf
 rw [_cp,_cp] at u3 hd
 have hm1:=Nat.mul_le_mul_right B₁.card hrc
 have hm2:=Nat.mul_le_mul_left B₁.card hrc
 have e1 : B₀.card * B₁.card = B₁.card * B₀.card:=mul_comm _ _
 have e2 : (R₁.card + C₁.card)*B₁.card = B₁.card*(R₁.card + C₁.card):=mul_comm _ _
 have e3 : 2*B₁.card * B₀.card = B₁.card * B₀.card + B₁.card * B₀.card:=by ring
 have e4 : 2*B₁.card*(R₁.card + C₁.card) =
   B₁.card*(R₁.card + C₁.card)+B₁.card*(R₁.card + C₁.card):=by ring
 omega
private lemma card_PalB_le {N : ℕ} (P : SmallParams) (B₀ R₁ C₁ R₂p WL W₂ : Finset (Fin N))
  (hc : B₀.card = P.m₁ ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧ R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ W₂.card = P.w₂) :
  (({Sum.inr true,Sum.inr false} : Finset (Fin N ⊕ Bool)) ∪
   (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl).card ≤ P.m₁ + P.g+2:=by
 classical
 have c0:=_cu ({Sum.inr true,Sum.inr false} : Finset (Fin N ⊕ Bool))
  ((B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl)
 have c1 : ({Sum.inr true,Sum.inr false} : Finset (Fin N ⊕ Bool)).card≤2 :=
  (Finset.card_insert_le _ _).trans (by simp)
 have c2:=_ci (f:=(Sum.inl : Fin N → Fin N ⊕ Bool))
  (s:=B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂)
 have u1:=_cu (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL) W₂
 have u2:=_cu (B₀ ∪ R₁ ∪ C₁ ∪ R₂p) WL
 have u3:=_cu (B₀ ∪ R₁ ∪ C₁) R₂p
 have u4:=_cu (B₀ ∪ R₁) C₁
 have u5:=_cu B₀ R₁
 dsimp only [SmallParams.g]; omega
private lemma encB_mem_PalB {N : ℕ} {op : Fin N → Fin N → Fin N}
  {A B₀ R₁ C₁ R₂p WL W₂ : Finset (Fin N)} {p : Fin N × Fin N}
  (hB : coreB0 op A = B₀) (hr1 : setR1 op A = R₁) (hc1 : setC1 op A = C₁)
  (hr2 : setR2p op A = R₂p) (hwl : setWL op A = WL) (hw2 : setW2 op A = W₂)
  (hp : p ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁))) :
  encB op p ∈ ({Sum.inr true,Sum.inr false} : Finset (Fin N ⊕ Bool)) ∪
   (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl:=by
 classical
 rcases _mp.mp hp with ⟨h1,h2⟩
 have hbc : setB1c op A=(Aᶜ \ B₀) \ (R₁ ∪ C₁):=by simp [setB1c,remB1,hB,hr1,hc1]
 have hm:=mem_b1c_mul_b1c op A (hbc.symm ▸ h1) (hbc.symm ▸ h2)
 rw [hB,hr1,hc1,hr2,hwl,hw2] at hm
 dsimp [encB]
 split_ifs with e1 e2
 ·simp
 ·simp
 ·rcases hm with h | h | h
  ·exact absurd h e1
  ·exact absurd h e2
  ·exact _ur _ (Finset.mem_image_of_mem _ h)
private lemma encR_mem_PalR {N : ℕ} {op : Fin N → Fin N → Fin N}
  {A B₀ C₁ WR : Finset (Fin N)} {p : Fin N × Fin N}
  (hB : coreB0 op A = B₀) (hc1 : setC1 op A = C₁) (hwr : setWR op A = WR)
  (hp : p ∈ A ×ˢ ((Aᶜ \ B₀) \ C₁)) :
  encR op p ∈ insert none ((B₀ ∪ C₁ ∪ WR).image some):=by
 classical
 rcases _mp.mp hp with ⟨hx,hu⟩
 have hu' : p.2 ∈ remB1 (flipOp op) A:=by
  rw [remB1_flipOp,remB1,hB]; exact (_ms.mp hu).1
 have hm:=mem_b1_mul_A (flipOp op) A hu' hx
 change op p.1 p.2=p.1 ∨ op p.1 p.2 ∈ coreB0 (flipOp op) A ∪ setC1 op A ∪ setWR op A at hm
 rw [coreB0_flipOp,hB,hc1,hwr] at hm
 dsimp [encR]; split_ifs with e
 ·exact Finset.mem_insert_self _ _
 ·rcases hm with h | h
  ·exact absurd h e
  ·exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
private lemma card_rawKey_le {N : ℕ} (hN : 1 ≤ N) {α : Type*} (S₁ : Finset α)
  {R₁ C₁ : Finset (Fin N)} {Iraw : Finset (Fin N × Fin N)} {r₁ c₁ b : ℕ}
  (hr₁ : R₁.card = r₁) (hc₁ : C₁.card = c₁) (hI : Iraw.card ≤ b)
  (rawKey : α → ({v // v ∈ R₁} → Fin N × Fin N) × ({v // v ∈ C₁} → Fin N × Fin N) ×
   ({p // p ∈ Iraw} → Fin N)) :
  (S₁.image rawKey).card ≤ N^(2*(r₁ + c₁)+b):=by
 classical
 refine (Finset.card_le_univ _).trans ?_
 simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hr₁, hc₁]
 have heq : (N * N)^r₁ * ((N * N)^c₁ * N ^ Iraw.card)=N^(2*(r₁ + c₁)+Iraw.card):=by
  simp only [pow_add,pow_mul,sq]; ring
 rw [heq]; exact Nat.pow_le_pow_right hN (Nat.add_le_add_left hI _)
private lemma card_PalR_le {N : ℕ} (B₀ C₁ WR : Finset (Fin N)) {m₁ c₁ wR : ℕ}
  (hm : B₀.card = m₁) (hc : C₁.card = c₁) (hw : WR.card = wR) :
  (insert none ((B₀ ∪ C₁ ∪ WR).image some) : Finset (Option (Fin N))).card ≤
   m₁ + c₁ + wR+1:=by
 classical
 refine (Finset.card_insert_le _ _).trans ?_
 have c1:=_ci (f:=(some : Fin N → Option (Fin N))) (s:=B₀ ∪ C₁ ∪ WR)
 have u1:=_cu (B₀ ∪ C₁) WR
 have u2:=_cu B₀ C₁
 omega
private lemma commonFiber_uniq_of_agree {N d : ℕ} {x y : Fin N → Fin N → Fin N}
  {A B₀ R₁ C₁ : Finset (Fin N)} {fr : ClassFrame N d}
  (hax : Assoc x) (hay : Assoc y)
  (hbx : coreB0 x A = B₀) (hby : coreB0 y A = B₀)
  (hfx : ValidFrame x A fr) (hfy : ValidFrame y A fr)
  (h1 : ∀ u ∈ Aᶜ \ B₀, ∀ v ∈ B₀, x u v = y u v)
  (h2 : ∀ v ∈ B₀, ∀ u ∈ Aᶜ \ B₀, x v u = y v u)
  (h3 : ∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, x u v = y u v)
  (hB1A : ∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ z ∈ A,x u z = y u z)
  (h4 : ∀ z ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, x z u = y z u)
  (h5 : ∀ p ∈ frameSide B₀ fr,x p.1 p.2=y p.1 p.2)
  (hbdr : ∀ p ∈ frameBdr A fr,x p.1 p.2=y p.1 p.2)
  (hAA : ∀ u ∈ A, ∀ v ∈ A,x u v = y u v)
  (hwR : ∀ v ∈ R₁, ∃ u ∈ Aᶜ \ B₀, ∃ a ∈ A,x u a = v ∧ y u a = v)
  (hwC : ∀ v ∈ C₁, ∃ u ∈ Aᶜ \ B₀, ∃ a ∈ A,x a u = v ∧ y a u = v) :
  x = y:=by
 obtain ⟨hAB0,hBA0,_,_⟩ := ab0_eq_and_cell hax hay hbx hby hfx hfy h5 hbdr
 exact op_eq_of_smallM_blocks hax hay hbx hby h1 h2 h3 hB1A h4 hwR hwC hAB0 hBA0 hAA
private lemma commonMul_build_fiber {N : ℕ} (P : SmallParams)
  (S₂ F : Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d)
  (hF2 : ∀ op ∈ F,op ∈ S₂)
  (hcards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧ R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧ A.card = N - P.m₁ - P.q)
  (hsubs : R₁ ⊆ Aᶜ \ B₀ ∧ C₁ ⊆ Aᶜ \ B₀ ∧ R₂p ⊆ (Aᶜ \ B₀) \ (R₁ ∪ C₁) ∧ WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL)
  (hmem : ∀ op ∈ S₂, Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧ setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧ setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr)
  (hraw_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ p ∈
   ((Aᶜ \ B₀) ×ˢ B₀) ∪ (B₀ ×ˢ (Aᶜ \ B₀)) ∪
   (((Aᶜ \ B₀) ×ˢ (Aᶜ \ B₀)) \ (((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)))) ∪
   frameSide B₀ fr,x p.1 p.2=y p.1 p.2)
  (hwR_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ v ∈ R₁, ∃ u ∈ Aᶜ \ B₀, ∃ z ∈ A,x u z = v ∧ y u z = v)
  (hwC_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ v ∈ C₁, ∃ u ∈ Aᶜ \ B₀, ∃ z ∈ A,x z u = v ∧ y z u = v)
  (hencB : ∀ x ∈ F, ∀ y ∈ F, ∀ p ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)),encB x p = encB y p)
  (hencR : ∀ x ∈ F, ∀ y ∈ F, ∀ p ∈ A ×ˢ ((Aᶜ \ B₀) \ C₁),encR x p = encR y p) :
  IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr:=by
 have hagree : ∀ x ∈ F, ∀ y ∈ F,(∀ u ∈ Aᶜ \ B₀, ∀ v ∈ B₀, x u v = y u v)∧(∀ v ∈ B₀, ∀ u ∈ Aᶜ \ B₀, x v u = y v u)∧(∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, x u v = y u v)∧(∀ z ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, x z u = y z u)∧(∀ p ∈ frameSide B₀ fr,x p.1 p.2=y p.1 p.2):=fun x hx y hy=>by
  have hraw:=hraw_eq x (hF2 x hx) y (hF2 y hy)
  refine ⟨fun u hu v hv=>hraw (u,v) (_ul _
    (_ul _ (_ul _ (_mp.mpr ⟨hu,hv⟩)))),
   fun v hv u hu=>hraw (v,u) (_ul _
    (_ul _ (_ur _ (_mp.mpr ⟨hv,hu⟩)))),
   fun u hu v hv => ?_,
   fun z hz u hu=>eq_of_encR (hencR x hx y hy (z,u) (_mp.mpr ⟨hz,hu⟩)),
   fun p hp=>hraw p (_ur _ hp)⟩
  by_cases hbc : (u,v) ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁))
  ·exact eq_of_encB (hencB x hx y hy (u,v) hbc)
  ·exact hraw (u,v) (_ul _ (_ur _
    (_ms.mpr ⟨_mp.mpr ⟨hu,hv⟩, hbc⟩)))
 refine ⟨hcards,hsubs,fun op h=>hmem op (hF2 op h),hagree,
  fun x hx y hy hB1A hbdr hAA => ?_⟩
 have hsx:=hmem x (hF2 x hx); have hsy:=hmem y (hF2 y hy)
 obtain ⟨h1,h2,h3,h4,h5⟩ := hagree x hx y hy
 exact commonFiber_uniq_of_agree hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
  hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2 h1 h2 h3 hB1A h4 h5 hbdr hAA
  (hwR_eq x (hF2 x hx) y (hF2 y hy)) (hwC_eq x (hF2 x hx) y (hF2 y hy))
private lemma card_commonMul_step4 {N : ℕ} (P : SmallParams)
  (S₃ : Finset (Fin N → Fin N → Fin N))
  (A B₀ C₁ WR : Finset (Fin N)) (M : ℕ)
  (hcards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ C₁.card = P.c₁ ∧ WR.card = P.wR ∧ A.card = N - P.m₁ - P.q)
  (hC1 : C₁ ⊆ Aᶜ \ B₀)
  (hmemR : ∀ op ∈ S₃, coreB0 op A = B₀ ∧ setC1 op A = C₁ ∧ setWR op A = WR)
  (hfin : ∀ F : Finset (Fin N → Fin N → Fin N),(∀ op ∈ F,op ∈ S₃) →
   (∀ x ∈ F, ∀ y ∈ F, ∀ p ∈ A ×ˢ ((Aᶜ \ B₀) \ C₁),encR x p = encR y p) →
   F.card ≤ M) :
  S₃.card≤(P.m₁ + P.c₁ + P.wR+1)^((P.q - P.c₁)*(N - P.m₁ - P.q))*M:=by
 let PalR : Finset (Option (Fin N)):=insert none ((B₀ ∪ C₁ ∪ WR).image some)
 have hPalR_c : PalR.card ≤ P.m₁ + P.c₁ + P.wR+1 :=
  card_PalR_le B₀ C₁ WR hcards.1 hcards.2.2.1 hcards.2.2.2.1
 have hdom : (A ×ˢ ((Aᶜ \ B₀) \ C₁)).card=(P.q - P.c₁)*(N - P.m₁ - P.q):=by
  rw [_cp,_cs hC1,hcards.2.1,hcards.2.2.1,hcards.2.2.2.2,mul_comm]
 rw [← hdom]
 exact card_le_pow_mul_of_restrict S₃ (A ×ˢ ((Aᶜ \ B₀) \ C₁)) encR (fun _=>PalR)
  (P.m₁ + P.c₁ + P.wR+1) M
  (fun op hop p hp=>by
   obtain ⟨h1,h2,h3⟩ := hmemR op hop; exact encR_mem_PalR h1 h2 h3 hp)
  (fun _ _=>hPalR_c) fun op₃ _=>by
   rw [Finset.filter_congr_decidable]
   exact hfin _ (fun _ h=>(_mf.mp h).1)
    (fun _ hx _ hy p hp=>((_mf.mp hx).2 p hp).trans
     ((_mf.mp hy).2 p hp).symm)
private lemma card_commonMul_step3 {N : ℕ} (P : SmallParams)
  (S₂ : Finset (Fin N → Fin N → Fin N))
  (A B₀ R₁ C₁ R₂p WL W₂ : Finset (Fin N)) (K:ℕ)
  (hcards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧ R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ W₂.card = P.w₂)
  (hmemB : ∀ op ∈ S₂, coreB0 op A = B₀ ∧ setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧ setWL op A = WL ∧ setW2 op A = W₂)
  (hnext : ∀ S₃ : Finset (Fin N → Fin N → Fin N),(∀ op ∈ S₃, op ∈ S₂) →
   (∀ x ∈ S₃, ∀ y ∈ S₃, ∀ p ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)),encB x p = encB y p) → S₃.card ≤ K) :
  S₂.card≤(P.m₁ + P.g+2)^(P.q^2)*K:=by
 set B₁c:=(Aᶜ \ B₀) \ (R₁ ∪ C₁)
 let PalB : Finset (Fin N ⊕ Bool) :=
  {Sum.inr true,Sum.inr false} ∪ (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl
 have hPalB_c : PalB.card ≤ P.m₁ + P.g+2 :=
  card_PalB_le P B₀ R₁ C₁ R₂p WL W₂
   ⟨hcards.1,hcards.2.2.1,hcards.2.2.2.1,hcards.2.2.2.2.1,hcards.2.2.2.2.2.1,hcards.2.2.2.2.2.2⟩
 have hdom : (B₁c ×ˢ B₁c).card ≤ P.q^2:=by
  rw [_cp,sq]
  have hq : B₁c.card ≤ P.q:=hcards.2.1 ▸ _cc _ss
  exact Nat.mul_le_mul hq hq
 refine (card_le_pow_mul_of_restrict S₂ (B₁c ×ˢ B₁c) encB (fun _=>PalB) (P.m₁ + P.g+2) K
  (fun op hop p hp=>by
   obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hmemB op hop
   exact encB_mem_PalB h1 h2 h3 h4 h5 h6 hp)
  (fun _ _=>hPalB_c) fun op₂ _=>by
   rw [Finset.filter_congr_decidable]
   exact hnext _ (fun _ h=>(_mf.mp h).1)
    (fun _ hx _ hy p hp=>((_mf.mp hx).2 p hp).trans
     ((_mf.mp hy).2 p hp).symm)).trans
  (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) hdom))
lemma card_le_commonMul_mul {N : ℕ} (hN : 1 ≤ N) (P : SmallParams)
  (S : Finset (Fin N → Fin N → Fin N))
  (Aof : (Fin N → Fin N → Fin N) → Finset (Fin N))
  (hS : ∀ op ∈ S,Assoc op ∧ IsMulIndep op (Aof op)∧(Aof op).Nonempty ∧ paramsOf op (Aof op)=P)
  (M : ℕ)
  (hfib : ∀ (F : Finset (Fin N → Fin N → Fin N))
   (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d),
   F ⊆ S → (∀ op ∈ F,Aof op = A) →
   IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr → F.card ≤ M) :
  S.card ≤ commonMul N P * M:=by
 classical
 set a:=N - P.m₁ - P.q
 let z0 : Fin N:=⟨0,hN⟩
 have hfr : ∀ op ∈ S, ∃ fr : ClassFrame N P.d,ValidFrame op (Aof op) fr:=fun op hop=>by
  obtain ⟨_,_,hne,hp⟩ := hS op hop
  have hd : dParam op (Aof op)=P.d:=congr_arg SmallParams.d hp
  obtain ⟨fr,hvf⟩ := exists_validFrame op (Aof op) hne
  exact hd ▸ (⟨fr,hvf⟩ : ∃ fr : ClassFrame N (dParam op (Aof op)),ValidFrame op (Aof op) fr)
 let dfltFr : ClassFrame N P.d :=
  (∅, ∅, fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0,fun _=>z0)
 let setsKey:=fun op =>
  (Aof op,coreB0 op (Aof op),setR1 op (Aof op),setC1 op (Aof op),setR2p op (Aof op),setWL op (Aof op),setWR op (Aof op),setW2 op (Aof op),
   if h : op ∈ S then (hfr op h).choose else dfltFr)
 have hsets_img : (S.image setsKey).card≤2^(10*N)*N^(6*(P.d+1)) :=
  (Finset.card_le_univ _).trans (card_setsKey_type N P.d).le
 suffices h1 : ∀ op₀ ∈ S,(S.filter fun op=>setsKey op = setsKey op₀).card ≤
   N^(2*(P.r₁ + P.c₁)+2*P.q * P.m₁ + 2*P.q*(P.r₁ + P.c₁)+2*P.m₁ * (2*P.d+1)) *
   (P.m₁ + P.g+2)^(P.q^2) *
   (P.m₁ + P.c₁ + P.wR+1)^((P.q - P.c₁)*a)*M by
  have:=card_le_mul_of_key S setsKey (2^(10*N)*N^(6*(P.d+1))) _ hsets_img h1
  refine this.trans (le_of_eq ?_)
  dsimp only [commonMul,a]; simp only [pow_add]; ring
 intro op₀ hop₀
 set A:=Aof op₀; set B₀ := coreB0 op₀ A; set B₁ := Aᶜ \ B₀
 set R₁ := setR1 op₀ A; set C₁ := setC1 op₀ A; set B₁c:=B₁ \ (R₁ ∪ C₁)
 set R₂p:=setR2p op₀ A; set WL:=setWL op₀ A; set WR:=setWR op₀ A; set W₂ := setW2 op₀ A
 set fr : ClassFrame N P.d:=(hfr op₀ hop₀).choose
 obtain ⟨_,hind₀, _,hp₀⟩ := hS op₀ hop₀
 have hcards : B₀.card = P.m₁ ∧ B₁.card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧ R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧ A.card = a:=by
  cases hp₀
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl, ?_⟩
  have hcp:=card_partition_smallM hind₀
  change A.card + B₀.card + B₁.card = N at hcp
  change A.card = N - B₀.card - B₁.card; omega
 have hsubs : R₁ ⊆ B₁ ∧ C₁ ⊆ B₁ ∧ R₂p ⊆ B₁c ∧ WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL :=
  ⟨_fs _ _,
   fun v hv=>by have:=_fs _ _ hv; rwa [remB1_flipOp] at this,
   _fs _ _,_fs _ _,_fs _ _,
   _fs _ _⟩
 set S₁ := S.filter fun op=>setsKey op = setsKey op₀
 have hS₁ : ∀ op ∈ S₁, Aof op = A ∧ Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧ setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧ setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr:=by
  intro op hop
  rcases _mf.mp hop with ⟨hopS,hk⟩
  simp only [setsKey,dif_pos hopS,dif_pos hop₀, Prod.mk.injEq] at hk
  rcases hk with ⟨hA,hB,hr1,hc1,hr2,hwl,hwr,hw2,hfeq⟩
  have hvf : ValidFrame op A fr:=by
   have h0:=(hfr op hopS).choose_spec; rw [hfeq] at h0; rwa [hA] at h0
  rw [hA] at hB hr1 hc1 hr2 hwl hwr hw2
  have hind : IsMulIndep op A:=by have hi:=(hS op hopS).2.1; rwa [hA] at hi
  exact ⟨hA,(hS op hopS).1,hind,hB,hr1,hc1,hr2,hwl,hwr,hw2,hvf⟩
 let Iraw : Finset (Fin N × Fin N) :=
  (B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪ ((B₁ ×ˢ B₁) \ (B₁c ×ˢ B₁c)) ∪ frameSide B₀ fr
 have hIraw_card : Iraw.card ≤
   2*P.q * P.m₁ + 2*P.q*(P.r₁ + P.c₁)+2*P.m₁ * (2*P.d+1):=by
  simpa only [hcards.1,hcards.2.1,hcards.2.2.1,hcards.2.2.2.1] using
   card_Iraw_le B₀ B₁ R₁ C₁ fr (hfr op₀ hop₀).choose_spec rfl
 have hwR : ∀ op ∈ S₁, ∀ v : {v // v ∈ R₁}, ∃ p : Fin N × Fin N,p.1 ∈ B₁ ∧ p.2 ∈ A ∧ op p.1 p.2=v.1:=fun op hop v=>by
  have hv : v.1 ∈ setR1 op A:=(hS₁ op hop).2.2.2.2.1.symm ▸ v.2
  rcases (_mf.mp hv).2 with ⟨u,hu,x,hx,hux⟩
  exact ⟨(u,x),by rw [remB1,(hS₁ op hop).2.2.2.1] at hu; exact hu,hx,hux⟩
 have hwC : ∀ op ∈ S₁, ∀ v : {v // v ∈ C₁}, ∃ p : Fin N × Fin N,p.1 ∈ B₁ ∧ p.2 ∈ A ∧ op p.2 p.1=v.1:=fun op hop v=>by
  have hv : v.1 ∈ setC1 op A:=(hS₁ op hop).2.2.2.2.2.1.symm ▸ v.2
  rcases (_mf.mp hv).2 with ⟨u,hu,x,hx,hux⟩
  exact ⟨(u,x),by rw [remB1_flipOp,remB1,(hS₁ op hop).2.2.2.1] at hu; exact hu,hx,hux⟩
 let rawKey:=fun op =>
  ((fun v : {v // v ∈ R₁}=>if h : op ∈ S₁ then (hwR op h v).choose else (z0,z0)),(fun v : {v // v ∈ C₁}=>if h : op ∈ S₁ then (hwC op h v).choose else (z0,z0)),(fun p : {p // p ∈ Iraw}=>op p.1.1 p.1.2))
 have hraw_img : (S₁.image rawKey).card ≤
   N^(2*(P.r₁ + P.c₁)+2*P.q * P.m₁ + 2*P.q*(P.r₁ + P.c₁)+2*P.m₁ * (2*P.d+1)):=by
  simpa only [Nat.add_assoc] using
   card_rawKey_le hN S₁ hcards.2.2.1 hcards.2.2.2.1 hIraw_card rawKey
 rw [mul_assoc,mul_assoc]
 refine card_le_mul_of_key S₁ rawKey _ _ hraw_img fun op₁ _ => ?_
 set S₂ := S₁.filter fun op=>rawKey op = rawKey op₁
 have hF1 : ∀ op ∈ S₂, op ∈ S₁ := fun _ h=>(_mf.mp h).1
 refine card_commonMul_step3 P S₂ A B₀ R₁ C₁ R₂p WL W₂ _
  ⟨hcards.1,hcards.2.1,hcards.2.2.1,hcards.2.2.2.1,hcards.2.2.2.2.1,hcards.2.2.2.2.2.1,hcards.2.2.2.2.2.2.2.1⟩
  (fun op h=>by
   have s:=hS₁ op (hF1 op h)
   exact ⟨s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.2.1⟩)
  fun S₃ hS₃ hencB=>card_commonMul_step4 P S₃ A B₀ C₁ WR M
   ⟨hcards.1,hcards.2.1,hcards.2.2.2.1,hcards.2.2.2.2.2.2.1,hcards.2.2.2.2.2.2.2.2⟩
   hsubs.2.1
   (fun op h=>by
    have s:=hS₁ op (hF1 op (hS₃ op h))
    exact ⟨s.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.1⟩)
   fun F hF3 hencR=>hfib F A B₀ R₁ C₁ R₂p WL WR W₂ fr
    (fun op h=>(_mf.mp (hF1 op (hS₃ op (hF3 op h)))).1)
    (fun op h=>(hS₁ op (hF1 op (hS₃ op (hF3 op h)))).1)
    (commonMul_build_fiber P S₂ F A B₀ R₁ C₁ R₂p WL WR W₂ fr
     (fun op h=>hS₃ op (hF3 op h)) hcards hsubs (fun op h=>(hS₁ op (hF1 op h)).2)
     (fun x hx y hy p hp=>by
      have he:=(_mf.mp hx).2.trans (_mf.mp hy).2.symm
      simp only [rawKey,Prod.mk.injEq] at he
      exact congr_fun he.2.2 ⟨p,hp⟩)
     (fun x hx y hy v hv=>by
      have he:=(_mf.mp hx).2.trans (_mf.mp hy).2.symm
      simp only [rawKey,Prod.mk.injEq] at he
      have hpx:=(hwR x (hF1 x hx) ⟨v,hv⟩).choose_spec
      have hpy:=(hwR y (hF1 y hy) ⟨v,hv⟩).choose_spec
      have hq:=congr_fun he.1 ⟨v,hv⟩
      simp only [dif_pos (hF1 x hx),dif_pos (hF1 y hy)] at hq
      rw [← hq] at hpy; exact ⟨_,hpx.1,_,hpx.2.1,hpx.2.2,hpy.2.2⟩)
     (fun x hx y hy v hv=>by
      have he:=(_mf.mp hx).2.trans (_mf.mp hy).2.symm
      simp only [rawKey,Prod.mk.injEq] at he
      have hpx:=(hwC x (hF1 x hx) ⟨v,hv⟩).choose_spec
      have hpy:=(hwC y (hF1 y hy) ⟨v,hv⟩).choose_spec
      have hq:=congr_fun he.2.1 ⟨v,hv⟩
      simp only [dif_pos (hF1 x hx),dif_pos (hF1 y hy)] at hq
      rw [← hq] at hpy; exact ⟨_,hpx.1,_,hpx.2.1,hpx.2.2,hpy.2.2⟩)
     (fun x hx y hy p hp=>hencB x (hF3 x hx) y (hF3 y hy) p hp) hencR)
lemma encL_mem_pal {N : ℕ} {P : SmallParams} {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) :
  let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
  PalL.card ≤ P.m₁ + P.r₁ + P.wL+1 ∧
  ∀ op ∈ F, ∀ u ∈ Aᶜ \ B₀, ∀ x ∈ A,encL op (u,x) ∈ PalL:=by
 refine ⟨?_,fun op hop u hu x hx => ?_⟩
 ·refine (Finset.card_insert_le _ _).trans ?_
  have c1:=_ci (f:=(some : Fin N → Option (Fin N))) (s:=B₀ ∪ R₁ ∪ WL)
  have u1:=_cu (B₀ ∪ R₁) WL
  have u2:=_cu B₀ R₁
  have hc:=hcf.cards; omega
 ·have hs:=hcf.mem op hop
  have hm:=mem_b1_mul_A op A (by simpa [remB1,hs.2.2.1] using hu) hx
  rw [hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.2.2.1] at hm
  dsimp [encL]; split_ifs with e
  ·exact Finset.mem_insert_self _ _
  ·rcases hm with h | h
   ·exact absurd h e
   ·exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
lemma card_blockII_trivial_le {N : ℕ} {P : SmallParams} {F G : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) (hGF : G ⊆ F)
  (hB1A : ∀ x ∈ G, ∀ y ∈ G, ∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ z ∈ A,x u z = y u z) :
  G.card ≤ P.m₁ ^ ((N - P.m₁ - P.q)^2):=by
 refine (card_le_prod_of_palette G (A ×ˢ A) (fun op p=>op p.1 p.2) (fun _=>B₀)
  (fun _=>P.m₁) (fun x hx y hy hag => ?_) (fun op hop p hp => ?_)
  (fun _ _=>hcf.cards.1.le)).trans
  (by rw [Finset.prod_const,_cp,hcf.cards.2.2.2.2.2.2.2.2,sq])
 ·have hAA : ∀ u ∈ A, ∀ v ∈ A,x u v = y u v:=fun u hu v hv =>
   hag (u,v) (_mp.mpr ⟨hu,hv⟩)
  refine hcf.uniq x (hGF hx) y (hGF hy) (hB1A x hx y hy) (fun p hp => ?_) hAA
  have hfr:=(hcf.mem x (hGF hx)).2.2.2.2.2.2.2.2.2
  have hR : frameBdrR fr ⊆ A:=Finset.union_subset hfr.1 fun u hu=>by
   rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr.2.2.2.2.2.1 i).2.1
  have hC : frameBdrC fr ⊆ A:=Finset.union_subset
   (fun u hu=>by rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr.2.2.2.2.1 i).1)
   hfr.2.2.1
  rcases _un.mp hp with h | h <;> rcases _mp.mp h with ⟨h1,h2⟩
  ·exact hAA p.1 (hR h1) p.2 h2
  ·exact hAA p.1 h1 p.2 (hC h2)
 ·rcases _mp.mp hp with ⟨hx,hy⟩
  exact (hcf.mem op (hGF hop)).2.2.1 ▸ _mi.mpr
   ⟨(p.1,p.2),_mp.mpr ⟨hx,hy⟩, rfl⟩
lemma fiber_base_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (hm1 : 1 ≤ P.m₁)
  {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) :
  let a:=N - P.m₁ - P.q
  let kp:=(P.r₂p+4)/5
  let fL:=max ((P.wL+2)/3) P.w₂
  let fR:=(P.wR+2)/3
  let bd:=2*P.d+1
  let kept:=(a - bd - fL)*(a - bd - fR)
  let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  F.card ≤
   2^(3*N)*N^(2*(kp + fL + fR)) *
   (P.m₁ + P.r₁ + P.wL+1)^((P.q - P.r₁ - kp)*a) *
   (P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept):=by
 classical
 intro a kp fL fR bd kept omitA
 set pL:=P.m₁ + P.r₁ + P.wL+1
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 set B₁ := Aᶜ \ B₀
 set B₁c:=B₁ \ (R₁ ∪ C₁)
 let z0 : Fin N:=⟨0,hN⟩
 have hZp : ∀ op ∈ F, ∃ Z ⊆ R₂p,Z.card = kp ∧ ∀ v ∈ Z, ∃ p : Fin N × Fin N,p.1 ∈ B₁c \ Z ∧ p.2 ∈ B₁c \ Z ∧ op p.1 p.2=v:=by
  intro op hop
  have hs:=hcf.mem op hop
  have hbc : setB1c op A = B₁c:=by
   simp [setB1c,remB1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,B₁c,B₁]
  have hex : ∀ v,(∃ u₁ ∈ B₁c, ∃ u₂ ∈ B₁c,u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v) →
    ∃ p : Fin N × Fin N,p.1 ∈ B₁c ∧ p.2 ∈ B₁c ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ op p.1 p.2=v :=
   fun _ ⟨u₁, h1,u₂, h2,n1,n2,e⟩ => ⟨(u₁, u₂),h1,h2,n1,n2,e⟩
  let wp : Fin N → Fin N × Fin N:=fun v =>
   if h : ∃ u₁ ∈ B₁c, ∃ u₂ ∈ B₁c,u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v
   then (hex v h).choose else (z0,z0)
  have hmem : ∀ v ∈ R₂p, ∃ u₁ ∈ B₁c, ∃ u₂ ∈ B₁c,u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v:=fun v hv=>by
   have:=(_mf.mp (hs.2.2.2.2.2.1.symm ▸ hv)).2
   rwa [hbc] at this
  obtain ⟨Z,hZR,hZc,hZi⟩ := exists_indep_two_ceil (fun v=>(wp v).1) (fun v=>(wp v).2)
   R₂p fun v hv=>by
    have h:=hmem v hv; have hsp:=(hex v h).choose_spec
    have heq : wp v=(hex v h).choose:=dif_pos h
    exact ⟨heq ▸ hsp.2.2.1,heq ▸ hsp.2.2.2.1⟩
  rw [hcf.cards.2.2.2.2.1] at hZc
  refine ⟨Z,hZR,hZc,fun v hv => ?_⟩
  have h:=hmem v (hZR hv); have hsp:=(hex v h).choose_spec
  have heq : wp v=(hex v h).choose:=dif_pos h
  have hi:=hZi v hv; rw [heq] at hi
  exact ⟨_,_ms.mpr ⟨hsp.1,hi.1⟩, _ms.mpr ⟨hsp.2.1,hi.2⟩, hsp.2.2.2.2⟩
 have hRow : ∀ op ∈ F, ∃ Z ⊆ A,Z.card = fL ∧ ∀ y ∈ Z, ∃ p : Fin N × Fin N,((p.1 ∈ B₁c ∧ p.2 ∈ B₁c) ∨ (p.1 ∈ B₁ ∧ p.2 ∈ A \ Z)) ∧ op p.1 p.2=y:=by
  intro op hop
  have hs:=hcf.mem op hop
  have hb1 : remB1 op A = B₁ := by simp [remB1,hs.2.2.1,B₁]
  have hbc : setB1c op A = B₁c:=by
   simp [setB1c,hb1,hs.2.2.2.1,hs.2.2.2.2.1,B₁c]
  rcases le_or_gt ((P.wL+2)/3) P.w₂ with hle | hgt
  ·refine ⟨W₂, hcf.subs.2.2.2.2.2.trans _ss,
    by rw [hcf.cards.2.2.2.2.2.2.2.1]; exact (max_eq_right hle).symm,fun y hy => ?_⟩
   rcases (_mf.mp (hs.2.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u₁, h1,u₂, h2,e⟩
   rw [hbc] at h1 h2; exact ⟨(u₁, u₂),Or.inl ⟨h1,h2⟩, e⟩
  ·have hmem : ∀ y ∈ WL, ∃ p : Fin N × Fin N,p.1 ∈ B₁ ∧ p.2 ∈ A ∧ p.2 ≠ y ∧ op p.1 p.2=y:=fun y hy=>by
    rcases (_mf.mp (hs.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u,hu,x,hx,ne,e⟩
    exact ⟨(u,x),hb1 ▸ hu,hx,ne,e⟩
   let wp : Fin N → Fin N × Fin N :=
    fun y=>if hy : y ∈ WL then (hmem y hy).choose else (z0,z0)
   obtain ⟨Z,hZW,hZc,hZi⟩ := exists_indep_one_ceil (fun y=>(wp y).2) WL fun y hy=>by
    have heq : wp y=(hmem y hy).choose:=dif_pos hy
    exact heq ▸ (hmem y hy).choose_spec.2.2.1
   rw [hcf.cards.2.2.2.2.2.1] at hZc
   refine ⟨Z,hZW.trans hcf.subs.2.2.2.1,hZc.trans (max_eq_left hgt.le).symm,fun y hy => ?_⟩
   have hyW:=hZW hy; have hsp:=(hmem y hyW).choose_spec
   have hi : (hmem y hyW).choose.2 ∉ Z:=by
    have:=hZi y hy; rwa [show wp y=(hmem y hyW).choose from dif_pos hyW] at this
   exact ⟨_,Or.inr ⟨hsp.1,_ms.mpr ⟨hsp.2.1,hi⟩⟩, hsp.2.2.2⟩
 have hCol : ∀ op ∈ F, ∃ Z ⊆ A,Z.card = fR ∧ ∀ y ∈ Z, ∃ p : Fin N × Fin N,p.1 ∈ B₁ ∧ p.2 ∈ A \ Z ∧ op p.2 p.1=y:=by
  intro op hop
  have hs:=hcf.mem op hop
  have hb1 : remB1 (flipOp op) A = B₁ := by rw [remB1_flipOp,remB1,hs.2.2.1]
  have hmem : ∀ y ∈ WR, ∃ p : Fin N × Fin N,p.1 ∈ B₁ ∧ p.2 ∈ A ∧ p.2 ≠ y ∧ op p.2 p.1=y:=fun y hy=>by
   rcases (_mf.mp (hs.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u,hu,x,hx,ne,e⟩
   exact ⟨(u,x),hb1 ▸ hu,hx,ne,e⟩
  let wp : Fin N → Fin N × Fin N:=fun y=>if hy : y ∈ WR then (hmem y hy).choose else (z0,z0)
  obtain ⟨Z,hZW,hZc,hZi⟩ := exists_indep_one_ceil (fun y=>(wp y).2) WR fun y hy=>by
   have heq : wp y=(hmem y hy).choose:=dif_pos hy
   exact heq ▸ (hmem y hy).choose_spec.2.2.1
  rw [hcf.cards.2.2.2.2.2.2.1] at hZc
  refine ⟨Z,hZW.trans hcf.subs.2.2.2.2.1,hZc,fun y hy => ?_⟩
  have hyW:=hZW hy; have hsp:=(hmem y hyW).choose_spec
  have hi : (hmem y hyW).choose.2 ∉ Z:=by
   have:=hZi y hy; rwa [show wp y=(hmem y hyW).choose from dif_pos hyW] at this
  exact ⟨_,hsp.1,_ms.mpr ⟨hsp.2.1,hi⟩, hsp.2.2.2⟩
 let sub3:=fun op =>
  (if h : op ∈ F then (hZp op h).choose else ∅,
   if h : op ∈ F then (hRow op h).choose else ∅,
   if h : op ∈ F then (hCol op h).choose else ∅)
 have hsub3_img : (F.image sub3).card≤2^(3*N) :=
  (_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
   (by simp [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]; ring_nf; exact le_rfl)
 rw [show 2^(3*N)*N^(2*(kp + fL + fR))*pL^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept) =
  2^(3*N)*(N^(2*(kp + fL + fR))*(pL^((P.q - P.r₁ - kp)*a)*((P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept)))) by ring]
 refine card_le_mul_of_key F sub3 (2^(3*N)) _ hsub3_img fun op₀ hop₀ => ?_
 set Zp:=(hZp op₀ hop₀).choose
 set ZR:=(hRow op₀ hop₀).choose
 set ZC:=(hCol op₀ hop₀).choose
 have hZp0:=(hZp op₀ hop₀).choose_spec
 have hZR0:=(hRow op₀ hop₀).choose_spec
 have hZC0:=(hCol op₀ hop₀).choose_spec
 set F₁ := F.filter fun op=>sub3 op = sub3 op₀
 have hw1 : ∀ op ∈ F₁, ∀ v : {v // v ∈ Zp}, ∃ p : Fin N × Fin N,p.1 ∈ B₁c \ Zp ∧ p.2 ∈ B₁c \ Zp ∧ op p.1 p.2=v.1:=fun op h v=>by
  rcases _mf.mp h with ⟨hF,hk⟩
  simp only [sub3,dif_pos hF,dif_pos hop₀, Prod.mk.injEq] at hk
  have hsp:=(hZp op hF).choose_spec
  have h1:=hk.1; rw [h1] at hsp; exact hsp.2.2 v.1 v.2
 have hw2 : ∀ op ∈ F₁, ∀ y : {y // y ∈ ZR}, ∃ p : Fin N × Fin N,((p.1 ∈ B₁c ∧ p.2 ∈ B₁c) ∨ (p.1 ∈ B₁ ∧ p.2 ∈ A \ ZR)) ∧ op p.1 p.2=y.1:=fun op h y=>by
  rcases _mf.mp h with ⟨hF,hk⟩
  simp only [sub3,dif_pos hF,dif_pos hop₀, Prod.mk.injEq] at hk
  have hsp:=(hRow op hF).choose_spec
  have h1:=hk.2.1; rw [h1] at hsp; exact hsp.2.2 y.1 y.2
 have hw3 : ∀ op ∈ F₁, ∀ y : {y // y ∈ ZC}, ∃ p : Fin N × Fin N,p.1 ∈ B₁ ∧ p.2 ∈ A \ ZC ∧ op p.2 p.1=y.1:=fun op h y=>by
  rcases _mf.mp h with ⟨hF,hk⟩
  simp only [sub3,dif_pos hF,dif_pos hop₀, Prod.mk.injEq] at hk
  have hsp:=(hCol op hF).choose_spec
  have h1:=hk.2.2; rw [h1] at hsp; exact hsp.2.2 y.1 y.2
 let wit3:=fun op =>
  ((fun v : {v // v ∈ Zp}=>if h : op ∈ F₁ then (hw1 op h v).choose else (z0,z0)),(fun y : {y // y ∈ ZR}=>if h : op ∈ F₁ then (hw2 op h y).choose else (z0,z0)),(fun y : {y // y ∈ ZC}=>if h : op ∈ F₁ then (hw3 op h y).choose else (z0,z0)))
 have hwit3_img : (F₁.image wit3).card ≤ N^(2*(kp + fL + fR)):=by
  refine (_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans ?_
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,hZp0.2.1,hZR0.2.1,hZC0.2.1]
  exact le_of_eq (by simp only [mul_add,pow_add,pow_mul,sq]; ring)
 refine card_le_mul_of_key F₁ wit3 _ _ hwit3_img fun op₁ hop₁ => ?_
 set F₂ := F₁.filter fun op=>wit3 op = wit3 op₁
 have hZp_sub : Zp ⊆ B₁ \ R₁ := hZp0.1.trans (hcf.subs.2.2.1.trans fun u hu=>by
  rcases _ms.mp hu with ⟨h1,h2⟩
  exact _ms.mpr ⟨h1,fun h=>h2 (_ul _ h)⟩)
 refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ Zp) ×ˢ A) encL (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op
   (_mf.mp (_mf.mp hop).1).1
   p.1 (_ss (_ss (_mp.mp hp).1))
   p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ hop₂ => ?_).trans
  (by rw [_cp,_cs hZp_sub,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hZp0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable (s:=F₂)]
 set F₃ := F₂.filter fun op => ∀ p ∈ ((B₁ \ R₁) \ Zp) ×ˢ A,encL op p = encL op₂ p
 have hB1A_eq : ∀ x ∈ F₃, ∀ y ∈ F₃, ∀ u ∈ B₁ \ R₁, ∀ z ∈ A,x u z = y u z:=by
  intro x hx y hy u hu z hz
  have hbase : ∀ w ∈ (B₁ \ R₁) \ Zp, ∀ t ∈ A,x w t = y w t:=fun w hw t ht =>
   eq_of_encL (((_mf.mp hx).2 (w,t) (_mp.mpr ⟨hw,ht⟩)).trans
    ((_mf.mp hy).2 (w,t) (_mp.mpr ⟨hw,ht⟩)).symm)
  by_cases huZ : u ∈ Zp
  ·have hx1 : x ∈ F₁ := (_mf.mp (_mf.mp hx).1).1
   have hy1 : y ∈ F₁ := (_mf.mp (_mf.mp hy).1).1
   have hxF : x ∈ F:=(_mf.mp hx1).1
   have hyF : y ∈ F:=(_mf.mp hy1).1
   have hwx:=(hw1 x hx1 ⟨u,huZ⟩).choose_spec
   have hwy:=(hw1 y hy1 ⟨u,huZ⟩).choose_spec
   set wp:=(hw1 x hx1 ⟨u,huZ⟩).choose
   have hpeq : (hw1 y hy1 ⟨u,huZ⟩).choose = wp:=by
    have hwxy:=(_mf.mp (_mf.mp hx).1).2.trans
     (_mf.mp (_mf.mp hy).1).2.symm
    simp only [wit3,Prod.mk.injEq] at hwxy
    have:=congr_fun hwxy.1 ⟨u,huZ⟩
    simp only [dif_pos hx1,dif_pos hy1] at this; exact this.symm
   rw [hpeq] at hwy
   have hsub' : B₁c \ Zp ⊆ (B₁ \ R₁) \ Zp:=fun w hw=>by
    rcases _ms.mp hw with ⟨h1,h2⟩
    rcases _ms.mp h1 with ⟨hb,hrc⟩
    exact _ms.mpr ⟨_ms.mpr ⟨hb,
     fun h=>hrc (_ul _ h)⟩, h2⟩
   have h2z : x wp.2 z = y wp.2 z:=hbase wp.2 (hsub' hwx.2.1) z hz
   obtain ⟨hB1B0,_,hB1B1,_,_⟩ := hcf.agree x hxF y hyF
   have hu1B : wp.1 ∈ B₁ := _ss (_ss hwx.1)
   have hstep : x wp.1 (y wp.2 z)=y wp.1 (y wp.2 z):=by
    by_cases htA : y wp.2 z ∈ A
    ·exact hbase wp.1 (hsub' hwx.1) _ htA
    ·by_cases htB : y wp.2 z ∈ B₀
     ·exact hB1B0 wp.1 hu1B _ htB
     ·exact hB1B1 wp.1 hu1B _ (_ms.mpr ⟨Finset.mem_compl.mpr htA,htB⟩)
   have hx_u : x wp.1 wp.2=u:=hwx.2.2
   have hy_u : y wp.1 wp.2=u:=hwy.2.2
   calc
    x u z = x (x wp.1 wp.2) z:=by rw [hx_u]
    _ = x wp.1 (x wp.2 z):=(hcf.mem x hxF).1 wp.1 wp.2 z
    _ = y wp.1 (y wp.2 z):=by rw [h2z,hstep]
    _ = y u z:=by rw [← (hcf.mem y hyF).1,hy_u]
  ·exact hbase u (_ms.mpr ⟨hu,huZ⟩) z hz
 let IntKept:=((A \ frameBdrR fr) \ ZR) ×ˢ ((A \ frameBdrC fr) \ ZC)
 let OmitSet:=((ZR \ frameBdrR fr) ×ˢ ((A \ frameBdrC fr) \ ZC)) ∪
  ((A \ frameBdrR fr) ×ˢ (ZC \ frameBdrC fr))
 have hfr₀ := (hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
 have hbdrR_c : (frameBdrR fr).card ≤ bd:=card_frameBdrR_le hfr₀
 have hbdrC_c : (frameBdrC fr).card ≤ bd:=card_frameBdrC_le hfr₀
 have hkept_ge : kept ≤ IntKept.card:=by
  rw [_cp]
  have h1 : a - bd - fL≤((A \ frameBdrR fr) \ ZR).card:=by
   have s1:=Finset.le_card_sdiff ZR (A \ frameBdrR fr)
   have s2:=Finset.le_card_sdiff (frameBdrR fr) A
   rw [hZR0.2.1,hcf.cards.2.2.2.2.2.2.2.2] at *; omega
  have h2 : a - bd - fR≤((A \ frameBdrC fr) \ ZC).card:=by
   have s1:=Finset.le_card_sdiff ZC (A \ frameBdrC fr)
   have s2:=Finset.le_card_sdiff (frameBdrC fr) A
   rw [hZC0.2.1,hcf.cards.2.2.2.2.2.2.2.2] at *; omega
  exact Nat.mul_le_mul h1 h2
 have homit_ge : omitA ≤ OmitSet.card:=by
  have hdisj : Disjoint ((ZR \ frameBdrR fr) ×ˢ ((A \ frameBdrC fr) \ ZC))
    ((A \ frameBdrR fr) ×ˢ (ZC \ frameBdrC fr)) :=
   _dj.mpr fun p h1 h2 =>
    (_ms.mp (_mp.mp h1).2).2
     (_ms.mp (_mp.mp h2).2).1
  rw [Finset.card_union_of_disjoint hdisj,_cp,_cp]
  have r1 : fL - bd≤(ZR \ frameBdrR fr).card:=by
   have:=Finset.le_card_sdiff (frameBdrR fr) ZR; rw [hZR0.2.1] at this; omega
  have c1 : a - bd - fR≤((A \ frameBdrC fr) \ ZC).card:=by
   have s1:=Finset.le_card_sdiff ZC (A \ frameBdrC fr)
   have s2:=Finset.le_card_sdiff (frameBdrC fr) A
   rw [hZC0.2.1,hcf.cards.2.2.2.2.2.2.2.2] at *; omega
  have r2 : a - bd≤(A \ frameBdrR fr).card:=by
   have:=Finset.le_card_sdiff (frameBdrR fr) A
   rw [hcf.cards.2.2.2.2.2.2.2.2] at this; omega
  have c2 : fR - bd≤(ZC \ frameBdrC fr).card:=by
   have:=Finset.le_card_sdiff (frameBdrC fr) ZC; rw [hZC0.2.1] at this; omega
  exact Nat.add_le_add (Nat.mul_le_mul r1 c1) (Nat.mul_le_mul r2 c2)
 let Bdr:=frameBdr A fr
 have hBdr_sub : Bdr ⊆ A ×ˢ A:=by
  have hR : frameBdrR fr ⊆ A:=Finset.union_subset hfr₀.1 fun u hu=>by
   rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr₀.2.2.2.2.2.1 i).2.1
  have hC : frameBdrC fr ⊆ A:=Finset.union_subset
   (fun u hu=>by rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr₀.2.2.2.2.1 i).1)
   hfr₀.2.2.1
  exact Finset.union_subset (Finset.product_subset_product_left hR)
   (Finset.product_subset_product_right hC)
 have hpart_le : Bdr.card + IntKept.card + OmitSet.card ≤ a^2:=by
  have hsub1 : Bdr ∪ IntKept ∪ OmitSet ⊆ A ×ˢ A:=by
   refine Finset.union_subset (Finset.union_subset hBdr_sub ?_) ?_
   ·intro p hp; rcases _mp.mp hp with ⟨h1,h2⟩
    exact _mp.mpr ⟨_ss (_ss h1),_ss (_ss h2)⟩
   ·intro p hp; rcases _un.mp hp with h | h <;>
     rcases _mp.mp h with ⟨h1,h2⟩
    ·exact _mp.mpr ⟨hZR0.1 (_ss h1),_ss (_ss h2)⟩
    ·exact _mp.mpr ⟨_ss h1,hZC0.1 (_ss h2)⟩
  have hd1 : Disjoint Bdr IntKept:=_dj.mpr fun p h1 h2=>by
   rcases _mp.mp h2 with ⟨hr,hc⟩
   rcases _un.mp h1 with h | h
   ·exact (_ms.mp (_ss hr)).2 (_mp.mp h).1
   ·exact (_ms.mp (_ss hc)).2 (_mp.mp h).2
  have hd2 : Disjoint (Bdr ∪ IntKept) OmitSet:=_dj.mpr fun p h1 h2=>by
   rcases _un.mp h1 with hb | hi
   ·rcases _un.mp hb with hb | hb <;>
     rcases _un.mp h2 with ho | ho
    ·exact (_ms.mp (_mp.mp ho).1).2 (_mp.mp hb).1
    ·exact (_ms.mp (_mp.mp ho).1).2 (_mp.mp hb).1
    ·exact (_ms.mp (_ss (_mp.mp ho).2)).2
      (_mp.mp hb).2
    ·exact (_ms.mp (_mp.mp ho).2).2 (_mp.mp hb).2
   ·rcases _mp.mp hi with ⟨hir,hic⟩
    rcases _un.mp h2 with ho | ho
    ·exact (_ms.mp hir).2 (_ss (_mp.mp ho).1)
    ·exact (_ms.mp hic).2 (_ss (_mp.mp ho).2)
  have hc:=_cc hsub1
  rw [Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1,_cp (s:=A) (t:=A),hcf.cards.2.2.2.2.2.2.2.2,← sq] at hc
  exact hc
 refine (card_le_pow_mul_of_restrict F₃ Bdr (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
  ((P.m₁ - P.d)^IntKept.card)
  (fun op hop p hp=>by
   have hopF : op ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp hop).1).1).1
   rcases _mp.mp (hBdr_sub hp) with ⟨hx,hy⟩
   exact (hcf.mem op hopF).2.2.1 ▸ _mi.mpr
    ⟨(p.1,p.2),_mp.mpr ⟨hx,hy⟩, rfl⟩)
  (fun _ _=>hcf.cards.1.le) fun op₃ hop₃ => ?_).trans ?_
 ·have hop₃F : op₃ ∈ F:=(_mf.mp (_mf.mp
   (_mf.mp hop₃).1).1).1
  let Cell : Fin N × Fin N → Finset (Fin N):=fun p=>B₀.filter fun b =>
   (∀ s ∈ fr.1,op₃ s b = op₃ (op₃ s p.1) p.2) ∧
   (∀ s ∈ fr.2.1,op₃ b s = op₃ p.1 (op₃ p.2 s))
  have h3s:=hcf.mem op₃ hop₃F
  rw [Finset.filter_congr_decidable (s:=F₃)]
  refine (card_le_prod_of_palette _ IntKept (fun (op : Fin N → Fin N →
   Fin N) p=>op p.1 p.2) Cell
   (fun _=>P.m₁ - P.d) (fun x hx y hy hag => ?_) (fun op hop p hp => ?_)
   (fun p hp => ?_)).trans (by rw [Finset.prod_const])
  ·rcases _mf.mp hx with ⟨hx3,hxBd⟩
   rcases _mf.mp hy with ⟨hy3,hyBd⟩
   have hx1 : x ∈ F₁ := (_mf.mp (_mf.mp hx3).1).1
   have hy1 : y ∈ F₁ := (_mf.mp (_mf.mp hy3).1).1
   have hxF : x ∈ F:=(_mf.mp hx1).1
   have hyF : y ∈ F:=(_mf.mp hy1).1
   have hsx:=hcf.mem x hxF; have hsy:=hcf.mem y hyF
   have hbdr_eq : ∀ p ∈ Bdr,x p.1 p.2=y p.1 p.2:=fun p hp =>
    (hxBd p hp).trans (hyBd p hp).symm
   obtain ⟨hB1B0,hB0B1,hB1B1,hAB1,hside⟩ := hcf.agree x hxF y hyF
   have hB1A:=hB1A_eq x hx3 y hy3
   have hwxy:=(_mf.mp (_mf.mp hx3).1).2.trans
    (_mf.mp (_mf.mp hy3).1).2.symm
   simp only [wit3,Prod.mk.injEq] at hwxy
   have hAnZC : ∀ u ∈ A, ∀ z ∈ A \ ZC,x u z = y u z:=by
    intro u hu z hz
    have hzA : z ∈ A:=(_ms.mp hz).1
    have hbase : ∀ r ∈ A \ ZR,x r z = y r z:=fun r hr=>by
     by_cases hrB : r ∈ frameBdrR fr
     ·exact hbdr_eq (r,z) (_ul _ (_mp.mpr ⟨hrB,hzA⟩))
     ·by_cases hzB : z ∈ frameBdrC fr
      ·exact hbdr_eq (r,z) (_ur _
        (_mp.mpr ⟨(_ms.mp hr).1,hzB⟩))
      ·exact hag (r,z) (_mp.mpr
        ⟨_ms.mpr ⟨_ms.mpr ⟨(_ms.mp hr).1,hrB⟩, (_ms.mp hr).2⟩, _ms.mpr ⟨_ms.mpr ⟨hzA,hzB⟩, (_ms.mp hz).2⟩⟩)
    by_cases huZ : u ∈ ZR
    ·have hwx:=(hw2 x hx1 ⟨u,huZ⟩).choose_spec
     have hwy:=(hw2 y hy1 ⟨u,huZ⟩).choose_spec
     set wp:=(hw2 x hx1 ⟨u,huZ⟩).choose
     have hpeq : (hw2 y hy1 ⟨u,huZ⟩).choose = wp:=by
      have:=congr_fun hwxy.2.1 ⟨u,huZ⟩
      simp only [dif_pos hx1,dif_pos hy1] at this; exact this.symm
     rw [hpeq] at hwy
     rcases hwx.1 with ⟨hc1,hc2⟩ | ⟨hb1,ha2⟩
     ·have h1nr : wp.1 ∈ B₁ \ R₁ := _ms.mpr ⟨_ss hc1,
       fun h=>(_ms.mp hc1).2 (_ul _ h)⟩
      have h2nr : wp.2 ∈ B₁ \ R₁ := _ms.mpr ⟨_ss hc2,
       fun h=>(_ms.mp hc2).2 (_ul _ h)⟩
      have h2z : x wp.2 z = y wp.2 z:=hB1A wp.2 h2nr z hzA
      have hst : x wp.1 (y wp.2 z)=y wp.1 (y wp.2 z):=by
       by_cases htA : y wp.2 z ∈ A
       ·exact hB1A wp.1 h1nr _ htA
       ·by_cases htB : y wp.2 z ∈ B₀
        ·exact hB1B0 wp.1 (_ms.mp h1nr).1 _ htB
        ·exact hB1B1 wp.1 (_ms.mp h1nr).1 _
          (_ms.mpr ⟨Finset.mem_compl.mpr htA,htB⟩)
      have hex : x wp.1 wp.2=u:=hwx.2
      have hey : y wp.1 wp.2=u:=hwy.2
      calc
       x u z = x (x wp.1 wp.2) z:=by rw [hex]
       _ = y (y wp.1 wp.2) z:=by rw [hsx.1,h2z,hst,← hsy.1]
       _ = y u z:=by rw [hey]
     ·have h2z : x wp.2 z = y wp.2 z:=hbase wp.2 ha2
      have h2zB : y wp.2 z ∈ B₀ := hsy.2.2.1 ▸ _mi.mpr
       ⟨(wp.2,z),_mp.mpr ⟨(_ms.mp ha2).1,hzA⟩, rfl⟩
      have hex : x wp.1 wp.2=u:=hwx.2
      have hey : y wp.1 wp.2=u:=hwy.2
      calc
       x u z = x (x wp.1 wp.2) z:=by rw [hex]
       _ = y (y wp.1 wp.2) z:=by rw [hsx.1,h2z,hB1B0 wp.1 hb1 _ h2zB,← hsy.1]
       _ = y u z:=by rw [hey]
    ·exact hbase u (_ms.mpr ⟨hu,huZ⟩)
   refine hcf.uniq x hxF y hyF hB1A hbdr_eq fun u hu z hz => ?_
   by_cases hzZ : z ∈ ZC
   ·have hwx:=(hw3 x hx1 ⟨z,hzZ⟩).choose_spec
    have hwy:=(hw3 y hy1 ⟨z,hzZ⟩).choose_spec
    set wp:=(hw3 x hx1 ⟨z,hzZ⟩).choose
    have hpeq : (hw3 y hy1 ⟨z,hzZ⟩).choose = wp:=by
     have:=congr_fun hwxy.2.2 ⟨z,hzZ⟩
     simp only [dif_pos hx1,dif_pos hy1] at this; exact this.symm
    rw [hpeq] at hwy
    have hux : x u wp.2=y u wp.2:=hAnZC u hu wp.2 hwx.2.1
    have huxB : y u wp.2 ∈ B₀ := hsy.2.2.1 ▸ _mi.mpr
     ⟨(u,wp.2),_mp.mpr ⟨hu,(_ms.mp hwx.2.1).1⟩, rfl⟩
    have hex : x wp.2 wp.1=z:=hwx.2.2
    have hey : y wp.2 wp.1=z:=hwy.2.2
    calc
     x u z = x u (x wp.2 wp.1):=by rw [hex]
     _ = y u (y wp.2 wp.1):=by rw [← hsx.1,hux,hB0B1 _ huxB wp.1 hwx.1,hsy.1]
     _ = y u z:=by rw [hey]
   ·exact hAnZC u hu z (_ms.mpr ⟨hz,hzZ⟩)
  ·rcases _mf.mp hop with ⟨hop3,hopBd⟩
   have hopF : op ∈ F:=(_mf.mp (_mf.mp
    (_mf.mp hop3).1).1).1
   have hso:=hcf.mem op hopF
   obtain ⟨_,_,hcell,_⟩ := ab0_eq_and_cell hso.1 h3s.1 hso.2.2.1 h3s.2.2.1
    hso.2.2.2.2.2.2.2.2.2 h3s.2.2.2.2.2.2.2.2.2 (hcf.agree op hopF op₃ hop₃F).2.2.2.2 hopBd
   rcases _mp.mp hp with ⟨h1,h2⟩
   exact hcell p.1 (_ss (_ss h1))
    p.2 (_ss (_ss h2))
  ·obtain ⟨_,_,_,hle⟩ := ab0_eq_and_cell h3s.1 h3s.1 h3s.2.2.1 h3s.2.2.1
    h3s.2.2.2.2.2.2.2.2.2 h3s.2.2.2.2.2.2.2.2.2
    (fun _ _=>rfl) (fun _ _=>rfl)
   rcases _mp.mp hp with ⟨h1,h2⟩
   exact hcf.cards.1 ▸ hle p.1 (_ss (_ss h1))
    p.2 (_ss (_ss h2))
 ·
  set d₁ := IntKept.card - kept
  have hik : IntKept.card = kept + d₁ := by omega
  rw [mul_comm,hik,pow_add,mul_assoc]
  refine Nat.mul_le_mul_left ((P.m₁ - P.d)^kept) ?_
  calc
   (P.m₁ - P.d)^d₁ * P.m₁ ^ Bdr.card
    ≤ P.m₁ ^ d₁ * P.m₁ ^ Bdr.card :=
     Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) d₁)
   _ = P.m₁ ^ (d₁ + Bdr.card):=(pow_add _ _ _).symm
   _ ≤ P.m₁ ^ (a^2 - omitA - kept):=Nat.pow_le_pow_right hm1 (by omega)
lemma fiber_idL_le {N : ℕ} {P : SmallParams} {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hid : ∀ op ∈ F,P.q≤14*(setIdL op A).card) :
  let a:=N - P.m₁ - P.q
  let k:=(P.q+13)/14
  let pL:=P.m₁ + P.r₁ + P.wL+1
  F.card≤2^N*2^(k * a)*pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁ ^ (a^2):=by
 classical
 intro a k pL
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 set B₁ := Aᶜ \ B₀
 have hsel : ∀ op ∈ F, ∃ U ⊆ B₁ \ R₁, U.card = k ∧ ∀ u ∈ U,a/3≤(A.filter fun x=>op u x = x).card:=fun op hop=>by
  have hk : k≤(setIdL op A).card:=by have:=hid op hop; omega
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq hk
  have hs:=hcf.mem op hop
  refine ⟨U,hU.trans ((_fs _ _).trans fun u hu=>by
   rcases _ms.mp hu with ⟨h1,h2⟩
   exact _ms.mpr ⟨by simpa [remB1,hs.2.2.1,B₁] using h1,
    fun h=>h2 (_ul _ (hs.2.2.2.1.symm ▸ h))⟩),hUc,
   fun u hu=>by simpa [hcf.cards.2.2.2.2.2.2.2.2] using (_mf.mp (hU hu)).2⟩
 let Uof:=fun op=>if h : op ∈ F then (hsel op h).choose else ∅
 rw [mul_assoc (2^N),mul_assoc (2^N)]
 refine card_le_mul_of_key F Uof (2^N) _
  ((card_image_subset_le F Finset.univ Uof fun _ _=>Finset.subset_univ _).trans (by simp))
  fun op₀ hop₀ => ?_
 set U₀ := (hsel op₀ hop₀).choose
 have hU0:=(hsel op₀ hop₀).choose_spec
 set F₁ := F.filter fun op=>Uof op = U₀
 have hsplit_img : (F₁.image fun op (p : {p // p ∈ U₀ ×ˢ A})=>encL op p.1).card ≤
   2^(k * a)*pL^(k * a - k*(a/3)):=by
  have hka : (U₀ ×ˢ A).card = k * a:=by
   rw [_cp,hU0.2.1,hcf.cards.2.2.2.2.2.2.2.2]
  have h:=card_image_split_palette_le F₁ (U₀ ×ˢ A) encL
   (fun _=>PalL) (fun _=>{none}) pL 1 (k*(a/3))
   (by dsimp [pL]; omega)
   (by rw [hka]; exact Nat.mul_le_mul_left k (Nat.div_le_self a 3))
   (fun op hop=>by
    rcases _mf.mp hop with ⟨hopF,hUeq⟩
    have heq : (hsel op hopF).choose = U₀ := by simpa [Uof,dif_pos hopF] using hUeq
    let J:=(U₀ ×ˢ A).filter fun p=>op p.1 p.2=p.2
    have hJc : k*(a/3) ≤ J.card:=by
     have hJeq : J = U₀.biUnion fun u=>(A.filter fun x=>op u x = x).map
       ⟨fun x=>(u,x),fun _ _ h=>(Prod.mk.inj h).2⟩ := by
      ext ⟨u,x⟩
      simp only [J,_mf,_mp,Finset.mem_biUnion,Finset.mem_map]
      constructor
      ·rintro ⟨⟨hu,hx⟩, he⟩; exact ⟨u,hu,x,⟨hx,he⟩, rfl⟩
      ·rintro ⟨u', hu', x', ⟨hx', he'⟩, hmk⟩
       rcases Prod.mk.inj hmk with ⟨rfl,rfl⟩; exact ⟨⟨hu', hx'⟩, he'⟩
     rw [hJeq,Finset.card_biUnion fun u₁ _ u₂ _ hne=>_dj.mpr fun p h1 h2
      => by
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_,_,rfl⟩; rcases h2 with ⟨_,_,e⟩
      exact hne (Prod.mk.inj e.symm).1]
     calc
      k*(a/3) = ∑ _u ∈ U₀, (a/3):=by rw [Finset.sum_const,smul_eq_mul,hU0.2.1]
      _ ≤ ∑ u ∈ U₀, _:=_su fun u hu=>by
        rw [Finset.card_map]
        exact (hsel op hopF).choose_spec.2.2 u (heq.symm ▸ hu)
    exact ⟨J,_fs _ _,hJc,
     fun p hp=>by simp [encL,(Finset.mem_filter.mp hp).2],
     fun p hp hnot=>by
      rcases _mp.mp hp with ⟨hu,hx⟩
      have _:=hnot
      exact hPalL_m op hopF p.1 (_ms.mp (hU0.1 hu)).1 p.2 hx⟩)
   (fun _ _=>hPalL_c) (fun _ _=>by simp)
  simpa [hka] using h
 have hku : k ≤ P.q - P.r₁ := by
  have:=_cc hU0.1
  rwa [hU0.2.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1] at this
 have hexp : (k * a - k*(a/3))+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a - k*(a/3):=by
  have h1 : k*(a/3) ≤ k * a:=Nat.mul_le_mul_left k (Nat.div_le_self a 3)
  have h2 : k * a+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a:=by
   rw [← Nat.add_mul,Nat.add_sub_of_le hku]
  omega
 refine le_trans ?_ (le_of_eq (show
  (2^(k * a)*pL^(k * a - k*(a/3)))*(pL^((P.q - P.r₁ - k)*a)*P.m₁ ^ (a^2))=_ by
  rw [← hexp,pow_add]; ring))
 have hF1_eq : (F.filter fun op=>Uof op = Uof op₀)=F₁ :=
  Finset.filter_congr fun _ _=>by dsimp only [Uof]; rw [dif_pos hop₀]
 rw [hF1_eq]
 refine card_le_mul_of_key F₁ (fun op (p : {p // p ∈ U₀ ×ˢ A})=>encL op p.1) _ _
  hsplit_img fun op₁ hop₁ => ?_
 set F₂ := F₁.filter fun op =>
  (fun p : {p // p ∈ U₀ ×ˢ A}=>encL op p.1)=fun p=>encL op₁ p.1
 refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ U₀) ×ˢ A) encL (fun _=>PalL) pL
  (P.m₁ ^ (a^2))
  (fun op hop p hp=>hPalL_m op (_mf.mp (_mf.mp hop).1).1
   p.1 (_ss (_ss (_mp.mp hp).1))
   p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ _ => ?_).trans
  (by rw [_cp,_cs hU0.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hU0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable]
 refine card_blockII_trivial_le hcf
  (fun op h=>(_mf.mp (_mf.mp (_mf.mp h).1).1).1)
  fun x hx y hy u hu z hz => ?_
 by_cases huU : u ∈ U₀
 ·have h1:=(_mf.mp (_mf.mp hx).1).2
  have h2:=(_mf.mp (_mf.mp hy).1).2
  exact eq_of_encL (congr_fun (h1.trans h2.symm) ⟨(u,z),_mp.mpr ⟨huU,hz⟩⟩)
 ·have hp : (u,z) ∈ ((B₁ \ R₁) \ U₀) ×ˢ A :=
   _mp.mpr ⟨_ms.mpr ⟨hu,huU⟩, hz⟩
  exact eq_of_encL (((_mf.mp hx).2 _ hp).trans
   ((_mf.mp hy).2 _ hp).symm)
lemma fiber_lowL_le {N : ℕ} {P : SmallParams} {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hlow : ∀ op ∈ F,P.q≤14*(setLowL op A).card) :
  let a:=N - P.m₁ - P.q
  let k:=(P.q+13)/14
  let pL:=P.m₁ + P.r₁ + P.wL+1
  F.card≤2^N*2^(k * a)*(P.r₁ + P.wL+1)^(k*(a/3))*pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁ ^ (a^2):=by
 classical
 intro a k pL
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 let PalQ : Finset (Option (Fin N)):=insert none ((R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 have hPalQ_c : PalQ.card ≤ P.r₁ + P.wL+1:=by
  refine (Finset.card_insert_le _ _).trans ?_
  have c1:=_ci (f:=(some : Fin N → Option (Fin N))) (s:=R₁ ∪ WL)
  have u1:=_cu R₁ WL
  have hc:=hcf.cards; omega
 set B₁ := Aᶜ \ B₀
 have hsel : ∀ op ∈ F, ∃ U ⊆ B₁ \ R₁, U.card = k ∧ ∀ u ∈ U,a/3≤(A.filter fun x=>op u x ∈ R₁ ∪ WL).card:=fun op hop=>by
  have hk : k≤(setLowL op A).card:=by have:=hlow op hop; omega
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq hk
  have hs:=hcf.mem op hop
  refine ⟨U,hU.trans ((_fs _ _).trans (_ss.trans fun u hu=>by
   rcases _ms.mp hu with ⟨h1,h2⟩
   exact _ms.mpr ⟨by simpa [remB1,hs.2.2.1,B₁] using h1,
    fun h=>h2 (_ul _ (hs.2.2.2.1.symm ▸ h))⟩)),hUc,
   fun u hu=>by
    simpa [hcf.cards.2.2.2.2.2.2.2.2,hs.2.2.2.1,hs.2.2.2.2.2.2.1] using
     (_mf.mp (hU hu)).2⟩
 let Uof:=fun op=>if h : op ∈ F then (hsel op h).choose else ∅
 rw [mul_assoc (2^N),mul_assoc (2^N),mul_assoc (2^N)]
 refine card_le_mul_of_key F Uof (2^N) _
  ((card_image_subset_le F Finset.univ Uof fun _ _=>Finset.subset_univ _).trans (by simp))
  fun op₀ hop₀ => ?_
 set U₀ := (hsel op₀ hop₀).choose
 have hU0:=(hsel op₀ hop₀).choose_spec
 set F₁ := F.filter fun op=>Uof op = U₀
 have hka : (U₀ ×ˢ A).card = k * a:=by
  rw [_cp,hU0.2.1,hcf.cards.2.2.2.2.2.2.2.2]
 have hsplit_img : (F₁.image fun op (p : {p // p ∈ U₀ ×ˢ A})=>encL op p.1).card ≤
   2^(k * a)*((P.r₁ + P.wL+1)^(k*(a/3))*pL^(k * a - k*(a/3))):=by
  have h:=card_image_split_palette_le F₁ (U₀ ×ˢ A) encL
   (fun _=>PalL) (fun _=>PalQ) pL (P.r₁ + P.wL+1) (k*(a/3))
   (by dsimp [pL]; omega)
   (by rw [hka]; exact Nat.mul_le_mul_left k (Nat.div_le_self a 3))
   (fun op hop=>by
    rcases _mf.mp hop with ⟨hopF,hUeq⟩
    have heq : (hsel op hopF).choose = U₀ := by simpa [Uof,dif_pos hopF] using hUeq
    let J:=(U₀ ×ˢ A).filter fun p=>op p.1 p.2 ∈ R₁ ∪ WL
    have hJc : k*(a/3) ≤ J.card:=by
     have hJeq : J = U₀.biUnion fun u=>(A.filter fun x=>op u x ∈ R₁ ∪ WL).map
       ⟨fun x=>(u,x),fun _ _ h=>(Prod.mk.inj h).2⟩ := by
      ext ⟨u,x⟩
      simp only [J,_mf,_mp,Finset.mem_biUnion,Finset.mem_map]
      constructor
      ·rintro ⟨⟨hu,hx⟩, he⟩; exact ⟨u,hu,x,⟨hx,he⟩, rfl⟩
      ·rintro ⟨u', hu', x', ⟨hx', he'⟩, hmk⟩
       rcases Prod.mk.inj hmk with ⟨rfl,rfl⟩; exact ⟨⟨hu', hx'⟩, he'⟩
     rw [hJeq,Finset.card_biUnion fun u₁ _ u₂ _ hne=>_dj.mpr fun p h1 h2
      => by
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_,_,rfl⟩; rcases h2 with ⟨_,_,e⟩
      exact hne (Prod.mk.inj e.symm).1]
     calc
      k*(a/3) = ∑ _u ∈ U₀, (a/3):=by rw [Finset.sum_const,smul_eq_mul,hU0.2.1]
      _ ≤ ∑ u ∈ U₀, _:=_su fun u hu=>by
        rw [Finset.card_map]; exact (hsel op hopF).choose_spec.2.2 u (heq.symm ▸ hu)
    exact ⟨J,_fs _ _,hJc,
     fun p hp=>by
      dsimp [encL,PalQ]; split_ifs
      ·exact Finset.mem_insert_self _ _
      ·exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (_mf.mp
       hp).2),
     fun p hp hnot=>by
      rcases _mp.mp hp with ⟨hu,hx⟩
      have _:=hnot
      exact hPalL_m op hopF p.1 (_ms.mp (hU0.1 hu)).1 p.2 hx⟩)
   (fun _ _=>hPalL_c) (fun _ _=>hPalQ_c)
  simpa [hka] using h
 have hku : k ≤ P.q - P.r₁ := by
  have:=_cc hU0.1
  rwa [hU0.2.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1] at this
 have hexp : (k * a - k*(a/3))+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a - k*(a/3):=by
  have h1 : k*(a/3) ≤ k * a:=Nat.mul_le_mul_left k (Nat.div_le_self a 3)
  have h2 : k * a+(P.q - P.r₁ - k)*a=(P.q - P.r₁)*a:=by
   rw [← Nat.add_mul,Nat.add_sub_of_le hku]
  omega
 refine le_trans ?_ (le_of_eq (show
  (2^(k * a)*((P.r₁ + P.wL+1)^(k*(a/3))*pL^(k * a - k*(a/3))))*(pL^((P.q - P.r₁ - k)*a)*P.m₁ ^ (a^2))=_ by
  rw [← hexp,pow_add]; ring))
 have hF1_eq : (F.filter fun op=>Uof op = Uof op₀)=F₁ :=
  Finset.filter_congr fun _ _=>by dsimp only [Uof]; rw [dif_pos hop₀]
 rw [hF1_eq]
 refine card_le_mul_of_key F₁ (fun op (p : {p // p ∈ U₀ ×ˢ A})=>encL op p.1) _ _
  hsplit_img fun op₁ _ => ?_
 set F₂ := F₁.filter fun op =>
  (fun p : {p // p ∈ U₀ ×ˢ A}=>encL op p.1)=fun p=>encL op₁ p.1
 refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ U₀) ×ˢ A) encL (fun _=>PalL) pL
  (P.m₁ ^ (a^2))
  (fun op hop p hp=>hPalL_m op (_mf.mp (_mf.mp hop).1).1
   p.1 (_ss (_ss (_mp.mp hp).1))
   p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun _ _ => ?_).trans
  (by rw [_cp,_cs hU0.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hU0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable]
 refine card_blockII_trivial_le hcf
  (fun op h=>(_mf.mp (_mf.mp (_mf.mp h).1).1).1)
  fun x hx y hy u hu z hz => ?_
 by_cases huU : u ∈ U₀
 ·have h1:=(_mf.mp (_mf.mp hx).1).2
  have h2:=(_mf.mp (_mf.mp hy).1).2
  exact eq_of_encL (congr_fun (h1.trans h2.symm) ⟨(u,z),_mp.mpr ⟨huU,hz⟩⟩)
 ·have hp : (u,z) ∈ ((B₁ \ R₁) \ U₀) ×ˢ A :=
   _mp.mpr ⟨_ms.mpr ⟨hu,huU⟩, hz⟩
  exact eq_of_encL (((_mf.mp hx).2 _ hp).trans
   ((_mf.mp hy).2 _ hp).symm)
lemma fiber_r2s_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (ha3 : 3 ≤ N - P.m₁ - P.q)
  {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hr2s : ∀ op ∈ F,P.q≤14*(setR2s op A).card) :
  let a:=N - P.m₁ - P.q
  let z₀ := ((P.q+13)/14+2)/3
  let pL:=P.m₁ + P.r₁ + P.wL+1
  F.card≤2^N * N ^ z₀ * pL^((P.q - P.r₁)*a - z₀ * (a/3))*P.m₁ ^ (a^2):=by
 classical
 intro a z₀ pL
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 set B₁ := Aᶜ \ B₀
 have hsel : ∀ op ∈ F, ∃ Z ⊆ B₁ \ R₁, Z.card = z₀ ∧ ∀ v ∈ Z, ∃ u ∈ (B₁ \ R₁) \ Z,op v u = v ∧ a/3≤(A.filter fun x=>op u x ∈ B₀).card:=fun op hop=>by
  have hs:=hcf.mem op hop
  have hbd_sub : setB1d op A ⊆ B₁ \ R₁ := _ss.trans fun u hu=>by
   rcases _ms.mp hu with ⟨h1,h2⟩
   exact _ms.mpr ⟨by simpa [remB1,hs.2.2.1,B₁] using h1,
    fun h=>h2 (_ul _ (hs.2.2.2.1.symm ▸ h))⟩
  have hw : ∀ v ∈ setR2s op A, ∃ u,u ∈ setB1d op A ∧ u ≠ v ∧ op v u = v :=
   fun v hv=>(_mf.mp hv).2
  let f : Fin N → Fin N:=fun v=>if hv : v ∈ setR2s op A then (hw v hv).choose else v
  obtain ⟨Z', hZ'sub,hZ'c,hZ'i⟩ := exists_indep_one_ceil f (setR2s op A) fun v hv=>by
   have heq : f v=(hw v hv).choose:=dif_pos hv
   exact heq ▸ (hw v hv).choose_spec.2.1
  have hzle : z₀ ≤ Z'.card:=by have:=hr2s op hop; omega
  obtain ⟨Z,hZZ', hZc⟩ := Finset.exists_subset_card_eq hzle
  refine ⟨Z,(hZZ'.trans hZ'sub).trans ((_fs _ _).trans
   (_ss.trans hbd_sub)),hZc,fun v hv => ?_⟩
  have hvS:=hZ'sub (hZZ' hv)
  have hsp:=(hw v hvS).choose_spec
  have hi : (hw v hvS).choose ∉ Z:=fun h =>
   hZ'i v (hZZ' hv) (by rw [show f v=(hw v hvS).choose from dif_pos hvS]; exact hZZ' h)
  refine ⟨(hw v hvS).choose,_ms.mpr ⟨hbd_sub hsp.1,hi⟩, hsp.2.2, ?_⟩
  have hge:=card_toB0_ge (hcf.cards.2.2.2.2.2.2.2.2.symm ▸ ha3) hsp.1
  rwa [hcf.cards.2.2.2.2.2.2.2.2,hs.2.2.1] at hge
 let Zof:=fun op=>if h : op ∈ F then (hsel op h).choose else ∅
 rw [mul_assoc (2^N),mul_assoc (2^N)]
 refine card_le_mul_of_key F Zof (2^N) _
  ((card_image_subset_le F Finset.univ Zof fun _ _=>Finset.subset_univ _).trans (by simp))
  fun op₀ hop₀ => ?_
 set Z:=(hsel op₀ hop₀).choose
 have hZ0:=(hsel op₀ hop₀).choose_spec
 set F₁ := F.filter fun op=>Zof op = Z
 have hwit : ∀ op ∈ F₁, ∀ v : {v // v ∈ Z}, ∃ u ∈ (B₁ \ R₁) \ Z,op v.1 u = v.1 ∧ a/3≤(A.filter fun x=>op u x ∈ B₀).card:=by
  intro op hop v
  rcases _mf.mp hop with ⟨hopF,hZeq⟩
  have heq : (hsel op hopF).choose = Z:=by simpa [Zof,dif_pos hopF] using hZeq
  have hsp:=(hsel op hopF).choose_spec; rw [heq] at hsp; exact hsp.2.2 v.1 v.2
 let uOf : (Fin N → Fin N → Fin N) → ({v // v ∈ Z} → Fin N):=fun op v =>
  if h : op ∈ F₁ then (hwit op h v).choose else ⟨0,hN⟩
 rw [mul_assoc]
 have hF1_eq : (F.filter fun op=>Zof op = Zof op₀)=F₁ :=
  Finset.filter_congr fun _ _=>by dsimp only [Zof]; rw [dif_pos hop₀]
 rw [hF1_eq]
 refine card_le_mul_of_key F₁ uOf (N ^ z₀) _
  ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
   (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hZ0.2.1])) fun op₁ _ => ?_
 set F₂ := F₁.filter fun op=>uOf op = uOf op₁
 have hzu : z₀ ≤ P.q - P.r₁ := by
  have:=_cc hZ0.1
  rwa [hZ0.2.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1] at this
 have hexp : (P.q - P.r₁ - z₀)*a + z₀ * (a - a/3)=(P.q - P.r₁)*a - z₀ * (a/3):=by
  have h1 : z₀ * (a - a/3)=z₀ * a - z₀ * (a/3):=Nat.mul_sub _ _ _
  have h2 : z₀ * (a/3) ≤ z₀ * a:=Nat.mul_le_mul_left z₀ (Nat.div_le_self a 3)
  have h3 : (P.q - P.r₁ - z₀)*a + z₀ * a=(P.q - P.r₁)*a:=by
   rw [← Nat.add_mul,Nat.sub_add_cancel hzu]
  omega
 rw [← hexp,pow_add,mul_assoc]
 refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ Z) ×ˢ A) encL (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_mf.mp (_mf.mp hop).1).1
   p.1 (_ss (_ss (_mp.mp hp).1))
   p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun op₂ hop₂ => ?_).trans
  (by rw [_cp,_cs hZ0.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hZ0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable (s:=F₂)]
 set F₃ := F₂.filter fun op => ∀ p ∈ ((B₁ \ R₁) \ Z) ×ˢ A,encL op p = encL op₂ p
 have hop₂1 : op₂ ∈ F₁ := (_mf.mp hop₂).1
 let Irem : Finset (Fin N × Fin N):=Z.attach.biUnion fun v =>
  (A.filter fun x=>op₂ (uOf op₂ v) x ∉ B₀).map
   ⟨fun x=>(v.1,x),fun _ _ h=>(Prod.mk.inj h).2⟩
 have hIrem_c : Irem.card ≤ z₀ * (a - a/3):=by
  refine Finset.card_biUnion_le.trans ?_
  calc
   ∑ v ∈ Z.attach,_ ≤ ∑ _v ∈ Z.attach,(a - a/3):=_su fun v _=>by
     rw [Finset.card_map]
     have hadd:=Finset.card_filter_add_card_filter_not (s:=A)
      (fun x=>op₂ (uOf op₂ v) x ∈ B₀)
     have hge : a/3≤(A.filter fun x=>op₂ (uOf op₂ v) x ∈ B₀).card:=by
      have:=(hwit op₂ hop₂1 v).choose_spec.2.2
      simpa [uOf,dif_pos hop₂1] using this
     rw [hcf.cards.2.2.2.2.2.2.2.2] at hadd; omega
   _ = z₀ * (a - a/3):=by rw [Finset.sum_const,smul_eq_mul,Finset.card_attach,hZ0.2.1]
 refine (card_le_pow_mul_of_restrict F₃ Irem encL (fun _=>PalL) pL (P.m₁ ^ (a^2))
  (fun op hop p hp=>by
   simp only [Irem,Finset.mem_biUnion,Finset.mem_map] at hp
   rcases hp with ⟨v,_,x,hx,rfl⟩
   exact hPalL_m op (_mf.mp (_mf.mp
    (_mf.mp hop).1).1).1 v.1 (_ms.mp (hZ0.1 v.2)).1 x
     (_mf.mp hx).1)
  (fun _ _=>hPalL_c) fun _ _ => ?_).trans
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [pL]; omega) hIrem_c))
 rw [Finset.filter_congr_decidable]
 refine card_blockII_trivial_le hcf
  (fun op h=>(_mf.mp (_mf.mp (_mf.mp
   (_mf.mp h).1).1).1).1)
  fun x hx y hy v hv z hz => ?_
 rcases _mf.mp hx with ⟨hx3,hxI⟩
 rcases _mf.mp hy with ⟨hy3,hyI⟩
 by_cases hvZ : v ∈ Z
 ·have hx1 : x ∈ F₁ := (_mf.mp (_mf.mp hx3).1).1
  have hy1 : y ∈ F₁ := (_mf.mp (_mf.mp hy3).1).1
  set u:=uOf op₂ ⟨v,hvZ⟩
  have hu_mem : u ∈ (B₁ \ R₁) \ Z:=by
   simpa [u,uOf,dif_pos hop₂1] using (hwit op₂ hop₂1 ⟨v,hvZ⟩).choose_spec.1
  have hux : x u z = op₂ u z:=eq_of_encL
   ((_mf.mp hx3).2 (u,z) (_mp.mpr ⟨hu_mem,hz⟩))
  have huy : y u z = op₂ u z:=eq_of_encL
   ((_mf.mp hy3).2 (u,z) (_mp.mpr ⟨hu_mem,hz⟩))
  by_cases hB : op₂ u z ∈ B₀
  ·have hxu : (hwit x hx1 ⟨v,hvZ⟩).choose = u:=by
    have h1:=(_mf.mp (_mf.mp hx3).1).2
    have h2:=(_mf.mp hop₂).2
    have:=congr_fun (h1.trans h2.symm) ⟨v,hvZ⟩
    simp only [uOf,dif_pos hx1] at this; exact this
   have hyu : (hwit y hy1 ⟨v,hvZ⟩).choose = u:=by
    have h1:=(_mf.mp (_mf.mp hy3).1).2
    have h2:=(_mf.mp hop₂).2
    have:=congr_fun (h1.trans h2.symm) ⟨v,hvZ⟩
    simp only [uOf,dif_pos hy1] at this; exact this
   have hxvu : x v u = v:=hxu ▸ (hwit x hx1 ⟨v,hvZ⟩).choose_spec.2.1
   have hyvu : y v u = v:=hyu ▸ (hwit y hy1 ⟨v,hvZ⟩).choose_spec.2.1
   have hxF:=(_mf.mp hx1).1; have hyF:=(_mf.mp hy1).1
   calc
    x v z = x (x v u) z:=by rw [hxvu]
    _ = y (y v u) z:=by
      rw [(hcf.mem x hxF).1,hux,(hcf.agree x hxF y hyF).1 v (_ms.mp hv).1 _ hB,← huy,← (hcf.mem y hyF).1]
    _ = y v z:=by rw [hyvu]
  ·have hp : (v,z) ∈ Irem:=Finset.mem_biUnion.mpr ⟨⟨v,hvZ⟩, Finset.mem_attach _ _,Finset.mem_map.mpr ⟨z,_mf.mpr ⟨hz,hB⟩, rfl⟩⟩
   exact eq_of_encL ((hxI _ hp).trans (hyI _ hp).symm)
 ·have hp : (v,z) ∈ ((B₁ \ R₁) \ Z) ×ˢ A :=
   _mp.mpr ⟨_ms.mpr ⟨hv,hvZ⟩, hz⟩
  exact eq_of_encL (((_mf.mp hx3).2 _ hp).trans
   ((_mf.mp hy3).2 _ hp).symm)
lemma fiber_el_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams}
  {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hel : ∀ op ∈ F,P.q≤14*(setEl op A).card ∧ ∀ u ∈ setB1d op A,(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth) :
  let a:=N - P.m₁ - P.q
  let k:=(P.q+13)/14
  let pL:=P.m₁ + P.r₁ + P.wL+1
  F.card≤2^N * N ^ k*(P.m₁ / Mth + P.r₁ + P.wL+1)^(k * a)*pL^((P.q - P.r₁ - k)*a)*P.m₁ ^ (a^2):=by
 classical
 intro a k pL
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 set B₁ := Aᶜ \ B₀
 have hsel : ∀ op ∈ F, ∃ E ⊆ B₁ \ R₁, E.card = k ∧ ∀ v ∈ E, ∃ u ∈ B₁, op u v = v∧(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth:=by
  intro op hop
  have hs:=hcf.mem op hop
  obtain ⟨E,hE,hEc⟩ := Finset.exists_subset_card_eq (show k≤(setEl op A).card by
   have:=(hel op hop).1; omega)
  refine ⟨E,hE.trans ((_fs _ _).trans (_ss.trans
   (_ss.trans fun u hu=>by
    rcases _ms.mp hu with ⟨h1,h2⟩
    exact _ms.mpr ⟨by simpa [remB1,hs.2.2.1,B₁] using h1,
     fun h=>h2 (_ul _ (hs.2.2.2.1.symm ▸ h))⟩))),hEc,fun v hv => ?_⟩
  rcases (_mf.mp (hE hv)).2 with ⟨u,hu,huv⟩
  exact ⟨u,by simpa [remB1,hs.2.2.1,B₁] using _ss (_ss hu),huv,(hel op hop).2 u hu⟩
 let Eof:=fun op=>if h : op ∈ F then (hsel op h).choose else ∅
 rw [mul_assoc (2^N),mul_assoc (2^N),mul_assoc (2^N)]
 refine card_le_mul_of_key F Eof (2^N) _
  ((card_image_subset_le F Finset.univ Eof fun _ _=>Finset.subset_univ _).trans (by simp))
  fun op₀ hop₀ => ?_
 set E:=(hsel op₀ hop₀).choose
 have hE0:=(hsel op₀ hop₀).choose_spec
 set F₁ := F.filter fun op=>Eof op = E
 have hwit : ∀ op ∈ F₁, ∀ v : {v // v ∈ E}, ∃ u ∈ B₁, op u v.1=v.1∧(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth:=by
  intro op hop v
  rcases _mf.mp hop with ⟨hopF,hEeq⟩
  have heq : (hsel op hopF).choose = E:=by simpa [Eof,dif_pos hopF] using hEeq
  exact (hsel op hopF).choose_spec.2.2 v.1 (heq.symm ▸ v.2)
 let uOf : (Fin N → Fin N → Fin N) → ({v // v ∈ E} → Fin N):=fun op v =>
  if h : op ∈ F₁ then (hwit op h v).choose else ⟨0,hN⟩
 rw [mul_assoc (N ^ k),mul_assoc (N ^ k)]
 have hF1_eq : (F.filter fun op=>Eof op = Eof op₀)=F₁ :=
  Finset.filter_congr fun _ _=>by dsimp only [Eof]; rw [dif_pos hop₀]
 rw [hF1_eq]
 refine card_le_mul_of_key F₁ uOf (N ^ k) _
  ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
   (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hE0.2.1])) fun op₁ hop₁ => ?_
 set F₂ := F₁.filter fun op=>uOf op = uOf op₁
 let PalE : Fin N × Fin N → Finset (Option (Fin N)):=fun p =>
  if hv : p.1 ∈ E then
   insert none (((B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b = b) ∪ R₁ ∪ WL).image some)
  else PalL
 have hPalE_c : ∀ p ∈ E ×ˢ A,(PalE p).card ≤ P.m₁ / Mth + P.r₁ + P.wL+1:=fun p hp=>by
  have hv:=(_mp.mp hp).1
  simp only [PalE,dif_pos hv]
  refine (Finset.card_insert_le _ _).trans ?_
  have c1:=_ci (f:=(some : Fin N → Option (Fin N)))
   (s:=(B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b = b) ∪ R₁ ∪ WL)
  have u1:=_cu ((B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b = b) ∪ R₁) WL
  have u2:=_cu (B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b = b) R₁
  have hfx : (B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hv⟩) b = b).card ≤ P.m₁ / Mth:=by
   simpa [uOf,dif_pos hop₁] using (hwit op₁ hop₁ ⟨p.1,hv⟩).choose_spec.2.2
  have hc:=hcf.cards; omega
 rw [mul_assoc]
 refine (card_le_pow_mul_of_restrict F₂ (E ×ˢ A) encL PalE _ _
  (fun op hop p hp=>by
   rcases _mf.mp hop with ⟨hop1,hu⟩
   have hopF:=(_mf.mp hop1).1
   rcases _mp.mp hp with ⟨hv,hx⟩
   simp only [PalE,dif_pos hv]
   have hm:=hPalL_m op hopF p.1 (_ms.mp (hE0.1 hv)).1 p.2 hx
   rcases Finset.mem_insert.mp hm with h | h
   ·rw [h]; exact Finset.mem_insert_self _ _
   ·rcases _mi.mp h with ⟨w,hw,heqw⟩
    refine Finset.mem_insert_of_mem (_mi.mpr ⟨w, ?_,heqw⟩)
    have hws : op p.1 p.2=w:=by
     dsimp [encL] at heqw; split_ifs at heqw; exact Option.some.inj heqw.symm
    simp only [_un] at hw ⊢
    rcases hw with (hB | hR) | hW
    ·left; left; refine _mf.mpr ⟨hB, ?_⟩
     set u:=uOf op₁ ⟨p.1,hv⟩
     have hueq : (hwit op hop1 ⟨p.1,hv⟩).choose = u:=by
      have:=congr_fun hu ⟨p.1,hv⟩; simp only [uOf,dif_pos hop1] at this; exact this
     have hsp:=(hwit op hop1 ⟨p.1,hv⟩).choose_spec
     rw [hueq] at hsp
     rw [← (hcf.agree op hopF op₁ (_mf.mp hop₁).1).1 u hsp.1 w hB,← hws,← (hcf.mem op hopF).1,hsp.2.1]
    ·exact Or.inl (Or.inr hR)
    ·exact Or.inr hW)
  hPalE_c fun op₂ _ => ?_).trans
  (by rw [_cp,hE0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable (s:=F₂)]
 set F₃ := F₂.filter fun op => ∀ p ∈ E ×ˢ A,encL op p = encL op₂ p
 refine (card_le_pow_mul_of_restrict F₃ (((B₁ \ R₁) \ E) ×ˢ A) encL (fun _=>PalL) pL
  (P.m₁ ^ (a^2))
  (fun op hop p hp=>hPalL_m op (_mf.mp (_mf.mp
   (_mf.mp hop).1).1).1
   p.1 (_ss (_ss (_mp.mp hp).1))
   p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun _ _ => ?_).trans
  (by rw [_cp,_cs hE0.1,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hE0.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable]
 refine card_blockII_trivial_le hcf
  (fun op h=>(_mf.mp (_mf.mp (_mf.mp
   (_mf.mp h).1).1).1).1)
  fun x hx y hy u hu z hz => ?_
 by_cases huE : u ∈ E
 ·have hp : (u,z) ∈ E ×ˢ A:=_mp.mpr ⟨huE,hz⟩
  exact eq_of_encL (((_mf.mp (_mf.mp hx).1).2 _ hp).trans
   ((_mf.mp (_mf.mp hy).1).2 _ hp).symm)
 ·have hp : (u,z) ∈ ((B₁ \ R₁) \ E) ×ˢ A :=
   _mp.mpr ⟨_ms.mpr ⟨hu,huE⟩, hz⟩
  exact eq_of_encL (((_mf.mp hx).2 _ hp).trans
   ((_mf.mp hy).2 _ hp).symm)
lemma fiber_sL_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (_hm1 : 1 ≤ P.m₁)
  {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hsL : ∀ op ∈ F,P.q≤14*(setSL op A).card ∧ ∀ u ∈ setB1d op A,(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth) :
  let a:=N - P.m₁ - P.q
  let s₀ := (P.q+13)/14
  let ts:=s₀ * a
  let pL:=P.m₁ + P.r₁ + P.wL+1
  F.card≤2^N * N ^ s₀ * pL^((P.q - P.r₁)*a)*(max 1 (P.m₁ / Mth))^ts * P.m₁ ^ (a^2 - ts):=by
 classical
 intro a s₀ ts pL
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 set B₁ := Aᶜ \ B₀
 have hsel : ∀ op ∈ F, ∃ Y ⊆ A,Y.card = s₀ ∧ ∀ y ∈ Y, ∃ u ∈ B₁, op u y = y∧(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth:=by
  intro op hop
  have hs:=hcf.mem op hop
  obtain ⟨Y,hY,hYc⟩ := Finset.exists_subset_card_eq (show s₀ ≤ (setSL op A).card by
   have:=(hsL op hop).1; omega)
  refine ⟨Y,hY.trans ((_fs _ _).trans _ss),hYc,fun y hy => ?_⟩
  rcases (_mf.mp (hY hy)).2 with ⟨u,hu,huy⟩
  exact ⟨u,by simpa [remB1,hs.2.2.1,B₁] using _ss (_ss hu),huy,(hsL op hop).2 u hu⟩
 let Yof:=fun op=>if h : op ∈ F then (hsel op h).choose else ∅
 rw [mul_assoc (2^N),mul_assoc (2^N),mul_assoc (2^N)]
 refine card_le_mul_of_key F Yof (2^N) _
  ((card_image_subset_le F Finset.univ Yof fun _ _=>Finset.subset_univ _).trans (by simp))
  fun op₀ hop₀ => ?_
 set Y:=(hsel op₀ hop₀).choose
 have hY0:=(hsel op₀ hop₀).choose_spec
 set F₁ := F.filter fun op=>Yof op = Y
 have hwit : ∀ op ∈ F₁, ∀ y : {y // y ∈ Y}, ∃ u ∈ B₁, op u y.1=y.1∧(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth:=by
  intro op hop y
  rcases _mf.mp hop with ⟨hopF,hYeq⟩
  have heq : (hsel op hopF).choose = Y:=by simpa [Yof,dif_pos hopF] using hYeq
  exact (hsel op hopF).choose_spec.2.2 y.1 (heq.symm ▸ y.2)
 let uOf : (Fin N → Fin N → Fin N) → ({y // y ∈ Y} → Fin N):=fun op y =>
  if h : op ∈ F₁ then (hwit op h y).choose else ⟨0,hN⟩
 rw [mul_assoc (N ^ s₀),mul_assoc (N ^ s₀)]
 have hF1_eq : (F.filter fun op=>Yof op = Yof op₀)=F₁ :=
  Finset.filter_congr fun _ _=>by dsimp only [Yof]; rw [dif_pos hop₀]
 rw [hF1_eq]
 refine card_le_mul_of_key F₁ uOf (N ^ s₀) _
  ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
   (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hY0.2.1])) fun op₁ hop₁ => ?_
 set F₂ := F₁.filter fun op=>uOf op = uOf op₁
 rw [mul_assoc]
 refine (card_le_pow_mul_of_restrict F₂ ((B₁ \ R₁) ×ˢ A) encL (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_mf.mp (_mf.mp hop).1).1
   p.1 (_ss (_mp.mp hp).1) p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun _ _ => ?_).trans
  (by rw [_cp,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 set qS:=max 1 (P.m₁ / Mth)
 let Pal : Fin N × Fin N → Finset (Fin N):=fun p =>
  if hy : p.1 ∈ Y then B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hy⟩) b = b else B₀
 let Bf : Fin N × Fin N → ℕ:=fun p=>if p.1 ∈ Y then qS else P.m₁
 rw [Finset.filter_congr_decidable (s:=F₂)]
 refine (card_le_prod_of_palette _ (A ×ˢ A) (fun (op : Fin N → Fin N →
  Fin N) p=>op p.1 p.2) Pal Bf
  (fun x hx y hy hag => ?_) (fun op hop p hp => ?_) (fun p _ => ?_)).trans ?_
 ·have hxF:=(_mf.mp (_mf.mp (_mf.mp hx).1).1).1
  have hyF:=(_mf.mp (_mf.mp (_mf.mp hy).1).1).1
  have hAA : ∀ u ∈ A, ∀ v ∈ A,x u v = y u v:=fun u hu v hv =>
   hag (u,v) (_mp.mpr ⟨hu,hv⟩)
  refine hcf.uniq x hxF y hyF (fun u hu z hz=>eq_of_encL
   (((_mf.mp hx).2 (u,z) (_mp.mpr ⟨hu,hz⟩)).trans
    ((_mf.mp hy).2 (u,z) (_mp.mpr ⟨hu,hz⟩)).symm))
   (fun p hp => ?_) hAA
  have hfr:=(hcf.mem x hxF).2.2.2.2.2.2.2.2.2
  rcases _un.mp hp with h | h <;> rcases _mp.mp h with ⟨h1,h2⟩
  ·refine hAA p.1 (Finset.union_subset hfr.1 (fun u hu => ?_) h1) p.2 h2
   rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr.2.2.2.2.2.1 i).2.1
  ·refine hAA p.1 h1 p.2 (Finset.union_subset (fun u hu => ?_) hfr.2.2.1 h2)
   rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr.2.2.2.2.1 i).1
 ·rcases _mf.mp (_mf.mp hop).1 with ⟨hop1,hu⟩
  have hopF:=(_mf.mp hop1).1
  rcases _mp.mp hp with ⟨hy,hz⟩
  have hB : op p.1 p.2 ∈ B₀ := (hcf.mem op hopF).2.2.1 ▸ _mi.mpr
   ⟨(p.1,p.2),_mp.mpr ⟨hy,hz⟩, rfl⟩
  dsimp [Pal]; split_ifs with hyY
  ·refine _mf.mpr ⟨hB, ?_⟩
   set u:=uOf op₁ ⟨p.1,hyY⟩
   have hueq : (hwit op hop1 ⟨p.1,hyY⟩).choose = u:=by
    have:=congr_fun hu ⟨p.1,hyY⟩; simp only [uOf,dif_pos hop1] at this; exact this
   have hsp:=(hwit op hop1 ⟨p.1,hyY⟩).choose_spec; rw [hueq] at hsp
   rw [← (hcf.agree op hopF op₁ (_mf.mp hop₁).1).1 u hsp.1 _ hB,← (hcf.mem op hopF).1,hsp.2.1]
  ·exact hB
 ·dsimp [Pal,Bf]; split_ifs with hyY
  ·have hfx : (B₀.filter fun b=>op₁ (uOf op₁ ⟨p.1,hyY⟩) b = b).card ≤ P.m₁ / Mth:=by
    simpa [uOf,dif_pos hop₁] using (hwit op₁ hop₁ ⟨p.1,hyY⟩).choose_spec.2.2
   exact hfx.trans (le_max_right _ _)
  ·exact hcf.cards.1.le
 ·have hsplit : A ×ˢ A=(Y ×ˢ A) ∪ ((A \ Y) ×ˢ A):=by
   ext ⟨u,v⟩; simp only [_mp,_un,_ms]
   exact ⟨fun ⟨hu,hv⟩ => by by_cases h : u ∈ Y <;> tauto,
    fun h=>by rcases h with ⟨hu,hv⟩ | ⟨⟨hu,_⟩, hv⟩; exacts [⟨hY0.1 hu,hv⟩, ⟨hu,hv⟩]⟩
  have hdisj : Disjoint (Y ×ˢ A) ((A \ Y) ×ˢ A):=_dj.mpr fun p h1 h2 =>
   (_ms.mp (_mp.mp h2).1).2 (_mp.mp h1).1
  rw [hsplit,Finset.prod_union hdisj]
  have p1 : ∏ p ∈ Y ×ˢ A,Bf p = qS ^ ts:=by
   calc
    ∏ p ∈ Y ×ˢ A,Bf p = ∏ _p ∈ Y ×ˢ A,qS :=
      Finset.prod_congr rfl fun p hp=>if_pos (_mp.mp hp).1
    _ = qS ^ ts:=by rw [Finset.prod_const,_cp,hY0.2.1,hcf.cards.2.2.2.2.2.2.2.2]
  have p2 : ∏ p ∈ (A \ Y) ×ˢ A,Bf p = P.m₁ ^ (a^2 - ts):=by
   calc
    ∏ p ∈ (A \ Y) ×ˢ A,Bf p = ∏ _p ∈ (A \ Y) ×ˢ A,P.m₁ :=
      Finset.prod_congr rfl fun p hp =>
       if_neg (_ms.mp (_mp.mp hp).1).2
    _ = P.m₁ ^ (a^2 - ts):=by
      rw [Finset.prod_const,_cp,_cs hY0.1,hY0.2.1,hcf.cards.2.2.2.2.2.2.2.2,Nat.sub_mul,sq]
  rw [p1,p2]
lemma fiber_ustar_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (_hm1 : 1 ≤ P.m₁)
  (ha3 : 3 ≤ N - P.m₁ - P.q) {F : Finset (Fin N → Fin N → Fin N)}
  {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
  (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
  (hust : ∀ op ∈ F, ∃ u ∈ setB1d op A,P.m₁ / Mth<(B₀.filter fun b=>op u b = b).card) :
  let a:=N - P.m₁ - P.q
  let bd:=2*P.d+1
  let tu:=(a/3 - bd)*(a - bd)
  let pL:=P.m₁ + P.r₁ + P.wL+1
  F.card ≤ N * pL^((P.q - P.r₁)*a)*(P.m₁ - P.m₁ / Mth)^tu * P.m₁ ^ (a^2 - tu):=by
 classical
 intro a bd tu pL
 let PalL : Finset (Option (Fin N)):=insert none ((B₀ ∪ R₁ ∪ WL).image some)
 obtain ⟨hPalL_c,hPalL_m⟩ := encL_mem_pal hcf
 set B₁ := Aᶜ \ B₀
 let uOf : (Fin N → Fin N → Fin N) → Fin N:=fun op =>
  if h : op ∈ F then (hust op h).choose else ⟨0,hN⟩
 rw [show N * pL^((P.q - P.r₁)*a)*(P.m₁ - P.m₁ / Mth)^tu * P.m₁ ^ (a^2 - tu) =
  N*(pL^((P.q - P.r₁)*a)*((P.m₁ - P.m₁ / Mth)^tu * P.m₁ ^ (a^2 - tu))) by ring]
 refine card_le_mul_of_key F uOf N _
  ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans (by simp))
  fun op₀ hop₀ => ?_
 set us:=(hust op₀ hop₀).choose
 have hus0:=(hust op₀ hop₀).choose_spec
 have hus_nr : us ∈ B₁ \ R₁ := by
  have hs:=hcf.mem op₀ hop₀
  rcases _ms.mp (_ss hus0.1) with ⟨h1,h2⟩
  exact _ms.mpr ⟨by simpa [remB1,hs.2.2.1,B₁] using h1,
   fun h=>h2 (_ul _ (hs.2.2.2.1.symm ▸ h))⟩
 set F₁ := F.filter fun op=>uOf op = us
 have hF1_eq : (F.filter fun op=>uOf op = uOf op₀)=F₁ :=
  Finset.filter_congr fun _ _=>by dsimp only [uOf]; rw [dif_pos hop₀]
 rw [hF1_eq]
 refine (card_le_pow_mul_of_restrict F₁ ((B₁ \ R₁) ×ˢ A) encL (fun _=>PalL) pL _
  (fun op hop p hp=>hPalL_m op (_mf.mp hop).1
   p.1 (_ss (_mp.mp hp).1) p.2 (_mp.mp hp).2)
  (fun _ _=>hPalL_c) fun op₁ hop₁ => ?_).trans
  (by rw [_cp,_cs hcf.subs.1,hcf.cards.2.1,hcf.cards.2.2.1,hcf.cards.2.2.2.2.2.2.2.2])
 rw [Finset.filter_congr_decidable (s:=F₁)]
 set F₂ := F₁.filter fun op => ∀ p ∈ (B₁ \ R₁) ×ˢ A,encL op p = encL op₁ p
 let Bdr:=frameBdr A fr
 have hfr₀ := (hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
 have hBdr_sub : Bdr ⊆ A ×ˢ A :=
  Finset.union_subset
   (Finset.product_subset_product_left (Finset.union_subset hfr₀.1 fun u hu=>by
    rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr₀.2.2.2.2.2.1 i).2.1))
   (Finset.product_subset_product_right (Finset.union_subset (fun u hu=>by
    rcases _mi.mp hu with ⟨i,_,rfl⟩; exact (hfr₀.2.2.2.2.1 i).1) hfr₀.2.2.1))
 let Ys:=(A.filter fun y=>op₁ us y ∈ B₀) \ frameBdrR fr
 have hYs_c : a/3 - bd ≤ Ys.card:=by
  have hop₁F:=(_mf.mp hop₁).1
  have hus1 : us ∈ setB1d op₁ A:=by
   have heq : (hust op₁ hop₁F).choose = us:=by
    simpa [uOf,dif_pos hop₁F] using (_mf.mp hop₁).2
   exact heq ▸ (hust op₁ hop₁F).choose_spec.1
  have hge:=card_toB0_ge (hcf.cards.2.2.2.2.2.2.2.2.symm ▸ ha3) hus1
  rw [hcf.cards.2.2.2.2.2.2.2.2,(hcf.mem op₁ hop₁F).2.2.1] at hge
  have hs:=Finset.le_card_sdiff (frameBdrR fr) (A.filter fun y=>op₁ us y ∈ B₀)
  have hbd:=card_frameBdrR_le hfr₀
  dsimp only [Ys]; omega
 let IU:=Ys ×ˢ (A \ frameBdrC fr)
 have htu_le : tu ≤ IU.card:=by
  rw [_cp]
  have h2 : a - bd≤(A \ frameBdrC fr).card:=by
   have hs:=Finset.le_card_sdiff (frameBdrC fr) A
   have hbd:=card_frameBdrC_le hfr₀
   rw [hcf.cards.2.2.2.2.2.2.2.2] at hs; omega
  exact Nat.mul_le_mul hYs_c h2
 let Irest:=((A ×ˢ A) \ Bdr) \ IU
 have hsum_eq : Bdr.card + IU.card + Irest.card = a^2:=by
  have hIU_sub : IU ⊆ (A ×ˢ A) \ Bdr:=fun p hp=>by
   rcases _mp.mp hp with ⟨h1,h2⟩
   refine _ms.mpr ⟨_mp.mpr
    ⟨(_mf.mp (_ss h1)).1,_ss h2⟩, fun hb => ?_⟩
   rcases _un.mp hb with h | h
   ·exact (_ms.mp h1).2 (_mp.mp h).1
   ·exact (_ms.mp h2).2 (_mp.mp h).2
  have h1:=Finset.card_sdiff_add_card_eq_card hIU_sub
  have h2:=Finset.card_sdiff_add_card_eq_card hBdr_sub
  rw [_cp (s:=A) (t:=A),hcf.cards.2.2.2.2.2.2.2.2,← sq] at h2
  have h1' : Irest.card + IU.card=((A ×ˢ A) \ Bdr).card:=h1
  have h2' : ((A ×ˢ A) \ Bdr).card + Bdr.card = a^2:=h2
  omega
 refine (card_le_pow_mul_of_restrict F₂ Bdr (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
  ((P.m₁ - P.m₁ / Mth)^IU.card * P.m₁ ^ Irest.card)
  (fun op hop p hp=>by
   rcases _mp.mp (hBdr_sub hp) with ⟨hx,hy⟩
   exact (hcf.mem op (_mf.mp (_mf.mp hop).1).1).2.2.1 ▸
    _mi.mpr ⟨(p.1,p.2),_mp.mpr ⟨hx,hy⟩, rfl⟩)
  (fun _ _=>hcf.cards.1.le) fun op₂ hop₂ => ?_).trans ?_
 ·have hop₂F:=(_mf.mp (_mf.mp hop₂).1).1
  let Fib : Fin N × Fin N → Finset (Fin N):=fun p =>
   B₀.filter fun b=>op₂ us b = op₂ (op₁ us p.1) p.2
  let Pal : Fin N × Fin N → Finset (Fin N):=fun p=>if p ∈ IU then Fib p else B₀
  let Bf : Fin N × Fin N → ℕ:=fun p=>if p ∈ IU then P.m₁ - P.m₁ / Mth else P.m₁
  rw [Finset.filter_congr_decidable (s:=F₂)]
  refine (card_le_prod_of_palette _ (IU ∪ Irest)
   (fun (op : Fin N → Fin N → Fin N) p=>op p.1 p.2) Pal Bf
   (fun x hx y hy hag => ?_) (fun op hop p hp => ?_) (fun p _ => ?_)).trans ?_
  ·rcases _mf.mp hx with ⟨hx2,hxBd⟩
   rcases _mf.mp hy with ⟨hy2,hyBd⟩
   have hxF:=(_mf.mp (_mf.mp hx2).1).1
   have hyF:=(_mf.mp (_mf.mp hy2).1).1
   have hbdr_eq : ∀ p ∈ Bdr,x p.1 p.2=y p.1 p.2:=fun p hp =>
    (hxBd p hp).trans (hyBd p hp).symm
   refine hcf.uniq x hxF y hyF (fun u hu z hz=>eq_of_encL
    (((_mf.mp hx2).2 (u,z) (_mp.mpr ⟨hu,hz⟩)).trans
     ((_mf.mp hy2).2 (u,z) (_mp.mpr ⟨hu,hz⟩)).symm))
    hbdr_eq fun u hu v hv => ?_
   by_cases hbd : (u,v) ∈ Bdr
   ·exact hbdr_eq (u,v) hbd
   ·by_cases hiu : (u,v) ∈ IU
    ·exact hag (u,v) (_ul _ hiu)
    ·exact hag (u,v) (_ur _ (_ms.mpr
      ⟨_ms.mpr ⟨_mp.mpr ⟨hu,hv⟩, hbd⟩, hiu⟩))
  ·rcases _mf.mp hop with ⟨hop2,hopBd⟩
   have hopF:=(_mf.mp (_mf.mp hop2).1).1
   have hso:=hcf.mem op hopF; have hs2:=hcf.mem op₂ hop₂F
   dsimp [Pal]; split_ifs with hiu
   ·rcases _mp.mp hiu with ⟨hy,hz⟩
    have hyA : p.1 ∈ A:=(_mf.mp (_ss hy)).1
    have hzA : p.2 ∈ A:=_ss hz
    have hB : op p.1 p.2 ∈ B₀ := hso.2.2.1 ▸ _mi.mpr
     ⟨(p.1,p.2),_mp.mpr ⟨hyA,hzA⟩, rfl⟩
    have husyB : op₁ us p.1 ∈ B₀ := (_mf.mp (_ss hy)).2
    have husy_eq : op us p.1=op₁ us p.1:=eq_of_encL
     ((_mf.mp hop2).2 (us,p.1) (_mp.mpr ⟨hus_nr,hyA⟩))
    obtain ⟨_,hBA0,_,_⟩ := ab0_eq_and_cell hso.1 hs2.1 hso.2.2.1 hs2.2.2.1
     hso.2.2.2.2.2.2.2.2.2 hs2.2.2.2.2.2.2.2.2.2
     (hcf.agree op hopF op₂ hop₂F).2.2.2.2 hopBd
    refine _mf.mpr ⟨hB, ?_⟩
    rw [← (hcf.agree op hopF op₂ hop₂F).1 us (_ms.mp hus_nr).1 _ hB,← hso.1,husy_eq,hBA0 _ husyB p.2 hzA]
   ·rcases _un.mp hp with h | h
    ·exact absurd h hiu
    ·rcases _mp.mp (_ss (_ss h)) with ⟨hx,hy⟩
     exact hso.2.2.1 ▸ _mi.mpr ⟨(p.1,p.2),_mp.mpr ⟨hx,hy⟩, rfl⟩
  ·dsimp [Pal,Bf]; split_ifs with hiu
   ·let Fix:=B₀.filter fun b=>op₂ us b = b
    have hfx : P.m₁ / Mth+1 ≤ Fix.card:=by
     have heq : ∀ b ∈ B₀, op₂ us b = op₀ us b :=
      (hcf.agree op₂ hop₂F op₀ hop₀).1 us (_ms.mp hus_nr).1
     have : Fix = B₀.filter fun b=>op₀ us b = b:=Finset.filter_congr fun b hb=>by
      rw [heq b hb]
     rw [this]; exact hus0.2
    have hfib:=card_fiber_le_of_fix B₀ Fix (op₂ us) (op₂ (op₁ us p.1) p.2)
     (_fs _ _) (fun b hb=>(_mf.mp hb).2)
    rw [hcf.cards.1] at hfib; dsimp [Fib]; omega
   ·exact hcf.cards.1.le
  ·have hdisj : Disjoint IU Irest:=_dj.mpr fun p h1 h2 =>
    (_ms.mp h2).2 h1
   rw [Finset.prod_union hdisj]
   have p1 : ∏ p ∈ IU,Bf p=(P.m₁ - P.m₁ / Mth)^IU.card:=by
    calc
     ∏ p ∈ IU,Bf p = ∏ _p ∈ IU,(P.m₁ - P.m₁ / Mth) :=
       Finset.prod_congr rfl fun p hp=>if_pos hp
     _ = _:=Finset.prod_const _
   have p2 : ∏ p ∈ Irest,Bf p = P.m₁ ^ Irest.card:=by
    calc
     ∏ p ∈ Irest,Bf p = ∏ _p ∈ Irest,P.m₁ :=
       Finset.prod_congr rfl fun p hp=>if_neg (_ms.mp hp).2
     _ = _:=Finset.prod_const _
   rw [p1,p2]
 ·set d₁ := IU.card - tu
  have hiu : IU.card = tu + d₁ := by omega
  rw [hiu,pow_add]
  calc
   P.m₁ ^ Bdr.card*((P.m₁ - P.m₁ / Mth)^tu*(P.m₁ - P.m₁ / Mth)^d₁ * P.m₁ ^ Irest.card)
    = (P.m₁ - P.m₁ / Mth)^tu*((P.m₁ - P.m₁ / Mth)^d₁ * (P.m₁ ^ Bdr.card * P.m₁ ^ Irest.card)):=by ring
   _≤(P.m₁ - P.m₁ / Mth)^tu*(P.m₁ ^ d₁ * (P.m₁ ^ Bdr.card * P.m₁ ^ Irest.card)) :=
     Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) d₁))
   _=(P.m₁ - P.m₁ / Mth)^tu * P.m₁ ^ (d₁ + Bdr.card + Irest.card):=by
     simp only [pow_add,mul_assoc]
   _=(P.m₁ - P.m₁ / Mth)^tu * P.m₁ ^ (a^2 - tu):=by
     congr 2; omega
noncomputable def maxIndepSet {N : ℕ} (op : Fin N → Fin N → Fin N) : Finset (Fin N) :=
 letI:=Classical.decPred fun A : Finset (Fin N) =>
  IsMulIndep op A ∧ A.card = maxIndepCard op
 if h : ∃ A : Finset (Fin N),IsMulIndep op A ∧ A.card = maxIndepCard op then h.choose else ∅
lemma maxIndepSet_spec {N : ℕ} (op : Fin N → Fin N → Fin N) :
  IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).card = maxIndepCard op:=by
 have hex:=exists_maxIndep op
 dsimp only [maxIndepSet]; rw [dif_pos hex]; exact hex.choose_spec
lemma maxIndepSet_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) :
  maxIndepSet (flipOp op)=maxIndepSet op:=by
 have hpred : (fun A : Finset (Fin N) =>
   IsMulIndep (flipOp op) A ∧ A.card = maxIndepCard (flipOp op)) =
  (fun A : Finset (Fin N)=>IsMulIndep op A ∧ A.card = maxIndepCard op):=by
  funext A; exact propext (by rw [isMulIndep_flipOp,maxIndepCard_flipOp])
 dsimp only [maxIndepSet]
 congr!
private lemma log_add_le {m x : ℝ} (hm : 0 < m) (hmx : 0 < m + x) :
  log (m + x) ≤ log m + x / m:=by
 have h1:=Real.log_le_sub_one_of_pos (div_pos hmx hm)
 rw [_ld hmx.ne' hm.ne', add_div,div_self hm.ne'] at h1
 linarith
private lemma small_m1_inflation {N m₁ q x L : ℝ}
  (hN : 0 < N) (hm1 : 1 ≤ m₁) (hq0 : 0 ≤ q) (hq : q ≤ N/(Dε:ℝ)) (hx0 : 0 ≤ x)
  (hL : 100 ≤ L) (hc' : 10 ≤ N/(m₁ * L)) :
  q * log (1+(x+2)/m₁) ≤
   3*(N/(Dε:ℝ))*log (N/(m₁ * L))+1/20*x * L:=by
 set c' := N/(m₁ * L)
 have hD : (1000 : ℝ)≤(Dε:ℝ):=thousand_le_Dε
 have hlogc : (2:ℝ) ≤ log c' :=
  (le_trans (by norm_num) log_ten_gt.le).trans (_le (by norm_num) hc')
 rcases le_or_gt x m₁ with hxm | hxm
 ·have h1 : 1+(x+2)/m₁ ≤ 4:=by
   rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; linarith
  have h2 : log (1+(x+2)/m₁)≤2 :=
   (_le (by positivity) h1).trans (by
    rw [show (4:ℝ)=2*2 by norm_num,_lm (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9])
  have h3 : q * log (1+(x+2)/m₁)≤2*(N/(Dε:ℝ)) :=
   (_ll h2 hq0).trans (by linarith)
  nlinarith [show 0 ≤ N/(Dε:ℝ) by positivity,show 0 ≤ x * L by positivity]
 ·have h1 : 1+(x+2)/m₁ ≤ 4*x / m₁ := by
   have : 1=m₁ / m₁ := (div_self (by linarith)).symm
   rw [this,← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hm1p : 0 < m₁ := by linarith
  have hLp : 0 < L:=by linarith
  have hxp : 0 < x:=by linarith
  have hDp : (0:ℝ)<(Dε:ℝ):=by linarith
  rcases eq_or_lt_of_le hq0 with rfl | hqp
  ·rw [zero_mul]; positivity
  ·rcases le_or_gt (x * L) (20*q) with hxl | hxl
   ·have h2 : 4*x / m₁ ≤ c' := by
     dsimp [c']
     rw [div_le_div_iff₀ (by linarith) (by positivity)]
     have hqD : q*(Dε:ℝ) ≤ N:=(le_div_iff₀ hDp).mp hq
     have : 80*q ≤ N:=by nlinarith
     nlinarith
    have h3 : log (1+(x+2)/m₁) ≤ log c' :=
     _le (by positivity) (h1.trans h2)
    have h4 : q * log (1+(x+2)/m₁)≤(N/(Dε:ℝ))*log c' :=
     (_ll h3 hqp.le).trans
      (_lr hq (by linarith))
    nlinarith [show 0 ≤ N/(Dε:ℝ) by positivity,show 0 ≤ x * L by positivity]
   ·have hdecomp : 4*x / m₁ = (80*q/(m₁ * L))*(x * L/(20*q)):=by
     field_simp; ring
    have h80 : 80*q/(m₁ * L) ≤ c' := by
     dsimp [c']; refine div_le_div_of_nonneg_right ?_ (by positivity)
     have:=(le_div_iff₀ hDp).mp hq; nlinarith
    have hlog1 : log (1+(x+2)/m₁) ≤ log c' + x * L/(20*q):=by
     refine (_le (by positivity) h1).trans ?_
     rw [hdecomp,_lm (by positivity) (by positivity)]
     have ha : log (80*q/(m₁ * L)) ≤ log c' :=
      _le (by positivity) h80
     have hb : log (x * L/(20*q)) ≤ x * L/(20*q):=by
      linarith [Real.log_le_sub_one_of_pos (show 0 < x * L/(20*q) by positivity)]
     linarith
    have hmul:=_ll hlog1 hqp.le
    have hqcancel : q*(x * L/(20*q))=x * L/20:=by field_simp
    rw [mul_add,hqcancel] at hmul
    have hmul2 : q * log c' ≤ (N/(Dε:ℝ))*log c' :=
     _lr hq (by linarith)
    nlinarith [show 0 ≤ N/(Dε:ℝ) by positivity]
private lemma card_verySmall_m1_le {N : ℕ} (hN : 100 ≤ N)
  (hL : 10000 ≤ log (N:ℝ))
  (hF0 : (N:ℝ)^2*(log (N:ℝ) - log (2*log (N:ℝ)) - 2) ≤
   log (F0 N : ℝ))
  (P : SmallParams) (hm1 : 1 ≤ P.m₁)
  (hm1_sm : (P.m₁ : ℝ)<(N:ℝ)/log (N:ℝ)^2)
  (hm_sm : Dε * (P.m₁ + P.q) ≤ N)
  (S : Finset (Fin N → Fin N → Fin N))
  (hS : ∀ op ∈ S,IsMulIndep op (maxIndepSet op) ∧ paramsOf op (maxIndepSet op)=P) :
  (S.card : ℝ)≤(F0 N : ℝ):=by
 classical
 by_cases hne : S.card=0
 ·rw [hne,Nat.cast_zero]; exact _nc (α := ℝ) _
 set L:=log (N:ℝ)
 set a:=N - P.m₁ - P.q
 have hnat : S.card≤2^(2*N)*(P.m₁ ^ (a^2)*N^(N^2 - a^2)):=by
  refine card_le_mul_of_key S (fun op=>(maxIndepSet op,coreB0 op (maxIndepSet op)))
   (2^(2*N)) _
   ((_cc (t:=Finset.univ) (fun _ _=>_mu _)).trans
    (by simp [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,two_mul,pow_add]))
   fun op₀ hop₀ => ?_
  set A:=maxIndepSet op₀; set B₀ := coreB0 op₀ A
  obtain ⟨hi₀, hp₀⟩ := hS op₀ hop₀
  have hAc : A.card = a:=by
   have hcp:=card_partition_smallM hi₀; cases hp₀
   change A.card+(coreB0 op₀ A).card+(remB1 op₀ A).card = N at hcp
   change A.card = N - (coreB0 op₀ A).card - (remB1 op₀ A).card; omega
  have hBc : B₀.card = P.m₁ := by cases hp₀; rfl
  set S₁ := S.filter fun op=>(maxIndepSet op,coreB0 op (maxIndepSet op))=(A,B₀)
  refine (card_le_pow_mul_of_restrict S₁ (A ×ˢ A) (fun op p=>op p.1 p.2) (fun _=>B₀) P.m₁
   (N^(N^2 - a^2))
   (fun op hop p hp=>by
    have hk:=(_mf.mp hop).2; simp only [Prod.mk.injEq] at hk
    rw [← hk.2,hk.1]; exact Finset.mem_image_of_mem _ hp)
   (fun _ _=>hBc.le) fun op₁ _ => ?_).trans (by rw [_cp,hAc,← sq])
  rw [Finset.filter_congr_decidable (s:=S₁)]
  let Irest:=(Finset.univ : Finset (Fin N × Fin N)) \ (A ×ˢ A)
  refine (card_le_prod_of_palette _ Irest (fun (op : Fin N → Fin N →
   Fin N) p=>op p.1 p.2) (fun _=>Finset.univ)
   (fun _=>N) (fun x hx y hy hag => ?_) (fun _ _ _ _=>_mu _)
   (fun _ _=>by simp)).trans ?_
  ·funext u v
   by_cases h : u ∈ A ∧ v ∈ A
   ·have hp : (u,v) ∈ A ×ˢ A:=_mp.mpr h
    rcases _mf.mp hx with ⟨_,hxf⟩
    rcases _mf.mp hy with ⟨_,hyf⟩
    exact (hxf (u,v) hp).trans (hyf (u,v) hp).symm
   ·refine hag (u,v) (_ms.mpr ⟨_mu _,
     fun hp=>h (_mp.mp hp)⟩)
  ·rw [Finset.prod_const,_cs (Finset.subset_univ _),Finset.card_univ,Fintype.card_prod,Fintype.card_fin,_cp,hAc,sq,sq]
 have hpos : (0:ℝ)<(S.card : ℝ):=_np.mpr (Nat.pos_of_ne_zero hne)
 have hF0p : (0:ℝ)<(F0 N : ℝ):=_np.mpr (F0_pos (by omega))
 rw [← Real.log_le_log_iff hpos hF0p]
 refine (_le hpos (Nat.cast_le.mpr hnat)).trans ?_
 have ha_le : a ≤ N:=by omega
 push_cast
 rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub (Nat.pow_le_pow_left ha_le 2)]
 push_cast
 have hlogm : log (P.m₁ : ℝ) ≤ L - 2*log L:=by
  refine (_le (by positivity) hm1_sm.le).trans ?_
  rw [_ld (by positivity) (by positivity),Real.log_pow]; push_cast; rfl
 have hD : (1000 : ℝ)≤(Dε:ℝ):=thousand_le_Dε
 have ha_ge : 99/100*(N:ℝ)≤(a:ℝ):=by
  have h1 : (Dε:ℝ)*((P.m₁ : ℝ)+(P.q : ℝ))≤(N:ℝ):=by exact_mod_cast hm_sm
  have h2 : (a:ℝ)=(N:ℝ) - ((P.m₁ : ℝ)+(P.q : ℝ)):=by
   have : P.m₁ + P.q ≤ N:=by nlinarith [Dε_pos']
   rw [show a = N - (P.m₁ + P.q) by omega,Nat.cast_sub this]; push_cast; rfl
  have h3 : (P.m₁ : ℝ)+(P.q : ℝ)≤(N:ℝ)/1000:=by nlinarith
  linarith
 have hdiff_a : (N:ℝ)^2 - (a:ℝ)^2≤2*(N:ℝ)^2/1000:=by
  have h1 : (Dε:ℝ)*((P.m₁ : ℝ)+(P.q : ℝ))≤(N:ℝ):=by exact_mod_cast hm_sm
  have h2 : (N:ℝ) - (a:ℝ)≤(N:ℝ)/1000:=by
   have : P.m₁ + P.q ≤ N:=by nlinarith [Dε_pos']
   have ha' : (a:ℝ)=(N:ℝ) - ((P.m₁ : ℝ)+(P.q : ℝ)):=by
    rw [show a = N - (P.m₁ + P.q) by omega,Nat.cast_sub this]; push_cast; rfl
   nlinarith
  have ha_n : (a:ℝ)≤(N:ℝ):=Nat.cast_le.mpr ha_le
  nlinarith
 have hlog2L : log (2*L)=log 2+log L :=
  _lm (by norm_num) (by linarith)
 have hlogL : (8:ℝ) ≤ log L:=by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he:=Real.exp_one_lt_d9
  have h2 : exp 2<8:=by
   rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]; nlinarith [_ep (1:ℝ)]
  have h8 : exp 8=(exp 2)^(4:ℕ):=by
   rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  exact le_trans (pow_le_pow_left₀ (_ep 2).le h2.le 4) (by linarith)
 have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have h2N : 2*(N:ℝ)*log 2≤1/10*(N:ℝ)^2:=by
  have : (100 : ℝ)≤(N:ℝ):=by exact_mod_cast hN
  nlinarith [_lp (by norm_num : (1:ℝ)<2)]
 have ha2_m : (a:ℝ)^2*log (P.m₁ : ℝ) ≤
   (N:ℝ)^2*L - (a:ℝ)^2*(2*log L) - ((N:ℝ)^2 - (a:ℝ)^2)*L:=by
  have:=_ll hlogm (sq_nonneg (a:ℝ)); linarith
 have ha2_ge : 9/10*(N:ℝ)^2≤(a:ℝ)^2:=by
  have h0:=pow_le_pow_left₀ (by positivity) ha_ge 2
  have h1 : (99/100*(N:ℝ))^2=9801/10000*(N:ℝ)^2:=by ring
  linarith [sq_nonneg (N:ℝ)]
 have h2L : 9/5*((N:ℝ)^2*log L)≤(a:ℝ)^2*(2*log L):=by
  have:=_lr ha2_ge (show (0:ℝ)≤2*log L by linarith)
  linarith
 have hrl : 8*(N:ℝ)^2≤(N:ℝ)^2*log L:=by
  have:=_ll hlogL (sq_nonneg (N:ℝ)); linarith
 have hF0' : (N:ℝ)^2*L - (N:ℝ)^2*log 2 - (N:ℝ)^2*log L -
   2*(N:ℝ)^2 ≤ log (F0 N : ℝ):=by rw [hlog2L] at hF0; linarith
 have hN2_log2 : (N:ℝ)^2*log 2≤(N:ℝ)^2:=by
  have:=_ll hlog2.le (sq_nonneg (N:ℝ)); linarith
 linarith [sq_nonneg (N:ℝ)]
def IsBaseTuple (N:ℕ) (P : SmallParams) : Prop :=
 let L:=log (N:ℝ)
 (P.m₁ : ℝ)<9/20*(N:ℝ)/L ∨
 11/20*(N:ℝ)/L<(P.m₁ : ℝ) ∨
 (P.q : ℝ) ≤ L/10 ∨
 P.q≤168*P.g ∨
 P.m₁ < 2*Mth * P.g ∨
 P.q≤56*P.d
private lemma log_LHS_base_le {N : ℕ} (P : SmallParams)
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hm1 : 1 ≤ P.m₁) (hd_lt : P.d < P.m₁) (hr1_q : P.r₁ ≤ P.q) (hc1_q : P.c₁ ≤ P.q)
  (hm1_N : P.m₁ < N) (ha1 : 1 ≤ N - P.m₁ - P.q)
  (hwl_a : P.wL + P.w₂ ≤ N - P.m₁ - P.q) (hwr_a : P.wR ≤ N - P.m₁ - P.q)
  (ha_eq : ((N - P.m₁ - P.q : ℕ) : ℝ)=(N:ℝ) - (P.m₁ : ℝ) - (P.q : ℝ)) :
  let L:=log (N:ℝ)
  let a:=N - P.m₁ - P.q
  let kp:=(P.r₂p+4)/5
  let fL:=max ((P.wL+2)/3) P.w₂
  let fR:=(P.wR+2)/3
  let bd:=2*P.d+1
  let kept:=(a - bd - fL)*(a - bd - fR)
  let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  log (((commonMul N P*(2^(3*N)*N^(2*(kp + fL + fR))*(P.m₁ + P.r₁ + P.wL+1)^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept)) : ℕ) : ℝ)) ≤
   phi N P.m₁ + 13*(N:ℝ)+(2*(P.g : ℝ)+6*(P.d : ℝ)+18)*L +
   2*(P.q : ℝ)*(P.m₁ : ℝ)*L+2*(P.q : ℝ)*((P.r₁ : ℝ)+(P.c₁ : ℝ))*L +
   2*(P.m₁ : ℝ)*(2*(P.d : ℝ)+1)*L +
   (P.q : ℝ)^2*log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)) +
   (P.q : ℝ)*(a:ℝ)*log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ)) +
   (P.q : ℝ)*(a:ℝ)*log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) -
   ((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ) -
   ((min (a^2) omitA : ℕ) : ℝ)*log (P.m₁ : ℝ) -
   (kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
 intro L a kp fL fR bd kept omitA
 set LHS : ℝ:=((commonMul N P*(2^(3*N)*N^(2*(kp + fL + fR))*(P.m₁ + P.r₁ + P.wL+1)^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept)) : ℕ) : ℝ)
 have hmd_pos : 1 ≤ P.m₁ - P.d:=Nat.sub_pos_of_lt hd_lt
 have hsub_pos : (0:ℝ)<((P.m₁ - P.d : ℕ) : ℝ):=_np.mpr hmd_pos
 have hm1_pos : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
 have _:=hsub_pos; have _:=hm1_pos
 dsimp [LHS,commonMul]
 push_cast
 repeat rw [_lm (by positivity) (by positivity)]
 simp only [Real.log_pow]
 have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hsplit_log : ∀ x : ℝ,0 ≤ x →
   log ((P.m₁ : ℝ)+x)=log (P.m₁ : ℝ)+log (1+x/(P.m₁ : ℝ)):=by
  intro x hx
  have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
  rw [show (P.m₁ : ℝ)+x=(P.m₁ : ℝ)*(1+x/(P.m₁ : ℝ)) by field_simp,_lm hm1p.ne' (by positivity)]
 have hl1:=hsplit_log ((P.g : ℝ)+2) (by positivity)
 have hl2:=hsplit_log ((P.c₁ : ℝ)+(P.wR : ℝ)+1) (by positivity)
 have hl3:=hsplit_log ((P.r₁ : ℝ)+(P.wL : ℝ)+1) (by positivity)
 have hmd_log : log (((P.m₁ - P.d : ℕ) : ℝ)) ≤
   log (P.m₁ : ℝ) - (P.d : ℝ)/(P.m₁ : ℝ):=by
  have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
  have hsub : ((P.m₁ - P.d : ℕ) : ℝ)=(P.m₁ : ℝ) - (P.d : ℝ):=Nat.cast_sub hd_lt.le
  have hmdp : (0:ℝ)<((P.m₁ - P.d : ℕ) : ℝ):=_np.mpr hmd_pos
  have h1:=Real.log_le_sub_one_of_pos (div_pos hmdp hm1p)
  rw [_ld hmdp.ne' hm1p.ne'] at h1
  have h2 : ((P.m₁ - P.d : ℕ) : ℝ)/(P.m₁ : ℝ)=1 - (P.d : ℝ)/(P.m₁ : ℝ):=by
   rw [hsub,sub_div,div_self hm1p.ne']
  linarith only [h1,h2]
 have hkept_mul : (kept : ℝ)*log (((P.m₁ - P.d : ℕ) : ℝ)) ≤
   (kept : ℝ)*log (P.m₁ : ℝ) - (kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
  have:=_ll hmd_log (_nc (α := ℝ) kept)
  rw [mul_sub,← mul_div_assoc] at this; exact this
 have ha_sum : (kept : ℝ)+((a^2 - omitA - kept : ℕ) : ℝ) =
   (a:ℝ)^2 - ((min (a^2) omitA : ℕ) : ℝ):=by
  rcases le_or_gt kept (a^2 - omitA) with hk | hk
  ·rw [Nat.cast_sub hk]
   rcases le_or_gt omitA (a^2) with ho | ho
   ·rw [min_eq_right ho,Nat.cast_sub ho,Nat.cast_pow]; ring
   ·have : a^2 - omitA=0:=by omega
    rw [min_eq_left ho.le,this,Nat.cast_zero,Nat.cast_pow]; ring
  ·exfalso
   have h1 : omitA + kept ≤ a^2:=by
    have hfLa : fL ≤ a:=by dsimp only [fL,a] at *; omega
    have hfRa : fR ≤ a:=by dsimp only [fR,a] at *; omega
    have p1 : fL - bd+(a - bd - fL) ≤ a - bd:=by omega
    have p2 : a - bd - fR+(fR - bd) ≤ a - bd:=by omega
    have p3 : a - bd ≤ a:=Nat.sub_le a bd
    calc
     omitA + kept
      = (fL - bd+(a - bd - fL))*(a - bd - fR)+(a - bd)*(fR - bd):=by
       dsimp only [omitA,kept]; ring
     _≤(a - bd)*(a - bd - fR)+(a - bd)*(fR - bd) :=
       Nat.add_le_add_right (Nat.mul_le_mul_right _ p1) _
     _=(a - bd)*(a - bd - fR+(fR - bd)):=(Nat.mul_add _ _ _).symm
     _≤(a - bd)*(a - bd):=Nat.mul_le_mul_left _ p2
     _ ≤ a^2:=by rw [sq]; exact Nat.mul_le_mul p3 p3
   omega
 have hq_exp : ((P.q - P.r₁ - kp : ℕ) : ℝ) =
   (P.q : ℝ) - (P.r₁ : ℝ) - ((min (P.q - P.r₁) kp : ℕ) : ℝ):=by
  rcases le_or_gt kp (P.q - P.r₁) with hk | hk
  ·rw [min_eq_right hk,Nat.cast_sub hk,Nat.cast_sub hr1_q]
  ·rw [min_eq_left hk.le,show P.q - P.r₁ - kp=0 by omega,Nat.cast_zero,Nat.cast_sub hr1_q]; ring
 have hphi_eq : phi N P.m₁ = ((a:ℝ)^2+2*(P.q : ℝ)*(a:ℝ)+(P.q : ℝ)^2)*log (P.m₁ : ℝ):=by
  dsimp [phi]; rw [Nat.cast_sub hm1_N.le,ha_eq]; ring
 have hg_sum : 2*((P.r₁ : ℝ)+(P.c₁ : ℝ))+2*((kp : ℝ)+(fL : ℝ)+(fR : ℝ)) ≤
   2*(P.g : ℝ)+12:=by
  have h1 : kp ≤ P.r₂p+1:=by omega
  have h2 : fL ≤ P.wL + P.w₂ + 1:=by dsimp [fL]; omega
  have h3 : fR ≤ P.wR+1:=by omega
  have : P.r₁ + P.c₁ + kp + fL + fR ≤ P.g+6:=by dsimp [SmallParams.g]; omega
  have hr : (P.r₁ : ℝ)+(P.c₁ : ℝ)+(kp : ℝ)+(fL : ℝ)+(fR : ℝ)≤(P.g : ℝ)+6:=by
   exact_mod_cast this
  linarith
 have hqc_le : ((P.q - P.c₁ : ℕ) : ℝ)≤(P.q : ℝ):=by exact_mod_cast Nat.sub_le P.q P.c₁
 have hqr_le : ((P.q - P.r₁ - kp : ℕ) : ℝ)≤(P.q : ℝ):=by exact_mod_cast (by omega)
 have hnn2 : 0 ≤ log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ)) :=
  _ln (by linarith [show (0:ℝ)≤((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ) by positivity])
 have hnn3 : 0 ≤ log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) :=
  _ln (by linarith [show (0:ℝ)≤((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ) by positivity])
 have hi2 : ((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)*log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ)) ≤
   (P.q : ℝ)*(a:ℝ)*log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ)) :=
  _lr (_lr hqc_le (_nc (α :=
   ℝ) a)) hnn2
 have hi3 : ((P.q - P.r₁ - kp : ℕ) : ℝ)*(a:ℝ)*log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) ≤
   (P.q : ℝ)*(a:ℝ)*log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) :=
  _lr (_lr hqr_le (_nc (α :=
   ℝ) a)) hnn3
 have hl1' : log ((P.m₁ : ℝ)+(P.g : ℝ)+2) =
   log (P.m₁ : ℝ)+log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)):=by
  rw [add_assoc]; exact hl1
 have hl2' : log ((P.m₁ : ℝ)+(P.c₁ : ℝ)+(P.wR : ℝ)+1) =
   log (P.m₁ : ℝ)+log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ)):=by
  rw [show (P.m₁ : ℝ)+(P.c₁ : ℝ)+(P.wR : ℝ)+1 =
   (P.m₁ : ℝ)+((P.c₁ : ℝ)+(P.wR : ℝ)+1) by ring]; exact hl2
 have hl3' : log ((P.m₁ : ℝ)+(P.r₁ : ℝ)+(P.wL : ℝ)+1) =
   log (P.m₁ : ℝ)+log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)):=by
  rw [show (P.m₁ : ℝ)+(P.r₁ : ℝ)+(P.wL : ℝ)+1 =
   (P.m₁ : ℝ)+((P.r₁ : ℝ)+(P.wL : ℝ)+1) by ring]; exact hl3
 push_cast
 rw [hl1', hl2', hl3']
 have hqc_eq : ((P.q - P.c₁ : ℕ) : ℝ)=(P.q : ℝ) - (P.c₁ : ℝ):=Nat.cast_sub hc1_q
 have hN_log2 : 10*(N:ℝ)*log 2+3*(N:ℝ)*log 2≤13*(N:ℝ):=by
  have:=_ll hlog2.le hNpos.le; linarith
 have hgL : (2*((P.r₁ : ℝ)+(P.c₁ : ℝ))+2*((kp : ℝ)+(fL : ℝ)+(fR : ℝ)))*L ≤
   (2*(P.g : ℝ)+12)*L:=_lr hg_sum hLpos.le
 have hlogm_coll : (P.q : ℝ)^2*log (P.m₁ : ℝ)+((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)*log (P.m₁ : ℝ)+((P.q - P.r₁ - kp : ℕ) : ℝ)*(a:ℝ)*log (P.m₁ : ℝ)+((kept : ℝ)+((a^2 - omitA - kept : ℕ) : ℝ))*log (P.m₁ : ℝ) =
   phi N P.m₁ - ((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ) -
   ((min (a^2) omitA : ℕ) : ℝ)*log (P.m₁ : ℝ):=by
  rw [hqc_eq,hq_exp,ha_sum,hphi_eq]; ring
 have ha_def : ((N - P.m₁ - P.q : ℕ) : ℝ)=(a:ℝ):=rfl
 rw [ha_def]
 have hs:=add_le_add (add_le_add (add_le_add hN_log2 hgL) (add_le_add hi2 hi3)) hkept_mul
 have hs2:=add_le_add_right hs
  ((P.q : ℝ)^2*log (P.m₁ : ℝ)+((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)*log (P.m₁ : ℝ)+((P.q - P.r₁ - kp : ℕ) : ℝ)*(a:ℝ)*log (P.m₁ : ℝ)+((kept : ℝ)+((a^2 - omitA - kept : ℕ) : ℝ))*log (P.m₁ : ℝ) -
   (kept : ℝ)*log (P.m₁ : ℝ) +
   (6*((P.d : ℝ)+1)+2*(P.q : ℝ)*(P.m₁ : ℝ)+2*(P.q : ℝ)*((P.r₁ : ℝ)+(P.c₁ : ℝ))+2*(P.m₁ : ℝ)*(2*(P.d : ℝ)+1))*L +
   (P.q : ℝ)^2*log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)))
 have hLdef : log (N:ℝ)=L:=rfl
 simp only [hLdef] at hs hs2 hlogm_coll ⊢
 have hk_cast : ((a - bd - fL : ℕ) : ℝ)*((a - bd - fR : ℕ) : ℝ)=(kept : ℝ):=by
  dsimp only [kept]; push_cast; rfl
 refine (le_of_eq (by rw [← hk_cast]; ring)).trans (hs2.trans ?_)
 rw [hlogm_coll,← hk_cast]; push_cast; exact le_of_eq (by ring)
private lemma log_base_save_gd_le {N : ℕ} (P : SmallParams)
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hN10k : (10000 : ℝ)≤(N:ℝ))
  (hD : (1000 : ℝ)≤(Dε:ℝ))
  (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hr2p_qr : P.r₂p ≤ P.q - P.r₁)
  (hwl_a : P.wL + P.w₂ ≤ N - P.m₁ - P.q) (hwr_a : P.wR ≤ N - P.m₁ - P.q)
  (ha_ge : 99/100*(N:ℝ)≤((N - P.m₁ - P.q : ℕ) : ℝ))
  (ha_le : ((N - P.m₁ - P.q : ℕ) : ℝ)≤(N:ℝ))
  (hlogm_ge : 9/10*log (N:ℝ) ≤ log (P.m₁ : ℝ))
  (hlogm_le : log (P.m₁ : ℝ) ≤ log (N:ℝ)) :
  let L:=log (N:ℝ)
  let a:=N - P.m₁ - P.q
  let kp:=(P.r₂p+4)/5
  let fL:=max ((P.wL+2)/3) P.w₂
  let fR:=(P.wR+2)/3
  let bd:=2*P.d+1
  let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  ((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ)+((min (a^2) omitA : ℕ) : ℝ)*log (P.m₁ : ℝ) ≥
   (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L:=by
 intro L a kp fL fR bd omitA
 have hlogm_nn : 0 ≤ log (P.m₁ : ℝ):=by linarith only [hlogm_ge,hLpos]
 have ha1 : 1 ≤ a:=Nat.one_le_cast.mp (show (1:ℝ)≤(a:ℝ) by linarith only [ha_ge,hN10k])
 have _:=hr2p_qr
 have hkp_5 : (P.r₂p : ℝ)/5≤((min (P.q - P.r₁) kp : ℕ) : ℝ):=by
  have h0 : P.r₂p≤5*min (P.q - P.r₁) kp:=by dsimp [kp]; omega
  have hr : (P.r₂p : ℝ)≤5*((min (P.q - P.r₁) kp : ℕ) : ℝ):=by exact_mod_cast h0
  linarith only [hr]
 have hfL_4 : ((P.wL : ℝ)+(P.w₂ : ℝ))/4≤(fL : ℝ):=by
  have h0 : P.wL + P.w₂ ≤ 4*fL:=by dsimp [fL]; omega
  have hr : (P.wL : ℝ)+(P.w₂ : ℝ)≤4*(fL : ℝ):=by exact_mod_cast h0
  linarith only [hr]
 have hfR_3 : (P.wR : ℝ)/3≤(fR : ℝ):=by
  have h0 : P.wR≤3*fR:=by dsimp [fR]; omega
  have hr : (P.wR : ℝ)≤3*(fR : ℝ):=by exact_mod_cast h0
  linarith only [hr]
 have homit_le : omitA ≤ a^2:=by
  have h1 : (fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)≤(a - bd)*(a - bd):=by
   have hfLa : fL ≤ a:=by dsimp [fL]; omega
   have hfb : fL - bd ≤ a - bd:=by omega
   calc
    (fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
     ≤ (a - bd)*(a - bd - fR)+(a - bd)*(fR - bd) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hfb) _
    _=(a - bd)*((a - bd - fR)+(fR - bd)):=(Nat.mul_add _ _ _).symm
    _≤(a - bd)*(a - bd):=Nat.mul_le_mul_left _ (by omega)
  exact h1.trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
 rw [min_eq_right homit_le]
 have hbd_le : (bd : ℝ)≤(N:ℝ)/400:=by
  have hd_r : (P.d : ℝ)≤(P.m₁ : ℝ):=Nat.cast_le.mpr hd_lt.le
  have h1 : (N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
  have hbd_r : (bd : ℝ)=2*(P.d : ℝ)+1:=by simp [bd]
  linarith only [hd_r,hm1_D,h1,hN10k,hbd_r]
 have habd : 98/100*(N:ℝ)≤((a - bd : ℕ) : ℝ):=by
  rw [Nat.cast_sub (Nat.cast_le.mp (show (bd : ℝ)≤(a:ℝ) by
   linarith only [hbd_le,ha_ge,hNpos]))]
  linarith only [hbd_le,ha_ge]
 have hfL_ge : (fL : ℝ) - (bd : ℝ)≤((fL - bd : ℕ) : ℝ):=by
  rcases le_or_gt bd fL with h | h
  ·rw [Nat.cast_sub h]
  ·rw [show fL - bd=0 by omega,Nat.cast_zero]
   linarith only [show (fL : ℝ)<(bd : ℝ) from Nat.cast_lt.mpr h]
 have hfR_ge : (fR : ℝ) - (bd : ℝ)≤((fR - bd : ℕ) : ℝ):=by
  rcases le_or_gt bd fR with h | h
  ·rw [Nat.cast_sub h]
  ·rw [show fR - bd=0 by omega,Nat.cast_zero]
   linarith only [show (fR : ℝ)<(bd : ℝ) from Nat.cast_lt.mpr h]
 have homit2 : (19/100*((P.wL : ℝ)+(P.w₂ : ℝ)+(P.wR : ℝ)) - 2*(bd : ℝ))*(N:ℝ) ≤
   (omitA : ℝ):=by
  dsimp only [omitA]; push_cast
  have p2 : 98/100*(N:ℝ)*((fR : ℝ) - (bd : ℝ)) ≤
    ((a - bd : ℕ) : ℝ)*((fR - bd : ℕ) : ℝ) :=
   (_ll hfR_ge (by positivity)).trans
    (_lr habd (_nc (α := ℝ) _))
  rcases le_or_gt (fR : ℝ) (20/100*(N:ℝ)) with hlo | hhi
  ·have hac : 78/100*(N:ℝ)≤((a - bd - fR : ℕ) : ℝ):=by
    rw [Nat.cast_sub (Nat.cast_le.mp (show (fR : ℝ)≤((a - bd : ℕ) : ℝ) by
     linarith only [hlo,habd,hNpos]))]
    linarith only [hlo,habd]
   have p1 : ((fL : ℝ) - (bd : ℝ))*(78/100*(N:ℝ)) ≤
     ((fL - bd : ℕ) : ℝ)*((a - bd - fR : ℕ) : ℝ) :=
    (_lr hfL_ge (by positivity)).trans
     (_ll hac (_nc (α := ℝ) _))
   have m1:=_lr hfL_4 hNpos.le
   have m2:=_lr hfR_3 hNpos.le
   nlinarith only [p1,p2,m1,m2,hNpos,_nc (α := ℝ) P.wL,_nc (α := ℝ) P.w₂, _nc (α := ℝ) P.wR,_nc (α := ℝ) bd]
  ·have p1_nn : (0:ℝ)≤((fL - bd : ℕ) : ℝ)*((a - bd - fR : ℕ) : ℝ):=by positivity
   have hwl_N : (P.wL : ℝ)+(P.w₂ : ℝ)≤(N:ℝ) :=
    (show (P.wL : ℝ)+(P.w₂ : ℝ)≤(a:ℝ) by exact_mod_cast hwl_a).trans ha_le
   have hwr_N : (P.wR : ℝ)≤(N:ℝ):=(Nat.cast_le.mpr hwr_a).trans ha_le
   rcases le_or_gt (fR : ℝ) (40/100*(N:ℝ)) with hmid | hbig
   ·have hac : 58/100*(N:ℝ)≤((a - bd - fR : ℕ) : ℝ):=by
     rw [Nat.cast_sub (Nat.cast_le.mp (show (fR : ℝ)≤((a - bd : ℕ) : ℝ) by
      linarith only [hmid,habd,hNpos]))]
     linarith only [hmid,habd]
    have p1 : ((fL : ℝ) - (bd : ℝ))*(58/100*(N:ℝ)) ≤
      ((fL - bd : ℕ) : ℝ)*((a - bd - fR : ℕ) : ℝ) :=
     (_lr hfL_ge (by positivity)).trans
      (_ll hac (_nc (α := ℝ) _))
    have m1:=_lr hfL_4 hNpos.le
    have m2:=_lr hfR_3 hNpos.le
    have m3:=_lr hhi.le hNpos.le
    have m4:=_lr hwl_N hNpos.le
    nlinarith only [p1,p2,m1,m2,m3,m4,hNpos,_nc (α := ℝ) P.wL,_nc (α := ℝ) P.w₂, _nc (α := ℝ) P.wR,_nc (α := ℝ) bd]
   ·have m3:=_lr hbig.le hNpos.le
    have m4:=_lr hwl_N hNpos.le
    have m5:=_lr hwr_N hNpos.le
    nlinarith only [p1_nn,p2,m3,m4,m5,hNpos,_nc (α := ℝ) bd]
 have htot_coeff : 19/100*(P.g : ℝ)*(N:ℝ) - 2*(bd : ℝ)*(N:ℝ) ≤
   ((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)+(omitA : ℝ):=by
  have hg_eq : (P.g : ℝ)=(P.r₁ : ℝ)+(P.c₁ : ℝ)+(P.r₂p : ℝ)+(P.wL : ℝ)+(P.w₂ : ℝ)+(P.wR : ℝ):=by simp [SmallParams.g]; ring
  have h1 : (19/100)*((P.r₁ : ℝ)+(P.c₁ : ℝ)+(P.r₂p : ℝ))*(N:ℝ) ≤
    ((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ):=by
   have hm:=mul_le_mul
    (show (P.r₁ : ℝ)+(P.c₁ : ℝ)+(P.r₂p : ℝ)/5 ≤
     (P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ) by linarith only [hkp_5])
    ha_ge (by positivity) (by positivity)
   linarith only [hm,mul_nonneg (_nc (α := ℝ) P.r₁) hNpos.le,mul_nonneg (_nc (α := ℝ) P.c₁) hNpos.le,mul_nonneg (_nc (α := ℝ) P.r₂p) hNpos.le]
  linarith only [homit2,h1,show (P.g : ℝ)*(N:ℝ) =
   ((P.r₁ : ℝ)+(P.c₁ : ℝ)+(P.r₂p : ℝ))*(N:ℝ) +
   ((P.wL : ℝ)+(P.w₂ : ℝ)+(P.wR : ℝ))*(N:ℝ) by rw [hg_eq]; ring]
 have hm1' := _lr htot_coeff hlogm_nn
 have hp1 : 19/100*(P.g : ℝ)*(N:ℝ)*(9/10*L) ≤
   19/100*(P.g : ℝ)*(N:ℝ)*log (P.m₁ : ℝ) :=
  _ll hlogm_ge (by positivity)
 have hp2 : 2*(bd : ℝ)*(N:ℝ)*log (P.m₁ : ℝ)≤2*(bd : ℝ)*(N:ℝ)*L :=
  _ll hlogm_le (by positivity)
 have hbd_eq : 2*(bd : ℝ)=4*(P.d : ℝ)+2:=by simp [bd]; ring
 have hgNL : 0≤(P.g : ℝ)*(N:ℝ)*L:=by positivity
 linarith only [hm1', hp1,hp2,hgNL,
  show 2*(bd : ℝ)*(N:ℝ)*L=(4*(P.d : ℝ)+2)*(N:ℝ)*L by rw [hbd_eq],
  show (19/100*(P.g : ℝ)*(N:ℝ) - 2*(bd : ℝ)*(N:ℝ))*log (P.m₁ : ℝ) =
   19/100*(P.g : ℝ)*(N:ℝ)*log (P.m₁ : ℝ) -
   2*(bd : ℝ)*(N:ℝ)*log (P.m₁ : ℝ) by ring,
  show (((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)+(omitA : ℝ))*log (P.m₁ : ℝ) =
   ((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ)+(omitA : ℝ)*log (P.m₁ : ℝ) by ring]
private lemma log_base_caseC56_le {N kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (hL_100k : 100000 ≤ log (N:ℝ))
  (h10kL_N : 10000*log (N:ℝ)^2≤(N:ℝ))
  (h10kL1 : 10000*log (N:ℝ)≤(N:ℝ))
  (hN100k : (100000 : ℝ)≤(N:ℝ))
  (hD : (1000 : ℝ)≤(Dε:ℝ)) (hDpos : (0:ℝ)<(Dε:ℝ))
  (hm1p : (0:ℝ)<(P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hm_lt5 : (P.m₁ : ℝ)<5*(N:ℝ)/log (N:ℝ))
  (hm_pk : (P.m₁ : ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (hm_pk_lo : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁ : ℝ))
  (hphi_le : phi N P.m₁ ≤ log (F0 N : ℝ))
  (h5md : 5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)≤25*(P.d : ℝ)*(N:ℝ))
  (h60q : 60*(P.q : ℝ)*log (N:ℝ)≤1/100*(P.q : ℝ)*(N:ℝ))
  (h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)≤11/10*(P.q : ℝ)*(N:ℝ))
  (hsave1_nn : 0 ≤ Sav1)
  (hsave : Sav1 ≥ (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*log (N:ℝ))
  (hkept_or_g : 4/5*(N:ℝ)^2≤(kept : ℝ) ∨ (N:ℝ)/25≤(P.g : ℝ))
  (hmaster : log LHS ≤ phi N P.m₁ + 1/100*(N:ℝ)*log (N:ℝ)+60*(P.q : ℝ)*log (N:ℝ)+2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)+5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)+1/5000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)))
  (hc56 : P.m₁ < 2*Mth * P.g ∨ P.q≤56*P.d) :
  log LHS≤(N:ℝ)/5*log (N:ℝ)+log (F0 N : ℝ):=by
 set L:=log (N:ℝ)
 set Sav:=Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)
 rcases hc56 with hg_m | hd_q
 ·have hM : (0:ℝ)<(Mth:ℝ):=_np.mpr Mth_pos
  have hg_lb : 9/40*(N:ℝ)/((Mth:ℝ)*L)≤(P.g : ℝ):=by
   have h1 : (P.m₁ : ℝ)≤2*(Mth:ℝ)*(P.g : ℝ):=by exact_mod_cast hg_m.le
   rw [div_le_iff₀ (by positivity)]
   have h0:=(div_le_iff₀ hLpos).mp hm_pk_lo; nlinarith only [h0,h1,hLpos]
  have hgNL : 9/40*(N:ℝ)^2/(Mth:ℝ)≤(P.g : ℝ)*(N:ℝ)*L:=by
   have h0:=(div_le_iff₀ (show 0<(Mth:ℝ)*L by positivity)).mp hg_lb
   rw [div_le_iff₀ hM]; nlinarith only [h0,hNpos]
  have hcost_q : 111/100*(P.q : ℝ)*(N:ℝ)≤3/2000*(N:ℝ)^2/(Mth:ℝ):=by
   have h1:=_ll
    (_lr hq_D hNpos.le) (by norm_num : (0:ℝ)≤111/100)
   have h2 : 111/100*((N:ℝ)^2/(Dε:ℝ))≤3/2000*((N:ℝ)^2/(Mth:ℝ)):=by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hDpos hM]
    nlinarith only [eight_hundred_mul_Mth_le_Dε, sq_nonneg (N:ℝ)]
   linarith only [h1,h2,
    show 111/100*((P.q : ℝ)*(N:ℝ))=111/100*(P.q : ℝ)*(N:ℝ) by ring,
    show 111/100*((N:ℝ)/(Dε:ℝ)*(N:ℝ)) =
     111/100*((N:ℝ)^2/(Dε:ℝ)) by ring,
    show 3/2000*((N:ℝ)^2/(Mth:ℝ))=3/2000*(N:ℝ)^2/(Mth:ℝ) by ring]
  have hpeak_sav : 3/2000*(N:ℝ)^2/(Mth:ℝ) ≤
    Sav - 5*(P.m₁ : ℝ)*(P.d : ℝ)*L - 1/5000*(P.g : ℝ)*(N:ℝ)*L +
    1/10*(N:ℝ)*L:=by
   rcases hkept_or_g with hkp | hgb
   ·rcases le_or_gt (40*(P.d : ℝ)) (P.g : ℝ) with hdg | hdg
    ·have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
       -(1/20)*(P.g : ℝ):=by linarith only [hdg]
     have hm:=_lr h1 (mul_nonneg hNpos.le hLpos.le)
     have h80 : (80 : ℝ)≤(P.g : ℝ):=by
      refine le_trans ?_ hg_lb
      rw [le_div_iff₀ (by positivity)]
      have t : 400*(Mth:ℝ) ≤ L:=by linarith only [hL,hM]
      have m:=_ll t hLpos.le
      linarith only [m,h10kL_N,show L*(400*(Mth:ℝ))=400*((Mth:ℝ)*L) by ring,
       show L * L = L^2 by ring]
     have h2NL : 2*(N:ℝ)*L≤1/40*(P.g : ℝ)*(N:ℝ)*L:=by
      nlinarith only [h80,mul_nonneg hNpos.le hLpos.le]
     have hkd : 4/25*(P.d : ℝ)*(N:ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
      rw [le_div_iff₀ hm1p]
      have t1 : (P.m₁ : ℝ)*L≤5*(N:ℝ):=(lt_div_iff₀ hLpos).mp hm_lt5 |>.le
      have t2:=_ll t1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
      have t3:=_lr hkp (_nc (α := ℝ) P.d)
      nlinarith only [t2,t3]
     have hd0 : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
      nlinarith only [h5md,hkd,hL_100k,mul_nonneg (_nc (α := ℝ) P.d) hNpos.le]
     dsimp only [Sav]
     linarith only [hsave,hm,h2NL,hd0,hgNL,mul_nonneg hNpos.le hLpos.le,
      show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
      show 9/40*(N:ℝ)^2/(Mth:ℝ)=9/40*((N:ℝ)^2/(Mth:ℝ)) by ring,
      show 3/2000*(N:ℝ)^2/(Mth:ℝ)=3/2000*((N:ℝ)^2/(Mth:ℝ)) by ring,
      show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
       1/5000*(P.g : ℝ)*(N:ℝ)*L -
       ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
      show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) =
       -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
    ·have hkd : 3/5*(P.d : ℝ)*(N:ℝ)*L ≤
       1/2*(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
      rw [le_div_iff₀ hm1p]
      have t1 : (P.m₁ : ℝ)*L≤11/20*(N:ℝ):=(le_div_iff₀ hLpos).mp hm_pk
      have t2:=_ll t1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
      have t3:=_lr hkp (_nc (α := ℝ) P.d)
      nlinarith only [t2,t3]
     have hmd_sm : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤1/100*(P.d : ℝ)*(N:ℝ)*L:=by
      nlinarith only [h5md,hL_100k,mul_nonneg (_nc (α := ℝ) P.d) hNpos.le]
     have h1 : 3/1000*((N:ℝ)^2/(Mth:ℝ)) ≤
       (3/5 - 1/5000*40)*(P.d : ℝ)*(N:ℝ)*L:=by
      have t : (P.g : ℝ)/40≤(P.d : ℝ):=by linarith only [hdg]
      have m:=_lr t (mul_nonneg hNpos.le hLpos.le)
      linarith only [m,hgNL,show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
       show 9/40*(N:ℝ)^2/(Mth:ℝ)=9/40*((N:ℝ)^2/(Mth:ℝ)) by ring,
       show (P.g : ℝ)/40*((N:ℝ)*L)=1/40*((P.g : ℝ)*(N:ℝ)*L) by ring,
       show (P.d : ℝ)*((N:ℝ)*L)=(P.d : ℝ)*(N:ℝ)*L by ring]
     have hgc : 1/5000*(P.g : ℝ)*(N:ℝ)*L ≤
       1/5000*40*(P.d : ℝ)*(N:ℝ)*L:=by
      nlinarith only [hdg,mul_nonneg hNpos.le hLpos.le]
     dsimp only [Sav]
     linarith only [hsave1_nn,hkd,hmd_sm,h1,hgc,mul_nonneg hNpos.le hLpos.le,
      show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
      show 3/2000*(N:ℝ)^2/(Mth:ℝ)=3/2000*((N:ℝ)^2/(Mth:ℝ)) by ring,
      show (0:ℝ)≤(P.d : ℝ)*(N:ℝ)*L by positivity,
      show 1/2*(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) =
       1/2*((kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)) by ring]
   ·have hd1 : (P.d : ℝ)≤(N:ℝ)/1000:=(Nat.cast_le.mpr hd_lt.le).trans
     (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
    have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
      -(1/20)*(P.g : ℝ):=by linarith only [hd1,hgb]
    have hm:=_lr h1 (mul_nonneg hNpos.le hLpos.le)
    have h3 : 25*(P.d : ℝ)*(N:ℝ)+2*(N:ℝ)*L ≤
      1/40*(P.g : ℝ)*(N:ℝ)*L:=by
     have h0 : 25*(P.d : ℝ)+2*L≤1/40*(P.g : ℝ)*L:=by
      have m1:=_lr hgb hLpos.le
      have m2:=_ll hL_100k hNpos.le
      linarith only [hd1,m1,m2,hN100k,h10kL1,hLpos]
     nlinarith only [_lr h0 hNpos.le]
    dsimp only [Sav]
    linarith only [hsave,hm,h5md,h3,hgNL,mul_nonneg hNpos.le hLpos.le,
     show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
     show (0:ℝ)≤(N:ℝ)^2/(Mth:ℝ) by positivity,
     show 9/40*(N:ℝ)^2/(Mth:ℝ)=9/40*((N:ℝ)^2/(Mth:ℝ)) by ring,
     show 3/2000*(N:ℝ)^2/(Mth:ℝ)=3/2000*((N:ℝ)^2/(Mth:ℝ)) by ring,
     show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
      1/5000*(P.g : ℝ)*(N:ℝ)*L -
      ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
     show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) = -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
  linarith only [hmaster,hphi_le,h60q,h2qm,hcost_q,hpeak_sav,mul_nonneg hNpos.le hLpos.le]
 ·have hqd : (P.q : ℝ)≤56*(P.d : ℝ):=by exact_mod_cast hd_q
  rcases hkept_or_g with hkp | hgb
  ·have hkd : 6/5*(P.d : ℝ)*(N:ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
    rw [le_div_iff₀ hm1p]
    have h1 : (P.m₁ : ℝ)*L≤11/20*(N:ℝ):=(le_div_iff₀ hLpos).mp hm_pk
    have h2:=_ll h1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
    have h3:=_lr hkp (_nc (α := ℝ) P.d)
    nlinarith only [h2,h3]
   have hqc : 111/100*(P.q : ℝ)*(N:ℝ)≤3/5*(P.d : ℝ)*(N:ℝ)*L:=by
    have t : 111/100*(P.q : ℝ)≤3/5*(P.d : ℝ)*L:=by
     nlinarith only [hqd,hL_100k,_nc (α := ℝ) P.d]
    nlinarith only [_lr t hNpos.le]
   have hmd_sm : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤1/10*(P.d : ℝ)*(N:ℝ)*L:=by
    nlinarith only [h5md,hL_100k,mul_nonneg (_nc (α := ℝ) P.d) hNpos.le]
   rcases le_or_gt (40*(P.d : ℝ)) (P.g : ℝ) with hdg | hdg
   ·have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
      -(1/20)*(P.g : ℝ):=by linarith only [hdg]
    have hm:=_lr h1 (mul_nonneg hNpos.le hLpos.le)
    rcases le_or_gt (40 : ℝ) (P.g : ℝ) with h40 | h40
    ·dsimp only [Sav] at hmaster
     nlinarith only [hmaster,hphi_le,h60q,h2qm,hqc,hkd,hmd_sm,hsave,hm,h40,mul_nonneg hNpos.le hLpos.le,
      show (0:ℝ)≤(P.d : ℝ)*(N:ℝ)*L by positivity]
    ·have hgc : 1/5000*(P.g : ℝ)*(N:ℝ)*L≤1/100*(N:ℝ)*L:=by
      nlinarith only [h40,mul_nonneg hNpos.le hLpos.le]
     dsimp only [Sav] at hmaster
     linarith only [hmaster,hphi_le,h60q,h2qm,hqc,hkd,hmd_sm,hsave1_nn,hgc,mul_nonneg hNpos.le hLpos.le,
      show (0:ℝ)≤(P.d : ℝ)*(N:ℝ)*L by positivity]
   ·have hgc : 1/5000*(P.g : ℝ)*(N:ℝ)*L≤1/100*(P.d : ℝ)*(N:ℝ)*L:=by
     nlinarith only [hdg,mul_nonneg hNpos.le hLpos.le]
    dsimp only [Sav] at hmaster
    linarith only [hmaster,hphi_le,h60q,h2qm,hqc,hkd,hmd_sm,hsave1_nn,hgc,mul_nonneg hNpos.le hLpos.le,
     show (0:ℝ)≤(P.d : ℝ)*(N:ℝ)*L by positivity]
  ·have hd1 : (P.d : ℝ)≤(N:ℝ)/1000:=(Nat.cast_le.mpr hd_lt.le).trans
    (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
   have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
     -(1/20)*(P.g : ℝ):=by linarith only [hd1,hgb]
   have hm:=_lr h1 (mul_nonneg hNpos.le hLpos.le)
   have h2 : 111/100*(P.q : ℝ)*(N:ℝ)+25*(P.d : ℝ)*(N:ℝ)+2*(N:ℝ)*L ≤
     1/20*(P.g : ℝ)*(N:ℝ)*L:=by
    have h0 : 111/100*(P.q : ℝ)+25*(P.d : ℝ)+2*L≤1/20*(P.g : ℝ)*L:=by
     have m1:=_lr hgb hLpos.le
     have m2:=_ll hL_100k hNpos.le
     linarith only [hqd,hd1,m1,m2,hN100k,h10kL1,hLpos]
    nlinarith only [_lr h0 hNpos.le]
   dsimp only [Sav] at hmaster
   linarith only [hmaster,hphi_le,h60q,h2qm,h5md,hsave,hm,h2,mul_nonneg hNpos.le hLpos.le,
    show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
    show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
     1/5000*(P.g : ℝ)*(N:ℝ)*L -
     ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
    show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) = -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
private lemma log_base_caseC4_le {N kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL_100k : 100000 ≤ log (N:ℝ)) (hN100k : (100000 : ℝ)≤(N:ℝ))
  (hD : (1000 : ℝ)≤(Dε:ℝ)) (hm1p : (0:ℝ)<(P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hm_pk : (P.m₁ : ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (hphi_le : phi N P.m₁ ≤ log (F0 N : ℝ))
  (h5md : 5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)≤25*(P.d : ℝ)*(N:ℝ))
  (h60q : 60*(P.q : ℝ)*log (N:ℝ)≤1/100*(P.q : ℝ)*(N:ℝ))
  (h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)≤11/10*(P.q : ℝ)*(N:ℝ))
  (hsave1_nn : 0 ≤ Sav1)
  (hsave : Sav1 ≥ (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*log (N:ℝ))
  (hkept_or_g : 4/5*(N:ℝ)^2≤(kept : ℝ) ∨ (N:ℝ)/25≤(P.g : ℝ))
  (hd_only : 5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ) -
    (kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)≤0 ∨ (N:ℝ)/25≤(P.g : ℝ))
  (hmaster : log LHS ≤ phi N P.m₁ + 1/100*(N:ℝ)*log (N:ℝ)+60*(P.q : ℝ)*log (N:ℝ)+2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)+5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)+1/5000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)))
  (hg_q : P.q≤168*P.g) :
  log LHS≤(N:ℝ)/5*log (N:ℝ)+log (F0 N : ℝ):=by
 set L:=log (N:ℝ)
 have hNL_nn:=mul_nonneg hNpos.le hLpos.le
 have hqr : (P.q : ℝ)≤168*(P.g : ℝ):=by exact_mod_cast hg_q
 rcases le_or_gt (P.g : ℝ) 50 with hg50 | hg50
 ·have hq8 : (P.q : ℝ)≤8400:=by linarith only [hqr,hg50]
  have hqc : 111/100*(P.q : ℝ)*(N:ℝ)≤1/10*(N:ℝ)*L:=by
   have m1:=_lr hq8 hNpos.le
   have m2:=_ll hL_100k hNpos.le
   linarith only [m1,m2]
  rcases hd_only with hd0 | hgb
  ·have hgc : 1/5000*(P.g : ℝ)*(N:ℝ)*L≤1/100*(N:ℝ)*L:=by
    nlinarith only [hg50,hNL_nn]
   linarith only [hmaster,hphi_le,h60q,h2qm,hqc,hd0,hsave1_nn,hgc,hNL_nn]
  ·linarith only [hg50,hgb,hN100k]
 ·rcases hkept_or_g with hkp | hgb
  ·rcases le_or_gt (40*(P.d : ℝ)) (P.g : ℝ) with hdg | hdg
   ·have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
      -(1/20)*(P.g : ℝ):=by linarith only [hdg]
    have hm:=_lr h1 hNL_nn
    have h2 : 111/100*(P.q : ℝ)*(N:ℝ)≤1/100*(P.g : ℝ)*(N:ℝ)*L:=by
     have t : 111/100*(P.q : ℝ)≤1/100*(P.g : ℝ)*L:=by
      nlinarith only [hqr,hL_100k,hg50]
     nlinarith only [_lr t hNpos.le]
    have hgNL : 50*((N:ℝ)*L)≤(P.g : ℝ)*(N:ℝ)*L:=by
     nlinarith only [hg50,hNL_nn]
    rcases hd_only with hd0 | hgb2
    ·linarith only [hmaster,hphi_le,h60q,h2qm,hsave,hm,h2,hd0,hgNL,hNL_nn,
      show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
       1/5000*(P.g : ℝ)*(N:ℝ)*L -
       ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
      show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) =
       -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
    ·have hd1 : (P.d : ℝ)≤(N:ℝ)/1000:=(Nat.cast_le.mpr hd_lt.le).trans
      (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
     have h3 : 25*(P.d : ℝ)*(N:ℝ)≤1/100*(P.g : ℝ)*(N:ℝ)*L:=by
      have t : 25*(P.d : ℝ)≤1/100*(P.g : ℝ)*L:=by
       nlinarith only [hd1,hgb2,hL_100k,hN100k]
      nlinarith only [_lr t hNpos.le]
     have hg4k : 4000*((N:ℝ)*L)≤(P.g : ℝ)*(N:ℝ)*L:=by
      have t : (4000 : ℝ)≤(P.g : ℝ):=by linarith only [hgb2,hN100k]
      nlinarith only [t,hNL_nn]
     linarith only [hmaster,hphi_le,h60q,h2qm,hsave,hm,h2,h5md,h3,hg4k,hNL_nn,
      show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
      show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
       1/5000*(P.g : ℝ)*(N:ℝ)*L -
       ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
      show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) =
       -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
   ·have hd2 : (2:ℝ)≤(P.d : ℝ):=by
     have : 1 < P.d:=Nat.one_lt_cast.mp (show (1:ℝ)<(P.d : ℝ) by
      linarith only [hg50,hdg])
     exact_mod_cast this
    have hkd : (P.d : ℝ)*(N:ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
     rw [le_div_iff₀ hm1p]
     have h1 : (P.m₁ : ℝ)*L≤11/20*(N:ℝ):=(le_div_iff₀ hLpos).mp hm_pk
     have h2:=_ll h1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
     have h3:=_lr hkp (_nc (α := ℝ) P.d)
     nlinarith only [h2,h3]
    have c1 : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤1/10*(P.d : ℝ)*(N:ℝ)*L:=by
     nlinarith only [h5md,hL_100k,mul_nonneg (_nc (α := ℝ) P.d) hNpos.le]
    have c2 : 111/100*(P.q : ℝ)*(N:ℝ)≤1/2*(P.d : ℝ)*(N:ℝ)*L:=by
     have t : 111/100*(P.q : ℝ)≤1/2*(P.d : ℝ)*L:=by
      nlinarith only [hqr,hdg,hL_100k,hd2]
     nlinarith only [_lr t hNpos.le]
    have c3 : 1/5000*(P.g : ℝ)*(N:ℝ)*L≤1/100*(P.d : ℝ)*(N:ℝ)*L:=by
     nlinarith only [hdg,hNL_nn]
    have hdNL : 2*((N:ℝ)*L)≤(P.d : ℝ)*(N:ℝ)*L:=by nlinarith only [hd2,hNL_nn]
    linarith only [hmaster,hphi_le,h60q,h2qm,hsave1_nn,hkd,c1,c2,c3,hdNL,hNL_nn]
  ·have hd1 : (P.d : ℝ)≤(N:ℝ)/1000:=(Nat.cast_le.mpr hd_lt.le).trans
    (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
   have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
     -(1/20)*(P.g : ℝ):=by linarith only [hd1,hgb]
   have hm:=_lr h1 hNL_nn
   have h2 : 111/100*(P.q : ℝ)*(N:ℝ)+25*(P.d : ℝ)*(N:ℝ) ≤
     1/100*(P.g : ℝ)*(N:ℝ)*L:=by
    have t : 111/100*(P.q : ℝ)+25*(P.d : ℝ)≤1/100*(P.g : ℝ)*L:=by
     nlinarith only [hqr,hd1,hgb,hL_100k,hN100k]
    nlinarith only [_lr t hNpos.le]
   have hgNL : 50*((N:ℝ)*L)≤(P.g : ℝ)*(N:ℝ)*L:=by nlinarith only [hg50,hNL_nn]
   linarith only [hmaster,hphi_le,h60q,h2qm,hsave,hm,h5md,h2,hgNL,hNL_nn,
    show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
    show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
     1/5000*(P.g : ℝ)*(N:ℝ)*L -
     ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
    show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) = -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
private lemma log_base_gd_nonpos_le {N kept : ℕ} (P : SmallParams) {Sav1 : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL_100k : 100000 ≤ log (N:ℝ)) (hD : (1000 : ℝ)≤(Dε:ℝ))
  (hm1p : (0:ℝ)<(P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hm_lt5 : (P.m₁ : ℝ)<5*(N:ℝ)/log (N:ℝ))
  (h5md : 5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)≤25*(P.d : ℝ)*(N:ℝ))
  (hsave1_nn : 0 ≤ Sav1)
  (hsave : Sav1 ≥ (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*log (N:ℝ))
  (hkept_or_g : 4/5*(N:ℝ)^2≤(kept : ℝ) ∨ (N:ℝ)/25≤(P.g : ℝ)) :
  5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)+1/5000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)) ≤
   -(1/1000)*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) -
   1/2*((kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ))+2*(N:ℝ)*log (N:ℝ):=by
 set L:=log (N:ℝ)
 have hNL_nn:=mul_nonneg hNpos.le hLpos.le
 rcases hkept_or_g with hkp | hgb
 ·have hkd_ge : 4/25*(P.d : ℝ)*(N:ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
   rw [le_div_iff₀ hm1p]
   have h1 : (P.m₁ : ℝ)*L≤5*(N:ℝ):=(lt_div_iff₀ hLpos).mp hm_lt5 |>.le
   have h2:=_ll h1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
   have h3:=_lr hkp (_nc (α := ℝ) P.d)
   nlinarith only [h2,h3]
  have hmd_sm : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤1/100*(P.d : ℝ)*(N:ℝ)*L:=by
   nlinarith only [h5md,hL_100k,mul_nonneg (_nc (α := ℝ) P.d) hNpos.le]
  rcases le_or_gt (40*(P.d : ℝ)) (P.g : ℝ) with hdg | hdg
  ·have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
     -(1/20)*(P.g : ℝ):=by linarith only [hdg]
   have hm:=_lr h1 hNL_nn
   linarith only [hsave,hm,hmd_sm,hkd_ge,
    show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
    show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
    show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
     1/5000*(P.g : ℝ)*(N:ℝ)*L -
     ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
    show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) = -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
  ·have h1 : (1/5000+1/1000)*(P.g : ℝ)+1/100*(P.d : ℝ) ≤
     2/25*(P.d : ℝ):=by linarith only [hdg]
   have hm:=_lr h1 hNL_nn
   linarith only [hsave1_nn,hm,hmd_sm,hkd_ge,hNL_nn,
    show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
    show ((1/5000+1/1000)*(P.g : ℝ)+1/100*(P.d : ℝ))*((N:ℝ)*L) =
     1/5000*(P.g : ℝ)*(N:ℝ)*L+1/1000*(P.g : ℝ)*(N:ℝ)*L +
     1/100*(P.d : ℝ)*(N:ℝ)*L by ring,
    show 2/25*(P.d : ℝ)*((N:ℝ)*L)=2/25*(P.d : ℝ)*(N:ℝ)*L by ring]
 ·have hd1 : (P.d : ℝ)≤(N:ℝ)/1000:=(Nat.cast_le.mpr hd_lt.le).trans
   (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
  have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
    -(1/20)*(P.g : ℝ):=by linarith only [hd1,hgb]
  have hm:=_lr h1 hNL_nn
  have h3 : 25*(P.d : ℝ)*(N:ℝ)≤1/100*(P.g : ℝ)*(N:ℝ)*L:=by
   have t : 25*(P.d : ℝ)≤1/100*(P.g : ℝ)*L:=by
    nlinarith only [hd1,hgb,hL_100k,hNpos]
   nlinarith only [_lr t hNpos.le]
  linarith only [hsave,hm,h5md,h3,
   show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
   show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity,
   show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
    1/5000*(P.g : ℝ)*(N:ℝ)*L -
    ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
   show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) = -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
private lemma log_base_caseC_le {N kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (hL_100k : 100000 ≤ log (N:ℝ))
  (h10kL_N : 10000*log (N:ℝ)^2≤(N:ℝ))
  (h10kL1 : 10000*log (N:ℝ)≤(N:ℝ))
  (hN100k : (100000 : ℝ)≤(N:ℝ))
  (hD : (1000 : ℝ)≤(Dε:ℝ)) (hDpos : (0:ℝ)<(Dε:ℝ))
  (hm1 : 1 ≤ P.m₁) (hm1p : (0:ℝ)<(P.m₁ : ℝ)) (hm1_N : P.m₁ < N) (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq6 : (P.q : ℝ)≤(N:ℝ)/1000000)
  (hm_lt5 : (P.m₁ : ℝ)<5*(N:ℝ)/log (N:ℝ))
  (hgap_lo : ∀ m : ℕ,1 ≤ m → (m:ℝ)<9/20*(N:ℝ)/log (N:ℝ) →
   phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2)
  (hgap_hi : ∀ m : ℕ,11/20*(N:ℝ)/log (N:ℝ)<(m:ℝ) → m < N →
   phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2)
  (hsave1_nn : 0 ≤ Sav1)
  (hsave : Sav1 ≥ (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*log (N:ℝ))
  (hkept_or_g : 4/5*(N:ℝ)^2≤(kept : ℝ) ∨ (N:ℝ)/25≤(P.g : ℝ))
  (hmaster : log LHS ≤ phi N P.m₁ + 1/100*(N:ℝ)*log (N:ℝ)+60*(P.q : ℝ)*log (N:ℝ)+2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)+5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)+1/5000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) -
   (Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)))
  (hbase : IsBaseTuple N P) :
  log LHS≤(N:ℝ)/5*log (N:ℝ)+log (F0 N : ℝ):=by
 set L:=log (N:ℝ)
 set Sav:=Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)
 have _:=hsave1_nn; have _:=hsave
 have h5md : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤25*(P.d : ℝ)*(N:ℝ):=by
  have h1 : (P.m₁ : ℝ)*L≤5*(N:ℝ):=(lt_div_iff₀ hLpos).mp hm_lt5 |>.le
  nlinarith only [_lr h1 (_nc (α := ℝ) P.d)]
 have hgd_nonpos:=log_base_gd_nonpos_le P hNpos hLpos hL_100k hD hm1p hd_lt hm1_D hm_lt5 h5md
  hsave1_nn hsave hkept_or_g
 have h60q : 60*(P.q : ℝ)*L≤1/100*(P.q : ℝ)*(N:ℝ):=by
  have t : 6000*L≤(N:ℝ):=by linarith only [h10kL1,hLpos]
  have m:=_ll t (_nc (α := ℝ) P.q)
  linarith only [m,show (P.q : ℝ)*(6000*L)=6000*((P.q : ℝ)*L) by ring]
 have hoff_peak : (phi N P.m₁ - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2) →
   log LHS≤(N:ℝ)/5*L + log (F0 N : ℝ):=fun hgap=>by
  have h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*L≤1/1000*(N:ℝ)^2:=by
   have h1 : (P.m₁ : ℝ)*L≤5*(N:ℝ):=(lt_div_iff₀ hLpos).mp hm_lt5 |>.le
   nlinarith only [mul_le_mul hq6 h1 (by positivity) (by positivity)]
  have h3NL : 3*(N:ℝ)*L≤1/1000*(N:ℝ)^2:=by
   have m:=_ll h10kL1 hNpos.le
   linarith only [m,sq_nonneg (N:ℝ),
    show (N:ℝ)*(10000*L)=10000*((N:ℝ)*L) by ring,
    show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  have h60q' : 60*(P.q : ℝ)*L≤1/1000*(N:ℝ)^2:=by
   have m:=_lr hq6 hNpos.le
   nlinarith only [h60q,m,sq_nonneg (N:ℝ)]
  dsimp only [Sav] at hmaster
  linarith only [hmaster,hgap,h2qm,h3NL,h60q', hgd_nonpos,mul_nonneg hNpos.le hLpos.le,sq_nonneg (N:ℝ),show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
   show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity]
 by_cases hm_pk : (P.m₁ : ℝ)≤11/20*(N:ℝ)/L
 swap
 ·push Not at hm_pk; exact hoff_peak (hgap_hi P.m₁ hm_pk hm1_N)
 by_cases hm_pk_lo : 9/20*(N:ℝ)/L≤(P.m₁ : ℝ)
 swap
 ·push Not at hm_pk_lo; exact hoff_peak (hgap_lo P.m₁ hm1 hm_pk_lo)
 have hphi_le : phi N P.m₁ ≤ log (F0 N : ℝ):=phi_le_log_F0 hm1 hm1_N
 have h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*L≤11/10*(P.q : ℝ)*(N:ℝ):=by
  have h1 : (P.m₁ : ℝ)*L≤11/20*(N:ℝ):=(le_div_iff₀ hLpos).mp hm_pk
  nlinarith only [_ll h1 (_nc (α := ℝ) P.q)]
 have hd_only : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L - (kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)≤0 ∨ (N:ℝ)/25≤(P.g : ℝ):=by
  rcases hkept_or_g with hkp | hgb
  ·left
   have hkd : 4/25*(P.d : ℝ)*(N:ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
    rw [le_div_iff₀ hm1p]
    have h1 : (P.m₁ : ℝ)*L≤5*(N:ℝ):=(lt_div_iff₀ hLpos).mp hm_lt5 |>.le
    have h2:=_ll h1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
    have h3:=_lr hkp (_nc (α := ℝ) P.d)
    nlinarith only [h2,h3]
   nlinarith only [h5md,hkd,hL_100k,mul_nonneg (_nc (α := ℝ) P.d) hNpos.le]
  ·exact Or.inr hgb
 rcases hbase with hlo | hhi | hq_sm | hg_q | hg_m | hd_q
 ·exact hoff_peak (hgap_lo P.m₁ hm1 hlo)
 ·exact hoff_peak (hgap_hi P.m₁ hhi hm1_N)
 ·have hNL_nn:=mul_nonneg hNpos.le hLpos.le
  have hq_c : 111/100*(P.q : ℝ)*(N:ℝ)≤12/100*(N:ℝ)*L:=by
   have m:=_lr hq_sm hNpos.le
   linarith only [m,hNL_nn,show L/10*(N:ℝ)=1/10*((N:ℝ)*L) by ring]
  rcases le_or_gt (P.g : ℝ) 200 with hg200 | hg200
  ·rcases hd_only with hd0 | hgb
   ·have hgc : 1/5000*(P.g : ℝ)*(N:ℝ)*L≤4/100*(N:ℝ)*L:=by
     nlinarith only [hg200,hNL_nn]
    dsimp only [Sav] at hmaster
    linarith only [hmaster,hphi_le,h60q,h2qm,hq_c,hd0,hsave1_nn,hgc,hNL_nn]
   ·linarith only [hg200,hgb,hN100k]
  ·have hgNL : 200*((N:ℝ)*L)≤(P.g : ℝ)*(N:ℝ)*L:=by nlinarith only [hg200,hNL_nn]
   rcases hkept_or_g with hkp | hgb
   ·rcases le_or_gt (40*(P.d : ℝ)) (P.g : ℝ) with hdg | hdg
    ·have h1 : 1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)) ≤
       -(1/20)*(P.g : ℝ):=by linarith only [hdg]
     have hm:=_lr h1 hNL_nn
     rcases hd_only with hd0 | hgb2
     ·dsimp only [Sav] at hmaster
      linarith only [hmaster,hphi_le,h60q,h2qm,hq_c,hsave,hm,hd0,hgNL,hNL_nn,
       show (1/5000*(P.g : ℝ) - (1/6*(P.g : ℝ) - 4*(P.d : ℝ)))*((N:ℝ)*L) =
        1/5000*(P.g : ℝ)*(N:ℝ)*L -
        ((1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*L+2*(N:ℝ)*L) by ring,
       show -(1/20)*(P.g : ℝ)*((N:ℝ)*L) =
        -(1/20)*(P.g : ℝ)*(N:ℝ)*L by ring]
     ·have hg4k : 4000*((N:ℝ)*L)≤(P.g : ℝ)*(N:ℝ)*L:=by
       have t : (4000 : ℝ)≤(P.g : ℝ):=by linarith only [hgb2,hN100k]
       nlinarith only [t,hNL_nn]
      dsimp only [Sav] at hmaster
      linarith only [hmaster,hphi_le,h60q,h2qm,hq_c,hgd_nonpos,hg4k,hNL_nn,
       show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity]
    ·have hd5 : 5*((N:ℝ)*L)≤(P.d : ℝ)*(N:ℝ)*L:=by
      have t : (5:ℝ)≤(P.d : ℝ):=by linarith only [hg200,hdg]
      nlinarith only [t,hNL_nn]
     have hkd : 3/5*(P.d : ℝ)*(N:ℝ)*L ≤
       1/2*((kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)):=by
      rw [show 1/2*((kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)) =
       1/2*(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by ring,le_div_iff₀ hm1p]
      have h1 : (P.m₁ : ℝ)*L≤11/20*(N:ℝ):=(le_div_iff₀ hLpos).mp hm_pk
      have h2:=_ll h1 (show 0≤(P.d : ℝ)*(N:ℝ) by positivity)
      have h3:=_lr hkp (_nc (α := ℝ) P.d)
      nlinarith only [h2,h3]
     dsimp only [Sav] at hmaster
     linarith only [hmaster,hphi_le,h60q,h2qm,hq_c,hgd_nonpos,hkd,hd5,hNL_nn,
      show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity]
   ·have hg4k : 4000*((N:ℝ)*L)≤(P.g : ℝ)*(N:ℝ)*L:=by
     have t : (4000 : ℝ)≤(P.g : ℝ):=by linarith only [hgb,hN100k]
     nlinarith only [t,hNL_nn]
    dsimp only [Sav] at hmaster
    linarith only [hmaster,hphi_le,h60q,h2qm,hq_c,hgd_nonpos,hg4k,hNL_nn,
     show (0:ℝ)≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) by positivity]
 ·exact log_base_caseC4_le P hNpos hLpos hL_100k hN100k hD hm1p hd_lt hm1_D hm_pk hphi_le
   h5md h60q h2qm hsave1_nn hsave hkept_or_g hd_only hmaster hg_q
 ·exact log_base_caseC56_le P hNpos hLpos hL hL_100k h10kL_N h10kL1 hN100k hD hDpos
   hm1p hd_lt hm1_D hq_D hm_lt5 hm_pk hm_pk_lo hphi_le h5md h60q h2qm hsave1_nn hsave
   hkept_or_g hmaster (Or.inl hg_m)
 ·exact log_base_caseC56_le P hNpos hLpos hL hL_100k h10kL_N h10kL1 hN100k hD hDpos
   hm1p hd_lt hm1_D hq_D hm_lt5 hm_pk hm_pk_lo hphi_le h5md h60q h2qm hsave1_nn hsave
   hkept_or_g hmaster (Or.inr hd_q)
private lemma log_base_caseA_le {N a kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL_100k : 100000 ≤ log (N:ℝ))
  (h10kL1 : 10000*log (N:ℝ)≤(N:ℝ))
  (hD : (1000 : ℝ)≤(Dε:ℝ))
  (hm1 : 1 ≤ P.m₁) (hm1p : (0:ℝ)<(P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hq_a : (P.q : ℝ)≤(a:ℝ)) (ha_le : (a:ℝ)≤(N:ℝ))
  (hm_vlo : (P.m₁ : ℝ)≤(N:ℝ)/(10*log (N:ℝ)))
  (hgap : phi N P.m₁ - log (F0 N : ℝ) ≤
   -(1/5)*(N:ℝ)^2*log ((N:ℝ)/((P.m₁ : ℝ)*log (N:ℝ))))
  (hsave : Sav1 ≥ (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*log (N:ℝ))
  (hkept_or_g : 4/5*(N:ℝ)^2≤(kept : ℝ) ∨ (N:ℝ)/25≤(P.g : ℝ))
  (hkept_nn : 0≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ))
  (hpre : log LHS ≤ phi N P.m₁ + 1/100*(N:ℝ)*log (N:ℝ)+1/10000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ)+2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)+5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)+(P.q : ℝ)^2*log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ))+(P.q : ℝ)*(a:ℝ)*log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ))+(P.q : ℝ)*(a:ℝ)*log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) -
   Sav1 - (kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)) :
  log LHS≤(N:ℝ)/5*log (N:ℝ)+log (F0 N : ℝ):=by
 set L:=log (N:ℝ)
 set c' := (N:ℝ)/((P.m₁ : ℝ)*L)
 have hc'10 : 10 ≤ c' := by
  dsimp [c']; rw [le_div_iff₀ (by positivity)]
  have h0:=(le_div_iff₀ (show (0:ℝ)<10*L by positivity)).mp hm_vlo
  linarith only [h0,show 10*((P.m₁ : ℝ)*L)=(P.m₁ : ℝ)*(10*L) by ring]
 have hlogc : (2:ℝ) ≤ log c' :=
  (le_trans (by norm_num) log_ten_gt.le).trans (_le (by norm_num) hc'10)
 have hsm:=_lr
  (small_m1_inflation hNpos (Nat.one_le_cast.mpr hm1) (_nc (α := ℝ) P.q)
   hq_D (_nc (α := ℝ) P.g) (by linarith only [hL_100k]) hc'10) hNpos.le
 have hnn : 0 ≤ log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)) :=
  _ln (by linarith [show (0:ℝ)≤((P.g : ℝ)+2)/(P.m₁ : ℝ) by positivity])
 have hinf_gen : ∀ u x : ℝ,u≤(N:ℝ) → 0 ≤ u → 0 ≤ x → x≤(P.g : ℝ)+2 →
   (P.q : ℝ)*u * log (1+x/(P.m₁ : ℝ)) ≤
    3*(N:ℝ)^2/(Dε:ℝ)*log c' + 1/20*(P.g : ℝ)*(N:ℝ)*L:=by
  intro u x hu hu0 hx0 hx
  have hll : log (1+x/(P.m₁ : ℝ)) ≤ log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)) :=
   _le (by positivity) (add_le_add_right (div_le_div_of_nonneg_right hx hm1p.le) 1)
  calc
   (P.q : ℝ)*u * log (1+x/(P.m₁ : ℝ))
    ≤ (P.q : ℝ)*u * log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)) :=
     _ll hll (mul_nonneg (_nc (α := ℝ) P.q) hu0)
   _≤(P.q : ℝ)*(N:ℝ)*log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ)) :=
     _lr
      (_ll hu (_nc (α := ℝ) P.q)) hnn
   _=(P.q : ℝ)*log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ))*(N:ℝ):=by ring
   _ ≤ _:=hsm.trans (le_of_eq (by ring))
 have hinf1:=hinf_gen (P.q : ℝ) ((P.g : ℝ)+2) (hq_a.trans ha_le)
  (_nc (α := ℝ) P.q) (by positivity) le_rfl
 rw [← sq] at hinf1
 have hinf2:=hinf_gen (a:ℝ) ((P.c₁ : ℝ)+(P.wR : ℝ)+1) ha_le
  (_nc (α := ℝ) a) (by positivity) (by
   dsimp [SmallParams.g]; push_cast
   linarith only [_nc (α := ℝ) P.r₁, _nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wL,_nc (α := ℝ) P.w₂])
 have hinf3:=hinf_gen (a:ℝ) ((P.r₁ : ℝ)+(P.wL : ℝ)+1) ha_le
  (_nc (α := ℝ) a) (by positivity) (by
   dsimp [SmallParams.g]; push_cast
   linarith only [_nc (α := ℝ) P.c₁, _nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂])
 have hmL10 : (P.m₁ : ℝ)*L≤(N:ℝ)/10:=by
  have h0:=(le_div_iff₀ (show (0:ℝ)<10*L by positivity)).mp hm_vlo
  linarith only [h0,show (P.m₁ : ℝ)*(10*L)=10*((P.m₁ : ℝ)*L) by ring]
 have h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*L≤1/5000*(N:ℝ)^2:=by
  have h2 : (P.q : ℝ)≤(N:ℝ)/1000:=hq_D.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
  have hm:=mul_le_mul h2 hmL10 (by positivity) (by positivity)
  linarith only [hm,show (P.q : ℝ)*((P.m₁ : ℝ)*L)=(P.q : ℝ)*(P.m₁ : ℝ)*L by ring,
   show (N:ℝ)/1000*((N:ℝ)/10)=1/10000*(N:ℝ)^2 by ring]
 have h5md : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤1/2*(P.d : ℝ)*(N:ℝ):=by
  have hm:=_lr hmL10 (_nc (α := ℝ) P.d)
  linarith only [hm,show (P.m₁ : ℝ)*L*(P.d : ℝ)=(P.m₁ : ℝ)*(P.d : ℝ)*L by ring,
   show (N:ℝ)/10*(P.d : ℝ)=1/10*((P.d : ℝ)*(N:ℝ)) by ring]
 have h9D : 9*((N:ℝ)^2/(Dε:ℝ)*log c') ≤
   1/100*((N:ℝ)^2*log c'):=by
  have h1 : (N:ℝ)^2/(Dε:ℝ)≤(N:ℝ)^2/1000 :=
   div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hD
  have hcl : 0 ≤ log c' := by linarith only [hlogc]
  have hm:=_lr h1 hcl
  linarith only [hm,mul_nonneg (sq_nonneg (N:ℝ)) hcl,
   show (N:ℝ)^2/1000*log c' = 1/1000*((N:ℝ)^2*log c') by ring]
 have hgd_net : 1/10000*(P.g : ℝ)*(N:ℝ)*L+3/20*(P.g : ℝ)*(N:ℝ)*L+1/2*(P.d : ℝ)*(N:ℝ) - Sav1 - (kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ) ≤
   2*(N:ℝ)*L:=by
  rcases hkept_or_g with hkp | hgb
  ·have hkd : 8*(P.d : ℝ)*(N:ℝ)*L≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by
    rw [le_div_iff₀ hm1p]
    have m1:=_ll hmL10
     (mul_nonneg (_nc (α := ℝ) P.d) hNpos.le)
    have m2:=_lr hkp (_nc (α := ℝ) P.d)
    linarith only [m1,m2,
     show (P.d : ℝ)*(N:ℝ)*((P.m₁ : ℝ)*L) =
      (P.d : ℝ)*(N:ℝ)*L*(P.m₁ : ℝ) by ring,
     show (P.d : ℝ)*(N:ℝ)*((N:ℝ)/10)=1/10*((N:ℝ)^2*(P.d : ℝ)) by ring,
     show 4/5*(N:ℝ)^2*(P.d : ℝ)=4/5*((N:ℝ)^2*(P.d : ℝ)) by ring]
   have hdNL : (P.d : ℝ)*(N:ℝ)≤(P.d : ℝ)*(N:ℝ)*L:=by
    have m:=_ll (show (1:ℝ) ≤ L by linarith only [hL_100k])
     (mul_nonneg (_nc (α := ℝ) P.d) hNpos.le)
    linarith only [m,show (P.d : ℝ)*(N:ℝ)*1=(P.d : ℝ)*(N:ℝ) by ring]
   linarith only [hsave,hkd,hdNL,show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
    show (0:ℝ)≤(P.d : ℝ)*(N:ℝ)*L by positivity]
  ·have hD6 : (1000000 : ℝ)≤(Dε:ℝ):=million_le_Dε
   have hd_sm : (P.d : ℝ)≤(N:ℝ)/1000000:=(Nat.cast_le.mpr hd_lt.le).trans
    (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6))
   have hdg : 5*(P.d : ℝ)≤1/100*(P.g : ℝ):=by linarith only [hd_sm,hgb,hNpos]
   have hm:=_lr hdg (mul_nonneg hNpos.le hLpos.le)
   have hdNL : (P.d : ℝ)*(N:ℝ)≤(P.d : ℝ)*(N:ℝ)*L:=by
    have m:=_ll (show (1:ℝ) ≤ L by linarith only [hL_100k])
     (mul_nonneg (_nc (α := ℝ) P.d) hNpos.le)
    linarith only [m,show (P.d : ℝ)*(N:ℝ)*1=(P.d : ℝ)*(N:ℝ) by ring]
   linarith only [hsave,hkept_nn,hm,hdNL,
    show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
    show (0:ℝ)≤(P.d : ℝ)*(N:ℝ)*L by positivity]
 have h3NL : 3*(N:ℝ)*L≤1/100*(N:ℝ)^2:=by
  have m:=_ll h10kL1 hNpos.le
  linarith only [m,sq_nonneg (N:ℝ),
   show (N:ℝ)*(10000*L)=10000*((N:ℝ)*L) by ring,
   show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
 have hc2:=_ll hlogc (sq_nonneg (N:ℝ))
 change phi N P.m₁ - log (F0 N : ℝ) ≤ -(1/5)*(N:ℝ)^2*log c' at hgap
 linarith only [hpre,hinf1,hinf2,hinf3,h2qm,h5md,h9D,hgd_net,h3NL,hc2,hgap,sq_nonneg (N:ℝ),mul_nonneg hNpos.le hLpos.le,
  show 3*(N:ℝ)^2/(Dε:ℝ)*log c' =
   3*((N:ℝ)^2/(Dε:ℝ)*log c') by ring,
  show -(1/5)*(N:ℝ)^2*log c' = -(1/5)*((N:ℝ)^2*log c') by ring,
  show (N:ℝ)^2*2=2*(N:ℝ)^2 by ring]
private lemma log_base_inf_lin_le {N a : ℕ} (P : SmallParams)
  (hLpos : 0 < log (N:ℝ)) (hm1p : (0:ℝ)<(P.m₁ : ℝ))
  (hq6 : (P.q : ℝ)≤(N:ℝ)/1000000) (hq_a : (P.q : ℝ)≤(a:ℝ))
  (ha_le : (a:ℝ)≤(N:ℝ))
  (hm_gt10 : (N:ℝ)/(10*log (N:ℝ))<(P.m₁ : ℝ)) :
  (P.q : ℝ)^2*log (1+((P.g : ℝ)+2)/(P.m₁ : ℝ))+(P.q : ℝ)*(a:ℝ)*log (1+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ))+(P.q : ℝ)*(a:ℝ)*log (1+((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) ≤
   1/10000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) +
   60*(P.q : ℝ)*log (N:ℝ):=by
 set L:=log (N:ℝ)
 have hll : ∀ x : ℝ,0 ≤ x → log (1+x/(P.m₁ : ℝ)) ≤ x/(P.m₁ : ℝ):=fun x hx=>by
  linarith [Real.log_le_sub_one_of_pos (show 0<1+x/(P.m₁ : ℝ) by positivity)]
 have h1:=_ll (hll ((P.g : ℝ)+2) (by positivity)) (sq_nonneg (P.q : ℝ))
 have h2:=_ll (hll ((P.c₁ : ℝ)+(P.wR : ℝ)+1) (by positivity))
  (by positivity : 0≤(P.q : ℝ)*(a:ℝ))
 have h3:=_ll (hll ((P.r₁ : ℝ)+(P.wL : ℝ)+1) (by positivity))
  (by positivity : 0≤(P.q : ℝ)*(a:ℝ))
 have hc_g : (P.c₁ : ℝ)+(P.wR : ℝ)+1≤(P.g : ℝ)+2:=by
  dsimp only [SmallParams.g]; push_cast
  linarith only [_nc (α := ℝ) P.r₁, _nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wL,_nc (α := ℝ) P.w₂]
 have hr_g : (P.r₁ : ℝ)+(P.wL : ℝ)+1≤(P.g : ℝ)+2:=by
  dsimp only [SmallParams.g]; push_cast
  linarith only [_nc (α := ℝ) P.c₁, _nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂]
 have hsum : (P.q : ℝ)^2*(((P.g : ℝ)+2)/(P.m₁ : ℝ))+(P.q : ℝ)*(a:ℝ)*(((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ))+(P.q : ℝ)*(a:ℝ)*(((P.r₁ : ℝ)+(P.wL : ℝ)+1)/(P.m₁ : ℝ)) ≤
   3*(P.q : ℝ)*(N:ℝ)*((P.g : ℝ)+2)/(P.m₁ : ℝ):=by
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ hm1p.le
  have hqN : (P.q : ℝ)≤(N:ℝ):=hq_a.trans ha_le
  have s1 : (P.q : ℝ)^2*((P.g : ℝ)+2)≤(P.q : ℝ)*(N:ℝ)*((P.g : ℝ)+2):=by
   rw [sq]; exact _lr
    (_ll hqN (_nc (α := ℝ) P.q)) (by positivity)
  have s2 : (P.q : ℝ)*(a:ℝ)*((P.c₁ : ℝ)+(P.wR : ℝ)+1) ≤
    (P.q : ℝ)*(N:ℝ)*((P.g : ℝ)+2) :=
   mul_le_mul (_ll ha_le (_nc (α := ℝ) P.q)) hc_g
    (by positivity) (by positivity)
  have s3 : (P.q : ℝ)*(a:ℝ)*((P.r₁ : ℝ)+(P.wL : ℝ)+1) ≤
    (P.q : ℝ)*(N:ℝ)*((P.g : ℝ)+2) :=
   mul_le_mul (_ll ha_le (_nc (α := ℝ) P.q)) hr_g
    (by positivity) (by positivity)
  linarith only [s1,s2,s3]
 have hNm : (N:ℝ)/(P.m₁ : ℝ)≤10*L:=by
  rw [div_le_iff₀ hm1p]
  have h0:=(div_lt_iff₀ (show (0:ℝ)<10*L by positivity)).mp hm_gt10
  linarith only [h0,show 10*L*(P.m₁ : ℝ)=(P.m₁ : ℝ)*(10*L) by ring]
 have hsplit : 3*(P.q : ℝ)*(N:ℝ)*((P.g : ℝ)+2)/(P.m₁ : ℝ) =
   (3*(P.q : ℝ)*(P.g : ℝ)+6*(P.q : ℝ))*((N:ℝ)/(P.m₁ : ℝ)):=by ring
 have hstep:=_ll hNm
  (show 0≤3*(P.q : ℝ)*(P.g : ℝ)+6*(P.q : ℝ) by positivity)
 have hqg2 : 30*(P.q : ℝ)*(P.g : ℝ)*L≤1/10000*(P.g : ℝ)*(N:ℝ)*L:=by
  have hm:=_lr hq6
   (mul_nonneg (_nc (α := ℝ) P.g) hLpos.le)
  linarith only [hm,show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
   show (P.q : ℝ)*((P.g : ℝ)*L)=(P.q : ℝ)*(P.g : ℝ)*L by ring,
   show (N:ℝ)/1000000*((P.g : ℝ)*L) =
    1/1000000*((P.g : ℝ)*(N:ℝ)*L) by ring]
 linarith only [h1,h2,h3,hsum,hsplit,hstep,hqg2,
  show (3*(P.q : ℝ)*(P.g : ℝ)+6*(P.q : ℝ))*(10*L) =
   30*(P.q : ℝ)*(P.g : ℝ)*L+60*(P.q : ℝ)*L by ring]
private lemma log_base_caseB_le {N : ℕ} (P : SmallParams) {LHS Sav : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (h10kL1 : 10000*log (N:ℝ)≤(N:ℝ)) (hD : (1000 : ℝ)≤(Dε:ℝ))
  (hm1p : (0:ℝ)<(P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
  (hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ)) (hq6 : (P.q : ℝ)≤(N:ℝ)/1000000)
  (hm_vhi : 5*(N:ℝ)/log (N:ℝ)≤(P.m₁ : ℝ))
  (hgap_vhi : ∀ m : ℕ,5*(N:ℝ)/log (N:ℝ)≤(m:ℝ) → m ≤ N/3 →
   phi N m - log (F0 N : ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*log (N:ℝ))
  (hSav_nn : 0 ≤ Sav)
  (hSav_ge : (1/6*(P.g : ℝ) - 4*(P.d : ℝ) - 2)*(N:ℝ)*log (N:ℝ) ≤ Sav)
  (hmaster : log LHS ≤ phi N P.m₁ + 1/100*(N:ℝ)*log (N:ℝ)+60*(P.q : ℝ)*log (N:ℝ)+2*(P.q : ℝ)*(P.m₁ : ℝ)*log (N:ℝ)+5*(P.m₁ : ℝ)*(P.d : ℝ)*log (N:ℝ)+1/5000*(P.g : ℝ)*(N:ℝ)*log (N:ℝ) - Sav) :
  log LHS≤(N:ℝ)/5*log (N:ℝ)+log (F0 N : ℝ):=by
 set L:=log (N:ℝ)
 have hm3 : P.m₁ ≤ N/3:=by
  have h1 : (P.m₁ : ℝ)≤(N:ℝ)/1000:=hm1_D.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
  have h2 : 3*P.m₁ ≤ N:=Nat.cast_le.mp (show ((3*P.m₁ : ℕ) : ℝ)≤(N:ℝ) by
   push_cast; linarith only [h1,hNpos])
  omega
 have hgap:=hgap_vhi P.m₁ hm_vhi hm3
 have h5md : 5*(P.m₁ : ℝ)*(P.d : ℝ)*L≤1/200*(P.m₁ : ℝ)*(N:ℝ)*L:=by
  have hd1 : (P.d : ℝ)≤(N:ℝ)/1000:=(Nat.cast_le.mpr hd_lt.le).trans
   (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
  have hm:=_ll hd1 (mul_nonneg hm1p.le hLpos.le)
  linarith only [hm,
   show (P.m₁ : ℝ)*L*(P.d : ℝ)=(P.m₁ : ℝ)*(P.d : ℝ)*L by ring,
   show (P.m₁ : ℝ)*L*((N:ℝ)/1000)=1/1000*((P.m₁ : ℝ)*(N:ℝ)*L) by ring]
 have h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*L≤1/500*(P.m₁ : ℝ)*(N:ℝ)*L:=by
  have hm:=_lr hq6 (mul_nonneg hm1p.le hLpos.le)
  linarith only [hm,show (0:ℝ)≤(P.m₁ : ℝ)*(N:ℝ)*L by positivity,
   show (P.q : ℝ)*((P.m₁ : ℝ)*L)=(P.q : ℝ)*(P.m₁ : ℝ)*L by ring,
   show (N:ℝ)/1000000*((P.m₁ : ℝ)*L) =
    1/1000000*((P.m₁ : ℝ)*(N:ℝ)*L) by ring]
 have h60q : 60*(P.q : ℝ)*L≤1/10*(N:ℝ)*L:=by
  have hm:=_lr hq6 hLpos.le
  linarith only [hm,mul_nonneg hNpos.le hLpos.le,
   show (N:ℝ)/1000000*L=1/1000000*((N:ℝ)*L) by ring]
 have hg_part : 1/5000*(P.g : ℝ)*(N:ℝ)*L - Sav ≤
   1/100*(P.m₁ : ℝ)*(N:ℝ)*L+2*(N:ℝ)*L:=by
  rcases le_or_gt (P.g : ℝ) (30*(P.m₁ : ℝ)) with h30 | h30
  ·have hm:=_lr h30 (mul_nonneg hNpos.le hLpos.le)
   nlinarith only [hSav_nn,hm,show (0:ℝ)≤(P.m₁ : ℝ)*(N:ℝ)*L by positivity,mul_nonneg hNpos.le hLpos.le]
  ·have hd_m : (P.d : ℝ)≤(P.m₁ : ℝ):=Nat.cast_le.mpr hd_lt.le
   have h1 : 1/5000*(P.g : ℝ) - 1/6*(P.g : ℝ)+4*(P.d : ℝ)≤0:=by
    linarith only [h30,hd_m]
   have hm:=_lr h1 (mul_nonneg hNpos.le hLpos.le)
   nlinarith only [hSav_ge,hm,show (0:ℝ)≤(P.m₁ : ℝ)*(N:ℝ)*L by positivity,mul_nonneg hNpos.le hLpos.le]
 have hmNL : 5*(N:ℝ)^2≤(P.m₁ : ℝ)*(N:ℝ)*L:=by
  have h0:=(div_le_iff₀ hLpos).mp hm_vhi
  have hm:=_lr h0 hNpos.le
  linarith only [hm,show (P.m₁ : ℝ)*L*(N:ℝ)=(P.m₁ : ℝ)*(N:ℝ)*L by ring,
   show 5*(N:ℝ)*(N:ℝ)=5*(N:ℝ)^2 by ring]
 have hNL_n2 : (N:ℝ)*L≤1/100*(N:ℝ)^2:=by
  have m:=_ll h10kL1 hNpos.le
  linarith only [m,sq_nonneg (N:ℝ),
   show (N:ℝ)*(10000*L)=10000*((N:ℝ)*L) by ring,
   show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
 linarith only [hmaster,hgap,h5md,h2qm,h60q,hg_part,hmNL,hNL_n2,sq_nonneg (N:ℝ),
  show (0:ℝ)≤(P.m₁ : ℝ)*(N:ℝ)*L by positivity,mul_nonneg hNpos.le hLpos.le]
lemma log_base_tuple_le {N : ℕ}
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (hNL4 : log (N:ℝ)^4≤(N:ℝ))
  (hgaps :
   (∀ m : ℕ,1 ≤ m → (m:ℝ)<9/20*(N:ℝ)/log (N:ℝ) →
    phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
   (∀ m : ℕ,1 ≤ m → (m:ℝ)≤(N:ℝ)/(10*log (N:ℝ)) →
    phi N m - log (F0 N : ℝ) ≤
     -(1/5)*(N:ℝ)^2*log ((N:ℝ)/((m:ℝ)*log (N:ℝ)))) ∧
   (∀ m : ℕ,11/20*(N:ℝ)/log (N:ℝ)<(m:ℝ) → m < N →
    phi N m - log (F0 N : ℝ) ≤ -(1/300)*(N:ℝ)^2) ∧
   (∀ m : ℕ,5*(N:ℝ)/log (N:ℝ)≤(m:ℝ) → m ≤ N/3 →
    phi N m - log (F0 N : ℝ) ≤ -(1/2)*(m:ℝ)*(N:ℝ)*log (N:ℝ)))
  (P : SmallParams) (hm1 : 1 ≤ P.m₁)
  (hm1_ge : (N:ℝ)/log (N:ℝ)^2≤(P.m₁ : ℝ))
  (hm_sm : Dε * (P.m₁ + P.q) ≤ N) (hd_lt : P.d < P.m₁)
  (hr1_q : P.r₁ ≤ P.q) (hc1_q : P.c₁ ≤ P.q)
  (hvalid : P.r₂p ≤ P.q - P.r₁ ∧ P.wL + P.w₂ ≤ N - P.m₁ - P.q ∧ P.wR ≤ N - P.m₁ - P.q)
  (hbase : IsBaseTuple N P) :
  let a:=N - P.m₁ - P.q
  let kp:=(P.r₂p+4)/5
  let fL:=max ((P.wL+2)/3) P.w₂
  let fR:=(P.wR+2)/3
  let bd:=2*P.d+1
  let kept:=(a - bd - fL)*(a - bd - fR)
  let omitA:=(fL - bd)*(a - bd - fR)+(a - bd)*(fR - bd)
  ((commonMul N P*(2^(3*N)*N^(2*(kp + fL + fR))*(P.m₁ + P.r₁ + P.wL+1)^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept)) : ℕ) : ℝ) ≤
   (N:ℝ)^((N:ℝ)/5)*(F0 N : ℝ):=by
 intro a kp fL fR bd kept omitA
 set L:=log (N:ℝ)
 have hL_100k : 100000 ≤ L:=by
  have : (1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr Mth_pos; nlinarith
 have hLpos : 0 < L:=by linarith only [hL_100k]
 have hNpos : (0:ℝ)<(N:ℝ):=lt_of_lt_of_le (pow_pos hLpos 4) hNL4
 have h10kL_N : 10000*L^2≤(N:ℝ):=by
  have t1 : (10000 : ℝ) ≤ L^2:=by nlinarith only [hL_100k]
  have t2:=_lr t1 (sq_nonneg L)
  linarith only [t2,hNL4,show L^2*L^2=L^4 by ring]
 have h10kL1 : 10000*L≤(N:ℝ):=by
  have t : L ≤ L^2:=by nlinarith only [hL_100k]
  linarith only [t,h10kL_N]
 have hN100k : (100000 : ℝ)≤(N:ℝ):=by linarith only [h10kL1,hL_100k]
 have hN2 : 2 ≤ N:=Nat.cast_le.mp (show (2:ℝ)≤(N:ℝ) by linarith only [hN100k])
 have hD : (1000 : ℝ)≤(Dε:ℝ):=thousand_le_Dε
 have hDpos : (0:ℝ)<(Dε:ℝ):=by linarith
 have hmq_le : (P.m₁ : ℝ)+(P.q : ℝ)≤(N:ℝ)/(Dε:ℝ):=by
  rw [le_div_iff₀ hDpos]; exact_mod_cast (by linarith : (P.m₁ + P.q)*Dε ≤ N)
 have hm1_D : (P.m₁ : ℝ)≤(N:ℝ)/(Dε:ℝ):=by linarith [_nc (α := ℝ) P.q]
 have hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ):=by linarith [_nc (α := ℝ) P.m₁]
 have hm1_N : P.m₁ < N:=Nat.cast_lt.mp (lt_of_le_of_lt hm1_D
  (by rw [div_lt_iff₀ hDpos]; nlinarith))
 have ha_eq : (a:ℝ)=(N:ℝ) - (P.m₁ : ℝ) - (P.q : ℝ):=by
  have hmqN : P.m₁ + P.q ≤ N:=by
   have : (N:ℝ)/(Dε:ℝ)≤(N:ℝ) :=
    div_le_self hNpos.le (by linarith : (1:ℝ)≤(Dε:ℝ))
   exact_mod_cast hmq_le.trans this
  rw [show a = N - (P.m₁ + P.q) by omega,Nat.cast_sub hmqN]; push_cast; ring
 have ha_ge : 99/100*(N:ℝ)≤(a:ℝ):=by
  have : (N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
  linarith
 have ha_le : (a:ℝ)≤(N:ℝ):=by
  linarith [_nc (α := ℝ) P.m₁, _nc (α := ℝ) P.q]
 have hlogm_ge : 9/10*L ≤ log (P.m₁ : ℝ):=by
  have h1:=_le (by positivity) hm1_ge
  rw [_ld hNpos.ne' (by positivity),Real.log_pow] at h1; push_cast at h1
  have h2 : log L ≤ L/20:=by
   have:=Real.log_le_sub_one_of_pos (show 0 < L/100 by positivity)
   rw [_ld hLpos.ne' (by norm_num)] at this
   have : log (100 : ℝ)<10:=by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h:=Real.exp_one_gt_d9
    have h5 : (100 : ℝ) < exp 1^(10:ℕ):=by
     have : (2:ℝ)^(10:ℕ) ≤ exp 1^(10:ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 10
     linarith [show (2:ℝ)^(10:ℕ)=1024 by norm_num]
    rwa [← Real.exp_nat_mul,show ((10:ℕ) : ℝ)*1=10 by norm_num] at h5
   linarith
  linarith
 have hlogm_nn : 0 ≤ log (P.m₁ : ℝ):=by linarith
 have hmd_pos : 1 ≤ P.m₁ - P.d:=by omega
 have hF0_pos : (0:ℝ)<(F0 N : ℝ):=_np.mpr (F0_pos hN2)
 set LHS : ℝ:=((commonMul N P*(2^(3*N)*N^(2*(kp + fL + fR))*(P.m₁ + P.r₁ + P.wL+1)^((P.q - P.r₁ - kp)*a)*(P.m₁ - P.d)^kept * P.m₁ ^ (a^2 - omitA - kept)) : ℕ) : ℝ)
 have hLHS_pos : 0 < LHS:=by
  dsimp [LHS,commonMul]; push_cast; positivity
 rw [← Real.log_le_log_iff hLHS_pos (by positivity),_lm (by positivity) hF0_pos.ne', Real.log_rpow hNpos]
 have ha1 : 1 ≤ a:=Nat.one_le_cast.mp (show (1:ℝ)≤(a:ℝ) by linarith only [ha_ge,hN100k])
 have hlog_LHS:=log_LHS_base_le P hNpos hLpos hm1 hd_lt hr1_q hc1_q hm1_N ha1
  hvalid.2.1 hvalid.2.2 ha_eq
 dsimp only at hlog_LHS
 have hlogm_le : log (P.m₁ : ℝ) ≤ L :=
  _le (_np.mpr hm1) (Nat.cast_le.mpr hm1_N.le)
 have hsave:=log_base_save_gd_le P hNpos hLpos (by linarith only [hN100k]) hD hd_lt hm1_D
  hvalid.1 hvalid.2.1 hvalid.2.2 ha_ge ha_le hlogm_ge hlogm_le
 dsimp only at hsave
 have hkept_or_g : 4/5*(N:ℝ)^2≤(kept : ℝ) ∨ (N:ℝ)/25≤(P.g : ℝ):=by
  by_cases hfg : (fL : ℝ)≤(N:ℝ)/20∧(fR : ℝ)≤(N:ℝ)/20
  ·left
   have hbd_s : (bd : ℝ)≤(N:ℝ)/400:=by
    have hd_r : (P.d : ℝ)≤(P.m₁ : ℝ):=Nat.cast_le.mpr hd_lt.le
    have h1 : (N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
     div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
    have hbd_r : (bd : ℝ)=2*(P.d : ℝ)+1:=by simp [bd]
    linarith only [hd_r,hm1_D,h1,hN100k,hbd_r]
   have h1 : 9/10*(N:ℝ)≤((a - bd - fL : ℕ) : ℝ):=by
    have e1 : bd ≤ a:=Nat.cast_le.mp (show (bd : ℝ)≤(a:ℝ) by
     linarith only [hbd_s,ha_ge,hNpos])
    have e2 : fL ≤ a - bd:=Nat.cast_le.mp (show (fL : ℝ)≤((a - bd : ℕ) : ℝ) by
     rw [Nat.cast_sub e1]; linarith only [hfg.1,hbd_s,ha_ge,hNpos])
    rw [Nat.cast_sub e2,Nat.cast_sub e1]; linarith only [hfg.1,hbd_s,ha_ge]
   have h2 : 9/10*(N:ℝ)≤((a - bd - fR : ℕ) : ℝ):=by
    have e1 : bd ≤ a:=Nat.cast_le.mp (show (bd : ℝ)≤(a:ℝ) by
     linarith only [hbd_s,ha_ge,hNpos])
    have e2 : fR ≤ a - bd:=Nat.cast_le.mp (show (fR : ℝ)≤((a - bd : ℕ) : ℝ) by
     rw [Nat.cast_sub e1]; linarith only [hfg.2,hbd_s,ha_ge,hNpos])
    rw [Nat.cast_sub e2,Nat.cast_sub e1]; linarith only [hfg.2,hbd_s,ha_ge]
   dsimp only [kept]; push_cast
   have hm:=mul_le_mul h1 h2 (by positivity) (by positivity)
   linarith only [hm,sq_nonneg (N:ℝ),
    show 9/10*(N:ℝ)*(9/10*(N:ℝ))=81/100*(N:ℝ)^2 by ring]
  ·right
   have hsr : (fL : ℝ)+(fR : ℝ)≤(P.g : ℝ)+2:=by
    exact_mod_cast (show fL + fR ≤ P.g+2 by dsimp [fL,fR,SmallParams.g]; omega)
   have hgt : (N:ℝ)/20<(fL : ℝ)+(fR : ℝ):=by
    by_cases h1 : (fL : ℝ)≤(N:ℝ)/20
    ·have h2 : (N:ℝ)/20<(fR : ℝ):=lt_of_not_ge fun h2=>hfg ⟨h1,h2⟩
     linarith only [h2,_nc (α := ℝ) fL]
    ·linarith only [not_le.mp h1,_nc (α := ℝ) fR]
   linarith only [hsr,hgt,hN100k]
 have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
 have hq_a : (P.q : ℝ)≤(a:ℝ):=by
  have h1 : (N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
  linarith only [hq_D,h1,ha_ge,hNpos]
 have hov_fixed : 13*(N:ℝ)+18*L+2*(P.m₁ : ℝ)*L≤1/100*(N:ℝ)*L:=by
  have h1 : (P.m₁ : ℝ)≤(N:ℝ)/1000:=hm1_D.trans
   (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
  have c1:=_lr h1 hLpos.le
  have c2:=_ll hL_100k hNpos.le
  have c3 : (18 : ℝ)≤1/1000*(N:ℝ):=by linarith only [hN100k]
  have c4:=_lr c3 hLpos.le
  linarith only [c1,c2,c4,
   show (N:ℝ)/1000*L=1/1000*((N:ℝ)*L) by ring,
   show (N:ℝ)*100000=100000*(N:ℝ) by ring,
   show (N:ℝ)*L=1*((N:ℝ)*L) by ring]
 have hD6 : (1000000 : ℝ)≤(Dε:ℝ):=million_le_Dε
 have hq6 : (P.q : ℝ)≤(N:ℝ)/1000000:=hq_D.trans
  (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
 have hov_g : 2*(P.g : ℝ)*L+2*(P.q : ℝ)*((P.r₁ : ℝ)+(P.c₁ : ℝ))*L ≤
   1/10000*(P.g : ℝ)*(N:ℝ)*L:=by
  have hrc : (P.r₁ : ℝ)+(P.c₁ : ℝ)≤(P.g : ℝ):=by
   dsimp [SmallParams.g]; push_cast
   linarith only [_nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wL,_nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂]
  have h1 : 2*(P.q : ℝ)*((P.r₁ : ℝ)+(P.c₁ : ℝ)) ≤
    2/1000000*(P.g : ℝ)*(N:ℝ):=by
   have hm:=mul_le_mul hq6 hrc (by positivity) (by positivity)
   linarith only [hm,
    show (N:ℝ)/1000000*(P.g : ℝ)=1/1000000*((P.g : ℝ)*(N:ℝ)) by ring]
  have m1:=_lr h1 hLpos.le
  have h2 : (2:ℝ)≤1/20000*(N:ℝ):=by linarith only [hN100k]
  have m2:=_lr h2 (mul_nonneg (_nc (α := ℝ) P.g) hLpos.le)
  linarith only [m1,m2,show (0:ℝ)≤(P.g : ℝ)*(N:ℝ)*L by positivity,
   show 2*((P.g : ℝ)*L)=2*(P.g : ℝ)*L by ring,
   show 1/20000*(N:ℝ)*((P.g : ℝ)*L)=1/20000*(P.g : ℝ)*(N:ℝ)*L by ring]
 have h6d : 6*(P.d : ℝ)*L≤(P.m₁ : ℝ)*(P.d : ℝ)*L:=by
  have h6m : (6:ℝ)≤(P.m₁ : ℝ):=le_trans
   (by rw [le_div_iff₀ (sq_pos_of_pos hLpos)]; linarith only [h10kL_N,sq_nonneg L]) hm1_ge
  exact _lr
   (_lr h6m (_nc (α := ℝ) P.d)) hLpos.le
 have hsave_nn : 0≤((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ)+((min (a^2) omitA : ℕ) : ℝ)*log (P.m₁ : ℝ):=by positivity
 have hkept_nn : 0≤(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=by positivity
 rcases le_or_gt (P.m₁ : ℝ) ((N:ℝ)/(10*L)) with hm_vlo | hm_gt10
 ·exact log_base_caseA_le P hNpos hLpos hL_100k h10kL1 hD hm1 hm1p hd_lt hm1_D hq_D hq_a ha_le
   hm_vlo (hgaps.2.1 P.m₁ hm1 hm_vlo) hsave hkept_or_g hkept_nn
   (by linarith only [hlog_LHS,hov_fixed,hov_g,h6d])
 have hinf_lin:=log_base_inf_lin_le P hLpos hm1p hq6 hq_a ha_le hm_gt10
 set Sav:=((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ)+((min (a^2) omitA : ℕ) : ℝ)*log (P.m₁ : ℝ)+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ)
 have hmaster : log LHS ≤ phi N P.m₁ + 1/100*(N:ℝ)*L+60*(P.q : ℝ)*L+2*(P.q : ℝ)*(P.m₁ : ℝ)*L+5*(P.m₁ : ℝ)*(P.d : ℝ)*L+1/5000*(P.g : ℝ)*(N:ℝ)*L - Sav:=by
  set Sav1:=((P.r₁ : ℝ)+(P.c₁ : ℝ)+((min (P.q - P.r₁) kp : ℕ) : ℝ))*(a:ℝ)*log (P.m₁ : ℝ)+((min (a^2) omitA : ℕ) : ℝ)*log (P.m₁ : ℝ)
  have hSav_eq : Sav = Sav1+(kept : ℝ)*(P.d : ℝ)/(P.m₁ : ℝ):=rfl
  have he1 : (2*(P.g : ℝ)+6*(P.d : ℝ)+18)*L =
    2*(P.g : ℝ)*L+6*(P.d : ℝ)*L+18*L:=by ring
  have he2 : 2*(P.m₁ : ℝ)*(2*(P.d : ℝ)+1)*L =
    4*(P.m₁ : ℝ)*(P.d : ℝ)*L+2*(P.m₁ : ℝ)*L:=by ring
  linarith only [hlog_LHS,hSav_eq,he1,he2,hov_fixed,hov_g,h6d,hinf_lin]
 rcases le_or_gt (5*(N:ℝ)/L) (P.m₁ : ℝ) with hm_vhi | hm_lt5
 ·exact log_base_caseB_le P hNpos hLpos h10kL1 hD hm1p hd_lt hm1_D hq6 hm_vhi hgaps.2.2.2
   (add_nonneg hsave_nn hkept_nn) (by linarith only [hsave,hkept_nn]) hmaster
 exact log_base_caseC_le P hNpos hLpos hL hL_100k h10kL_N h10kL1 hN100k hD hDpos
  hm1 hm1p hm1_N hd_lt hm1_D hq_D hq6 hm_lt5 hgaps.1 hgaps.2.2.1 hsave_nn hsave hkept_or_g
  hmaster hbase
def IsPeakBranch {N : ℕ} (op : Fin N → Fin N → Fin N) : Prop :=
 let A:=maxIndepSet op
 let B₀ := coreB0 op A
 let P:=paramsOf op A
 let L:=log (N:ℝ)
 9/20*(N:ℝ)/L≤(P.m₁ : ℝ)∧(P.m₁ : ℝ)≤11/20*(N:ℝ)/L ∧
 L/10<(P.q : ℝ)∧84*P.g < P.q ∧ Mth * P.g ≤ P.m₁ ∧ 56*P.d < P.q ∧
 (P.q≤14*(setIdL op A).card ∨ P.q≤14*(setLowL op A).card ∨ P.q≤14*(setR2s op A).card ∨ (P.q≤14*(setEl op A).card ∧ ∀ u ∈ setB1d op A,(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth) ∨ (P.q≤14*(setSL op A).card ∧ ∀ u ∈ setB1d op A,(B₀.filter fun b=>op u b = b).card ≤ P.m₁ / Mth) ∨ (∃ u ∈ setB1d op A,P.m₁ / Mth<(B₀.filter fun b=>op u b = b).card))
private lemma log_branch_s6_le {N a tu bd : ℕ} {P : SmallParams} {Base : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hL1 : 100000 ≤ log (N:ℝ))
  (hNL4 : log (N:ℝ)^4≤(N:ℝ))
  (hm1 : 1 ≤ P.m₁) (h2M : 2*(Mth:ℝ)≤(P.m₁ : ℝ))
  (hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hd_le_q : P.d ≤ P.q) (ha_ge : 99/100*(N:ℝ)≤(a:ℝ))
  (hbd_def : bd=2*P.d+1) (htu_def : tu=(a/3 - bd)*(a - bd))
  (hlogBase : log Base ≤ log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ)+5/100*(N:ℝ)*log (N:ℝ)) :
  log Base + log (N:ℝ)+(tu : ℝ)*(log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - log (P.m₁ : ℝ)) ≤
   log (F0 N : ℝ)+1/10*(N:ℝ)*log (N:ℝ):=by
 set L:=log (N:ℝ)
 have hLpos : 0 < L:=by linarith only [hL1]
 have hMpos : (0:ℝ)<(Mth:ℝ):=_np.mpr Mth_pos
 have hDpos : (0:ℝ)<(Dε:ℝ):=_np.mpr Dε_pos'
 have hD1 : (1000 : ℝ)≤(Dε:ℝ):=by
  exact_mod_cast (show 1000 ≤ Dε by unfold Dε; norm_num)
 have hN1000 : (1000 : ℝ)≤(N:ℝ):=by
  have t1 : (1000 : ℝ) ≤ L^2:=by nlinarith only [hL1]
  have t2 : (1:ℝ) ≤ L^2:=by nlinarith only [hL1]
  linarith only [mul_le_mul t1 t2 (by norm_num) (by linarith only [t1]),hNL4,
   show L^2*L^2=L^4 by ring]
 have hbd_sm : (bd : ℝ)≤(N:ℝ)/100:=by
  have hdq : (P.d : ℝ)≤(P.q : ℝ):=by exact_mod_cast hd_le_q
  have hq1 : (P.q : ℝ)≤(N:ℝ)/1000 :=
   hq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD1)
  have hbd_r : (bd : ℝ)=2*(P.d : ℝ)+1:=by rw [hbd_def]; push_cast; ring
  linarith only [hdq,hq1,hN1000,hbd_r]
 have ha3_ge : 32/100*(N:ℝ)≤((a/3 : ℕ) : ℝ):=by
  have h : (a:ℝ)<3*(((a/3 : ℕ) : ℝ)+1):=by
   exact_mod_cast Nat.lt_mul_div_succ a (by norm_num : 0<3)
  linarith only [h,ha_ge,hN1000]
 have htu_ge : 3/10*(N:ℝ)^2≤(tu : ℝ):=by
  have h1 : 31/100*(N:ℝ)≤((a/3 - bd : ℕ) : ℝ):=by
   rw [Nat.cast_sub (Nat.cast_le.mp
    (show (bd : ℝ)≤((a/3 : ℕ) : ℝ) by linarith only [hbd_sm,ha3_ge,hNpos]))]
   linarith only [hbd_sm,ha3_ge]
  have h2 : 98/100*(N:ℝ)≤((a - bd : ℕ) : ℝ):=by
   rw [Nat.cast_sub (Nat.cast_le.mp
    (show (bd : ℝ)≤(a:ℝ) by linarith only [hbd_sm,ha_ge,hNpos]))]
   linarith only [hbd_sm,ha_ge]
  rw [htu_def]; push_cast
  have hm:=mul_le_mul h1 h2 (by positivity) (by linarith only [h1,hNpos])
  linarith only [hm,sq_nonneg (N:ℝ)]
 have hlog_u : log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - log (P.m₁ : ℝ) ≤
   -(1/(2*(Mth:ℝ))):=by
  have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
  have hsub_pos : (0:ℝ)<((P.m₁ - P.m₁ / Mth : ℕ) : ℝ):=_np.mpr (by
   have hM1 : 1 < Mth:=Nat.one_lt_cast.mp (show (1:ℝ)<(Mth:ℝ) by
    by_contra! h
    linarith only [sixty_le_log_Mth,_le hMpos h,Real.log_one])
   have:=Nat.div_lt_self hm1 hM1; omega)
  rw [← _ld hsub_pos.ne' hm1p.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [Nat.cast_sub (Nat.div_le_self P.m₁ Mth),sub_div,div_self hm1p.ne']
  have hlt : (P.m₁ : ℝ)<((P.m₁ / Mth : ℕ) : ℝ)*(Mth:ℝ)+(Mth:ℝ):=by
   exact_mod_cast Nat.lt_div_mul_add (a:=P.m₁) Mth_pos
  have hq : 1/(2*(Mth:ℝ))≤((P.m₁ / Mth : ℕ) : ℝ)/(P.m₁ : ℝ):=by
   rw [div_le_div_iff₀ (by positivity) hm1p]
   linarith only [hlt,h2M]
  linarith only [hq]
 have hsav : (tu : ℝ)*(log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - log (P.m₁ : ℝ)) ≤
   -(3/20)*(N:ℝ)^2/(Mth:ℝ):=by
  have h1:=_ll hlog_u (_nc (α := ℝ) tu)
  have h2:=_lr htu_ge (show (0:ℝ)≤1/(2*(Mth:ℝ)) by positivity)
  linarith only [h1,h2,
   show (tu : ℝ)*(-(1/(2*(Mth:ℝ)))) = -((tu : ℝ)*(1/(2*(Mth:ℝ)))) by ring,
   show 3/10*(N:ℝ)^2*(1/(2*(Mth:ℝ))) =
    3/20*(N:ℝ)^2/(Mth:ℝ) by ring,
   show -(3/20)*(N:ℝ)^2/(Mth:ℝ) = -(3/20*(N:ℝ)^2/(Mth:ℝ)) by ring]
 have hcost : 118/100*(P.q : ℝ)*(N:ℝ)≤3/20*(N:ℝ)^2/(Mth:ℝ):=by
  have h1:=_lr hq_D hNpos.le
  rw [div_mul_eq_mul_div] at h1
  have h1' := _ll h1 (by norm_num : (0:ℝ)≤118/100)
  have h2 : 118/100*((N:ℝ)^2/(Dε:ℝ))≤3/20*(N:ℝ)^2/(Mth:ℝ):=by
   rw [← mul_div_assoc,div_le_div_iff₀ hDpos hMpos]
   have h8 : 800*(Mth:ℝ)≤(Dε:ℝ):=by exact_mod_cast eight_hundred_mul_Mth_le_Dε
   have hm:=_ll h8 (sq_nonneg (N:ℝ))
   linarith only [hm,mul_nonneg (sq_nonneg (N:ℝ)) hMpos.le,
    show (N:ℝ)^2*(800*(Mth:ℝ))=800*((N:ℝ)^2*(Mth:ℝ)) by ring,
    show 118/100*(N:ℝ)^2*(Mth:ℝ) =
     118/100*((N:ℝ)^2*(Mth:ℝ)) by ring,
    show 3/20*(N:ℝ)^2*(Dε:ℝ)=3/20*((N:ℝ)^2*(Dε:ℝ)) by ring]
  linarith only [h1', h2,
   show 118/100*((P.q : ℝ)*(N:ℝ))=118/100*(P.q : ℝ)*(N:ℝ) by ring,
   show 118/100*((N:ℝ)*(N:ℝ)/(Dε:ℝ)) =
    118/100*((N:ℝ)^2/(Dε:ℝ)) by ring]
 have hL_sm : L≤1/100*(N:ℝ)*L:=by
  linarith only [_lr hN1000 hLpos.le,hLpos]
 have hNL_nn : 0≤(N:ℝ)*L:=by positivity
 linarith only [hlogBase,hsav,hcost,hL_sm,hNL_nn,
  show -(3/20)*(N:ℝ)^2/(Mth:ℝ) = -(3/20*(N:ℝ)^2/(Mth:ℝ)) by ring]
private lemma log_branch_base_le {N : ℕ} (P : SmallParams)
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL1 : 100000 ≤ log (N:ℝ)) (hNL4 : log (N:ℝ)^4≤(N:ℝ))
  (hMpos : (0:ℝ)<(Mth:ℝ)) (hD6 : (1000000 : ℝ)≤(Dε:ℝ))
  (hm1 : 1 ≤ P.m₁) (hm1_N : P.m₁ < N)
  (hm_lo : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁ : ℝ))
  (hm_hi : (P.m₁ : ℝ)≤11/20*(N:ℝ)/log (N:ℝ))
  (hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hg_M : Mth * P.g ≤ P.m₁) (hg_lt_q : 84*P.g < P.q) (hd_lt_q : 56*P.d < P.q)
  (ha_eq : ((N - P.m₁ - P.q : ℕ) : ℝ)=(N:ℝ) - (P.m₁ : ℝ) - (P.q : ℝ))
  (ha_le : ((N - P.m₁ - P.q : ℕ) : ℝ)≤(N:ℝ)) :
  let L:=log (N:ℝ)
  let a:=N - P.m₁ - P.q
  let pL:=P.m₁ + P.r₁ + P.wL+1
  log (((commonMul N P : ℝ)*((pL : ℝ)^((P.q - P.r₁)*a))*((P.m₁ : ℝ)^(a^2)))) ≤
   log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ)+5/100*(N:ℝ)*L:=by
 intro L a pL
 set Base : ℝ :=
  (commonMul N P : ℝ)*((pL : ℝ)^((P.q - P.r₁)*a))*((P.m₁ : ℝ)^(a^2))
 have hm1_pos : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
 have hpL_pos : (0:ℝ)<(pL : ℝ):=by dsimp [pL]; positivity
 dsimp [Base,commonMul]; push_cast
 repeat rw [_lm (by positivity) (by positivity)]
 simp only [Real.log_pow]
 have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
 have hphi : ((P.q : ℝ)^2+((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)+((P.q - P.r₁ : ℕ) : ℝ)*(a:ℝ)+(a:ℝ)^2)*log (P.m₁ : ℝ) ≤
   log (F0 N : ℝ):=by
  refine le_trans ?_ (phi_le_log_F0 hm1 hm1_N)
  dsimp [phi]; rw [Nat.cast_sub hm1_N.le,ha_eq]
  refine _lr ?_ (_ln (Nat.one_le_cast.mpr hm1))
  have h1 : ((P.q - P.c₁ : ℕ) : ℝ)≤(P.q : ℝ):=by exact_mod_cast Nat.sub_le P.q P.c₁
  have h2 : ((P.q - P.r₁ : ℕ) : ℝ)≤(P.q : ℝ):=by exact_mod_cast Nat.sub_le P.q P.r₁
  nlinarith [_nc (α := ℝ) a]
 have hl1 : log ((P.m₁ : ℝ)+(P.g : ℝ)+2) ≤
   log (P.m₁ : ℝ)+((P.g : ℝ)+2)/(P.m₁ : ℝ):=by
  simpa [add_assoc] using log_add_le hm1p (x:=(P.g : ℝ)+2) (by positivity)
 have hl2 : log ((P.m₁ : ℝ)+(P.c₁ : ℝ)+(P.wR : ℝ)+1) ≤
   log (P.m₁ : ℝ)+((P.g : ℝ)+2)/(P.m₁ : ℝ):=by
  have h0 : log ((P.m₁ : ℝ)+(P.c₁ : ℝ)+(P.wR : ℝ)+1) ≤
    log (P.m₁ : ℝ)+((P.c₁ : ℝ)+(P.wR : ℝ)+1)/(P.m₁ : ℝ):=by
   rw [show (P.m₁ : ℝ)+(P.c₁ : ℝ)+(P.wR : ℝ)+1 =
    (P.m₁ : ℝ)+((P.c₁ : ℝ)+(P.wR : ℝ)+1) by ring]
   exact log_add_le hm1p (x:=(P.c₁ : ℝ)+(P.wR : ℝ)+1) (by positivity)
  refine h0.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hm1p.le))
  dsimp [SmallParams.g]; push_cast; linarith [_nc (α :=
   ℝ) P.r₁, _nc (α := ℝ) P.r₂p,
   _nc (α := ℝ) P.wL,_nc (α := ℝ) P.w₂]
 have hl3 : log (pL : ℝ) ≤ log (P.m₁ : ℝ)+((P.g : ℝ)+2)/(P.m₁ : ℝ):=by
  have : (pL : ℝ)=(P.m₁ : ℝ)+((P.r₁ : ℝ)+(P.wL : ℝ)+1):=by simp [pL,add_assoc]
  rw [this]
  refine (log_add_le hm1p (x:=(P.r₁ : ℝ)+(P.wL : ℝ)+1) (by positivity)).trans
   (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hm1p.le))
  dsimp [SmallParams.g]; push_cast; linarith [_nc (α :=
   ℝ) P.c₁, _nc (α := ℝ) P.r₂p,
   _nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂]
 have hg_div : ((P.g : ℝ)+2)/(P.m₁ : ℝ)≤1/1000+2/(P.m₁ : ℝ):=by
  rw [add_div]; refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ hm1p]
  have h1 : (Mth:ℝ)*(P.g : ℝ)≤(P.m₁ : ℝ):=by exact_mod_cast hg_M
  have h2 : (1000 : ℝ)≤(Mth:ℝ):=by
   by_contra hlt; push Not at hlt
   have t1 : log (Mth:ℝ) ≤ log 1000:=_le hMpos hlt.le
   have t2 : log (1000 : ℝ)<30:=by
    rw [show (1000 : ℝ)=(10:ℝ)^(3:ℕ) by norm_num,Real.log_pow]; push_cast
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
   linarith only [t1,t2,sixty_le_log_Mth]
  have hm:=_lr h2 (_nc (α := ℝ) P.g)
  linarith only [h1,hm]
 have hinf : ((P.q : ℝ)^2+((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)+((P.q - P.r₁ : ℕ) : ℝ)*(a:ℝ))*(((P.g : ℝ)+2)/(P.m₁ : ℝ)) ≤
   2/100*(P.q : ℝ)*(N:ℝ):=by
  have h1 : (P.q : ℝ)^2+((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)+((P.q - P.r₁ : ℕ) : ℝ)*(a:ℝ)≤3*(P.q : ℝ)*(N:ℝ):=by
   have c1 : ((P.q - P.c₁ : ℕ) : ℝ)≤(P.q : ℝ):=by exact_mod_cast Nat.sub_le P.q P.c₁
   have c2 : ((P.q - P.r₁ : ℕ) : ℝ)≤(P.q : ℝ):=by exact_mod_cast Nat.sub_le P.q P.r₁
   have c3 : (P.q : ℝ)≤(N:ℝ) :=
    hq_D.trans (div_le_self hNpos.le (by linarith only [hD6]))
   have hq_nn : (0:ℝ)≤(P.q : ℝ):=_nc (α := ℝ) P.q
   have ha_nn : (0:ℝ)≤(a:ℝ):=_nc (α := ℝ) a
   have p1 : (P.q : ℝ)^2≤(P.q : ℝ)*(N:ℝ):=by
    simpa only [sq] using _ll c3 hq_nn
   have p2 : ((P.q - P.c₁ : ℕ) : ℝ)*(a:ℝ)≤(P.q : ℝ)*(N:ℝ) :=
    mul_le_mul c1 ha_le ha_nn hq_nn
   have p3 : ((P.q - P.r₁ : ℕ) : ℝ)*(a:ℝ)≤(P.q : ℝ)*(N:ℝ) :=
    mul_le_mul c2 ha_le ha_nn hq_nn
   linarith only [p1,p2,p3]
  have h2 : 2/(P.m₁ : ℝ)≤5*L/(N:ℝ):=by
   rw [div_le_div_iff₀ hm1p hNpos]
   have h0 : 9/20*(N:ℝ)≤(P.m₁ : ℝ)*L:=(div_le_iff₀ hLpos).mp hm_lo
   have he : 5*L*(P.m₁ : ℝ)=5*((P.m₁ : ℝ)*L):=by ring
   linarith only [h0,he]
  have h3 : 5*L/(N:ℝ)≤1/1000:=by
   rw [div_le_iff₀ hNpos]
   have hL3 : (5000 : ℝ) ≤ L^3:=by
    have hL2 : (5000 : ℝ) ≤ L^2:=by nlinarith only [hL1]
    have hm:=_lr hL2 hLpos.le
    have heq3 : L^2*L = L^3:=by ring
    linarith only [hm,heq3,hL1]
   have hm:=_lr hL3 hLpos.le
   have heq4 : L^3*L = L^4:=by ring
   linarith only [hm,heq4,hNL4]
  have h4 : ((P.g : ℝ)+2)/(P.m₁ : ℝ)≤2/1000:=by
   linarith only [hg_div,h2,h3]
  calc
   _≤(3*(P.q : ℝ)*(N:ℝ))*(2/1000) :=
     mul_le_mul h1 h4 (by positivity) (by positivity)
   _≤2/100*(P.q : ℝ)*(N:ℝ):=by
     have hqn : 0≤(P.q : ℝ)*(N:ℝ):=by positivity
     linarith only [hqn]
 have hm1L : (P.m₁ : ℝ)*L≤11/20*(N:ℝ):=(le_div_iff₀ hLpos).mp hm_hi
 have h2qm : 2*(P.q : ℝ)*(P.m₁ : ℝ)*L≤110/100*(P.q : ℝ)*(N:ℝ):=by
  have hm:=_ll hm1L (_nc (α := ℝ) P.q)
  linarith only [hm,
   show (P.q : ℝ)*((P.m₁ : ℝ)*L)=(P.q : ℝ)*(P.m₁ : ℝ)*L by ring,
   show (P.q : ℝ)*(11/20*(N:ℝ))=11/20*((P.q : ℝ)*(N:ℝ)) by ring]
 have h4md : 4*(P.m₁ : ℝ)*(P.d : ℝ)*L≤4/100*(P.q : ℝ)*(N:ℝ):=by
  have hdq : 56*(P.d : ℝ)≤(P.q : ℝ):=by exact_mod_cast hd_lt_q.le
  have hm:=_ll hm1L (_nc (α := ℝ) P.d)
  have hqN:=_lr hdq hNpos.le
  have hqn : 0≤(P.q : ℝ)*(N:ℝ):=by positivity
  linarith only [hm,hqN,hqn,
   show (P.d : ℝ)*((P.m₁ : ℝ)*L)=(P.m₁ : ℝ)*(P.d : ℝ)*L by ring,
   show (P.d : ℝ)*(11/20*(N:ℝ))=11/20*((P.d : ℝ)*(N:ℝ)) by ring,
   show 56*(P.d : ℝ)*(N:ℝ)=56*((P.d : ℝ)*(N:ℝ)) by ring,
   show (P.q : ℝ)*(N:ℝ)=1*((P.q : ℝ)*(N:ℝ)) by ring]
 have h2qrc : 2*(P.q : ℝ)*((P.r₁ : ℝ)+(P.c₁ : ℝ))*L≤1/100*(P.q : ℝ)*(N:ℝ):=by
  have hrc : (P.r₁ : ℝ)+(P.c₁ : ℝ)≤(P.g : ℝ):=by
   dsimp [SmallParams.g]; push_cast; linarith [_nc (α :=
    ℝ) P.r₂p,_nc (α := ℝ) P.wL,
    _nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂]
  have hgM : (Mth:ℝ)*(P.g : ℝ)≤(P.m₁ : ℝ):=by exact_mod_cast hg_M
  have hgL : (P.g : ℝ)*L≤1/1000*(N:ℝ):=by
   have h2 : (1000 : ℝ)≤(Mth:ℝ):=by
    by_contra hlt; push Not at hlt
    have t1 : log (1000 : ℝ)<30:=by
     rw [show (1000 : ℝ)=(10:ℝ)^(3:ℕ) by norm_num,Real.log_pow]; push_cast
     linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    linarith only [t1,sixty_le_log_Mth,_le hMpos hlt.le]
   have hm1 : 1000*(P.g : ℝ)≤(P.m₁ : ℝ) :=
    (_lr h2 (_nc (α := ℝ) P.g)).trans hgM
   have hm2:=_lr hm1 hLpos.le
   linarith only [hm2,hm1L,hNpos,
    show 1000*(P.g : ℝ)*L=1000*((P.g : ℝ)*L) by ring]
  have hrcL : ((P.r₁ : ℝ)+(P.c₁ : ℝ))*L≤1/1000*(N:ℝ) :=
   (_lr hrc hLpos.le).trans hgL
  have hqm:=_ll hrcL (_nc (α := ℝ) P.q)
  have hqn : 0≤(P.q : ℝ)*(N:ℝ):=by positivity
  linarith only [hqm,hqn,
   show (P.q : ℝ)*(((P.r₁ : ℝ)+(P.c₁ : ℝ))*L) =
    (P.q : ℝ)*((P.r₁ : ℝ)+(P.c₁ : ℝ))*L by ring,
   show (P.q : ℝ)*(1/1000*(N:ℝ))=1/1000*((P.q : ℝ)*(N:ℝ)) by ring]
 have hlin_ov : 10*(N:ℝ)*log 2+(2*((P.r₁ : ℝ)+(P.c₁ : ℝ))+6*((P.d : ℝ)+1)+2*(P.m₁ : ℝ))*L ≤
   5/100*(N:ℝ)*L+1/100*(P.q : ℝ)*(N:ℝ):=by
  have hrc : (P.r₁ : ℝ)+(P.c₁ : ℝ)≤(P.q : ℝ):=by
   have : P.r₁ + P.c₁ ≤ P.g:=by dsimp [SmallParams.g]; omega
   exact_mod_cast (show P.r₁ + P.c₁ ≤ P.q by omega)
  have hdq : (P.d : ℝ)≤(P.q : ℝ):=by exact_mod_cast (show P.d ≤ P.q by omega)
  have h800L : 800*L≤(N:ℝ):=by
   have h1 : (800 : ℝ) ≤ L^3:=by
    have t : (800 : ℝ) ≤ L^2:=by nlinarith only [hL1]
    linarith only [_lr t hLpos.le,hL1,
     show L^2*L = L^3 by ring]
   linarith only [_lr h1 hLpos.le,hNL4,
    show L^3*L = L^4 by ring]
  have hqL : 8*(P.q : ℝ)*L≤1/100*(P.q : ℝ)*(N:ℝ):=by
   have hm:=_ll h800L (_nc (α := ℝ) P.q)
   linarith only [hm,
    show (P.q : ℝ)*(800*L)=800*((P.q : ℝ)*L) by ring]
  have h1 : (2*((P.r₁ : ℝ)+(P.c₁ : ℝ))+6*(P.d : ℝ))*L≤8*(P.q : ℝ)*L :=
   _lr (by linarith only [hrc,hdq]) hLpos.le
  have h2 : 10*(N:ℝ)*log 2+6*L+2*(P.m₁ : ℝ)*L ≤
    5/100*(N:ℝ)*L:=by
   have t1 : 10*(N:ℝ)*log 2≤10*(N:ℝ):=by
    simpa only [mul_one] using
     _ll hlog2.le (show 0≤10*(N:ℝ) by positivity)
   have t2 : 12*(N:ℝ)≤4/100*(N:ℝ)*L:=by
    linarith only [_ll
     (show (300 : ℝ) ≤ L by linarith only [hL1]) hNpos.le]
   have t3 : 6*L≤1/100*(N:ℝ)*L:=by
    nlinarith only [h800L,hL1]
   linarith only [t1,t2,t3,hm1L]
  linarith only [h1,h2,hqL]
 have m1:=_ll hl1 (sq_nonneg (P.q : ℝ))
 have m2:=_ll hl2 (show 0≤((P.q -
  P.c₁ : ℕ) : ℝ)*(a:ℝ) by positivity)
 have m3:=_ll hl3 (show 0≤((P.q -
  P.r₁ : ℕ) : ℝ)*(a:ℝ) by positivity)
 push_cast at m1 m2 m3 ⊢
 have hdef : log (N:ℝ)=L:=rfl
 linarith only [hlin_ov,h2qm,h2qrc,h4md,hinf,m1,m2,m3,hphi,hdef]
private lemma log_branch_s4_le {N : ℕ} (P : SmallParams) {k a : ℕ} {Base : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ)) (hMpos : (0:ℝ)<(Mth:ℝ))
  (hm1_M : 100*(Mth:ℝ)≤(P.m₁ : ℝ)) (hg_M : Mth * P.g ≤ P.m₁)
  (hk_ge : (P.q : ℝ)/14≤(k:ℝ)) (ha_ge : 99/100*(N:ℝ)≤(a:ℝ))
  (h2N_kL : (N:ℝ)*log 2+(k:ℝ)*log (N:ℝ) ≤
   1/100*(N:ℝ)*log (N:ℝ)+1/100*(P.q : ℝ)*(N:ℝ))
  (hlog_ratio58 : ∀ u : ℝ,0 < u → u≤3*(P.m₁ : ℝ)/(Mth:ℝ) →
   log u - log ((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ) ≤ -58)
  (hlogBase : log Base ≤ log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ)+5/100*(N:ℝ)*log (N:ℝ)) :
  log Base+(N:ℝ)*log 2+(k:ℝ)*log (N:ℝ)+(k:ℝ)*(a:ℝ)*(log (((P.m₁ / Mth : ℕ) : ℝ)+(P.r₁ : ℝ)+(P.wL : ℝ)+1) -
     log ((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ)) ≤
   log (F0 N : ℝ)+1/10*(N:ℝ)*log (N:ℝ):=by
 have hrat58 : log (((P.m₁ / Mth : ℕ) : ℝ)+(P.r₁ : ℝ)+(P.wL : ℝ)+1) -
   log ((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ) ≤ -58:=by
  refine hlog_ratio58 _ (by positivity) ?_
  rw [le_div_iff₀ hMpos]
  have h1 : ((P.m₁ / Mth : ℕ) : ℝ)*(Mth:ℝ)≤(P.m₁ : ℝ):=by
   exact_mod_cast Nat.div_mul_le_self P.m₁ Mth
  have hgM : (Mth:ℝ)*(P.g : ℝ)≤(P.m₁ : ℝ):=by exact_mod_cast hg_M
  have hrg : (P.r₁ : ℝ)+(P.wL : ℝ)≤(P.g : ℝ):=by
   dsimp [SmallParams.g]; push_cast
   linarith only [_nc (α := ℝ) P.c₁, _nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂]
  have hrgM:=_ll hrg hMpos.le
  linarith only [h1,hgM,hrgM,hm1_M,hMpos,
   show ((P.m₁ / Mth : ℕ) : ℝ)*(Mth:ℝ)=(Mth:ℝ)*((P.m₁ / Mth : ℕ) : ℝ) by ring]
 have hsav:=_ll hrat58 (show 0≤(k:ℝ)*(a:ℝ) by positivity)
 have hka : (P.q : ℝ)/14*(99/100*(N:ℝ))≤(k:ℝ)*(a:ℝ) :=
  mul_le_mul hk_ge ha_ge (by positivity) (_nc (α := ℝ) k)
 linarith only [hlogBase,h2N_kL,hsav,hka,mul_nonneg hNpos.le hLpos.le,
  show (0:ℝ)≤(P.q : ℝ)*(N:ℝ) by positivity]
private lemma log_branch_s5_le {N : ℕ} (P : SmallParams) {k a : ℕ} {Base : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ)) (hMpos : (0:ℝ)<(Mth:ℝ))
  (hm1 : 1 ≤ P.m₁) (hm1_M : 100*(Mth:ℝ)≤(P.m₁ : ℝ))
  (hk_ge : (P.q : ℝ)/14≤(k:ℝ)) (ha_ge : 99/100*(N:ℝ)≤(a:ℝ))
  (h2N_kL : (N:ℝ)*log 2+(k:ℝ)*log (N:ℝ) ≤
   1/100*(N:ℝ)*log (N:ℝ)+1/100*(P.q : ℝ)*(N:ℝ))
  (hlogBase : log Base ≤ log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ)+5/100*(N:ℝ)*log (N:ℝ)) :
  log Base+(N:ℝ)*log 2+(k:ℝ)*log (N:ℝ)+(k:ℝ)*(a:ℝ)*(log (((max 1 (P.m₁ / Mth) : ℕ) : ℝ)) - log (P.m₁ : ℝ)) ≤
   log (F0 N : ℝ)+1/10*(N:ℝ)*log (N:ℝ):=by
 have hrat58 : log (((max 1 (P.m₁ / Mth) : ℕ) : ℝ)) - log (P.m₁ : ℝ) ≤ -58:=by
  have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
  rw [← _ld (by positivity) hm1p.ne']
  have h1 : (((max 1 (P.m₁ / Mth) : ℕ) : ℝ))/(P.m₁ : ℝ)≤2/(Mth:ℝ):=by
   rw [div_le_div_iff₀ hm1p hMpos]
   have hge1 : 1 ≤ P.m₁ / Mth:=(Nat.le_div_iff_mul_le Mth_pos).mpr
    (Nat.cast_le.mp (show ((1*Mth : ℕ) : ℝ)≤(P.m₁ : ℝ) by
     push_cast; linarith only [hm1_M,hMpos]))
   rw [max_eq_right hge1]
   have hd : ((P.m₁ / Mth : ℕ) : ℝ)*(Mth:ℝ)≤(P.m₁ : ℝ):=by
    exact_mod_cast Nat.div_mul_le_self P.m₁ Mth
   linarith only [hd,hm1p]
  refine (_le (by positivity) h1).trans ?_
  rw [_ld (by norm_num) hMpos.ne']
  have hl2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith only [sixty_le_log_Mth,hl2]
 have hsav:=_ll hrat58 (show 0≤(k:ℝ)*(a:ℝ) by positivity)
 have hka : (P.q : ℝ)/14*(99/100*(N:ℝ))≤(k:ℝ)*(a:ℝ) :=
  mul_le_mul hk_ge ha_ge (by positivity) (_nc (α := ℝ) k)
 linarith only [hlogBase,h2N_kL,hsav,hka,mul_nonneg hNpos.le hLpos.le,
  show (0:ℝ)≤(P.q : ℝ)*(N:ℝ) by positivity]
private lemma card_branch_s456_le {N : ℕ} (P : SmallParams)
  (S4 S5 S6 : Finset (Fin N → Fin N → Fin N))
  (hN1 : 1 ≤ N) (hNpos : (0:ℝ)<(N:ℝ))
  (hL1 : 100000 ≤ log (N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ)) (hNL4 : log (N:ℝ)^4≤(N:ℝ))
  (hMpos : (0:ℝ)<(Mth:ℝ)) (hD6 : (1000000 : ℝ)≤(Dε:ℝ))
  (hm1 : 1 ≤ P.m₁) (hm1_M : 100*(Mth:ℝ)≤(P.m₁ : ℝ))
  (hm_lo : 9/20*(N:ℝ)/log (N:ℝ)≤(P.m₁ : ℝ))
  (hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ))
  (hg_M : Mth * P.g ≤ P.m₁) (hd_lt_q : 56*P.d < P.q)
  (ha_ge : 99/100*(N:ℝ)≤((N - P.m₁ - P.q : ℕ) : ℝ))
  (ha3 : 3 ≤ N - P.m₁ - P.q)
  (hk_ge : (P.q : ℝ)/14≤(((P.q+13)/14 : ℕ) : ℝ))
  (hk_le_q : (P.q+13)/14 ≤ P.q)
  (hk_le_qr : (P.q+13)/14 ≤ P.q - P.r₁)
  (h2N_kL : (N:ℝ)*log 2+(((P.q+13)/14 : ℕ) : ℝ)*log (N:ℝ) ≤
   1/100*(N:ℝ)*log (N:ℝ)+1/100*(P.q : ℝ)*(N:ℝ))
  (hlogBase : log ((commonMul N P : ℝ)*(((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ)^((P.q - P.r₁)*(N - P.m₁ - P.q)))*((P.m₁ : ℝ)^((N - P.m₁ - P.q)^2))) ≤
   log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ) +
   5/100*(N:ℝ)*log (N:ℝ))
  (hc4 : ∀ op ∈ S4,Assoc op ∧ IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op)=P)
  (hc5 : ∀ op ∈ S5,Assoc op ∧ IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op)=P)
  (hc6 : ∀ op ∈ S6,Assoc op ∧ IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op)=P)
  (hf4 : ∀ op ∈ S4,P.q≤14*(setEl op (maxIndepSet op)).card ∧ ∀ u ∈ setB1d op (maxIndepSet op),((coreB0 op (maxIndepSet op)).filter fun b=>op u b = b).card ≤ P.m₁ / Mth)
  (hf5 : ∀ op ∈ S5,P.q≤14*(setSL op (maxIndepSet op)).card ∧ ∀ u ∈ setB1d op (maxIndepSet op),((coreB0 op (maxIndepSet op)).filter fun b=>op u b = b).card ≤ P.m₁ / Mth)
  (hf6 : ∀ op ∈ S6, ∃ u ∈ setB1d op (maxIndepSet op),P.m₁ / Mth<((coreB0 op (maxIndepSet op)).filter fun b=>op u b = b).card) :
  let Tgt:=exp (log (F0 N : ℝ)+1/10*(N:ℝ)*log (N:ℝ))
  (S4.card : ℝ) ≤ Tgt∧(S5.card : ℝ) ≤ Tgt∧(S6.card : ℝ) ≤ Tgt:=by
 intro Tgt
 set L:=log (N:ℝ)
 set a:=N - P.m₁ - P.q
 set k:=(P.q+13)/14
 set pL:=P.m₁ + P.r₁ + P.wL+1
 set Base : ℝ:=(commonMul N P : ℝ)*(pL : ℝ)^((P.q - P.r₁)*a)*(P.m₁ : ℝ)^(a^2)
 have hpL_ge : P.m₁ ≤ pL:=by omega
 have hpL_pos : (0:ℝ)<(pL : ℝ):=by positivity
 have hTgt_goal : ∀ x : ℝ,0 < x → log x ≤ log (F0 N : ℝ)+1/10*(N:ℝ)*L →
   x ≤ Tgt:=fun x hx h=>(Real.log_le_iff_le_exp hx).mp h
 have hlog_ratio58 : ∀ u : ℝ,0 < u → u≤3*(P.m₁ : ℝ)/(Mth:ℝ) →
   log u - log ((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ) ≤ -58:=fun u hu hle=>by
  have he : ((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ)=(pL : ℝ):=rfl
  rw [he,← _ld hu.ne' hpL_pos.ne']
  have h1 : u/(pL : ℝ)≤3/(Mth:ℝ):=by
   calc
    u/(pL : ℝ) ≤ u/(P.m₁ : ℝ) :=
      div_le_div_of_nonneg_left hu.le (_np.mpr hm1) (Nat.cast_le.mpr hpL_ge)
    _≤(3*(P.m₁ : ℝ)/(Mth:ℝ))/(P.m₁ : ℝ) :=
      div_le_div_of_nonneg_right hle (_nc (α := ℝ) _)
    _=3/(Mth:ℝ):=by
      have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1; field_simp
  refine (_le (by positivity) h1).trans ?_
  rw [_ld (by norm_num) hMpos.ne']
  linarith only [sixty_le_log_Mth,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
 have hb4 : (S4.card : ℝ) ≤ Tgt:=by
  have hn:=card_le_commonMul_mul hN1 P S4 maxIndepSet hc4 _
   fun F A _ _ _ _ _ _ _ _ hFS hFA hcf =>
    fiber_el_le hN1 hcf fun op hop=>by
     have h:=hf4 op (hFS hop); rwa [hFA op hop,(hcf.mem op hop).2.2.1] at h
  refine (Nat.cast_le.mpr hn).trans (hTgt_goal _ (by dsimp [commonMul]; push_cast; positivity) ?_)
  have heq : log (((commonMul N P*(2^N * N ^ k*(P.m₁ / Mth + P.r₁ + P.wL+1)^(k * a)*pL^((P.q - P.r₁ - k)*a)*P.m₁ ^ (a^2)) : ℕ) : ℝ)) =
    log Base+(N:ℝ)*log 2+(k:ℝ)*L +
    (k:ℝ)*(a:ℝ)*(log (((P.m₁ / Mth : ℕ) : ℝ)+(P.r₁ : ℝ)+(P.wL : ℝ)+1) -
      log (pL : ℝ)):=by
   have hcm : (0:ℝ)<(commonMul N P : ℝ):=by dsimp [commonMul]; push_cast; positivity
   have _:=hcm
   dsimp only [Base]; push_cast
   repeat rw [_lm (by positivity) (by positivity)]
   simp only [Real.log_pow,Nat.cast_mul]; rw [Nat.cast_sub hk_le_qr]; ring
  rw [heq]
  exact log_branch_s4_le P hNpos hLpos hMpos hm1_M hg_M hk_ge ha_ge h2N_kL hlog_ratio58 hlogBase
 have hb5 : (S5.card : ℝ) ≤ Tgt:=by
  have hn:=card_le_commonMul_mul hN1 P S5 maxIndepSet hc5 _
   fun F A _ _ _ _ _ _ _ _ hFS hFA hcf =>
    fiber_sL_le hN1 hm1 hcf fun op hop=>by
     have h:=hf5 op (hFS hop); rwa [hFA op hop,(hcf.mem op hop).2.2.1] at h
  refine (Nat.cast_le.mpr hn).trans (hTgt_goal _ (by dsimp [commonMul]; push_cast; positivity) ?_)
  have hka_a2 : k * a ≤ a^2:=by
   rw [sq]; refine Nat.mul_le_mul_right a (hk_le_q.trans ?_)
   have h1 : (N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
    div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith only [hD6])
   exact Nat.cast_le.mp (show (P.q : ℝ)≤(a:ℝ) by linarith only [hq_D,h1,ha_ge,hNpos])
  have _ : 1 ≤ max 1 (P.m₁ / Mth):=le_max_left _ _
  have heq : log (((commonMul N P*(2^N * N ^ k * pL^((P.q - P.r₁)*a)*(max 1 (P.m₁ / Mth))^(k * a)*P.m₁ ^ (a^2 - k * a)) : ℕ) : ℝ)) =
    log Base+(N:ℝ)*log 2+(k:ℝ)*L +
    (k:ℝ)*(a:ℝ)*(log (((max 1 (P.m₁ / Mth) : ℕ) : ℝ)) - log (P.m₁ : ℝ)):=by
   have hcm : (0:ℝ)<(commonMul N P : ℝ):=by dsimp [commonMul]; push_cast; positivity
   have _:=hcm
   dsimp only [Base]; push_cast
   repeat rw [_lm (by positivity) (by positivity)]
   simp only [Real.log_pow]; rw [Nat.cast_sub hka_a2]; push_cast; ring
  rw [heq]
  exact log_branch_s5_le P hNpos hLpos hMpos hm1 hm1_M hk_ge ha_ge h2N_kL hlogBase
 have hb6 : (S6.card : ℝ) ≤ Tgt:=by
  have hn:=card_le_commonMul_mul hN1 P S6 maxIndepSet hc6 _
   fun F A _ _ _ _ _ _ _ _ hFS hFA hcf =>
    fiber_ustar_le hN1 hm1 ha3 hcf fun op hop=>by
     have h:=hf6 op (hFS hop); rwa [hFA op hop,(hcf.mem op hop).2.2.1] at h
  set bd:=2*P.d+1
  set tu:=(a/3 - bd)*(a - bd)
  have htu_a2 : tu ≤ a^2:=by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have _ : 1 ≤ P.m₁ - P.m₁ / Mth:=by
   have hM1 : 1 < Mth:=Nat.one_lt_cast.mp (show (1:ℝ)<(Mth:ℝ) by
    by_contra! h
    linarith only [sixty_le_log_Mth,_le hMpos h,Real.log_one])
   have:=Nat.div_lt_self hm1 hM1; omega
  refine (Nat.cast_le.mpr hn).trans (hTgt_goal _ (by dsimp [commonMul]; push_cast; positivity) ?_)
  have heq : log (((commonMul N P*(N * pL^((P.q - P.r₁)*a)*(P.m₁ - P.m₁ / Mth)^tu * P.m₁ ^ (a^2 - tu)) : ℕ) : ℝ)) =
    log Base + L +
    (tu : ℝ)*(log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - log (P.m₁ : ℝ)):=by
   have hcm : (0:ℝ)<(commonMul N P : ℝ):=by dsimp [commonMul]; push_cast; positivity
   have _:=hcm
   dsimp only [Base]; push_cast
   repeat rw [_lm (by positivity) (by positivity)]
   simp only [Real.log_pow]; rw [Nat.cast_sub htu_a2]; push_cast; ring
  rw [heq]
  refine log_branch_s6_le hNpos hL1 hNL4 hm1 ?_ hq_D (by omega) ha_ge rfl rfl hlogBase
  have h1 : 9/20*L^3≤(P.m₁ : ℝ):=by
   have t:=(div_le_iff₀ hLpos).mp hm_lo
   have t2 : 9/20*L^4≤9/20*(N:ℝ):=by linarith only [hNL4]
   exact (mul_le_mul_iff_left₀ hLpos).mp (by
    linarith only [t,t2,show 9/20*L^3*L=9/20*L^4 by ring])
  have h2 : 2*(Mth:ℝ)≤9/20*L^3:=by
   have t1 : (1:ℝ) ≤ L^2:=by nlinarith only [hL1]
   have t2:=_ll t1 hLpos.le
   linarith only [t2,hL,hMpos,show L * L^2=L^3 by ring]
  linarith only [h1,h2]
 exact ⟨hb4,hb5,hb6⟩
private lemma card_branch_s13_le {N : ℕ} (P : SmallParams)
  (S1 S3 : Finset (Fin N → Fin N → Fin N))
  (hN1 : 1 ≤ N) (hNpos : (0:ℝ)<(N:ℝ)) (hm1 : 1 ≤ P.m₁)
  (hL1 : 100000 ≤ log (N:ℝ)) (hLpos : 0 < log (N:ℝ))
  (ha_le : ((N - P.m₁ - P.q : ℕ) : ℝ)≤(N:ℝ))
  (ha3 : 3 ≤ N - P.m₁ - P.q)
  (ha3_ge : 32/100*(N:ℝ)≤(((N - P.m₁ - P.q)/3 : ℕ) : ℝ))
  (hk_ge : (P.q : ℝ)/14≤(((P.q+13)/14 : ℕ) : ℝ))
  (hk_le_qr : (P.q+13)/14 ≤ P.q - P.r₁)
  (hlog_pL_ge : log (N:ℝ)/2 ≤ log ((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ))
  (h2N_kL : (N:ℝ)*log 2+(((P.q+13)/14 : ℕ) : ℝ)*log (N:ℝ) ≤
   1/100*(N:ℝ)*log (N:ℝ)+1/100*(P.q : ℝ)*(N:ℝ))
  (hlogBase : log ((commonMul N P : ℝ)*(((P.m₁ + P.r₁ + P.wL+1 : ℕ) : ℝ)^((P.q - P.r₁)*(N - P.m₁ - P.q)))*((P.m₁ : ℝ)^((N - P.m₁ - P.q)^2))) ≤
   log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ) +
   5/100*(N:ℝ)*log (N:ℝ))
  (hc1 : ∀ op ∈ S1,Assoc op ∧ IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op)=P)
  (hc3 : ∀ op ∈ S3,Assoc op ∧ IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op)=P)
  (hf1 : ∀ op ∈ S1,P.q≤14*(setIdL op (maxIndepSet op)).card)
  (hf3 : ∀ op ∈ S3,P.q≤14*(setR2s op (maxIndepSet op)).card) :
  let Tgt:=exp (log (F0 N : ℝ)+1/10*(N:ℝ)*log (N:ℝ))
  (S1.card : ℝ) ≤ Tgt∧(S3.card : ℝ) ≤ Tgt:=by
 intro Tgt
 set L:=log (N:ℝ)
 set a:=N - P.m₁ - P.q
 set k:=(P.q+13)/14
 set pL:=P.m₁ + P.r₁ + P.wL+1
 set Base : ℝ:=(commonMul N P : ℝ)*(pL : ℝ)^((P.q - P.r₁)*a)*(P.m₁ : ℝ)^(a^2)
 have _ : 1 ≤ P.m₁ := hm1
 have h100N : 100*(N:ℝ)≤((a/3 : ℕ) : ℝ)*log (pL : ℝ):=by
  have m1:=mul_le_mul ha3_ge hlog_pL_ge (by positivity) (by positivity)
  have m2:=_ll hL1 hNpos.le
  linarith only [m1,m2,
   show 32/100*(N:ℝ)*(L/2)=4/25*((N:ℝ)*L) by ring]
 have hb1 : (S1.card : ℝ) ≤ Tgt:=by
  have hn:=card_le_commonMul_mul hN1 P S1 maxIndepSet hc1 _
   fun F A _ _ _ _ _ _ _ _ hFS hFA hcf =>
    fiber_idL_le hcf fun op hop=>hFA op hop ▸ hf1 op (hFS hop)
  refine (Nat.cast_le.mpr hn).trans ((Real.log_le_iff_le_exp
   (by dsimp [commonMul]; push_cast; positivity)).mp ?_)
  have hka3 : k*(a/3)≤(P.q - P.r₁)*a :=
   Nat.mul_le_mul hk_le_qr (Nat.div_le_self a 3)
  have heq : log (((commonMul N P*(2^N*2^(k * a)*pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁ ^ (a^2)) : ℕ) : ℝ)) =
    log Base+(N:ℝ)*log 2+(k:ℝ)*(a:ℝ)*log 2 -
    (k:ℝ)*((a/3 : ℕ) : ℝ)*log (pL : ℝ):=by
   have hcm : (0:ℝ)<(commonMul N P : ℝ):=by dsimp [commonMul]; push_cast; positivity
   have _:=hcm
   dsimp only [Base]; push_cast
   repeat rw [_lm (by positivity) (by positivity)]
   simp only [Real.log_pow]; rw [Nat.cast_sub hka3]; push_cast; ring
  rw [heq]
  have hl2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
  have h1 : (k:ℝ)*(a:ℝ)*log 2≤(k:ℝ)*(N:ℝ):=by
   have m1:=_ll ha_le (_nc (α := ℝ) k)
   have m2:=_ll hl2.le (show 0≤(k:ℝ)*(a:ℝ) by positivity)
   linarith only [m1,m2]
  have h2:=_ll h100N (_nc (α := ℝ) k)
  have h4:=_lr hk_ge hNpos.le
  linarith only [hlogBase,h2N_kL,h1,h2,h4,mul_nonneg (_nc (α := ℝ) k) hLpos.le,mul_nonneg hNpos.le hLpos.le,show (0:ℝ)≤(P.q : ℝ)*(N:ℝ) by positivity,
   show (k:ℝ)*(100*(N:ℝ))=100*((k:ℝ)*(N:ℝ)) by ring,
   show (k:ℝ)*(((a/3 : ℕ) : ℝ)*log (pL : ℝ)) =
    (k:ℝ)*((a/3 : ℕ) : ℝ)*log (pL : ℝ) by ring,
   show (P.q : ℝ)/14*(N:ℝ)=1/14*((P.q : ℝ)*(N:ℝ)) by ring]
 have hb3 : (S3.card : ℝ) ≤ Tgt:=by
  have hn:=card_le_commonMul_mul hN1 P S3 maxIndepSet hc3 _
   fun F A _ _ _ _ _ _ _ _ hFS hFA hcf =>
    fiber_r2s_le hN1 ha3 hcf fun op hop=>hFA op hop ▸ hf3 op (hFS hop)
  refine (Nat.cast_le.mpr hn).trans ((Real.log_le_iff_le_exp
   (by dsimp [commonMul]; push_cast; positivity)).mp ?_)
  set z₀ := (k+2)/3
  have hz_ge : (P.q : ℝ)/42≤(z₀ : ℝ):=by
   have h0 : (k:ℝ)≤3*(z₀ : ℝ):=by exact_mod_cast (show k≤3*z₀ by omega)
   linarith only [h0,hk_ge]
  have hz_k : z₀ ≤ k:=by omega
  have hz_sub : z₀ * (a/3)≤(P.q - P.r₁)*a :=
   Nat.mul_le_mul (hz_k.trans hk_le_qr) (Nat.div_le_self a 3)
  have heq : log (((commonMul N P*(2^N * N ^ z₀ * pL^((P.q - P.r₁)*a - z₀ * (a/3))*P.m₁ ^ (a^2)) : ℕ) : ℝ)) =
    log Base+(N:ℝ)*log 2+(z₀ : ℝ)*L -
    (z₀ : ℝ)*((a/3 : ℕ) : ℝ)*log (pL : ℝ):=by
   have hcm : (0:ℝ)<(commonMul N P : ℝ):=by dsimp [commonMul]; push_cast; positivity
   have _:=hcm
   dsimp only [Base]; push_cast
   repeat rw [_lm (by positivity) (by positivity)]
   simp only [Real.log_pow]; rw [Nat.cast_sub hz_sub]; push_cast; ring
  rw [heq]
  have h2:=_ll h100N (_nc (α := ℝ) z₀)
  have hzl : (z₀ : ℝ)*L≤(k:ℝ)*L :=
   _lr (Nat.cast_le.mpr hz_k) hLpos.le
  have h4:=_lr hz_ge hNpos.le
  linarith only [hlogBase,h2N_kL,h2,hzl,h4,mul_nonneg hNpos.le hLpos.le,
   show (0:ℝ)≤(P.q : ℝ)*(N:ℝ) by positivity,
   show (z₀ : ℝ)*(100*(N:ℝ))=100*((z₀ : ℝ)*(N:ℝ)) by ring,
   show (z₀ : ℝ)*(((a/3 : ℕ) : ℝ)*log (pL : ℝ)) =
    (z₀ : ℝ)*((a/3 : ℕ) : ℝ)*log (pL : ℝ) by ring,
   show (P.q : ℝ)/42*(N:ℝ)=1/42*((P.q : ℝ)*(N:ℝ)) by ring]
 exact ⟨hb1,hb3⟩
private lemma log_branch_s2_le {N k a : ℕ} (P : SmallParams) {Base : ℝ}
  (hNpos : (0:ℝ)<(N:ℝ)) (hLpos : 0 < log (N:ℝ)) (hMpos : (0:ℝ)<(Mth:ℝ))
  (hm1 : 1 ≤ P.m₁) (hm1_M : 100*(Mth:ℝ)≤(P.m₁ : ℝ)) (hg_M : Mth * P.g ≤ P.m₁)
  (ha_le : (a:ℝ)≤(N:ℝ)) (ha3_ge : 32/100*(N:ℝ)≤((a/3 : ℕ) : ℝ))
  (hk_ge : (P.q : ℝ)/14≤(k:ℝ))
  (h2N_kL : (N:ℝ)*log 2+(k:ℝ)*log (N:ℝ) ≤
   1/100*(N:ℝ)*log (N:ℝ)+1/100*(P.q : ℝ)*(N:ℝ))
  (hlogBase : log Base ≤ log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ)+5/100*(N:ℝ)*log (N:ℝ)) :
  let pL:=P.m₁ + P.r₁ + P.wL+1
  log Base+(N:ℝ)*log 2+(k:ℝ)*(a:ℝ)*log 2+(k:ℝ)*((a/3 : ℕ) : ℝ)*(log ((P.r₁ : ℝ)+(P.wL : ℝ)+1) - log (pL : ℝ)) ≤
   log (F0 N : ℝ)+1/10*(N:ℝ)*log (N:ℝ):=by
 intro pL
 set L:=log (N:ℝ)
 have hm1p : (0:ℝ)<(P.m₁ : ℝ):=_np.mpr hm1
 have hpL_ge : P.m₁ ≤ pL:=by omega
 have hpL_pos : (0:ℝ)<(pL : ℝ):=by positivity
 have hlog2_7 : log 2<7/10:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hrat59 : log ((P.r₁ : ℝ)+(P.wL : ℝ)+1) - log (pL : ℝ) ≤ -59:=by
  set u:=(P.r₁ : ℝ)+(P.wL : ℝ)+1
  have hu : 0 < u:=by positivity
  have hle : u≤2*(P.m₁ : ℝ)/(Mth:ℝ):=by
   rw [le_div_iff₀ hMpos]
   have hgM : (Mth:ℝ)*(P.g : ℝ)≤(P.m₁ : ℝ):=by exact_mod_cast hg_M
   have hrg : (P.r₁ : ℝ)+(P.wL : ℝ)≤(P.g : ℝ):=by
    dsimp only [SmallParams.g]; push_cast
    linarith only [_nc (α := ℝ) P.c₁, _nc (α := ℝ) P.r₂p,_nc (α := ℝ) P.wR,_nc (α := ℝ) P.w₂]
   have hrgM:=_ll hrg hMpos.le
   dsimp only [u]; linarith only [hgM,hrgM,hm1_M,hMpos]
  rw [← _ld hu.ne' hpL_pos.ne']
  have h1 : u/(pL : ℝ)≤2/(Mth:ℝ) :=
   (div_le_div_of_nonneg_left hu.le hm1p (Nat.cast_le.mpr hpL_ge)).trans
    ((div_le_div_of_nonneg_right hle hm1p.le).trans (le_of_eq (by field_simp)))
  refine (_le (by positivity) h1).trans ?_
  rw [_ld (by norm_num) hMpos.ne']
  linarith only [sixty_le_log_Mth,hlog2_7]
 have h1:=_ll hrat59
  (show 0≤(k:ℝ)*((a/3 : ℕ) : ℝ) by positivity)
 have h2 : (k:ℝ)*(a:ℝ)*log 2≤7/10*((k:ℝ)*(N:ℝ)):=by
  have m1:=_ll ha_le (_nc (α := ℝ) k)
  have m2:=_ll hlog2_7.le
   (show 0≤(k:ℝ)*(a:ℝ) by positivity)
  linarith only [m1,m2,
   show (k:ℝ)*(a:ℝ)*(7/10)=7/10*((k:ℝ)*(a:ℝ)) by ring]
 have h3 : 59*(32/100)*((k:ℝ)*(N:ℝ)) ≤
   59*((k:ℝ)*((a/3 : ℕ) : ℝ)):=by
  have m:=_ll ha3_ge (_nc (α := ℝ) k)
  linarith only [m,
   show (k:ℝ)*(32/100*(N:ℝ))=32/100*((k:ℝ)*(N:ℝ)) by ring]
 have h4:=_lr hk_ge hNpos.le
 linarith only [hlogBase,h2N_kL,h1,h2,h3,h4,mul_nonneg (_nc (α := ℝ) k) hLpos.le,
  show (0:ℝ)≤(P.q : ℝ)*(N:ℝ) by positivity,mul_nonneg hNpos.le hLpos.le,
  show (P.q : ℝ)/14*(N:ℝ)=1/14*((P.q : ℝ)*(N:ℝ)) by ring]
lemma card_branch_tuple_le {N : ℕ}
  (hL : 100000*(Mth:ℝ) ≤ log (N:ℝ))
  (hNL4 : log (N:ℝ)^4≤(N:ℝ))
  (P : SmallParams) (hm_sm : Dε * (P.m₁ + P.q) ≤ N)
  (S : Finset (Fin N → Fin N → Fin N))
  (hS : ∀ op ∈ S,Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧ paramsOf op (maxIndepSet op)=P ∧ IsPeakBranch op) :
  (S.card : ℝ)≤(N:ℝ)^((N:ℝ)/5)*(F0 N : ℝ):=by
 classical
 by_cases hne : S.card=0
 ·rw [hne,Nat.cast_zero]; positivity
 obtain ⟨op_w,hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
 obtain ⟨_,_,hp_w,hpb_w⟩ := hS op_w hop_w
 dsimp only [IsPeakBranch] at hpb_w; rw [hp_w] at hpb_w
 rcases hpb_w with ⟨hm_lo,hm_hi,hq_gt,hg_lt,hg_M,hd_lt_q,_⟩
 set L:=log (N:ℝ)
 have hMpos : (0:ℝ)<(Mth:ℝ):=_np.mpr Mth_pos
 have hM1 : (1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr Mth_pos
 have hL1 : 100000 ≤ L:=by nlinarith
 have hLpos : 0 < L:=by linarith
 have hNpos : (0:ℝ)<(N:ℝ):=lt_of_lt_of_le (pow_pos hLpos 4) hNL4
 have hN2 : 2 ≤ N:=by
  have h1 : (2:ℝ) ≤ L^2:=by nlinarith
  have h2 : (1:ℝ) ≤ L^2:=by nlinarith
  have h3 : (2:ℝ)*1 ≤ L^2*L^2:=mul_le_mul h1 h2 (by norm_num) (by linarith)
  exact_mod_cast (by linarith : (2:ℝ)≤(N:ℝ))
 have hN1 : 1 ≤ N:=by omega
 have hD6 : (1000000 : ℝ)≤(Dε:ℝ):=million_le_Dε
 have hDpos : (0:ℝ)<(Dε:ℝ):=by linarith
 have hmq_D : (P.m₁ : ℝ)+(P.q : ℝ)≤(N:ℝ)/(Dε:ℝ):=by
  rw [le_div_iff₀ hDpos]; exact_mod_cast (by linarith : (P.m₁ + P.q)*Dε ≤ N)
 have hq_D : (P.q : ℝ)≤(N:ℝ)/(Dε:ℝ):=by linarith [_nc (α := ℝ) P.m₁]
 have hm1_M : 100*(Mth:ℝ)≤(P.m₁ : ℝ):=by
  refine le_trans ?_ hm_lo
  rw [le_div_iff₀ hLpos]
  have h1 : 100*(Mth:ℝ)≤9/20*L^3:=by
   have hLM : 100*(Mth:ℝ) ≤ L:=by linarith
   have hL2 : (10:ℝ) ≤ L^2:=by nlinarith only [hL1]
   have hL3 : 10*L ≤ L^2*L:=_lr hL2 hLpos.le
   have heq3 : L^2*L = L^3:=by ring
   linarith only [hLM,hL3,heq3,hLpos]
  have h2 : 100*(Mth:ℝ)*L≤9/20*L^3*L :=
   _lr h1 hLpos.le
  have h3 : 9/20*L^3*L=9/20*L^4:=by ring
  linarith only [h2,h3,hNL4]
 have hm1 : 1 ≤ P.m₁ := by
  have : (1:ℝ)≤(P.m₁ : ℝ):=by linarith only [hm1_M,hM1]
  exact_mod_cast this
 have hm1_N : P.m₁ < N:=Nat.cast_lt.mp (lt_of_le_of_lt hm_hi
  (by rw [div_lt_iff₀ hLpos]; nlinarith))
 set a:=N - P.m₁ - P.q
 have ha_eq : (a:ℝ)=(N:ℝ) - (P.m₁ : ℝ) - (P.q : ℝ):=by
  have hmqN : P.m₁ + P.q ≤ N:=by
   exact_mod_cast hmq_D.trans (div_le_self hNpos.le (by linarith only [hD6]))
  rw [show a = N - (P.m₁ + P.q) by omega,Nat.cast_sub hmqN]; push_cast; ring
 have ha_ge : 99/100*(N:ℝ)≤(a:ℝ):=by
  have : (N:ℝ)/(Dε:ℝ)≤(N:ℝ)/1000 :=
   div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith)
  linarith
 have ha_le : (a:ℝ)≤(N:ℝ):=by
  linarith [_nc (α := ℝ) P.m₁, _nc (α := ℝ) P.q]
 have ha3 : 3 ≤ a:=by
  have hN10 : (10:ℝ)≤(N:ℝ):=by
   have h1 : (10:ℝ) ≤ L^2:=by nlinarith only [hL1]
   have h2 : (1:ℝ) ≤ L^2:=by nlinarith only [hL1]
   have h3:=mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
   linarith only [h3,hNL4]
  exact_mod_cast (show (3:ℝ)≤(a:ℝ) by linarith only [ha_ge,hN10])
 have hr1_q : P.r₁ ≤ P.q:=by
  rw [← hp_w]; exact _cc (_fs _ _)
 have hc1_q : P.c₁ ≤ P.q:=by
  rw [← hp_w]
  have h0 : (setC1 op_w (maxIndepSet op_w)).card ≤
    (remB1 (flipOp op_w) (maxIndepSet op_w)).card :=
   _cc (_fs _ _)
  rwa [remB1_flipOp] at h0
 set pL:=P.m₁ + P.r₁ + P.wL+1
 have hpL_ge : P.m₁ ≤ pL:=by omega
 have hpL_pos : (0:ℝ)<(pL : ℝ):=by positivity
 set Base : ℝ:=(commonMul N P : ℝ)*(pL : ℝ)^((P.q - P.r₁)*a)*(P.m₁ : ℝ)^(a^2)
 have hBase_pos : 0 < Base:=by dsimp [Base,commonMul]; push_cast; positivity
 have hlogBase : log Base ≤
   log (F0 N : ℝ)+118/100*(P.q : ℝ)*(N:ℝ)+5/100*(N:ℝ)*L :=
  log_branch_base_le P hNpos hLpos hL1 hNL4 hMpos hD6 hm1 hm1_N hm_lo hm_hi hq_D
   hg_M hg_lt hd_lt_q ha_eq ha_le
 let S1:=S.filter fun op=>P.q≤14*(setIdL op (maxIndepSet op)).card
 let S2:=S.filter fun op=>P.q≤14*(setLowL op (maxIndepSet op)).card
 let S3:=S.filter fun op=>P.q≤14*(setR2s op (maxIndepSet op)).card
 let S4:=S.filter fun op=>P.q≤14*(setEl op (maxIndepSet op)).card ∧ ∀ u ∈ setB1d op (maxIndepSet op),((coreB0 op (maxIndepSet op)).filter fun b=>op u b = b).card ≤ P.m₁ / Mth
 let S5:=S.filter fun op=>P.q≤14*(setSL op (maxIndepSet op)).card ∧ ∀ u ∈ setB1d op (maxIndepSet op),((coreB0 op (maxIndepSet op)).filter fun b=>op u b = b).card ≤ P.m₁ / Mth
 let S6:=S.filter fun op => ∃ u ∈ setB1d op (maxIndepSet op),P.m₁ / Mth<((coreB0 op (maxIndepSet op)).filter fun b=>op u b = b).card
 have hcov : S ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6:=fun op hop=>by
  have h6:=(hS op hop).2.2.2.2.2.2.2.2.2
  rw [(hS op hop).2.2.1] at h6
  simp only [S1,S2,S3,S4,S5,S6,_un,_mf]
  rcases h6 with h | h | h | h | h | h
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hop,h⟩))))
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hop,h⟩))))
  ·exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hop,h⟩)))
  ·exact Or.inl (Or.inl (Or.inr ⟨hop,h⟩))
  ·exact Or.inl (Or.inr ⟨hop,h⟩)
  ·exact Or.inr ⟨hop,h⟩
 have hcommon_S : ∀ T : Finset (Fin N → Fin N → Fin N),T ⊆ S →
   ∀ op ∈ T,Assoc op ∧ IsMulIndep op (maxIndepSet op)∧(maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op)=P:=fun T hTS op hop=>by
  obtain ⟨ha,hi,hp,_⟩ := hS op (hTS hop)
  have hAc : (maxIndepSet op).card = a:=by
   have hpart:=card_partition_smallM hi
   have hm1e : (coreB0 op (maxIndepSet op)).card = P.m₁ := congr_arg SmallParams.m₁ hp
   have hqe : (remB1 op (maxIndepSet op)).card = P.q:=congr_arg SmallParams.q hp
   dsimp only [a]; omega
  exact ⟨ha,hi,Finset.card_pos.mp (by omega),hp⟩
 set Tgt : ℝ:=exp (log (F0 N : ℝ)+1/10*(N:ℝ)*L)
 have hTgt_goal : ∀ x : ℝ,0 < x → log x ≤ log (F0 N : ℝ)+1/10*(N:ℝ)*L →
   x ≤ Tgt:=fun x hx h=>(Real.log_le_iff_le_exp hx).mp h
 set k:=(P.q+13)/14
 have hk_ge : (P.q : ℝ)/14≤(k:ℝ):=by
  have : (P.q : ℝ)≤14*(k:ℝ):=by exact_mod_cast (show P.q≤14*k by omega)
  linarith
 have hk_le_q : k ≤ P.q:=by
  have : 14 ≤ P.q:=Nat.cast_le.mp (show (14 : ℝ)≤(P.q : ℝ) by linarith)
  omega
 have hk_le_qr : k ≤ P.q - P.r₁ := by
  have : P.r₁ ≤ P.g:=by dsimp [SmallParams.g]; omega
  have : 14 ≤ P.q:=Nat.cast_le.mp (show (14 : ℝ)≤(P.q : ℝ) by linarith)
  omega
 have h100L_N : 100*L≤(N:ℝ):=by
  have t1 : (100 : ℝ) ≤ L^2:=by nlinarith only [hL1]
  have t2 : L ≤ L^2:=by nlinarith only [hL1]
  have t3:=mul_le_mul t1 t2 (by positivity) (sq_nonneg L)
  linarith only [t3,hNL4,show L^2*L^2=L^4 by ring]
 have ha3_ge : 32/100*(N:ℝ)≤((a/3 : ℕ) : ℝ):=by
  have h0 : (a:ℝ)<3*(((a/3 : ℕ) : ℝ)+1):=by
   exact_mod_cast Nat.lt_mul_div_succ a (by norm_num : 0<3)
  linarith only [h0,ha_ge,h100L_N,hL1]
 have hlog_pL_ge : L/2 ≤ log (pL : ℝ):=by
  refine le_trans ?_ (_le (_np.mpr hm1) (Nat.cast_le.mpr hpL_ge))
  have hsq : (N:ℝ)≤(P.m₁ : ℝ)^2:=by
   have h1 : (N:ℝ)/(3*L)≤(P.m₁ : ℝ):=le_trans
    (by rw [div_le_div_iff₀ (by positivity) hLpos]; nlinarith only [hNpos,hLpos]) hm_lo
   have h9L2 : 9*L^2≤(N:ℝ):=by
    have t1 : (9:ℝ) ≤ L^2:=by nlinarith only [hL1]
    have t2:=_lr t1 (sq_nonneg L)
    linarith only [t2,hNL4,show L^2*L^2=L^4 by ring]
   calc
    (N:ℝ)≤((N:ℝ)/(3*L))^2:=by
      rw [div_pow,le_div_iff₀ (by positivity)]
      have m:=_ll h9L2 hNpos.le
      linarith only [m,show (3*L)^2=9*L^2 by ring,
       show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
    _≤(P.m₁ : ℝ)^2:=pow_le_pow_left₀ (by positivity) h1 2
  have h0:=_le hNpos hsq; rw [Real.log_pow] at h0; push_cast at h0
  linarith only [h0]
 have h2N_kL : (N:ℝ)*log 2+(k:ℝ)*L ≤
   1/100*(N:ℝ)*L+1/100*(P.q : ℝ)*(N:ℝ):=by
  have hk_q : (k:ℝ)≤(P.q : ℝ):=Nat.cast_le.mpr hk_le_q
  have hl2 : log 2<7/10:=lt_trans Real.log_two_lt_d9 (by norm_num)
  nlinarith only [hl2,hk_q,hL1,hNpos,_lp (by norm_num : (1:ℝ)<2),_ll h100L_N (_nc (α := ℝ) k)]
 have hka3_sub : k*(a/3)≤(P.q - P.r₁)*a :=
  Nat.mul_le_mul hk_le_qr (Nat.div_le_self a 3)
 obtain ⟨hb1,hb3⟩ := card_branch_s13_le P S1 S3 hN1 hNpos hm1 hL1 hLpos ha_le ha3 ha3_ge
  hk_ge hk_le_qr (by simpa only [pL,Nat.cast_add,Nat.cast_one] using hlog_pL_ge) h2N_kL
  (by simpa only [Base,pL,a,Nat.cast_add,Nat.cast_one] using hlogBase)
  (hcommon_S S1 (_fs _ _))
  (hcommon_S S3 (_fs _ _))
  (fun _ h=>(_mf.mp h).2)
  (fun _ h=>(_mf.mp h).2)
 have hb2 : (S2.card : ℝ) ≤ Tgt:=by
  have hn:=card_le_commonMul_mul hN1 P S2 maxIndepSet (hcommon_S S2 (_fs _ _))
   _ fun F A _ _ _ _ _ _ _ _ hFS hFA hcf =>
    fiber_lowL_le hcf fun op hop=>hFA op hop ▸ (_mf.mp (hFS hop)).2
  refine (Nat.cast_le.mpr hn).trans (hTgt_goal _ (by dsimp [commonMul]; push_cast; positivity) ?_)
  have heq : log (((commonMul N P*(2^N*2^(k * a)*(P.r₁ + P.wL+1)^(k*(a/3))*pL^((P.q - P.r₁)*a - k*(a/3))*P.m₁ ^ (a^2)) : ℕ) : ℝ)) =
    log Base+(N:ℝ)*log 2+(k:ℝ)*(a:ℝ)*log 2 +
    (k:ℝ)*((a/3 : ℕ) : ℝ)*(log ((P.r₁ : ℝ)+(P.wL : ℝ)+1) - log (pL : ℝ)):=by
   have hcm : (0:ℝ)<(commonMul N P : ℝ):=by dsimp [commonMul]; push_cast; positivity
   have _:=hcm
   dsimp only [Base]; push_cast
   repeat rw [_lm (by positivity) (by positivity)]
   simp only [Real.log_pow]; rw [Nat.cast_sub hka3_sub]; push_cast; ring
  rw [heq]
  have _:=hpL_pos
  exact log_branch_s2_le P hNpos hLpos hMpos hm1 hm1_M hg_M ha_le ha3_ge hk_ge h2N_kL hlogBase
 obtain ⟨hb4,hb5,hb6⟩ := card_branch_s456_le P S4 S5 S6 hN1 hNpos hL1 hLpos hL hNL4 hMpos hD6
  hm1 hm1_M hm_lo hq_D hg_M hd_lt_q ha_ge ha3 hk_ge hk_le_q hk_le_qr h2N_kL
  (by simpa only [Base,pL,a,Nat.cast_add,Nat.cast_one] using hlogBase)
  (hcommon_S S4 (_fs _ _))
  (hcommon_S S5 (_fs _ _))
  (hcommon_S S6 (_fs _ _))
  (fun _ h=>(_mf.mp h).2)
  (fun _ h=>(_mf.mp h).2)
  (fun _ h=>(_mf.mp h).2)
 have hsum : (S.card : ℝ)≤6*Tgt:=by
  have hc:=_cc hcov
  have u1:=_cu (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
  have u2:=_cu (S1 ∪ S2 ∪ S3 ∪ S4) S5
  have u3:=_cu (S1 ∪ S2 ∪ S3) S4
  have u4:=_cu (S1 ∪ S2) S3
  have u5:=_cu S1 S2
  have hnat : S.card ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card:=by omega
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5)
   hb6).trans (le_of_eq (by ring))
 have h6 : (6:ℝ) ≤ exp (1/10*(N:ℝ)*L):=by
  have h10 : (10:ℝ)≤1/10*(N:ℝ)*L:=by
   have t : (100 : ℝ)≤(N:ℝ):=by linarith only [h100L_N,hL1]
   nlinarith only [t,hL1]
  refine le_trans ?_ (Real.exp_le_exp.mpr h10)
  have h1:=Real.exp_one_gt_d9
  have : (6:ℝ) ≤ exp 1^(10:ℕ) :=
   le_trans (by norm_num : (6:ℝ)≤(2:ℝ)^(10:ℕ))
    (pow_le_pow_left₀ (by norm_num) (by linarith) 10)
  rwa [← Real.exp_nat_mul,show ((10:ℕ) : ℝ)*1=10 by norm_num] at this
 have hF0p : (0:ℝ)<(F0 N : ℝ):=_np.mpr (F0_pos hN2)
 calc
  (S.card : ℝ) ≤ exp (1/10*(N:ℝ)*L)*Tgt :=
    hsum.trans (_lr h6 (_ep _).le)
  _ = exp ((N:ℝ)/5*L)*exp (log (F0 N : ℝ)):=by
    dsimp [Tgt]; rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  _=(N:ℝ)^((N:ℝ)/5)*(F0 N : ℝ):=by
    rw [Real.exp_log hF0p,Real.rpow_def_of_pos hNpos,mul_comm L]
private lemma card_smallParams_image_le {N : ℕ} {α : Type*}
  (T : Finset α) (f : α → SmallParams)
  (hb : ∀ o ∈ T,(f o).m₁ ≤ N∧(f o).q ≤ N∧(f o).r₁ ≤ N∧(f o).c₁ ≤ N∧(f o).r₂p ≤ N∧(f o).wL ≤ N∧(f o).wR ≤ N∧(f o).w₂ ≤ N∧(f o).d ≤ N) :
  (T.image f).card≤(N+1)^9:=by
 let g : SmallParams → Fin 9 → Fin (N+1):=fun P i =>
  let v:=match i.1 with
   | 0=>P.m₁ | 1=>P.q | 2=>P.r₁ | 3=>P.c₁ | 4=>P.r₂p
   | 5=>P.wL | 6=>P.wR | 7=>P.w₂ | _=>P.d
  if hv : v < N+1 then ⟨v,hv⟩ else ⟨0,Nat.zero_lt_succ N⟩
 have hinj : Set.InjOn g ((T.image f : Finset SmallParams) : Set SmallParams):=by
  intro P₁ h₁ P₂ h₂ heq
  rcases _mi.mp h₁ with ⟨o₁, ho₁, rfl⟩
  rcases _mi.mp h₂ with ⟨o₂, ho₂, rfl⟩
  rcases hP₁ : f o₁ with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩
  rcases hP₂ : f o₂ with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩
  have b₁ := hb o₁ ho₁; have b₂ := hb o₂ ho₂
  rw [hP₁] at b₁ heq; rw [hP₂] at b₂ heq
  have step : ∀ (k : Fin 9) {u v : ℕ},u ≤ N → v ≤ N →
    (g ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ k =
     if h : u < N+1 then ⟨u,h⟩ else ⟨0,Nat.zero_lt_succ N⟩) →
    (g ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩ k =
     if h : v < N+1 then ⟨v,h⟩ else ⟨0,Nat.zero_lt_succ N⟩) →
    u = v:=fun k {u v} hu hv e₁ e₂ => by
   have hc:=congr_arg Fin.val ((e₁.symm.trans (congr_fun heq k)).trans e₂)
   rwa [dif_pos (Nat.lt_succ_of_le hu),dif_pos (Nat.lt_succ_of_le hv)] at hc
  have e0 : a0=c0:=step 0 b₁.1 b₂.1 rfl rfl
  have e1 : a1=c1:=step 1 b₁.2.1 b₂.2.1 rfl rfl
  have e2 : a2=c2:=step 2 b₁.2.2.1 b₂.2.2.1 rfl rfl
  have e3 : a3=c3:=step 3 b₁.2.2.2.1 b₂.2.2.2.1 rfl rfl
  have e4 : a4=c4:=step 4 b₁.2.2.2.2.1 b₂.2.2.2.2.1 rfl rfl
  have e5 : a5=c5:=step 5 b₁.2.2.2.2.2.1 b₂.2.2.2.2.2.1 rfl rfl
  have e6 : a6=c6:=step 6 b₁.2.2.2.2.2.2.1 b₂.2.2.2.2.2.2.1 rfl rfl
  have e7 : a7=c7:=step 7 b₁.2.2.2.2.2.2.2.1 b₂.2.2.2.2.2.2.2.1 rfl rfl
  have e8 : a8=c8:=step 8 b₁.2.2.2.2.2.2.2.2 b₂.2.2.2.2.2.2.2.2 rfl rfl
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8; rfl
 calc
  (T.image f).card=((T.image f).image g).card:=(Finset.card_image_of_injOn hinj).symm
  _ ≤ Fintype.card (Fin 9 → Fin (N+1)):=Finset.card_le_univ _
  _=(N+1)^9:=by simp
theorem eventually_card_smallM_le : ∀ᶠ N : ℕ in atTop,
  letI:=Classical.decPred fun op : Fin N → Fin N → Fin N =>
   (Dε - 1)*N ≤ Dε * maxIndepCard op
  (((allSemigroups N).filter fun op=>(Dε - 1)*N ≤ Dε * maxIndepCard op).card : ℝ) ≤
   (N:ℝ)^((N:ℝ)/4)*(F0 N : ℝ):=by
 filter_upwards [eventually_log_F0_ge,eventually_phi_gaps,tendsto_log_nat.eventually_gt_atTop (100000*(Mth:ℝ)),tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),(tendsto_pow_log_div_nat 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
  with N hF0_ge hgaps hL hrat hL4
 classical
 dsimp only at hF0_ge hgaps hL hrat hL4 ⊢
 set L:=log (N:ℝ)
 have hM1 : (1:ℝ)≤(Mth:ℝ):=Nat.one_le_cast.mpr Mth_pos
 have hL1 : 100000 ≤ L:=by nlinarith
 have hLpos : 0 < L:=by linarith
 have hNpos : (0:ℝ)<(N:ℝ):=by
  rcases Nat.eq_zero_or_pos N with rfl | h
  ·simp [L] at hL1; linarith
  ·exact _np.mpr h
 have hNL4 : L^4≤(N:ℝ):=by have:=(div_lt_iff₀ hNpos).mp hL4; linarith
 have hN1000 : (1000 : ℝ)≤(N:ℝ):=by
  have h1 : (1000 : ℝ) ≤ L^2:=by nlinarith
  have h2 : (1:ℝ) ≤ L^2:=by nlinarith
  have h3 : (1000 : ℝ)*1 ≤ L^2*L^2:=mul_le_mul h1 h2 (by norm_num) (by linarith)
  linarith
 have hN100 : 100 ≤ N:=by exact_mod_cast (by linarith : (100 : ℝ)≤(N:ℝ))
 set S:=(allSemigroups N).filter fun op=>(Dε - 1)*N ≤ Dε * maxIndepCard op
 let Sbase:=S.filter fun op=>IsBaseTuple N (paramsOf op (maxIndepSet op))
 let Sbr:=S.filter fun op=>IsPeakBranch op
 have hS_cov : S ⊆ Sbase ∪ Sbr ∪ Sbr.image flipOp:=by
  intro op hop
  simp only [_un]
  by_cases hb : IsBaseTuple N (paramsOf op (maxIndepSet op))
  ·left; left; exact _mf.mpr ⟨hop,hb⟩
  by_cases hpb : IsPeakBranch op
  ·left; right; exact _mf.mpr ⟨hop,hpb⟩
  right
  refine _mi.mpr ⟨flipOp op,_mf.mpr ⟨?_, ?_⟩, flipOp_involutive op⟩
  ·rcases _mf.mp hop with ⟨ha,hm⟩
   exact _mf.mpr
    ⟨_mf.mpr ⟨_mu _,assoc_flipOp (_mf.mp ha).2⟩,
     by rwa [maxIndepCard_flipOp]⟩
  ·
   set A:=maxIndepSet op
   set P:=paramsOf op A
   dsimp [IsBaseTuple] at hb; push Not at hb
   rcases hb with ⟨hm_lo,hm_hi,hq_gt,hg_lt,hg_M,hd_lt⟩
   have hA_flip : maxIndepSet (flipOp op)=A:=maxIndepSet_flipOp op
   have hm1_eq : (paramsOf (flipOp op) A).m₁ = P.m₁ := by
    simp [paramsOf,coreB0_flipOp,P]
   have hq_eq : (paramsOf (flipOp op) A).q = P.q:=by simp [paramsOf,remB1_flipOp,P]
   have hd_eq : (paramsOf (flipOp op) A).d = P.d:=by simp [paramsOf,dParam_flipOp,P]
   have hg_le : (paramsOf (flipOp op) A).g≤2*P.g:=gParam_flipOp_le op A
   dsimp only [IsPeakBranch]
   rw [hA_flip,hm1_eq,hq_eq,hd_eq,coreB0_flipOp]
   refine ⟨hm_lo,hm_hi,hq_gt,by omega,le_trans (show Mth*(paramsOf (flipOp op) A).g≤2*Mth * P.g by
     have h0:=Nat.mul_le_mul_left Mth hg_le
     have h1 : Mth*(2*P.g)=2*Mth * P.g:=by ring
     linarith) hg_M,
    hd_lt, ?_⟩
   obtain ⟨hind,hmax⟩ := maxIndepSet_spec op
   have h14:=card_remB1_le_sum14 hind hmax
   change P.q ≤ _ at h14
   have hq1 : 1 ≤ P.q:=by
    rcases Nat.eq_zero_or_pos P.q with h0 | hpos
    ·exfalso; simp [h0] at hq_gt; linarith [show (0:ℝ)≤(N:ℝ)/L^2 by positivity]
    ·exact hpos
   have hnotL : ¬ (P.q≤14*(setIdL op A).card ∨ P.q≤14*(setLowL op A).card ∨ P.q≤14*(setR2s op A).card ∨ (P.q≤14*(setEl op A).card ∧ ∀ u ∈ setB1d op A,((coreB0 op A).filter fun b=>op u b = b).card ≤ P.m₁ / Mth) ∨ (P.q≤14*(setSL op A).card ∧ ∀ u ∈ setB1d op A,((coreB0 op A).filter fun b=>op u b = b).card ≤ P.m₁ / Mth) ∨ (∃ u ∈ setB1d op A,P.m₁ / Mth<((coreB0 op A).filter fun b=>op u b = b).card)) :=
    fun h=>hpb ⟨hm_lo,hm_hi,hq_gt,by linarith only [hg_lt],le_trans (by
     have : 1*(Mth * P.g)≤2*(Mth * P.g):=Nat.mul_le_mul_right _ (by norm_num)
     linarith only [this]) hg_M,hd_lt,h⟩
   have hno_u : ∀ u ∈ setB1d op A,((coreB0 op A).filter fun b=>op u b = b).card ≤ P.m₁ / Mth:=by
    intro u hu; by_contra hgt; push Not at hgt
    exact hnotL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u,hu,hgt⟩)))))
   have hR3 : P.q≤14*(setIdR op A).card ∨ P.q≤14*(setLowR op A).card ∨ P.q≤14*(setSR op A).card:=by
    have hg_def : P.g=(setR1 op A).card+(setC1 op A).card+(setR2p op A).card+(setWL op A).card+(setWR op A).card+(setW2 op A).card:=rfl
    by_contra! hlt
    have : P.q > 14*(setIdL op A).card ∧ P.q > 14*(setLowL op A).card ∧ P.q > 14*(setR2s op A).card ∧ P.q > 14*(setEl op A).card ∧ P.q > 14*(setSL op A).card:=by
     exact ⟨by by_contra h; push Not at h; exact hnotL (Or.inl h),
      by by_contra h; push Not at h; exact hnotL (Or.inr (Or.inl h)),
      by by_contra h; push Not at h; exact hnotL (Or.inr (Or.inr (Or.inl h))),
      by by_contra h; push Not at h; exact hnotL (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hno_u⟩)))),
      by by_contra h; push Not at h; exact hnotL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hno_u⟩)))))⟩
    linarith only [h14,hg_def,hg_lt,hd_lt,hq1,hlt.1,hlt.2.1,hlt.2.2,this.1,this.2.1,this.2.2.1,this.2.2.2.1,this.2.2.2.2]
   rcases hR3 with h | h | h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl h)
   ·by_cases hu' : ∃ u ∈ setB1d (flipOp op) A,P.m₁ / Mth<((coreB0 op A).filter fun b=>flipOp op u b = b).card
    ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu'))))
    ·push Not at hu'
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hu'⟩))))
 have hS_mq : ∀ op ∈ S,let P:=paramsOf op (maxIndepSet op)
   1 ≤ P.m₁ ∧ Dε * (P.m₁ + P.q) ≤ N ∧ P.d < P.m₁ ∧ P.r₁ ≤ P.q ∧ P.c₁ ≤ P.q ∧
   P.r₂p ≤ P.q - P.r₁ ∧ P.wL + P.w₂ ≤ N - P.m₁ - P.q ∧ P.wR ≤ N - P.m₁ - P.q ∧
   (maxIndepSet op).Nonempty:=by
  intro op hop P
  obtain ⟨hi,hmax⟩ := maxIndepSet_spec op
  have hpart:=card_partition_smallM hi
  have hge:=(_mf.mp hop).2
  rw [← hmax] at hge
  have hd1 : 1 ≤ Dε := Dε_pos'
  have hmq : Dε * (P.m₁ + P.q) ≤ N:=by
   have : (Dε - 1)*N + N = Dε * N:=by
    have:=Nat.add_mul (Dε - 1) 1 N
    rw [one_mul,Nat.sub_add_cancel hd1] at this; exact this.symm
   dsimp [P,paramsOf] at *; nlinarith
  have hane : (maxIndepSet op).Nonempty:=Finset.card_pos.mp (by
   have : P.m₁ + P.q < N:=by
    have : 2 ≤ Dε := Nat.cast_le.mp (show (2:ℝ)≤(Dε:ℝ) by linarith [thousand_le_Dε])
    nlinarith
   change (maxIndepSet op).card + P.m₁ + P.q = N at hpart; omega)
  rcases hane with ⟨x₀, hx₀⟩
  have hm1 : 1 ≤ P.m₁ := Finset.card_pos.mpr
   ⟨op x₀ x₀, _mi.mpr ⟨(x₀, x₀),_mp.mpr ⟨hx₀, hx₀⟩, rfl⟩⟩
  have ha_eq : (maxIndepSet op).card = N - P.m₁ - P.q:=by
   change (maxIndepSet op).card + P.m₁ + P.q = N at hpart; omega
  have hr1 : P.r₁ ≤ P.q:=_cc (_fs _ _)
  have hc1 : P.c₁ ≤ P.q:=by
   have h0 : (setC1 op (maxIndepSet op)).card≤(remB1 (flipOp op) (maxIndepSet op)).card :=
    _cc (_fs _ _)
   rw [remB1_flipOp] at h0; exact h0
  have hr2 : P.r₂p ≤ P.q - P.r₁ := by
   have hsub : setR2p op (maxIndepSet op) ⊆ remB1 op (maxIndepSet op) \ setR1 op (maxIndepSet
    op) :=
    (_fs _ _).trans fun u hu=>_ms.mpr
     ⟨(_ms.mp hu).1,
      fun h=>(_ms.mp hu).2 (_ul _ h)⟩
   exact (_cc hsub).trans
    (le_of_eq (_cs (_fs _ _)))
  have hwl2 : P.wL + P.w₂ ≤ N - P.m₁ - P.q:=by
   rw [← ha_eq]
   have hd : Disjoint (setWL op (maxIndepSet op)) (setW2 op (maxIndepSet op)) :=
    _dj.mpr fun y h1 h2 =>
     (_ms.mp (_mf.mp h2).1).2 h1
   change (setWL op (maxIndepSet op)).card+(setW2 op (maxIndepSet op)).card ≤ _
   rw [← Finset.card_union_of_disjoint hd]
   exact _cc (Finset.union_subset (_fs _ _)
    ((_fs _ _).trans _ss))
  have hwr : P.wR ≤ N - P.m₁ - P.q:=ha_eq ▸ _cc (_fs _ _)
  exact ⟨hm1,hmq,dParam_lt_coreB0 ⟨x₀, hx₀⟩, hr1,hc1,hr2,hwl2,hwr,⟨x₀, hx₀⟩⟩
 have himg_9 : ∀ T : Finset (Fin N → Fin N → Fin N),T ⊆ S →
   (T.image fun op=>paramsOf op (maxIndepSet op)).card≤(N+1)^9:=fun T hTS=>by
  refine card_smallParams_image_le T (fun op=>paramsOf op (maxIndepSet op)) fun o ho => ?_
  have b:=hS_mq o (hTS ho)
  have hmq : (paramsOf o (maxIndepSet o)).m₁ + (paramsOf o (maxIndepSet o)).q ≤ N:=by
   have h1 : 1*((paramsOf o (maxIndepSet o)).m₁ + (paramsOf o (maxIndepSet o)).q) ≤
     Dε * ((paramsOf o (maxIndepSet o)).m₁ + (paramsOf o (maxIndepSet o)).q) :=
    Nat.mul_le_mul_right _ Dε_pos'
   simpa only [one_mul] using h1.trans b.2.1
  have hmN : (paramsOf o (maxIndepSet o)).m₁ ≤ N:=le_trans (Nat.le_add_right _ _) hmq
  have hqN : (paramsOf o (maxIndepSet o)).q ≤ N:=le_trans (Nat.le_add_left _ _) hmq
  have haN : N - (paramsOf o (maxIndepSet o)).m₁ - (paramsOf o (maxIndepSet o)).q ≤ N :=
   (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  exact ⟨hmN,hqN,b.2.2.2.1.trans hqN,b.2.2.2.2.1.trans hqN,(b.2.2.2.2.2.1.trans (Nat.sub_le _ _)).trans hqN,(le_trans (Nat.le_add_right _ _) b.2.2.2.2.2.2.1).trans haN,b.2.2.2.2.2.2.2.1.trans haN,(le_trans (Nat.le_add_left _ _) b.2.2.2.2.2.2.1).trans haN,b.2.2.1.le.trans hmN⟩
 set U:=(N:ℝ)^((N:ℝ)/5)*(F0 N : ℝ)
 have hU_ge_F0 : (F0 N : ℝ) ≤ U :=
  le_mul_of_one_le_left (_nc (α :=
   ℝ) _) (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N))
   (by positivity))
 have hSbase_le : (Sbase.card : ℝ)≤((N+1 : ℝ)^9)*U:=by
  rw [Finset.card_eq_sum_card_image (fun op=>paramsOf op (maxIndepSet op)) Sbase,Nat.cast_sum]
  calc
   _ ≤ ∑ _P ∈ Sbase.image (fun op=>paramsOf op (maxIndepSet op)),U:=by
     refine _su fun P hP => ?_
     rcases _mi.mp hP with ⟨op₀, hop₀, rfl⟩
     set P:=paramsOf op₀ (maxIndepSet op₀)
     have hb:=hS_mq op₀ (_mf.mp hop₀).1
     have hPbase : IsBaseTuple N P:=(_mf.mp hop₀).2
     set SP:=Sbase.filter fun op=>paramsOf op (maxIndepSet op)=P
     rcases lt_or_ge (P.m₁ : ℝ) ((N:ℝ)/L^2) with hvs | hge
     ·have h2L_lt : log (2*L) ≤ L/10:=by
       have h1:=Real.log_le_sub_one_of_pos (show 0<(2*L)/100 by positivity)
       have hl100 : log 100<5:=by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h5 : exp 5=(exp 1)^(5:ℕ):=by
         rw [← Real.exp_nat_mul]; norm_num
        have he : (2.7 : ℝ) < exp 1:=by linarith [Real.exp_one_gt_d9]
        rw [h5]; exact lt_trans (by norm_num : (100 : ℝ)<2.7^5)
         (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
       rw [_ld (by positivity) (by norm_num)] at h1
       linarith only [h1,hl100,hL1]
      have herr1 : 4*log (2*L)/L≤1:=by
       rw [div_le_iff₀ hLpos]; linarith
      refine (card_verySmall_m1_le hN100 (by linarith)
       (le_trans (_ll (by linarith) (sq_nonneg _)) hF0_ge)
       P hb.1 hvs hb.2.1 SP fun op hop =>
        ⟨(maxIndepSet_spec op).1,(_mf.mp hop).2⟩).trans hU_ge_F0
     ·have hn:=card_le_commonMul_mul (by omega) P SP maxIndepSet
       (fun op hop=>by
        rcases _mf.mp hop with ⟨hopB,hp⟩
        have hopS:=(_mf.mp hopB).1
        exact ⟨(_mf.mp (_mf.mp hopS).1).2,(maxIndepSet_spec op).1,(hS_mq op hopS).2.2.2.2.2.2.2.2,hp⟩)
       _ fun F _ _ _ _ _ _ _ _ _ _ _ hcf=>fiber_base_le (by omega) hb.1 hcf
      exact (Nat.cast_le.mpr hn).trans
       (log_base_tuple_le hL.le hNL4 hgaps P hb.1 hge hb.2.1 hb.2.2.1 hb.2.2.2.1
        hb.2.2.2.2.1 ⟨hb.2.2.2.2.2.1,hb.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.1⟩ hPbase)
   _=((Sbase.image _).card : ℝ)*U:=by rw [Finset.sum_const,nsmul_eq_mul]
   _≤((N+1 : ℝ)^9)*U:=_lr
     (by exact_mod_cast himg_9 Sbase (_fs _ _)) (by positivity)
 have hSbr_le : (Sbr.card : ℝ)≤((N+1 : ℝ)^9)*U:=by
  rw [Finset.card_eq_sum_card_image (fun op=>paramsOf op (maxIndepSet op)) Sbr,Nat.cast_sum]
  calc
   _ ≤ ∑ _P ∈ Sbr.image (fun op=>paramsOf op (maxIndepSet op)),U:=by
     refine _su fun P hP => ?_
     rcases _mi.mp hP with ⟨op₀, hop₀, rfl⟩
     have hb:=hS_mq op₀ (_mf.mp hop₀).1
     exact card_branch_tuple_le hL.le hNL4 _ hb.2.1 _ fun op hop=>by
      rcases _mf.mp hop with ⟨hopB,hp⟩
      rcases _mf.mp hopB with ⟨hopS,hpb⟩
      exact ⟨(_mf.mp (_mf.mp hopS).1).2,(maxIndepSet_spec op).1,hp,hpb⟩
   _=((Sbr.image _).card : ℝ)*U:=by rw [Finset.sum_const,nsmul_eq_mul]
   _≤((N+1 : ℝ)^9)*U:=_lr
     (by exact_mod_cast himg_9 Sbr (_fs _ _)) (by positivity)
 have htot : (S.card : ℝ)≤3*((N+1 : ℝ)^9)*U:=by
  have hc:=(_cc hS_cov).trans
   ((_cu _ _).trans (Nat.add_le_add (_cu _ _)
    _ci))
  have hr : (S.card : ℝ)≤(Sbase.card : ℝ)+(Sbr.card : ℝ)+(Sbr.card : ℝ):=by
   exact_mod_cast hc
  linarith
 have hpow : 3*((N+1 : ℝ)^9)*(N:ℝ)^((N:ℝ)/5)≤(N:ℝ)^((N:ℝ)/4):=by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by norm_num) (by positivity),Real.log_pow,Real.log_rpow hNpos,Real.log_rpow hNpos]
  push_cast
  have hl1 : log ((N:ℝ)+1)≤2*L:=by
   have h2Nle : (N:ℝ)+1≤2*(N:ℝ):=by linarith only [hN1000]
   refine (_le (by positivity) h2Nle).trans ?_
   rw [_lm (by norm_num) hNpos.ne']
   have hdef : log (N:ℝ)=L:=rfl
   rw [hdef]; linarith only [Real.log_two_lt_d9,hL1]
  have hl3 : log 3<3:=by
   linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h18 : (3:ℝ)+9*(2*L)≤1/20*((N:ℝ)*L):=by
   have hNL : 1000*L≤(N:ℝ)*L:=_lr hN1000 hLpos.le
   linarith only [hNL,hL1]
  have hdef : log (N:ℝ)=L:=rfl
  rw [hdef]; linarith only [hl1,hl3,h18]
 dsimp [U] at htot
 have htot' : (S.card : ℝ) ≤
   (3*((N+1 : ℝ)^9)*(N:ℝ)^((N:ℝ)/5))*(F0 N : ℝ):=by
  linarith only [htot]
 rw [Finset.filter_congr_decidable]
 exact htot'.trans (_lr hpow (_nc (α := ℝ) _))
theorem labelled_semigroups_upper : ∀ᶠ N : ℕ in atTop,((allSemigroups N).card : ℝ)≤(N:ℝ)^((N:ℝ)/3)*(F0 N : ℝ):=by
 filter_upwards [eventually_card_largeM_le_F0,eventually_card_smallM_le,Filter.eventually_ge_atTop 100] with N hlg hsm hN
 have hpart : (allSemigroups N).card =
   ((allSemigroups N).filter fun op=>Dε * maxIndepCard op<(Dε - 1)*N).card +
   ((allSemigroups N).filter fun op=>(Dε - 1)*N ≤ Dε * maxIndepCard op).card:=by
  have:=Finset.card_filter_add_card_filter_not (s:=allSemigroups N)
   (fun op=>Dε * maxIndepCard op<(Dε - 1)*N)
  simpa only [not_lt] using this.symm
 have hcast : ((allSemigroups N).card : ℝ) ≤
   (1+(N:ℝ)^((N:ℝ)/4))*(F0 N : ℝ):=by
  rw [hpart,Nat.cast_add,add_mul,one_mul]
  have hlg' := hlg; have hsm' := hsm
  rw [Finset.filter_congr_decidable] at hlg' hsm'
  exact add_le_add hlg' hsm'
 refine hcast.trans (_lr ?_ (_nc (α := ℝ) _))
 have hNpos : (0:ℝ)<(N:ℝ):=by positivity
 have h1 : (1:ℝ)+(N:ℝ)^((N:ℝ)/4)≤(N:ℝ)*(N:ℝ)^((N:ℝ)/4):=by
  have hr : (1:ℝ)≤(N:ℝ)^((N:ℝ)/4) :=
   Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have hn : (2:ℝ)≤(N:ℝ):=by exact_mod_cast (by omega : 2 ≤ N)
  nlinarith
 refine h1.trans ?_
 rw [← Real.rpow_one_add' hNpos.le (by positivity)]
 refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
 have : (100 : ℝ)≤(N:ℝ):=by exact_mod_cast hN
 linarith
end SmallM
section ReesMinimalIdeal
def opPow {n : ℕ} (op : Fin n → Fin n → Fin n) (u : Fin n) : ℕ → Fin n
 | 0=>u
 | k+1=>op (opPow op u k) u
lemma opPow_add {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op) (u : Fin n) :
  ∀ a b : ℕ,op (opPow op u a) (opPow op u b)=opPow op u (a + b+1)
 | a,0=>rfl
 | a,b+1=>by
  calc
   op (opPow op u a) (op (opPow op u b) u)
    = op (op (opPow op u a) (opPow op u b)) u:=(ha _ _ _).symm
   _ = op (opPow op u (a + b+1)) u:=by rw [opPow_add ha u a b]
   _ = opPow op u (a+(b+1)+1):=by
     rw [show a+(b+1)+1=(a + b+1)+1 by omega]; rfl
lemma exists_idempotent_pow {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op) (u : Fin n) :
  ∃ k : ℕ,op (opPow op u k) (opPow op u k)=opPow op u k:=by
 obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ=>opPow op u t)
 wlog hlt : i < j generalizing i j
 ·exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
 set p:=j - i
 have hp : 1 ≤ p:=by omega
 have hper : ∀ m ≥ i, ∀ t : ℕ,opPow op u (m + t * p)=opPow op u m:=by
  intro m hm t
  induction t with
  | zero=>simp
  | succ t ih =>
   rw [show m+(t+1)*p = m + t * p + p by ring]
   rcases eq_or_lt_of_le hm with rfl | hgt
   ·rcases t with _ | t
    ·simpa [p,Nat.add_sub_of_le hlt.le] using heq.symm
    ·have htp : 1≤(t+1)*p:=Nat.mul_pos (by omega) hp
     rw [show i+(t+1)*p + p=(i + p)+((t+1)*p - 1)+1 by omega,← opPow_add ha,show i + p = j by omega,← heq,opPow_add ha,
      show i+((t+1)*p - 1)+1=i+(t+1)*p by omega,ih]
   ·rw [show m + t * p + p=(i + p)+(m - i + t * p - 1)+1 by omega,← opPow_add ha,show i + p = j by omega,← heq,opPow_add ha,
     show i+(m - i + t * p - 1)+1=m + t * p by omega,ih]
 refine ⟨(i+1)*p - 1, ?_⟩
 rw [opPow_add ha]
 have hip : i+1≤(i+1)*p:=Nat.le_mul_of_pos_right (i+1) hp
 have h1 : (i+1)*p - 1 ≥ i:=by omega
 have h2 : ((i+1)*p - 1)+((i+1)*p - 1)+1 =
   ((i+1)*p - 1)+(i+1)*p:=by omega
 rw [h2]; exact hper _ h1 (i+1)
lemma opPow_mem {n : ℕ} {op : Fin n → Fin n → Fin n} {I : Finset (Fin n)}
  (hclosed : ∀ x ∈ I, ∀ y ∈ I,op x y ∈ I) {u : Fin n} (hu : u ∈ I) :
  ∀ k : ℕ,opPow op u k ∈ I
 | 0=>hu
 | k+1=>hclosed _ (opPow_mem hclosed hu k) u hu
def IsTwoSidedIdeal {n : ℕ} (op : Fin n → Fin n → Fin n) (I : Finset (Fin n)) : Prop :=
 I.Nonempty ∧ ∀ x ∈ I, ∀ a : Fin n,op a x ∈ I ∧ op x a ∈ I
def IsMinIdeal {n : ℕ} (op : Fin n → Fin n → Fin n) (I : Finset (Fin n)) : Prop :=
 IsTwoSidedIdeal op I ∧ ∀ J : Finset (Fin n),IsTwoSidedIdeal op J → J ⊆ I → J = I
lemma exists_minIdeal {n : ℕ} {op : Fin n → Fin n → Fin n} (hn : 1 ≤ n) :
  ∃ M : Finset (Fin n),IsMinIdeal op M:=by
 classical
 let ideals:=(Finset.univ : Finset (Fin n)).powerset.filter (IsTwoSidedIdeal op)
 have hne : ideals.Nonempty:=⟨Finset.univ,_mf.mpr
  ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,⟨⟨0,hn⟩, _mu _⟩,
   fun _ _ _=>⟨_mu _,_mu _⟩⟩⟩
 obtain ⟨M,hM,hmin⟩ := ideals.exists_min_image Finset.card hne
 refine ⟨M,(_mf.mp hM).2,fun J hJ hJM =>
  Finset.eq_of_subset_of_card_le hJM (hmin J (_mf.mpr
   ⟨Finset.mem_powerset.mpr (Finset.subset_univ J),hJ⟩))⟩
lemma two_le_card_minIdeal {n : ℕ} {op : Fin n → Fin n → Fin n} {M : Finset (Fin n)}
  (_hn : 2 ≤ n) (hM : IsMinIdeal op M) (hno : ¬ HasZero op) : 2 ≤ M.card:=by
 rcases hM.1.1 with ⟨z,hz⟩
 by_contra hlt
 have h1 : M.card=1:=by have:=Finset.card_pos.mpr ⟨z,hz⟩; omega
 obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp h1
 apply hno
 refine ⟨w,fun a => ?_⟩
 have h:=hM.1.2 w (Finset.mem_singleton_self w) a
 exact ⟨Finset.mem_singleton.mp h.1,Finset.mem_singleton.mp h.2⟩
def IsSimpleSemigroup {r : ℕ} (mul : Fin r → Fin r → Fin r) : Prop :=
 Assoc mul ∧ ∀ J : Finset (Fin r),IsTwoSidedIdeal mul J → J = Finset.univ
lemma minIdeal_sandwich {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
  {M : Finset (Fin n)} (hM : IsMinIdeal op M) (_hr : 2 ≤ M.card) (k : Fin n) (hk : k ∈ M) :
  ((M ×ˢ M).image fun p=>op (op p.1 k) p.2)=M:=by
 set J:=(M ×ˢ M).image fun p=>op (op p.1 k) p.2
 have hJM : J ⊆ M:=by
  intro w hw
  rcases _mi.mp hw with ⟨⟨u,v⟩, huv,rfl⟩
  exact (hM.1.2 _ (hM.1.2 k hk u).1 v).2
 refine hM.2 J ⟨⟨op (op k k) k,_mi.mpr
  ⟨(k,k),_mp.mpr ⟨hk,hk⟩, rfl⟩⟩, fun w hw a => ?_⟩ hJM
 rcases _mi.mp hw with ⟨⟨u,v⟩, huv,rfl⟩
 rcases _mp.mp huv with ⟨hu,hv⟩
 refine ⟨_mi.mpr ⟨(op a u,v),_mp.mpr ⟨(hM.1.2 u hu a).1,hv⟩, by rw [ha a u k,ha a (op u k) v]⟩, _mi.mpr ⟨(u,op v a),_mp.mpr ⟨hu,(hM.1.2 v hv a).2⟩, by rw [ha (op u k) v a]⟩⟩
def minRight {n : ℕ} (op : Fin n → Fin n → Fin n) (M : Finset (Fin n)) (k : Fin n) :
  Finset (Fin n) :=
 M.image (op k)
def minLeft {n : ℕ} (op : Fin n → Fin n → Fin n) (M : Finset (Fin n)) (k : Fin n) :
  Finset (Fin n) :=
 M.image (fun u=>op u k)
lemma minRight_structure {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
  {M : Finset (Fin n)} (hM : IsMinIdeal op M) (hr : 2 ≤ M.card) :
  (∀ k ∈ M,minRight op M k ⊆ M ∧ k ∈ minRight op M k) ∧
  (∀ k ∈ M, ∀ x ∈ minRight op M k,minRight op M x = minRight op M k) ∧
  (∀ k ∈ M, ∃ e ∈ minRight op M k,op e e = e ∧ ∀ x ∈ minRight op M k,op e x = x):=by
 have hsub : ∀ k ∈ M,minRight op M k ⊆ M:=fun k hk w hw=>by
  rcases _mi.mp hw with ⟨u,hu,rfl⟩; exact (hM.1.2 k hk u).2
 have htrans : ∀ k ∈ M, ∀ x ∈ minRight op M k,minRight op M x ⊆ minRight op M k:=by
  intro k hk x hx w hw
  rcases _mi.mp hx with ⟨u,hu,rfl⟩
  rcases _mi.mp hw with ⟨v,hv,rfl⟩
  exact _mi.mpr ⟨op u v,(hM.1.2 u hu v).2,(ha k u v).symm⟩
 have hmin : ∀ k ∈ M, ∀ x ∈ minRight op M k,minRight op M x = minRight op M k:=by
  intro k hk x hx
  have hxM : x ∈ M:=hsub k hk hx
  let Rset:=(minRight op M k).image (minRight op M)
  have hRne : Rset.Nonempty:=by
   rcases hM.1.1 with ⟨u,hu⟩
   exact ⟨minRight op M (op k u),_mi.mpr
    ⟨op k u,_mi.mpr ⟨u,hu,rfl⟩, rfl⟩⟩
  let allR:=M.image (minRight op M)
  obtain ⟨R₀, hR₀, hR₀_min⟩ := allR.exists_min_image Finset.card
   (let ⟨u,hu⟩ := hM.1.1; ⟨_,_mi.mpr ⟨u,hu,rfl⟩⟩)
  rcases _mi.mp hR₀ with ⟨y₀, hy₀, rfl⟩
  have hy₀_min : ∀ z ∈ minRight op M y₀, minRight op M z = minRight op M y₀ := fun z hz =>
   Finset.eq_of_subset_of_card_le (htrans y₀ hy₀ z hz)
    (hR₀_min _ (_mi.mpr ⟨z,hsub y₀ hy₀ hz,rfl⟩))
  have hshift : ∀ a ∈ M, ∀ z ∈ minRight op M (op a y₀),minRight op M z = minRight op M (op a y₀):=by
   intro a haM z hz
   rcases _mi.mp hz with ⟨v,hv,rfl⟩
   have hvy : op y₀ v ∈ minRight op M y₀ := _mi.mpr ⟨v,hv,rfl⟩
   have heq:=hy₀_min (op y₀ v) hvy
   refine Finset.Subset.antisymm (htrans _ (hM.1.2 y₀ hy₀ a).1 _ hz) ?_
   intro w hw
   rcases _mi.mp hw with ⟨t,ht,rfl⟩
   have hyt : op y₀ t ∈ minRight op M (op y₀ v):=by
    rw [heq]; exact _mi.mpr ⟨t,ht,rfl⟩
   rcases _mi.mp hyt with ⟨s,hs,hys⟩
   refine _mi.mpr ⟨s,hs, ?_⟩
   calc
    op (op (op a y₀) v) s = op a (op (op y₀ v) s):=by
      rw [ha (op a y₀) v s,ha a y₀ (op v s),← ha y₀ v s]
    _ = op a (op y₀ t):=by rw [hys]
    _ = op (op a y₀) t:=(ha a y₀ t).symm
  have hk_mem : k ∈ (M ×ˢ M).image fun p=>op (op p.1 y₀) p.2:=by
   rw [minIdeal_sandwich ha hM hr y₀ hy₀]; exact hk
  rcases _mi.mp hk_mem with ⟨⟨a,b⟩, hab,hkab⟩
  rcases _mp.mp hab with ⟨haM,hbM⟩
  have hk_in : k ∈ minRight op M (op a y₀) :=
   _mi.mpr ⟨b,hbM,hkab⟩
  have hk_eq : minRight op M k = minRight op M (op a y₀):=hshift a haM k hk_in
  rw [hk_eq] at hx ⊢
  exact hshift a haM x hx
 have hself : ∀ k ∈ M,k ∈ minRight op M k:=by
  intro k hk
  have hk_mem : k ∈ (M ×ˢ M).image fun p=>op (op p.1 k) p.2:=by
   rw [minIdeal_sandwich ha hM hr k hk]; exact hk
  rcases _mi.mp hk_mem with ⟨⟨a,b⟩, hab,hkab⟩
  rcases _mp.mp hab with ⟨haM,hbM⟩
  have hak : op a k ∈ M:=(hM.1.2 k hk a).1
  have hk_in : k ∈ minRight op M (op a k):=_mi.mpr ⟨b,hbM,hkab⟩
  rw [hmin (op a k) hak k hk_in]; exact hk_in
 refine ⟨fun k hk=>⟨hsub k hk,hself k hk⟩, hmin,fun k hk => ?_⟩
 have hclosed : ∀ u ∈ minRight op M k, ∀ v ∈ minRight op M k,op u v ∈ minRight op M k :=
  fun u hu v hv=>htrans k hk u hu (_mi.mpr ⟨v,hsub k hk hv,rfl⟩)
 obtain ⟨t,ht⟩ := exists_idempotent_pow ha k
 set e:=opPow op k t
 have he : e ∈ minRight op M k:=opPow_mem hclosed (hself k hk) t
 refine ⟨e,he,ht,fun x hx => ?_⟩
 rw [← hmin k hk e he] at hx
 rcases _mi.mp hx with ⟨u,_,rfl⟩
 rw [← ha e e u,ht]
lemma minLeft_structure {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
  {M : Finset (Fin n)} (hM : IsMinIdeal op M) (hr : 2 ≤ M.card) :
  (∀ k ∈ M,minLeft op M k ⊆ M ∧ k ∈ minLeft op M k) ∧
  (∀ k ∈ M, ∀ x ∈ minLeft op M k,minLeft op M x = minLeft op M k) ∧
  (∀ k ∈ M, ∃ f ∈ minLeft op M k,op f f = f ∧ ∀ x ∈ minLeft op M k,op x f = x):=by
 let op' : Fin n → Fin n → Fin n:=fun a b=>op b a
 have ha' : Assoc op' := fun a b c=>(ha c b a).symm
 have hI : ∀ J,IsTwoSidedIdeal op' J ↔ IsTwoSidedIdeal op J:=fun J =>
  ⟨fun ⟨hne,h⟩ => ⟨hne,fun x hx a=>(h x hx a).symm⟩,
   fun ⟨hne,h⟩ => ⟨hne,fun x hx a=>(h x hx a).symm⟩⟩
 have hM' : IsMinIdeal op' M :=
  ⟨(hI M).mpr hM.1,fun J hJ=>hM.2 J ((hI J).mp hJ)⟩
 simpa [minLeft,minRight,op'] using minRight_structure ha' hM' hr
lemma action_compression {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
  {M : Finset (Fin n)} (hM : IsMinIdeal op M) (hr : 2 ≤ M.card) :
  ∃ (EL ER : Finset (Fin n)),EL ⊆ M ∧ ER ⊆ M ∧ EL.card + ER.card ≤ M.card+1∧(∀ k ∈ M, ∃ e ∈ EL,op e k = k)∧(∀ k ∈ M, ∃ f ∈ ER,op k f = f → True)∧(∀ k ∈ M, ∃ f ∈ ER,op k f = k):=by
 classical
 obtain ⟨hR1,hR2,hR3⟩ := minRight_structure ha hM hr
 obtain ⟨hL1,hL2,hL3⟩ := minLeft_structure ha hM hr
 let Rfam:=M.image (minRight op M)
 let Lfam:=M.image (minLeft op M)
 have hRe : ∀ R ∈ Rfam, ∃ e ∈ R,e ∈ M ∧ ∀ x ∈ R,op e x = x:=by
  intro R hR
  rcases _mi.mp hR with ⟨k,hk,rfl⟩
  obtain ⟨e,he,_,hid⟩ := hR3 k hk
  exact ⟨e,he,(hR1 k hk).1 he,hid⟩
 have hLf : ∀ L ∈ Lfam, ∃ f ∈ L,f ∈ M ∧ ∀ x ∈ L,op x f = x:=by
  intro L hL
  rcases _mi.mp hL with ⟨k,hk,rfl⟩
  obtain ⟨f,hf,_,hid⟩ := hL3 k hk
  exact ⟨f,hf,(hL1 k hk).1 hf,hid⟩
 let eOf : Finset (Fin n) → Fin n:=fun R=>if h : R ∈ Rfam then (hRe R h).choose else ⟨0,by
  have:=Finset.card_pos.mp (by omega : 0 < M.card); exact Fin.pos this.choose⟩
 let fOf : Finset (Fin n) → Fin n:=fun L=>if h : L ∈ Lfam then (hLf L h).choose else ⟨0,by
  have:=Finset.card_pos.mp (by omega : 0 < M.card); exact Fin.pos this.choose⟩
 let EL:=Rfam.image eOf
 let ER:=Lfam.image fOf
 let meet : Finset (Fin n) × Finset (Fin n) → Fin n:=fun p=>op (eOf p.1) (fOf p.2)
 have hmeet_mem : ∀ p ∈ Rfam ×ˢ Lfam,meet p ∈ p.1 ∧ meet p ∈ p.2 ∧ meet p ∈ M:=by
  intro p hp
  rcases _mp.mp hp with ⟨hR,hL⟩
  have hsR:=(hRe p.1 hR).choose_spec
  have hsL:=(hLf p.2 hL).choose_spec
  have heR : eOf p.1 ∈ p.1:=by simp only [eOf,dif_pos hR]; exact hsR.1
  have heM : eOf p.1 ∈ M:=by simp only [eOf,dif_pos hR]; exact hsR.2.1
  have hfL : fOf p.2 ∈ p.2:=by simp only [fOf,dif_pos hL]; exact hsL.1
  have hfM : fOf p.2 ∈ M:=by simp only [fOf,dif_pos hL]; exact hsL.2.1
  rcases _mi.mp hR with ⟨k₁, hk₁, hk₁eq⟩
  rcases _mi.mp hL with ⟨k₂, hk₂, hk₂eq⟩
  have hmR : meet p ∈ p.1:=by
   rw [← hk₁eq,← hR2 k₁ hk₁ (eOf p.1) (hk₁eq ▸ heR)]
   exact _mi.mpr ⟨fOf p.2,hfM,rfl⟩
  have hmL : meet p ∈ p.2:=by
   rw [← hk₂eq,← hL2 k₂ hk₂ (fOf p.2) (hk₂eq ▸ hfL)]
   exact _mi.mpr ⟨eOf p.1,heM,rfl⟩
  exact ⟨hmR,hmL,(hM.1.2 _ heM _).2⟩
 have hmeet_inj : Set.InjOn meet ((Rfam ×ˢ Lfam : Finset _) : Set _):=by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨hm1R,hm1L,_⟩ := hmeet_mem p₁ hp₁
  obtain ⟨hm2R,hm2L,_⟩ := hmeet_mem p₂ hp₂
  rcases _mp.mp hp₁ with ⟨hR₁, hL₁⟩
  rcases _mp.mp hp₂ with ⟨hR₂, hL₂⟩
  rcases _mi.mp hR₁ with ⟨a₁, ha₁, ea₁⟩
  rcases _mi.mp hR₂ with ⟨a₂, ha₂, ea₂⟩
  rcases _mi.mp hL₁ with ⟨b₁, hb₁, eb₁⟩
  rcases _mi.mp hL₂ with ⟨b₂, hb₂, eb₂⟩
  rw [← ea₁] at hm1R; rw [← ea₂] at hm2R
  rw [← eb₁] at hm1L; rw [← eb₂] at hm2L
  refine Prod.ext ?_ ?_
  ·rw [← ea₁, ← ea₂, ← hR2 a₁ ha₁ _ hm1R,heq,hR2 a₂ ha₂ _ hm2R]
  ·rw [← eb₁, ← eb₂, ← hL2 b₁ hb₁ _ hm1L,heq,hL2 b₂ hb₂ _ hm2L]
 have hab : Rfam.card * Lfam.card ≤ M.card:=by
  calc
   Rfam.card * Lfam.card=(Rfam ×ˢ Lfam).card:=(_cp _ _).symm
   _=((Rfam ×ˢ Lfam).image meet).card:=(Finset.card_image_of_injOn hmeet_inj).symm
   _ ≤ M.card:=_cc fun w hw=>by
     rcases _mi.mp hw with ⟨p,hp,rfl⟩; exact (hmeet_mem p hp).2.2
 have ha_pos : 1 ≤ Rfam.card:=Finset.card_pos.mpr
  (let ⟨k,hk⟩ := hM.1.1; ⟨_,_mi.mpr ⟨k,hk,rfl⟩⟩)
 have hb_pos : 1 ≤ Lfam.card:=Finset.card_pos.mpr
  (let ⟨k,hk⟩ := hM.1.1; ⟨_,_mi.mpr ⟨k,hk,rfl⟩⟩)
 have hsum : EL.card + ER.card ≤ M.card+1:=by
  have h1 : EL.card ≤ Rfam.card:=_ci
  have h2 : ER.card ≤ Lfam.card:=_ci
  have h3 : (Rfam.card - 1)*(Lfam.card - 1) ≥ 0:=Nat.zero_le _
  nlinarith
 refine ⟨EL,ER,
  fun e he=>by
   rcases _mi.mp he with ⟨R,hR,rfl⟩
   simp only [eOf,dif_pos hR]; exact (hRe R hR).choose_spec.2.1,
  fun f hf=>by
   rcases _mi.mp hf with ⟨L,hL,rfl⟩
   simp only [fOf,dif_pos hL]; exact (hLf L hL).choose_spec.2.1,
  hsum,
  fun k hk => ?_,
  fun k hk=>⟨fOf (minLeft op M k),_mi.mpr ⟨_,_mi.mpr ⟨k,hk,rfl⟩, rfl⟩, fun _=>trivial⟩,
  fun k hk => ?_⟩
 ·have hR : minRight op M k ∈ Rfam:=_mi.mpr ⟨k,hk,rfl⟩
  refine ⟨eOf (minRight op M k),_mi.mpr ⟨_,hR,rfl⟩, ?_⟩
  simp only [eOf,dif_pos hR]; exact (hRe _ hR).choose_spec.2.2 k (hR1 k hk).2
 ·have hL : minLeft op M k ∈ Lfam:=_mi.mpr ⟨k,hk,rfl⟩
  refine ⟨fOf (minLeft op M k),_mi.mpr ⟨_,hL,rfl⟩, ?_⟩
  simp only [fOf,dif_pos hL]; exact (hLf _ hL).choose_spec.2.2 k (hL1 k hk).2
lemma exists_small_generating_set (G : Type*) [Group G] [Fintype G] :
  ∃ S : Finset G,S.card ≤ Nat.log 2 (Fintype.card G) ∧ Subgroup.closure (S : Set G) = ⊤ := by
 classical
 have hstep : ∀ (t:ℕ) (S : Finset G),2^S.card≤(Subgroup.closure (S : Set G) : Set G).ncard →
   Fintype.card G - (Subgroup.closure (S : Set G) : Set G).ncard ≤ t →
   ∃ T : Finset G,2^T.card ≤ Fintype.card G ∧ Subgroup.closure (T : Set G) = ⊤ := by
  intro t
  induction t with
  | zero =>
   intro S h2 hrem
   refine ⟨S,h2.trans ?_, ?_⟩
   ·simpa [Nat.card_eq_fintype_card] using
     Set.ncard_le_ncard (Set.subset_univ (Subgroup.closure (S : Set G) : Set G))
      (Set.toFinite _)
   ·by_contra hne
    obtain ⟨g,hg⟩ : ∃ g : G,g ∉ Subgroup.closure (S : Set G):=by
     by_contra! hall; exact hne ((Subgroup.eq_top_iff' _).mpr hall)
    have hlt : (Subgroup.closure (S : Set G) : Set G).ncard <
      (Set.univ : Set G).ncard :=
     Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨Set.subset_univ _,fun h=>hg (by
       have : g ∈ (Set.univ : Set G):=trivial; rwa [← h] at this)⟩) (Set.toFinite _)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hlt; omega
  | succ t ih =>
   intro S h2 hrem
   by_cases htop : Subgroup.closure (S : Set G) = ⊤
   ·refine ⟨S,h2.trans ?_,htop⟩
    simpa [Nat.card_eq_fintype_card] using
     Set.ncard_le_ncard (Set.subset_univ (Subgroup.closure (S : Set G) : Set G))
      (Set.toFinite _)
   ·obtain ⟨g,hg⟩ : ∃ g : G,g ∉ Subgroup.closure (S : Set G):=by
     by_contra! hall; exact htop ((Subgroup.eq_top_iff' _).mpr hall)
    set H:=Subgroup.closure (S : Set G)
    let S' := insert g S
    have hgnot : g ∉ S:=fun h=>hg (Subgroup.subset_closure h)
    set H' := Subgroup.closure (S' : Set G)
    have hHH' : (H : Set G) ⊆ (H' : Set G) :=
     Subgroup.closure_mono (by simp [S', Set.subset_insert])
    have hgH' : g ∈ H' := Subgroup.subset_closure (by simp [S'])
    have hcoset : ((fun x=>x * g) '' (H : Set G)) ⊆ (H' : Set G):=by
     rintro _ ⟨x,hx,rfl⟩; exact H'.mul_mem (hHH' hx) hgH'
    have hdisj : Disjoint (H : Set G) ((fun x=>x * g) '' (H : Set G)):=by
     rw [Set.disjoint_left]
     rintro _ hy ⟨x,hx,rfl⟩
     exact hg (by simpa using H.mul_mem (H.inv_mem hx) hy)
    have hcard2 : 2*(H : Set G).ncard≤(H' : Set G).ncard:=by
     have hunion:=Set.ncard_le_ncard (Set.union_subset hHH' hcoset) (Set.toFinite _)
     rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),Set.ncard_image_of_injective _ (mul_left_injective g)] at hunion
     omega
    have hpos : 1≤(H : Set G).ncard :=
     Set.ncard_pos (Set.toFinite _) |>.mpr ⟨1,H.one_mem⟩
    refine ih S' (by rw [Finset.card_insert_of_notMem hgnot,pow_succ']; linarith) (by
     have hgt : (H : Set G).ncard+1≤(H' : Set G).ncard:=by linarith
     have hle : (H' : Set G).ncard ≤ Fintype.card G:=by
      simpa [Nat.card_eq_fintype_card] using
       Set.ncard_le_ncard (Set.subset_univ (H' : Set G)) (Set.toFinite _)
     have hrem' : Fintype.card G - (H : Set G).ncard ≤ t+1:=hrem
     change Fintype.card G - (H' : Set G).ncard ≤ t
     omega)
 obtain ⟨T,h2T,htop⟩ := hstep (Fintype.card G) ∅
  (by rw [Finset.card_empty,pow_zero]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨1,Subgroup.one_mem _⟩) (by omega)
 exact ⟨T,Nat.le_log_of_pow_le (by norm_num) h2T,htop⟩
noncomputable def simpleCount (r:ℕ) : ℕ :=
 letI:=Classical.decPred (@IsSimpleSemigroup r)
 ((Finset.univ : Finset (Fin r → Fin r → Fin r)).filter IsSimpleSemigroup).card
lemma simpleCount_le {r : ℕ} (hr : 2 ≤ r) :
  simpleCount r ≤ r^(r*(Nat.log 2 r+8)):=by
 classical
 set gmax:=Nat.log 2 r
 set S:=(Finset.univ : Finset (Fin r → Fin r → Fin r)).filter IsSimpleSemigroup
 let Key:=Fin r × (Fin gmax → Fin r) × (Fin gmax → Fin r → Fin r) ×
  (Fin r → Fin r) × (Fin r → Fin r) × (Fin r → Fin r) × (Fin r → Fin r)
 have hcode : ∀ mul ∈ S, ∃ key : Key,
   let (e₀, gen,gm,u,h,v,sand):=key
   (∀ t x,gm t x = mul (gen t) x) ∧
   (∀ x,(∃ k,h k = x) → mul e₀ x = x ∧ ∃ l : List (Fin gmax),l.foldr (fun t acc=>mul (gen t) acc) e₀ = x) ∧
   (∀ k,mul (mul (u k) (h k)) (v k)=k) ∧
   (∀ i j x,(∃ k,u k = i) → (∃ k,v k = j) → (∃ k,h k = x) →
    ∀ k', u k' = i → h k' = x → v k' = j → mul (mul i x) j = k') ∧
   (∀ i j x,(∃ k,u k = i) → (∃ k,v k = j) → (∃ k,h k = x) →
    ∃ k,u k = i ∧ h k = x ∧ v k = j) ∧
   (∀ x y,(∃ k,h k = x) → (∃ k,h k = y) → ∃ k,h k = mul x y) ∧
   (∃ k,h k = e₀) ∧
   (∀ k,sand k = mul (v k) (u k)) ∧
   (∀ k₁ k₂, ∃ k,h k = mul (v k₁) (u k₂)):=by
  intro mul hmul
  have hsim : IsSimpleSemigroup mul:=(_mf.mp hmul).2
  have ha : Assoc mul:=hsim.1
  have hM : IsMinIdeal mul Finset.univ :=
   ⟨⟨⟨⟨0,by omega⟩, _mu _⟩, fun _ _ _=>⟨_mu _,_mu _⟩⟩,
    fun J hJ _=>hsim.2 J hJ⟩
  have hr' : 2≤(Finset.univ : Finset (Fin r)).card:=by simpa
  obtain ⟨hR1,hR2,hR3⟩ := minRight_structure ha hM hr'
  obtain ⟨hL1,hL2,hL3⟩ := minLeft_structure ha hM hr'
  let z0 : Fin r:=⟨0,by omega⟩
  obtain ⟨e₀, he₀R,he₀_idem,he₀_left⟩ := hR3 z0 (_mu _)
  set R₀ := minRight mul Finset.univ e₀
  set L₀ := minLeft mul Finset.univ e₀
  have he₀R0 : R₀ = minRight mul Finset.univ z0:=hR2 z0 (_mu _) e₀ he₀R
  have he₀_l : ∀ x ∈ R₀, mul e₀ x = x:=fun x hx=>he₀_left x (he₀R0 ▸ hx)
  have he₀_r : ∀ x ∈ L₀, mul x e₀ = x:=by
   intro x hx
   rcases _mi.mp hx with ⟨w,_,rfl⟩
   rw [ha w e₀ e₀, he₀_idem]
  set H:=R₀ ∩ L₀
  have he₀H : e₀ ∈ H:=_mn.mpr
   ⟨(hR1 e₀ (_mu _)).2,(hL1 e₀ (_mu _)).2⟩
  have hH_mul : ∀ x ∈ H, ∀ y ∈ H,mul x y ∈ H:=by
   intro x hx y hy
   rcases _mn.mp hx with ⟨hxR,_⟩
   rcases _mn.mp hy with ⟨_,hyL⟩
   refine _mn.mpr ⟨?_, ?_⟩
   ·change mul x y ∈ minRight mul Finset.univ e₀
    rw [← hR2 e₀ (_mu _) x hxR]
    exact _mi.mpr ⟨y,_mu _,rfl⟩
   ·change mul x y ∈ minLeft mul Finset.univ e₀
    rw [← hL2 e₀ (_mu _) y hyL]
    exact _mi.mpr ⟨x,_mu _,rfl⟩
  have hH_inv : ∀ x ∈ H, ∃ y ∈ H,mul x y = e₀ ∧ mul y x = e₀ := by
   intro x hx
   rcases _mn.mp hx with ⟨hxR,hxL⟩
   have heR : e₀ ∈ minRight mul Finset.univ x:=by
    rw [hR2 e₀ (_mu _) x hxR]; exact (_mn.mp he₀H).1
   rcases _mi.mp heR with ⟨s,_,hxs⟩
   set y:=mul (mul e₀ s) e₀
   have hyR : y ∈ R₀ := _mi.mpr ⟨mul s e₀, _mu _,(ha _ _ _).symm⟩
   have hyL : y ∈ L₀ := _mi.mpr ⟨mul e₀ s,_mu _,rfl⟩
   have hxy : mul x y = e₀ := by
    calc
     mul x (mul (mul e₀ s) e₀)=mul (mul x e₀) (mul s e₀):=by rw [ha,ha]
     _ = mul x (mul s e₀):=by rw [he₀_r x hxL]
     _ = mul (mul x s) e₀ := (ha x s e₀).symm
     _ = e₀ := by rw [hxs,he₀_idem]
   have hyx_idem : mul (mul y x) (mul y x)=mul y x:=by
    calc
     mul (mul y x) (mul y x)=mul y (mul (mul x y) x):=by rw [ha,← ha x y x]
     _ = mul y (mul e₀ x):=by rw [hxy]
     _ = mul y x:=by rw [he₀_l x hxR]
   have hyxH : mul y x ∈ H:=hH_mul y (_mn.mpr ⟨hyR,hyL⟩) x hx
   have heR2 : e₀ ∈ minRight mul Finset.univ (mul y x):=by
    rw [hR2 e₀ (_mu _) _ (_mn.mp hyxH).1]
    exact (_mn.mp he₀H).1
   rcases _mi.mp heR2 with ⟨z,_,hyxz⟩
   have hyx : mul y x = e₀ := by
    calc
     mul y x = mul (mul y x) e₀ := (he₀_r _ (_mn.mp hyxH).2).symm
     _ = mul (mul y x) (mul (mul y x) z):=by rw [hyxz]
     _ = mul (mul (mul y x) (mul y x)) z:=(ha _ _ _).symm
     _ = mul (mul y x) z:=by rw [hyx_idem]
     _ = e₀ := hyxz
   exact ⟨y,_mn.mpr ⟨hyR,hyL⟩, hxy,hyx⟩
  let invH : {x // x ∈ H} → {x // x ∈ H}:=fun x =>
   ⟨(hH_inv x.1 x.2).choose,(hH_inv x.1 x.2).choose_spec.1⟩
  let grpH : Group {x // x ∈ H} :=
   {mul:=fun a b=>⟨mul a.1 b.1,hH_mul a.1 a.2 b.1 b.2⟩
    one:=⟨e₀, he₀H⟩
    inv:=invH
    mul_assoc:=fun a b c=>Subtype.ext (ha a.1 b.1 c.1)
    one_mul:=fun a=>Subtype.ext (he₀_l a.1 (_mn.mp a.2).1)
    mul_one:=fun a=>Subtype.ext (he₀_r a.1 (_mn.mp a.2).2)
    inv_mul_cancel:=fun a=>Subtype.ext (hH_inv a.1 a.2).choose_spec.2.2 }
  obtain ⟨Sgen,hSgen_c,hSgen_top⟩ := exists_small_generating_set {x // x ∈ H}
  have hH_le : Fintype.card {x // x ∈ H} ≤ r:=by
   simpa using Finset.card_le_univ H
  have hSc : Sgen.card ≤ gmax:=hSgen_c.trans (Nat.log_mono_right hH_le)
  let slist:=Sgen.toList
  let gen : Fin gmax → Fin r:=fun t =>
   if ht : t.1 < slist.length then (slist[t.1]).1 else e₀
  have hgen_mem : ∀ t,gen t ∈ H:=fun t=>by
   dsimp [gen]; split_ifs with ht; exacts [(slist[t.1]).2,he₀H]
  have hpos_word : ∀ g : {x // x ∈ H}, ∃ l : List (Fin gmax),l.foldr (fun t acc=>mul (gen t) acc) e₀ = g.1:=by
   let Msub : Submonoid {x // x ∈ H} :=
    {carrier:={g | ∃ l : List (Fin gmax),l.foldr (fun t acc=>mul (gen t) acc) e₀ = g.1}
     one_mem' := ⟨[],rfl⟩
     mul_mem' := by
      rintro a b ⟨la,hla⟩ ⟨lb,hlb⟩
      refine ⟨la ++ lb, ?_⟩
      induction la generalizing a with
      | nil =>
       change lb.foldr (fun t acc=>mul (gen t) acc) e₀ = mul a.1 b.1
       have ha1 : a.1=e₀ := hla.symm
       rw [hlb,ha1,he₀_l b.1 (_mn.mp b.2).1]
      | cons hd tl ih =>
       have htl_mem : tl.foldr (fun t acc=>mul (gen t) acc) e₀ ∈ H:=by
        clear ih hla
        induction tl with
        | nil=>exact he₀H
        | cons t ts ih2=>exact hH_mul _ (hgen_mem t) _ ih2
       simp only [List.cons_append,List.foldr_cons] at hla ⊢
       have h1 := @ih ⟨_,htl_mem⟩ rfl
       calc
        mul (gen hd) (List.foldr (fun t acc=>mul (gen t) acc) e₀ (tl ++ lb))
         = mul (gen hd) (mul (List.foldr (fun t acc=>mul (gen t) acc) e₀ tl) b.1) :=
           by rw [h1]; rfl
        _ = mul (mul (gen hd) (List.foldr (fun t acc=>mul (gen t) acc) e₀ tl)) b.1 :=
           (ha _ _ _).symm
        _ = mul a.1 b.1:=by rw [hla] }
   have hpow_mem : ∀ s ∈ Msub, ∀ m : ℕ,s ^ m ∈ Msub:=fun s hs m=>Msub.pow_mem hs m
   let Gsub : Subgroup {x // x ∈ H} :=
    {Msub with
     inv_mem' := fun {s} hs=>by
      have hfc : 0 < Fintype.card {x // x ∈ H}:=Fintype.card_pos_iff.mpr ⟨⟨e₀, he₀H⟩⟩
      have hinv : s⁻¹ = s^(Fintype.card {x // x ∈ H} - 1):=by
       apply mul_left_cancel (a:=s)
       rw [mul_inv_cancel,← pow_succ', Nat.sub_add_cancel hfc,pow_card_eq_one]
      rw [hinv]; exact hpow_mem s hs _ }
   have hSsub : (Sgen : Set {x // x ∈ H}) ⊆ Gsub:=by
    intro s hs
    have hsl : s ∈ slist:=Finset.mem_toList.mpr hs
    obtain ⟨idx,hidx,hget⟩ := List.getElem_of_mem hsl
    have hlen : slist.length ≤ gmax:=by simpa [slist] using hSc
    refine ⟨[⟨idx,by omega⟩], ?_⟩
    simp only [List.foldr_cons,List.foldr_nil,gen,dif_pos hidx,hget]
    exact he₀_r s.1 (_mn.mp s.2).2
   have htop : Gsub = ⊤ := top_unique (by
    rw [← hSgen_top]; exact (Subgroup.closure_le Gsub).mpr hSsub)
   exact fun g=>by have : g ∈ (⊤ : Subgroup {x // x ∈ H}):=trivial; rwa [← htop] at this
  let Rfam:=(Finset.univ : Finset (Fin r)).image (minRight mul Finset.univ)
  let Lfam:=(Finset.univ : Finset (Fin r)).image (minLeft mul Finset.univ)
  have hu_ex : ∀ R ∈ Rfam, ∃ u u' : Fin r,u ∈ R ∩ L₀ ∧ u' ∈ R₀ ∧ mul u' u = e₀ ∧ ∀ x ∈ R,mul (mul u u') x = x:=by
   intro R hR
   rcases _mi.mp hR with ⟨k,_,rfl⟩
   obtain ⟨e,he,_,hid⟩ := hR3 k (_mu _)
   set u:=mul e e₀
   have huR : u ∈ minRight mul Finset.univ k:=by
    rw [← hR2 k (_mu _) e he]; exact _mi.mpr ⟨e₀, _mu _,rfl⟩
   have huL : u ∈ L₀ := _mi.mpr ⟨e,_mu _,rfl⟩
   have he0_in : e₀ ∈ minLeft mul Finset.univ u:=by
    rw [hL2 e₀ (_mu _) u huL]; exact (_mn.mp he₀H).2
   rcases _mi.mp he0_in with ⟨w,_,hwu⟩
   set u' := mul e₀ w
   have hu'R : u' ∈ R₀ := _mi.mpr ⟨w,_mu _,rfl⟩
   have hu'u : mul u' u = e₀ := by rw [ha e₀ w u,hwu,he₀_idem]
   have huu'_idem : mul (mul u u') (mul u u')=mul u u' := by
    rw [ha u u' (mul u u'),← ha u' u u', hu'u,he₀_l u' hu'R]
   have huu'_R : mul u u' ∈ minRight mul Finset.univ k:=by
    rw [← hR2 k (_mu _) u huR]; exact _mi.mpr ⟨u', _mu _,rfl⟩
   refine ⟨u,u', _mn.mpr ⟨huR,huL⟩, hu'R,hu'u,fun x hx => ?_⟩
   rw [← hR2 k (_mu _) (mul u u') huu'_R] at hx
   rcases _mi.mp hx with ⟨t,_,rfl⟩
   rw [← ha,huu'_idem]
  have hv_ex : ∀ L ∈ Lfam, ∃ v v' : Fin r,v ∈ R₀ ∩ L ∧ v' ∈ L₀ ∧ mul v v' = e₀ ∧ ∀ x ∈ L,mul x (mul v' v)=x:=by
   intro L hL
   rcases _mi.mp hL with ⟨k,_,rfl⟩
   obtain ⟨f,hf,_,hid⟩ := hL3 k (_mu _)
   set v:=mul e₀ f
   have hvR : v ∈ R₀ := _mi.mpr ⟨f,_mu _,rfl⟩
   have hvL : v ∈ minLeft mul Finset.univ k:=by
    rw [← hL2 k (_mu _) f hf]; exact _mi.mpr ⟨e₀, _mu _,rfl⟩
   have he0_in : e₀ ∈ minRight mul Finset.univ v:=by
    rw [hR2 e₀ (_mu _) v hvR]; exact (_mn.mp he₀H).1
   rcases _mi.mp he0_in with ⟨w,_,hvw⟩
   set v' := mul w e₀
   have hv'L : v' ∈ L₀ := _mi.mpr ⟨w,_mu _,rfl⟩
   have hvv' : mul v v' = e₀ := by rw [← ha v w e₀, hvw,he₀_idem]
   have hv'v_idem : mul (mul v' v) (mul v' v)=mul v' v:=by
    rw [← ha (mul v' v) v' v,ha v' v v', hvv', he₀_r v' hv'L]
   have hv'v_L : mul v' v ∈ minLeft mul Finset.univ k:=by
    rw [← hL2 k (_mu _) v hvL]; exact _mi.mpr ⟨v', _mu _,rfl⟩
   refine ⟨v,v', _mn.mpr ⟨hvR,hvL⟩, hv'L,hvv', fun x hx => ?_⟩
   rw [← hL2 k (_mu _) (mul v' v) hv'v_L] at hx
   rcases _mi.mp hx with ⟨t,_,rfl⟩
   rw [ha,hv'v_idem]
  let uR : Fin r → Fin r:=fun k =>
   (hu_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose
  let u'R : Fin r → Fin r:=fun k =>
   (hu_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose_spec.choose
  let vL : Fin r → Fin r:=fun k =>
   (hv_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose
  let v'L : Fin r → Fin r:=fun k =>
   (hv_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose_spec.choose
  let hK : Fin r → Fin r:=fun k=>mul (mul (u'R k) k) (v'L k)
  have hhK_mem : ∀ k,hK k ∈ H:=fun k=>by
   have hu:=(hu_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose_spec.choose_spec
   have hv:=(hv_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose_spec.choose_spec
   refine _mn.mpr ⟨?_, ?_⟩
   ·dsimp only [hK]; change _ ∈ minRight mul Finset.univ e₀
    rw [← hR2 e₀ (_mu _) (u'R k) hu.2.1,ha]
    exact _mi.mpr ⟨_,_mu _,rfl⟩
   ·change _ ∈ minLeft mul Finset.univ e₀
    rw [← hL2 e₀ (_mu _) (v'L k) hv.2.1]
    exact _mi.mpr ⟨_,_mu _,rfl⟩
  have hdecomp : ∀ k,mul (mul (uR k) (hK k)) (vL k)=k:=fun k=>by
   have hu:=(hu_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose_spec.choose_spec
   have hv:=(hv_ex _ (_mi.mpr ⟨k,_mu k,rfl⟩)).choose_spec.choose_spec
   dsimp [hK]
   calc
    mul (mul (uR k) (mul (mul (u'R k) k) (v'L k))) (vL k)
     = mul (mul (mul (uR k) (u'R k)) k) (mul (v'L k) (vL k)):=by
       have h : ∀ a b c,mul (mul a b) c = mul a (mul b c):=ha; simp only [h]
    _ = mul k (mul (v'L k) (vL k)):=by rw [hu.2.2.2 k (hR1 k (_mu _)).2]
    _ = k:=hv.2.2.2 k (hL1 k (_mu _)).2
  have hsurj : ∀ i j x,(∃ k,uR k = i) → (∃ k,vL k = j) → x ∈ H →
    ∃ k,uR k = i ∧ hK k = x ∧ vL k = j:=by
   rintro _ _ x ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ hxH
   have hu:=(hu_ex _ (_mi.mpr ⟨k₁, _mu _,rfl⟩)).choose_spec.choose_spec
   have hv:=(hv_ex _ (_mi.mpr ⟨k₂, _mu _,rfl⟩)).choose_spec.choose_spec
   set k:=mul (mul (uR k₁) x) (vL k₂)
   have hkR : minRight mul Finset.univ k = minRight mul Finset.univ k₁ := by
    refine hR2 k₁ (_mu _) k ?_
    dsimp only [k]
    rw [← hR2 k₁ (_mu _) (uR k₁) (_mn.mp hu.1).1,ha]
    exact _mi.mpr ⟨_,_mu _,rfl⟩
   have hkL : minLeft mul Finset.univ k = minLeft mul Finset.univ k₂ := by
    refine hL2 k₂ (_mu _) k ?_
    rw [← hL2 k₂ (_mu _) (vL k₂) (_mn.mp hv.1).2]
    exact _mi.mpr ⟨_,_mu _,rfl⟩
   have hu_eq : uR k = uR k₁ := by dsimp only [uR]; simp only [hkR]
   have hu'_eq : u'R k = u'R k₁ := by dsimp only [u'R]; simp only [hkR]
   have hv_eq : vL k = vL k₂ := by dsimp only [vL]; simp only [hkL]
   have hv'_eq : v'L k = v'L k₂ := by dsimp only [v'L]; simp only [hkL]
   refine ⟨k,hu_eq, ?_,hv_eq⟩
   dsimp [hK,k]; rw [hu'_eq,hv'_eq]
   calc
    mul (mul (u'R k₁) (mul (mul (uR k₁) x) (vL k₂))) (v'L k₂)
     = mul (mul (mul (u'R k₁) (uR k₁)) x) (mul (vL k₂) (v'L k₂)):=by
       have h : ∀ a b c,mul (mul a b) c = mul a (mul b c):=ha; simp only [h]
    _ = mul (mul e₀ x) e₀ := by rw [hu.2.2.1,hv.2.2.1]
    _ = x:=by rw [he₀_l x (_mn.mp hxH).1,he₀_r x (_mn.mp hxH).2]
  have hhK_iff : ∀ x,(∃ k,hK k = x) ↔ x ∈ H:=fun x =>
   ⟨by rintro ⟨k,rfl⟩; exact hhK_mem k,
    fun hx=>let ⟨k,_,hk,_⟩ := hsurj _ _ x ⟨z0,rfl⟩ ⟨z0,rfl⟩ hx; ⟨k,hk⟩⟩
  have hsand_H : ∀ k₁ k₂, mul (vL k₁) (uR k₂) ∈ H:=fun k₁ k₂ => by
   have hv:=(hv_ex _ (_mi.mpr ⟨k₁, _mu _,rfl⟩)).choose_spec.choose_spec
   have hu:=(hu_ex _ (_mi.mpr ⟨k₂, _mu _,rfl⟩)).choose_spec.choose_spec
   refine _mn.mpr ⟨?_, ?_⟩
   ·change _ ∈ minRight mul Finset.univ e₀
    rw [← hR2 e₀ (_mu _) (vL k₁) (_mn.mp hv.1).1]
    exact _mi.mpr ⟨_,_mu _,rfl⟩
   ·change _ ∈ minLeft mul Finset.univ e₀
    rw [← hL2 e₀ (_mu _) (uR k₂) (_mn.mp hu.1).2]
    exact _mi.mpr ⟨_,_mu _,rfl⟩
  refine ⟨(e₀, gen,fun t x=>mul (gen t) x,uR,hK,vL,fun k=>mul (vL k) (uR k)),
   fun _ _=>rfl,
   fun x hx=>⟨he₀_l x (_mn.mp ((hhK_iff x).mp hx)).1,hpos_word ⟨x,(hhK_iff x).mp hx⟩⟩,
   hdecomp,
   fun _ _ _ _ _ _ k' hi hx hj=>by rw [← hi,← hx,← hj,hdecomp k'],
   fun i j x hi hj hx=>hsurj i j x hi hj ((hhK_iff x).mp hx),
   fun x y hx hy=>(hhK_iff _).mpr (hH_mul x ((hhK_iff x).mp hx) y ((hhK_iff y).mp hy)),
   (hhK_iff e₀).mpr he₀H,
   fun _=>rfl,
   fun k₁ k₂ => (hhK_iff _).mpr (hsand_H k₁ k₂)⟩
 let z0 : Fin r:=⟨0,by omega⟩
 let dflt : Key:=(z0,fun _=>z0,fun _ _=>z0,fun _=>z0,fun _=>z0,
  fun _=>z0,fun _=>z0)
 let keyOf : (Fin r → Fin r → Fin r) → Key:=fun mul =>
  if h : mul ∈ S then (hcode mul h).choose else dflt
 have hinj : Set.InjOn keyOf S:=by
  intro m₁ hm₁ m₂ hm₂ heq
  have hs₁ := (hcode m₁ hm₁).choose_spec
  have hs₂ := (hcode m₂ hm₂).choose_spec
  have hk : (hcode m₁ hm₁).choose=(hcode m₂ hm₂).choose:=by
   have h1 : keyOf m₁ = (hcode m₁ hm₁).choose:=dif_pos hm₁
   have h2 : keyOf m₂ = (hcode m₂ hm₂).choose:=dif_pos hm₂
   exact h1.symm.trans (heq.trans h2)
  rcases heq1 : (hcode m₁ hm₁).choose with ⟨e₀, gen,gm,u,h,v,sand⟩
  rw [heq1] at hs₁ hk; rw [← hk] at hs₂
  rcases hs₁ with ⟨hgm₁, hH₁, hdec₁, _,hsurj₁, hcl₁, he₀₁, hsand₁, hvu₁⟩
  rcases hs₂ with ⟨hgm₂, hH₂, hdec₂, _,_,_,_,hsand₂, _⟩
  have ha₁ : Assoc m₁ := (_mf.mp hm₁).2.1
  have ha₂ : Assoc m₂ := (_mf.mp hm₂).2.1
  have hHmul : ∀ x y,(∃ k,h k = x) → (∃ k,h k = y) → m₁ x y = m₂ x y:=by
   intro x y hx hy
   obtain ⟨_,l,hl⟩ := hH₁ x hx
   have hfold : ∀ ws : List (Fin gmax),ws.foldr (fun t acc=>m₁ (gen t) acc) e₀ =
     ws.foldr (fun t acc=>m₂ (gen t) acc) e₀ ∧
     m₁ (ws.foldr (fun t acc=>m₁ (gen t) acc) e₀) y =
     m₂ (ws.foldr (fun t acc=>m₂ (gen t) acc) e₀) y:=by
    intro ws
    induction ws with
    | nil=>exact ⟨rfl,(hH₁ y hy).1.trans (hH₂ y hy).1.symm⟩
    | cons t ts ih =>
     simp only [List.foldr_cons]
     refine ⟨by rw [ih.1,← hgm₁, hgm₂],by rw [ha₁, ha₂, ih.2,← hgm₁, hgm₂]⟩
   have hf:=(hfold l).2
   rwa [← (hfold l).1,hl] at hf
  have hvu : ∀ k₁ k₂, m₁ (v k₁) (u k₂)=m₂ (v k₁) (u k₂):=by
   intro k₁ k₂
   obtain ⟨k,huk,_,hvk⟩ := hsurj₁ (u k₂) (v k₁) e₀ ⟨k₂, rfl⟩ ⟨k₁, rfl⟩ he₀₁
   rw [← hvk,← huk,← hsand₁ k,hsand₂ k]
  funext k₁ k₂
  have hp_mem : ∃ k,h k = m₁ (v k₁) (u k₂):=hvu₁ k₁ k₂
  have hhp_mem : ∃ k,h k = m₁ (h k₁) (m₁ (v k₁) (u k₂)):=hcl₁ _ _ ⟨k₁, rfl⟩ hp_mem
  set w:=m₁ (m₁ (h k₁) (m₁ (v k₁) (u k₂))) (h k₂)
  have hw_mem : ∃ k,h k = w:=hcl₁ _ _ hhp_mem ⟨k₂, rfl⟩
  have hw_eq : w = m₂ (m₂ (h k₁) (m₂ (v k₁) (u k₂))) (h k₂):=by
   dsimp [w]
   rw [hHmul _ _ hhp_mem ⟨k₂, rfl⟩, hHmul _ _ ⟨k₁, rfl⟩ hp_mem,hvu k₁ k₂]
  obtain ⟨ks,huks,hhks,hvks⟩ := hsurj₁ (u k₁) (v k₂) w ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ hw_mem
  calc
   m₁ k₁ k₂
    = m₁ (m₁ (m₁ (u k₁) (h k₁)) (v k₁)) (m₁ (m₁ (u k₂) (h k₂)) (v k₂)):=by
      nth_rw 1 [← hdec₁ k₁, ← hdec₁ k₂]
   _ = m₁ (m₁ (u k₁) w) (v k₂):=by
      dsimp only [w]
      have h1 : ∀ a b c,m₁ (m₁ a b) c = m₁ a (m₁ b c):=ha₁; simp only [h1]
   _ = ks:=by rw [← huks,← hhks,← hvks,hdec₁ ks]
   _ = m₂ (m₂ (u k₁) w) (v k₂):=by rw [← huks,← hhks,← hvks,hdec₂ ks]
   _ = m₂ (m₂ (m₂ (u k₁) (h k₁)) (v k₁)) (m₂ (m₂ (u k₂) (h k₂)) (v k₂)):=by
      dsimp only [w] at hw_eq ⊢; rw [hw_eq]
      have h2 : ∀ a b c,m₂ (m₂ a b) c = m₂ a (m₂ b c):=ha₂; simp only [h2]
   _ = m₂ k₁ k₂ := by rw [hdec₂ k₁, hdec₂ k₂]
 calc
  simpleCount r=(S.image keyOf).card:=(Finset.card_image_of_injOn hinj).symm
  _ ≤ Fintype.card Key:=Finset.card_le_univ _
  _ = r^(1+gmax + gmax * r+4*r):=by
    simp only [Key,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    simp only [pow_add,pow_one,pow_mul,mul_assoc]
    ring
  _ ≤ r^(r*(gmax+8)) :=
    Nat.pow_le_pow_right (by omega) (by
     have hgr : gmax ≤ r:=(Nat.log_lt_self 2 (by omega)).le
     have he : r*(gmax+8)=r * gmax+8*r:=by ring
     have he2 : gmax * r = r * gmax:=mul_comm gmax r
     omega)
lemma iso_refl {n : ℕ} (op : Fin n → Fin n → Fin n) : Iso op op :=
 ⟨Equiv.refl _,fun _ _=>rfl⟩
lemma iso_symm {n : ℕ} {op op' : Fin n → Fin n → Fin n} (h : Iso op op') : Iso op' op:=by
 rcases h with ⟨σ, hσ⟩
 refine ⟨σ.symm,fun a b => σ.injective ?_⟩
 rw [σ.apply_symm_apply,hσ, σ.apply_symm_apply, σ.apply_symm_apply]
lemma iso_trans {n : ℕ} {op₁ op₂ op₃ : Fin n → Fin n → Fin n}
  (h₁ : Iso op₁ op₂) (h₂ : Iso op₂ op₃) : Iso op₁ op₃ := by
 rcases h₁ with ⟨σ₁, hσ₁⟩; rcases h₂ with ⟨σ₂, hσ₂⟩
 exact ⟨σ₁.trans σ₂, fun a b=>by simp [hσ₁, hσ₂]⟩
lemma hasZero_of_iso {n : ℕ} {op op' : Fin n → Fin n → Fin n}
  (h : Iso op op') (hz : HasZero op) : HasZero op' := by
 rcases h with ⟨σ, hσ⟩; rcases hz with ⟨z,hz⟩
 refine ⟨σ z,fun a => ?_⟩
 obtain ⟨h1,h2⟩ := hz (σ.symm a)
 constructor
 ·calc op' a (σ z)=op' (σ (σ.symm a)) (σ z):=by simp
   _ = σ (op (σ.symm a) z):=(hσ _ _).symm
   _ = σ z:=by rw [h1]
 ·calc op' (σ z) a = op' (σ z) (σ (σ.symm a)):=by simp
   _ = σ (op z (σ.symm a)):=(hσ _ _).symm
   _ = σ z:=by rw [h2]
noncomputable def classesNoZero (n:ℕ) : ℕ :=
 Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op}=>Iso s.1 t.1)
lemma classes_eq_add (n:ℕ) : classes n = classesWithZero n + classesNoZero n:=by
 classical
 let Q:=Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op}=>Iso s.1 t.1
 let Qz:=Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op}=>Iso s.1 t.1
 let Qn:=Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op}=>Iso s.1 t.1
 let toSum : Q → Qz ⊕ Qn:=Quot.lift
  (fun s=>if hz : HasZero s.1 then Sum.inl (Quot.mk _ ⟨s.1,s.2,hz⟩)
       else Sum.inr (Quot.mk _ ⟨s.1,s.2,hz⟩))
  (fun s t h=>by
   by_cases hz : HasZero s.1
   ·have hzt : HasZero t.1:=hasZero_of_iso h hz
    simp only [dif_pos hz,dif_pos hzt]; exact congr_arg Sum.inl (Quot.sound h)
   ·have hzt : ¬ HasZero t.1:=fun ht=>hz (hasZero_of_iso (iso_symm h) ht)
    simp only [dif_neg hz,dif_neg hzt]; exact congr_arg Sum.inr (Quot.sound h))
 let fromSum : Qz ⊕ Qn → Q:=Sum.elim
  (Quot.lift (fun s=>Quot.mk _ ⟨s.1,s.2.1⟩) (fun _ _ h=>Quot.sound h))
  (Quot.lift (fun s=>Quot.mk _ ⟨s.1,s.2.1⟩) (fun _ _ h=>Quot.sound h))
 have e : Q ≃ Qz ⊕ Qn :=
  {toFun:=toSum
   invFun:=fromSum
   left_inv:=Quot.ind fun s=>by
    dsimp [toSum,fromSum]; split_ifs <;> rfl
   right_inv:=fun x=>by
    rcases x with q | q
    ·refine @Quot.ind _ _ (fun q=>toSum (fromSum (Sum.inl q))=Sum.inl q) (fun s => ?_) q
     change toSum (Quot.mk _ ⟨s.1,s.2.1⟩)=Sum.inl (Quot.mk _ s)
     dsimp only [toSum]; rw [dif_pos s.2.2]
    ·refine @Quot.ind _ _ (fun q=>toSum (fromSum (Sum.inr q))=Sum.inr q) (fun s => ?_) q
     change toSum (Quot.mk _ ⟨s.1,s.2.1⟩)=Sum.inr (Quot.mk _ s)
     dsimp only [toSum]; rw [dif_neg s.2.2] }
 have : Finite Qz:=Finite.of_surjective (Quot.mk _) Quot.mk_surjective
 have : Finite Qn:=Finite.of_surjective (Quot.mk _) Quot.mk_surjective
 dsimp [classes,classesWithZero,classesNoZero]
 rw [Nat.card_congr e,Nat.card_sum]
private lemma minIdeal_elem_eq_of_mul_eq {n : ℕ} {b : Fin n → Fin n → Fin n}
  {M : Finset (Fin n)} {u v : Fin n}
  (hb : Assoc b) (hM : IsMinIdeal b M) (hr2 : 2 ≤ M.card)
  (hu : u ∈ M) (hv : v ∈ M)
  (hR : ∀ z ∈ M,b u z = b v z) (hL : ∀ z ∈ M,b z u = b z v) : u = v:=by
 obtain ⟨hL1,_,hL3⟩ := minLeft_structure hb hM hr2
 obtain ⟨f₁, hf₁, _,hfid⟩ := hL3 u hu
 have hfM : f₁ ∈ M:=(hL1 u hu).1 hf₁
 have hsameL : v ∈ minLeft b M u:=by
  rcases _mi.mp (hL1 v hv).2 with ⟨z,hz,hzb⟩
  exact _mi.mpr ⟨z,hz,(hL z hz).trans hzb⟩
 exact ((hfid u (hL1 u hu).2).symm.trans (hR f₁ hfM)).trans (hfid v hsameL)
private lemma reesQ_is_assoc {n : ℕ} (m:ℕ) {op : Fin n → Fin n → Fin n} (ha : Assoc op)
  (_hn : 1 ≤ n) (hmn : m ≤ n)
  (hideal_l : ∀ x y : Fin n,m ≤ x.1 → ¬ (op x y).1 < m)
  (hideal_r : ∀ x y : Fin n,m ≤ y.1 → ¬ (op x y).1 < m)
  (toQ : Fin n → Fin (m+1)) (fromQ : Fin (m+1) → Fin n)
  (htoQ : ∀ x,toQ x = if hx : x.1 < m then ⟨x.1,Nat.lt_succ_of_lt hx⟩ else ⟨m,m.lt_succ_self⟩)
  (hfromQ : ∀ u,(hu : u.1 < m) → fromQ u = ⟨u.1,lt_of_lt_of_le hu hmn⟩) :
  Assoc (fun u v : Fin (m+1) =>
   if u.1 < m ∧ v.1 < m then toQ (op (fromQ u) (fromQ v)) else ⟨m,m.lt_succ_self⟩):=by
 intro a b c
 have htoQ_lt : ∀ x : Fin n,(toQ x).1 < m ↔ x.1 < m:=fun x=>by
  rw [htoQ]; split_ifs with h <;> simp [h]
 have hfrom_to : ∀ x : Fin n,x.1 < m → fromQ (toQ x)=x:=fun x hx=>by
  rw [htoQ,dif_pos hx,hfromQ _ hx]
 by_cases ha_lt : a.1 < m <;> by_cases hb_lt : b.1 < m <;> by_cases hc_lt : c.1 < m
 ·simp only [if_pos (And.intro ha_lt hb_lt),if_pos (And.intro hb_lt hc_lt)]
  by_cases hab : (op (fromQ a) (fromQ b)).1 < m
  ·rw [if_pos ⟨(htoQ_lt _).mpr hab,hc_lt⟩, hfrom_to _ hab]
   by_cases hbc : (op (fromQ b) (fromQ c)).1 < m
   ·rw [if_pos ⟨ha_lt,(htoQ_lt _).mpr hbc⟩, hfrom_to _ hbc,ha]
   ·rw [if_neg (fun h=>hbc ((htoQ_lt _).mp h.2)),ha]
    rw [htoQ,dif_neg (hideal_r (fromQ a) (op (fromQ b) (fromQ c)) (by omega))]
  ·rw [if_neg (fun h=>hab ((htoQ_lt _).mp h.1))]
   by_cases hbc : (op (fromQ b) (fromQ c)).1 < m
   ·rw [if_pos ⟨ha_lt,(htoQ_lt _).mpr hbc⟩, hfrom_to _ hbc,← ha]
    rw [htoQ,dif_neg (hideal_l (op (fromQ a) (fromQ b)) (fromQ c) (by omega))]
   ·rw [if_neg (fun h=>hbc ((htoQ_lt _).mp h.2))]
 all_goals
  simp only [ha_lt,hb_lt,hc_lt,Nat.lt_irrefl,and_false,false_and, ↓reduceIte]
theorem classesNoZero_le {n : ℕ} (hn : 2 ≤ n) :
  classesNoZero n ≤ ∑ r ∈ Finset.Icc 2 n,4^r * simpleCount r * r^((r+1)*(n - r))*(allSemigroups (n - r+1)).card:=by
 classical
 let tailSet : ℕ → Finset (Fin n):=fun r=>Finset.univ.filter fun i : Fin n=>n - r ≤ i.1
 let canonSet : ℕ → Finset (Fin n → Fin n → Fin n):=fun r =>
  (allSemigroups n).filter fun op => ¬ HasZero op ∧ IsMinIdeal op (tailSet r)
 have hstep1 : classesNoZero n ≤ ∑ r ∈ Finset.Icc 2 n,(canonSet r).card:=by
  let Big:=(Finset.Icc 2 n).biUnion canonSet
  let Qn:=Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op}=>Iso s.1 t.1
  have hsurj : ∀ q : Qn, ∃ op ∈ Big, ∃ h : Assoc op ∧ ¬ HasZero op,Quot.mk _ ⟨op,h⟩ = q:=by
   refine Quot.ind fun ⟨op,ha,hno⟩ => ?_
   obtain ⟨M,hM⟩ := exists_minIdeal (op:=op) (by omega)
   set r:=M.card
   have hr2 : 2 ≤ r:=two_le_card_minIdeal hn hM hno
   have hrn : r ≤ n:=(Finset.card_le_univ M).trans (by simp)
   have htc : (tailSet r).card = r:=by
    have heq : tailSet r=(Finset.Ico (n - r) n).attach.map
      ⟨fun x=>⟨x.1,(_mo.mp x.2).2⟩,
       fun a b h=>Subtype.ext (Fin.mk.inj h)⟩ := by
     ext i
     simp only [tailSet,_mf,_mu,true_and,Finset.mem_map,Finset.mem_attach]
     exact ⟨fun hi=>⟨⟨i.1,_mo.mpr ⟨hi,i.2⟩⟩, rfl⟩,
      by rintro ⟨⟨v,hv⟩, h⟩; cases h; exact (_mo.mp hv).1⟩
    rw [heq,Finset.card_map,Finset.card_attach,Nat.card_Ico]; omega
   have hcc : Mᶜ.card=(tailSet r)ᶜ.card:=by
    have h1:=Finset.card_compl_add_card M
    have h2:=Finset.card_compl_add_card (tailSet r)
    omega
   let e1 : {x // x ∈ M} ≃ {x // x ∈ tailSet r} :=
    Fintype.equivOfCardEq (by simp [r,htc])
   let e2 : {x // x ∉ M} ≃ {x // x ∉ tailSet r} :=
    Fintype.equivOfCardEq (by
     simp only [← Finset.mem_compl,Fintype.card_coe]; exact hcc)
   let σ : Equiv.Perm (Fin n) :=
    {toFun:=fun x=>if hx : x ∈ M then (e1 ⟨x,hx⟩).1 else (e2 ⟨x,hx⟩).1
     invFun:=fun y=>if hy : y ∈ tailSet r then (e1.symm ⟨y,hy⟩).1 else (e2.symm ⟨y,hy⟩).1
     left_inv:=fun x=>by
      by_cases hx : x ∈ M
      ·simp [dif_pos hx,(e1 ⟨x,hx⟩).2]
      ·simp [dif_neg hx,(e2 ⟨x,hx⟩).2]
     right_inv:=fun y=>by
      by_cases hy : y ∈ tailSet r
      ·simp [dif_pos hy,(e1.symm ⟨y,hy⟩).2]
      ·simp [dif_neg hy,(e2.symm ⟨y,hy⟩).2] }
   have hσM : ∀ x, σ x ∈ tailSet r ↔ x ∈ M:=fun x=>by
    dsimp [σ]; split_ifs with hx
    ·exact ⟨fun _=>hx,fun _=>(e1 ⟨x,hx⟩).2⟩
    ·exact ⟨fun h=>absurd h (e2 ⟨x,hx⟩).2,fun h=>absurd h hx⟩
   let op' : Fin n → Fin n → Fin n:=fun a b => σ (op (σ.symm a) (σ.symm b))
   have hiso : Iso op op' := ⟨σ, fun a b=>by simp [op']⟩
   have ha' : Assoc op' := fun a b c=>by
    dsimp only [op']; rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,ha]
   have hno' : ¬ HasZero op' := fun hz=>hno (hasZero_of_iso (iso_symm hiso) hz)
   have hId : ∀ J : Finset (Fin n),IsTwoSidedIdeal op' J ↔ IsTwoSidedIdeal op (J.image σ.symm):=by
    intro J; constructor
    ·rintro ⟨⟨y,hy⟩, hJ⟩
     refine ⟨⟨σ.symm y,_mi.mpr ⟨y,hy,rfl⟩⟩, fun x hx a => ?_⟩
     rcases _mi.mp hx with ⟨w,hw,rfl⟩
     obtain ⟨hl,hr'⟩ := hJ w hw (σ a)
     refine ⟨Finset.mem_image.mpr ⟨op' (σ a) w,hl,by simp [op']⟩, Finset.mem_image.mpr ⟨op' w (σ a),hr', by simp [op']⟩⟩
    ·rintro ⟨⟨x,hx⟩, hJ⟩
     rcases _mi.mp hx with ⟨y,hy,rfl⟩
     refine ⟨⟨y,hy⟩, fun w hw a => ?_⟩
     obtain ⟨hl,hr'⟩ := hJ (σ.symm w) (_mi.mpr ⟨w,hw,rfl⟩) (σ.symm a)
     rcases _mi.mp hl with ⟨u,hu,hu_eq⟩
     rcases _mi.mp hr' with ⟨v,hv,hv_eq⟩
     exact ⟨by convert hu; exact σ.symm.injective (by simpa [op'] using hu_eq.symm),
      by convert hv; exact σ.symm.injective (by simpa [op'] using hv_eq.symm)⟩
   have hpre : (tailSet r).image σ.symm = M:=by
    ext x; simp only [_mi]
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact (hσM _).mp (by simpa using hy),
     fun hx=>⟨σ x,(hσM x).mpr hx,by simp⟩⟩
   have hM' : IsMinIdeal op' (tailSet r):=by
    refine ⟨(hId _).mpr (hpre.symm ▸ hM.1),fun J hJ hJsub => ?_⟩
    have heq:=hM.2 (J.image σ.symm) ((hId J).mp hJ)
     (hpre ▸ Finset.image_subset_image hJsub)
    ext y; constructor
    ·exact fun hy=>hJsub hy
    ·intro hy
     have : σ.symm y ∈ J.image σ.symm :=
      by rw [heq,← hpre]; exact Finset.mem_image_of_mem _ hy
     rcases _mi.mp this with ⟨w,hw,hwy⟩
     rwa [σ.symm.injective hwy] at hw
   have hmem : op' ∈ Big:=Finset.mem_biUnion.mpr ⟨r,_mc.mpr ⟨hr2,hrn⟩, _mf.mpr ⟨_mf.mpr ⟨_mu _,ha'⟩, hno', hM'⟩⟩
   exact ⟨op', hmem,⟨ha', hno'⟩, Quot.sound (iso_symm hiso)⟩
  let pick : Qn → {op // op ∈ Big}:=fun q=>⟨(hsurj q).choose,(hsurj q).choose_spec.1⟩
  have hinj : Function.Injective pick:=fun q₁ q₂ heq=>by
   have h1:=(hsurj q₁).choose_spec.2
   have h2:=(hsurj q₂).choose_spec.2
   have hop : (hsurj q₁).choose=(hsurj q₂).choose:=congr_arg Subtype.val heq
   rw [← h1.2,← h2.2]; exact congr_arg (Quot.mk _) (Subtype.ext hop)
  calc
   classesNoZero n = Nat.card Qn:=rfl
   _ ≤ Nat.card {op // op ∈ Big}:=Nat.card_le_card_of_injective pick hinj
   _ = Big.card:=by simp
   _ ≤ ∑ r ∈ Finset.Icc 2 n,(canonSet r).card:=Finset.card_biUnion_le
 refine hstep1.trans (_su fun r hr => ?_)
 rcases _mc.mp hr with ⟨hr2,hrn⟩
 set m:=n - r
 set M:=tailSet r
 have hM_iff : ∀ x : Fin n,x ∈ M ↔ m ≤ x.1:=fun x=>by
  simp [M,tailSet,m]
 let toM : Fin r → Fin n:=fun i=>⟨m + i.1,by omega⟩
 let fromM : ∀ x : Fin n,m ≤ x.1 → Fin r:=fun x hx=>⟨x.1 - m,by omega⟩
 let restrictM : (Fin n → Fin n → Fin n) → (Fin r → Fin r → Fin r):=fun op i j =>
  if h : m≤(op (toM i) (toM j)).1 then fromM _ h else ⟨0,by omega⟩
 let toQ : Fin n → Fin (m+1):=fun x=>if hx : x.1 < m then ⟨x.1,by omega⟩ else ⟨m,by omega⟩
 let fromQ : Fin (m+1) → Fin n:=fun u =>
  if hu : u.1 < m then ⟨u.1,by omega⟩ else ⟨m,by omega⟩
 let reesQ : (Fin n → Fin n → Fin n) → (Fin (m+1) → Fin (m+1) → Fin (m+1)):=fun op u v =>
  if u.1 < m ∧ v.1 < m then toQ (op (fromQ u) (fromQ v)) else ⟨m,by omega⟩
 have hmn : m + r = n:=by dsimp [m]; omega
 have hr2 : 2 ≤ r:=(_mc.mp hr).1
 have hM_card : M.card = r:=by
  have heq : M = Finset.univ.map ⟨toM,fun a b h=>Fin.ext (by
    have:=congr_arg Fin.val h; change m + a.1=m + b.1 at this; omega)⟩ := by
   ext x; simp only [hM_iff,Finset.mem_map,_mu,true_and]
   exact ⟨fun hx=>⟨⟨x.1 - m,by have:=x.2; omega⟩, Fin.ext (by change m+(x.1 - m)=x.1; omega)⟩,
    by rintro ⟨i,rfl⟩; change m ≤ m + i.1; omega⟩
  rw [heq,Finset.card_map,Finset.card_univ,Fintype.card_fin]
 have hsimple : ∀ op ∈ canonSet r,IsSimpleSemigroup (restrictM op):=by
  intro op hop
  rcases _mf.mp hop with ⟨hopA,_,hMmin⟩
  have ha : Assoc op:=(_mf.mp hopA).2
  have hcl : ∀ i : Fin r, ∀ a : Fin n,m≤(op a (toM i)).1 ∧ m≤(op (toM i) a).1 :=
   fun i a=>by
   have hi : toM i ∈ M:=(hM_iff _).mpr (by dsimp [toM]; omega)
   obtain ⟨h1,h2⟩ := hMmin.1.2 (toM i) hi a
   exact ⟨(hM_iff _).mp h1,(hM_iff _).mp h2⟩
  have hval : ∀ i j : Fin r,toM (restrictM op i j)=op (toM i) (toM j):=fun i j=>by
   have hm : m≤(op (toM i) (toM j)).1:=(hcl i (toM j)).2
   simp only [restrictM,dif_pos hm]
   exact Fin.ext (by change m+((op (toM i) (toM j)).1 - m)=(op (toM i) (toM j)).1; omega)
  refine ⟨fun i j k=>by
   apply Fin.ext
   have h1:=congr_arg Fin.val (hval (restrictM op i j) k)
   have h2:=congr_arg Fin.val (hval i (restrictM op j k))
   rw [hval i j] at h1; rw [hval j k] at h2
   have h3:=congr_arg Fin.val (ha (toM i) (toM j) (toM k))
   dsimp [toM] at h1 h2 h3; omega,fun J hJ => ?_⟩
  rcases hJ.1 with ⟨j₀, hj₀⟩
  let J' := J.image toM
  let K:=(M ×ˢ M).image fun p=>op (op p.1 (toM j₀)) p.2
  have hK_eq : K = M:=minIdeal_sandwich ha hMmin (by rw [hM_card]; exact hr2) (toM j₀)
   ((hM_iff _).mpr (by change m ≤ m + j₀.1; omega))
  have hKJ : K ⊆ J' := by
   intro w hw
   rcases _mi.mp hw with ⟨⟨u,v⟩, huv,rfl⟩
   rcases _mp.mp huv with ⟨hu,hv⟩
   let iu : Fin r:=fromM u ((hM_iff u).mp hu)
   let iv : Fin r:=fromM v ((hM_iff v).mp hv)
   have hu' : toM iu = u:=Fin.ext (by
    have:=(hM_iff u).mp hu; dsimp [toM,iu,fromM]; omega)
   have hv' : toM iv = v:=Fin.ext (by
    have:=(hM_iff v).mp hv; dsimp [toM,iv,fromM]; omega)
   have hmem : restrictM op (restrictM op iu j₀) iv ∈ J :=
    (hJ.2 _ (hJ.2 j₀ hj₀ iu).1 iv).2
   refine _mi.mpr ⟨_,hmem, ?_⟩
   rw [hval,hval,hu', hv']
  ext i; simp only [_mu,iff_true]
  have : toM i ∈ J' := hKJ (hK_eq.symm ▸ (hM_iff _).mpr (by dsimp [toM]; omega))
  rcases _mi.mp this with ⟨j,hj,hji⟩
  have : j = i:=Fin.ext (by
   have:=congr_arg Fin.val hji; change m + j.1=m + i.1 at this; omega)
  rwa [this] at hj
 have hrees : ∀ op ∈ canonSet r,reesQ op ∈ allSemigroups (m+1):=fun op hop=>by
  rcases _mf.mp hop with ⟨hopA,_,hMmin⟩
  refine _mf.mpr ⟨_mu _, ?_⟩
  exact reesQ_is_assoc m (_mf.mp hopA).2
   (lt_of_lt_of_le (by norm_num) hn) (by omega)
   (fun x y hx=>by have:=(hM_iff _).mp (hMmin.1.2 x ((hM_iff x).mpr hx) y).2; omega)
   (fun x y hy=>by have:=(hM_iff _).mp (hMmin.1.2 y ((hM_iff y).mpr hy) x).1; omega)
   toQ fromQ (fun _=>rfl) (fun u hu=>dif_pos hu)
 have hact : ∀ op ∈ canonSet r, ∃ EL ER : Finset (Fin r),EL.card + ER.card ≤ r+1∧(∀ i : Fin r, ∃ e ∈ EL,op (toM e) (toM i)=toM i)∧(∀ i : Fin r, ∃ f ∈ ER,op (toM i) (toM f)=toM i):=by
  intro op hop
  rcases _mf.mp hop with ⟨hopA,_,hMmin⟩
  have ha : Assoc op:=(_mf.mp hopA).2
  obtain ⟨EL', ER', hELM,hERM,hsum,hl,_,hr'⟩ :=
   action_compression ha hMmin (by rw [hM_card]; exact hr2)
  let pull : Finset (Fin n) → Finset (Fin r):=fun T =>
   Finset.univ.filter fun i=>toM i ∈ T
  have hpull_card : ∀ T,T ⊆ M → (pull T).card ≤ T.card:=fun T hTM=>by
   have : (pull T).image toM ⊆ T:=fun w hw=>by
    rcases _mi.mp hw with ⟨i,hi,rfl⟩; exact (_mf.mp hi).2
   have hinj : Set.InjOn toM (pull T : Set (Fin r)):=fun a _ b _ h =>
    Fin.ext (by have:=congr_arg Fin.val h; change m + a.1=m + b.1 at this; omega)
   rw [← Finset.card_image_of_injOn hinj]; exact _cc this
  refine ⟨pull EL', pull ER', by
   have c1:=hpull_card EL' hELM; have c2:=hpull_card ER' hERM; linarith,
   fun i => ?_,fun i => ?_⟩
  ·obtain ⟨e,he,hid⟩ := hl (toM i) ((hM_iff _).mpr (by dsimp [toM]; omega))
   have hem : m ≤ e.1:=(hM_iff e).mp (hELM he)
   refine ⟨fromM e hem,_mf.mpr ⟨_mu _, ?_⟩, ?_⟩
   ·convert he; exact Fin.ext (by dsimp [toM,fromM]; omega)
   ·convert hid using 2; exact Fin.ext (by dsimp [toM,fromM]; omega)
  ·obtain ⟨f,hf,hid⟩ := hr' (toM i) ((hM_iff _).mpr (by dsimp [toM]; omega))
   have hfm : m ≤ f.1:=(hM_iff f).mp (hERM hf)
   refine ⟨fromM f hfm,_mf.mpr ⟨_mu _, ?_⟩, ?_⟩
   ·convert hf; exact Fin.ext (by dsimp [toM,fromM]; omega)
   ·convert hid using 2; exact Fin.ext (by dsimp [toM,fromM]; omega)
 let ELof : (Fin n → Fin n → Fin n) → Finset (Fin r):=fun op =>
  if h : op ∈ canonSet r then (hact op h).choose else ∅
 let ERof : (Fin n → Fin n → Fin n) → Finset (Fin r):=fun op =>
  if h : op ∈ canonSet r then (hact op h).choose_spec.choose else ∅
 let outerKey:=fun op=>(ELof op,ERof op,restrictM op,reesQ op)
 rw [show 4^r * simpleCount r * r^((r+1)*m)*(allSemigroups (m+1)).card =
  (4^r * simpleCount r*(allSemigroups (m+1)).card)*r^((r+1)*m) by ring]
 refine card_le_mul_of_key (canonSet r) outerKey
  (4^r * simpleCount r*(allSemigroups (m+1)).card) (r^((r+1)*m)) ?_ ?_
 ·let Ssim:=(Finset.univ : Finset (Fin r → Fin r → Fin r)).filter IsSimpleSemigroup
  have hsub : (canonSet r).image outerKey ⊆
    (Finset.univ : Finset (Finset (Fin r))) ×ˢ
    ((Finset.univ : Finset (Finset (Fin r))) ×ˢ (Ssim ×ˢ allSemigroups (m+1))):=by
   intro k hk
   rcases _mi.mp hk with ⟨op,hop,rfl⟩
   exact _mp.mpr ⟨_mu _,_mp.mpr ⟨_mu _,_mp.mpr ⟨_mf.mpr ⟨_mu _,hsimple op hop⟩, hrees op hop⟩⟩⟩
  refine (_cc hsub).trans ?_
  simp only [_cp,Finset.card_univ,Fintype.card_finset,Fintype.card_fin]
  have h4 : 2^r*2^r=4^r:=by rw [← mul_pow]; norm_num
  change 2^r*(2^r*(simpleCount r*(allSemigroups (m+1)).card)) ≤
   4^r * simpleCount r*(allSemigroups (m+1)).card
  rw [← h4]; exact le_of_eq (by ring)
 ·intro op₀ hop₀
  set EL₀ := ELof op₀
  set ER₀ := ERof op₀
  have hsum₀ : EL₀.card + ER₀.card ≤ r+1:=by
   have hs:=(hact op₀ hop₀).choose_spec.choose_spec.1
   have h1 : EL₀ = (hact op₀ hop₀).choose:=by simp only [EL₀, ELof,dif_pos hop₀]
   have h2 : ER₀ = (hact op₀ hop₀).choose_spec.choose:=by simp only [ER₀, ERof,dif_pos hop₀]
   rwa [h1,h2]
  let z0 : Fin r:=⟨0,by omega⟩
  let actKey : (Fin n → Fin n → Fin n) →
    ((Fin m × {e // e ∈ EL₀}) ⊕ ({f // f ∈ ER₀} × Fin m) → Fin r):=fun op s =>
   match s with
   | Sum.inl (x,e) =>
    let w:=op ⟨x.1,by omega⟩ (toM e.1)
    if hw : m ≤ w.1 then fromM w hw else z0
   | Sum.inr (f,x) =>
    let w:=op (toM f.1) ⟨x.1,by omega⟩
    if hw : m ≤ w.1 then fromM w hw else z0
  set Fib:=(canonSet r).filter fun op=>outerKey op = outerKey op₀
  have hinj : Set.InjOn actKey Fib:=by
   intro a ha b hb hact_eq
   rcases _mf.mp ha with ⟨haC,haK⟩
   rcases _mf.mp hb with ⟨hbC,hbK⟩
   have hK : outerKey a = outerKey b:=haK.trans hbK.symm
   simp only [outerKey,Prod.mk.injEq] at hK haK
   rcases hK with ⟨_,_,hres,hq⟩
   have ha_assoc : Assoc a:=(_mf.mp (_mf.mp haC).1).2
   have hb_assoc : Assoc b:=(_mf.mp (_mf.mp hbC).1).2
   have haM : IsMinIdeal a M:=(_mf.mp haC).2.2
   have hbM : IsMinIdeal b M:=(_mf.mp hbC).2.2
   have htoM_from : ∀ w : Fin n,(hw : m ≤ w.1) → toM (fromM w hw)=w:=fun w hw =>
    Fin.ext (by dsimp [toM,fromM]; omega)
   have hMM : ∀ x y : Fin n,m ≤ x.1 → m ≤ y.1 → a x y = b x y:=fun x y hx hy=>by
    have h1:=congr_fun (congr_fun hres (fromM x hx)) (fromM y hy)
    rw [← htoM_from x hx,← htoM_from y hy]
    have hma : m≤(a (toM (fromM x hx)) (toM (fromM y hy))).1 :=
     (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) _).1
    have hmb : m≤(b (toM (fromM x hx)) (toM (fromM y hy))).1 :=
     (hM_iff _).mp (hbM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) _).1
    simp only [restrictM,dif_pos hma,dif_pos hmb] at h1
    rw [← htoM_from _ hma,h1,htoM_from _ hmb]
   have ha_sp:=(hact a haC).choose_spec.choose_spec
   have hELa : (hact a haC).choose = EL₀ := by
    have t:=haK.1; dsimp only [ELof] at t; rwa [dif_pos haC] at t
   have hERa : (hact a haC).choose_spec.choose = ER₀ := by
    have t:=haK.2.1; dsimp only [ERof] at t; rwa [dif_pos haC] at t
   have hb_sp:=(hact b hbC).choose_spec.choose_spec
   have hELb : (hact b hbC).choose = EL₀ := by
    have:=(_mf.mp hb).2; simp only [outerKey,Prod.mk.injEq] at this
    have t1:=this.1; dsimp only [ELof] at t1; rwa [dif_pos hbC] at t1
   have hERb : (hact b hbC).choose_spec.choose = ER₀ := by
    have:=(_mf.mp hb).2; simp only [outerKey,Prod.mk.injEq] at this
    have t1:=this.2.1; dsimp only [ERof] at t1; rwa [dif_pos hbC] at t1
   have hXM : ∀ x y : Fin n,x.1 < m → m ≤ y.1 → a x y = b x y:=fun x y hx hy=>by
    let iy:=fromM y hy
    obtain ⟨e,he,haid⟩ := ha_sp.2.1 iy
    have he₀ : e ∈ EL₀ := hELa ▸ he
    have hbid : b (toM e) (toM iy)=toM iy:=by
     rw [← hMM _ _ (by dsimp [toM]; omega) (by dsimp [toM]; omega),haid]
    have hxe : a x (toM e)=b x (toM e):=by
     have hc:=congr_fun hact_eq (Sum.inl (⟨x.1,hx⟩, ⟨e,he₀⟩))
     have hma : m≤(a x (toM e)).1 :=
      (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) x).1
     have hmb : m≤(b x (toM e)).1 :=
      (hM_iff _).mp (hbM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) x).1
     simp only [actKey,Fin.eta,dif_pos hma,dif_pos hmb] at hc
     rw [← htoM_from _ hma,hc,htoM_from _ hmb]
    have hma : m≤(a x (toM e)).1 :=
     (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) x).1
    rw [← htoM_from y hy]
    calc
     a x (toM iy)=a x (a (toM e) (toM iy)):=by rw [haid]
     _ = a (a x (toM e)) (toM iy):=(ha_assoc _ _ _).symm
     _ = b (a x (toM e)) (toM iy):=hMM _ _ hma (by dsimp [toM]; omega)
     _ = b (b x (toM e)) (toM iy):=by rw [hxe]
     _ = b x (b (toM e) (toM iy)):=hb_assoc _ _ _
     _ = b x (toM iy):=by rw [hbid]
   have hMX : ∀ x y : Fin n,m ≤ x.1 → y.1 < m → a x y = b x y:=fun x y hx hy=>by
    let ix:=fromM x hx
    obtain ⟨f,hf,haid⟩ := ha_sp.2.2 ix
    have hf₀ : f ∈ ER₀ := hERa ▸ hf
    have hbid : b (toM ix) (toM f)=toM ix:=by
     rw [← hMM _ _ (by dsimp [toM]; omega) (by dsimp [toM]; omega),haid]
    have hfy : a (toM f) y = b (toM f) y:=by
     have hc:=congr_fun hact_eq (Sum.inr (⟨f,hf₀⟩, ⟨y.1,hy⟩))
     have hma : m≤(a (toM f) y).1 :=
      (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) y).2
     have hmb : m≤(b (toM f) y).1 :=
      (hM_iff _).mp (hbM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) y).2
     simp only [actKey,Fin.eta,dif_pos hma,dif_pos hmb] at hc
     rw [← htoM_from _ hma,hc,htoM_from _ hmb]
    have hma : m≤(a (toM f) y).1 :=
     (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) y).2
    rw [← htoM_from x hx]
    calc
     a (toM ix) y = a (a (toM ix) (toM f)) y:=by rw [haid]
     _ = a (toM ix) (a (toM f) y):=ha_assoc _ _ _
     _ = b (toM ix) (a (toM f) y):=hMM _ _ (by dsimp [toM]; omega) hma
     _ = b (toM ix) (b (toM f) y):=by rw [hfy]
     _ = b (b (toM ix) (toM f)) y:=(hb_assoc _ _ _).symm
     _ = b (toM ix) y:=by rw [hbid]
   funext x y
   by_cases hx : x.1 < m
   ·by_cases hy : y.1 < m
    ·have hqxy:=congr_fun (congr_fun hq ⟨x.1,by omega⟩) ⟨y.1,by omega⟩
     simp only [reesQ,if_pos (And.intro hx hy),fromQ,dif_pos hx,dif_pos hy,Fin.eta] at hqxy
     by_cases haxy : (a x y).1 < m
     ·by_cases hbxy : (b x y).1 < m
      ·simp only [toQ,dif_pos haxy,dif_pos hbxy,Fin.mk.injEq] at hqxy
       exact Fin.ext hqxy
      ·simp only [toQ,dif_pos haxy,dif_neg hbxy,Fin.mk.injEq] at hqxy; omega
     ·by_cases hbxy : (b x y).1 < m
      ·simp only [toQ,dif_neg haxy,dif_pos hbxy,Fin.mk.injEq] at hqxy; omega
      ·
       have hma : m≤(a x y).1:=by omega
       have hmb : m≤(b x y).1:=by omega
       have hR_eq : ∀ z ∈ M,b (a x y) z = b (b x y) z:=fun z hz=>by
        have hmz : m ≤ z.1:=(hM_iff z).mp hz
        have hmyz : m≤(a y z).1:=(hM_iff _).mp (haM.1.2 z hz y).1
        rw [← hMM _ _ hma hmz,ha_assoc,hXM y z hy hmz,hXM x (b y z) hx (by rwa [← hXM y z hy hmz]),← hb_assoc]
       have hL_eq : ∀ z ∈ M,b z (a x y)=b z (b x y):=fun z hz=>by
        have hmz : m ≤ z.1:=(hM_iff z).mp hz
        have hmzx : m≤(a z x).1:=(hM_iff _).mp (haM.1.2 z hz x).2
        rw [← hMM _ _ hmz hma,← ha_assoc,hMX z x hmz hx,hMX (b z x) y (by rwa [← hMX z x hmz hx]) hy,hb_assoc]
       exact minIdeal_elem_eq_of_mul_eq hb_assoc hbM (by rw [hM_card]; exact hr2)
        ((hM_iff _).mpr hma) ((hM_iff _).mpr hmb) hR_eq hL_eq
    ·exact hXM x y hx (by omega)
   ·by_cases hy : y.1 < m
    ·exact hMX x y (by omega) hy
    ·exact hMM x y (by omega) (by omega)
  calc
   Fib.card=(Fib.image actKey).card:=(Finset.card_image_of_injOn hinj).symm
   _ ≤ Fintype.card ((Fin m × {e // e ∈ EL₀}) ⊕ ({f // f ∈ ER₀} × Fin m) → Fin r) :=
     Finset.card_le_univ _
   _ = r^((EL₀.card + ER₀.card)*m):=by
     simp only [Fintype.card_fun,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
     ring_nf
   _ ≤ r^((r+1)*m) :=
     Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m hsum₀)
end ReesMinimalIdeal
section MainTheorem
lemma F0_le_classesWithZero_mul_factorial {n : ℕ} (hn : 2 ≤ n) :
  F0 n ≤ classesWithZero n * n.factorial:=by
 classical
 set Sz:=(Finset.univ : Finset (Fin n → Fin n → Fin n)).filter fun op=>Assoc op ∧ HasZero op
 have hF0_Sz : F0 n ≤ Sz.card:=by
  refine Finset.sup_le fun m hm => ?_
  rcases _mo.mp hm with ⟨hm1,hmn⟩
  let z0 : Fin n:=⟨0,by omega⟩
  let mkOp : (Fin (n - m) → Fin (n - m) → Fin m) → (Fin n → Fin n → Fin n):=fun f a b =>
   if ha : m ≤ a.1 then
    if hb : m ≤ b.1 then ⟨(f ⟨a.1 - m,by omega⟩ ⟨b.1 - m,by omega⟩).1,by omega⟩
    else z0
   else z0
  have hmem : ∀ f,mkOp f ∈ Sz:=fun f=>by
   refine _mf.mpr ⟨_mu _, ?_,z0,fun a => ?_⟩
   ·intro a b c
    have hlt : ∀ x y,(mkOp f x y).1 < m:=fun x y=>by
     dsimp [mkOp]; split_ifs with h1 h2
     ·exact (f _ _).2
     ·exact hm1
     ·exact hm1
    have hl : mkOp f (mkOp f a b) c = z0:=dif_neg (not_le.mpr (hlt a b))
    have hr : mkOp f a (mkOp f b c)=z0:=by
     have hnot : ¬ m≤(mkOp f b c).1:=not_le.mpr (hlt b c)
     by_cases ha' : m ≤ a.1
     ·change (if _ : m ≤ a.1 then if _ : m≤(mkOp f b c).1 then _ else z0 else z0)=z0
      rw [dif_pos ha', dif_neg hnot]
     ·exact dif_neg ha'
    exact hl.trans hr.symm
   ·have h0 : ¬ m ≤ z0.1:=by dsimp [z0]; omega
    refine ⟨?_,by dsimp [mkOp]; rw [dif_neg h0]⟩
    by_cases ha' : m ≤ a.1
    ·change (if _ : m ≤ a.1 then if _ : m ≤ z0.1 then _ else z0 else z0)=z0
     rw [dif_pos ha', dif_neg h0]
    ·exact dif_neg ha'
  have hinj : Function.Injective mkOp:=fun f₁ f₂ heq=>by
   funext i j
   have h:=congr_fun (congr_fun heq ⟨m + i.1,by omega⟩) ⟨m + j.1,by omega⟩
   have hi : m ≤ m + i.1:=by omega
   have hj : m ≤ m + j.1:=by omega
   simp only [mkOp,dif_pos hi,dif_pos hj,Fin.mk.injEq] at h
   exact Fin.ext (by simpa [Nat.add_sub_cancel_left] using h)
  calc
   m^((n - m)^2)
    = (Finset.univ : Finset (Fin (n - m) → Fin (n - m) → Fin m)).card:=by
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,← sq]
   _=(Finset.univ.image mkOp).card:=(Finset.card_image_of_injective _ hinj).symm
   _ ≤ Sz.card:=_cc fun op hop=>by
      rcases _mi.mp hop with ⟨f,_,rfl⟩; exact hmem f
 let Qz:=Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op}=>Iso s.1 t.1
 let _ : Fintype Qz:=Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective
 let qOf : (Fin n → Fin n → Fin n) → Option Qz:=fun op =>
  if h : Assoc op ∧ HasZero op then some (Quot.mk _ ⟨op,h⟩) else none
 have hSz_le : Sz.card ≤ classesWithZero n * n.factorial:=by
  refine card_le_mul_of_key Sz qOf (classesWithZero n) n.factorial ?_ ?_
  ·have hsub : Sz.image qOf ⊆ Finset.univ.image some:=fun o ho=>by
    rcases _mi.mp ho with ⟨op,hop,rfl⟩
    dsimp only [qOf]; rw [dif_pos (_mf.mp hop).2]
    exact Finset.mem_image_of_mem _ (_mu _)
   calc
    (Sz.image qOf).card≤(Finset.univ.image (some : Qz → Option Qz)).card :=
      _cc hsub
    _=(Finset.univ : Finset Qz).card :=
      Finset.card_image_of_injective _ (Option.some_injective Qz)
    _ = classesWithZero n:=by
      rw [Finset.card_univ]; exact (Nat.card_eq_fintype_card (α := Qz)).symm
  ·intro op₀ hop₀
   have h₀ : Assoc op₀ ∧ HasZero op₀ := (_mf.mp hop₀).2
   let act : Equiv.Perm (Fin n) → (Fin n → Fin n → Fin n):=fun σ a b =>
    σ (op₀ (σ.symm a) (σ.symm b))
   have hsub : (Sz.filter fun op=>qOf op = qOf op₀) ⊆ Finset.univ.image act:=by
    intro op hop
    rcases _mf.mp hop with ⟨hopS,hq⟩
    have h1 : Assoc op ∧ HasZero op:=(_mf.mp hopS).2
    simp only [qOf,dif_pos h1,dif_pos h₀, Option.some.injEq] at hq
    have hiso : Iso op₀ op:=by
     have heqv : Equivalence
       (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op}=>Iso s.1 t.1) :=
      ⟨fun s=>iso_refl s.1,fun h=>iso_symm h,fun h1 h2=>iso_trans h1 h2⟩
     exact iso_symm (Quotient.exact (s:=⟨_,heqv⟩) hq)
    rcases hiso with ⟨σ, hσ⟩
    refine _mi.mpr ⟨σ, _mu _, ?_⟩
    funext a b; simp [act,hσ]
   calc
    (Sz.filter fun op=>qOf op = qOf op₀).card
     ≤ (Finset.univ.image act).card:=_cc hsub
    _≤(Finset.univ : Finset (Equiv.Perm (Fin n))).card:=_ci
    _ = n.factorial:=by rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
 exact hF0_Sz.trans hSz_le
lemma classesWithZero_pos {n : ℕ} (hn : 2 ≤ n) : 0 < classesWithZero n:=by
 have:=F0_le_classesWithZero_mul_factorial hn
 have hpos:=F0_pos hn
 rcases Nat.eq_zero_or_pos (classesWithZero n) with h0 | hp
 ·rw [h0,zero_mul] at this; omega
 ·exact hp
lemma eventually_log_F0_shift : ∀ᶠ n : ℕ in atTop,
  let L:=log (n:ℝ)
  ∀ s : ℕ,1 ≤ s → s ≤ n/2 →
   log (F0 (n - s) : ℝ) - log (F0 n : ℝ) ≤
    -(s:ℝ)*(2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L)*(L - log (5*L)):=by
 obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp eventually_phi_gaps
 filter_upwards [Filter.eventually_ge_atTop (max (2*N₀ + 10) 1000),tendsto_log_nat.eventually_gt_atTop 1000] with n hn hL
 dsimp only at hL ⊢
 set L:=log (n:ℝ)
 have hLpos : 0 < L:=by linarith
 have hn1 : 1 ≤ n:=by omega
 have hn_pos : (0:ℝ)<(n:ℝ):=_np.mpr hn1
 intro s hs1 hs2
 set N' := n - s
 have hN'ge : N₀ ≤ N' := by omega
 have hN'2 : 2 ≤ N' := by omega
 obtain ⟨m,hmI,hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 N')
  (Finset.nonempty_Ico.mpr (by omega)) (fun k=>k^((N' - k)^2))
 rcases _mo.mp hmI with ⟨hm1,hmN'⟩
 have hlogF' : log (F0 N' : ℝ)=phi N' m:=by
  change log (((Finset.Ico 1 N').sup _ : ℕ) : ℝ)=_
  rw [hsup]; simp [phi,Real.log_pow]
 rcases hN₀ N' hN'ge with ⟨hlo,_,hhi,_⟩
 set L' := log (N' : ℝ)
 have hN'pos : (0:ℝ)<(N' : ℝ):=by positivity
 have hL'le : L' ≤ L:=_le hN'pos (by exact_mod_cast (show N' ≤ n by omega))
 have hL'pos : 0 < L' := _lp (by exact_mod_cast (show 1 < N' by omega))
 have hm_ge' : 9/20*(N' : ℝ)/L' ≤ (m:ℝ):=by
  by_contra hlt; push Not at hlt
  have h0:=hlo m hm1 hlt
  have hp : 0<(N' : ℝ)^2:=sq_pos_of_pos hN'pos
  rw [hlogF', sub_self] at h0; linarith only [h0,hp]
 have hm_le' : (m:ℝ)≤11/20*(N' : ℝ)/L' := by
  by_contra hgt; push Not at hgt
  have h0:=hhi m hgt hmN'
  have hp : 0<(N' : ℝ)^2:=sq_pos_of_pos hN'pos
  rw [hlogF', sub_self] at h0; linarith only [h0,hp]
 have hN'half : (n:ℝ)/2≤(N' : ℝ):=by
  have : n≤2*N' := by omega
  have : (n:ℝ)≤2*(N' : ℝ):=by exact_mod_cast this
  linarith
 have hm_ge : (n:ℝ)/(5*L)≤(m:ℝ):=by
  calc
   (n:ℝ)/(5*L)≤9/20*((n:ℝ)/2)/L:=by
     rw [div_le_div_iff₀ (by positivity) hLpos]
     have hnl : 0≤(n:ℝ)*L:=mul_nonneg hn_pos.le hLpos.le
     linarith only [hnl,
      show (n:ℝ)*L=1*((n:ℝ)*L) by ring,
      show 9/20*((n:ℝ)/2)*(5*L)=9/8*((n:ℝ)*L) by ring]
   _≤9/20*(N' : ℝ)/L:=by
     refine div_le_div_of_nonneg_right (by linarith) hLpos.le
   _≤9/20*(N' : ℝ)/L' :=
     div_le_div_of_nonneg_left (by positivity) hL'pos hL'le
   _≤(m:ℝ):=hm_ge'
 have hm_le : (m:ℝ)≤(n:ℝ)/L:=by
  have hL'ge : 9/10*L ≤ L' := by
   have:=_le (by positivity) hN'half
   rw [_ld hn_pos.ne' (by norm_num)] at this
   linarith [Real.log_two_lt_d9]
  have hN'n : (N' : ℝ)≤(n:ℝ):=by exact_mod_cast (show N' ≤ n by omega)
  calc
   (m:ℝ)≤11/20*(N' : ℝ)/L' := hm_le'
   _≤11/20*(n:ℝ)/(9/10*L) :=
     div_le_div₀ (by positivity) (by linarith) (by positivity) hL'ge
   _≤(n:ℝ)/L:=by
     rw [div_le_div_iff₀ (by positivity) hLpos]
     have hnl : 0≤(n:ℝ)*L:=mul_nonneg hn_pos.le hLpos.le
     linarith only [hnl,
      show 11/20*(n:ℝ)*L=11/20*((n:ℝ)*L) by ring,
      show (n:ℝ)*(9/10*L)=9/10*((n:ℝ)*L) by ring]
 have hlogm_ge : L - log (5*L) ≤ log (m:ℝ):=by
  rw [← _ld hn_pos.ne' (by positivity)]
  exact _le (by positivity) hm_ge
 have hlogF_ge : phi n m ≤ log (F0 n : ℝ):=phi_le_log_F0 hm1 (by omega)
 have hdiff_phi : phi N' m - phi n m =
   -(s:ℝ)*(2*(n:ℝ) - (s:ℝ) - 2*(m:ℝ))*log (m:ℝ):=by
  dsimp [phi]
  rw [Nat.cast_sub hmN'.le,Nat.cast_sub (show m ≤ n by omega),
   show (N' : ℝ)=(n:ℝ) - (s:ℝ) by exact Nat.cast_sub (by omega)]
  ring
 have hfac_nn : 0≤2*(n:ℝ) - (s:ℝ) - 2*(m:ℝ):=by
  have hs_r : (s:ℝ)≤(n:ℝ)/2:=by
   have : (2:ℝ)*(s:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*s ≤ n by omega)
   linarith
  have hm_r : (m:ℝ)≤(n:ℝ)/10 :=
   hm_le.trans (by
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    exact _ll (by linarith only [hL]) hn_pos.le)
  linarith only [hs_r,hm_r,hn_pos]
 have hprod : (s:ℝ)*(2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L)*(L - log (5*L)) ≤
   (s:ℝ)*(2*(n:ℝ) - (s:ℝ) - 2*(m:ℝ))*log (m:ℝ):=by
  have hs_nn : (0:ℝ)≤(s:ℝ):=_nc (α := ℝ) s
  have hfac2 : 2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L ≤
    2*(n:ℝ) - (s:ℝ) - 2*(m:ℝ):=by
   rw [mul_div_assoc]; linarith only [hm_le]
  rcases le_or_gt (L - log (5*L)) 0 with hneg | hpos
  ·refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ hneg)
    (mul_nonneg (mul_nonneg hs_nn hfac_nn) (_ln (by exact_mod_cast hm1)))
   refine mul_nonneg hs_nn ?_
   have hs_r : (s:ℝ)≤(n:ℝ)/2:=by
    have h2s : (2:ℝ)*(s:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*s ≤ n by omega)
    linarith only [h2s]
   have h2L : 2*(n:ℝ)/L≤(n:ℝ)/2:=by
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    linarith only [_ll (show (4:ℝ) ≤ L by linarith only [hL]) hn_pos.le]
   linarith only [hs_r,h2L,hn_pos]
  ·refine mul_le_mul (_ll hfac2 hs_nn) hlogm_ge hpos.le
    (mul_nonneg hs_nn hfac_nn)
 linarith
theorem eventually_classesNoZero_div_le : ∀ᶠ n : ℕ in atTop,(classesNoZero n : ℝ)/(classesWithZero n : ℝ) ≤ exp (-(1/2)*(n:ℝ)*log n):=by
 obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp labelled_semigroups_upper
 filter_upwards [Filter.eventually_ge_atTop (max (2*N₁ + 20) 10000),eventually_log_F0_ge,eventually_log_F0_shift,tendsto_log_nat.eventually_gt_atTop 10000,tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000))]
  with n hn hF0_ge hshift hL hrat
 dsimp only at hF0_ge hshift hL hrat
 set L:=log (n:ℝ)
 have hLpos : 0 < L:=by linarith
 have hn2 : 2 ≤ n:=by omega
 have hnpos : (0:ℝ)<(n:ℝ):=by positivity
 have hcz_pos : (0:ℝ)<(classesWithZero n : ℝ):=_np.mpr (classesWithZero_pos hn2)
 have hF0_pos : (0:ℝ)<(F0 n : ℝ):=_np.mpr (F0_pos hn2)
 have hfac_le : (n.factorial : ℝ)≤(n:ℝ)^n:=by
  exact_mod_cast Nat.factorial_le_pow n
 have hcz_inv : (1:ℝ)/(classesWithZero n : ℝ)≤(n:ℝ)^n/(F0 n : ℝ):=by
  rw [div_le_div_iff₀ hcz_pos hF0_pos,one_mul]
  have:=(Nat.cast_le (α := ℝ)).mpr (F0_le_classesWithZero_mul_factorial hn2)
  rw [Nat.cast_mul] at this
  exact this.trans ((_ll hfac_le hcz_pos.le).trans
   (le_of_eq (mul_comm _ _)))
 have hlog5L : log (5*L) ≤ L/100:=by
  have h1 : log (2*L)<1/1000*L:=(div_lt_iff₀ hLpos).mp hrat
  have h2 : 5*L=(5/2)*(2*L):=by ring
  rw [h2,_lm (by norm_num) (by positivity)]
  have h3 : log (5/2 : ℝ)<2:=by
   have:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/2); linarith
  linarith
 have hlog2 : log 2<1:=lt_trans Real.log_two_lt_d9 (by norm_num)
 have hlog4 : log 4<2:=by
  rw [show (4:ℝ)=2*2 by norm_num,_lm (by norm_num) (by norm_num)]
  linarith only [hlog2]
 have hnL : 1000*L≤(n:ℝ):=by
  have h:=Real.sum_le_exp_of_nonneg hLpos.le 3
  rw [Real.exp_log hnpos] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,Nat.cast_one,pow_zero,pow_one,div_one,zero_add] at h
  nlinarith only [h,hL]
 have hterm : ∀ r ∈ Finset.Icc 2 n,((4^r * simpleCount r * r^((r+1)*(n - r))*(allSemigroups (n - r+1)).card : ℕ) : ℝ)*((n:ℝ)^n/(F0 n : ℝ)) ≤
    exp (-(3/5)*(n:ℝ)*L):=by
  intro r hr
  rcases _mc.mp hr with ⟨hr2,hrn⟩
  have hr_pos : (0:ℝ)<(r:ℝ):=by positivity
  have hlogr_le : log (r:ℝ) ≤ L:=_le hr_pos (by exact_mod_cast hrn)
  have hsim : (simpleCount r : ℝ)≤((r:ℝ)^(r*(Nat.log 2 r+8))):=by
   exact_mod_cast simpleCount_le hr2
  have hlog_sim : log ((r:ℝ)^(r*(Nat.log 2 r+8))) ≤
    (r:ℝ)*(2*log (r:ℝ)+8)*log (r:ℝ):=by
   rw [Real.log_pow]; push_cast
   have hnatlog : (Nat.log 2 r : ℝ)≤2*log (r:ℝ):=by
    have hpow : (2:ℝ)^Nat.log 2 r≤(r:ℝ):=by
     exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hl:=_le (by positivity) hpow
    rw [Real.log_pow] at hl
    have hl2 : (1/2 : ℝ) < log 2:=lt_trans (by norm_num) Real.log_two_gt_d9
    have hnn : (0:ℝ)≤(Nat.log 2 r : ℝ):=_nc (α := ℝ) _
    nlinarith only [hl,hl2,hnn]
   have hlr_nn : 0 ≤ log (r:ℝ) :=
    _ln (by exact_mod_cast (show 1 ≤ r by omega))
   exact _lr
    (_ll (by linarith only [hnatlog]) hr_pos.le) hlr_nn
  rcases le_or_gt r (n/2+1) with hr_lo | hr_hi
  ·
   set s:=r - 1
   have hs1 : 1 ≤ s:=by omega
   have hs2 : s ≤ n/2:=by omega
   have hN1_le : N₁ ≤ n - s:=by omega
   have hns_eq : n - r+1=n - s:=by omega
   rw [hns_eq]
   have hlab : ((allSemigroups (n - s)).card : ℝ) ≤
     ((n - s : ℕ) : ℝ)^(((n - s : ℕ) : ℝ)/3)*(F0 (n - s) : ℝ):=hN₁ (n - s) hN1_le
   have hF0s_pos : (0:ℝ)<(F0 (n - s) : ℝ):=_np.mpr (F0_pos (by omega))
   have hns_pos : (0:ℝ)<((n - s : ℕ) : ℝ):=_np.mpr (by omega)
   set U : ℝ:=(4:ℝ)^r*(r:ℝ)^(r*(Nat.log 2 r+8))*(r:ℝ)^((r+1)*(n - r))*(((n - s : ℕ) : ℝ)^(((n - s : ℕ) : ℝ)/3)*(F0 (n - s) : ℝ))*((n:ℝ)^n/(F0 n : ℝ))
   have hle_U : ((4^r * simpleCount r * r^((r+1)*(n - r))*(allSemigroups (n - s)).card : ℕ) : ℝ)*((n:ℝ)^n/(F0 n : ℝ)) ≤ U:=by
    dsimp [U]; push_cast
    refine _lr ?_ (by positivity)
    refine mul_le_mul ?_ hlab (_nc (α := ℝ) _) (by positivity)
    refine _lr ?_ (by positivity)
    exact _ll hsim (by positivity)
   refine hle_U.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
   have hlogU : log U ≤
     2*(r:ℝ)+(r:ℝ)*(2*L+8)*L +
     ((r:ℝ)+1)*((n:ℝ) - (r:ℝ))*log (r:ℝ) +
     1/3*(n:ℝ)*L+(n:ℝ)*L +
     (log (F0 (n - s) : ℝ) - log (F0 n : ℝ)):=by
    dsimp [U]
    rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_ld (by positivity) hF0_pos.ne', Real.log_pow,Real.log_pow,Real.log_pow,Real.log_rpow hns_pos]
    push_cast
    rw [Nat.cast_sub hrn]
    have hns_log : ((n - s : ℕ) : ℝ)/3*log ((n - s : ℕ) : ℝ)≤1/3*(n:ℝ)*L :=
     by
     have h1 : ((n - s : ℕ) : ℝ)≤(n:ℝ):=by exact_mod_cast (show n - s ≤ n by omega)
     have h2 : log ((n - s : ℕ) : ℝ) ≤ L:=_le hns_pos h1
     have h3 : 0 ≤ log ((n - s : ℕ) : ℝ) :=
      _ln (by exact_mod_cast (show 1 ≤ n - s by omega))
     have hm:=mul_le_mul (show ((n - s : ℕ) : ℝ)/3≤1/3*(n:ℝ) by linarith only [h1])
      h2 h3 (by positivity)
     exact hm
    have hsim2 : (r:ℝ)*(2*log (r:ℝ)+8)*log (r:ℝ) ≤
      (r:ℝ)*(2*L+8)*L:=by
     have hlr_nn : 0 ≤ log (r:ℝ) :=
      _ln (by exact_mod_cast (show 1 ≤ r by omega))
     have hm:=mul_le_mul (show 2*log (r:ℝ)+8≤2*L+8 by
      linarith only [hlogr_le]) hlogr_le hlr_nn (by positivity)
     have hm2:=_ll hm hr_pos.le
     linarith only [hm2,
      show (r:ℝ)*((2*log (r:ℝ)+8)*log (r:ℝ)) =
       (r:ℝ)*(2*log (r:ℝ)+8)*log (r:ℝ) by ring,
      show (r:ℝ)*((2*L+8)*L)=(r:ℝ)*(2*L+8)*L by ring]
    have h4le : (r:ℝ)*log 4≤2*(r:ℝ):=by
     linarith only [_ll hlog4.le hr_pos.le]
    have hlog_sim' : ((r:ℝ)*((Nat.log 2 r : ℝ)+8))*log (r:ℝ) ≤
      (r:ℝ)*(2*log (r:ℝ)+8)*log (r:ℝ):=by
     rw [Real.log_pow] at hlog_sim; push_cast at hlog_sim; exact hlog_sim
    have hnpow : log ((n:ℝ)^n)=(n:ℝ)*L:=by rw [Real.log_pow]
    linarith only [h4le,hlog_sim', hsim2,hns_log,hnpow]
   have hsh:=hshift s hs1 hs2
   have hLL : 99/100*L ≤ L - log (5*L):=by linarith
   have hsr : (s:ℝ)=(r:ℝ) - 1:=by
    rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
   have hsh2 : log (F0 (n - s) : ℝ) - log (F0 n : ℝ) ≤
     -(98/100)*(s:ℝ)*(2*(n:ℝ) - (s:ℝ))*L:=by
    have hs_half : (s:ℝ)≤(n:ℝ)/2:=by
     have : (2:ℝ)*(s:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*s ≤ n by omega)
     linarith
    have h1 : 99/100*(2*(n:ℝ) - (s:ℝ)) ≤
      2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L:=by
     have h2nL : 2*(n:ℝ)/L≤1/100*(n:ℝ):=by
      rw [div_le_iff₀ hLpos]
      linarith only [_ll (show (200 : ℝ) ≤ L by linarith only [hL])
       hnpos.le]
     linarith only [h2nL,hs_half,hnpos]
    have h2 : (98/100)*(s:ℝ)*(2*(n:ℝ) - (s:ℝ))*L ≤
      (s:ℝ)*(2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L)*(L - log (5*L)):=by
     have hm:=mul_le_mul h1 hLL (by positivity) (by linarith only [h1,hs_half,hnpos])
     have hm2:=_ll hm (_nc (α := ℝ) s)
     have hnn : 0≤(s:ℝ)*(2*(n:ℝ) - (s:ℝ))*L :=
      mul_nonneg (mul_nonneg (_nc (α := ℝ) s)
       (by linarith only [hs_half,hnpos])) hLpos.le
     linarith only [hm2,hnn,
      show (s:ℝ)*(99/100*(2*(n:ℝ) - (s:ℝ))*(99/100*L)) =
       (9801/10000)*((s:ℝ)*(2*(n:ℝ) - (s:ℝ))*L) by ring,
      show (s:ℝ)*((2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L)*(L - log (5*L))) =
       (s:ℝ)*(2*(n:ℝ) - (s:ℝ) - 2*(n:ℝ)/L)*(L - log (5*L)) by ring]
    linarith only [hsh,h2]
   rcases le_or_gt r 4 with hr4 | hr5
   ·have hr_le4 : (r:ℝ)≤4:=by exact_mod_cast hr4
    have hs_ge1 : (1:ℝ)≤(s:ℝ):=by exact_mod_cast hs1
    have hs_le3 : (s:ℝ)≤3:=by linarith only [hsr,hr_le4]
    have hlr2 : log (r:ℝ)≤2 :=
     (_le hr_pos hr_le4).trans hlog4.le
    have hlr_nn : 0 ≤ log (r:ℝ) :=
     _ln (by exact_mod_cast (show 1 ≤ r by omega))
    have hact_b : ((r:ℝ)+1)*((n:ℝ) - (r:ℝ))*log (r:ℝ)≤10*(n:ℝ):=by
     have hc10 : ((r:ℝ)+1)*log (r:ℝ)≤10:=by
      nlinarith only [hr_le4,hlr2,hlr_nn,hr_pos]
     have hr_n : (r:ℝ)≤(n:ℝ):=by exact_mod_cast hrn
     nlinarith only [hc10,hr_n,hr_pos,hlr_nn]
    have hsh_b : (s:ℝ)*(2*(n:ℝ) - (s:ℝ)) ≥ 2*(n:ℝ) - 3:=by
     nlinarith only [hs_ge1,hs_le3,hnL,hL]
    have hsim_b : 2*(r:ℝ)+(r:ℝ)*(2*L+8)*L≤1/100*(n:ℝ)*L:=by
     have h1 : (r:ℝ)*(2*L+8)≤9*L:=by nlinarith only [hr_le4,hr_pos,hL]
     have h2:=_lr h1 hLpos.le
     have h3 : 9*L≤1/101*(n:ℝ):=by linarith only [hnL,hL]
     have h4:=_lr h3 hLpos.le
     have h5 : 2*(r:ℝ)≤1/10100*(n:ℝ)*L:=by
      nlinarith only [hr_le4,hnL,hL]
     linarith only [h2,h4,h5]
    have h10n : 10*(n:ℝ)≤1/100*(n:ℝ)*L:=by nlinarith only [hnpos,hL]
    nlinarith only [hlogU,hsh2,hsh_b,hact_b,hsim_b,h10n,hL,hnL]
   ·have hs_ge4 : (4:ℝ)≤(s:ℝ):=by exact_mod_cast (show 4 ≤ s by omega)
    have hs_half : (s:ℝ)≤(n:ℝ)/2:=by
     have h2s : (2:ℝ)*(s:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*s ≤ n by omega)
     linarith only [h2s]
    have hact_b : ((r:ℝ)+1)*((n:ℝ) - (r:ℝ))*log (r:ℝ) ≤
      ((s:ℝ)+2)*((n:ℝ) - (s:ℝ) - 1)*L:=by
     have hrs : (r:ℝ)=(s:ℝ)+1:=by linarith only [hsr]
     rw [hrs]
     have hnn : 0≤((s:ℝ)+2)*((n:ℝ) - (s:ℝ) - 1):=by
      nlinarith only [hs_ge4,hs_half,hnL,hL]
     have hlr' : log ((s:ℝ)+1) ≤ L:=by rwa [← hrs]
     exact (le_of_eq (by ring)).trans (_ll hlr' hnn)
    have hsim_b : 2*(r:ℝ)+(r:ℝ)*(2*L+8)*L≤1/50*(s:ℝ)*(n:ℝ)*L:=by
     have hr_s : (r:ℝ)≤2*(s:ℝ):=by linarith only [hsr,hs_ge4]
     have h1 : 2*L+8≤3*L:=by linarith only [hL]
     have h2 : (r:ℝ)*(2*L+8)*L≤6*(s:ℝ)*L^2:=by
      have hm:=_lr
       (mul_le_mul hr_s h1 (by linarith only [hL]) (by linarith only [hs_ge4])) hLpos.le
      linarith only [hm,
       show 2*(s:ℝ)*(3*L)*L=6*(s:ℝ)*L^2 by ring]
     have h3 : 6*L≤1/100*(n:ℝ):=by linarith only [hnL]
     have h4 : 6*(s:ℝ)*L^2≤1/100*(s:ℝ)*(n:ℝ)*L:=by
      have hm:=_lr
       (_ll h3 (by linarith only [hs_ge4])) hLpos.le
      linarith only [hm,
       show (s:ℝ)*(6*L)*L=6*(s:ℝ)*L^2 by ring,
       show (s:ℝ)*(1/100*(n:ℝ))*L=1/100*(s:ℝ)*(n:ℝ)*L by ring]
     have h5 : 2*(r:ℝ)≤1/100*(s:ℝ)*(n:ℝ)*L:=by
      have hnl1 : (400 : ℝ)≤(n:ℝ)*L:=by nlinarith only [hnL,hL]
      have hm:=_ll hnl1 (show (0:ℝ)≤(s:ℝ) by
       linarith only [hs_ge4])
      linarith only [hm,hr_s,
       show (s:ℝ)*((n:ℝ)*L)=(s:ℝ)*(n:ℝ)*L by ring]
     linarith only [h2,h4,h5]
    rcases eq_or_lt_of_le (show 5 ≤ r by omega) with rfl | hr6
    ·have hlr2 : log (5:ℝ)≤2:=by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (2.7 : ℝ) < exp 1:=lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : exp (2:ℝ)=exp 1*exp 1:=by
       rw [← Real.exp_add]; norm_num
      nlinarith only [he1,he2]
     have hact5 : ((5:ℝ)+1)*((n:ℝ) - (5:ℝ))*log (5:ℝ)≤12*(n:ℝ):=by
      have hl5 : 0 ≤ log (5:ℝ):=_ln (by norm_num)
      nlinarith only [hlr2,hl5,hnL,hL]
     have hs4 : (s:ℝ)=4:=by dsimp [s]
     rw [hs4] at hsh2 hsim_b
     push_cast at hlogU
     nlinarith only [hlogU,hsh2,hsim_b,hact5,hnL,hL]
    ·have hs_ge5 : (5:ℝ)≤(s:ℝ):=by exact_mod_cast (show 5 ≤ s by omega)
     have hpoly : -(98/100)*(s:ℝ)*(2*(n:ℝ) - (s:ℝ))+((s:ℝ)+2)*((n:ℝ) - (s:ℝ) - 1)+4/3*(n:ℝ)+1/50*(s:ℝ)*(n:ℝ) ≤ -(3/5)*(n:ℝ):=by
      nlinarith only [hs_ge5,sq_nonneg (s:ℝ),hnpos]
     have hm:=_lr hpoly hLpos.le
     linarith only [hlogU,hsh2,hact_b,hsim_b,hm]
  ·
   set k:=n - r+1
   have hk1 : 1 ≤ k:=by omega
   have hk_half : (k:ℝ)≤(n:ℝ)/2:=by
    have : (2:ℝ)*(k:ℝ)≤(n:ℝ):=by exact_mod_cast (show 2*k ≤ n by omega)
    linarith
   have htriv : (allSemigroups k).card ≤ k^(k^2):=by
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    simp only [Fintype.card_fun,Fintype.card_fin]
    rw [← pow_mul,← sq]
   set U : ℝ:=(4:ℝ)^r*(r:ℝ)^(r*(Nat.log 2 r+8))*(r:ℝ)^((r+1)*(n - r))*(k:ℝ)^(k^2)*((n:ℝ)^n/(F0 n : ℝ))
   have hle_U : ((4^r * simpleCount r * r^((r+1)*(n - r))*(allSemigroups k).card : ℕ) : ℝ)*((n:ℝ)^n/(F0 n : ℝ)) ≤ U:=by
    dsimp [U]; push_cast
    refine _lr ?_ (by positivity)
    refine mul_le_mul ?_ (by exact_mod_cast htriv) (_nc (α := ℝ) _) (by positivity)
    refine _lr ?_ (by positivity)
    exact _ll hsim (by positivity)
   refine hle_U.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
   dsimp [U]
   rw [_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_lm (by positivity) (by positivity),_ld (by positivity) hF0_pos.ne', Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
   push_cast
   have _:=hnL
   have hr_n : (r:ℝ)≤(n:ℝ):=by exact_mod_cast hrn
   have hnr_half : ((n - r : ℕ) : ℝ)≤(n:ℝ)/2:=by
    have : ((n - r : ℕ) : ℝ)≤(k:ℝ):=by exact_mod_cast (show n - r ≤ k by omega)
    linarith
   have hact_hi : ((r:ℝ)+1)*((n - r : ℕ) : ℝ)*log (r:ℝ) ≤
     ((n:ℝ)+1)*((n:ℝ)/2)*L:=by
    refine mul_le_mul (mul_le_mul (by linarith) hnr_half (_nc (α :=
     ℝ) _) (by positivity))
     hlogr_le (_ln (by exact_mod_cast (show 1 ≤ r by omega))) (by positivity)
   have hcomb : ((r:ℝ)+1)*((n - r : ℕ) : ℝ)*log (r:ℝ)+(k:ℝ)^2*log (k:ℝ)≤3/4*(n:ℝ)^2*L+(n:ℝ)*L:=by
    have hk_nn : (0:ℝ)≤(k:ℝ):=_nc (α := ℝ) k
    have h1 : ((n:ℝ)+1)*((n - r : ℕ) : ℝ)+(k:ℝ)^2 ≤
      3/4*(n:ℝ)^2+(n:ℝ):=by
     have hnr_k : ((n - r : ℕ) : ℝ)≤(k:ℝ):=by exact_mod_cast (show n - r ≤ k by omega)
     nlinarith only [hk_nn,hk_half,hnr_k,hnpos]
    have hlr_nn : 0 ≤ log (r:ℝ) :=
     _ln (by exact_mod_cast (show 1 ≤ r by omega))
    have hlk_le : log (k:ℝ) ≤ L :=
     _le (by positivity) (by linarith only [hk_half,hnpos])
    have ha1 : ((r:ℝ)+1)*((n - r : ℕ) : ℝ)*log (r:ℝ) ≤
      ((n:ℝ)+1)*((n - r : ℕ) : ℝ)*L :=
     mul_le_mul (_lr (by linarith only [hr_n])
      (_nc (α := ℝ) _)) hlogr_le hlr_nn (by positivity)
    have ha2 : (k:ℝ)^2*log (k:ℝ)≤(k:ℝ)^2*L :=
     _ll hlk_le (sq_nonneg _)
    have hm:=_lr h1 hLpos.le
    linarith only [ha1,ha2,hm,
     show (((n:ℝ)+1)*((n - r : ℕ) : ℝ)+(k:ℝ)^2)*L =
      ((n:ℝ)+1)*((n - r : ℕ) : ℝ)*L+(k:ℝ)^2*L by ring,
     show (3/4*(n:ℝ)^2+(n:ℝ))*L =
      3/4*(n:ℝ)^2*L+(n:ℝ)*L by ring]
   have hF0_9 : 9/10*(n:ℝ)^2*L ≤ log (F0 n : ℝ):=by
    have h1 : log (2*L)<1/1000*L:=(div_lt_iff₀ hLpos).mp hrat
    have h2 : 4*log (2*L)/L<4/1000:=by
     rw [mul_div_assoc]; linarith only [hrat]
    have hc : 9/10*L ≤ L - log (2*L) - 1 - 4*log (2*L)/L:=by
     linarith only [h1,h2,hL]
    linarith only [hF0_ge,_ll hc (sq_nonneg (n:ℝ)),
     show (n:ℝ)^2*(9/10*L)=9/10*(n:ℝ)^2*L by ring]
   have hsim_hi : (r:ℝ)*((Nat.log 2 r : ℝ)+8)*log (r:ℝ) ≤
     1/50*(n:ℝ)^2*L:=by
    have hs1 : (r:ℝ)*(2*log (r:ℝ)+8)*log (r:ℝ) ≤
      (n:ℝ)*(2*L+8)*L:=by
     have hlr_nn : 0 ≤ log (r:ℝ) :=
      _ln (by exact_mod_cast (show 1 ≤ r by omega))
     have h1 : (r:ℝ)*(2*log (r:ℝ)+8)≤(n:ℝ)*(2*L+8) :=
      mul_le_mul hr_n (by linarith only [hlogr_le]) (by positivity) hnpos.le
     exact mul_le_mul h1 hlogr_le hlr_nn (by positivity)
    have hs2 : (r:ℝ)*((Nat.log 2 r : ℝ)+8)*log (r:ℝ) =
      log ((r:ℝ)^(r*(Nat.log 2 r+8))):=by rw [Real.log_pow]; push_cast; rfl
    have hs3 : 2*L+8≤1/50*(n:ℝ):=by linarith only [hnL,hL]
    have hs4:=_lr (_ll hs3 hnpos.le) hLpos.le
    linarith only [hlog_sim,hs1,hs2,hs4,
     show (n:ℝ)*(1/50*(n:ℝ))*L=1/50*(n:ℝ)^2*L by ring]
   have h4r : (r:ℝ)*log 4≤1/100*(n:ℝ)^2*L:=by
    have h1 : (r:ℝ)*log 4≤2*(n:ℝ):=by
     nlinarith only [hr_n,hr_pos,hlog4]
    have h2 : 2*(n:ℝ)≤1/100*(n:ℝ)^2*L:=by
     have hm:=_ll (show (2:ℝ)≤1/100*(n:ℝ)*L by
      nlinarith only [hnL,hL]) hnpos.le
     linarith only [hm,
      show (n:ℝ)*(1/100*(n:ℝ)*L)=1/100*(n:ℝ)^2*L by ring]
    linarith only [h1,h2]
   have hnL2 : 2*(n:ℝ)*L≤1/100*(n:ℝ)^2*L:=by
    have hm:=_lr
     (_ll (show (2:ℝ)≤1/100*(n:ℝ) by
      linarith only [hnL,hL]) hnpos.le) hLpos.le
    linarith only [hm,
     show (n:ℝ)*(1/100*(n:ℝ))*L=1/100*(n:ℝ)^2*L by ring]
   have hgap : (3/5)*(n:ℝ)*L≤1/10*(n:ℝ)^2*L:=by
    linarith only [hnL2,mul_pos hnpos hLpos]
   have hnpow : log ((n:ℝ)^n)=(n:ℝ)*L:=by rw [Real.log_pow]
   linarith only [hcomb,hF0_9,hsim_hi,h4r,hnL2,hgap,hnpow]
 calc
  (classesNoZero n : ℝ)/(classesWithZero n : ℝ)
   = (classesNoZero n : ℝ)*(1/(classesWithZero n : ℝ)):=by ring
  _≤(classesNoZero n : ℝ)*((n:ℝ)^n/(F0 n : ℝ)) :=
    _ll hcz_inv (_nc (α := ℝ) _)
  _≤(∑ r ∈ Finset.Icc 2 n,((4^r * simpleCount r * r^((r+1)*(n - r))*(allSemigroups (n - r+1)).card : ℕ) : ℝ)*((n:ℝ)^n/(F0 n : ℝ))):=by
    rw [← Finset.sum_mul]
    refine _lr ?_ (by positivity)
    exact_mod_cast classesNoZero_le hn2
  _ ≤ ∑ _r ∈ Finset.Icc 2 n,exp (-(3/5)*(n:ℝ)*L) :=
    _su hterm
  _≤(n:ℝ)*exp (-(3/5)*(n:ℝ)*L):=by
    rw [Finset.sum_const,nsmul_eq_mul]
    refine _lr ?_ (_ep _).le
    rw [Nat.card_Icc]; exact_mod_cast (show n+1 - 2 ≤ n by omega)
  _ = exp (L - 3/5*(n:ℝ)*L):=by
    have heq : (n:ℝ)=exp L:=(Real.exp_log hnpos).symm
    conv_lhs=>arg 1; rw [heq]
    rw [← Real.exp_add]; congr 1; ring
  _ ≤ exp (-(1/2)*(n:ℝ)*L) :=
    Real.exp_le_exp.mpr (by nlinarith only [hnL,hL])
lemma tendsto_classesNoZero_div_classesWithZero :
  Tendsto (fun n=>(classesNoZero n : ℝ)/(classesWithZero n : ℝ)) atTop (nhds 0):=by
 refine squeeze_zero' (Eventually.of_forall fun n=>by positivity)
  eventually_classesNoZero_div_le ?_
 have h1 : Tendsto (fun n : ℕ => -(1/2)*(n:ℝ)*log (n:ℝ)) atTop atBot:=by
  refine Filter.tendsto_atBot.mpr fun B => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max 1 (-2*B)),tendsto_log_nat.eventually_gt_atTop 1] with n hn hL
  have hn1 : (1:ℝ)<(n:ℝ):=lt_of_le_of_lt (le_max_left _ _) hn
  have hnB : -2*B<(n:ℝ):=lt_of_le_of_lt (le_max_right _ _) hn
  nlinarith
 exact Real.tendsto_exp_atBot.comp h1
theorem mathoverflow_476254 :
  Tendsto (fun n=>(classesWithZero n : ℝ)/(classes n : ℝ)) atTop (nhds 1):=by
 have h : Tendsto (fun n : ℕ=>(1:ℝ) /
   (1+(classesNoZero n : ℝ)/(classesWithZero n : ℝ))) atTop (nhds 1):=by
  have hden : Tendsto (fun n : ℕ=>(1:ℝ)+(classesNoZero n : ℝ)/(classesWithZero n : ℝ)) atTop (nhds (1+0)) :=
   tendsto_const_nhds.add tendsto_classesNoZero_div_classesWithZero
  have hq:=Filter.Tendsto.div (tendsto_const_nhds (x:=(1:ℝ))) hden (by norm_num)
  simpa only [Pi.div_def,add_zero,mul_zero,div_one] using hq
 refine h.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 2] with n hn
 have hcz : (0:ℝ)<(classesWithZero n : ℝ):=_np.mpr (classesWithZero_pos hn)
 rw [classes_eq_add n,Nat.cast_add]
 field_simp
end MainTheorem
end Mathoverflow476254
theorem OMA.solution : type_of% @OMA.S_mo_476254.main :=
 Mathoverflow476254.mathoverflow_476254
