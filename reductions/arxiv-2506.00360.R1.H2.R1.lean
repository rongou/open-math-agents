import OMAReductions.R_arxiv_2506_00360_R1

-- Solver B. The partition criterion is Corollary 1.8 of Fang and Xia.

namespace SolverB.Tiling
open OMA.S_arxiv_2506_00360
open Finset
open Classical
private noncomputable def swaps (n : ℕ) : Finset (SymmetricGroup n) := univ.filter (· ∈ transpositions n)
lemma mem_swaps {n : ℕ} {p : SymmetricGroup n} : p ∈ swaps n ↔ p ∈ transpositions n := by simp [swaps]

private def cover {n : ℕ} (Y : Finset (SymmetricGroup n)) : Prop :=
  ∀ g, ∃! ty : SymmetricGroup n × SymmetricGroup n, ty.1 ∈ swaps n ∧ ty.2 ∈ Y ∧ ty.1*ty.2=g

lemma fin_cover {n : ℕ} (ht : Tiles (transpositions n)) : ∃ Y : Finset (SymmetricGroup n), cover Y := by
  classical
  obtain ⟨_,Y,_,hy⟩:=ht
  refine ⟨univ.filter (· ∈ Y),?_⟩
  simpa only [cover,mem_swaps,mem_filter,mem_univ,true_and] using hy

lemma tile_count {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y)
    (P : SymmetricGroup n → Prop) [DecidablePred P] :
    ∑ y ∈ Y, ((swaps n).filter (fun t => P (t*y))).card = (univ.filter P).card := by
  classical
  rw [←card_sigma]
  apply card_bij (fun z _ => z.2*z.1)
  · intro z hz;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sigma.mp hz).2).2⟩
  · rintro ⟨y,t⟩ h ⟨v,s⟩ h' he
    obtain ⟨u,_,hu⟩:=hy (t*y)
    have e1 : (t,y)=u := hu _ ⟨(mem_filter.mp (mem_sigma.mp h).2).1,(mem_sigma.mp h).1,rfl⟩
    have e2 : (s,v)=u := hu _ ⟨(mem_filter.mp (mem_sigma.mp h').2).1,(mem_sigma.mp h').1,he.symm⟩
    have e:=e1.trans e2.symm
    obtain rfl : t=s := congrArg Prod.fst e
    obtain rfl : y=v := congrArg Prod.snd e
    rfl
  · intro g hg;obtain ⟨⟨t,y⟩,h,_⟩:=hy g
    exact ⟨⟨y,t⟩,mem_sigma.mpr ⟨h.2.1,mem_filter.mpr ⟨h.1,h.2.2 ▸ (mem_filter.mp hg).2⟩⟩,h.2.2⟩

lemma cover_size {n : ℕ} {Y : Finset (SymmetricGroup n)} (h : cover Y) :
    (swaps n).card * Y.card=n.factorial := by
  have hs:=tile_count h (fun _ => True)
  simpa [Fintype.card_perm,mul_comm] using hs

lemma swap_move {n : ℕ} {t : SymmetricGroup n} (ht : t ∈ swaps n) {x z : Fin n}
    (h : t x=z) (hx : x≠z) : t=Equiv.swap x z := by
  obtain ⟨a,b,hab,rfl⟩ := mem_swaps.mp ht
  by_cases ha : x=a
  · subst x;rw [Equiv.swap_apply_left] at h;subst z;rfl
  by_cases hb : x=b
  · subst x;rw [Equiv.swap_apply_right] at h;subst z;exact Equiv.swap_comm _ _
  exact False.elim (hx ((Equiv.swap_apply_of_ne_of_ne ha hb).symm.trans h))

lemma moving_set {n : ℕ} (x : Fin n) :
    (swaps n).filter (fun t => t x≠x) = (univ.erase x).image (fun z => Equiv.swap x z) := by
  ext t;constructor
  · intro h;obtain ⟨ht,hm⟩:=mem_filter.mp h
    exact mem_image.mpr ⟨t x,mem_erase.mpr ⟨hm,mem_univ _⟩,(swap_move ht rfl hm.symm).symm⟩
  · intro h;obtain ⟨z,hz,rfl⟩:=mem_image.mp h;have hn:=(mem_erase.mp hz).1
    exact mem_filter.mpr ⟨mem_swaps.mpr ⟨x,z,hn.symm,rfl⟩,by simpa using hn⟩

lemma point_fiber {n : ℕ} (x z : Fin n) :
    ((swaps n).filter (fun t => t x=z)).card = if x=z then (swaps n).card-(n-1) else 1 := by
  by_cases h : x=z
  · subst z;rw [if_pos rfl]
    have hsum:=card_filter_add_card_filter_not (s:=swaps n) (fun t => t x=x)
    have hi : Function.Injective (fun z : Fin n => Equiv.swap x z) := by
      intro a b e;simpa using congrArg (fun (g : SymmetricGroup n) => g x) e
    rw [moving_set,card_image_of_injective _ hi,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hsum
    omega
  · rw [if_neg h]
    have he : (swaps n).filter (fun t => t x=z)={Equiv.swap x z} := by
      ext t;constructor
      · intro h';exact mem_singleton.mpr (swap_move (mem_filter.mp h').1 (mem_filter.mp h').2 h)
      · intro h';obtain rfl:=mem_singleton.mp h'
        exact mem_filter.mpr ⟨mem_swaps.mpr ⟨x,z,h,rfl⟩,Equiv.swap_apply_left ..⟩
    rw [he,card_singleton]

lemma all_point_counts {n : ℕ} (x u v : Fin n) :
    (univ.filter (fun g : SymmetricGroup n => g x=u)).card=(univ.filter (fun g : SymmetricGroup n => g x=v)).card := by
  apply card_bij (fun g _ => Equiv.swap u v*g)
  · intro g hg;refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change Equiv.swap u v (g x)=v;rw [(mem_filter.mp hg).2,Equiv.swap_apply_left]
  · intro g _ k _ he;exact mul_left_cancel he
  · intro g hg;refine ⟨Equiv.swap u v*g,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change Equiv.swap u v (g x)=u;rw [(mem_filter.mp hg).2,Equiv.swap_apply_right]
    · rw [←mul_assoc,Equiv.swap_mul_self,one_mul]
end SolverB.Tiling

namespace SolverB.Tiling
open OMA.S_arxiv_2506_00360 Finset Classical

lemma moves {n : ℕ} (x : Fin n) : ((swaps n).filter (fun t => t x≠x)).card=n-1 := by
  have hi : Function.Injective (fun z : Fin n => Equiv.swap x z) := by
    intro a b e;simpa using congrArg (fun (g : SymmetricGroup n) => g x) e
  rw [moving_set,card_image_of_injective _ hi,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]

lemma twice_swaps (n : ℕ) : 2*(swaps n).card=n*(n-1) := by
  calc 2*(swaps n).card = ∑ t ∈ swaps n, ((univ : Finset (Fin n)).filter (fun x => t x≠x)).card := by
         rw [mul_comm,← sum_const_nat (s:=swaps n) (f:=fun t : SymmetricGroup n => (univ.filter (fun x => t x≠x)).card) (m:=2) ?_]
         intro t ht;obtain ⟨i,j,h,rfl⟩:=mem_swaps.mp ht
         exact Equiv.Perm.card_support_swap h
       _ = ∑ x : Fin n, ((swaps n).filter (fun t => t x≠x)).card := by simp only [card_filter];rw [sum_comm]
       _ = n*(n-1) := by simp [moves]

lemma factor_row {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y) (x z : Fin n)
    (hd : n ≤ (swaps n).card) :
    (univ.filter (fun g : SymmetricGroup n => g x=z)).card =
      Y.card+((swaps n).card-n)*(Y.filter (fun y => y x=z)).card := by
  have hn : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  rw [←tile_count hy]
  change (∑ y ∈ Y, ((swaps n).filter (fun t => t (y x)=z)).card)=_
  simp_rw [point_fiber]
  have E (y : SymmetricGroup n) : (if y x=z then (swaps n).card-(n-1) else 1) =
      1+(if y x=z then (swaps n).card-n else 0) := by split_ifs <;> omega
  simp_rw [E]
  rw [sum_add_distrib]
  simp [sum_ite,mul_comm]

lemma uniform_one {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y) (hn : 4 ≤ n)
    (x u v : Fin n) : (Y.filter (fun y => y x=u)).card=(Y.filter (fun y => y x=v)).card := by
  have ht:=twice_swaps n
  have h3 : 3 ≤ n-1 := by omega
  have H:=Nat.mul_le_mul_left n h3
  have hd : n<(swaps n).card := by omega
  have e:=all_point_counts x u v
  rw [factor_row hy x u hd.le,factor_row hy x v hd.le] at e
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<(swaps n).card-n) (Nat.add_left_cancel e)

lemma size_partner {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y) (hn : 2 ≤ n) :
    Y.card=2*(n-2).factorial := by
  let k:=n-2
  have en : n=k+2 := by dsimp [k];omega
  have hfac : n.factorial=n*(n-1)*(n-2).factorial := by
    rw [en];simp [Nat.factorial_succ,mul_assoc]
  have hs:=cover_size hy
  have hd:=twice_swaps n
  have hp : 0<n*(n-1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc n*(n-1)*Y.card = 2*((swaps n).card*Y.card) := by rw [←hd,mul_assoc]
       _ = _ := by rw [hs,hfac];ring

theorem one_obstruction {n : ℕ} (hn : 4≤n) (h : Tiles (transpositions n)) :
    n ∣ 2*(n-2).factorial := by
  obtain ⟨Y,hy⟩:=fin_cover h
  let x : Fin n:=⟨0,by omega⟩
  have e := card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=fun g : SymmetricGroup n => g x) (fun _ _ => mem_univ _)
  rw [←size_partner hy (by omega)]
  refine ⟨(Y.filter (fun g => g x=x)).card,?_⟩
  calc Y.card = ∑ z : Fin n, (Y.filter (fun g => g x=z)).card := e
       _ = ∑ _ : Fin n, (Y.filter (fun g => g x=x)).card := sum_congr rfl (fun z _ => uniform_one hy hn x z x)
       _ = _ := by simp

theorem prime_not_tiles {n : ℕ} (hn : 4 ≤ n) (hp : n.Prime) : ¬Tiles (transpositions n) := by
  intro h
  rcases hp.dvd_mul.mp (one_obstruction hn h) with he|he
  · have := Nat.le_of_dvd (by decide : 0<2) he;omega
  · have := hp.dvd_factorial.mp he;omega
end SolverB.Tiling

namespace SolverB.Tiling
open OMA.S_arxiv_2506_00360 Finset Classical
lemma norm_cover {n : ℕ} {Y : Finset (SymmetricGroup n)} (h : cover Y) (c : SymmetricGroup n) :
    cover (Y.image (fun y => y*c⁻¹)) := by
  intro g;obtain ⟨⟨t,y⟩,he,hu⟩:=h (g*c)
  refine ⟨(t,y*c⁻¹),⟨he.1,mem_image.mpr ⟨y,he.2.1,rfl⟩,?_⟩,?_⟩
  · change t*(y*c⁻¹)=g;rw [←mul_assoc,he.2.2,mul_inv_cancel_right]
  · rintro ⟨s,z⟩ ⟨hs,hz,hsz⟩
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hz
    have ee : s*b=g*c := by
      change s*(b*c⁻¹)=g at hsz
      rw [←hsz,←mul_assoc,inv_mul_cancel_right]
    have e := hu (s,b) ⟨hs,hb,ee⟩
    obtain rfl : s=t := congrArg Prod.fst e
    obtain rfl : b=y := congrArg Prod.snd e
    rfl

lemma normalized {n : ℕ} (h : Tiles (transpositions n)) :
    ∃ Y : Finset (SymmetricGroup n), cover Y ∧ 1 ∈ Y := by
  obtain ⟨Y,hy⟩:=fin_cover h
  obtain ⟨⟨_,c⟩,hc,_⟩:=hy 1
  exact ⟨_,norm_cover hy c,mem_image.mpr ⟨c,hc.2.1,mul_inv_cancel _⟩⟩

private def allowed {n : ℕ} (y : SymmetricGroup n) : Prop :=
  y=1 ∨ ∀ t ∈ swaps n, ∀ s ∈ swaps n, t*y≠s

lemma admissible {n : ℕ} {Y : Finset (SymmetricGroup n)} (h : cover Y) (h1 : 1 ∈ Y) :
    ∀ y ∈ Y, allowed y := by
  intro y hy;by_cases he : y=1
  · exact Or.inl he
  · right;intro t ht s hs eq
    obtain ⟨u,_,hu⟩:=h s
    have e: (t,y)=(s,1) := (hu _ ⟨ht,hy,eq⟩).trans (hu _ ⟨hs,h1,mul_one _⟩).symm
    exact he (congrArg Prod.snd e)

lemma weighted_cover {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y) (w : SymmetricGroup n → ℤ) :
    ∑ y ∈ Y, ∑ t ∈ swaps n, w (t*y) = ∑ g : SymmetricGroup n, w g := by
  rw [←sum_product']
  apply sum_bij (fun z _ => z.2*z.1)
  · intro _ _;exact mem_univ _
  · rintro ⟨y,t⟩ h1 ⟨v,s⟩ h2 e
    obtain ⟨u,_,hu⟩:=hy (t*y)
    have h : (t,y)=(s,v) := (hu _ ⟨(mem_product.mp h1).2,(mem_product.mp h1).1,rfl⟩).trans
       (hu _ ⟨(mem_product.mp h2).2,(mem_product.mp h2).1,e.symm⟩).symm
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro g _;obtain ⟨⟨t,y⟩,he,_⟩:=hy g
    exact ⟨(y,t),mem_product.mpr ⟨he.2.1,he.1⟩,he.2.2⟩
  · intro _ _;rfl

private def certificate (n : ℕ) : Prop :=
    ∃ w : SymmetricGroup n → ℤ, (∑ g, w g)<0 ∧ ∀ y, allowed y → 0≤∑ t ∈ swaps n, w (t*y)

theorem certified_exclusion {n : ℕ} (hc : certificate n) : ¬Tiles (transpositions n) := by
  intro h;obtain ⟨Y,hy,h1⟩:=normalized h
  obtain ⟨w,hn,hw⟩:=hc
  have hnon:=sum_nonneg (s:=Y) (f:=fun y => ∑ t ∈ swaps n, w (t*y)) (fun y he => hw y (admissible hy h1 y he))
  rw [weighted_cover hy w] at hnon;omega

lemma disjoint_centers {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y) :
    ∀ a ∈ Y, ∀ b ∈ Y, a≠b → ∀ t ∈ swaps n, ∀ s ∈ swaps n, t*a≠s*b := by
  intro a ha b hb hn t ht s hs e
  obtain ⟨v,_,hu⟩:=hy (t*a)
  exact hn (congrArg Prod.snd ((hu (t,a) ⟨ht,ha,rfl⟩).trans (hu (s,b) ⟨hs,hb,e.symm⟩).symm))

lemma sign_swap {n : ℕ} {t : SymmetricGroup n} (ht : t ∈ swaps n) : Equiv.Perm.sign t = -1 := by
  obtain ⟨i,j,hn,rfl⟩:=mem_swaps.mp ht;exact Equiv.Perm.sign_swap hn

lemma sign_card {n : ℕ} (hn : 2≤n) :
    (univ.filter (fun g : SymmetricGroup n => Equiv.Perm.sign g=1)).card =
    (univ.filter (fun g : SymmetricGroup n => Equiv.Perm.sign g=-1)).card := by
  let i : Fin n:=⟨0,by omega⟩
  let j : Fin n:=⟨1,by omega⟩
  have ne : i≠j := by intro e;have h:=congrArg Fin.val e;change 0=1 at h;omega
  let s := Equiv.swap i j
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap ne
  apply card_bij (fun g _ => s*g)
  · intro g hg;exact mem_filter.mpr ⟨mem_univ _,by rw [map_mul,hs,(mem_filter.mp hg).2,mul_one]⟩
  · intro _ _ _ _ he;exact mul_left_cancel he
  · intro g hg;refine ⟨s*g,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [map_mul,hs,(mem_filter.mp hg).2];norm_num
    · rw [←mul_assoc,Equiv.swap_mul_self,one_mul]

lemma sign_fiber {n : ℕ} (y : SymmetricGroup n) (u : ℤˣ) :
    ((swaps n).filter (fun t => Equiv.Perm.sign (t*y)=u)).card =
      if -Equiv.Perm.sign y=u then (swaps n).card else 0 := by
  split_ifs with e
  · rw [filter_true_of_mem];intro t ht;rw [map_mul,sign_swap ht,neg_one_mul,e]
  · rw [filter_false_of_mem,card_empty];intro t ht;rw [map_mul,sign_swap ht,neg_one_mul];exact e

theorem even_size {n : ℕ} {Y : Finset (SymmetricGroup n)} (hy : cover Y) (hn : 2≤n) :
    (Y.filter (fun y => Equiv.Perm.sign y=1)).card=(n-2).factorial := by
  have e:=sign_card hn
  rw [←tile_count hy,←tile_count hy] at e
  simp_rw [sign_fiber] at e
  have eq1 (g : SymmetricGroup n) : -Equiv.Perm.sign g=1 ↔ ¬Equiv.Perm.sign g=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h <;> rw [h] <;> decide
  have eq2 (g : SymmetricGroup n) : -Equiv.Perm.sign g=-1 ↔ Equiv.Perm.sign g=1 := neg_inj
  simp_rw [eq1,eq2] at e
  have hd:=twice_swaps n
  have pos : 0<n*(n-1) := Nat.mul_pos (by omega) (by omega)
  have ee : (Y.filter (fun y => ¬Equiv.Perm.sign y=1)).card=(Y.filter (fun y => Equiv.Perm.sign y=1)).card :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0<(swaps n).card) (by simpa [sum_ite] using e)
  have ht:=card_filter_add_card_filter_not (s:=Y) (fun y => Equiv.Perm.sign y=1)
  rw [ee,size_partner hy hn] at ht
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (by simpa only [two_mul] using ht)

end SolverB.Tiling

namespace SolverB.Tiling
open OMA.S_arxiv_2506_00360 Finset Classical

private def separate {n : ℕ} (E : Finset (SymmetricGroup n)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a≠b → ∀ t ∈ swaps n, ∀ s ∈ swaps n, t*a≠s*b

theorem packing_tiles {n : ℕ} (hn : 2≤n) {E : Finset (SymmetricGroup n)} (h1 : 1 ∈ E)
    (he : ∀ g ∈ E, Equiv.Perm.sign g=1) (hs : separate E) (hsize : (n-2).factorial≤E.card) :
    Tiles (transpositions n) := by
  classical
  let i : Fin n:=⟨0,by omega⟩
  let j : Fin n:=⟨1,by omega⟩
  have ne : i≠j := by intro e;have h:=congrArg Fin.val e;change 0=1 at h;omega
  let c:=Equiv.swap i j
  have hc : c ∈ swaps n := mem_swaps.mpr ⟨_,_,ne,rfl⟩
  let D:=E.image (fun a => a*c)
  let Y:=E ∪ D
  have hodd : ∀ g ∈ D, Equiv.Perm.sign g=-1 := by
    intro g hg;obtain ⟨a,ha,rfl⟩:=mem_image.mp hg;rw [map_mul,he _ ha,sign_swap hc,one_mul]
  have dis : Disjoint E D := disjoint_left.mpr (fun _ hg hd => by have hh:=(he _ hg).symm.trans (hodd _ hd);norm_num at hh)
  have eY : Y.card=2*E.card := by
    change (E ∪ D).card=_
    rw [card_union_of_disjoint dis,show D.card=E.card from card_image_of_injective _ (fun _ _ e => mul_right_cancel e),two_mul]
  have sameE {a b t s : SymmetricGroup n} (ha : a∈E) (hb : b∈E) (ht : t∈swaps n) (hs' : s∈swaps n)
      (e : t*a=s*b) : a=b := by by_contra h;exact hs a ha b hb h t ht s hs' e
  have sameY {a b t s : SymmetricGroup n} (ha : a∈Y) (hb : b∈Y) (ht : t∈swaps n) (hs' : s∈swaps n)
      (e : t*a=s*b) : a=b := by
    have se := congrArg Equiv.Perm.sign e
    simp only [map_mul,sign_swap ht,sign_swap hs',neg_one_mul,neg_inj] at se
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact sameE ha hb ht hs' e
    · rw [he _ ha,hodd _ hb] at se;norm_num at se
    · rw [hodd _ ha,he _ hb] at se;norm_num at se
    · obtain ⟨v,hv,rfl⟩:=mem_image.mp ha;obtain ⟨w,hw,rfl⟩:=mem_image.mp hb
      have eh : t*v=s*w := mul_right_cancel (by simpa only [mul_assoc] using e : (t*v)*c=(s*w)*c)
      rw [sameE hv hw ht hs' eh]
  let B:=swaps n ×ˢ Y
  let f (z : SymmetricGroup n × SymmetricGroup n) := z.1*z.2
  have inj : Set.InjOn f (B : Set _) := by
    rintro ⟨t,a⟩ h ⟨s,b⟩ h' eq
    obtain rfl:=sameY (mem_product.mp h).2 (mem_product.mp h').2 (mem_product.mp h).1 (mem_product.mp h').1 eq
    exact Prod.ext (mul_right_cancel eq) rfl
  have hfac : n*(n-1)*(n-2).factorial=n.factorial := by
    let k:=n-2;have en : n=k+2 := by dsimp [k];omega
    rw [en];simp [Nat.factorial_succ,mul_assoc]
  have hB : n.factorial ≤ B.card := by
    change n.factorial≤(swaps n ×ˢ Y).card
    rw [card_product,eY,←hfac,←twice_swaps]
    calc 2*(swaps n).card*(n-2).factorial ≤ 2*(swaps n).card*E.card := Nat.mul_le_mul_left _ hsize
         _ = _ := by ring
  have full : B.image f=univ := by
    apply eq_univ_of_card;apply Nat.le_antisymm (card_le_univ _)
    rw [card_image_of_injOn inj,Fintype.card_perm,Fintype.card_fin];exact hB
  refine ⟨⟨c,mem_swaps.mp hc⟩,(Y:Set (SymmetricGroup n)),⟨1,mem_union_left _ h1⟩,?_⟩
  intro g
  have hm : g ∈ B.image f := full ▸ mem_univ g
  obtain ⟨z,hz,heq⟩:=mem_image.mp hm
  refine ⟨z,⟨mem_swaps.mp (mem_product.mp hz).1,(mem_product.mp hz).2,heq⟩,?_⟩
  intro u hu;exact inj (mem_product.mpr ⟨mem_swaps.mpr hu.1,hu.2.1⟩) hz (hu.2.2.trans heq.symm)
end SolverB.Tiling

namespace SolverB.Tiling
open OMA.S_arxiv_2506_00360 Finset Classical
open scoped BigOperators

private def shortSum {n : ℕ} (f : SymmetricGroup n → ℤ) :=
    ∑ i : Fin n, ∑ j : Fin n, if i<j then f (Equiv.swap i j) else 0

lemma same_ordered_swap {n : ℕ} {a b c d : Fin n} (hab : a<b) (hcd : c<d)
    (he : Equiv.swap a b=Equiv.swap c d) : a=c ∧ b=d := by
  have ha := congrArg (fun (p : SymmetricGroup n) => p a) he
  have hb := congrArg (fun (p : SymmetricGroup n) => p b) he
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at ha hb
  have ac : a=c ∨ a=d := by
    by_contra! h;rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2] at ha;exact hab.ne ha.symm
  rcases ac with rfl|rfl
  · rw [Equiv.swap_apply_left] at ha;exact ⟨rfl,ha⟩
  · rw [Equiv.swap_apply_right] at ha;exact False.elim ((hcd.trans hab).ne ha.symm)

lemma short_eq {n : ℕ} (f : SymmetricGroup n → ℤ) : shortSum f = ∑ t ∈ swaps n, f t := by
  classical
  unfold shortSum
  rw [←sum_product']
  let D := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter (fun p => p.1<p.2)
  change (∑ p ∈ (univ:Finset (Fin n)) ×ˢ univ, if p.1<p.2 then f (Equiv.swap p.1 p.2) else 0)=_
  rw [←sum_filter]
  apply sum_bij (fun p _ => Equiv.swap p.1 p.2)
  · intro p hp;exact mem_swaps.mpr ⟨_,_,(mem_filter.mp hp).2.ne,rfl⟩
  · intro p hp q hq e;exact Prod.ext (same_ordered_swap (mem_filter.mp hp).2 (mem_filter.mp hq).2 e).1
                                       (same_ordered_swap (mem_filter.mp hp).2 (mem_filter.mp hq).2 e).2
  · intro t ht;obtain ⟨i,j,he,rfl⟩:=mem_swaps.mp ht
    rcases lt_or_gt_of_ne he with h|h
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h⟩,rfl⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h⟩,Equiv.swap_comm _ _⟩
  · intro _ _;rfl

private def col {n : ℕ} (w : Multiset ℕ → ℤ) (g : SymmetricGroup n) : ℤ :=
  shortSum (fun t => w ((t*g).cycleType))

lemma swap_conj {n : ℕ} (u : SymmetricGroup n) {t : SymmetricGroup n} (ht : t ∈ swaps n) : u*t*u⁻¹ ∈ swaps n := by
  obtain ⟨a,b,h,rfl⟩:=mem_swaps.mp ht
  rw [Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right]
  exact mem_swaps.mpr ⟨u a,u b,u.injective.ne h,rfl⟩

lemma col_conj {n : ℕ} (w : Multiset ℕ → ℤ) (u g : SymmetricGroup n) : col w g=col w (u*g*u⁻¹) := by
  unfold col;rw [short_eq,short_eq]
  apply sum_bij (fun t _ => u*t*u⁻¹)
  · intro t ht;exact swap_conj u ht
  · intro a _ b _ e;exact mul_left_cancel (mul_right_cancel e)
  · intro t ht;refine ⟨u⁻¹*t*u,by simpa using swap_conj u⁻¹ ht,?_⟩;group
  · intro t _
    rw [show u*t*u⁻¹*(u*g*u⁻¹)=u*(t*g)*u⁻¹ by group,Equiv.Perm.cycleType_conj]

lemma allow_conj {n : ℕ} {u g : SymmetricGroup n} (h : allowed (u*g*u⁻¹)) : allowed g := by
  rcases h with e|h
  · left;calc g=u⁻¹*(u*g*u⁻¹)*u := by group
              _ = 1 := by rw [e];group
  · right;intro t ht s hs e;apply h _ (swap_conj u ht) _ (swap_conj u hs)
    rw [show u*t*u⁻¹*(u*g*u⁻¹)=u*(t*g)*u⁻¹ by group,e]

private def possibleTypes : ℕ → ℕ → List (Multiset ℕ)
  | 0,_ => [0]
  | k+1,n => 0::(List.range (n-1)).flatMap (fun j => (possibleTypes k (n-(j+2))).map (fun s => (j+2)::ₘs))

lemma mem_types {m : Multiset ℕ} {n k : ℕ} (hlen : m.card ≤ k) (hs : m.sum≤n)
    (ha : ∀ x ∈ m, 2≤x) : m ∈ possibleTypes k n := by
  induction k generalizing m n with
  | zero =>
    have h : m=0 := Multiset.card_eq_zero.mp (by omega);subst m;simp [possibleTypes]
  | succ k ih =>
    induction m using Multiset.induction_on with
    | empty => simp [possibleTypes]
    | cons a s _ =>
      have hh : 2≤a := ha _ (Multiset.mem_cons_self ..)
      rw [Multiset.sum_cons] at hs
      rw [Multiset.card_cons] at hlen
      apply List.mem_cons_of_mem;apply List.mem_flatMap.mpr
      refine ⟨a-2,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨s,?_,?_⟩⟩
      · apply ih (by omega) (by omega);intro x hx;exact ha x (Multiset.mem_cons_of_mem hx)
      · rw [show a-2+2=a by omega]

lemma types_complete {n : ℕ} (g : SymmetricGroup n) : g.cycleType ∈ possibleTypes n n := by
  have hsum : g.cycleType.sum≤n := by rw [Equiv.Perm.sum_cycleType];simpa using g.support.card_le_univ
  have hle {m : Multiset ℕ} (hm : ∀ x ∈ m, 2≤x) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have h := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
      have hh := hm a (Multiset.mem_cons_self ..)
      rw [Multiset.card_cons,Multiset.sum_cons];omega
  exact mem_types ((hle (fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx)).trans hsum) hsum
    (fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx)

lemma certified_reps {n : ℕ} (w : Multiset ℕ → ℤ) (R : List (SymmetricGroup n))
    (hr : ∀ m ∈ possibleTypes n n, m ∈ R.map Equiv.Perm.cycleType)
    (hR : ∀ g ∈ R, allowed g → 0≤col w g)
    (ht : (∑ g : SymmetricGroup n, w g.cycleType)<0) : certificate n := by
  refine ⟨fun g => w g.cycleType,ht,?_⟩
  intro g hg
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (hr _ (types_complete g))
  obtain ⟨u,eu⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr he)
  subst g
  rw [←short_eq];change 0≤col w (u*v*u⁻¹)
  rw [←col_conj];exact hR _ hv (allow_conj hg)

private def weightList (W : List (Multiset ℕ × ℤ)) (s : Multiset ℕ) : ℤ :=
   (W.map (fun v => if s=v.1 then v.2 else 0)).sum

private def classSize (n : ℕ) (m : Multiset ℕ) : ℕ :=
  if m.sum≤n ∧ ∀ a ∈ m, 2≤a then
    n.factorial / ((n-m.sum).factorial*m.prod* (∏ x ∈ m.toFinset, (m.count x).factorial))
  else 0

lemma group_weight (n : ℕ) (W : List (Multiset ℕ × ℤ)) :
    (∑ g : SymmetricGroup n, weightList W g.cycleType) =
     (W.map (fun p => (classSize n p.1 : ℤ)*p.2)).sum := by
  induction W with
  | nil => simp [weightList]
  | cons v L ih =>
    simp only [weightList,List.map_cons,List.sum_cons,sum_add_distrib] at *
    rw [ih];congr 1
    rw [sum_ite];simp only [sum_const, nsmul_eq_mul, mul_zero,add_zero]
    rw [Equiv.Perm.card_of_cycleType];simp [classSize]

end SolverB.Tiling

namespace SolverB.Tiling.Degree5
open OMA.S_arxiv_2506_00360 SolverB.Tiling
private def W : List (Multiset ℕ × ℤ) := [
    ((([4] : List ℕ) : Multiset ℕ), -1),
    ((([2,3] : List ℕ) : Multiset ℕ), 1)]
private def r0 : SymmetricGroup 5 := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c0 : allowed r0 → 0≤col (weightList W) r0 := by
  intro _;decide
private def r1 : SymmetricGroup 5 := ([3,4] : List (Fin 5)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c1 : allowed r1 → 0≤col (weightList W) r1 := by
  intro _;decide
private def r2 : SymmetricGroup 5 := ([2,3,4] : List (Fin 5)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c2 : allowed r2 → 0≤col (weightList W) r2 := by
  rintro (e|h)
  · exact False.elim ((by decide : r2≠1) e)
  · exact False.elim (h (Equiv.swap (2 : Fin 5) 3) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (3 : Fin 5) 4) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r3 : SymmetricGroup 5 := ([1,2] : List (Fin 5)).formPerm*([3,4] : List (Fin 5)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c3 : allowed r3 → 0≤col (weightList W) r3 := by
  rintro (e|h)
  · exact False.elim ((by decide : r3≠1) e)
  · exact False.elim (h (Equiv.swap (1 : Fin 5) 2) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (3 : Fin 5) 4) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r4 : SymmetricGroup 5 := ([1,2,3,4] : List (Fin 5)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c4 : allowed r4 → 0≤col (weightList W) r4 := by
  intro _;decide
private def r5 : SymmetricGroup 5 := ([0,1] : List (Fin 5)).formPerm*([2,3,4] : List (Fin 5)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c5 : allowed r5 → 0≤col (weightList W) r5 := by
  intro _;decide
private def r6 : SymmetricGroup 5 := ([0,1,2,3,4] : List (Fin 5)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c6 : allowed r6 → 0≤col (weightList W) r6 := by
  intro _;decide
private def R : List (SymmetricGroup 5) := [r0,r1,r2,r3,r4,r5,r6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem allRepresented : ∀ m ∈ possibleTypes 5 5, m ∈ R.map Equiv.Perm.cycleType := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cert : certificate 5 := by
  apply certified_reps (weightList W) R allRepresented
  · intro g hg; simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · rw [group_weight];decide
end SolverB.Tiling.Degree5

namespace SolverB.Tiling.Degree6
open OMA.S_arxiv_2506_00360 SolverB.Tiling
private def W : List (Multiset ℕ × ℤ) := [
    ((([6] : List ℕ) : Multiset ℕ), 4),
    ((([4] : List ℕ) : Multiset ℕ), 2),
    ((([2,3] : List ℕ) : Multiset ℕ), -6),
    ((([2,2,2] : List ℕ) : Multiset ℕ), -5)]
private def r0 : SymmetricGroup 6 := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c0 : allowed r0 → 0≤col (weightList W) r0 := by
  intro _;decide
private def r1 : SymmetricGroup 6 := ([4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c1 : allowed r1 → 0≤col (weightList W) r1 := by
  intro _;decide
private def r2 : SymmetricGroup 6 := ([3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c2 : allowed r2 → 0≤col (weightList W) r2 := by
  rintro (e|h)
  · exact False.elim ((by decide : r2≠1) e)
  · exact False.elim (h (Equiv.swap (3 : Fin 6) 4) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (4 : Fin 6) 5) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r3 : SymmetricGroup 6 := ([2,3] : List (Fin 6)).formPerm*([4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c3 : allowed r3 → 0≤col (weightList W) r3 := by
  rintro (e|h)
  · exact False.elim ((by decide : r3≠1) e)
  · exact False.elim (h (Equiv.swap (2 : Fin 6) 3) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (4 : Fin 6) 5) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r4 : SymmetricGroup 6 := ([2,3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c4 : allowed r4 → 0≤col (weightList W) r4 := by
  intro _;decide
private def r5 : SymmetricGroup 6 := ([1,2] : List (Fin 6)).formPerm*([3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c5 : allowed r5 → 0≤col (weightList W) r5 := by
  intro _;decide
private def r6 : SymmetricGroup 6 := ([1,2,3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c6 : allowed r6 → 0≤col (weightList W) r6 := by
  intro _;decide
private def r7 : SymmetricGroup 6 := ([0,1] : List (Fin 6)).formPerm*([2,3] : List (Fin 6)).formPerm*([4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c7 : allowed r7 → 0≤col (weightList W) r7 := by
  intro _;decide
private def r8 : SymmetricGroup 6 := ([0,1] : List (Fin 6)).formPerm*([2,3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c8 : allowed r8 → 0≤col (weightList W) r8 := by
  intro _;decide
private def r9 : SymmetricGroup 6 := ([0,1,2] : List (Fin 6)).formPerm*([3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c9 : allowed r9 → 0≤col (weightList W) r9 := by
  intro _;decide
private def r10 : SymmetricGroup 6 := ([0,1,2,3,4,5] : List (Fin 6)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c10 : allowed r10 → 0≤col (weightList W) r10 := by
  intro _;decide
private def R : List (SymmetricGroup 6) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem allRepresented : ∀ m ∈ possibleTypes 6 6, m ∈ R.map Equiv.Perm.cycleType := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cert : certificate 6 := by
  apply certified_reps (weightList W) R allRepresented
  · intro g hg; simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
  · rw [group_weight];decide
end SolverB.Tiling.Degree6

namespace SolverB.Tiling.Degree7
open OMA.S_arxiv_2506_00360 SolverB.Tiling
private def W : List (Multiset ℕ × ℤ) := [
    ((([6] : List ℕ) : Multiset ℕ), 8),
    ((([2,5] : List ℕ) : Multiset ℕ), 25),
    ((([3,4] : List ℕ) : Multiset ℕ), -33),
    ((([4] : List ℕ) : Multiset ℕ), -42),
    ((([2,3] : List ℕ) : Multiset ℕ), 21),
    ((([2,2,2] : List ℕ) : Multiset ℕ), -70)]
private def r0 : SymmetricGroup 7 := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c0 : allowed r0 → 0≤col (weightList W) r0 := by
  intro _;decide
private def r1 : SymmetricGroup 7 := ([5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c1 : allowed r1 → 0≤col (weightList W) r1 := by
  intro _;decide
private def r2 : SymmetricGroup 7 := ([4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c2 : allowed r2 → 0≤col (weightList W) r2 := by
  rintro (e|h)
  · exact False.elim ((by decide : r2≠1) e)
  · exact False.elim (h (Equiv.swap (4 : Fin 7) 5) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (5 : Fin 7) 6) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r3 : SymmetricGroup 7 := ([3,4] : List (Fin 7)).formPerm*([5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c3 : allowed r3 → 0≤col (weightList W) r3 := by
  rintro (e|h)
  · exact False.elim ((by decide : r3≠1) e)
  · exact False.elim (h (Equiv.swap (3 : Fin 7) 4) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (5 : Fin 7) 6) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r4 : SymmetricGroup 7 := ([3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c4 : allowed r4 → 0≤col (weightList W) r4 := by
  intro _;decide
private def r5 : SymmetricGroup 7 := ([2,3] : List (Fin 7)).formPerm*([4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c5 : allowed r5 → 0≤col (weightList W) r5 := by
  intro _;decide
private def r6 : SymmetricGroup 7 := ([2,3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c6 : allowed r6 → 0≤col (weightList W) r6 := by
  intro _;decide
private def r7 : SymmetricGroup 7 := ([1,2] : List (Fin 7)).formPerm*([3,4] : List (Fin 7)).formPerm*([5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c7 : allowed r7 → 0≤col (weightList W) r7 := by
  intro _;decide
private def r8 : SymmetricGroup 7 := ([1,2] : List (Fin 7)).formPerm*([3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c8 : allowed r8 → 0≤col (weightList W) r8 := by
  intro _;decide
private def r9 : SymmetricGroup 7 := ([1,2,3] : List (Fin 7)).formPerm*([4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c9 : allowed r9 → 0≤col (weightList W) r9 := by
  intro _;decide
private def r10 : SymmetricGroup 7 := ([1,2,3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c10 : allowed r10 → 0≤col (weightList W) r10 := by
  intro _;decide
private def r11 : SymmetricGroup 7 := ([0,1] : List (Fin 7)).formPerm*([2,3] : List (Fin 7)).formPerm*([4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c11 : allowed r11 → 0≤col (weightList W) r11 := by
  intro _;decide
private def r12 : SymmetricGroup 7 := ([0,1] : List (Fin 7)).formPerm*([2,3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c12 : allowed r12 → 0≤col (weightList W) r12 := by
  intro _;decide
private def r13 : SymmetricGroup 7 := ([0,1,2] : List (Fin 7)).formPerm*([3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c13 : allowed r13 → 0≤col (weightList W) r13 := by
  intro _;decide
private def r14 : SymmetricGroup 7 := ([0,1,2,3,4,5,6] : List (Fin 7)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c14 : allowed r14 → 0≤col (weightList W) r14 := by
  intro _;decide
private def R : List (SymmetricGroup 7) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem allRepresented : ∀ m ∈ possibleTypes 7 7, m ∈ R.map Equiv.Perm.cycleType := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cert : certificate 7 := by
  apply certified_reps (weightList W) R allRepresented
  · intro g hg; simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
  · rw [group_weight];decide
end SolverB.Tiling.Degree7

namespace SolverB.Tiling.Degree8
open OMA.S_arxiv_2506_00360 SolverB.Tiling
private def W : List (Multiset ℕ × ℤ) := [
    ((([8] : List ℕ) : Multiset ℕ), -16),
    ((([6] : List ℕ) : Multiset ℕ), 144),
    ((([2,5] : List ℕ) : Multiset ℕ), -125),
    ((([3,4] : List ℕ) : Multiset ℕ), -3),
    ((([2,2,4] : List ℕ) : Multiset ℕ), 70),
    ((([2,3,3] : List ℕ) : Multiset ℕ), 126),
    ((([4] : List ℕ) : Multiset ℕ), -126),
    ((([2,3] : List ℕ) : Multiset ℕ), -231),
    ((([2,2,2] : List ℕ) : Multiset ℕ), 420)]
private def r0 : SymmetricGroup 8 := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c0 : allowed r0 → 0≤col (weightList W) r0 := by
  intro _;decide
private def r1 : SymmetricGroup 8 := ([6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c1 : allowed r1 → 0≤col (weightList W) r1 := by
  intro _;decide
private def r2 : SymmetricGroup 8 := ([5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c2 : allowed r2 → 0≤col (weightList W) r2 := by
  rintro (e|h)
  · exact False.elim ((by decide : r2≠1) e)
  · exact False.elim (h (Equiv.swap (5 : Fin 8) 6) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (6 : Fin 8) 7) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r3 : SymmetricGroup 8 := ([4,5] : List (Fin 8)).formPerm*([6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c3 : allowed r3 → 0≤col (weightList W) r3 := by
  rintro (e|h)
  · exact False.elim ((by decide : r3≠1) e)
  · exact False.elim (h (Equiv.swap (4 : Fin 8) 5) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (6 : Fin 8) 7) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r4 : SymmetricGroup 8 := ([4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c4 : allowed r4 → 0≤col (weightList W) r4 := by
  intro _;decide
private def r5 : SymmetricGroup 8 := ([3,4] : List (Fin 8)).formPerm*([5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c5 : allowed r5 → 0≤col (weightList W) r5 := by
  intro _;decide
private def r6 : SymmetricGroup 8 := ([3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c6 : allowed r6 → 0≤col (weightList W) r6 := by
  intro _;decide
private def r7 : SymmetricGroup 8 := ([2,3] : List (Fin 8)).formPerm*([4,5] : List (Fin 8)).formPerm*([6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c7 : allowed r7 → 0≤col (weightList W) r7 := by
  intro _;decide
private def r8 : SymmetricGroup 8 := ([2,3] : List (Fin 8)).formPerm*([4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c8 : allowed r8 → 0≤col (weightList W) r8 := by
  intro _;decide
private def r9 : SymmetricGroup 8 := ([2,3,4] : List (Fin 8)).formPerm*([5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c9 : allowed r9 → 0≤col (weightList W) r9 := by
  intro _;decide
private def r10 : SymmetricGroup 8 := ([2,3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c10 : allowed r10 → 0≤col (weightList W) r10 := by
  intro _;decide
private def r11 : SymmetricGroup 8 := ([1,2] : List (Fin 8)).formPerm*([3,4] : List (Fin 8)).formPerm*([5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c11 : allowed r11 → 0≤col (weightList W) r11 := by
  intro _;decide
private def r12 : SymmetricGroup 8 := ([1,2] : List (Fin 8)).formPerm*([3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c12 : allowed r12 → 0≤col (weightList W) r12 := by
  intro _;decide
private def r13 : SymmetricGroup 8 := ([1,2,3] : List (Fin 8)).formPerm*([4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c13 : allowed r13 → 0≤col (weightList W) r13 := by
  intro _;decide
private def r14 : SymmetricGroup 8 := ([1,2,3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c14 : allowed r14 → 0≤col (weightList W) r14 := by
  intro _;decide
private def r15 : SymmetricGroup 8 := ([0,1] : List (Fin 8)).formPerm*([2,3] : List (Fin 8)).formPerm*([4,5] : List (Fin 8)).formPerm*([6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c15 : allowed r15 → 0≤col (weightList W) r15 := by
  intro _;decide
private def r16 : SymmetricGroup 8 := ([0,1] : List (Fin 8)).formPerm*([2,3] : List (Fin 8)).formPerm*([4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c16 : allowed r16 → 0≤col (weightList W) r16 := by
  intro _;decide
private def r17 : SymmetricGroup 8 := ([0,1] : List (Fin 8)).formPerm*([2,3,4] : List (Fin 8)).formPerm*([5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c17 : allowed r17 → 0≤col (weightList W) r17 := by
  intro _;decide
private def r18 : SymmetricGroup 8 := ([0,1] : List (Fin 8)).formPerm*([2,3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c18 : allowed r18 → 0≤col (weightList W) r18 := by
  intro _;decide
private def r19 : SymmetricGroup 8 := ([0,1,2] : List (Fin 8)).formPerm*([3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c19 : allowed r19 → 0≤col (weightList W) r19 := by
  intro _;decide
private def r20 : SymmetricGroup 8 := ([0,1,2,3] : List (Fin 8)).formPerm*([4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c20 : allowed r20 → 0≤col (weightList W) r20 := by
  intro _;decide
private def r21 : SymmetricGroup 8 := ([0,1,2,3,4,5,6,7] : List (Fin 8)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c21 : allowed r21 → 0≤col (weightList W) r21 := by
  intro _;decide
private def R : List (SymmetricGroup 8) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem allRepresented : ∀ m ∈ possibleTypes 8 8, m ∈ R.map Equiv.Perm.cycleType := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cert : certificate 8 := by
  apply certified_reps (weightList W) R allRepresented
  · intro g hg; simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
    · exact c19
    · exact c20
    · exact c21
  · rw [group_weight];decide
end SolverB.Tiling.Degree8

namespace SolverB.Tiling.Degree9
open OMA.S_arxiv_2506_00360 SolverB.Tiling
private def W : List (Multiset ℕ × ℤ) := [
    ((([8] : List ℕ) : Multiset ℕ), 16),
    ((([2,7] : List ℕ) : Multiset ℕ), -343),
    ((([3,6] : List ℕ) : Multiset ℕ), -48),
    ((([4,5] : List ℕ) : Multiset ℕ), 375),
    ((([6] : List ℕ) : Multiset ℕ), 336),
    ((([2,5] : List ℕ) : Multiset ℕ), 125),
    ((([3,4] : List ℕ) : Multiset ℕ), -444),
    ((([2,2,4] : List ℕ) : Multiset ℕ), 74),
    ((([2,3,3] : List ℕ) : Multiset ℕ), 144),
    ((([2,2,2,3] : List ℕ) : Multiset ℕ), 948),
    ((([4] : List ℕ) : Multiset ℕ), -2250),
    ((([2,3] : List ℕ) : Multiset ℕ), 756),
    ((([2,2,2] : List ℕ) : Multiset ℕ), -1260)]
private def r0 : SymmetricGroup 9 := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c0 : allowed r0 → 0≤col (weightList W) r0 := by
  intro _;decide
private def r1 : SymmetricGroup 9 := ([7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c1 : allowed r1 → 0≤col (weightList W) r1 := by
  intro _;decide
private def r2 : SymmetricGroup 9 := ([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c2 : allowed r2 → 0≤col (weightList W) r2 := by
  rintro (e|h)
  · exact False.elim ((by decide : r2≠1) e)
  · exact False.elim (h (Equiv.swap (6 : Fin 9) 7) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (7 : Fin 9) 8) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r3 : SymmetricGroup 9 := ([5,6] : List (Fin 9)).formPerm*([7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c3 : allowed r3 → 0≤col (weightList W) r3 := by
  rintro (e|h)
  · exact False.elim ((by decide : r3≠1) e)
  · exact False.elim (h (Equiv.swap (5 : Fin 9) 6) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (Equiv.swap (7 : Fin 9) 8) (mem_swaps.mpr ⟨_,_,by decide,rfl⟩) (by decide))
private def r4 : SymmetricGroup 9 := ([5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c4 : allowed r4 → 0≤col (weightList W) r4 := by
  intro _;decide
private def r5 : SymmetricGroup 9 := ([4,5] : List (Fin 9)).formPerm*([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c5 : allowed r5 → 0≤col (weightList W) r5 := by
  intro _;decide
private def r6 : SymmetricGroup 9 := ([4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c6 : allowed r6 → 0≤col (weightList W) r6 := by
  intro _;decide
private def r7 : SymmetricGroup 9 := ([3,4] : List (Fin 9)).formPerm*([5,6] : List (Fin 9)).formPerm*([7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c7 : allowed r7 → 0≤col (weightList W) r7 := by
  intro _;decide
private def r8 : SymmetricGroup 9 := ([3,4] : List (Fin 9)).formPerm*([5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c8 : allowed r8 → 0≤col (weightList W) r8 := by
  intro _;decide
private def r9 : SymmetricGroup 9 := ([3,4,5] : List (Fin 9)).formPerm*([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c9 : allowed r9 → 0≤col (weightList W) r9 := by
  intro _;decide
private def r10 : SymmetricGroup 9 := ([3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c10 : allowed r10 → 0≤col (weightList W) r10 := by
  intro _;decide
private def r11 : SymmetricGroup 9 := ([2,3] : List (Fin 9)).formPerm*([4,5] : List (Fin 9)).formPerm*([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c11 : allowed r11 → 0≤col (weightList W) r11 := by
  intro _;decide
private def r12 : SymmetricGroup 9 := ([2,3] : List (Fin 9)).formPerm*([4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c12 : allowed r12 → 0≤col (weightList W) r12 := by
  intro _;decide
private def r13 : SymmetricGroup 9 := ([2,3,4] : List (Fin 9)).formPerm*([5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c13 : allowed r13 → 0≤col (weightList W) r13 := by
  intro _;decide
private def r14 : SymmetricGroup 9 := ([2,3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c14 : allowed r14 → 0≤col (weightList W) r14 := by
  intro _;decide
private def r15 : SymmetricGroup 9 := ([1,2] : List (Fin 9)).formPerm*([3,4] : List (Fin 9)).formPerm*([5,6] : List (Fin 9)).formPerm*([7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c15 : allowed r15 → 0≤col (weightList W) r15 := by
  intro _;decide
private def r16 : SymmetricGroup 9 := ([1,2] : List (Fin 9)).formPerm*([3,4] : List (Fin 9)).formPerm*([5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c16 : allowed r16 → 0≤col (weightList W) r16 := by
  intro _;decide
private def r17 : SymmetricGroup 9 := ([1,2] : List (Fin 9)).formPerm*([3,4,5] : List (Fin 9)).formPerm*([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c17 : allowed r17 → 0≤col (weightList W) r17 := by
  intro _;decide
private def r18 : SymmetricGroup 9 := ([1,2] : List (Fin 9)).formPerm*([3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c18 : allowed r18 → 0≤col (weightList W) r18 := by
  intro _;decide
private def r19 : SymmetricGroup 9 := ([1,2,3] : List (Fin 9)).formPerm*([4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c19 : allowed r19 → 0≤col (weightList W) r19 := by
  intro _;decide
private def r20 : SymmetricGroup 9 := ([1,2,3,4] : List (Fin 9)).formPerm*([5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c20 : allowed r20 → 0≤col (weightList W) r20 := by
  intro _;decide
private def r21 : SymmetricGroup 9 := ([1,2,3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c21 : allowed r21 → 0≤col (weightList W) r21 := by
  intro _;decide
private def r22 : SymmetricGroup 9 := ([0,1] : List (Fin 9)).formPerm*([2,3] : List (Fin 9)).formPerm*([4,5] : List (Fin 9)).formPerm*([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c22 : allowed r22 → 0≤col (weightList W) r22 := by
  intro _;decide
private def r23 : SymmetricGroup 9 := ([0,1] : List (Fin 9)).formPerm*([2,3] : List (Fin 9)).formPerm*([4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c23 : allowed r23 → 0≤col (weightList W) r23 := by
  intro _;decide
private def r24 : SymmetricGroup 9 := ([0,1] : List (Fin 9)).formPerm*([2,3,4] : List (Fin 9)).formPerm*([5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c24 : allowed r24 → 0≤col (weightList W) r24 := by
  intro _;decide
private def r25 : SymmetricGroup 9 := ([0,1] : List (Fin 9)).formPerm*([2,3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c25 : allowed r25 → 0≤col (weightList W) r25 := by
  intro _;decide
private def r26 : SymmetricGroup 9 := ([0,1,2] : List (Fin 9)).formPerm*([3,4,5] : List (Fin 9)).formPerm*([6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c26 : allowed r26 → 0≤col (weightList W) r26 := by
  intro _;decide
private def r27 : SymmetricGroup 9 := ([0,1,2] : List (Fin 9)).formPerm*([3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c27 : allowed r27 → 0≤col (weightList W) r27 := by
  intro _;decide
private def r28 : SymmetricGroup 9 := ([0,1,2,3] : List (Fin 9)).formPerm*([4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c28 : allowed r28 → 0≤col (weightList W) r28 := by
  intro _;decide
private def r29 : SymmetricGroup 9 := ([0,1,2,3,4,5,6,7,8] : List (Fin 9)).formPerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem c29 : allowed r29 → 0≤col (weightList W) r29 := by
  intro _;decide
private def R : List (SymmetricGroup 9) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem allRepresented : ∀ m ∈ possibleTypes 9 9, m ∈ R.map Equiv.Perm.cycleType := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cert : certificate 9 := by
  apply certified_reps (weightList W) R allRepresented
  · intro g hg; simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15
    · exact c16
    · exact c17
    · exact c18
    · exact c19
    · exact c20
    · exact c21
    · exact c22
    · exact c23
    · exact c24
    · exact c25
    · exact c26
    · exact c27
    · exact c28
    · exact c29
  · rw [group_weight];decide
end SolverB.Tiling.Degree9

namespace OMA.R_arxiv_2506_00360_R1_H2_R1
open OMA.S_arxiv_2506_00360 SolverB.Tiling Finset Classical

/-- A packing consists of even centers whose transposition neighborhoods are disjoint. -/
private def packingBound (n : ℕ) : Prop :=
    ∀ E : Finset (SymmetricGroup n), 1 ∈ E → (∀ y ∈ E, Equiv.Perm.sign y=1) →
      (∀ a ∈ E, ∀ b ∈ E, a≠b → ∀ t ∈ swaps n, ∀ s ∈ swaps n, t*a≠s*b) →
      E.card<(n-2).factorial

/-- Every packing reaching equality gives a tiling by adjoining a translate of the opposite parity. -/
theorem bound_of_exclusion {n : ℕ} (hn : 2≤n) (h : ¬ Tiles (transpositions n)) : packingBound n := by
  intro E h1 he hs
  exact lt_of_not_ge (fun hc => h (packing_tiles hn h1 he hs hc))

/-- With zero-based row indices this is twice the Young diagram's total content. -/
private def twiceContent (L : List ℕ) : ℤ :=
    (L.zipIdx.map (fun p => (p.1 : ℤ)*((p.1 : ℤ)-2*(p.2 : ℤ)-1))).sum

private def partitionTest (n : ℕ) : Prop := ∀ L : List ℕ, L.Pairwise (· ≥ ·) → L.sum=n →
    (∀ a ∈ L, 0<a) → 0<twiceContent L → n*(n-1)/2 ∣ (L.map Nat.factorial).prod

/-- The positive-content partition divisibility criterion of Fang and Xia, Corollary 1.8. -/
def H1 : Prop := ∀ n : ℕ, 10≤n → ¬n.Prime → Tiles (transpositions n) → partitionTest n

/-- Only degrees meeting every partition divisibility test require the packing bound. -/
def H2 : Prop := ∀ n : ℕ, 10≤n → ¬n.Prime → n ∣ 2*(n-2).factorial → partitionTest n → packingBound n

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1.H2 := by
  intro ha hb n hn ht
  by_cases hl : n<10
  · interval_cases n
    · exact certified_exclusion Degree5.cert ht
    · exact certified_exclusion Degree6.cert ht
    · exact certified_exclusion Degree7.cert ht
    · exact certified_exclusion Degree8.cert ht
    · exact certified_exclusion Degree9.cert ht
  have hnp : ¬n.Prime := fun hp => prime_not_tiles (by omega) hp ht
  have hd:=one_obstruction (by omega) ht
  obtain ⟨Y,hy,h1⟩:=normalized ht
  let E:=Y.filter (fun g => Equiv.Perm.sign g=1)
  have hE : 1 ∈ E := mem_filter.mpr ⟨h1,map_one _⟩
  have even : ∀ g ∈ E, Equiv.Perm.sign g=1 := fun _ h => (mem_filter.mp h).2
  have sep : ∀ a ∈ E, ∀ b ∈ E, a≠b → ∀ t ∈ swaps n, ∀ s ∈ swaps n, t*a≠s*b :=
    fun a h b h' hn' => disjoint_centers hy a (mem_filter.mp h).1 b (mem_filter.mp h').1 hn'
  have bound := hb n (by omega) hnp hd (ha n (by omega) hnp ht)
  have lt:=bound E hE even sep
  have sz : E.card=(n-2).factorial := even_size hy (by omega)
  omega
end OMA.R_arxiv_2506_00360_R1_H2_R1
