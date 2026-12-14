import OMAReductions.R_mo_316921_R1

/-! A collision-count criterion for Sun's finite-group ordering problem.
Columns are labeled inputs and rows are the exponents 1,...,n. A permutation
assigns an exponent to each input. Count the two-row assignments which send a
pair of input columns to equal group elements. -/

namespace OMA.R_mo_316921_R1_H2_R1

open Equiv Finset
open scoped Classical
noncomputable section

private abbrev Pos (n : ℕ) := Fin n × Fin n
private abbrev placements (n : ℕ) : Finset (Pos n) := (univ : Finset (Fin n)).offDiag
private abbrev pairs (n : ℕ) : Finset (Pos n) := univ.filter fun p => p.1<p.2
private def hit {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (e z : Pos n) : Prop :=
  v e.1 ^ (z.1.val+1) = v e.2 ^ (z.2.val+1)
private def attacks {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (e : Pos n) :=
  (placements n).filter (hit v e)
private def loc {n : ℕ} (e : Pos n) (s : Perm (Fin n)) : Pos n := (s e.1,s e.2)
private def event {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (e : Pos n) :=
  (univ : Finset (Perm (Fin n))).filter fun s => loc e s ∈ attacks v e

private theorem extend_two {α : Type*} [Fintype α] {a b c d : α} (h : a≠b) (h' : c≠d) :
    ∃ t : Perm α, t a=c ∧ t b=d := by
  let f : Bool → α := fun i => if i then b else a
  let g : Bool → α := fun i => if i then d else c
  obtain ⟨t,ht⟩ := Perm.exists_extending_pair f g
    (by intro i j; cases i <;> cases j <;> simp [f,h,h.symm])
    (by intro i j; cases i <;> cases j <;> simp [g,h',h'.symm])
  exact ⟨t,ht false,ht true⟩

private theorem uniform_fiber {n : ℕ} (e z w : Pos n)
    (hz : z ∈ placements n) (hw : w ∈ placements n) :
    (univ.filter fun s : Perm (Fin n) => loc e s=z).card =
    (univ.filter fun s : Perm (Fin n) => loc e s=w).card := by
  obtain ⟨t,ht,ht'⟩ := extend_two (Finset.mem_offDiag.mp hz).2.2 (Finset.mem_offDiag.mp hw).2.2
  apply Finset.card_bij (fun s _ => s.trans t)
  · intro s hs
    have q := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨mem_univ _,Prod.ext
      ((congrArg t (congrArg Prod.fst q)).trans ht)
      ((congrArg t (congrArg Prod.snd q)).trans ht')⟩
  · intro s hs r hr h
    apply Equiv.ext
    intro i
    exact t.injective (Equiv.congr_fun h i)
  · intro s hs
    refine ⟨s.trans t.symm,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,by ext i; simp⟩
    have q := (Finset.mem_filter.mp hs).2
    apply Prod.ext
    · exact t.injective (by simpa [loc] using (congrArg Prod.fst q).trans ht.symm)
    · exact t.injective (by simpa [loc] using (congrArg Prod.snd q).trans ht'.symm)

private theorem local_count {n : ℕ} {G : Type*} [Group G] (v : Fin n → G)
    {e : Pos n} (he : e ∈ pairs n) :
    (event v e).card * (placements n).card =
      (attacks v e).card * Fintype.card (Perm (Fin n)) := by
  have he' : e ∈ placements n := mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_filter.mp he).2.ne⟩
  let f := loc e
  let N := (univ.filter fun s : Perm (Fin n) => f s=e).card
  have heq (D : Finset (Pos n)) (hD : D ⊆ placements n) :
      (univ.filter fun s : Perm (Fin n) => f s ∈ D).card = D.card*N := by
    rw [← sum_card_fiberwise_eq_card_filter]
    calc
      _ = ∑ _ ∈ D, N := sum_congr rfl fun z hz => uniform_fiber e z e (hD hz) he'
      _ = _ := by simp
  have allp (s : Perm (Fin n)) : f s ∈ placements n :=
    mem_offDiag.mpr ⟨mem_univ _,mem_univ _,s.injective.ne (mem_offDiag.mp he').2.2⟩
  have total := heq (placements n) (fun _ h => h)
  simp [allp] at total
  change (univ.filter fun s : Perm (Fin n) => f s ∈ attacks v e).card * _ = _
  rw [heq (attacks v e) (filter_subset _ _),total]
  simp only [offDiag_card,card_univ,Fintype.card_fin]
  ac_rfl

private theorem triangular (n : ℕ) :
    (∑ i : Fin n, (i.val+1))*2 = n*(n+1) := by
  rw [← Finset.sum_range (fun i => i+1)]
  have h := Finset.sum_range_id_mul_two (n+1)
  rw [Finset.sum_range_succ'] at h
  simpa [Nat.mul_comm] using h

private theorem powers_inj {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (small : n+1 < (Fintype.card G).minFac) {x : G} (hx : x≠1) :
    Function.Injective (fun i : Fin n => x^(i.val+1)) := by
  have pos := orderOf_pos x
  have h1 := mt orderOf_eq_one_iff.mp hx
  have bound := Nat.minFac_le_of_dvd (show 2≤orderOf x by omega) (orderOf_dvd_card (x:=x))
  intro i j h
  have eq := pow_inj_mod.mp h
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega),Nat.mod_eq_of_lt (by have := j.isLt; omega)] at eq
  exact Fin.ext (by omega)

private theorem local_sparse {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hn : 0<n) (small : n+1 < (Fintype.card G).minFac) (v : Fin n → G)
    (inj : Function.Injective v) {e : Pos n} (he : e ∈ pairs n) :
    (attacks v e).card < n := by
  let x := v e.1
  let y := v e.2
  have xy : x≠y := inj.ne (mem_filter.mp he).2.ne
  have cop (k : ℕ) (hk : 0<k) (le : k≤n+1) : (Nat.card G).Coprime k := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.coprime_of_lt_minFac hk.ne' (le.trans_lt small)
  by_cases empty : (attacks v e).Nonempty
  swap
  · simpa [Finset.not_nonempty_iff_eq_empty.mp empty] using hn
  obtain ⟨z,hz⟩ := empty
  have hxy : x^(z.1.val+1) = y^(z.2.val+1) := (mem_filter.mp hz).2
  have hx : x≠1 := by
    intro h
    apply xy
    rw [h]
    apply (cop (z.2.val+1) (by omega) (by have := z.2.isLt; omega)).pow_left_bijective.injective
    simpa [h] using hxy
  have hy : y≠1 := by
    intro h
    apply xy
    rw [h]
    apply (cop (z.1.val+1) (by omega) (by have := z.1.isLt; omega)).pow_left_bijective.injective
    simpa [h] using hxy
  let fx := fun i : Fin n => x^(i.val+1)
  let fy := fun i : Fin n => y^(i.val+1)
  have ix : Function.Injective fx := powers_inj small hx
  have iy : Function.Injective fy := powers_inj small hy
  let X := univ.image fx
  let Y := univ.image fy
  have cx : X.card=n := by simp [X,card_image_of_injective _ ix]
  have cy : Y.card=n := by simp [Y,card_image_of_injective _ iy]
  have different : X≠Y := by
    intro same
    have hh := congrArg (fun T : Finset G => ∏ t ∈ T, t) same
    change (∏ t ∈ univ.image fx,t) = (∏ t ∈ univ.image fy,t) at hh
    rw [prod_image ix.injOn,prod_image iy.injOn] at hh
    change (∏ i : Fin n,x^(i.val+1))=(∏ i : Fin n,y^(i.val+1)) at hh
    simp only [prod_pow_eq_pow_sum] at hh
    apply xy
    apply ((cop n hn (by omega)).mul_right (cop (n+1) (by omega) le_rfl)).pow_left_bijective.injective
    change x^(n*(n+1))=y^(n*(n+1))
    rw [← triangular, pow_mul,pow_mul,hh]
  have into (z : Pos n) (hz : z ∈ attacks v e) : fx z.1 ∈ X ∩ Y :=
    mem_inter.mpr ⟨mem_image.mpr ⟨z.1,mem_univ _,rfl⟩,mem_image.mpr
      ⟨z.2,mem_univ _,((mem_filter.mp hz).2 : fx z.1 = fy z.2).symm⟩⟩
  have emb : Set.InjOn (fun z : Pos n => fx z.1) (attacks v e) := by
    intro a ha b hb eq
    exact Prod.ext (ix eq) (iy (((mem_filter.mp ha).2 : fx a.1 = fy a.2).symm.trans
      (eq.trans ((mem_filter.mp hb).2 : fx b.1 = fy b.2))))
  have le : (attacks v e).card ≤ (X ∩ Y).card := card_le_card_of_injOn _ into emb
  by_contra! h
  have eqX := eq_of_subset_of_card_le (inter_subset_left : X ∩ Y ⊆ X) (by omega)
  have eqY := eq_of_subset_of_card_le (inter_subset_right : X ∩ Y ⊆ Y) (by omega)
  exact different (eqX.symm.trans eqY)

private abbrev mass {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :=
  ∑ e ∈ pairs n, (attacks v e).card
private def collisions {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (s : Perm (Fin n)) :=
  (pairs n).filter fun e => s ∈ event v e
private def Wins {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (s : Perm (Fin n)) :=
  Function.Injective fun i => v i ^ ((s i).val+1)

private theorem wins_iff {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (s : Perm (Fin n)) :
    Wins v s ↔ (collisions v s).card=0 := by
  rw [Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
  constructor
  · intro h ⟨e,he⟩
    obtain ⟨he,hs⟩ := mem_filter.mp he
    have eq := (mem_filter.mp (mem_filter.mp hs).2).2
    exact (mem_filter.mp he).2.ne (h eq)
  · intro h i j eq
    by_contra ne
    have make {a b : Fin n} (lt : a<b) (eql : v a^((s a).val+1) = v b^((s b).val+1)) :
        (a,b) ∈ collisions v s := by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt⟩,mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,s.injective.ne lt.ne⟩,eql⟩⟩⟩
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact h ⟨_,make lt eq⟩
    · exact h ⟨_,make lt eq.symm⟩

private theorem incidence {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :
    (∑ s : Perm (Fin n),(collisions v s).card) * (n*(n-1)) =
      mass v * Fintype.card (Perm (Fin n)) := by
  have dbl : (∑ s : Perm (Fin n), (collisions v s).card) =
      ∑ e ∈ pairs n, (event v e).card := by
    simp only [collisions,Finset.card_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro e _
    simp
  rw [dbl,Finset.sum_mul]
  unfold mass
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro e he
  simpa [Finset.offDiag_card,Nat.mul_sub] using local_count v he

private theorem sparse_mass {n : ℕ} {G : Type*} [Group G] (v : Fin n → G)
    (low : mass v < n*(n-1)) : ∃ s, Wins v s := by
  by_contra! h
  have le : Fintype.card (Perm (Fin n)) ≤ ∑ s : Perm (Fin n), (collisions v s).card := by
    calc
      _ = ∑ _ : Perm (Fin n), 1 := by simp
      _ ≤ _ := sum_le_sum fun s _ => Nat.one_le_iff_ne_zero.mpr (mt (wins_iff v s).mpr (h s))
  have small := Nat.mul_lt_mul_of_pos_right low (Fintype.card_pos (α:=Perm (Fin n)))
  rw [← incidence] at small
  rw [Nat.mul_comm (n*(n-1))] at small
  exact (not_lt_of_ge (Nat.mul_le_mul_right (n*(n-1)) le)) small

private theorem boundary {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) (hn : 2≤n)
    (eq : mass v = n*(n-1)) : (∃ s, Wins v s) ↔ ∃ s, 2≤(collisions v s).card := by
  have count := incidence v
  rw [eq,Nat.mul_comm (n*(n-1))] at count
  have pos : 0<n*(n-1) := Nat.mul_pos (by omega) (by omega)
  have total := Nat.eq_of_mul_eq_mul_right pos count
  constructor
  · rintro ⟨s,hs⟩
    by_contra! low
    have lt : (∑ t : Perm (Fin n),(collisions v t).card) < ∑ _ : Perm (Fin n), 1 :=
      sum_lt_sum (fun t _ => by have := low t; omega) ⟨s,mem_univ _,
        by rw [(wins_iff v s).mp hs]; decide⟩
    simp [total] at lt
  · rintro ⟨s,hs⟩
    by_contra! bad
    have lt : (∑ _ : Perm (Fin n),1) < ∑ t : Perm (Fin n),(collisions v t).card :=
      sum_lt_sum (fun t _ => Nat.one_le_iff_ne_zero.mpr (mt (wins_iff v t).mpr (bad t)))
        ⟨s,mem_univ _,by omega⟩
    simp [total] at lt

private abbrev active {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :=
  (pairs n).filter fun e => (attacks v e).Nonempty

private theorem mass_bound {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hn : 0<n) (small : n+1<(Fintype.card G).minFac) (v : Fin n → G) (inj : Function.Injective v) :
    mass v ≤ (active v).card*(n-1) := by
  calc
    mass v = ∑ e ∈ active v, (attacks v e).card := by
      symm
      apply sum_subset (filter_subset _ _)
      intro e he hx
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => hx (mem_filter.mpr ⟨he,h⟩)))
    _ ≤ ∑ _ ∈ active v, (n-1) := sum_le_sum fun e he => by
      have := local_sparse hn small v inj (mem_filter.mp he).1
      omega
    _ = _ := by simp

private def TwoPatterns {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :=
  ∃ (i j k l : Fin n) (w : Fin n → Fin n), i<j ∧ k<l ∧ (i,j)≠(k,l) ∧
    Set.InjOn w ({i,j,k,l} : Set (Fin n)) ∧
    v i^(↑(w i)+1 : ℕ)=v j^(↑(w j)+1 : ℕ) ∧ v k^(↑(w k)+1 : ℕ)=v l^(↑(w l)+1 : ℕ)

private theorem local_patterns {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :
    TwoPatterns v ↔ ∃ s, 2≤(collisions v s).card := by
  constructor
  · rintro ⟨i,j,k,l,w,hij,hkl,ne,inj,h1,h2⟩
    let T : Set (Fin n) := {i,j,k,l}
    obtain ⟨s,hs⟩ := Perm.exists_extending_pair (fun x : T => (x : Fin n)) (fun x : T => w x)
      Subtype.val_injective (fun a b eq => Subtype.ext (inj a.property b.property eq))
    have fix (x : Fin n) (hx : x ∈ T) : s x=w x := hs ⟨x,hx⟩
    have mem {a b : Fin n} (lt : a<b) (eql : v a^((s a).val+1)=v b^((s b).val+1)) :
        (a,b) ∈ collisions v s :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt⟩,mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,s.injective.ne lt.ne⟩,eql⟩⟩⟩
    exact ⟨s,one_lt_card.mpr ⟨(i,j),mem hij (by rwa [fix i (by simp [T]),fix j (by simp [T])]),
      (k,l),mem hkl (by rwa [fix k (by simp [T]),fix l (by simp [T])]),ne⟩⟩
  · rintro ⟨s,hs⟩
    obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp hs
    have get {p : Pos n} (hp : p ∈ collisions v s) :
        p.1<p.2 ∧ v p.1^((s p.1).val+1)=v p.2^((s p.2).val+1) :=
      ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).2).2).2⟩
    exact ⟨e.1,e.2,f.1,f.2,s,(get he).1,(get hf).1,ne,s.injective.injOn,(get he).2,(get hf).2⟩

private theorem three_positions {n : ℕ} {G : Type*} [Group G] {v : Fin n → G}
    {i j k a b c : Fin n} (ij : i<j) (ik : i<k) (jk : j≠k)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (h1 : v i^(a.val+1)=v j^(b.val+1)) (h2 : v i^(a.val+1)=v k^(c.val+1)) :
    TwoPatterns v := by
  let w := fun t : Fin n => if t=i then a else if t=j then b else c
  have hwi : w i=a := by simp [w]
  have hwj : w j=b := by simp [w,ij.ne']
  have hwk : w k=c := by simp [w,ik.ne',jk.symm]
  refine ⟨i,j,i,k,w,ij,ik,fun h => jk (congrArg Prod.snd h),?_,by rwa [hwi,hwj],by rwa [hwi,hwk]⟩
  intro r hr s hs eq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr hs
  rcases hr with h|h|h|h <;> subst r <;>
    rcases hs with h|h|h|h <;> subst s <;> first | rfl | (simp only [hwi,hwj,hwk] at eq; first | exact (ab eq).elim | exact (ac eq).elim | exact (bc eq).elim | exact (ab eq.symm).elim | exact (ac eq.symm).elim | exact (bc eq.symm).elim)

private abbrev records {n : ℕ} {G : Type*} [Group G] (v : Fin n → G) :=
  (pairs n).sigma (attacks v)

private theorem row_slots {n : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (small : n+1<(Fintype.card G).minFac) (v : Fin n → G) (inj : Function.Injective v)
    (no : ¬TwoPatterns v) :
    Set.InjOn (fun t : (_e : Pos n) × Pos n => (t.1.1,t.2.1)) (records v) := by
  rintro ⟨⟨i,j⟩,a,b⟩ hu ⟨⟨i',k⟩,a',c⟩ hv h
  change (i,a)=(i',a') at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  obtain ⟨hij,hp⟩ := mem_sigma.mp hu
  obtain ⟨hik,hq⟩ := mem_sigma.mp hv
  have ij : i<j := (mem_filter.mp hij).2
  have ik : i<k := (mem_filter.mp hik).2
  have ab : a≠b := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
  have ac : a≠c := (mem_offDiag.mp (mem_filter.mp hq).1).2.2
  have h1 : v i^(a.val+1)=v j^(b.val+1) := (mem_filter.mp hp).2
  have h2 : v i^(a.val+1)=v k^(c.val+1) := (mem_filter.mp hq).2
  have cop (z : Fin n) : (Nat.card G).Coprime (z.val+1) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.coprime_of_lt_minFac (by omega) (by have := z.isLt; omega)
  by_cases jk : j=k
  · subst k
    have nontriv : v j≠1 := by
      intro one
      apply ij.ne
      apply inj
      apply (cop a).pow_left_bijective.injective
      simpa [one] using h1
    have bc : b=c := @powers_inj G _ _ n small (v j) nontriv b c (h1.symm.trans h2)
    subst c
    rfl
  · have bc : b≠c := by
      rintro rfl
      exact jk (inj ((cop b).pow_left_bijective.injective (h1.symm.trans h2)))
    exact (no (three_positions ij ik jk ab ac bc h1 h2)).elim

private theorem has_patterns {n : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (hn : 2≤n) (small : n+1<(Fintype.card G).minFac) (v : Fin n → G)
    (inj : Function.Injective v) (large : n*(n-1)≤ mass v) : TwoPatterns v := by
  by_contra no
  let last : Fin n := ⟨n-1,by omega⟩
  let prev : Fin n := ⟨n-2,by omega⟩
  have lt : prev<last := by change n-2<n-1; omega
  let slot := fun t : (_e : Pos n) × Pos n => (t.1.1,t.2.1)
  let slots := (univ.erase last) ×ˢ (univ : Finset (Fin n))
  have maps : (records v).image slot ⊆ slots := by
    intro p hp
    obtain ⟨⟨⟨i,j⟩,a,b⟩,hh,rfl⟩ := mem_image.mp hp
    have ij : i<j := (mem_filter.mp (mem_sigma.mp hh).1).2
    have ne : i≠last := by
      intro eq
      have h := Fin.ext_iff.mp eq
      change i.val=n-1 at h
      have := j.isLt
      omega
    exact mem_product.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,mem_univ _⟩
  have card : ((records v).image slot).card = mass v := by
    rw [card_image_of_injOn (row_slots small v inj no),Finset.card_sigma]
  have size : slots.card=n*(n-1) := by simp [slots,card_erase_of_mem,Nat.mul_comm]
  have full := eq_of_subset_of_card_le maps (by omega)
  have covers : (univ : Finset (Fin n)) ⊆ (attacks v (prev,last)).image Prod.fst := by
    intro a _
    have mem : (prev,a) ∈ (records v).image slot := full ▸ mem_product.mpr
      ⟨mem_erase.mpr ⟨lt.ne,mem_univ _⟩,mem_univ _⟩
    obtain ⟨⟨⟨i,j⟩,b,c⟩,hh,eq⟩ := mem_image.mp mem
    change (i,b)=(prev,a) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have ij : prev<j := (mem_filter.mp (mem_sigma.mp hh).1).2
    have jl : j=last := by
      apply Fin.ext
      change n-2<j.val at ij
      change j.val=n-1
      have := j.isLt
      omega
    subst j
    exact mem_image.mpr ⟨(b,c),(mem_sigma.mp hh).2,rfl⟩
  have bound := (card_le_card covers).trans card_image_le
  have strict := local_sparse (by omega) small v inj (e:=(prev,last)) (mem_filter.mpr ⟨mem_univ _,lt⟩)
  simp only [card_univ,Fintype.card_fin] at bound
  omega

private theorem at_most_mean {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hn : 2≤n) (small : n+1<(Fintype.card G).minFac) (v : Fin n → G)
    (inj : Function.Injective v) (low : mass v ≤ n*(n-1)) : ∃ s, Wins v s := by
  rcases low.lt_or_eq with h|h
  · exact sparse_mass v h
  · exact (boundary v hn h).mpr ((local_patterns v).mp (has_patterns hn small v inj h.ge))

private theorem reverse_fiber {n : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (small : n+1<(Fintype.card G).minFac) (v : Fin n → G) (inj : Function.Injective v)
    (s : Perm (Fin n)) (g : G) (r : Fin n) (off : ∀ i, i≠r → v i^((s i).val+1)=g)
    (good : v r^((s r).val+1)=g ∨ v r ∉ Subgroup.zpowers g) : Wins v (s.trans Fin.revPerm) := by
  let t := s.trans Fin.revPerm
  have cop {k : ℕ} (hk : 0<k) (le : k≤n+1) : (Fintype.card G).Coprime k :=
    Nat.coprime_of_lt_minFac hk.ne' (le.trans_lt small)
  have sup (i : Fin n) : (t i).val+1+((s i).val+1)=n+1 := by
    change (s i).rev.val+1+((s i).val+1)=n+1
    rw [Fin.val_rev]
    have := (s i).isLt
    omega
  have diff {i j : Fin n} (hi : v i^((s i).val+1)=g) (hj : v j^((s j).val+1)=g)
      (eq : v i^((t i).val+1)=v j^((t j).val+1)) : i=j := by
    apply inj
    have hh := cop (k:=n+1) (by omega) le_rfl
    rw [← Nat.card_eq_fintype_card] at hh
    apply hh.pow_left_bijective.injective
    change v i^(n+1)=v j^(n+1)
    calc
      _ = v i^((t i).val+1)*g := by rw [← hi,← pow_add,sup]
      _ = v j^((t j).val+1)*g := by rw [eq]
      _ = _ := by rw [← hj,← pow_add,sup]
  intro i j eq
  rcases good with all|ex
  · have every (a : Fin n) : v a^((s a).val+1)=g := by
      by_cases h : a=r
      · simpa only [h] using all
      · exact off a h
    exact diff (every i) (every j) eq
  · have mem (a : Fin n) (h : a≠r) : v a ∈ Subgroup.zpowers g :=
      (SunPowerOrder.pow_mem_iff _ _ (cop (k:=(s a).val+1) (by omega) (by have := (s a).isLt; omega))).mp
        (by rw [off a h]; exact Subgroup.mem_zpowers _)
    have same : v i ∈ Subgroup.zpowers g ↔ v j ∈ Subgroup.zpowers g := by
      rw [← SunPowerOrder.pow_mem_iff _ _ (cop (k:=(t i).val+1) (by omega) (by have := (t i).isLt; omega)),
          ← SunPowerOrder.pow_mem_iff _ (v j) (cop (k:=(t j).val+1) (by omega) (by have := (t j).isLt; omega))]
      exact iff_of_eq (congrArg (· ∈ Subgroup.zpowers g) eq)
    by_cases hi : i=r
    · by_contra ne
      exact ex (hi ▸ same.mpr (mem j (by grind)))
    · by_cases hj : j=r
      · exact (ex (hj ▸ same.mp (mem i hi))).elim
      · exact diff (off i hi) (off j hj) eq

/-- A single outlier, still in the cyclic subgroup of the common power. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G], ¬IsCyclic G → 1<Fintype.card G →
    ∀ A : Finset G, 7≤A.card → A.card+1<(Fintype.card G).minFac →
    Fintype.card G≤A.card^A.card → (Fintype.card G).minFac<A.card^A.card →
    let n := A.card
    let v := fun i : Fin n => (((Finset.equivFin A).symm i : A) : G)
    ∀ (s : Equiv.Perm (Fin n)) (r : Fin n) (g : G),
    (∀ i, i≠r → v i^((s i).val+1)=g) → v r^((s r).val+1)≠g → v r ∈ Subgroup.zpowers g →
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i ^ ((t i).val+1))

/-- More than n interacting pairs, above the mean-one threshold, and no alignment of all but one input. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G], ¬IsCyclic G → 1<Fintype.card G →
    ∀ A : Finset G, 7≤A.card → A.card+1<(Fintype.card G).minFac →
    Fintype.card G≤A.card^A.card → (Fintype.card G).minFac<A.card^A.card →
    let n := A.card
    let v := fun i : Fin n => (((Finset.equivFin A).symm i : A) : G)
    let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun e => e.1<e.2
    let B := fun e : Fin n × Fin n => (Finset.univ : Finset (Fin n)).offDiag.filter fun z =>
      v e.1 ^ (z.1.val+1) = v e.2 ^ (z.2.val+1)
    n*(n-1) < ∑ e ∈ E, (B e).card →
    n < (E.filter fun e => (B e).Nonempty).card →
    (∀ (s : Equiv.Perm (Fin n)) (r : Fin n) (g : G), ∃ i, i≠r ∧ v i^((s i).val+1)≠g) →
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i ^ ((t i).val+1))

section

private abbrev enum {G : Type*} (A : Finset G) (i : Fin A.card) : G :=
  ((Finset.equivFin A).symm i : A)

private theorem ordering {G : Type*} [Group G] (A : Finset G) :
    (∃ s, Wins (enum A) s) ↔
      ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a=(A:Set G) ∧
        Function.Injective (fun k : Fin A.card => a k^(k.val+1)) := by
  let e := (Finset.equivFin A).symm
  have iv : Function.Injective (enum A) := Subtype.val_injective.comp e.injective
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨fun k => enum A (s.symm k), iv.comp s.symm.injective,?_,?_⟩
    · ext x
      constructor
      · rintro ⟨k,rfl⟩
        exact (e (s.symm k)).property
      · intro hx
        refine ⟨s (e.symm ⟨x,hx⟩),?_⟩
        simp only [s.symm_apply_apply]
        exact congrArg Subtype.val (e.apply_symm_apply _)
    · intro i j eq
      apply s.symm.injective
      apply hs
      simpa only [s.apply_symm_apply] using eq
  · rintro ⟨a,ia,ra,ha⟩
    let b : Fin A.card → A := fun i => ⟨a i,by
      change a i ∈ (A : Set G)
      rw [← ra]
      exact Set.mem_range_self i⟩
    have sur : Function.Surjective b := by
      intro x
      have hx : (x : G) ∈ Set.range a := by rw [ra]; exact x.property
      obtain ⟨i,hi⟩ := hx
      exact ⟨i,Subtype.ext hi⟩
    let f := Equiv.ofBijective b ⟨fun i j h => ia (congrArg Subtype.val h),sur⟩
    let s := e.trans f.symm
    have he (i : Fin A.card) : a (s i) = enum A i := congrArg Subtype.val (f.apply_symm_apply (e i))
    refine ⟨s,fun i j h => s.injective (ha ?_)⟩
    simpa only [he] using h

end

/-- At most n interacting input pairs suffice, including the mean-one boundary. -/
theorem sparse_power_pairs {G : Type*} [CommGroup G] [Fintype G] {n : ℕ} (hn : 2≤n)
    (small : n+1<(Fintype.card G).minFac) (v : Fin n → G) (inj : Function.Injective v)
    (few : ((Finset.univ : Finset (Fin n × Fin n)).filter fun e =>
      e.1<e.2 ∧ ∃ a b : Fin n, a≠b ∧ v e.1^(a.val+1)=v e.2^(b.val+1)).card ≤ n) :
    ∃ t : Equiv.Perm (Fin n), Function.Injective (fun i => v i ^ ((t i).val+1)) := by
  have eq : active v = (univ.filter fun e : Pos n =>
      e.1<e.2 ∧ ∃ a b : Fin n, a≠b ∧ v e.1^(a.val+1)=v e.2^(b.val+1)) := by
    ext e
    simp only [active,pairs,attacks,hit,mem_filter,mem_univ,true_and,Finset.Nonempty,mem_offDiag,
      Prod.exists]
  exact at_most_mean hn small v inj ((mass_bound (by omega) small v inj).trans
    (Nat.mul_le_mul_right _ (eq ▸ few)))

theorem necessary (h : OMA.R_mo_316921_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro G _ _ nc big A hn small sz pr
    dsimp only
    intro _ _ _ _ _ _
    exact (ordering A).mpr (h G nc big A hn small sz pr)
  · intro G _ _ nc big A hn small sz pr
    dsimp only
    intro _ _ _
    exact (ordering A).mpr (h G nc big A hn small sz pr)

theorem main : H1 → H2 → OMA.R_mo_316921_R1.H2 := by
  intro single dense G _ _ nc big A hn small sz pr
  apply (ordering A).mp
  let v := enum A
  have inj : Function.Injective v := Subtype.val_injective.comp (Finset.equivFin A).symm.injective
  by_cases low : mass v ≤ A.card*(A.card-1)
  · exact at_most_mean (by omega) small v inj low
  have many : A.card < (active v).card := by
    by_contra! h
    exact low ((mass_bound (by omega) small v inj).trans (Nat.mul_le_mul_right _ h))
  by_cases near : ∃ (s : Perm (Fin A.card)) (r : Fin A.card) (g : G),
      ∀ i, i≠r → v i^((s i).val+1)=g
  · obtain ⟨s,r,g,off⟩ := near
    by_cases good : v r^((s r).val+1)=g ∨ v r ∉ Subgroup.zpowers g
    · exact ⟨_,reverse_fiber small v inj s g r off good⟩
    · push Not at good
      exact single G nc big A hn small sz pr s r g off good.1 good.2
  · push Not at near
    exact dense G nc big A hn small sz pr (lt_of_not_ge low) many near

end
end OMA.R_mo_316921_R1_H2_R1
