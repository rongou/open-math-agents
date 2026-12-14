import OMAReductions.R_oeis_a224292_R1

/-!
Insert successive new minima while reading permutations from right to left.
Keep track of the last prefix with no qualifying triple and the last prefix
with at most one ascending qualifying triple. Their difference counts the
slots that create the unique 1243. The two earliest slots preserve this
difference, and the third slot can restore it when the first two values rise.
The resulting series satisfies a quadratic kernel equation. The last part
uses two differential identities to extract the stated recurrences.
-/

open scoped List
namespace OMA.Unique1243
open OMA.S_oeis_a224292
private abbrev IsPerm (n : ℕ) (l : List ℕ) := l.Perm (List.range n)

private lemma perm_size {n : ℕ} {l : List ℕ} (h : IsPerm n l) : l.length=n := by
  simpa using h.length_eq

private lemma perm_mem {n : ℕ} {l : List ℕ} (h : IsPerm n l) {x : ℕ} :
    x ∈ l ↔ x < n := h.mem_iff.trans List.mem_range

private lemma perm_of_bounds {n : ℕ} {l : List ℕ} (nd : l.Nodup) (hl : l.length=n)
    (hh : ∀ x ∈ l, x < n) : IsPerm n l := by
  classical
  have hs : l.toFinset ⊆ Finset.range n := by
    simpa [Finset.subset_iff] using hh
  have eq : l.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le hs
    simp [List.toFinset_card_of_nodup nd,hl]
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  simpa using show x ∈ l.toFinset ↔ x ∈ Finset.range n by rw [eq]

private def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (σ i).val

private lemma perm_word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (permWord σ) := by
  apply perm_of_bounds
  · rw [permWord,List.ofFn_eq_map]
    exact (List.nodup_finRange _).map (fun a b h => σ.injective (Fin.val_injective h))
  · simp [permWord]
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (σ i).isLt

private lemma perm_word_injective (n : ℕ) : Function.Injective (@permWord n) := by
  intro a b h
  have e := List.ofFn_injective h
  ext i
  exact congrFun e i

private lemma perm_word_exists {n : ℕ} {l : List ℕ} (hl : IsPerm n l) :
    ∃ σ : Equiv.Perm (Fin n), permWord σ=l := by
  classical
  have len := perm_size hl
  let idx (i : Fin n) : Fin l.length := Fin.cast len.symm i
  let f (i : Fin n) : Fin n :=
    ⟨l.get (idx i),(perm_mem hl).mp (List.get_mem _ _)⟩
  have inject : Function.Injective f := by
    intro i j eq
    have h := (hl.nodup_iff.mpr List.nodup_range).get_inj_iff.mp (congrArg Fin.val eq :
      l.get (idx i)=l.get (idx j))
    exact Fin.val_injective (congrArg (fun x : Fin l.length => x.val) h)
  let σ := Equiv.ofBijective f inject.bijective_of_finite
  refine ⟨σ,?_⟩
  apply List.ext_getElem
  · simp [permWord,len]
  · intro i hi hj
    simp only [permWord,List.getElem_ofFn]
    rfl

private def Ins (w : List ℕ) (r : ℕ) : List ℕ :=
  (w.take r).map Nat.succ ++ 0 :: (w.drop r).map Nat.succ

private lemma sub_pivot {α : Type*} {s p q : List α} {a : α} :
    s <+ p ++ a :: q ↔ s <+ p ++ q ∨
      ∃ u v, s = u++a::v ∧ u <+ p ∧ v <+ q := by
  constructor
  · intro h
    obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_cons_iff.mp hv with hv | ⟨v',rfl,hv'⟩
    · exact Or.inl (hu.append hv)
    · exact Or.inr ⟨u,v',rfl,hu,hv'⟩
  · rintro (h | ⟨u,v,rfl,hu,hv⟩)
    · exact h.trans ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q)))
    · exact hu.append (List.Sublist.cons_cons _ hv)

private lemma ins_take_drop (w : List ℕ) (r : ℕ) :
    (w.take r).map Nat.succ ++ (w.drop r).map Nat.succ = w.map Nat.succ := by
  rw [←List.map_append,List.take_append_drop]

private lemma ins_length (w : List ℕ) (r : ℕ) : (Ins w r).length = w.length+1 := by
  have h := congrArg List.length (List.take_append_drop r w)
  simp only [List.length_append] at h
  simp only [Ins,List.length_append,List.length_map,List.length_cons]
  omega

private lemma ins_zero_index {w : List ℕ} {r : ℕ} (h : r≤w.length) :
    (Ins w r).idxOf 0 = r := by
  rw [Ins,List.idxOf_append_of_notMem (by rw [List.mem_map]; simp),List.idxOf_cons_self]
  simp [h]

private lemma ins_filter (w : List ℕ) (r : ℕ) :
    (Ins w r).filter (fun a => decide (0<a)) = w.map Nat.succ := by
  have h (l : List ℕ) : (l.map Nat.succ).filter (fun a => decide (0<a)) = l.map Nat.succ := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    simp
  simpa only [Ins,List.filter_append,List.filter_cons,Nat.lt_irrefl,decide_false,Bool.false_eq_true,if_false,h]
    using ins_take_drop w r

private lemma ins_inj {w v : List ℕ} {r s : ℕ} (hr : r≤w.length) (hs : s≤v.length)
    (eq : Ins w r = Ins v s) : w=v ∧ r=s := by
  constructor
  · apply (List.map_injective_iff.mpr Nat.succ_injective)
    rw [←ins_filter w r,←ins_filter v s,eq]
  · rw [←ins_zero_index hr,←ins_zero_index hs,eq]

private lemma ins_perm {n : ℕ} {w : List ℕ} (hp : IsPerm n w) (r : ℕ) :
    IsPerm (n+1) (Ins w r) := by
  have hperm : (Ins w r).Perm (0::w.map Nat.succ) := by
    simpa only [Ins,ins_take_drop] using
      (List.perm_middle : ((w.take r).map Nat.succ ++ 0 :: (w.drop r).map Nat.succ).Perm
        (0 :: ((w.take r).map Nat.succ ++ (w.drop r).map Nat.succ)))
  apply hperm.trans
  apply perm_of_bounds
  · have hn := hp.nodup_iff.mpr List.nodup_range
    exact List.nodup_cons.mpr ⟨by simp,hn.map Nat.succ_injective⟩
  · simp [perm_size hp]
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      have := (perm_mem hp).mp ha
      omega

private lemma split_min {n : ℕ} {w : List ℕ} (hp : IsPerm (n+1) w) :
    ∃ v r, IsPerm n v ∧ r≤v.length ∧ w=Ins v r := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((perm_mem hp).mpr (by omega : 0 < n+1))
  have hn := hp.nodup_iff.mpr List.nodup_range
  have p0 : 0 ∉ p := fun h => List.disjoint_of_nodup_append hn h (by simp)
  have q0 : 0 ∉ q := (List.nodup_cons.mp hn.of_append_right).1
  let v := (p++q).map Nat.pred
  have back : v.map Nat.succ = p++q := by
    unfold v
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (p++q)]
    apply List.map_congr_left
    intro a ha
    have e : a ≠ 0 := by
      intro e
      subst a
      exact (List.mem_append.mp ha).elim p0 q0
    exact Nat.succ_pred_eq_of_ne_zero e
  have vlen : v.length=n := by
    have e := perm_size hp
    simp [v] at *
    omega
  refine ⟨v,p.length,?_,by simp [v],?_⟩
  · refine perm_of_bounds ?_ vlen ?_
    · exact List.Nodup.of_map _ (back.symm ▸
        hn.sublist ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q))))
    · intro a ha
      have hm : a.succ ∈ p++q := back ▸ List.mem_map_of_mem ha
      have hm' : a.succ ∈ p++0::q :=
        ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q))).subset hm
      have := (perm_mem hp).mp hm'
      omega
  · simp only [Ins,List.map_take,List.map_drop,back,List.take_left,List.drop_left]

private def reversed {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := (permWord σ).reverse

private lemma reversed_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (reversed σ) :=
  (List.reverse_perm (permWord σ)).trans (perm_word_perm σ)

private lemma reversed_inj {n : ℕ} : Function.Injective (@reversed n) :=
  List.reverse_injective.comp (perm_word_injective n)

private lemma reversed_surj {n : ℕ} {w : List ℕ} (hw : IsPerm n w) :
    ∃ σ : Equiv.Perm (Fin n), reversed σ = w := by
  obtain ⟨σ,hσ⟩ := perm_word_exists ((List.reverse_perm w).trans hw)
  exact ⟨σ,by simp [reversed,hσ]⟩


private def Pat (up : Bool) : ℕ → List ℕ → Prop
  | 0, [a,b] => if up then a<b else b<a
  | 0, _ => False
  | m+1, s => ∃ p x, s=p++[x] ∧ Pat up m p ∧ ∀ a∈p, x<a

private lemma pat_length {up : Bool} {m : ℕ} {s : List ℕ} (h : Pat up m s) :
    s.length = m+2 := by
  induction m generalizing s with
  | zero => rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c,s⟩⟩⟩ <;> simp_all [Pat]
  | succ m ih =>
    obtain ⟨p,x,rfl,h,_⟩ := h
    simp [ih h]

private lemma pat_snoc (up : Bool) (m : ℕ) (p : List ℕ) (x : ℕ) :
    Pat up (m+1) (p++[x]) ↔ Pat up m p ∧ ∀ a∈p, x<a := by
  constructor
  · rintro ⟨q,y,eq,h,hlt⟩
    obtain ⟨rfl,hxy⟩ := List.append_inj' eq (by simp)
    have e : x=y := List.singleton_inj.mp hxy
    subst y
    exact ⟨h,hlt⟩
  · rintro ⟨h,hlt⟩
    exact ⟨p,x,rfl,h,hlt⟩

private lemma pat_map (up : Bool) (m : ℕ) (s : List ℕ) :
    Pat up m (s.map Nat.succ) ↔ Pat up m s := by
  induction m generalizing s with
  | zero =>
    rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c,s⟩⟩⟩ <;> cases up <;> simp [Pat]
  | succ m ih =>
    induction s using List.reverseRecOn with
    | nil => simp [Pat]
    | append_singleton p x _ =>
      rw [List.map_append,List.map_singleton,pat_snoc,pat_snoc,ih]
      simp

private noncomputable def hits (up : Bool) (m : ℕ) (w : List ℕ) : Finset (List ℕ) :=
  open Classical in
  (w.sublistsLen (m+2)).toFinset.filter (Pat up m)

private lemma mem_hits {up : Bool} {m : ℕ} {s w : List ℕ} :
    s∈hits up m w ↔ s <+ w ∧ Pat up m s := by
  classical
  simp only [hits,Finset.mem_filter,List.mem_toFinset,List.mem_sublistsLen]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,pat_length h.2⟩,h.2⟩⟩

private noncomputable def count (up : Bool) (m : ℕ) (w : List ℕ) : ℕ := (hits up m w).card

private lemma count_mono (up : Bool) (m : ℕ) {u w : List ℕ} (h : u <+ w) :
    count up m u ≤ count up m w :=
  Finset.card_le_card fun _ hs => mem_hits.mpr ⟨(mem_hits.mp hs).1.trans h,(mem_hits.mp hs).2⟩

private lemma count_small (up : Bool) (m : ℕ) {w : List ℕ} (h : w.length < m+2) :
    count up m w = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have le := (mem_hits.mp hs).1.length_le
  rw [pat_length (mem_hits.mp hs).2] at le
  omega

private lemma succ_list_inj : Function.Injective (List.map Nat.succ) :=
  List.map_injective_iff.mpr Nat.succ_injective

private lemma hit_map (up : Bool) (m : ℕ) (w : List ℕ) :
    hits up m (w.map Nat.succ) = (hits up m w).image (List.map Nat.succ) := by
  ext s
  simp only [mem_hits,Finset.mem_image]
  constructor
  · rintro ⟨hs,hp⟩
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨t,⟨ht,(pat_map _ _ _).mp hp⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have h := ht
    exact ⟨h.1.map _,(pat_map _ _ _).mpr h.2⟩

private lemma count_map (up : Bool) (m : ℕ) (w : List ℕ) :
    count up m (w.map Nat.succ) = count up m w := by
  unfold count
  rw [hit_map,Finset.card_image_of_injective _ succ_list_inj]

private def addZero (w : List ℕ) : List ℕ := w.map Nat.succ ++ [0]

private lemma addZero_inj : Function.Injective addZero := by
  intro s t h
  apply succ_list_inj
  exact List.append_inj_left' h rfl

private lemma hit_ins (up : Bool) (m : ℕ) (w : List ℕ) (r : ℕ) :
    hits up (m+1) (Ins w r) =
      (hits up (m+1) w).image (List.map Nat.succ) ∪
        (hits up m (w.take r)).image addZero := by
  ext s
  simp only [Finset.mem_union,mem_hits,Finset.mem_image,Ins,sub_pivot,ins_take_drop]
  constructor
  · rintro ⟨hs,hp⟩
    rcases hs with hs | ⟨u,v,huv,hu,hv⟩
    · left
      obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
      exact ⟨t,⟨ht,(pat_map _ _ _).mp hp⟩,rfl⟩
    · right
      obtain ⟨p,a,hpa,hpat,hlt⟩ := hp
      have h0 : 0 ∈ s := by rw [huv]; simp
      have ha : a=0 := by
        rw [hpa] at h0
        rcases List.mem_append.mp h0 with h | h
        · have := hlt 0 h
          omega
        · simpa [eq_comm] using h
      subst a
      have vnil : v=[] := by
        cases v with
        | nil => rfl
        | cons b v =>
          have h : 0 ∈ p := by
            have hd : (u++0::b::v).dropLast = p := by rw [←huv,hpa]; simp
            rw [←hd,List.dropLast_append_cons]
            exact List.mem_append_right _ (by simp)
          have := hlt 0 h
          omega
      subst v
      have e : u=p := List.append_inj_left' (huv.symm.trans hpa) rfl
      subst p
      obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hu
      exact ⟨t,⟨ht,(pat_map _ _ _).mp hpat⟩,huv.symm⟩
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · have h := ht
      exact ⟨Or.inl (h.1.map _),(pat_map _ _ _).mpr h.2⟩
    · have h := ht
      refine ⟨Or.inr ⟨t.map Nat.succ,[],rfl,h.1.map _,List.nil_sublist _⟩,
        (pat_snoc ..).mpr ⟨(pat_map _ _ _).mpr h.2,?_⟩⟩
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      omega

private lemma count_ins (up : Bool) (m : ℕ) (w : List ℕ) (r : ℕ) :
    count up (m+1) (Ins w r) = count up (m+1) w + count up m (w.take r) := by
  unfold count
  rw [hit_ins,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ succ_list_inj,
    Finset.card_image_of_injective _ addZero_inj]
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp ht
  have h : 0 ∈ t.map Nat.succ := hu ▸ (show 0∈addZero u by simp [addZero])
  rw [List.mem_map] at h
  obtain ⟨x,_,hx⟩ := h
  omega

private lemma take_ins_short {w : List ℕ} {r j : ℕ} (hr : r≤w.length) (hj : j≤r) :
    (Ins w r).take j = (w.take j).map Nat.succ := by
  have h : j ≤ ((w.take r).map Nat.succ).length := by simpa [hr] using hj
  rw [Ins,List.take_append_of_le_length h,←List.map_take,List.take_take,min_eq_left hj]

private lemma take_ins_long {w : List ℕ} {r j : ℕ} (hr : r≤j) (hj : j≤w.length) :
    (Ins w r).take (j+1) = Ins (w.take j) r := by
  have e : ((w.take r).map Nat.succ).length = r := by simp [hr.trans hj]
  rw [Ins,List.take_append,List.take_of_length_le (show ((w.take r).map Nat.succ).length ≤ j+1
    by rw [e]; omega),e,show j+1-r=j-r+1 by omega,List.take_succ_cons,←List.map_take,←List.drop_take]
  simp [Ins,List.take_take,min_eq_left hr]

private abbrev zeroTriples (w : List ℕ) : Prop :=
  count false 1 w = 0 ∧ count true 1 w = 0

private abbrev oneTriple (w : List ℕ) : Prop :=
  count false 1 w = 0 ∧ count true 1 w ≤ 1

private abbrev zeroQuads (w : List ℕ) : Prop :=
  count false 2 w = 0 ∧ count true 2 w = 0

private abbrev oneQuad (w : List ℕ) : Prop :=
  count false 2 w = 0 ∧ count true 2 w = 1

private noncomputable def cutSet (P : List ℕ → Prop) (w : List ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range (w.length+1)).filter (fun j => P (w.take j))

private lemma mem_cut {P : List ℕ → Prop} {w : List ℕ} {j : ℕ} :
    j ∈ cutSet P w ↔ j≤w.length ∧ P (w.take j) := by
  classical
  simp [cutSet]

private noncomputable def cut (P : List ℕ → Prop) (w : List ℕ) : ℕ :=
  (cutSet P w).sup id

private lemma cut_spec (P : List ℕ → Prop) (w : List ℕ) (he : P [])
    (hm : ∀ {u v}, u <+ v → P v → P u) :
    cut P w ≤ w.length ∧ ∀ j ≤ w.length, (P (w.take j) ↔ j≤cut P w) := by
  have h0 : 0 ∈ cutSet P w := mem_cut.mpr ⟨Nat.zero_le _,by simpa using he⟩
  have hn : (cutSet P w).Nonempty := ⟨0,h0⟩
  have hc : cut P w = (cutSet P w).max' hn := by
    apply le_antisymm
    · apply Finset.sup_le
      exact fun b h => Finset.le_max' _ _ h
    · exact Finset.le_sup (f := id) (Finset.max'_mem _ hn)
  have hmax : cut P w ∈ cutSet P w := hc ▸ Finset.max'_mem _ hn
  have ⟨hlen,ht⟩ := mem_cut.mp hmax
  refine ⟨hlen,fun j hj => ⟨?_,?_⟩⟩
  · intro h
    exact Finset.le_sup (f := id) (mem_cut.mpr ⟨hj,h⟩)
  · intro h
    exact hm (List.take_prefix_take_left h).sublist ht

private noncomputable def depth (w : List ℕ) : ℕ := cut zeroTriples w

private noncomputable def upper (w : List ℕ) : ℕ := cut oneTriple w

private noncomputable def gap (w : List ℕ) : ℕ := upper w - depth w

private lemma d_spec (w : List ℕ) :
    depth w ≤ w.length ∧ ∀ j ≤ w.length, (zeroTriples (w.take j) ↔ j≤depth w) := by
  apply cut_spec
  · exact ⟨count_small false 1 (by decide),count_small true 1 (by decide)⟩
  · intro u v h h'
    have h0 := count_mono false 1 h
    have h1 := count_mono true 1 h
    exact ⟨by omega,by omega⟩

private lemma e_spec (w : List ℕ) :
    upper w ≤ w.length ∧ ∀ j ≤ w.length, (oneTriple (w.take j) ↔ j≤upper w) := by
  apply cut_spec
  · exact ⟨count_small false 1 (by decide),by rw [count_small true 1 (by decide : ([] : List ℕ).length<3)]; decide⟩
  · intro u v h h'
    have h0 := count_mono false 1 h
    have h1 := count_mono true 1 h
    exact ⟨by omega,by omega⟩

private lemma depth_le_upper (w : List ℕ) : depth w ≤ upper w := by
  have h := (d_spec w).2 _ (d_spec w).1 |>.mpr (le_refl _)
  exact (e_spec w).2 _ (d_spec w).1 |>.mp ⟨h.1,h.2.le.trans (by decide)⟩

private lemma short_le_depth {w : List ℕ} {r : ℕ} (h : r≤w.length) (h2 : r≤2) :
    r≤depth w := by
  apply (d_spec w).2 _ h |>.mp
  have hh : (w.take r).length<3 := by simp [h]; omega
  exact ⟨count_small false 1 hh,count_small true 1 hh⟩

private lemma bound_unique {P : List ℕ → Prop} {w : List ℕ} {d e : ℕ}
    (hd : d≤w.length) (he : e≤w.length)
    (h1 : ∀ j ≤ w.length, P (w.take j) ↔ j≤d)
    (h2 : ∀ j ≤ w.length, P (w.take j) ↔ j≤e) : d=e := by
  exact le_antisymm ((h2 d hd).mp ((h1 d hd).mpr le_rfl)) ((h1 e he).mp ((h2 e he).mpr le_rfl))

private lemma pairs_small (up : Bool) {w : List ℕ} (h : w.length≤1) : count up 0 w=0 :=
  count_small up _ (by omega)

private lemma pairs_two (up : Bool) (a b : ℕ) :
    count up 0 [a,b] = if (if up then a<b else b<a) then 1 else 0 := by
  have mem (s : List ℕ) : s ∈ hits up 0 [a,b] ↔ s=[a,b] ∧ (if up then a<b else b<a) := by
    rw [mem_hits]
    constructor
    · rintro ⟨h,h'⟩
      have e := h.eq_of_length (pat_length h')
      subst s
      exact ⟨rfl,h'⟩
    · rintro ⟨rfl,h⟩
      exact ⟨List.Sublist.refl _,h⟩
  unfold count
  by_cases h : (if up then a<b else b<a)
  · have e : hits up 0 [a,b] = {[a,b]} := by ext s; rw [mem]; simp [h]
    rw [if_pos h,e,Finset.card_singleton]
  · have e : hits up 0 [a,b] = ∅ := by ext s; rw [mem]; simp [h]
    rw [if_neg h,e,Finset.card_empty]

private lemma pair_exists {w : List ℕ} {a b : ℕ} (h : [a,b] <+ w) (ne : a≠b) :
    ∃ up, [a,b] ∈ hits up 0 w := by
  rcases lt_or_gt_of_ne ne with ha | hb
  · exact ⟨true,mem_hits.mpr ⟨h,ha⟩⟩
  · exact ⟨false,mem_hits.mpr ⟨h,hb⟩⟩

private lemma pairs_large {w : List ℕ} (hn : w.Nodup) (h : 3≤w.length) :
    1 < count false 0 w + count true 0 w := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp at h
  have e : [a,b] <+ a::b::c::t := List.sublist_append_left [a,b] _
  have f : [a,c] <+ a::b::c::t := (List.sublist_append_left [c] t).cons b |>.cons_cons a
  have neb : a≠b := List.pairwise_iff_forall_sublist.mp hn e
  have nec : a≠c := List.pairwise_iff_forall_sublist.mp hn f
  have ne : ([a,b] : List ℕ) ≠ [a,c] := by
    intro h
    have hbc : b=c := (List.cons.inj (List.cons.inj h).2).1
    exact List.pairwise_iff_forall_sublist.mp hn (List.Sublist.cons a (List.sublist_append_left [b,c] t)) hbc
  obtain ⟨i,hi⟩ := pair_exists e neb
  obtain ⟨j,hj⟩ := pair_exists f nec
  cases i <;> cases j
  · exact (Finset.one_lt_card.mpr ⟨_,hi,_,hj,ne⟩).trans_le (Nat.le_add_right _ _)
  · have h1 : 0 < count false 0 (a::b::c::t) := Finset.card_pos.mpr ⟨_,hi⟩
    have h2 : 0 < count true 0 (a::b::c::t) := Finset.card_pos.mpr ⟨_,hj⟩
    omega
  · have h1 : 0 < count false 0 (a::b::c::t) := Finset.card_pos.mpr ⟨_,hj⟩
    have h2 : 0 < count true 0 (a::b::c::t) := Finset.card_pos.mpr ⟨_,hi⟩
    omega
  · exact (Finset.one_lt_card.mpr ⟨_,hi,_,hj,ne⟩).trans_le (Nat.le_add_left _ _)

private def ascending : List ℕ → Bool
  | a::b::_ => decide (a<b)
  | _ => false

private lemma asc_ins_zero {w : List ℕ} (hw : 1≤w.length) :
    ascending (Ins w 0) = true := by
  cases w with
  | nil => simp at hw
  | cons a t => simp [Ins,ascending]

private lemma asc_ins_one (w : List ℕ) : ascending (Ins w 1) = false := by
  cases w with
  | nil => simp [Ins,ascending]
  | cons a t => simp [Ins,ascending]

private lemma asc_ins_large {w : List ℕ} {r : ℕ} (hr : 2≤r) :
    ascending (Ins w r) = ascending w := by
  obtain ⟨p,rfl⟩ : ∃ p, r=p+2 := ⟨r-2,by omega⟩
  cases w with
  | nil => simp [Ins,ascending]
  | cons a w =>
    cases w with
    | nil => simp [Ins,ascending]
    | cons b w => simp [Ins,ascending]

private lemma pair_status {w : List ℕ} (hn : w.Nodup) {r : ℕ} (hr : r≤w.length) :
    ((count false 0 (w.take r)=0 ∧ count true 0 (w.take r)=0) ↔ r≤1) ∧
    ((count false 0 (w.take r)=0 ∧ count true 0 (w.take r)≤1) ↔
      r≤1 ∨ r=2 ∧ ascending w=true) := by
  have hn' := hn.sublist (List.take_sublist r w)
  have hl : (w.take r).length = r := by simp [hr]
  by_cases h₁ : r≤1
  · simp [h₁,pairs_small false (hl ▸ h₁),pairs_small true (hl ▸ h₁)]
  · by_cases h₂ : r=2
    · subst r
      rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp at hr
      have ne : a≠b := List.pairwise_iff_forall_sublist.mp hn (List.sublist_append_left [a,b] w)
      have hlt : a<b ∨ b<a := lt_or_gt_of_ne ne
      rcases hlt with h | h
      · simp [pairs_two,ascending,h,not_lt_of_gt h]
      · simp [pairs_two,ascending,h,not_lt_of_gt h]
    · have h := pairs_large hn' (by omega)
      simp only [h₁,h₂,false_and,or_false,iff_false]
      exact ⟨fun h' => by omega,fun h' => by omega⟩

private def next (d r : ℕ) : ℕ := if r≤1 then d+1 else r

private lemma d_ins_safe {w : List ℕ} (hn : w.Nodup) {r : ℕ} (hr : r≤depth w) :
    depth (Ins w r) = next (depth w) r := by
  obtain ⟨hd,hs⟩ := d_spec w
  have hw := hr.trans hd
  have pair := (pair_status hn hw).1
  refine bound_unique (d_spec (Ins w r)).1 ?_ (d_spec (Ins w r)).2 ?_
  · rw [ins_length]
    unfold next
    split <;> omega
  · intro j hj
    rw [ins_length] at hj
    by_cases h : j≤r
    · rw [take_ins_short hw h]
      simp only [zeroTriples,count_map]
      change zeroTriples (w.take j) ↔ _
      rw [hs j (h.trans hw)]
      unfold next
      split <;> omega
    · have j' : j=j-1+1 := by omega
      rw [j',take_ins_long (by omega) (by omega)]
      simp only [zeroTriples,count_ins false 0,count_ins true 0,Nat.zero_add,
        List.take_take,min_eq_left (show r≤j-1 by omega)]
      have eq := hs (j-1) (by omega)
      unfold next
      by_cases small : r≤1
      · rw [if_pos small]
        have h0 := pair.mpr small
        simp only [h0.1,h0.2,Nat.add_zero]
        exact eq.trans (by omega)
      · rw [if_neg small,iff_false_intro (by omega : ¬j-1+1≤r),iff_false]
        intro p
        exact small (pair.mp ⟨by omega,by omega⟩)

private lemma e_ins_safe {w : List ℕ} (hn : w.Nodup) {r : ℕ} (hr : r≤depth w) :
    upper (Ins w r) = if r≤1 then upper w+1
      else if r=2 ∧ ascending w=true then depth w+1 else r := by
  obtain ⟨hd,hs⟩ := d_spec w
  obtain ⟨he,ht⟩ := e_spec w
  have hde := depth_le_upper w
  have hw := hr.trans hd
  obtain ⟨pair0,pair1⟩ := pair_status hn hw
  refine bound_unique (e_spec (Ins w r)).1 ?_ (e_spec (Ins w r)).2 ?_
  · rw [ins_length]
    split <;> (try split) <;> omega
  · intro j hj
    rw [ins_length] at hj
    by_cases h : j≤r
    · rw [take_ins_short hw h]
      simp only [oneTriple,count_map]
      change oneTriple (w.take j) ↔ _
      rw [ht j (h.trans hw)]
      split <;> (try split) <;> omega
    · have j' : j=j-1+1 := by omega
      rw [j',take_ins_long (by omega) (by omega)]
      simp only [oneTriple,count_ins false 0,count_ins true 0,Nat.zero_add,
        List.take_take,min_eq_left (show r≤j-1 by omega)]
      by_cases small : r≤1
      · rw [if_pos small]
        have h0 := pair0.mpr small
        simp only [h0.1,h0.2,Nat.add_zero]
        exact (ht (j-1) (by omega)).trans (by omega)
      · rw [if_neg small]
        by_cases mid : r=2 ∧ ascending w=true
        · rw [if_pos mid]
          have h1 := pair1.mpr (Or.inr mid)
          have nonzero := mt pair0.mp small
          have eq : count true 0 (w.take r)=1 := by
            by_contra! h''
            exact nonzero ⟨h1.1,by omega⟩
          simp only [h1.1,eq,Nat.add_zero]
          have t := hs (j-1) (by omega)
          simp only [zeroTriples] at t
          omega
        · rw [if_neg mid,iff_false_intro (by omega : ¬j-1+1≤r),iff_false]
          intro p
          exact (pair1.mp ⟨by omega,by omega⟩).elim small mid 

private lemma d_ins_birth {w : List ℕ} {r : ℕ} (hr : depth w<r) (hw : r≤w.length) :
    depth (Ins w r) = depth w := by
  obtain ⟨hd,hs⟩ := d_spec w
  refine bound_unique (d_spec (Ins w r)).1 (by rw [ins_length]; omega) (d_spec (Ins w r)).2 ?_
  intro j hj
  by_cases h : j≤r
  · rw [take_ins_short hw h]
    simpa only [zeroTriples,count_map] using hs j (h.trans hw)
  · have nb : ¬zeroTriples ((Ins w r).take r) := by
      rw [take_ins_short hw le_rfl]
      simpa only [zeroTriples,count_map] using (hs _ hw).not.mpr hr.not_ge
    constructor
    · intro z
      have sub : (Ins w r).take r <+ (Ins w r).take j :=
        (List.take_prefix_take_left (by omega)).sublist
      have c0 := count_mono false 1 sub
      have c1 := count_mono true 1 sub
      exact False.elim (nb ⟨by omega,by omega⟩)
    · omega

private lemma gap_ins_safe {w : List ℕ} (hn : w.Nodup) {r : ℕ} (hr : r≤depth w) :
    gap (Ins w r) = if r≤1 then gap w else if r=2 ∧ ascending w=true then depth w-1 else 0 := by
  rw [gap,d_ins_safe hn hr,e_ins_safe hn hr]
  unfold next
  by_cases h : r≤1
  · simp [h,gap]
  · simp only [if_neg h]
    split <;> rename_i e
    · omega
    · simp

private lemma zero_ins {w : List ℕ} {r : ℕ} (hr : r≤w.length) :
    zeroQuads (Ins w r) ↔ zeroQuads w ∧ r≤depth w := by
  rw [← (d_spec w).2 _ hr]
  simp only [zeroQuads,zeroTriples,count_ins false 1,count_ins true 1,Nat.reduceAdd]
  omega

private lemma one_ins {w : List ℕ} {r : ℕ} (hr : r≤w.length) :
    oneQuad (Ins w r) ↔
      (oneQuad w ∧ r≤depth w) ∨ (zeroQuads w ∧ depth w<r ∧ r≤upper w) := by
  rw [← (d_spec w).2 _ hr,← Nat.not_le,← (d_spec w).2 _ hr,← (e_spec w).2 _ hr]
  simp only [oneQuad,zeroQuads,zeroTriples,oneTriple,count_ins false 1,count_ins true 1,Nat.reduceAdd]
  omega

private noncomputable def words (n : ℕ) : Finset (List ℕ) := (List.range n).permutations.toFinset

private lemma mem_words {n : ℕ} {w : List ℕ} : w ∈ words n ↔ IsPerm n w := by
  simp [words,List.mem_permutations]

private noncomputable def free (n : ℕ) : Finset (List ℕ) :=
  open Classical in (words n).filter zeroQuads

private noncomputable def once (n : ℕ) : Finset (List ℕ) :=
  open Classical in (words n).filter oneQuad

private lemma mem_free {n : ℕ} {w : List ℕ} :
    w∈free n ↔ IsPerm n w ∧ zeroQuads w := by
  classical
  simp [free,mem_words]

private lemma mem_once {n : ℕ} {w : List ℕ} :
    w∈once n ↔ IsPerm n w ∧ oneQuad w := by
  classical
  simp [once,mem_words]

private lemma words_zero : words 0 = {[]} := by
  ext w
  rw [mem_words,Finset.mem_singleton]
  exact ⟨fun h => List.length_eq_zero_iff.mp (perm_size h),fun h => h ▸ List.Perm.nil⟩

private lemma free_zero : free 0 = {[]} := by
  classical
  simp [free,words_zero,zeroQuads,count_small false 2 (by decide : ([] : List ℕ).length<4),
    count_small true 2 (by decide : ([] : List ℕ).length<4)]

private lemma once_zero : once 0 = ∅ := by
  classical
  simp [once,words_zero,oneQuad,count_small true 2 (by decide : ([] : List ℕ).length<4)]

private def extend (base : Finset (List ℕ)) (slots : List ℕ → Finset ℕ) : Finset (List ℕ) :=
  base.biUnion fun w => (slots w).image (Ins w)

private lemma mem_extend {w : List ℕ} {base : Finset (List ℕ)} {slots : List ℕ → Finset ℕ} :
    w ∈ extend base slots ↔ ∃ a∈base, ∃ r∈slots a, Ins a r=w := by
  simp [extend]

private lemma extend_sum {M : Type*} [AddCommMonoid M] (f : List ℕ → M)
    {base : Finset (List ℕ)} {slots : List ℕ → Finset ℕ} (h : ∀ w∈base, ∀ r∈slots w,r≤w.length) :
    ∑ w ∈ extend base slots, f w = ∑ w ∈ base, ∑ r ∈ slots w, f (Ins w r) := by
  unfold extend
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun w hw =>
      Finset.sum_image (fun r hr s hs eq => (ins_inj (h w hw r hr) (h w hw s hs) eq).2)
  · intro w hw v hv ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp hz'
    exact ne (ins_inj (h v hv s hs) (h w hw r hr) eq).1.symm

private noncomputable def allowed (w : List ℕ) : Finset ℕ := Finset.range (depth w+1)
private noncomputable def birth (w : List ℕ) : Finset ℕ := Finset.Ioc (depth w) (upper w)

private lemma allowed_le {w : List ℕ} {r : ℕ} (hr : r∈allowed w) : r≤w.length :=
  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (d_spec w).1

private lemma birth_le {w : List ℕ} {r : ℕ} (hr : r∈birth w) : r≤w.length :=
  (Finset.mem_Ioc.mp hr).2.trans (e_spec w).1

private lemma free_step (n : ℕ) : free (n+1) = extend (free n) allowed := by
  ext w
  rw [mem_free,mem_extend]
  constructor
  · rintro ⟨hp,hz⟩
    obtain ⟨v,r,hv,hr,rfl⟩ := split_min hp
    obtain ⟨hv',hd⟩ := (zero_ins hr).mp hz
    exact ⟨v,mem_free.mpr ⟨hv,hv'⟩,r,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hd),rfl⟩
  · rintro ⟨v,hv,r,hr,rfl⟩
    have hp := mem_free.mp hv
    exact ⟨ins_perm hp.1 _,(zero_ins (allowed_le hr)).mpr
      ⟨hp.2,Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩⟩

private lemma once_step (n : ℕ) :
    once (n+1) = extend (once n) allowed ∪ extend (free n) birth := by
  ext w
  rw [mem_once,Finset.mem_union,mem_extend,mem_extend]
  constructor
  · rintro ⟨hp,ho⟩
    obtain ⟨v,r,hv,hr,rfl⟩ := split_min hp
    rcases (one_ins hr).mp ho with ⟨ho,hd⟩ | ⟨hz,hd,he⟩
    · exact Or.inl ⟨v,mem_once.mpr ⟨hv,ho⟩,r,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hd),rfl⟩
    · exact Or.inr ⟨v,mem_free.mpr ⟨hv,hz⟩,r,Finset.mem_Ioc.mpr ⟨hd,he⟩,rfl⟩
  · rintro (⟨v,hv,r,hr,rfl⟩ | ⟨v,hv,r,hr,rfl⟩)
    · have hp := mem_once.mp hv
      exact ⟨ins_perm hp.1 _,(one_ins (allowed_le hr)).mpr (Or.inl
        ⟨hp.2,Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩)⟩
    · have hp := mem_free.mp hv
      have ⟨hd,he⟩ := Finset.mem_Ioc.mp hr
      exact ⟨ins_perm hp.1 _,(one_ins (birth_le hr)).mpr (Or.inr ⟨hp.2,hd,he⟩)⟩

private lemma free_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    ∑ w ∈ free (n+1), f w = ∑ w ∈ free n, ∑ r ∈ allowed w, f (Ins w r) := by
  rw [free_step,extend_sum _ (fun _ _ _ h => allowed_le h)]

private lemma once_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    ∑ w ∈ once (n+1), f w =
      (∑ w ∈ once n, ∑ r ∈ allowed w, f (Ins w r)) +
        ∑ w ∈ free n, ∑ r ∈ birth w, f (Ins w r) := by
  rw [once_step,Finset.sum_union,extend_sum _ (fun _ _ _ h => allowed_le h),
    extend_sum _ (fun _ _ _ h => birth_le h)]
  apply Finset.disjoint_left.mpr
  intro w ha hb
  obtain ⟨v,hv,r,hr,rfl⟩ := mem_extend.mp ha
  obtain ⟨u,hu,s,hs,eq⟩ := mem_extend.mp hb
  have e := (ins_inj (birth_le hs) (allowed_le hr) eq).1
  subst u
  have h0 := (mem_free.mp hu).2.2
  have h1 := (mem_once.mp hv).2.2
  omega

private lemma sub_indices {n m : ℕ} (f : Fin n → ℕ) (l : List ℕ) (hl : l.length=m) :
    l <+ List.ofFn f ↔ ∃ idx : Fin m → Fin n, StrictMono idx ∧
      l = List.ofFn (fun i => f (idx i)) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨g,hg⟩
    let inc (i : Fin m) : Fin l.length := ⟨i.val,hl.symm ▸ i.isLt⟩
    let idx (i : Fin m) : Fin n :=
      ⟨(g (inc i)).val,by simpa only [List.length_ofFn] using (g (inc i)).isLt⟩
    refine ⟨idx,fun a b hab => g.strictMono (show inc a < inc b from hab),?_⟩
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      rw [List.getElem_ofFn]
      have h := hg ⟨i,hi⟩
      simpa only [List.get_ofFn,idx,inc,List.get_eq_getElem,List.getElem_ofFn] using h
  · rintro ⟨idx,hidx,rfl⟩
    let inc (i : Fin (List.ofFn (fun i => f (idx i))).length) : Fin m :=
      ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
    let g (i : Fin (List.ofFn (fun i => f (idx i))).length) : Fin (List.ofFn f).length :=
      ⟨(idx (inc i)).val,by simpa only [List.length_ofFn] using (idx (inc i)).isLt⟩
    refine ⟨OrderEmbedding.ofStrictMono g (fun a b hab => hidx (show inc a < inc b from hab)),?_⟩
    intro i
    simp only [List.get_ofFn]
    rfl

private def shape (up : Bool) : Fin 4 → ℕ :=
  if up then ![1,2,4,3] else ![1,2,3,4]

private lemma ofFn_four (f : Fin 4 → ℕ) :
    List.ofFn f = [f 0,f 1,f 2,f 3] := by
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi : i<4 := by simpa using h
    interval_cases i <;> simp

private lemma pattern_values (up : Bool) (a b c d : ℕ) :
    Pat up 2 [d,c,b,a] ↔ a<b ∧ b<c ∧ b<d ∧ (if up then d<c else c<d) := by
  change Pat up 2 (([d,c]++[b])++[a]) ↔ _
  rw [pat_snoc up 1,pat_snoc up 0]
  cases up <;> simp [Pat] <;> omega

private lemma pattern_idx (up : Bool) (f : Fin 4 → ℕ) :
    Pat up 2 (List.ofFn f).reverse ↔
      ∀ i j : Fin 4, (f i<f j ↔ shape up i<shape up j) := by
  rw [ofFn_four]
  change Pat up 2 [f 3,f 2,f 1,f 0] ↔ _
  rw [pattern_values]
  cases up
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · intro h i j
      fin_cases i <;> fin_cases j <;> simp [shape] <;> omega
    · intro h
      exact ⟨(h 0 1).mpr (by decide),(h 1 2).mpr (by decide),
        (h 1 3).mpr (by decide),(h 2 3).mpr (by decide)⟩
  · simp only [ite_true]
    constructor
    · intro h i j
      fin_cases i <;> fin_cases j <;> simp [shape] <;> omega
    · intro h
      exact ⟨(h 0 1).mpr (by decide),(h 1 2).mpr (by decide),
        (h 1 3).mpr (by decide),(h 3 2).mpr (by decide)⟩

private lemma count_occ (up : Bool) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    count up 2 (reversed σ) = occ σ (shape up) := by
  classical
  symm
  unfold count occ
  apply Finset.card_bij (fun idx _ => (List.ofFn (fun i => (σ (idx i)).val)).reverse)
  · intro idx hi
    have hj := (Finset.mem_filter.mp hi).2
    have sub : List.ofFn (fun i => (σ (idx i)).val) <+ permWord σ :=
      (sub_indices _ _ (List.length_ofFn (f := fun i => (σ (idx i)).val))).mpr
        ⟨idx,hj.1,rfl⟩
    exact mem_hits.mpr ⟨sub.reverse,(pattern_idx _ _).mpr hj.2⟩
  · intro i _ j _ h
    have e := List.ofFn_injective (List.reverse_injective h)
    exact funext fun z => σ.injective (Fin.val_injective (congrFun e z))
  · intro s hs
    obtain ⟨hs,hpat⟩ := mem_hits.mp hs
    have hl : s.reverse.length=4 := by simp [pat_length hpat]
    have sub : s.reverse <+ permWord σ := by simpa [reversed] using hs.reverse
    obtain ⟨idx,hidx,e⟩ := (sub_indices _ _ hl).mp sub
    have e' : (List.ofFn (fun i => (σ (idx i)).val)).reverse = s :=
      (List.reverse_reverse s).symm ▸ congrArg List.reverse e.symm
    have ht := (pattern_idx up fun i => (σ (idx i)).val).mp (e'.symm ▸ hpat)
    exact ⟨idx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hidx,ht⟩,e'⟩

private lemma seq_count (n : ℕ) : a n = (once n).card := by
  classical
  unfold a
  apply Finset.card_bij (fun σ _ => reversed σ)
  · intro σ h
    obtain ⟨_,h0,h1⟩ := Finset.mem_filter.mp h
    exact mem_once.mpr ⟨reversed_perm σ,(count_occ false σ).trans h0,(count_occ true σ).trans h1⟩
  · intro σ _ τ _ h
    exact reversed_inj h
  · intro w hw
    obtain ⟨hp,h0,h1⟩ := mem_once.mp hw
    obtain ⟨σ,rfl⟩ := reversed_surj hp
    exact ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(count_occ false σ).symm.trans h0,
      (count_occ true σ).symm.trans h1⟩,rfl⟩

open PowerSeries

private abbrev PS := PowerSeries ℚ

private noncomputable def rCoeff (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | n+1 => 2 * (∑ i : Fin (n+1), rCoeff i.val * rCoeff (n-i.val)) - rCoeff n
termination_by n
decreasing_by
  all_goals first | have := i.isLt; omega | omega

private noncomputable def R : PS := PowerSeries.mk rCoeff
private noncomputable def H : PS := 2*R-1
private noncomputable def G : PS := 1+X*H
private noncomputable def E (d : ℕ) : PS := G*R^d

private lemma const_R : constantCoeff R = 1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,R,PowerSeries.coeff_mk,rCoeff]

private lemma const_E (d : ℕ) : constantCoeff (E d) = 1 := by
  simp [E,G,const_R]

private lemma r_eq : R = 1 + X*(2*R^2-R) := by
  have h2 : (2 : PS) = PowerSeries.C 2 := by simp only [map_ofNat]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,const_R]
  | succ n =>
    rw [h2]
    simp only [map_add,PowerSeries.coeff_one,if_neg n.succ_ne_zero,zero_add,
      PowerSeries.coeff_succ_X_mul,map_sub,PowerSeries.coeff_C_mul]
    simp only [sq,R,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk]
    rw [rCoeff]
    rw [Fin.sum_univ_eq_sum_range (fun i => rCoeff i * rCoeff (n-i))]

private lemma G_mul_R : G*R=H := by
  unfold G H
  linear_combination -r_eq

private lemma H_inv : H*(1-2*X*R)=1 := by
  unfold H
  linear_combination 2*r_eq

private lemma E_succ (d : ℕ) : E (d+1) = R*E d := by
  simp only [E,pow_succ]
  ring

private lemma E_zero : E 0 = G := by simp [E]

private lemma E_one : E 1 = H := by simpa only [E,pow_one] using G_mul_R

private lemma allowed_two {M : Type*} [AddCommMonoid M] (w : List ℕ) (hd : 1≤depth w)
    (f : ℕ → M) :
    ∑ r ∈ allowed w, f r = (∑ r ∈ Finset.range (depth w-1), f (r+2)) + f 1 + f 0 := by
  unfold allowed
  obtain ⟨d,h⟩ : ∃ d, depth w=d+1 := ⟨depth w-1,by omega⟩
  rw [h,Nat.add_sub_cancel,Finset.sum_range_succ',Finset.sum_range_succ']

private lemma child_sum {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    (∑ r ∈ Finset.range (d+2), f (next (d+1) r)) =
      f (d+2)+f (d+2)+∑ r ∈ Finset.range d, f (r+2) := by
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [next,show 0+1=1 by decide,show (1:ℕ)≤1 by decide,
    show (0:ℕ)≤1 by decide,if_true,Nat.add_assoc]
  have h : ∀ j, ¬j+2≤1 := by omega
  simp only [h,if_false]
  ac_rfl

private lemma E_step (d : ℕ) :
    E d = 1+X*(∑ r ∈ Finset.range (d+1), E (next d r)) := by
  cases d with
  | zero => simp [E_zero,G,E_one,next]
  | succ d =>
    rw [child_sum d E]
    induction d with
    | zero =>
      simp only [Nat.reduceAdd,Finset.range_zero,Finset.sum_empty,add_zero,E_succ 1,E_one]
      linear_combination H_inv
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have e1 : E (d+2)=R*E (d+1) := E_succ (d+1)
      have e2 : E (d+3)=R*E (d+2) := E_succ (d+2)
      rw [e1] at ih
      change E (d+2) = 1+X*(E (d+3)+E (d+3)+(_+E (d+2)))
      rw [e2,e1]
      linear_combination ih + E (d+1)*r_eq

private lemma E_coeff_step (n d : ℕ) :
    (PowerSeries.coeff (n+1)) (E d) =
      ∑ r ∈ Finset.range (d+1), (PowerSeries.coeff n) (E (next d r)) := by
  conv_lhs => rw [E_step d]
  simp [PowerSeries.coeff_one,PowerSeries.coeff_succ_X_mul]

private lemma E_coeff_zero (d : ℕ) : (PowerSeries.coeff 0) (E d) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,const_E]

private lemma free_nonempty_depth {n : ℕ} {w : List ℕ} (hn : 1≤n) (hw : w∈free n) :
    1≤depth w := short_le_depth (by rw [perm_size (mem_free.mp hw).1]; exact hn) (by decide)

private lemma free_two_depth {n : ℕ} {w : List ℕ} (hn : 2≤n) (hw : w∈free n) :
    2≤depth w := short_le_depth (by rw [perm_size (mem_free.mp hw).1]; exact hn) (by decide)

private lemma depth_empty : depth []=0 := Nat.le_zero.mp (d_spec []).1
private lemma gap_empty : gap []=0 := by
  rw [gap,Nat.le_zero.mp (e_spec []).1,depth_empty]

private noncomputable def wf (n m : ℕ) : ℚ :=
  ∑ w ∈ free n, (PowerSeries.coeff m) (E (depth w))

private lemma wf_step (n m : ℕ) : wf (n+1) m = wf n (m+1) := by
  unfold wf
  rw [free_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [E_coeff_step]
  apply Finset.sum_congr rfl
  intro r hr
  rw [d_ins_safe ((mem_free.mp hw).1.nodup_iff.mpr List.nodup_range) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

private lemma wf_eq (n m : ℕ) : wf n m = (PowerSeries.coeff (m+n)) G := by
  induction n generalizing m with
  | zero => simp [wf,free_zero,depth_empty,E_zero]
  | succ n ih => rw [wf_step,ih,show m+1+n=m+(n+1) by omega]

private lemma count_free (n : ℕ) : ((free n).card:ℚ) = (PowerSeries.coeff n) G := by
  rw [←Nat.zero_add n,←wf_eq, wf]
  simp [E_coeff_zero]

private lemma depth_single (a : ℕ) : depth [a]=1 :=
  le_antisymm (by simpa using (d_spec [a]).1) (short_le_depth (by simp) (by decide))

private lemma free_single : free 1 = {([0] : List ℕ)} := by
  rw [show (1:ℕ)=0+1 by decide,free_step,free_zero]
  simp [extend,allowed,depth_empty,Ins]

private lemma asc_cancel (n : ℕ) (f : ℕ → ℚ) (h0 : f 0=0) (h1 : f 1=0) :
    ∑ w ∈ free n, (if ascending w then f (depth w) else -f (depth w)) = 0 := by
  induction n generalizing f with
  | zero => simp [free_zero,depth_empty,h0]
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      simp [free_single,depth_single,h1]
    have hn' : 1≤n := by omega
    rw [free_sum]
    let g (a : ℕ) := ∑ j ∈ Finset.range (a-1), f (j+2)
    have e : (∑ w ∈ free n, ∑ r ∈ allowed w,
          (if ascending (Ins w r) then f (depth (Ins w r)) else -f (depth (Ins w r)))) =
        ∑ w ∈ free n, (if ascending w then g (depth w) else -g (depth w)) := by
      apply Finset.sum_congr rfl
      intro w hw
      have d := free_nonempty_depth hn' hw
      have hlen : 1≤w.length := by rw [perm_size (mem_free.mp hw).1]; exact hn'
      have nd := (mem_free.mp hw).1.nodup_iff.mpr List.nodup_range
      have esc (r : ℕ) (hr : r≤depth w) := d_ins_safe nd hr
      rw [allowed_two w d]
      simp only [esc 1 d,esc 0 (Nat.zero_le _),next,show (0 : ℕ) ≤ 1 by decide,
        show (1 : ℕ) ≤ 1 by decide,if_true,asc_ins_zero hlen,asc_ins_one,
        Bool.false_eq_true,if_false,neg_add_cancel_right]
      unfold g
      have hsum : (∑ r ∈ Finset.range (depth w-1),
          (if ascending (Ins w (r+2)) then f (depth (Ins w (r+2))) else -f (depth (Ins w (r+2))))) =
          ∑ r ∈ Finset.range (depth w-1), (if ascending w then f (r+2) else -f (r+2)) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [esc _ (by omega),asc_ins_large (by omega),next,if_neg (by omega : ¬r+2≤1)]
      rw [hsum]
      by_cases e : ascending w=true <;> simp [e,Finset.sum_neg_distrib]
    rw [e]
    apply ih g <;> simp [g]

private noncomputable def Aseq (n : ℕ) : ℚ :=
  ∑ w ∈ free n, if ascending w then ((depth w-1:ℕ):ℚ) else 0

private noncomputable def A : PS := PowerSeries.mk Aseq

private lemma A_zero : Aseq 0=0 := by simp [Aseq,free_zero,depth_empty]

private lemma A_count {n : ℕ} (hn : 1≤n) :
    2*Aseq n = ((free (n+1)).card:ℚ) - 2*((free n).card:ℚ) := by
  have e := asc_cancel n (fun u => ((u-1:ℕ):ℚ)) (by norm_num) (by norm_num)
  have s1 : 2*Aseq n = ∑ w ∈ free n, ((depth w-1:ℕ):ℚ) := by
    have h₂ :
        (∑ w ∈ free n, (2*(if ascending w then ((depth w-1:ℕ):ℚ) else 0) -
          (if ascending w then ((depth w-1:ℕ):ℚ) else -((depth w-1:ℕ):ℚ)))) =
        ∑ w ∈ free n, ((depth w-1:ℕ):ℚ) := by
      apply Finset.sum_congr rfl
      intro w _
      split <;> ring
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,e,sub_zero] at h₂
    exact h₂
  have sc (s : Finset (List ℕ)) : (s.card:ℚ) = ∑ _ ∈ s, (1:ℚ) := by simp
  rw [s1,sc (free (n+1)),free_sum,sc (free n),Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have hd := free_nonempty_depth hn hw
  simp [allowed,Nat.cast_sub hd]
  ring

private lemma A_linear : 2*X*A = (1-2*X)*(G-1)-X := by
  have h2 : (2:PS)=PowerSeries.C 2 := by simp only [map_ofNat]
  have e : 2*X*A = PowerSeries.C 2*(X*A) := by rw [h2,mul_assoc]
  have e' : (1-2*X)*(G-1)-X = (G-1)-PowerSeries.C 2*(X*(G-1))-X := by
    rw [←h2]
    ring
  rw [e,e']
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,G]
  | succ n =>
    simp only [PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,map_sub,A,PowerSeries.coeff_mk]
    cases n with
    | zero =>
      rw [A_zero,← count_free,PowerSeries.coeff_one,PowerSeries.coeff_X,←count_free,free_zero,free_single]
      norm_num
    | succ n =>
      simp only [PowerSeries.coeff_one,PowerSeries.coeff_X,
        if_neg (by omega : n+1+1 ≠ 0),if_neg (by omega : n+1 ≠ 0),
        if_neg (by omega : n+1+1 ≠ 1),sub_zero]
      rw [←count_free,←count_free,A_count (by omega : 1≤n+1)]

private lemma x_ne : (X : PS) ≠ 0 := by
  intro h
  have e := congrArg (PowerSeries.coeff 1) h
  simp [PowerSeries.coeff_X] at e

private lemma A_closed : A = X*(R-1)*H := by
  have two : (2:PS)≠0 := by
    intro e
    have hc := congrArg (constantCoeff : PS →+* ℚ) e
    norm_num [map_ofNat] at hc
  have hs : 2*X*A = 2*X*(X*(R-1)*H) := by
    rw [A_linear,G]
    linear_combination X*H_inv
  exact mul_left_cancel₀ (mul_ne_zero two x_ne) hs

private noncomputable def weighted (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ w ∈ free n, (gap w:ℚ)*f (depth w)

private lemma weighted_zero (f : ℕ → ℚ) : weighted 0 f=0 := by
  simp [weighted,free_zero,gap_empty]

private lemma weighted_step (n : ℕ) (f : ℕ → ℚ) :
    weighted (n+1) f = 2*weighted n (fun d => f (d+1)) + Aseq n * f 2 := by
  by_cases hn : n=0
  · subst n
    have hg : gap [0]=0 := by
      have := (e_spec [0]).1
      rw [gap,depth_single]
      simp only [List.length_cons,List.length_nil,Nat.zero_add] at this
      omega
    rw [weighted_zero,A_zero]
    simp [weighted,free_single,hg]
  · have h : 1≤n := by omega
    unfold weighted Aseq
    rw [free_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    have hd := free_nonempty_depth h hw
    have nd := (mem_free.mp hw).1.nodup_iff.mpr List.nodup_range
    have esc (r : ℕ) (hr : r≤depth w) := d_ins_safe nd hr
    have gsc (r : ℕ) (hr : r≤depth w) := gap_ins_safe nd hr
    rw [allowed_two w hd]
    simp only [esc 1 hd,esc 0 (Nat.zero_le _),gsc 1 hd,gsc 0 (Nat.zero_le _),next,
      show (0 : ℕ) ≤ 1 by decide,show (1 : ℕ) ≤ 1 by decide,if_true]
    have e : (∑ r ∈ Finset.range (depth w-1), (gap (Ins w (r+2)):ℚ)*f (depth (Ins w (r+2)))) =
        (if ascending w then ((depth w-1:ℕ):ℚ) else 0)*f 2 := by
      by_cases w2 : 2≤depth w
      · obtain ⟨d,eq⟩ : ∃ d, depth w-1=d+1 := ⟨depth w-2,by omega⟩
        rw [eq,Finset.sum_range_succ']
        have z :
            (∑ r ∈ Finset.range d, (gap (Ins w (r+1+2)):ℚ)*f (depth (Ins w (r+1+2)))) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          have h' := Finset.mem_range.mp hr
          rw [gsc _ (by omega),if_neg (by omega : ¬r+1+2≤1),
            if_neg (by omega : ¬(r+1+2=2 ∧ ascending w=true))]
          simp
        rw [z,zero_add,show (0:ℕ)+2=2 by decide,gsc 2 w2,esc 2 w2]
        simp only [next,show ¬(2:ℕ)≤1 by decide,if_false,eq_self,true_and]
        split <;> simp [eq]
      · have e : depth w-1=0 := by omega
        simp [e]
    rw [e]
    ring

private noncomputable def J (n : ℕ) : PS :=
  ∑ w ∈ free n, PowerSeries.C (gap w:ℚ) * E (depth w)

private lemma J_coeff (n m : ℕ) :
    (PowerSeries.coeff m) (J n) = weighted n (fun d => (PowerSeries.coeff m) (E d)) := by
  simp only [J,weighted,map_sum,PowerSeries.coeff_C_mul]

private lemma J_zero : J 0=0 := by
  simp [J,free_zero,gap_empty]

private lemma J_step (n : ℕ) :
    J (n+1) = (2*R)*J n + PowerSeries.C (Aseq n)*E 2 := by
  have h2 : (2:PS)=PowerSeries.C 2 := by simp only [map_ofNat]
  rw [h2,mul_assoc]
  have mulJ : R * J n = ∑ w ∈ free n, PowerSeries.C (gap w:ℚ)*E (depth w+1) := by
    unfold J
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [E_succ]
    ring
  rw [mulJ]
  apply PowerSeries.ext
  intro m
  simp only [J_coeff,map_add,PowerSeries.coeff_C_mul,map_sum]
  exact weighted_step n _

private noncomputable def diagonal (f : ℕ → PS) : PS :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n+1), (PowerSeries.coeff (n-j)) (f j)

private lemma diagonal_coeff (f : ℕ → PS) (n : ℕ) :
    (PowerSeries.coeff n) (diagonal f) =
      ∑ j ∈ Finset.range (n+1), (PowerSeries.coeff (n-j)) (f j) := by simp [diagonal]

private lemma diagonal_trunc (f : ℕ → PS) {n N : ℕ} (h : n<N) :
    (PowerSeries.coeff n) (diagonal f) =
      (PowerSeries.coeff n) (∑ j ∈ Finset.range N, X^j * f j) := by
  simp only [diagonal_coeff,map_sum,PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt h))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  · intro j _ hj
    exact if_neg (fun e => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le e)))

private lemma diagonal_mul (f : ℕ → PS) (b : PS) :
    diagonal (fun n => b*f n) = b * diagonal f := by
  apply PowerSeries.ext
  intro n
  rw [diagonal_trunc _ (Nat.lt_succ_self n)]
  have e : (∑ j ∈ Finset.range (n+1), X^j*(b*f j)) =
      b * (∑ j ∈ Finset.range (n+1), X^j*f j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [←diagonal_trunc f (by omega : p.2<n+1)]

private lemma diagonal_shift (f : ℕ → PS) :
    diagonal f = f 0+X*diagonal (fun n => f (n+1)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [diagonal_coeff]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [diagonal_coeff,map_add,PowerSeries.coeff_succ_X_mul]
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,add_comm]

private lemma diagonal_add (f g : ℕ → PS) :
    diagonal (fun n => f n+g n) = diagonal f+diagonal g := by
  apply PowerSeries.ext
  intro n
  simp only [diagonal_coeff,map_add,Finset.sum_add_distrib]

private lemma diagonal_scalar (f : ℕ → ℚ) (b : PS) :
    diagonal (fun n => PowerSeries.C (f n)*b) = (PowerSeries.mk f)*b := by
  apply PowerSeries.ext
  intro n
  simp only [diagonal_coeff,PowerSeries.coeff_C_mul]
  conv_rhs =>
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

private noncomputable def wo (n m : ℕ) : ℚ :=
  ∑ w ∈ once n, (PowerSeries.coeff m) (E (depth w))

private lemma wo_step (n m : ℕ) : wo (n+1) m = wo n (m+1) + (PowerSeries.coeff m) (J n) := by
  unfold wo
  rw [once_sum,J_coeff,weighted]
  congr 1
  · apply Finset.sum_congr rfl
    intro w hw
    rw [E_coeff_step]
    apply Finset.sum_congr rfl
    intro r hr
    rw [d_ins_safe ((mem_once.mp hw).1.nodup_iff.mpr List.nodup_range) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  · apply Finset.sum_congr rfl
    intro w _
    trans ∑ _ ∈ birth w, (PowerSeries.coeff m) (E (depth w))
    · apply Finset.sum_congr rfl
      intro r hr
      rw [d_ins_birth (Finset.mem_Ioc.mp hr).1 (birth_le hr)]
    · simp [birth,gap,Finset.sum_const,nsmul_eq_mul]

private lemma wo_prefix (n m : ℕ) :
    wo n m = ∑ j ∈ Finset.range n, (PowerSeries.coeff (m+n-(j+1))) (J j) := by
  induction n generalizing m with
  | zero => simp [wo,once_zero]
  | succ n ih =>
    rw [wo_step,ih,Finset.sum_range_succ]
    simp only [show m+(n+1)=m+1+n by omega,show m+1+n-(n+1)=m by omega]

private noncomputable def F : PS := PowerSeries.mk fun n => (a n:ℚ)

private lemma F_eq : F = X*diagonal J := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [F,seq_count,once_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [F,PowerSeries.coeff_mk,PowerSeries.coeff_succ_X_mul,diagonal_coeff,seq_count]
    have hc : ((once (n+1)).card:ℚ)=wo (n+1) 0 := by simp [wo,E_coeff_zero]
    rw [hc,wo_prefix]
    simp only [Nat.zero_add,Nat.succ_sub_succ_eq_sub]

private lemma J_diagonal : diagonal J = X*A*E 2*H := by
  have step : diagonal J = X*((2*R)*diagonal J + A*E 2) := by
    conv_lhs => rw [diagonal_shift J,J_zero,zero_add]
    congr 1
    have e : (fun n => J (n+1)) =
        (fun n => (2*R)*J n + PowerSeries.C (Aseq n)*E 2) := funext J_step
    rw [e,diagonal_add,diagonal_mul,diagonal_scalar,A]
  have hs : (1-2*X*R)*diagonal J = X*A*E 2 := by linear_combination step
  calc
    diagonal J = H*((1-2*X*R)*diagonal J) := by rw [←mul_assoc,H_inv,one_mul]
    _ = X*A*E 2*H := by rw [hs]; ring

private lemma F_closed : F = X^3 * R*(R-1)*H^3 := by
  rw [F_eq,J_diagonal,A_closed,E_succ 1,E_one]
  ring

private noncomputable def rad : PS := 1-6*X+X^2
private noncomputable def sqr : PS := 1+X-4*X*R
private noncomputable def polyP : PS := 1-10*X+29*X^2-24*X^3+4*X^4
private noncomputable def polyQ : PS := -1+7*X-12*X^2+4*X^3

private lemma sqr_sq : sqr^2=rad := by
  unfold sqr rad
  linear_combination -8*X*r_eq

private lemma sqr_const : constantCoeff sqr=1 := by simp [sqr]

private lemma formula :
    8*X^2*F = polyP+polyQ*sqr := by
  rw [F_closed]
  unfold H polyP polyQ sqr
  linear_combination
    (-32*R^3*X^4+R^2*(64*X^4-16*X^3)+R*(-40*X^4+40*X^3-8*X^2) +
      8*X^4-32*X^3+24*X^2-4*X)*r_eq

private lemma gf_final (s : PS) (hs : s^2=rad) (h0 : constantCoeff s=1) :
    8*X^2*(PowerSeries.mk fun n => if n=0 then 0 else (a n:ℚ)) =
      (1-10*X+29*X^2-24*X^3+4*X^4)-(1-7*X+12*X^2-4*X^3)*s := by
  have nz : s+sqr≠0 := by
    intro h
    have e := congrArg (constantCoeff : PS →+* ℚ) h
    norm_num [h0,sqr_const] at e
  have hp : (s+sqr)*(s-sqr)=0 := by linear_combination hs-sqr_sq
  have he : s=sqr := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left nz)
  have hf : (PowerSeries.mk fun n => if n=0 then 0 else (a n:ℚ)) = F := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [F,seq_count,once_zero]
    | succ n => simp [F]
  rw [hf,formula,he]
  unfold polyP polyQ
  ring

private noncomputable def theta (f : PS) : PS := X * PowerSeries.derivative ℚ f

private lemma theta_add (f g : PS) : theta (f+g) = theta f+theta g := by
  simp [theta,mul_add]

private lemma theta_sub (f g : PS) : theta (f-g) = theta f-theta g := by
  simp [theta,mul_sub]

private lemma theta_neg (f : PS) : theta (-f) = -theta f := by
  simp [theta]

private lemma theta_mul (f g : PS) : theta (f*g) = theta f*g+f*theta g := by
  unfold theta
  simp only [Derivation.leibniz,smul_eq_mul]
  ring

private lemma theta_X : theta X=X := by simp [theta]

private lemma theta_C (c : ℚ) : theta (PowerSeries.C c)=0 := by simp [theta]

private lemma theta_zero : theta (0:PS)=0 := by simp [theta]

private lemma theta_one : theta (1:PS)=0 := by simpa using theta_C 1

private lemma theta_ofNat (n : ℕ) [n.AtLeastTwo] : theta (OfNat.ofNat n : PS)=0 := by
  rw [←map_ofNat (PowerSeries.C : ℚ →+* PS) n,theta_C]

private lemma theta_pow (n : ℕ) :
    theta (X^n) = (n:PS)*X^n := by
  induction n with
  | zero => simp [theta_one]
  | succ n ih =>
    rw [pow_succ,theta_mul,ih,theta_X,Nat.cast_succ]
    ring

private lemma theta_coeff (n : ℕ) (f : PS) :
    (PowerSeries.coeff n) (theta f) = (n:ℚ)*(PowerSeries.coeff n) f := by
  cases n with
  | zero => simp [theta,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [theta,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_succ]
    ring

private noncomputable def m : PS := X^2-3*X
private noncomputable def k : PS := 2*X^2-3*X
private noncomputable def l : PS := 4*X^2-3*X

private lemma theta_rad : theta rad = 2*m := by
  unfold rad m
  simp only [theta_add,theta_sub,theta_one,theta_mul,theta_X,theta_ofNat 6,theta_pow,Nat.cast_ofNat]
  ring

private lemma theta_m : theta (m) = k := by
  unfold m k
  simp only [theta_sub,theta_mul,theta_X,theta_ofNat 3,theta_pow,Nat.cast_ofNat]
  ring

private lemma theta_k : theta (k) = l := by
  unfold k l
  simp only [theta_sub,theta_mul,theta_X,theta_ofNat 2,theta_ofNat 3,theta_pow,Nat.cast_ofNat]
  ring

private lemma two_ne : (2:PS)≠0 := by
  intro h
  have e := congrArg (constantCoeff : PS →+* ℚ) h
  norm_num [map_ofNat] at e

private lemma sqr_d1 : rad*theta sqr = (m)*sqr := by
  have e := congrArg theta sqr_sq
  rw [pow_two,theta_mul,theta_rad] at e
  have e' : sqr*theta sqr=m := by
    apply mul_left_cancel₀ two_ne
    linear_combination e
  rw [←sqr_sq]
  linear_combination sqr*e'

private lemma sqr_d2 : rad*theta (theta sqr) = -m*theta sqr+(k)*sqr := by
  have e := congrArg theta sqr_d1
  simp only [theta_mul,theta_rad,theta_m] at e
  linear_combination e

private lemma sqr_d3 : rad*theta (theta (theta sqr)) =
    -3*m*theta (theta sqr)+(l)*sqr := by
  have e := congrArg theta sqr_d2
  simp only [theta_add,theta_mul,theta_neg,theta_rad,theta_m,theta_k] at e
  linear_combination e

private noncomputable def op1 (f : PS) : PS :=
  let u := X^1*f
  let v := X^2*f
  let w := X^3*f
  PowerSeries.C 3*theta (theta f)-PowerSeries.C 18*theta f -
  PowerSeries.C 17*theta (theta u)+PowerSeries.C 126*theta u-PowerSeries.C 259*u -
  PowerSeries.C 3*theta (theta v)+PowerSeries.C 36*theta v-PowerSeries.C 114*v +
  theta (theta w)-PowerSeries.C 12*theta w+PowerSeries.C 35*w

private noncomputable def op2 (f : PS) : PS :=
  let u := X^1*f
  let v := X^2*f
  PowerSeries.C 14*theta (theta (theta f))-PowerSeries.C 149*theta (theta f)+PowerSeries.C 390*theta f -
  PowerSeries.C 84*theta (theta (theta u))+PowerSeries.C 1020*theta (theta u)-
  PowerSeries.C 4182*theta u+PowerSeries.C 5796*u +
  PowerSeries.C 14*theta (theta (theta v))-PowerSeries.C 191*theta (theta v)+PowerSeries.C 846*theta v-
  PowerSeries.C 1224*v

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private lemma op1_formula : op1 (polyP+polyQ*sqr)=0 := by
  unfold op1 polyP polyQ
  simp only [theta_add,theta_sub,theta_mul,theta_neg,theta_one,theta_ofNat 2,theta_ofNat 3,
    theta_ofNat 4,theta_ofNat 7,theta_ofNat 10,theta_ofNat 12,theta_ofNat 24,theta_ofNat 29,
    theta_zero,theta_X,theta_pow,Nat.cast_one,Nat.cast_ofNat,map_ofNat]
  have h1 := sqr_d1
  have h2 := sqr_d2
  unfold rad m at h1
  unfold rad m k at h2
  linear_combination
    (-4*X^4+36*X^3+37*X^2-77*X+18)*h1 +
      (X+3)*(2*X-1)*(2*X^2-5*X+1)*h2

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
private lemma op2_formula : op2 (polyP+polyQ*sqr)=0 := by
  unfold op2 polyP polyQ
  simp only [theta_add,theta_sub,theta_mul,theta_neg,theta_one,theta_ofNat 2,theta_ofNat 3,
    theta_ofNat 4,theta_ofNat 7,theta_ofNat 10,theta_ofNat 12,theta_ofNat 24,theta_ofNat 29,
    theta_zero,theta_X,theta_pow,Nat.cast_one,Nat.cast_ofNat,map_ofNat]
  have h1 := sqr_d1
  have h2 := sqr_d2
  have h3 := sqr_d3
  unfold rad m at h1
  unfold rad m k at h2
  unfold rad m l at h3
  linear_combination
    (36*X^3-936*X^2+1439*X-390)*h1 +
      (-92*X^3+780*X^2-749*X+149)*h2 +
      14*(2*X-1)*(2*X^2-5*X+1)*h3

private lemma coeff_F_scaled {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.coeff m) (8 * X^2 * F) = 8*(a (m-2):ℚ) := by
  have h8 : (8:PS)=PowerSeries.C 8 := by simp only [map_ofNat]
  rw [h8,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos hm,F,PowerSeries.coeff_mk]

private lemma rec1 (n : ℕ) (hn : 4≤n) :
    3*((n:ℤ)+2)*((n:ℤ)-4)*a n - (17*(n:ℤ)^2-58*n+75)*a (n-1) -
      3*((n:ℤ)^2-8*n+18)*a (n-2) + ((n:ℤ)-3)*((n:ℤ)-5)*a (n-3) = 0 := by
  have h : op1 (8*X^2*F)=0 := by rw [formula,op1_formula]
  have he := congrArg (PowerSeries.coeff (n+2)) h
  simp (disch := omega) only [op1,map_add,map_sub,map_zero,theta_coeff,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',
    if_pos (show 1≤n+2 by omega),if_pos (show 2≤n+2 by omega),if_pos (show 3≤n+2 by omega),
    coeff_F_scaled, show n+2-2=n by omega,show n+2-1-2=n-1 by omega,
    show n+2-3-2=n-3 by omega,Nat.cast_add,Nat.cast_ofNat] at he
  have q :
      3*((n:ℚ)+2)*((n:ℚ)-4)*(a n:ℚ) - (17*(n:ℚ)^2-58*n+75)*(a (n-1):ℚ) -
        3*((n:ℚ)^2-8*n+18)*(a (n-2):ℚ) + ((n:ℚ)-3)*((n:ℚ)-5)*(a (n-3):ℚ) = 0 := by
    linear_combination (1/8:ℚ)*he
  exact_mod_cast q

private lemma rec2 (n : ℕ) (hn : 3≤n) :
    ((n:ℤ)-4)*((n:ℤ)+2)*(14*(n:ℤ)-37)*a n =
      6*(14*(n:ℤ)^3-86*(n:ℤ)^2+185*n-140)*a (n-1) -
        ((n:ℤ)-4)*((n:ℤ)-2)*(14*(n:ℤ)-23)*a (n-2) := by
  have h : op2 (8*X^2*F)=0 := by rw [formula,op2_formula]
  have he := congrArg (PowerSeries.coeff (n+2)) h
  simp (disch := omega) only [op2,map_add,map_sub,map_zero,theta_coeff,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',if_pos (show 1≤n+2 by omega),if_pos (show 2≤n+2 by omega),
    coeff_F_scaled,show n+2-2=n by omega,show n+2-1-2=n-1 by omega,
    Nat.cast_add,Nat.cast_ofNat] at he
  have q : ((n:ℚ)-4)*((n:ℚ)+2)*(14*(n:ℚ)-37)*(a n:ℚ) =
      6*(14*(n:ℚ)^3-86*(n:ℚ)^2+185*n-140)*(a (n-1):ℚ) -
        ((n:ℚ)-4)*((n:ℚ)-2)*(14*(n:ℚ)-23)*(a (n-2):ℚ) := by
    linear_combination (1/8:ℚ)*he
  exact_mod_cast q

end OMA.Unique1243

open OMA.Unique1243 in
theorem OMA.rootMain : type_of% @OMA.S_oeis_a224292.main :=
  ⟨rec1,rec2,gf_final⟩

-- The step oeis-a224292.R1.H2 is a component of the statement proved above. The proof above is the merged
-- proofs/oeis-a224292.lean from lefttosolve2/open-math-agents main, reused verbatim (credit to its authors);
-- only its final theorem is renamed to OMA.rootMain.
theorem OMA.solution : OMA.R_oeis_a224292_R1.H2 := OMA.rootMain.2.1
