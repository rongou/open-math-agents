import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R2

/-! Packing disjoint pairs of blocks through two pivots in a finite incidence system. -/

open scoped Classical
open Finset

private lemma packSupports {P : Type} (C : Finset P) (S : P → Finset P)
    (hs : ∀ p ∈ C, (S p).card ≤ 8)
    (hf : ∀ z, (C.filter (fun p => z ∈ S p)).card ≤ 8)
    (hn : ∀ p ∈ C, p ∈ S p) :
    ∃ W ⊆ C, C.card ≤ 64 * W.card ∧
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (S p) (S q) := by
  classical
  let ok (W : Finset P) := ∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (S p) (S q)
  let F := C.powerset.filter ok
  have he : ∅ ∈ F := by simp [F, ok]
  obtain ⟨W,hw,hm⟩ := exists_max_image F Finset.card ⟨_,he⟩
  obtain ⟨hwC,hdis⟩ := mem_filter.mp hw
  have sub := mem_powerset.mp hwC
  refine ⟨W,sub,?_,hdis⟩
  let B := W.biUnion S
  have cover : C ⊆ B.biUnion (fun z => C.filter (fun p => z ∈ S p)) := by
    intro p hp
    by_contra h
    have sep (q) (hq : q ∈ W) : Disjoint (S p) (S q) := by
      apply Finset.disjoint_left.mpr
      intro z hzp hzq
      exact h (mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨q,hq,hzq⟩,mem_filter.mpr ⟨hp,hzp⟩⟩)
    have hpW : p ∉ W := fun hh => Finset.disjoint_left.mp (sep p hh) (hn p hp) (hn p hp)
    have hi : insert p W ∈ F := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hp sub),?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
      · exact (hab (ea.trans eb.symm)).elim
      · exact ea ▸ sep _ hb
      · exact eb ▸ (sep _ ha).symm
      · exact hdis _ ha _ hb hab
    simpa [card_insert_of_notMem hpW] using hm _ hi
  have b := card_biUnion_le_card_mul W S 8 (fun p hp => hs p (sub hp))
  have c := card_biUnion_le_card_mul B (fun z => C.filter (fun p => z ∈ S p)) 8 (fun z _ => hf z)
  change B.card ≤ _ at b
  have := card_le_card cover
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2.H1 := by
  classical
  intro d hd
  refine ⟨128*d*d + 8*d,8*d,?_⟩
  intro P D j r V A n hn hv hV h4 hj hdeg
  let arm (x p : P) := p ≠ x ∧ j x p ∈ A ∧ r x (j x p) ∧ r p (j x p)
  have other (p) (L) (hl : L ∈ A) : ∃ q ∈ V, q ≠ p ∧ r q L := by
    by_contra! h
    have sub : V.filter (fun q => r q L) ⊆ {p} := by
      intro q hq
      obtain ⟨hq,hr⟩ := mem_filter.mp hq
      by_contra hh
      exact h q hq (by simpa using hh) hr
    have := card_le_card sub
    simp [h4 L hl] at this
  obtain ⟨x,hx⟩ := hv
  let U := V.filter (arm x)
  have hu : n ≤ d*U.card := by
    apply (hdeg x hx).trans
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_image_le (f := fun p => j x p) (s := U))
    apply card_le_card
    intro L hl
    obtain ⟨ha,hr⟩ := mem_filter.mp hl
    obtain ⟨p,hp,hpx,hpL⟩ := other x L ha
    have he := hj x hx p hp hpx.symm L ha hr hpL
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hpx,he ▸ ha,he ▸ hr,he ▸ hpL⟩,he⟩
  let edge (p y : P) := arm y p ∧ j x p ≠ j y p
  let C (y : P) := U.filter (fun p => edge p y)
  have row (p) (hp : p ∈ U) : n ≤ (2*d)*(V.filter (edge p)).card := by
    have hpV := (mem_filter.mp hp).1
    let T := V.filter (edge p)
    have sub : A.filter (r p) ⊆ insert (j x p) (T.image (fun y => j y p)) := by
      intro L hl
      obtain ⟨ha,hr⟩ := mem_filter.mp hl
      by_cases he : j x p = L
      · simp [he]
      obtain ⟨y,hy,hyp,hyL⟩ := other p L ha
      have eq := hj y hy p hpV hyp L ha hyL hr
      apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨y,mem_filter.mpr ⟨hy,?_,?_⟩,eq⟩
      · exact ⟨hyp.symm,eq ▸ ha,eq ▸ hyL,eq ▸ hr⟩
      · simpa [eq] using he
    have hb := (card_le_card sub).trans (card_insert_le ..)
    have hi : (T.image (fun y => j y p)).card ≤ T.card := card_image_le
    have hb' : (A.filter (r p)).card ≤ T.card+1 := by omega
    have hc := (hdeg p hpV).trans (Nat.mul_le_mul_left d hb')
    change n ≤ 2*d*T.card
    rw [Nat.mul_add, Nat.mul_one] at hc
    nlinarith only [hc,hn]
  obtain ⟨y,hy,hmax⟩ := exists_max_image V (fun y => (C y).card) ⟨x,hx⟩
  have count : ∑ p ∈ U, (V.filter (edge p)).card = ∑ z ∈ V, (C z).card := by
    simp_rw [C, card_filter]
    exact sum_comm
  have lo := sum_le_sum row
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, count] at lo
  have hi := sum_le_sum hmax
  simp only [sum_const, nsmul_eq_mul] at hi
  have big : n ≤ 2*d*d*(C y).card := by
    have calc1 := Nat.mul_le_mul_right n hu
    have calc2 := Nat.mul_le_mul_left d lo
    have calc3 := Nat.mul_le_mul_left (d*(2*d)) (hi.trans (Nat.mul_le_mul_right _ hV))
    apply Nat.le_of_mul_le_mul_right (c := n)
    · nlinarith only [calc1,calc2,calc3]
    · omega
  have good (p) (hp : p ∈ C y) := (mem_filter.mp hp)
  have ax (p) (hp : p ∈ C y) : arm x p := (mem_filter.mp (good p hp).1).2
  have ay (p) (hp : p ∈ C y) : arm y p := (good p hp).2.1
  have pv (p) (hp : p ∈ C y) : p ∈ V := (mem_filter.mp (good p hp).1).1
  let S (p : P) := V.filter (fun z => z ≠ x ∧ z ≠ y ∧ (r z (j x p) ∨ r z (j y p)))
  have bound (a b : D) (ha : a ∈ A) (hb : b ∈ A) :
      ((V.filter (fun z => r z a)) ∪ (V.filter (fun z => r z b))).card ≤ 8 := by
    have := card_union_le (V.filter (fun z => r z a)) (V.filter (fun z => r z b))
    simpa [h4 a ha,h4 b hb] using this
  have hs (p) (hp : p ∈ C y) : (S p).card ≤ 8 := by
    apply le_trans _ (bound _ _ (ax p hp).2.1 (ay p hp).2.1)
    apply card_le_card
    intro z hz
    obtain ⟨hz,_,_,hr⟩ := mem_filter.mp hz
    simpa [hz] using hr
  have hf (z) : ((C y).filter (fun p => z ∈ S p)).card ≤ 8 := by
    let lineSet (a : P) := V.filter (fun p => r p (j a z) ∧ j a z ∈ A)
    have small (a) : (lineSet a).card ≤ 4 := by
      by_cases ha : j a z ∈ A <;> simp [lineSet,ha,h4] 
    have sub : (C y).filter (fun p => z ∈ S p) ⊆ lineSet x ∪ lineSet y := by
      intro p hp
      obtain ⟨hp,hz⟩ := mem_filter.mp hp
      obtain ⟨hzV,hzx,hzy,hr⟩ := mem_filter.mp hz
      have side (a) (ha : a ∈ V) (hne : z ≠ a) (hap : arm a p) (hr : r z (j a p)) :
          p ∈ lineSet a := by
        have eq := hj a ha z hzV hne.symm _ hap.2.1 hap.2.2.1 hr
        exact mem_filter.mpr ⟨pv p hp,eq ▸ hap.2.2.2,eq ▸ hap.2.1⟩
      exact mem_union.mpr (hr.imp (side x hx hzx (ax p hp)) (side y hy hzy (ay p hp)))
    have := (card_le_card sub).trans (card_union_le ..)
    have := small x
    have := small y
    omega
  obtain ⟨W,hw,hbig,hsep⟩ := packSupports (C y) S hs hf (fun p hp =>
    mem_filter.mpr ⟨pv p hp,(ax p hp).1,(ay p hp).1,Or.inl (ax p hp).2.2.2⟩)
  have hxy : x ≠ y := by
    intro he
    have hc : (C y).card ≠ 0 := by intro h; rw [h] at big; simp at big; omega
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    exact (good p hp).2.2 (he ▸ rfl)
  let m := n / (4*d)
  obtain ⟨T,ht,htc⟩ := Finset.exists_subset_card_eq (s := W) (min_le_left W.card m)
  have hthin := Nat.div_mul_le_self n (4*d)
  have hrem := Nat.mod_lt n (show 0 < 4*d by omega)
  have hdiv := Nat.mod_add_div n (4*d)
  refine ⟨x,hx,y,hy,hxy,T,fun p hp => pv p (hw (ht hp)),?_,?_,?_,?_⟩
  · rw [htc]
    rcases le_total W.card m with h|h
    · rw [min_eq_left h]
      have := big.trans (Nat.mul_le_mul_left (2*d*d) hbig)
      nlinarith only [this,Nat.zero_le (8*d*W.card)]
    · rw [min_eq_right h]
      change n ≤ _ * (n / (4*d))
      have hm : 1 ≤ n / (4*d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      nlinarith only [hrem,hdiv,Nat.mul_le_mul_left (4*d) hm,
        Nat.zero_le (128*d*d*(n/(4*d)))]
  · rw [htc]
    exact (Nat.mul_le_mul_left _ (min_le_right ..)).trans (by simpa [m,mul_comm] using hthin)
  · intro p hp
    have hh := hw (ht hp)
    obtain ⟨a,b,c,e⟩ := ax p hh
    obtain ⟨f,g,i,k⟩ := ay p hh
    exact ⟨a,f,(good p hh).2.2,b,g,c,e,i,k⟩
  · intro p hp q hq hpq z hz hzx hzy hr
    have hh := Finset.disjoint_left.mp (hsep p (ht hp) q (ht hq) hpq)
      (show z ∈ S p from mem_filter.mpr ⟨hz,hzx,hzy,hr⟩)
    simpa [S,hz,hzx,hzy,not_or] using hh
