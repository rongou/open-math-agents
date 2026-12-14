import OMAStatements.S_oeis_a194701
import Mathlib.Data.Nat.Choose.Lucas

namespace OMA.Tooth
open S_oeis_a194701
abbrev sg := S_oeis_a194701.segment

def E (p : Point) : Prop := p.1%2=0 ∧ p.2%2=0
def Near (p q : Point) : Prop := -4 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 4 ∧ -4 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 4
def Span (p q : Point) : Prop := -2 ≤ q.1-p.1 ∧ q.1-p.1 ≤ 2 ∧ -2 ≤ q.2-p.2 ∧ q.2-p.2 ≤ 2
def Legal (l : ℤ) (v : Point) : Prop :=
  -1 ≤ v.1 ∧ v.1 ≤ 1 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 ∧ v ≠ (0,0) ∧
    (l = 2 ∨ l = 1 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0)
instance (l : ℤ) (v : Point) : Decidable (Legal l v) := by unfold Legal; infer_instance

def Opp (p v : Point) : Segment := sg (p+(2*v.1,0)) (p+(0,2*v.2))
def Full (p v : Point) : Segment := sg p (extend p v 2)
def Half (p v : Point) : Segment := sg p (extend p v 1)
def GeoSpec (p q v w : Point) (l m : ℤ) : Prop :=
  let b := extend p v l
  let d := extend q w m
  (crosses (sg p b) (sg q d) = true ↔ l = 2 ∧ m = 2 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ sg q d = Opp p v) ∧
  (crosses (sg p b) (sg q d) = true → (q.1-p.1+ (q.2-p.2)) % 4 ≠ 0) ∧
  inInterior p (sg q d) = false ∧
  (inInterior b (sg q d) = true ↔ l = 1 ∧ m = 2 ∧ b+b=q+d) ∧
  (inInterior b (sg q d) = true → sg q d = Opp p v ∨ sg q d = Full p v)
instance (p q v w : Point) (l m : ℤ) : Decidable (GeoSpec p q v w l m) := by unfold GeoSpec; infer_instance

def off (i : Fin 5) : ℤ := 2*((i.val:ℤ)-2)
def dir (i : Fin 3) : ℤ := (i.val:ℤ)-1
def len (i : Fin 2) : ℤ := (i.val:ℤ)+1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma finite_geom : ∀ (i j : Fin 5) (a b c d : Fin 3) (l m : Fin 2),
    Legal (len l) (dir a, dir b) → Legal (len m) (dir c, dir d) →
    GeoSpec (0,0) (off i, off j) (dir a,dir b) (dir c,dir d) (len l) (len m) := by decide

lemma cross_coord (a b c d : Point) (u v w z : ℤ)
    (hi : turn a b d * w - turn a b c * z = turn c d a * v - turn c d b * u)
    (he : turn a b d - turn a b c = turn c d a - turn c d b)
    (h₁ : turn a b c * turn a b d < 0)
    (h₂ : turn c d a * turn c d b < 0) : ¬ (u < w ∧ u < z ∧ v < w ∧ v < z) := by
  intro h
  have aux (A B C D : ℤ) (hA : A < 0) (hB : 0 < B) (hC : 0 < C) (hD : D < 0)
      (he : B-A = C-D) (hi : B*w-A*z=C*v-D*u) : False := by
    let m := max u v
    have hu : u ≤ m := le_max_left ..
    have hv : v ≤ m := le_max_right ..
    have hw : m < w := max_lt h.1 h.2.2.1
    have hz : m < z := max_lt h.2.1 h.2.2.2
    have h₃ := mul_pos hB (sub_pos.mpr hw)
    have h₄ := mul_pos_of_neg_of_neg hA (sub_neg.mpr hz)
    have h₅ := mul_nonneg hC.le (sub_nonneg.mpr hv)
    have h₆ := mul_nonneg_of_nonpos_of_nonpos hD.le (sub_nonpos.mpr hu)
    have hm := congrArg (fun x : ℤ => x*m) he
    nlinarith only [h₃,h₄,h₅,h₆,hm,hi]
  rcases mul_neg_iff.mp h₁ with h₁ | h₁ <;> rcases mul_neg_iff.mp h₂ with h₂ | h₂
  · omega
  · exact aux (-turn a b c) (-turn a b d) (-turn c d a) (-turn c d b) (by omega) (by omega) (by omega) (by omega) (by omega) (by linarith only [hi])
  · exact aux _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2 he hi
  · omega

lemma cross_bound {a b c d : Point} (h : crosses (a,b) (c,d) = true)
    (hab : Span a b) (hcd : Span c d) : Near a c := by
  have signs : turn a b c * turn a b d < 0 ∧ turn c d a * turn c d b < 0 := by simpa [crosses] using h
  have he : turn a b d - turn a b c = turn c d a - turn c d b := by unfold turn; ring
  have hx : turn a b d * c.1 - turn a b c * d.1 = turn c d a * b.1 - turn c d b * a.1 := by unfold turn; ring
  have hy : turn a b d * c.2 - turn a b c * d.2 = turn c d a * b.2 - turn c d b * a.2 := by unfold turn; ring
  have hx' : turn a b d * (-c.1) - turn a b c * (-d.1) = turn c d a * (-b.1) - turn c d b * (-a.1) := by unfold turn; ring
  have hy' : turn a b d * (-c.2) - turn a b c * (-d.2) = turn c d a * (-b.2) - turn c d b * (-a.2) := by unfold turn; ring
  have h₁ := cross_coord a b c d _ _ _ _ hx he signs.1 signs.2
  have h₂ := cross_coord a b c d _ _ _ _ hy he signs.1 signs.2
  have h₃ := cross_coord a b c d _ _ _ _ hx' he signs.1 signs.2
  have h₄ := cross_coord a b c d _ _ _ _ hy' he signs.1 signs.2
  unfold Near Span at *
  omega

lemma turns_swap (a b p : Point) : turn b a p = -turn a b p := by unfold turn; ring
lemma crosses_comm (e f : Segment) : crosses e f = crosses f e := by simp [crosses, and_comm]
lemma crosses_swap (a b : Point) (f : Segment) : crosses (b,a) f = crosses (a,b) f := by
  simp [crosses,turns_swap a b, mul_comm (turn f.1 f.2 b)]
lemma cross_seg (a b c d : Point) : crosses (sg a b) (sg c d) = crosses (a,b) (c,d) := by
  have hh (e : Segment) : crosses e (d,c) = crosses e (c,d) := by
    rw [crosses_comm e (d,c),crosses_swap,crosses_comm (c,d) e]
  unfold sg S_oeis_a194701.segment
  split <;> split <;> simp only [hh,crosses_swap]

def Shift (r : Point) (s : Segment) : Segment := (r+s.1,r+s.2)
lemma sg_shift (r a b : Point) : sg (r+a) (r+b) = Shift r (sg a b) := by
  unfold sg S_oeis_a194701.segment
  simp only [Prod.fst_add, Prod.snd_add, add_lt_add_iff_left, add_le_add_iff_left, add_right_inj]
  split <;> rfl
lemma turn_shift (r a b p : Point) : turn (r+a) (r+b) (r+p) = turn a b p := by simp [turn]
lemma cross_shift (r : Point) (s t : Segment) : crosses (Shift r s) (Shift r t) = crosses s t := by simp [crosses,Shift,turn_shift]
lemma interior_shift (r p : Point) (s : Segment) : inInterior (r+p) (Shift r s) = inInterior p s := by
  obtain ⟨a,b⟩ := s
  simp [inInterior,Shift,turn_shift]
lemma extend_shift (r p v : Point) (l : ℤ) : extend (r+p) v l = r+extend p v l := by simp [extend,Prod.ext_iff,add_assoc]
lemma shift_inj (r : Point) {s t : Segment} : Shift r s = Shift r t ↔ s=t := by simp [Shift,Prod.ext_iff]
lemma geom_shift (r p q v w : Point) (l m : ℤ) : GeoSpec (r+p) (r+q) v w l m ↔ GeoSpec p q v w l m := by
  have h₁ : Opp (r+p) v = Shift r (Opp p v) := by unfold Opp; rw [add_assoc,add_assoc,sg_shift]
  have h₂ : Full (r+p) v = Shift r (Full p v) := by unfold Full; rw [extend_shift,sg_shift]
  have h₃ (a b c : Point) : (r+a)+(r+a)=(r+b)+(r+c) ↔ a+a=b+c := by simp [Prod.ext_iff]; omega
  simp only [GeoSpec,extend_shift,sg_shift,cross_shift,interior_shift,h₁,h₂,shift_inj,Prod.fst_add,Prod.snd_add,add_sub_add_left_eq_sub,h₃]
lemma span_legal {l v} (p : Point) (h : Legal l v) : Span p (extend p v l) := by
  obtain ⟨a,b,c,d,_,rfl | ⟨rfl,_,_⟩⟩ := h <;> simp [Span,extend] <;> omega
lemma interior_bounds {p a b : Point} (h : inInterior p (sg a b) = true) :
    (a.1 ≤ p.1 ∨ b.1 ≤ p.1) ∧ (p.1 ≤ a.1 ∨ p.1 ≤ b.1) ∧
    (a.2 ≤ p.2 ∨ b.2 ≤ p.2) ∧ (p.2 ≤ a.2 ∨ p.2 ≤ b.2) := by
  unfold sg S_oeis_a194701.segment at h
  split at h <;> simp [inInterior] at h <;> tauto
lemma geo_far {p q v w l m} (hn : ¬ Near p q) (hv : Legal l v) (hw : Legal m w) : GeoSpec p q v w l m := by
  have hs := span_legal p hv
  have ht := span_legal q hw
  dsimp [GeoSpec]
  have hb : crosses (sg p (extend p v l)) (sg q (extend q w m)) ≠ true := by
    rw [cross_seg]
    exact fun h => hn (cross_bound h hs ht)
  have hstart : inInterior p (sg q (extend q w m)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have H := interior_bounds h
    unfold Span at ht
    apply hn
    unfold Near
    omega
  have htip : inInterior (extend p v l) (sg q (extend q w m)) ≠ true := by
    intro h
    have H := interior_bounds h
    unfold Span at hs ht
    apply hn
    unfold Near
    omega
  refine ⟨⟨fun h => (hb h).elim,?_⟩,fun h => (hb h).elim,hstart,⟨fun h => (htip h).elim,?_⟩,fun h => (htip h).elim⟩
  · rintro ⟨_,_,_,_,h⟩
    unfold Opp sg S_oeis_a194701.segment at h
    split_ifs at h <;> simp [Prod.ext_iff] at h <;> unfold Span at ht <;>
      obtain ⟨a,b,c,d,_,_⟩ := hv <;> exfalso <;> apply hn <;> unfold Near <;> omega
  · rintro ⟨_,_,h⟩
    simp [Prod.ext_iff] at h
    unfold Span at hs ht
    exfalso
    apply hn
    unfold Near
    omega
lemma off_exists {x : ℤ} (h₁ : -4 ≤ x) (h₂ : x ≤ 4) (h₃ : x%2=0) : ∃ i, off i = x := by
  refine ⟨⟨(x/2+2).toNat,by omega⟩,?_⟩
  unfold off
  dsimp
  omega
lemma dir_exists {x : ℤ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : ∃ i, dir i = x := by
  refine ⟨⟨(x+1).toNat,by omega⟩,?_⟩
  unfold dir
  dsimp
  omega
lemma len_exists {l v} (h : Legal l v) : ∃ i, len i = l := by
  rcases h.2.2.2.2.2 with rfl | ⟨rfl,_,_⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
lemma geom {p q v w l m} (hp : E p) (hq : E q) (hv : Legal l v) (hw : Legal m w) : GeoSpec p q v w l m := by
  by_cases h : Near p q
  · obtain ⟨i,hi⟩ := off_exists (x:=q.1-p.1) (by unfold Near at h; omega) (by unfold Near at h; omega) (by unfold E at *; omega)
    obtain ⟨j,hj⟩ := off_exists (x:=q.2-p.2) (by unfold Near at h; omega) (by unfold Near at h; omega) (by unfold E at *; omega)
    obtain ⟨a,ha⟩ := dir_exists hv.1 hv.2.1
    obtain ⟨b,hb⟩ := dir_exists hv.2.2.1 hv.2.2.2.1
    obtain ⟨c,hc⟩ := dir_exists hw.1 hw.2.1
    obtain ⟨d,hd⟩ := dir_exists hw.2.2.1 hw.2.2.2.1
    obtain ⟨ll,hl⟩ := len_exists hv
    obtain ⟨mm,hm⟩ := len_exists hw
    have ev : (dir a,dir b)=v := Prod.ext ha hb
    have ew : (dir c,dir d)=w := Prod.ext hc hd
    have eq : p+(off i,off j)=q := by ext <;> simp [hi,hj]
    have ez : p+((0,0):Point)=p := add_zero p
    have H := finite_geom i j a b c d ll mm
    rw [ev,ew,hl,hm] at H
    simpa only [eq,ez] using (geom_shift p (0,0) (off i,off j) v w l m).2 (H hv hw)
  · exact geo_far h hv hw

def Diag (v : Point) : Prop := v.1 ≠ 0 ∧ v.2 ≠ 0
def Col (p : Point) : ℤ := (p.1+p.2)%4
def Links (s : Segment) (p q : Point) : Prop := s=(p,q) ∨ s=(q,p)
lemma link_sg (p q : Point) : Links (sg p q) p q := by unfold Links sg S_oeis_a194701.segment; split <;> simp
lemma link_flip {s p q} : Links s p q → Links s q p := Or.symm
lemma sg_symm (p q : Point) : sg p q = sg q p := by
  unfold sg S_oeis_a194701.segment
  split_ifs <;> simp_all [Prod.ext_iff] <;> omega
lemma link_canon {s p q} (h : Links s p q) : sg s.1 s.2 = sg p q := by
  rcases h with rfl | rfl
  · rfl
  · exact sg_symm ..
lemma canon_sg (p q : Point) : sg (sg p q).1 (sg p q).2 = sg p q := link_canon (link_sg p q)
lemma link_of {a b p q : Point} (h : Links (sg a b) p q) : (a=p ∧ b=q) ∨ (a=q ∧ b=p) := by
  rcases link_sg a b with e | e <;> rw [e] at h <;> simpa only [Links,Prod.mk.injEq,or_comm,and_comm] using h

def Sh (l : ℤ) (s : Segment) := ∃ p v, E p ∧ Legal l v ∧ s = sg p (extend p v l)
def Ty (b : Bool) (s : Segment) := ∃ p v, E p ∧ Legal 2 v ∧ (Diag v ↔ b = true) ∧ s = Full p v
def Edge (O : Finset Segment) (p q : Point) := ∃ s ∈ O, Links s p q
def One (O : Finset Segment) (p q : Point) := Edge O p q ∧ ∀ r, Edge O p r → r = q
def BDir (p q : Point) := branchDirections (Int.sign (p.1-q.1)) (Int.sign (p.2-q.2))
lemma edge_mono {O T p q} (h : O ⊆ T) : Edge O p q → Edge T p q := by
  rintro ⟨s,hs,hpq⟩
  exact ⟨s,h hs,hpq⟩
lemma one_mono {O T p q} (h : O ⊆ T) (ht : One T p q) (ho : Edge O p q) : One O p q :=
  ⟨ho,fun _ hr => ht.2 _ (edge_mono h hr)⟩
lemma edge_sg {O p q} (h : sg p q ∈ O) : Edge O p q := ⟨_,h,link_sg ..⟩
lemma edge_mem {O p q} (h : Edge O p q) (hc : ∀ s ∈ O, sg s.1 s.2 = s) : sg p q ∈ O := by
  obtain ⟨s,hs,hl⟩ := h
  rwa [← link_canon hl, hc s hs]
lemma mem_neighbors {O p q} : q ∈ neighbors O p ↔ Edge O p q := by
  unfold neighbors Edge
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ht,ha | hb⟩,h⟩
    · change a = p at ha
      subst a
      have hb : b = q := by simpa using h
      subst b
      exact ⟨_,ht,Or.inl rfl⟩
    · change b = p at hb
      subst b
      change (if a = p then p else a) = q at h
      split at h
      · rename_i hh
        subst a
        subst q
        exact ⟨_,ht,Or.inl rfl⟩
      · subst q
        exact ⟨_,ht,Or.inr rfl⟩
  · rintro ⟨s,hs,rfl | rfl⟩
    · exact ⟨_,⟨hs,Or.inl rfl⟩, by simp⟩
    · refine ⟨_,⟨hs,Or.inr rfl⟩,?_⟩
      change (if q = p then p else q) = q
      split <;> simp_all
lemma props_iff {O p v} : (p,v) ∈ proposals O ↔ ∃ q, One O p q ∧ v ∈ BDir p q := by
  unfold proposals
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨z,_,h⟩
    split at h
    · rename_i hcard
      obtain ⟨q,hq,hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      refine ⟨q,⟨mem_neighbors.mp hq,?_⟩,hw⟩
      intro r hr
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
      have hr' := mem_neighbors.mpr hr
      rw [ha] at hq hr'
      exact (Finset.mem_singleton.mp hr').trans (Finset.mem_singleton.mp hq).symm
    · exact (Finset.notMem_empty _ h).elim
  · rintro ⟨q,ho,hv⟩
    have hn : neighbors O p = {q} := by
      ext a
      simp only [Finset.mem_singleton, mem_neighbors]
      exact ⟨ho.2 a,fun h => h.symm ▸ ho.1⟩
    have hcard : (neighbors O p).card = 1 := by simp [hn]
    refine ⟨p,?_,?_⟩
    · obtain ⟨s,hs,rfl | rfl⟩ := ho.1
      · exact ⟨_,hs,by simp⟩
      · exact ⟨_,hs,by simp⟩
    · rw [if_pos hcard]
      exact Finset.mem_biUnion.mpr ⟨q,mem_neighbors.mpr ho.1,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩

lemma legal_neg {l v} (h : Legal l v) : Legal l (-v) := by
  have hn : -v ≠ (0,0) := by
    intro he
    have hh := congrArg Neg.neg he
    exact h.2.2.2.2.1 (by simpa using hh)
  obtain ⟨a,b,c,d,_,he⟩ := h
  refine ⟨?_,?_,?_,?_,hn,?_⟩ <;> simp only [Prod.fst_neg,Prod.snd_neg] <;> omega
lemma ext_two_even {p v} (h : E p) : E (extend p v 2) := by simp [E,extend] at *; omega
lemma ext_one_odd {p v} (h : E p) (hv : Legal 1 v) : ¬ E (extend p v 1) := by
  simp [Legal,Prod.ext_iff] at hv
  simp [E,extend] at *
  omega
lemma ext_back (p v : Point) (l : ℤ) : extend (extend p v l) (-v) l = p := by simp [extend]
lemma orient_full {s p q} (hs : Sh 2 s) (hl : Links s p q) : E p ∧ ∃ v, Legal 2 v ∧ q = extend p v 2 := by
  obtain ⟨a,v,ha,hv,rfl⟩ := hs
  rcases link_of hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨ha,v,hv,rfl⟩
  · exact ⟨ext_two_even ha,-v,legal_neg hv,(ext_back ..).symm⟩
lemma orient_ty {b s p q} (hs : Ty b s) (hl : Links s p q) :
    E p ∧ ∃ v, Legal 2 v ∧ (Diag v ↔ b = true) ∧ q = extend p v 2 := by
  obtain ⟨a,v,ha,hv,hb,rfl⟩ := hs
  rcases link_of hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨ha,v,hv,hb,rfl⟩
  · exact ⟨ext_two_even ha,-v,legal_neg hv,by simpa [Diag] using hb,(ext_back ..).symm⟩
lemma dir_vals {v : Point} (h : Legal 2 v) :
    (v.1 = -1 ∨ v.1 = 0 ∨ v.1 = 1) ∧ (v.2 = -1 ∨ v.2 = 0 ∨ v.2 = 1) := by unfold Legal at h; omega
lemma bdir_ext (p w : Point) (hw : Legal 2 w) : BDir p (extend p w 2) = branchDirections (-w.1) (-w.2) := by
  have h₁ : p.1-(extend p w 2).1 = -2*w.1 := by simp [extend]
  have h₂ : p.2-(extend p w 2).2 = -2*w.2 := by simp [extend]
  unfold BDir
  rw [h₁,h₂]
  obtain ⟨a,b⟩ := dir_vals hw
  have fn (x : ℤ) (hx : x = -1 ∨ x = 0 ∨ x = 1) : Int.sign (-2*x) = -x := by rcases hx with rfl|rfl|rfl <;> decide
  rw [fn _ a,fn _ b]
lemma branch_values {p w v : Point} (hw : Legal 2 w) (hm : v ∈ branchDirections (-w.1) (-w.2)) :
    Legal 2 v ∧ extend p v 2 ≠ extend p w 2 ∧ (Diag v ↔ ¬ Diag w) := by
  have hne : ¬(w.1 = 0 ∧ w.2 = 0) := fun h => hw.2.2.2.2.1 (Prod.ext h.1 h.2)
  obtain ⟨a|a|a,b|b|b⟩ := dir_vals hw <;>
    simp [branchDirections,a,b,Finset.mem_insert,Finset.mem_singleton] at hm <;>
    simp [a,b] at hne
  all_goals
    rcases hm with rfl | rfl <;> norm_num [Legal,Diag,extend,Prod.ext_iff,a,b]
lemma branch_geom {p q v} (hs : Sh 2 (sg p q)) (hm : v ∈ BDir p q) : Legal 2 v ∧ extend p v 2 ≠ q := by
  obtain ⟨_,w,hw,rfl⟩ := orient_full hs (link_sg p q)
  rw [bdir_ext p w hw] at hm
  have h := branch_values (p:=p) hw hm
  exact ⟨h.1,h.2.1⟩
lemma branch_ty {b p q v} (hs : Ty b (sg p q)) (hm : v ∈ BDir p q) : (Diag v ↔ (!b) = true) := by
  obtain ⟨_,w,hw,hb,rfl⟩ := orient_ty hs (link_sg p q)
  rw [bdir_ext p w hw] at hm
  rw [(branch_values (p:=p) hw hm).2.2,hb]
  cases b <;> simp
lemma branch_nonempty (p q : Point) : ∃ v, v ∈ BDir p q := by unfold BDir branchDirections; split_ifs <;> exact ⟨_, Finset.mem_insert_self ..⟩
lemma legal_half {v} (h : Legal 2 v) (hd : Diag v) : Legal 1 v := by unfold Legal Diag at *; tauto
lemma legal_full {v} (h : Legal 1 v) : Legal 2 v ∧ Diag v := by norm_num [Legal,Diag] at *; tauto
lemma sh_distinct {s} (hf : Sh 2 s) (hh : Sh 1 s) : False := by
  obtain ⟨p,v,hp,hv,rfl⟩ := hh
  exact ext_one_odd hp hv (orient_full hf (link_flip (link_sg ..))).1
lemma sh_canon {l s} (h : Sh l s) : sg s.1 s.2 = s := by
  obtain ⟨p,v,_,_,rfl⟩ := h
  exact canon_sg ..
lemma clash_geom (p q b d : Point) (h₁ : inInterior p (sg q d) = false) (h₂ : inInterior q (sg p b) = false) :
    clashes (sg p b) (sg q d) = true ↔ sg p b = sg q d ∨ crosses (sg p b) (sg q d) = true ∨
      inInterior b (sg q d) = true ∨ inInterior d (sg p b) = true := by
  unfold clashes
  simp only [Bool.or_eq_true,beq_iff_eq]
  obtain h | h := link_sg p b <;> obtain h' | h' := link_sg q d <;>
    simp only [h,h',Prod.fst,Prod.snd] at h₁ h₂ ⊢ <;>
    simp only [h₁,h₂,Bool.false_eq_true] <;> tauto
lemma cross_full_iff {p v f} (hp : E p) (hv : Legal 2 v) (hf : Sh 2 f) :
    crosses (Full p v) f = true ↔ Diag v ∧ f = Opp p v := by
  obtain ⟨q,w,hq,hw,rfl⟩ := hf
  simpa [Full,Diag,and_assoc] using (geom hp hq hv hw).1
lemma clash_full_iff {p v f} (hp : E p) (hv : Legal 2 v) (hf : Sh 2 f) :
    clashes (Full p v) f = true ↔ Full p v = f ∨ crosses (Full p v) f = true := by
  obtain ⟨q,w,hq,hw,rfl⟩ := hf
  have ha := geom hp hq hv hw
  have hb := geom hq hp hw hv
  rw [Full,clash_geom _ _ _ _ ha.2.2.1 hb.2.2.1,ha.2.2.2.1,hb.2.2.2.1]
  simp
lemma clash_half {p v f} (hp : E p) (hv : Legal 1 v) (hf : Sh 1 f) :
    clashes (Half p v) f = true ↔ Half p v = f := by
  obtain ⟨q,w,hq,hw,rfl⟩ := hf
  have ha := geom hp hq hv hw
  have hb := geom hq hp hw hv
  rw [Half,clash_geom _ _ _ _ ha.2.2.1 hb.2.2.1,ha.1,ha.2.2.2.1,hb.2.2.2.1]
  simp
lemma clash_full_short {p v q w} (hp : E p) (hv : Legal 2 v) (hq : E q) (hw : Legal 1 w)
    (hh : clashes (Full p v) (Half q w) = true) : Full p v = Opp q w ∨ Full p v = Full q w := by
  have ha := geom hp hq hv hw
  have hb := geom hq hp hw hv
  have hne : Full p v ≠ Half q w := fun h => sh_distinct ⟨p,v,hp,hv,rfl⟩ ⟨q,w,hq,hw,h⟩
  rw [Full,Half,clash_geom _ _ _ _ ha.2.2.1 hb.2.2.1] at hh
  exact hb.2.2.2.2 (hh.resolve_left hne |>.resolve_left (by rw [ha.1]; simp) |>.resolve_left (by rw [ha.2.2.2.1]; simp))
lemma fits_half {p v l f} (hp : E p) (hv : Legal 1 v) (hf : Sh l f) :
    shortFits p (extend p v 1) f = true ↔ Half p v ≠ f := by
  obtain ⟨q,w,hq,hw,rfl⟩ := hf
  have ha := geom hp hq hv hw
  have hb := geom hq hp hw hv
  have hc : crosses (Half p v) (sg q (extend q w l)) = false := Bool.eq_false_iff.mpr (fun h => by have := ha.1.mp h; omega)
  have ht : inInterior (extend q w l) (Half p v) = false := Bool.eq_false_iff.mpr (fun h => by have := hb.2.2.2.1.mp h; omega)
  have h₁ : inInterior (sg q (extend q w l)).1 (Half p v) = false := by
    rcases link_sg q (extend q w l) with h | h <;> rw [h]
    · exact hb.2.2.1
    · exact ht
  have h₂ : inInterior (sg q (extend q w l)).2 (Half p v) = false := by
    rcases link_sg q (extend q w l) with h | h <;> rw [h]
    · exact ht
    · exact hb.2.2.1
  change (!(Half p v == _ || crosses (Half p v) _ || inInterior p _ || inInterior _ (Half p v) || inInterior _ (Half p v))) = true ↔ _
  simp [hc,ha.2.2.1,h₁,h₂]
lemma opp_geom {p v} (hp : E p) (hv : Legal 1 v) : Sh 2 (Opp p v) ∧ inInterior (extend p v 1) (Opp p v) = true := by
  let a := p+(2*v.1,0)
  let w : Point := (-v.1,v.2)
  have e : extend a w 2 = p+(0,2*v.2) := by simp [a,w,extend,Prod.ext_iff]
  have he : E a := by simp [a,E] at *; omega
  have hw : Legal 2 w := by
    simp [Legal,w,Prod.ext_iff] at hv ⊢
    omega
  have eq : Opp p v = sg a (extend a w 2) := by simp [e,Opp,a]
  rw [eq]
  refine ⟨⟨a,w,he,hw,rfl⟩,(geom hp he hv hw).2.2.2.1.mpr ⟨rfl,rfl,?_⟩⟩
  simp [a,extend,Prod.ext_iff]
  constructor <;> ring
lemma cross_color {p q v w} (hp : E p) (hq : E q) (hv : Legal 2 v) (hw : Legal 2 w)
    (h : crosses (Full p v) (Full q w) = true) : Col p ≠ Col q := by
  have H := (geom hp hq hv hw).2.1 h
  unfold Col
  omega
lemma extend_color {b p v} (hv : Legal 2 v) (hb : Diag v ↔ (!b) = true) :
    Col (extend p v 2) = (Col p + (if b then 2 else 0)) % 4 := by
  cases b <;> simp [extend,Col,Diag,Legal,Prod.ext_iff] at * <;> omega

def Free (O : Finset Segment) (s : Segment) := ∀ f ∈ O, clashes s f = false
abbrev Raw (O : Finset Segment) := ((proposals O).image fullSegment).filter fun e => ∀ f ∈ O, clashes e f = false
abbrev Win (O : Finset Segment) := withoutMutualClashes (Raw O)
abbrev Short (O : Finset Segment) := ((proposals O).filter fun (p,d) =>
    d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ fullSegment (p,d) ∉ Win O ∧
      ∀ f ∈ O ∪ Win O, shortFits p (extend p d 1) f = true).image fun (p,d) => sg p (extend p d 1)
lemma raw_iff {O s} : s ∈ Raw O ↔ ∃ p q v, One O p q ∧ v ∈ BDir p q ∧ Free O (Full p v) ∧ s = Full p v := by
  simp only [Raw,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨p,v⟩,h,rfl⟩,hf⟩
    obtain ⟨q,hq,hd⟩ := props_iff.mp h
    exact ⟨p,q,v,hq,hd,hf,rfl⟩
  · rintro ⟨p,q,v,hq,hd,hf,rfl⟩
    exact ⟨⟨(p,v),props_iff.mpr ⟨q,hq,hd⟩,rfl⟩,hf⟩
lemma free_fresh {O s} (h : Free O s) : s ∉ O := by
  intro hs
  have := h s hs
  simp [clashes] at this
lemma raw_fresh {O s} (h : s ∈ Raw O) : s ∉ O := by
  obtain ⟨p,q,v,_,_,hf,rfl⟩ := raw_iff.mp h
  exact free_fresh hf
lemma free_of_not_true {O s} : Free O s ↔ ¬ ∃ f ∈ O, clashes s f = true :=
  ⟨fun h ⟨f,hf,hh⟩ => Bool.eq_false_iff.mp (h f hf) hh, fun h f hf => Bool.eq_false_iff.mpr fun he => h ⟨f,hf,he⟩⟩
lemma mono_free {O T s} (h : O ⊆ T) (ht : Free T s) : Free O s := fun f hf => ht f (h hf)
lemma filter_win {U : Finset Segment} (h : ∀ s ∈ U, ∀ t ∈ U, t ≠ s → clashes s t = false) : withoutMutualClashes U = U := by
  ext s
  simp only [withoutMutualClashes,Finset.mem_filter, and_iff_left_iff_imp]
  exact h s

def Extra (O L : Finset Segment) (s : Segment) :=
  ∃ p v q, E p ∧ Legal 1 v ∧ s = Half p v ∧ Opp p v ∈ O ∧ sg p q ∈ O ∧ sg p q ∉ L
structure Sync (b : Bool) (c : ℤ) (O L T : Finset Segment) : Prop where
  sh : ∀ s ∈ O, Sh 2 s
  sub : O ⊆ T
  last : L ⊆ O
  ty : ∀ s ∈ L, Ty b s
  extra : ∀ s ∈ T, s ∉ O → Extra O L s
  late : ∀ p q v, One O p q → v ∈ BDir p q → Free O (Full p v) → sg p q ∈ L
  last_true : ∀ p q, E p → One T p q → sg p q ∈ L
  color : ∀ p q, One O p q → sg p q ∈ L → Col p = c

lemma one_full {O p q} (ho : ∀ s ∈ O, Sh 2 s) (h : One O p q) : Sh 2 (sg p q) :=
  ho _ (edge_mem h.1 (fun s hs => sh_canon (ho s hs)))
lemma lift_one {b c O L T p q} (h : Sync b c O L T) (ho : One O p q) (hl : sg p q ∈ L) : One T p q := by
  have hp := (orient_full (h.sh _ (h.last hl)) (link_sg p q)).1
  refine ⟨edge_mono h.sub ho.1,?_⟩
  rintro r ⟨s,hs,hpr⟩
  by_cases hso : s ∈ O
  · exact ho.2 r ⟨s,hso,hpr⟩
  · obtain ⟨a,v,z,ha,hv,rfl,_,hz,hn⟩ := h.extra s hs hso
    rcases link_of hpr with ⟨rfl,_⟩ | ⟨_,eq⟩
    · have := ho.2 z (edge_sg hz)
      subst z
      exact (hn hl).elim
    · exact (ext_one_odd ha hv (eq.symm ▸ hp)).elim
lemma odd_block {b c O L T p q} (h : Sync b c O L T) (ht : One T p q) (hp : ¬ E p) :
    ∃ f ∈ T, inInterior p f = true := by
  obtain ⟨s,hs,hl⟩ := ht.1
  by_cases hso : s ∈ O
  · exact (hp (orient_full (h.sh s hso) hl).1).elim
  · obtain ⟨a,v,z,ha,hv,rfl,hopp,_,_⟩ := h.extra s hs hso
    rcases link_of hl with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact (hp ha).elim
    · exact ⟨_,h.sub hopp,(opp_geom ha hv).2⟩
lemma block_full {p v f} (h : inInterior p f = true) : clashes (Full p v) f = true := by
  obtain hl | hl := link_sg p (extend p v 2) <;> simp [clashes,Full,hl,h]
lemma block_half {p v f} (h : inInterior p f = true) : shortFits p (extend p v 1) f = false := by simp [shortFits,h]
lemma free_sync {b c O L T p v} (h : Sync b c O L T) (hp : E p) (hv : Legal 2 v) :
    Free T (Full p v) ↔ Free O (Full p v) := by
  refine ⟨mono_free h.sub,?_⟩
  intro hf f ht
  by_cases ho : f ∈ O
  · exact hf f ho
  · obtain ⟨q,w,z,hq,hw,rfl,hopp,_,_⟩ := h.extra f ht ho
    apply Bool.eq_false_iff.mpr
    intro hc
    rcases clash_full_short hp hv hq hw hc with e | e
    · exact free_fresh hf (e.symm ▸ hopp)
    · have ht := (opp_geom hq hw).1
      have hx := (cross_full_iff hq (legal_full hw).1 ht).2 ⟨(legal_full hw).2,rfl⟩
      have hy := (clash_full_iff hq (legal_full hw).1 ht).2 (Or.inr hx)
      rw [← e,hf _ hopp] at hy
      contradiction
lemma raw_sync {b c O L T} (h : Sync b c O L T) : Raw T = Raw O := by
  ext s
  simp only [raw_iff]
  constructor
  · rintro ⟨p,q,v,ht,hd,hf,rfl⟩
    by_cases hp : E p
    · have hl := h.last_true p q hp ht
      have hv := (branch_geom (h.sh _ (h.last hl)) hd).1
      exact ⟨p,q,v,one_mono h.sub ht (edge_sg (h.last hl)),hd,(free_sync h hp hv).1 hf,rfl⟩
    · obtain ⟨f,hf',hi⟩ := odd_block h ht hp
      have := hf f hf'
      rw [block_full (v:=v) hi] at this
      contradiction
  · rintro ⟨p,q,v,ho,hd,hf,rfl⟩
    have hl := h.late p q v ho hd hf
    have hs := h.sh _ (h.last hl)
    exact ⟨p,q,v,lift_one h ho hl,hd,(free_sync h (orient_full hs (link_sg ..)).1 (branch_geom hs hd).1).2 hf,rfl⟩
lemma raw_data {b c O L T s} (h : Sync b c O L T) (hs : s ∈ Raw O) :
    ∃ p q v, One O p q ∧ v ∈ BDir p q ∧ sg p q ∈ L ∧ E p ∧ Legal 2 v ∧ (Diag v ↔ (!b) = true) ∧ Free O (Full p v) ∧ s = Full p v := by
  obtain ⟨p,q,v,ho,hd,hf,rfl⟩ := raw_iff.mp hs
  have hl := h.late p q v ho hd hf
  have hp := h.sh _ (h.last hl)
  exact ⟨p,q,v,ho,hd,hl,(orient_full hp (link_sg ..)).1,(branch_geom hp hd).1,branch_ty (h.ty _ hl) hd,hf,rfl⟩
lemma raw_ty {b c O L T s} (h : Sync b c O L T) (hs : s ∈ Raw O) : Ty (!b) s := by
  obtain ⟨p,q,v,_,_,_,hp,hv,hb,_,rfl⟩ := raw_data h hs
  exact ⟨p,v,hp,hv,hb,rfl⟩
lemma raw_sh {b c O L T s} (h : Sync b c O L T) (hs : s ∈ Raw O) : Sh 2 s := by
  obtain ⟨p,v,hp,hv,_,eq⟩ := raw_ty h hs
  exact ⟨p,v,hp,hv,eq⟩
lemma win_eq {b c O L T} (h : Sync b c O L T) : Win O = Raw O := by
  apply filter_win
  intro s hs t ht hn
  obtain ⟨p,q,v,ho,_,hl,hp,hv,_,_,rfl⟩ := raw_data h hs
  obtain ⟨a,z,w,ha,_,hl',ha',hw,_,_,rfl⟩ := raw_data h ht
  apply Bool.eq_false_iff.mpr
  intro hc
  rcases (clash_full_iff hp hv ⟨a,w,ha',hw,rfl⟩).1 hc with eq | hx
  · exact hn eq.symm
  · exact cross_color hp ha' hv hw hx ((h.color p q ho hl).trans (h.color a z ha hl').symm)
lemma blocked_iff {b c O L T p q v} (h : Sync b c O L T) (ho : One O p q) (hd : v ∈ BDir p q) :
    ¬ Free O (Full p v) ↔ Diag v ∧ Opp p v ∈ O := by
  classical
  have hs := one_full h.sh ho
  have hp := (orient_full hs (link_sg p q)).1
  obtain ⟨hv,hn⟩ := branch_geom hs hd
  rw [free_of_not_true,not_not]
  constructor
  · rintro ⟨f,hf,hc⟩
    rcases (clash_full_iff hp hv (h.sh _ hf)).1 hc with rfl | hx
    · exact (hn (ho.2 _ (edge_sg hf))).elim
    · obtain ⟨hd',rfl⟩ := (cross_full_iff hp hv (h.sh _ hf)).1 hx
      exact ⟨hd',hf⟩
  · rintro ⟨hv',hf⟩
    exact ⟨_,hf,(clash_full_iff hp hv (h.sh _ hf)).2 (Or.inr ((cross_full_iff hp hv (h.sh _ hf)).2 ⟨hv',rfl⟩))⟩
lemma win_sync {b c O L T} (h : Sync b c O L T) : Win T = Raw O := by
  change withoutMutualClashes (Raw T) = Raw O
  rw [raw_sync h]
  exact win_eq h
lemma short_iff {b c O L T s} (h : Sync b c O L T) : s ∈ Short T ↔
    ∃ p q v, E p ∧ One T p q ∧ v ∈ BDir p q ∧ Diag v ∧ Opp p v ∈ O ∧ s = Half p v := by
  have hw := win_sync h
  simp only [Short,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨p,v⟩,⟨hm,hx,hy,hn,hfit⟩,rfl⟩
    obtain ⟨q,ht,hd⟩ := props_iff.mp hm
    by_cases hp : E p
    · have hl := h.last_true p q hp ht
      have ho := one_mono h.sub ht (edge_sg (h.last hl))
      have hn' : ¬ Free O (Full p v) := fun hf => hn (hw.symm ▸ raw_iff.mpr ⟨p,q,v,ho,hd,hf,rfl⟩)
      exact ⟨p,q,v,hp,ht,hd,⟨hx,hy⟩,((blocked_iff h ho hd).1 hn').2,rfl⟩
    · obtain ⟨f,hf,hi⟩ := odd_block h ht hp
      have := hfit f (Finset.mem_union_left _ hf)
      rw [block_half (v:=v) hi] at this
      contradiction
  · rintro ⟨p,q,v,hp,ht,hd,hv,hopp,rfl⟩
    have hl := h.last_true p q hp ht
    have hparent := h.sh _ (h.last hl)
    have hv' := (branch_geom hparent hd).1
    have hh := legal_half hv' hv
    have hm := props_iff.mpr ⟨q,ht,hd⟩
    have hfree : ¬ Free O (Full p v) := (blocked_iff h (one_mono h.sub ht (edge_sg (h.last hl))) hd).2 ⟨hv,hopp⟩
    have hn : Full p v ∉ Win T := by
      rw [hw]
      intro hraw
      obtain ⟨a,z,w,_,_,hf,eq⟩ := raw_iff.mp hraw
      exact hfree (eq.symm ▸ hf)
    refine ⟨(p,v),⟨hm,hv.1,hv.2,hn,?_⟩,rfl⟩
    intro f hf
    change f ∈ T ∪ Win T at hf
    rw [hw] at hf
    have hhsh : Sh 1 (Half p v) := ⟨p,v,hp,hh,rfl⟩
    have aux {f : Segment} (hsh : Sh 2 f) : shortFits p (extend p v 1) f = true :=
      (fits_half hp hh hsh).2 (fun eq => sh_distinct (eq.symm ▸ hsh) hhsh)
    rcases Finset.mem_union.mp hf with ht' | hr
    · by_cases ho : f ∈ O
      · exact aux (h.sh f ho)
      · obtain ⟨a,w,z,ha,hw',rfl,_,_,_⟩ := h.extra f ht' ho
        apply (fits_half hp hh (show Sh 1 (Half a w) from ⟨a,w,ha,hw',rfl⟩)).2
        intro eq
        have hm' : Half p v ∈ T := eq.symm ▸ ht'
        have hed : Edge T p (extend p v 1) := edge_sg hm'
        exact ext_one_odd hp hh ((ht.2 _ hed).symm ▸ (orient_full hparent (link_flip (link_sg ..))).1)
    · exact aux (raw_sh h hr)
lemma short_sh {b c O L T s} (h : Sync b c O L T) (hs : s ∈ Short T) : Sh 1 s := by
  obtain ⟨p,q,v,hp,ht,hd,hv,_,rfl⟩ := (short_iff h).1 hs
  exact ⟨p,v,hp,legal_half (branch_geom (h.sh _ (h.last (h.last_true p q hp ht))) hd).1 hv,rfl⟩
lemma short_win {b c O L T} (h : Sync b c O L T) : withoutMutualClashes (Short T) = Short T := by
  apply filter_win
  intro s hs t ht hn
  obtain ⟨p,v,hp,hv,rfl⟩ := short_sh h hs
  exact Bool.eq_false_iff.mpr (fun hc => hn ((clash_half hp hv (short_sh h ht)).1 hc).symm)
lemma added_false {b c O L T} (h : Sync b c O L T) : added false O = Raw O := win_eq h
lemma added_true {b c O L T} (h : Sync b c O L T) : added true T = Raw O ∪ Short T := by
  change Win T ∪ withoutMutualClashes (Short T) = _
  rw [short_win h,win_sync h]
lemma no_short {c O L T} (h : Sync true c O L T) : Short T = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨p,q,v,hp,ht,hd,hv,_,_⟩ := (short_iff h).1 hs
  have := (branch_ty (h.ty _ (h.last_true p q hp ht)) hd).1 hv
  contradiction

lemma one_from_extra {O L T p q} (hsub : O ⊆ T) (hsh : ∀ s ∈ O, Sh 2 s)
    (hex : ∀ s ∈ T, s ∉ O → Extra O L s) (hp : E p) (ht : One T p q) : sg p q ∈ O := by
  obtain ⟨s,hs,hspq⟩ := ht.1
  by_cases hs' : s ∈ O
  · exact edge_mem ⟨s,hs',hspq⟩ (fun t ht' => sh_canon (hsh t ht'))
  · obtain ⟨a,v,z,ha,hv,rfl,_,hz,_⟩ := hex s hs hs'
    rcases link_of hspq with ⟨rfl,_⟩ | ⟨_,eq⟩
    · have := ht.2 z (edge_sg (hsub hz))
      rwa [← this]
    · exact (ext_one_odd ha hv (eq.symm ▸ hp)).elim
lemma sync_step {b c O L T} (h : Sync b c O L T) :
    Sync (!b) ((c+(if b then 2 else 0))%4) (O∪Raw O) (Raw O) (T∪(Raw O∪Short T)) := by
  have lo : O ⊆ O ∪ Raw O := Finset.subset_union_left
  have lt : T ⊆ T ∪ (Raw O ∪ Short T) := Finset.subset_union_left
  have hu : O ∪ Raw O ⊆ T ∪ (Raw O ∪ Short T) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact lt (h.sub hs)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have hsh : ∀ s ∈ O∪Raw O, Sh 2 s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact h.sh _ hs
    · exact raw_sh h hs
  have hex : ∀ s ∈ T∪(Raw O∪Short T), s ∉ O∪Raw O → Extra (O∪Raw O) (Raw O) s := by
    intro s hs hn
    have lift {p v q} (hp : E p) (hv : Legal 1 v) (he : s = Half p v)
        (ha : Opp p v ∈ O) (hq : sg p q ∈ O) : Extra (O∪Raw O) (Raw O) s :=
      ⟨p,v,q,hp,hv,he,lo ha,lo hq,fun hr => raw_fresh hr hq⟩
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨p,v,q,hp,hv,he,ha,hq,_⟩ := h.extra s hs (fun hh => hn (lo hh))
      exact lift hp hv he ha hq
    · rcases Finset.mem_union.mp hs with hs | hs
      · exact (hn (Finset.mem_union_right _ hs)).elim
      · obtain ⟨p,q,v,hp,ht,hd,hv,ha,he⟩ := (short_iff h).1 hs
        have hq := h.last (h.last_true p q hp ht)
        exact lift hp (legal_half (branch_geom (h.sh _ hq) hd).1 hv) he ha hq
  refine ⟨hsh,hu,Finset.subset_union_right,fun s hs => raw_ty h hs,hex,?_,?_,?_⟩
  · intro p q v ho hd hf
    have hs := edge_mem ho.1 (fun s hs => sh_canon (hsh s hs))
    rcases Finset.mem_union.mp hs with hs | hs
    · have hold := one_mono lo ho (edge_sg hs)
      have hr : Full p v ∈ Raw O := raw_iff.mpr ⟨p,q,v,hold,hd,mono_free lo hf,rfl⟩
      exact (free_fresh hf (Finset.mem_union_right _ hr)).elim
    · exact hs
  · intro p q hp ht
    have hs := one_from_extra hu hsh hex hp ht
    rcases Finset.mem_union.mp hs with hs | hs
    · have ht' := one_mono lt ht (edge_sg (h.sub hs))
      have ho := one_mono h.sub ht' (edge_sg hs)
      obtain ⟨v,hd⟩ := branch_nonempty p q
      by_cases hf : Free O (Full p v)
      · have hr : Full p v ∈ Raw O := raw_iff.mpr ⟨p,q,v,ho,hd,hf,rfl⟩
        exact ((branch_geom (h.sh _ hs) hd).2 (ht.2 _ (edge_sg (hu (Finset.mem_union_right _ hr))))).elim
      · obtain ⟨hv,ha⟩ := (blocked_iff h ho hd).1 hf
        have hr : Half p v ∈ Short T := (short_iff h).2 ⟨p,q,v,hp,ht',hd,hv,ha,rfl⟩
        have htq := ht.2 (extend p v 1) (edge_sg (Finset.mem_union_right _ (Finset.mem_union_right _ hr)))
        have he := (orient_full (h.sh _ hs) (link_flip (link_sg p q))).1
        exact (ext_one_odd hp (legal_half (branch_geom (h.sh _ hs) hd).1 hv) (htq.symm ▸ he)).elim
    · exact hs
  · intro p q ho hs
    obtain ⟨a,z,v,ho',_,hl,_,hv,hb,_,eq⟩ := raw_data h hs
    have hlink : Links (Full a v) p q := eq ▸ link_sg p q
    rcases link_of hlink with ⟨rfl,rfl⟩ | ⟨_,eq'⟩
    · have hsz := edge_mem (O:=O) ho'.1 (fun s hs => sh_canon (h.sh s hs))
      have hq := ho.2 z (edge_mono lo ho'.1)
      rw [hq] at hsz
      exact (raw_fresh hs hsz).elim
    · rw [← eq',extend_color hv hb,h.color _ _ ho' hl]

abbrev Seed : Segment := sg (0,0) (2,2)
lemma seed_ty : Ty true Seed := by
  refine ⟨(0,0),(1,1),?_,?_,?_,rfl⟩ <;> norm_num [E,Legal,Diag]
lemma seed_sh : Sh 2 Seed := by
  obtain ⟨p,v,hp,hv,_,eq⟩ := seed_ty
  exact ⟨p,v,hp,hv,eq⟩
lemma seed_sync : Sync true 0 {Seed} {Seed} {Seed} := by
  have hs : ∀ s ∈ ({Seed} : Finset Segment), Sh 2 s := by
    intro s hs; obtain rfl := Finset.mem_singleton.mp hs; exact seed_sh
  have he {p q} (h : One {Seed} p q) : sg p q ∈ ({Seed} : Finset Segment) :=
    edge_mem h.1 (fun s hs' => sh_canon (hs _ hs'))
  refine ⟨hs,fun _ h => h,fun _ h => h,?_,fun _ h hn => (hn h).elim,fun _ _ _ h _ _ => he h,fun _ _ _ h => he h,?_⟩
  · intro s h; obtain rfl := Finset.mem_singleton.mp h; exact seed_ty
  · intro p q h _
    obtain ⟨s,hs',hl⟩ := h.1
    obtain rfl := Finset.mem_singleton.mp hs'
    rcases link_of hl with ⟨rfl,_⟩ | ⟨_,rfl⟩ <;> decide

def Lst : ℕ → Finset Segment
  | 0 => {Seed}
  | n+1 => Raw (pattern false (n+1))
lemma pat_step (b : Bool) (n : ℕ) : pattern b (n+2) = pattern b (n+1) ∪ added b (pattern b (n+1)) := rfl
lemma sync_stage (n : ℕ) : ∃ c, Sync (n%2 == 0) c (pattern false (n+1)) (Lst n) (pattern true (n+1)) := by
  induction n with
  | zero => exact ⟨0,seed_sync⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    have eq : ((n+1)%2 == 0) = !(n%2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one n with hh | hh <;> rw [Nat.add_mod n 1 2,hh] <;> decide
    rw [eq,pat_step false n,pat_step true n,added_false h,added_true h]
    exact ⟨_,sync_step h⟩
lemma sync_odd (t : ℕ) : ∃ c, Sync true c (pattern false (2*t+1)) (Lst (2*t)) (pattern true (2*t+1)) := by simpa using sync_stage (2*t)
lemma sync_even (t : ℕ) : ∃ c, Sync false c (pattern false (2*t+2)) (Lst (2*t+1)) (pattern true (2*t+2)) := by
  simpa [Nat.add_mod (2*t) 1 2] using sync_stage (2*t+1)
lemma count_step {b : Bool} {n : ℕ} {R : Finset Segment} (he : added b (pattern b (n+1)) = R)
    (hd : ∀ s ∈ R, s ∉ pattern b (n+1)) : count b (n+2) = R.card := by
  have h : Disjoint (pattern b (n+1)) R := Finset.disjoint_left.mpr (fun s hs hr => hd s hr hs)
  unfold count
  rw [pat_step,he,Finset.card_union_of_disjoint h,show n+2-1=n+1 by omega]
  omega
lemma count_even (t : ℕ) : count true (2*t+2) = (Raw (pattern false (2*t+1))).card ∧
    count false (2*t+2) = (Raw (pattern false (2*t+1))).card := by
  obtain ⟨c,h⟩ := sync_odd t
  have he := added_true h
  rw [no_short h,Finset.union_empty] at he
  exact ⟨count_step he (fun _ hs => raw_fresh ((raw_sync h).symm ▸ hs)),count_step (added_false h) (fun _ => raw_fresh)⟩

def W (p : Point) : ℤ := p.1+p.2
@[simp] lemma w_add (p q : Point) : W (p+q) = W p + W q := by simp [W]; omega
@[simp] lemma w_sub (p q : Point) : W (p-q) = W p - W q := by simp [W]; omega
def Delta (v : Point) : Point := (2*v.1,2*v.2)
lemma ext_delta (p v : Point) : extend p v 2 = p+Delta v := rfl
abbrev East : Point := (1,0)
abbrev North : Point := (0,1)
abbrev NE : Point := (1,1)
def Step (b : Bool) : ℤ := if b then 4 else 2
def Fwd (b : Bool) (v : Point) : Prop := if b then v = NE else v = East ∨ v = North
lemma step_pos (b : Bool) : 0 < Step b := by cases b <;> decide
lemma w_bound {b v} (hv : Legal 2 v) (hd : Diag v ↔ b = true) : W (Delta v) ≤ Step b := by
  cases b <;> simp [W,Delta,Step,Diag,Legal,Prod.ext_iff] at * <;> omega
lemma w_fwd {b v} (hv : Legal 2 v) (hd : Diag v ↔ b = true) (hw : W (Delta v) = Step b) : Fwd b v := by
  cases b <;> simp [W,Delta,Step,Diag,Legal,Fwd,Prod.ext_iff] at * <;> omega
lemma fwd_w {b v} (h : Fwd b v) : W (Delta v) = Step b := by
  cases b
  · rcases h with rfl | rfl <;> rfl
  · obtain rfl : v = NE := h
    rfl
lemma fwd_branch {b p u v} (hu : Fwd b u) (hv : Fwd (!b) v) : v ∈ BDir p (p-Delta u) := by
  cases b
  · have ev : v = NE := hv
    rcases hu with rfl | rfl <;> subst v <;> simp [BDir,Delta,branchDirections,Int.sign]
  · have eu : u = NE := hu
    subst u
    rcases hv with rfl | rfl <;> simp [BDir,Delta,branchDirections,Int.sign]

def Act (O : Finset Segment) (p : Point) := ∃ q, One O p q
structure Front (O : Finset Segment) (w : ℤ) (b : Bool) : Prop where
  top : ∀ s ∈ O, W s.1 ≤ w ∧ W s.2 ≤ w
  back : ∀ p q, Edge O p q → W p = w → ∃ v, Fwd b v ∧ q = p-Delta v
lemma ends_le {O w b s p q} (h : Front O w b) (hs : s ∈ O) (hl : Links s p q) : W p ≤ w ∧ W q ≤ w := by
  have he := h.top _ hs
  rcases hl with rfl | rfl
  · exact he
  · exact he.symm
lemma edge_le {O w b p q} (h : Front O w b) (he : Edge O p q) : W p ≤ w ∧ W q ≤ w := by
  obtain ⟨s,hs,hl⟩ := he
  exact ends_le h hs hl
lemma out_move {b c O L T w p v} (h : Sync b c O L T) (g : Front O w b) (hp : W p = w)
    (hv : Fwd (!b) v) (ha : Act O p) : Full p v ∈ Raw O := by
  obtain ⟨q,hq⟩ := ha
  obtain ⟨u,hu,rfl⟩ := g.back p q hq.1 hp
  have hb := fwd_branch (p:=p) hu hv
  refine raw_iff.mpr ⟨p,_,v,hq,hb,?_,rfl⟩
  by_contra hn
  obtain ⟨hx,ho⟩ := (blocked_iff h hq hb).1 hn
  cases b
  · have ev : v = NE := hv
    subst v
    have hle := (ends_le g ho (link_sg (p+(2*NE.1,0)) (p+(0,2*NE.2)))).1
    rw [w_add,hp] at hle
    change w+2 ≤ w at hle
    omega
  · rcases hv with rfl | rfl <;> simp [Diag] at hx
lemma edge_top {b c O L T w z q} (h : Sync b c O L T) (g : Front O w b) (hz : W z = w+Step (!b)) :
    Edge (O ∪ Raw O) z q ↔ ∃ v, Fwd (!b) v ∧ Act O (z-Delta v) ∧ q = z-Delta v := by
  have hpos := step_pos (!b)
  constructor
  · rintro ⟨s,hs,hl⟩
    rcases Finset.mem_union.mp hs with hs | hs
    · have := (ends_le g hs hl).1
      omega
    · obtain ⟨p,r,v,hr,_,_,_,hv,hd,_,rfl⟩ := raw_data h hs
      have hp := (edge_le g hr.1).1
      rcases link_of hl with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
      · omega
      · rw [ext_delta,w_add] at hz
        have hw := w_bound hv hd
        have hh : W (Delta v) = Step (!b) := by omega
        exact ⟨v,w_fwd hv hd hh,by simpa [ext_delta] using (show Act O p from ⟨r,hr⟩),by simp [ext_delta]⟩
  · rintro ⟨v,hv,ha,rfl⟩
    have hp : W (z-Delta v) = w := by rw [w_sub,hz,fwd_w hv]; omega
    have hm := out_move h g hp hv ha
    have hl : Links (Full (z-Delta v) v) z (z-Delta v) := by
      unfold Full
      rw [ext_delta,sub_add_cancel]
      exact link_flip (link_sg ..)
    exact ⟨_,Finset.mem_union_right _ hm,hl⟩
lemma front_step {b c O L T w} (h : Sync b c O L T) (g : Front O w b) :
    Front (O ∪ Raw O) (w+Step (!b)) (!b) := by
  refine ⟨?_,?_⟩
  · intro s hs
    have hpos := step_pos (!b)
    rcases Finset.mem_union.mp hs with hs | hs
    · have := g.top s hs
      omega
    · obtain ⟨p,q,v,ho,_,_,_,hv,hd,_,rfl⟩ := raw_data h hs
      have hp := (edge_le g ho.1).1
      have hb := w_bound hv hd
      rcases link_sg p (extend p v 2) with hl | hl <;>
        change sg p (extend p v 2) = _ at hl <;>
        unfold Full <;> rw [hl] <;> simp only [Prod.fst,Prod.snd,ext_delta,w_add] <;> omega
  · intro p q he hp
    obtain ⟨v,hv,_,hq⟩ := (edge_top h g hp).1 he
    exact ⟨v,hv,hq⟩
lemma front_seed : Front (pattern false 1) 4 true := by
  change Front {Seed} 4 true
  refine ⟨?_,?_⟩
  · intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    decide
  · rintro p q ⟨s,hs,hl⟩ hp
    obtain rfl := Finset.mem_singleton.mp hs
    rcases link_of hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · norm_num [W] at hp
    · exact ⟨NE,rfl,rfl⟩
lemma front_pair (t : ℕ) :
    Front (pattern false (2*t+1)) (6*(t:ℤ)+4) true ∧
    Front (pattern false (2*t+2)) (6*(t:ℤ)+6) false := by
  have make_even (t : ℕ) (g : Front (pattern false (2*t+1)) (6*(t:ℤ)+4) true) :
      Front (pattern false (2*t+2)) (6*(t:ℤ)+6) false := by
    obtain ⟨c,h⟩ := sync_odd t
    rw [pat_step, added_false h]
    convert front_step h g using 1 <;> simp [Step] <;> omega
  induction t with
  | zero => exact ⟨front_seed,make_even 0 front_seed⟩
  | succ t ih =>
    have ho : Front (pattern false (2*(t+1)+1)) (6*((t+1:ℕ):ℤ)+4) true := by
      obtain ⟨c,h⟩ := sync_even t
      rw [show 2*(t+1)+1 = (2*t+1)+2 by omega,pat_step,added_false h]
      convert front_step h ih.2 using 1 <;> simp [Step] <;> omega
    exact ⟨ho,make_even (t+1) ho⟩

def P (t : ℕ) (i : ℤ) : Point := (2+2*(t:ℤ)+2*i,2+4*(t:ℤ)-2*i)
def U (t : ℕ) (i : ℤ) : Point := P t i + Delta North
abbrev AC (n : ℕ) (p : Point) := Act (pattern false n) p
lemma w_P (t : ℕ) (i : ℤ) : W (P t i) = 6*(t:ℤ)+4 := by simp [W,P]; omega
lemma w_U (t : ℕ) (i : ℤ) : W (U t i) = 6*(t:ℤ)+6 := by
  rw [U,w_add,w_P]; change _+2=_; omega
lemma u_e (t : ℕ) (i : ℤ) : U t i - Delta East = P t (i-1) := by simp [U,P,Delta,Prod.ext_iff]; omega
lemma u_n (t : ℕ) (i : ℤ) : U t i - Delta North = P t i := by simp [U]
lemma p_ne (t : ℕ) (i : ℤ) : P (t+1) i - Delta NE = U t i := by simp [U,P,Delta,Prod.ext_iff]; omega
lemma unique_two {a b : Point} {A B : Prop} (h : a ≠ b) :
    (∃! s, (A ∧ s = a) ∨ (B ∧ s = b)) ↔ (A ∧ ¬B) ∨ (B ∧ ¬A) := by
  constructor
  · rintro ⟨s,⟨ha,rfl⟩ | ⟨hb,rfl⟩,hu⟩
    · exact Or.inl ⟨ha,fun hb => h (hu b (Or.inr ⟨hb,rfl⟩)).symm⟩
    · exact Or.inr ⟨hb,fun ha => h (hu a (Or.inl ⟨ha,rfl⟩))⟩
  · rintro (⟨ha,hn⟩ | ⟨hb,hn⟩)
    · refine ⟨a,Or.inl ⟨ha,rfl⟩,?_⟩
      rintro s (⟨_,eq⟩ | ⟨hb,_⟩)
      · exact eq
      · exact (hn hb).elim
    · refine ⟨b,Or.inr ⟨hb,rfl⟩,?_⟩
      rintro s (⟨ha,_⟩ | ⟨_,eq⟩)
      · exact (hn ha).elim
      · exact eq
lemma ac_even (t : ℕ) (i : ℤ) : AC (2*t+2) (U t i) ↔
    (AC (2*t+1) (P t (i-1)) ∧ ¬AC (2*t+1) (P t i)) ∨
    (AC (2*t+1) (P t i) ∧ ¬AC (2*t+1) (P t (i-1))) := by
  obtain ⟨c,h⟩ := sync_odd t
  have hg := (front_pair t).1
  have hw : W (U t i) = 6*(t:ℤ)+4+Step (!true) := by rw [w_U]; change _ = _ + 2; omega
  change (∃! q, Edge (pattern false (2*t+2)) (U t i) q) ↔ _
  rw [pat_step,added_false h]
  simp only [fun q => edge_top (q:=q) h hg hw, Bool.not_true, Fwd, Bool.false_eq_true,
    ↓reduceIte, or_and_right, exists_or, exists_eq_left, u_e, u_n]
  apply unique_two
  intro eq
  have he := congrArg Prod.fst eq
  simp [P] at he
lemma ac_odd (t : ℕ) (i : ℤ) : AC (2*(t+1)+1) (P (t+1) i) ↔ AC (2*t+2) (U t i) := by
  obtain ⟨c,h⟩ := sync_even t
  have hg := (front_pair t).2
  have hw : W (P (t+1) i) = 6*(t:ℤ)+6+Step (!false) := by rw [w_P]; change _ = _ + 4; omega
  change (∃! q, Edge (pattern false (2*(t+1)+1)) (P (t+1) i) q) ↔ _
  rw [show 2*(t+1)+1 = (2*t+1)+2 by omega,pat_step,added_false h]
  simp only [fun q => edge_top (q:=q) h hg hw, Bool.not_false, Fwd, ↓reduceIte, exists_eq_left,p_ne]
  constructor
  · rintro ⟨q,⟨h,_⟩,_⟩
    exact h
  · intro h
    exact ⟨_,⟨h,rfl⟩,fun _ h => h.2⟩

def Row (t : ℕ) (i : ℤ) := 0 ≤ i ∧ t.choose i.toNat % 2 = 1
lemma row_succ (t : ℕ) (i : ℤ) : Row (t+1) i ↔
    (Row t (i-1) ∧ ¬Row t i) ∨ (Row t i ∧ ¬Row t (i-1)) := by
  by_cases hi : i < 0
  · have h : i-1 < 0 := by omega
    simp only [Row,not_le.mpr hi,not_le.mpr h,false_and,or_self]
  by_cases hz : i = 0
  · subst i
    norm_num [Row]
  have hn : 0 ≤ i := by omega
  have hn' : 0 ≤ i-1 := by omega
  let j := (i-1).toNat
  have he : i.toNat = j+1 := by dsimp [j]; omega
  simp only [Row, hn, hn', true_and, he, Nat.choose_succ_succ]
  change (t.choose j + t.choose (j+1)) % 2 = 1 ↔
    (t.choose j % 2 = 1 ∧ ¬t.choose (j+1) % 2 = 1) ∨
    (t.choose (j+1) % 2 = 1 ∧ ¬t.choose j % 2 = 1)
  rw [Nat.add_mod]
  omega
lemma ac_seed (i : ℤ) : AC 1 (P 0 i) ↔ Row 0 i := by
  have hr : Row 0 i ↔ i = 0 := by
    by_cases hi : 0 ≤ i
    · by_cases hz : i = 0
      · simp [hz,Row]
      · have hh : 0 < i.toNat := by omega
        simp [Row,Nat.choose_eq_zero_of_lt hh,hz]
    · have hz : i ≠ 0 := by omega
      simp [Row,hi,hz]
  rw [hr]
  change Act {Seed} (P 0 i) ↔ _
  constructor
  · rintro ⟨q,⟨s,hs,hl⟩,_⟩
    obtain rfl := Finset.mem_singleton.mp hs
    rcases link_of hl with ⟨h,_⟩ | ⟨_,h⟩
    · have hf := congrArg W h
      rw [w_P] at hf
      norm_num [W] at hf
    · have hf := congrArg Prod.fst h
      simp [P] at hf
      omega
  · rintro rfl
    refine ⟨(0,0),⟨Seed,Finset.mem_singleton_self _,Or.inr rfl⟩,?_⟩
    rintro r ⟨s,hs,hl⟩
    obtain rfl := Finset.mem_singleton.mp hs
    rcases link_of hl with ⟨h,_⟩ | ⟨h,_⟩
    · norm_num [P,Prod.ext_iff] at h
    · exact h.symm
lemma ac_row (t : ℕ) (i : ℤ) : AC (2*t+1) (P t i) ↔ Row t i := by
  induction t generalizing i with
  | zero => exact ac_seed i
  | succ t ih => rw [ac_odd,ac_even,ih,ih,row_succ]
lemma dyadic_odd (k j : ℕ) (hj : j < 2^k) : (2^k-1).choose j % 2 = 1 := by
  induction k generalizing j with
  | zero => have : j = 0 := by simpa using hj
            subst j
            decide
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    have hpow : (2:ℕ)^(k+1) = 2*2^k := by rw [pow_succ,mul_comm]
    have hmod : (2^(k+1)-1 : ℕ)%2 = 1 := by rw [hpow]; omega
    have hdiv : (2^(k+1)-1 : ℕ)/2 = 2^k-1 := by rw [hpow]; omega
    have hd : j/2 < 2^k := by rw [hpow] at hj; omega
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2^(k+1)-1) (k:=j)
    change _ % 2 = _ % 2 at hl
    have hm : (1:ℕ).choose (j%2) = 1 := by rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
    rw [hmod,hdiv,hm,one_mul,ih _ hd] at hl
    exact hl
lemma count_large (k : ℕ) : 2^k ≤ count false (2*(2^k-1)+2) := by
  let t : ℕ := 2^k-1
  let f (j : ℕ) : Segment := Full (P t j) East
  have he (j : ℕ) : f j = (P t j,extend (P t j) East 2) := by
    unfold f Full sg S_oeis_a194701.segment
    have h : (P t (j:ℤ)).1 < (extend (P t j) East 2).1 := by simp [extend]
    exact if_pos (Or.inl h)
  have hf : Function.Injective f := by
    intro i j h
    rw [he,he] at h
    have he := congrArg (fun s : Segment => s.1.1) h
    change (P t i).1 = (P t j).1 at he
    simp [P] at he
    omega
  obtain ⟨c,h⟩ := sync_odd t
  have g := (front_pair t).1
  have hsub : (Finset.range (2^k)).image f ⊆ Raw (pattern false (2*t+1)) := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have hj' := Finset.mem_range.mp hj
    have hr : AC (2*t+1) (P t j) := (ac_row t j).2
      ⟨Int.natCast_nonneg j,by simpa [t] using dyadic_odd k j hj'⟩
    exact out_move h g (w_P t j) (Or.inl rfl) hr
  change 2^k ≤ count false (2*t+2)
  rw [(count_even t).2]
  calc
    2^k = (Finset.range (2^k)).card := by simp
    _ = ((Finset.range (2^k)).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ _ := Finset.card_le_card hsub
end OMA.Tooth

open OMA.Tooth OMA.S_oeis_a194701

theorem OMA.solution : type_of% @OMA.S_oeis_a194701.main := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hp : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  let t : ℕ := 2^n-1
  refine ⟨count false (2*t+2), ⟨⟨2*t+2,?_⟩,⟨2*t+2,rfl⟩⟩,lt_of_lt_of_le hp (count_large n)⟩
  exact (count_even t).1.trans (count_even t).2.symm