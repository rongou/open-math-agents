import OMAStatements.S_mo_257413

open OMA.S_mo_257413

namespace Example257413

abbrev L := Set.Ioo (0 : ℝ) 1
abbrev V := (ℤ × ℤ) ⊕ L

abbrev g (i j : ℤ) : V := Sum.inl (i,j)
abbrev leaf (l : L) : V := Sum.inr l

inductive Edge : V → V → Prop
  | h (i j : ℤ) : Edge (g i j) (g (i+1) j)
  | v (i j : ℤ) : Edge (g i j) (g i (j+1))
  | l (x : L) : Edge (g 0 0) (leaf x)

lemma edge_ne {u v : V} (e : Edge u v) : u ≠ v := by
  cases e <;> intro he <;> simp at he <;> omega

abbrev G : SimpleGraph V where
  Adj u v := Edge u v ∨ Edge v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro u h
    rcases h with h | h <;> exact edge_ne h rfl

noncomputable def pos : V → ℝ × ℝ
  | .inl (i,j) => (i,j)
  | .inr l => (1/2,l.val)

def between (i : ℤ) (x : ℝ) : Prop := (i : ℝ) < x ∧ x < (i : ℝ) + 1

lemma between_unique {i j : ℤ} {x : ℝ} (hi : between i x) (hj : between j x) : i = j := by
  unfold between at *
  have h₁ : (i : ℝ) < (j : ℝ) + 1 := by linarith
  have h₂ : (j : ℝ) < (i : ℝ) + 1 := by linarith
  have h₁' : i < j+1 := by exact_mod_cast h₁
  have h₂' : j < i+1 := by exact_mod_cast h₂
  omega

lemma not_between_int (i j : ℤ) : ¬ between i (j : ℝ) := by
  rintro ⟨h,k⟩
  have h' : i < j := by exact_mod_cast h
  have k' : j < i+1 := by exact_mod_cast k
  omega

lemma half_between : between 0 (1/2) := by norm_num [between]

lemma pos_inj : Function.Injective pos := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rcases a with ⟨i,j⟩
      rcases b with ⟨k,l⟩
      simpa [pos] using h
    | inr b =>
      have hh := congrArg Prod.fst h
      change (a.1 : ℝ) = 1/2 at hh
      exact (not_between_int 0 a.1 (hh ▸ half_between)).elim
  | inr a =>
    cases b with
    | inl b =>
      have hh := congrArg Prod.fst h
      change (1/2 : ℝ) = b.1 at hh
      exact (not_between_int 0 b.1 (hh ▸ half_between)).elim
    | inr b =>
      exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd h))

lemma seg_flip (a b : ℝ × ℝ) : openSeg a b = openSeg b a := by
  ext p
  constructor <;> rintro ⟨t,ht,ht',rfl⟩ <;>
    refine ⟨1-t, by linarith, by linarith, ?_⟩ <;> congr 1 <;> ring

inductive Region (p : ℝ × ℝ) : V → V → Prop
  | h (i j : ℤ) (hx : between i p.1) (hy : p.2 = j) :
      Region p (g i j) (g (i+1) j)
  | v (i j : ℤ) (hx : p.1 = i) (hy : between j p.2) :
      Region p (g i j) (g i (j+1))
  | l (x : L) (hx : 0 < p.1) (hx' : p.1 < 1/2)
      (hy : between 0 p.2) (he : p.2 = 2*p.1*x.val) :
      Region p (g 0 0) (leaf x)

lemma region {u v : V} (e : Edge u v) {p : ℝ × ℝ}
    (hp : p ∈ openSeg (pos u) (pos v)) : Region p u v := by
  obtain ⟨t,ht,ht',rfl⟩ := hp
  cases e with
  | h i j =>
    apply Region.h
    · simp [pos,g,between]; constructor <;> linarith
    · simp [pos,g]; ring
  | v i j =>
    apply Region.v
    · simp [pos,g]; ring
    · simp [pos,g,between]; constructor <;> linarith
  | l x =>
    have hx : 0 < x.val ∧ x.val < 1 := x.property
    apply Region.l <;> simp [pos,g,leaf,between]
    · linarith
    · linarith
    · constructor <;> nlinarith [mul_pos ht hx.1, mul_pos (sub_pos.mpr ht') hx.1, mul_pos ht (sub_pos.mpr hx.2)]
    · left; ring

lemma region_no_vertex {p : ℝ × ℝ} {u v : V} (h : Region p u v) (w : V) : p ≠ pos w := by
  intro he
  subst p
  cases h with
  | h i j hx hy =>
    cases w with
    | inl w => exact not_between_int i w.1 hx
    | inr w =>
      change w.val = (j : ℝ) at hy
      exact not_between_int 0 j (hy ▸ (by have hw : 0 < w.val ∧ w.val < 1 := w.property; simpa [between] using hw : between 0 w.val))
  | v i j hx hy =>
    cases w with
    | inl w => exact not_between_int j w.2 hy
    | inr w =>
      change (1/2 : ℝ) = i at hx
      exact not_between_int 0 i (hx ▸ half_between)
  | l x hx hx' hy he =>
    cases w with
    | inl w => exact not_between_int 0 w.2 hy
    | inr w => change (1/2 : ℝ) < 1/2 at hx'; linarith

lemma region_unique {p : ℝ × ℝ} {u v a b : V}
    (h : Region p u v) (k : Region p a b) : u = a ∧ v = b := by
  cases h with
  | h i j hx hy =>
    cases k with
    | h i' j' hx' hy' =>
      have hi := between_unique hx hx'
      have hj : j = j' := by exact_mod_cast (hy.symm.trans hy')
      subst i'; subst j'; exact ⟨rfl,rfl⟩
    | v i' j' hx' hy' => exact (not_between_int i i' (hx' ▸ hx)).elim
    | l x hx' hx'' hy' he => exact (not_between_int 0 j (hy ▸ hy')).elim
  | v i j hx hy =>
    cases k with
    | h i' j' hx' hy' => exact (not_between_int j j' (hy' ▸ hy)).elim
    | v i' j' hx' hy' =>
      have hj := between_unique hy hy'
      have hi : i = i' := by exact_mod_cast (hx.symm.trans hx')
      subst i'; subst j'; exact ⟨rfl,rfl⟩
    | l x hx' hx'' hy' he =>
      have hh : between 0 p.1 := by unfold between; norm_num; constructor <;> linarith
      exact (not_between_int 0 i (hx ▸ hh)).elim
  | l x hx hx' hy he =>
    cases k with
    | h i j hx'' hy' => exact (not_between_int 0 j (hy' ▸ hy)).elim
    | v i j hx'' hy' =>
      have hh : between 0 p.1 := by unfold between; norm_num; constructor <;> linarith
      exact (not_between_int 0 i (hx'' ▸ hh)).elim
    | l y hx'' hx''' hy' he' =>
      have hh : (2*p.1)*x.val = (2*p.1)*y.val := he.symm.trans he'
      have hv := mul_left_cancel₀ (show 2*p.1 ≠ 0 by positivity) hh
      exact ⟨rfl,congrArg leaf (Subtype.ext hv)⟩

lemma planar : HasPlanarDrawing G := by
  refine ⟨pos,pos_inj,?_,?_⟩
  · intro u v w e hp
    rcases e with e | e
    · exact region_no_vertex (region e hp) w rfl
    · rw [seg_flip] at hp
      exact region_no_vertex (region e hp) w rfl
  · intro u v a b e k hne hrev
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp,hq⟩
    rcases e with e | e <;> rcases k with k | k
    · exact hne.elim (fun h => h (region_unique (region e hp) (region k hq)).1) (fun h => h (region_unique (region e hp) (region k hq)).2)
    · rw [seg_flip] at hq
      obtain ⟨rfl,rfl⟩ := region_unique (region e hp) (region k hq)
      simp at hrev
    · rw [seg_flip] at hp
      obtain ⟨rfl,rfl⟩ := region_unique (region e hp) (region k hq)
      simp at hrev
    · rw [seg_flip] at hp hq
      obtain ⟨rfl,rfl⟩ := region_unique (region e hp) (region k hq)
      simp at hne

abbrev f : V → ℤ × ℤ := Sum.elim id (fun _ => (0,0))

lemma gridpath (a b : ℤ × ℤ) : ∃ w : G.Walk (.inl a) (.inl b), w.length ≤ latticeDistance a b := by
  generalize hn : latticeDistance a b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rcases a with ⟨i,j⟩
    rcases b with ⟨k,l⟩
    simp [latticeDistance] at hn
    by_cases hi : i = k
    · subst k
      by_cases hj : j = l
      · subst l
        exact ⟨.nil, by simp⟩
      · by_cases hd : j < l
        · have hh : latticeDistance (i,j+1) (i,l) < n := by simp [latticeDistance]; omega
          obtain ⟨w,hw⟩ := ih _ hh (i,j+1) (i,l) rfl
          exact ⟨.cons (Or.inl (Edge.v i j)) w, by simp [latticeDistance] at hw; simp; omega⟩
        · have hh : latticeDistance (i,j-1) (i,l) < n := by simp [latticeDistance]; omega
          obtain ⟨w,hw⟩ := ih _ hh (i,j-1) (i,l) rfl
          have e : G.Adj (g i j) (g i (j-1)) := Or.inr (by convert Edge.v i (j-1) using 2 <;> congr 1 <;> omega)
          exact ⟨.cons e w, by simp [latticeDistance] at hw; simp; omega⟩
    · by_cases hd : i < k
      · have hh : latticeDistance (i+1,j) (k,l) < n := by simp [latticeDistance]; omega
        obtain ⟨w,hw⟩ := ih _ hh (i+1,j) (k,l) rfl
        exact ⟨.cons (Or.inl (Edge.h i j)) w, by simp [latticeDistance] at hw; simp; omega⟩
      · have hh : latticeDistance (i-1,j) (k,l) < n := by simp [latticeDistance]; omega
        obtain ⟨w,hw⟩ := ih _ hh (i-1,j) (k,l) rfl
        have e : G.Adj (g i j) (g (i-1) j) := Or.inr (by convert Edge.h (i-1) j using 2 <;> congr 1 <;> omega)
        exact ⟨.cons e w, by simp [latticeDistance] at hw; simp; omega⟩

lemma attach (u : V) : ∃ w : G.Walk u (.inl (f u)), w.length ≤ 1 := by
  cases u with
  | inl a => exact ⟨.nil, by simp⟩
  | inr x => exact ⟨.cons (Or.inr (Edge.l x)) .nil, by simp⟩

lemma connected : G.Connected := by
  apply SimpleGraph.Connected.mk
  intro u v
  obtain ⟨p,_⟩ := attach u
  obtain ⟨q,_⟩ := attach v
  obtain ⟨r,_⟩ := gridpath (f u) (f v)
  exact ⟨p.append (r.append q.reverse)⟩

lemma stepbound {u v : V} (e : G.Adj u v) : latticeDistance (f u) (f v) ≤ 1 := by
  rcases e with e | e <;> cases e <;> simp [f,g,leaf,latticeDistance] <;> omega

lemma walkbound {u v : V} (w : G.Walk u v) : latticeDistance (f u) (f v) ≤ w.length := by
  induction w with
  | nil => simp [latticeDistance]
  | @cons u v z e w ih =>
    have he := stepbound e
    simp [latticeDistance] at *
    omega

lemma coarse : QuasiIsometricToGrid G := by
  refine ⟨connected,f,1,2,0,by decide,?_,?_⟩
  · intro u v
    obtain ⟨w,hw⟩ := connected.exists_walk_length_eq_dist u v
    obtain ⟨p,hp⟩ := attach u
    obtain ⟨q,hq⟩ := attach v
    obtain ⟨r,hr⟩ := gridpath (f u) (f v)
    have h := G.dist_le (p.append (r.append q.reverse))
    simp at h
    have h' := walkbound w
    omega
  · intro z
    exact ⟨.inl z, by simp [f,latticeDistance]⟩

end Example257413

open Example257413

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257413.main) := by
  intro h
  obtain ⟨c,C,hc,hC,hb⟩ := h V G planar coarse (g 0 0)
  haveI : Infinite L := Set.Ioo.infinite (by norm_num)
  have hr : (Set.range leaf).Infinite := Set.infinite_range_of_injective Sum.inr_injective
  apply hr
  apply (hb 1 (by decide)).1.subset
  rintro _ ⟨x,rfl⟩
  exact le_of_eq (G.dist_eq_one_iff_adj.mpr (Or.inl (Edge.l x)))
