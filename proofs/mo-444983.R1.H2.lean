import OMAReductions.R_mo_444983_R1
import Mathlib

/-!
# The deletion census distinguishes rectangles

For the rectangle hypothesis of the reduction introduced in PR 138873
(https://github.com/lefttosolve2/open-math-agents/pull/138873).
The reduction and the earlier desk handoff record the first-deficit argument.

A downward chain is determined by the ordered list of distinct cells it removes,
so every deletion count is at most the factorial of the area. Thus the digits of
the proposed census code recover all its counts. If there is at most one possible
first deletion, the diagram is empty or has a unique maximal cell and is a rectangle.

Inside an a-by-b rectangle, taking the complement and rotating it through 180
degrees carries deletion chains to growth chains from the empty diagram. For
length k every intermediate growth diagram fits in a k-by-k square. Thus if
a is smaller than both sides of another rectangle, chains of length a+1 in
the first rectangle inject into chains in the second. The column of length
a+1 is absent in the first, so the inequality is strict. The shorter side and
the area now recover the other side, up to transpose.
-/


namespace YoungCensus

def downPaths (μ : YoungDiagram) (k : ℕ) : Set (Fin (k+1) → YoungDiagram) :=
  {c | c 0 = μ ∧ ∀ i : Fin k, c i.succ ≤ c i.castSucc ∧
    (c i.castSucc).cells.card = (c i.succ).cells.card + 1}

noncomputable def down (μ : YoungDiagram) (k : ℕ) : ℕ := (downPaths μ k).ncard

def box (a b : ℕ) : YoungDiagram where
  cells := Finset.range a ×ˢ Finset.range b
  isLowerSet := by
    intro y x le h
    change x ∈ Finset.range a ×ˢ Finset.range b
    change y ∈ Finset.range a ×ˢ Finset.range b at h
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨le.1.trans_lt h.1, le.2.trans_lt h.2⟩

@[simp] theorem mem_box {a b : ℕ} {x : ℕ × ℕ} : x ∈ box a b ↔ x.1 < a ∧ x.2 < b := by
  change x ∈ Finset.range a ×ˢ Finset.range b ↔ _
  simp

@[simp] theorem card_box (a b : ℕ) : (box a b).cells.card = a*b := by simp [box]

theorem finite_downPaths (μ : YoungDiagram) (k : ℕ) : (downPaths μ k).Finite := by
  classical
  let code (c : downPaths μ k) (i : Fin (k+1)) : ↥μ.cells.powerset :=
    ⟨(c.1 i).cells, by
      apply Finset.mem_powerset.mpr
      have anti : Antitone c.1 := Fin.antitone_iff_succ_le.mpr fun j => (c.2.2 j).1
      have hi := anti (show (0 : Fin (k+1)) ≤ i by simp)
      rw [c.2.1] at hi
      exact hi⟩
  exact Finite.of_injective code (by
    intro c d h
    apply Subtype.ext
    funext i
    exact YoungDiagram.ext (congrArg Subtype.val (congrFun h i)))

def withoutCorner (μ : YoungDiagram) (x : ℕ × ℕ) (hx : Maximal (· ∈ μ.cells) x) :
    YoungDiagram where
  cells := μ.cells.erase x
  isLowerSet := by
    intro b a hab hb
    change a ∈ μ.cells.erase x
    change b ∈ μ.cells.erase x at hb
    obtain ⟨hbx,hbm⟩ := Finset.mem_erase.mp hb
    refine Finset.mem_erase.mpr ⟨?_,μ.isLowerSet hab hbm⟩
    intro e
    have hxb : x ≤ b := e ▸ hab
    exact hbx (le_antisymm (hx.2 hbm hxb) hxb)

def cornerPath (μ : YoungDiagram) (x : ℕ × ℕ) (hx : Maximal (· ∈ μ.cells) x) :
    Fin 2 → YoungDiagram := ![μ, withoutCorner μ x hx]

theorem cornerPath_mem (μ : YoungDiagram) (x : ℕ × ℕ) (hx : Maximal (· ∈ μ.cells) x) :
    cornerPath μ x hx ∈ downPaths μ 1 := by
  refine ⟨rfl, ?_⟩
  intro i
  fin_cases i
  change withoutCorner μ x hx ≤ μ ∧ μ.cells.card = (μ.cells.erase x).card + 1
  exact ⟨Finset.erase_subset _ _, (Finset.card_erase_add_one hx.1).symm⟩

theorem box_of_few_corners (μ : YoungDiagram) (h : down μ 1 ≤ 1) :
    ∃ a b, μ = box a b := by
  classical
  have uniq {x y : ℕ × ℕ} (hx : Maximal (· ∈ μ.cells) x) (hy : Maximal (· ∈ μ.cells) y) : x = y := by
    have e := (Set.ncard_le_one_iff (finite_downPaths μ 1)).mp h
      (cornerPath_mem μ x hx) (cornerPath_mem μ y hy)
    have er := congrArg (fun c : Fin 2 → YoungDiagram => (c 1).cells) e
    change μ.cells.erase x = μ.cells.erase y at er
    by_contra hn
    have hmem : x ∈ μ.cells.erase y := Finset.mem_erase.mpr ⟨hn,hx.1⟩
    rw [← er] at hmem
    exact Finset.notMem_erase x _ hmem
  by_cases hn : μ.cells.Nonempty
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨x,_,hx⟩ := μ.cells.exists_le_maximal hu
    refine ⟨x.1+1,x.2+1,SetLike.ext ?_⟩
    intro y
    rw [mem_box]
    constructor
    · intro hy
      obtain ⟨z,hyz,hz⟩ := μ.cells.exists_le_maximal hy
      rw [uniq hz hx] at hyz
      exact ⟨Nat.lt_succ_of_le hyz.1,Nat.lt_succ_of_le hyz.2⟩
    · rintro ⟨hi,hj⟩
      exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_of_lt_succ hi,Nat.le_of_lt_succ hj⟩) hx.1
  · refine ⟨0,0,YoungDiagram.ext ?_⟩
    simpa [box] using Finset.not_nonempty_iff_eq_empty.mp hn

end YoungCensus

namespace YoungCensus

theorem path_antitone {μ k} (c : downPaths μ k) : Antitone c.1 :=
  Fin.antitone_iff_succ_le.mpr fun i => (c.2.2 i).1

private theorem lost_exists {μ k} (c : downPaths μ k) (i : Fin k) :
    ∃ x, (c.1 i.castSucc).cells \ (c.1 i.succ).cells = {x} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_sdiff_of_subset (c.2.2 i).1, (c.2.2 i).2]
  omega

noncomputable def lost {μ k} (c : downPaths μ k) (i : Fin k) : ℕ × ℕ :=
  (lost_exists c i).choose

theorem lost_eq {μ k} (c : downPaths μ k) (i : Fin k) :
    (c.1 i.castSucc).cells \ (c.1 i.succ).cells = {lost c i} := (lost_exists c i).choose_spec

theorem lost_mem {μ k} (c : downPaths μ k) (i : Fin k) :
    lost c i ∈ (c.1 i.castSucc).cells ∧ lost c i ∉ (c.1 i.succ).cells :=
  Finset.mem_sdiff.mp ((lost_eq c i).symm ▸ Finset.mem_singleton_self _)

theorem lost_ne {μ k} (c : downPaths μ k) {i j : Fin k} (h : i < j) : lost c i ≠ lost c j := by
  intro e
  have monot := path_antitone c (show i.succ ≤ j.castSucc by exact h)
  exact (lost_mem c i).2 (e ▸ monot (lost_mem c j).1)

noncomputable def encode {μ k} (c : downPaths μ k) : Fin k ↪ ↥μ.cells where
  toFun i := ⟨lost c i, by
    have h := path_antitone c (show (0 : Fin (k+1)) ≤ i.castSucc by simp)
    rw [c.2.1] at h
    exact h (lost_mem c i).1⟩
  inj' := by
    intro i j e
    have he := congrArg Subtype.val e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (lost_ne c hij he)
    · exact hij
    · exact False.elim (lost_ne c hij he.symm)

theorem encode_injective {μ k} : Function.Injective (@encode μ k) := by
  intro c d h
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact c.2.1.trans d.2.1.symm
  | succ i ih =>
    have e : lost c i = lost d i := congrArg (fun f : Fin k ↪ ↥μ.cells => (f i).1) h
    apply YoungDiagram.ext
    have hc := (c.2.2 i).1
    have hd := (d.2.2 i).1
    change (c.1 i.succ).cells ⊆ (c.1 i.castSucc).cells at hc
    change (d.1 i.succ).cells ⊆ (d.1 i.castSucc).cells at hd
    have hh := lost_eq c i
    rw [e, ← lost_eq d i, ih] at hh
    rw [ih] at hc
    exact Finset.ext fun x => by
      have ex := Finset.ext_iff.mp hh x
      simp only [Finset.mem_sdiff] at ex
      by_cases hx : x ∈ (d.1 i.castSucc).cells
      · simpa [hx] using not_congr ex
      · exact ⟨fun h => False.elim (hx (hc h)),fun h => False.elim (hx (hd h))⟩

theorem down_le_factorial {μ : YoungDiagram} {k : ℕ} (hk : k ≤ μ.cells.card) :
    down μ k ≤ μ.cells.card.factorial := by
  classical
  letI := (finite_downPaths μ k).fintype
  have h := Fintype.card_le_of_injective encode (@encode_injective μ k)
  rw [Fintype.card_embedding_eq] at h
  simp only [Fintype.card_coe, Fintype.card_fin] at h
  change Nat.card (downPaths μ k) ≤ _
  rw [Nat.card_eq_fintype_card]
  refine h.trans ?_
  rw [← Nat.factorial_mul_descFactorial hk]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

theorem down_eq_of_code {μ ν : YoungDiagram} {n : ℕ} (hm : μ.cells.card = n)
    (hn : ν.cells.card = n)
    (h : Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (down μ)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (down ν))) :
    ∀ k ≤ n, down μ k = down ν k := by
  have bounded (α : YoungDiagram) (ha : α.cells.card = n) :
      ∀ a ∈ (List.range (n+1)).map (down α), a < n.factorial+2 := by
    intro a h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hk' : k ≤ n := by simpa using List.mem_range.mp hk
    have b := @down_le_factorial α k (ha ▸ hk')
    rw [ha] at b
    omega
  have e := Nat.ofDigits_inj_of_len_eq (by omega : 1 < n.factorial+2)
    (by simp) (bounded μ hm) (bounded ν hn) h
  intro k hk
  have ek := congrArg (fun l : List ℕ => l[k]?) e
  simpa [List.getElem?_map, List.getElem?_range, show k < n+1 by omega] using ek

end YoungCensus

namespace YoungCensus

def flipCell (a b : ℕ) (x : ℕ × ℕ) := (a-1-x.1,b-1-x.2)

private theorem flip_lt {a i : ℕ} (hi : i < a) : a - 1 - i < a := by omega

theorem flipCell_mem {a b : ℕ} {x : ℕ × ℕ} (h : x ∈ box a b) : flipCell a b x ∈ box a b := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp h
  exact mem_box.mpr ⟨flip_lt h₁,flip_lt h₂⟩

theorem flipCell_flip {a b : ℕ} {x : ℕ × ℕ} (h : x ∈ box a b) : flipCell a b (flipCell a b x) = x := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp h
  apply Prod.ext <;> simp only [flipCell] <;> omega

theorem flipCell_antitone (a b : ℕ) : Antitone (flipCell a b) :=
  fun _ _ h => ⟨Nat.sub_le_sub_left h.1 _,Nat.sub_le_sub_left h.2 _⟩

def complement (a b : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (box a b).cells.filter fun x => flipCell a b x ∉ μ
  isLowerSet := by
    intro x y le h
    obtain ⟨hx,hnot⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(box a b).isLowerSet le hx,
      fun hy => hnot (μ.isLowerSet (flipCell_antitone a b le) hy)⟩

@[simp] theorem mem_complement {a b μ x} : x ∈ complement a b μ ↔ x ∈ box a b ∧ flipCell a b x ∉ μ :=
  Finset.mem_filter

theorem complement_le (a b) (μ : YoungDiagram) : complement a b μ ≤ box a b :=
  fun _ h => (mem_complement.mp h).1

theorem complement_antitone (a b : ℕ) : Antitone (complement a b) := by
  intro μ ν h x hx
  obtain ⟨hx,hnot⟩ := mem_complement.mp hx
  exact mem_complement.mpr ⟨hx,fun hy => hnot (h hy)⟩

theorem complement_complement {a b : ℕ} {μ : YoungDiagram} (h : μ ≤ box a b) :
    complement a b (complement a b μ) = μ := by
  apply SetLike.ext
  intro x
  by_cases hx : x ∈ box a b
  · simp [hx,flipCell_mem hx,flipCell_flip hx]
  · have hn : x ∉ μ := fun hμ => hx (h hμ)
    simp [hx,hn]

@[simp] theorem complement_box (a b : ℕ) : complement a b (box a b) = ⊥ := by
  apply SetLike.ext
  intro x
  simp only [mem_complement,YoungDiagram.notMem_bot,iff_false,not_and,not_not]
  exact flipCell_mem

@[simp] theorem complement_bot (a b : ℕ) : complement a b ⊥ = box a b := by
  rw [← complement_box a b,complement_complement (le_refl _)]

theorem card_complement {a b μ} (h : μ ≤ box a b) :
    (complement a b μ).cells.card = a*b - μ.cells.card := by
  classical
  calc
    _ = ((box a b).cells \ μ.cells).card := by
      apply Finset.card_bij (fun x _ => flipCell a b x)
      · intro x hx
        obtain ⟨h,h'⟩ := mem_complement.mp hx
        exact Finset.mem_sdiff.mpr ⟨flipCell_mem h,h'⟩
      · intro x hx y hy e
        have h1 := flipCell_flip (mem_complement.mp hx).1
        have h2 := flipCell_flip (mem_complement.mp hy).1
        simpa [h1,h2] using congrArg (flipCell a b) e
      · intro x hx
        obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
        refine ⟨flipCell a b x,mem_complement.mpr ⟨flipCell_mem h,?_⟩,flipCell_flip h⟩
        simpa only [flipCell_flip h] using (show x ∉ μ from h')
    _ = _ := by rw [Finset.card_sdiff_of_subset h,card_box]

end YoungCensus

namespace YoungCensus

def upPaths (a b k : ℕ) : Set (Fin (k+1) → YoungDiagram) :=
  {c | Monotone c ∧ ∀ i, c i ≤ box a b ∧ (c i).cells.card = i.val}

theorem area_time {μ k} (c : downPaths μ k) (i : Fin (k+1)) :
    (c.1 i).cells.card + i.val = μ.cells.card := by
  induction i using Fin.induction with
  | zero => simp [c.2.1]
  | succ i ih =>
    have h := (c.2.2 i).2
    simpa only [Fin.val_succ,← ih,Fin.val_castSucc,h] using
      (show (c.val i.succ).cells.card + (i.val+1) = ((c.val i.succ).cells.card+1) + i.val by omega)

theorem path_le_start {μ k} (c : downPaths μ k) (i : Fin (k+1)) : c.1 i ≤ μ := by
  simpa only [c.2.1] using path_antitone c (show (0 : Fin (k+1)) ≤ i by simp)

def complementPaths (a b k : ℕ) : downPaths (box a b) k ≃ upPaths a b k where
  toFun c := ⟨fun i => complement a b (c.1 i),
    fun _ _ h => complement_antitone a b (path_antitone c h),fun i => by
      refine ⟨complement_le _ _ _,?_⟩
      rw [card_complement (path_le_start c i)]
      have h := area_time c i
      rw [card_box] at h
      omega⟩
  invFun c := ⟨fun i => complement a b (c.1 i),by
    constructor
    · have h := (c.2.2 0).2
      have h0 : c.1 0 = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp h)
      simp [h0]
    · intro i
      have mono := c.2.1 (Fin.castSucc_le_succ i)
      refine ⟨complement_antitone a b mono,?_⟩
      rw [card_complement (c.2.2 i.castSucc).1,card_complement (c.2.2 i.succ).1,
          (c.2.2 i.castSucc).2,(c.2.2 i.succ).2]
      have h := Finset.card_le_card ((c.2.2 i.succ).1 : (c.1 i.succ).cells ⊆ (box a b).cells)
      rw [(c.2.2 i.succ).2,card_box,Fin.val_succ] at h
      simp only [Fin.val_succ,Fin.val_castSucc]; omega⟩
  left_inv c := Subtype.ext (funext fun i => complement_complement (path_le_start c i))
  right_inv c := Subtype.ext (funext fun i => complement_complement (c.2.2 i).1)

theorem down_box (a b k : ℕ) : down (box a b) k = (upPaths a b k).ncard :=
  Nat.card_congr (complementPaths a b k)

theorem finite_upPaths (a b k : ℕ) : (upPaths a b k).Finite := by
  haveI : Finite (downPaths (box a b) k) := finite_downPaths _ _
  exact Finite.of_equiv _ (complementPaths a b k)

theorem coord_lt_card {μ : YoungDiagram} {x : ℕ × ℕ} (h : x ∈ μ) :
    x.1 < μ.cells.card ∧ x.2 < μ.cells.card := by
  have inc : box (x.1+1) (x.2+1) ≤ μ := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_box.mp hy
    exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_of_lt_succ h₁,Nat.le_of_lt_succ h₂⟩) h
  have size := Finset.card_le_card (show (box _ _).cells ⊆ μ.cells from inc)
  rw [card_box] at size
  have e₁ := Nat.le_mul_of_pos_right (x.1+1) (Nat.succ_pos x.2)
  have e₂ := Nat.le_mul_of_pos_left (x.2+1) (Nat.succ_pos x.1)
  exact ⟨e₁.trans size,e₂.trans size⟩

theorem up_subset {a b c d k : ℕ} (hc : k ≤ c) (hd : k ≤ d) :
    upPaths a b k ⊆ upPaths c d k := by
  rintro chain ⟨mon,cond⟩
  refine ⟨mon,fun i => ⟨?_,(cond i).2⟩⟩
  intro x hx
  obtain ⟨hh,ww⟩ := coord_lt_card hx
  rw [(cond i).2] at hh ww
  have := i.isLt
  exact mem_box.mpr ⟨by omega,by omega⟩

theorem down_box_gap {a b c d : ℕ} (hc : a < c) (hd : a < d) :
    down (box a b) (a+1) < down (box c d) (a+1) := by
  rw [down_box,down_box]
  apply Set.ncard_lt_ncard _ (finite_upPaths _ _ _)
  apply ssubset_of_subset_of_ne (up_subset hc hd)
  intro e
  let col (i : Fin ((a+1)+1)) : YoungDiagram := box i.val 1
  have h : col ∈ upPaths c d (a+1) := by
    constructor
    · intro i j hij x hx
      exact mem_box.mpr ⟨(mem_box.mp hx).1.trans_le hij,(mem_box.mp hx).2⟩
    · intro i
      refine ⟨?_,by simp [col]⟩
      intro x hx
      obtain ⟨hi,hj⟩ := mem_box.mp hx
      exact mem_box.mpr ⟨hi.trans_le (by have := i.isLt; omega),by omega⟩
  rw [← e] at h
  have inc := (h.2 (Fin.last (a+1))).1
  have hp : (a,0) ∈ col (Fin.last (a+1)) := mem_box.mpr ⟨by simp,by simp⟩
  exact (Nat.lt_irrefl a) (mem_box.mp (inc hp)).1

end YoungCensus

namespace YoungCensus

theorem box_transpose (a b : ℕ) : (box a b).transpose = box b a := by
  apply SetLike.ext
  intro x
  simp [and_comm]

def transposePaths (μ : YoungDiagram) (k : ℕ) : downPaths μ k ≃ downPaths μ.transpose k where
  toFun c := ⟨fun i => (c.1 i).transpose,by
    constructor
    · simp [c.2.1]
    · intro i
      exact ⟨YoungDiagram.transpose_mono (c.2.2 i).1, by
        simpa [YoungDiagram.transpose] using (c.2.2 i).2⟩⟩
  invFun c := ⟨fun i => (c.1 i).transpose,by
    constructor
    · simp [c.2.1]
    · intro i
      exact ⟨YoungDiagram.transpose_mono (c.2.2 i).1, by
        simpa [YoungDiagram.transpose] using (c.2.2 i).2⟩⟩
  left_inv c := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)
  right_inv c := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)

theorem down_transpose (μ : YoungDiagram) (k : ℕ) : down μ.transpose k = down μ k :=
  Nat.card_congr (transposePaths μ k).symm

theorem sorted_box {μ : YoungDiagram} (h : down μ 1 ≤ 1) :
    ∃ a b, a ≤ b ∧ (μ = box a b ∨ μ = (box a b).transpose) := by
  obtain ⟨a,b,rfl⟩ := box_of_few_corners μ h
  rcases le_total a b with hab | hba
  · exact ⟨a,b,hab,Or.inl rfl⟩
  · exact ⟨b,a,hba,Or.inr (box_transpose _ _).symm⟩

theorem box_parameters {μ : YoungDiagram} {a b : ℕ}
    (h : μ = box a b ∨ μ = (box a b).transpose) :
    μ.cells.card = a*b ∧ ∀ k, down μ k = down (box a b) k := by
  rcases h with rfl | rfl
  · simp
  · exact ⟨by rw [box_transpose,card_box,Nat.mul_comm], down_transpose _⟩

theorem rectangle_census {μ ν : YoungDiagram} {n : ℕ} (hm : μ.cells.card = n)
    (hn : ν.cells.card = n) (hm1 : down μ 1 ≤ 1) (hn1 : down ν 1 ≤ 1)
    (code : Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (down μ)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (down ν))) :
    ν = μ ∨ ν = μ.transpose := by
  obtain ⟨a,b,hab,em⟩ := sorted_box hm1
  obtain ⟨c,d,hcd,en⟩ := sorted_box hn1
  obtain ⟨pm,dm⟩ := box_parameters em
  obtain ⟨pn,dn⟩ := box_parameters en
  rw [hm] at pm
  rw [hn] at pn
  have eqk := down_eq_of_code hm hn code
  by_cases zero : n = 0
  · exact Or.inl (YoungDiagram.ext ((Finset.card_eq_zero.mp (hn.trans zero)).trans
      (Finset.card_eq_zero.mp (hm.trans zero)).symm))
  have apos : 0 < a := Nat.pos_of_ne_zero (fun ha => by simp [ha] at pm; omega)
  have cpos : 0 < c := Nat.pos_of_ne_zero (fun hc => by simp [hc] at pn; omega)
  have an : a ≤ n := pm ▸ Nat.le_mul_of_pos_right _ (apos.trans_le hab)
  have cn : c ≤ n := pn ▸ Nat.le_mul_of_pos_right _ (cpos.trans_le hcd)
  have ac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · have impossible := down_box_gap (b := b) h (h.trans_le hcd)
      rw [← dm,← dn,eqk _ (by omega)] at impossible
      exact False.elim (lt_irrefl _ impossible)
    · exact h
    · have impossible := down_box_gap (b := d) h (h.trans_le hab)
      rw [← dn,← dm,eqk _ (by omega)] at impossible
      exact False.elim (lt_irrefl _ impossible)
  subst c
  have bd := Nat.eq_of_mul_eq_mul_left apos (pm.symm.trans pn)
  subst d
  rcases em with rfl | rfl <;> rcases en with rfl | rfl <;> simp

end YoungCensus

theorem OMA.solution : OMA.R_mo_444983_R1.H2 := by
  intro n μ ν hm hn hm1 hn1 code
  exact YoungCensus.rectangle_census hm hn hm1 hn1 code
