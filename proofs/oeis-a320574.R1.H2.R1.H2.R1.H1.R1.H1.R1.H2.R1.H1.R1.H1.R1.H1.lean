import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1


-- Credit: @mathceo
noncomputable section
namespace H2SmallSwap

def colors {n : ℕ} (f : Fin n → Fin n) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ)-p.2)^2 + ((f p.1 : ℤ)-f p.2)^2)

abbrev gain {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) : Prop :=
  4 ≤ (colors (fun i => f (Equiv.swap x y i)) \ colors f).card

def AtSize (n : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm = σ →
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧ gain σ x y

theorem central {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin n) :
    σ i.rev = (σ i).rev := by
  have e := DFunLike.congr_fun h i.rev
  change (σ i.rev.rev).rev = σ i.rev at e
  rw [Fin.rev_rev] at e
  exact e.symm

theorem central_mid {m : ℕ} (σ : Equiv.Perm (Fin (2*m+1)))
    (h : Fin.revPerm*σ*Fin.revPerm=σ) (i : Fin (2*m+1)) (hi : i.val=m) :
    σ i=i := by
  have self : i.rev=i := by apply Fin.ext; rw [Fin.val_rev,hi]; omega
  have eq := central h i
  rw [self] at eq
  have ev := congrArg Fin.val eq
  rw [Fin.val_rev] at ev
  apply Fin.ext
  rw [hi]
  omega

end H2SmallSwap
end

noncomputable section
namespace H2PartialSound
open Finset H2SmallSwap

abbrev Successful {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  ∃ x y : Fin n, x≠y ∧
    (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧ gain p x y

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (r c i : Fin n) : ℤ :=
  ((r:ℤ)-i)^2+((c:ℤ)-p i)^2

private theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (r c i : Fin n)
    (avoidRow : i≠r) (avoidCol : p i≠c) :
    view p r c i ∈ colors (fun j => p (Equiv.swap r (p.symm c) j)) := by
  have avoidOther : i ≠ p.symm c := by
    intro e
    exact avoidCol (by rw [e,p.apply_symm_apply])
  have keep : p (Equiv.swap r (p.symm c) i)=p i := by
    rw [Equiv.swap_apply_of_ne_of_ne avoidRow avoidOther]
  have newAt : p (Equiv.swap r (p.symm c) r)=c := by
    rw [Equiv.swap_apply_left,p.apply_symm_apply]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne avoidRow with h | h
  · refine ⟨(i,r), mem_filter.mpr ⟨mem_univ _,h⟩, ?_⟩
    change ((i:ℤ)-r)^2+(p (Equiv.swap r (p.symm c) i)- (p (Equiv.swap r (p.symm c) r):ℤ))^2=_
    rw [keep,newAt]
    unfold view
    ring
  · refine ⟨(r,i), mem_filter.mpr ⟨mem_univ _,h⟩, ?_⟩
    change ((r:ℤ)-i)^2+(p (Equiv.swap r (p.symm c) r)- (p (Equiv.swap r (p.symm c) i):ℤ))^2=_
    rw [newAt,keep]
    rfl

/-- Four absent labels witnessed by assigned rooks force the mirror column
    in every hypothetical counterexample extending this partial board. -/
theorem forced_cell {n : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (bad : ¬Successful p) (r c : Fin n)
    (rowPair : r.rev≠r) (colPair : c.rev≠c)
    (anchors : Finset (Fin n)) (avoid : ∀ i∈anchors, i≠r ∧ p i≠c)
    (four : 4 ≤ (anchors.image (view p r c) \ colors p).card) :
    p r = c.rev := by
  let y := p.symm c
  have py : p y=c := p.apply_symm_apply c
  have gained : gain p r y := by
    apply four.trans
    apply card_le_card
    intro q hq
    obtain ⟨hq,old⟩ := mem_sdiff.mp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_sdiff.mpr ⟨visible p r c i (avoid i hi).1 (avoid i hi).2,old⟩
  have different : r≠y := by
    intro eq
    rw [←eq] at gained
    simp [gain] at gained
  have otherPair : y.rev≠y := by
    intro eq
    have ec := central turn y
    rw [eq,py] at ec
    exact colPair ec.symm
  by_contra hn
  have cross : r.rev≠y := by
    intro eq
    have ec := central turn r
    rw [eq,py] at ec
    have ec' := congrArg Fin.rev ec
    exact hn (by simpa using ec'.symm)
  have cross' : y.rev≠r := by
    intro eq
    have eq' := congrArg Fin.rev eq
    exact cross (by simpa using eq'.symm)
  apply bad
  refine ⟨r,y,different,?_,gained⟩
  rintro i (rfl | rfl) (h | h)
  · exact rowPair h
  · exact cross h
  · exact cross' h
  · exact otherPair h

theorem visible_at_swapped {n : ℕ} (p : Equiv.Perm (Fin n)) (r y i : Fin n)
    (avoidRow : i≠r) (avoidOther : i≠y) :
    view p r (p y) i ∈ colors (fun j => p (Equiv.swap r y j)) := by
  simpa only [p.symm_apply_apply] using visible p r (p y) i avoidRow (p.injective.ne avoidOther)

end H2PartialSound
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

abbrev Point (n : ℕ) := Fin n × Fin n

structure Partial (n : ℕ) where
  known : Finset (Point n)
  freeRows : Finset (Fin n)
  freeCols : Finset (Fin n)

/-- The three value sets may be conservative. Each stored rook is genuine. -/
structure Extends {n : ℕ} (b : Partial n) (p : Equiv.Perm (Fin n)) : Prop where
  correct : ∀ t ∈ b.known, p t.1=t.2
  covers : ∀ r : Fin n, (r,p r)∈b.known ∨ r∈b.freeRows ∧ p r∈b.freeCols

def gap {n : ℕ} (u v : Fin n) : ℕ := u.val-v.val+(v.val-u.val)

private theorem gap_sym {n : ℕ} (u v : Fin n) : gap u v=gap v u := by
  unfold gap
  omega

private theorem gap_square {n : ℕ} (u v : Fin n) :
    ((u:ℤ)-v)^2=((gap u v:ℕ):ℤ)^2 := by
  rcases le_total u.val v.val with h|h
  · have eq : (gap u v:ℤ)=(v:ℤ)-u := by unfold gap;omega
    rw [eq]
    ring
  · have eq : (gap u v:ℤ)=(u:ℤ)-v := by unfold gap;omega
    rw [eq]

def gapsTo {n : ℕ} (v : Fin n) (free : Finset (Fin n)) : Finset ℕ :=
  free.image (gap v)

def freeGaps {n : ℕ} (free : Finset (Fin n)) (opposite : Bool) : Finset ℕ :=
  ((free ×ˢ free).filter (fun t => t.1≠t.2 ∧ decide (t.1.rev=t.2)=opposite)).image
    (fun t => gap t.1 t.2)

abbrev gapSet (_n : ℕ) := ℕ → ℕ → Prop

/-- The four kinds of inclusions checked by the fast partial-board search.
    This interface also accepts a larger table of allowed leg pairs. -/
structure Upper {n : ℕ} (b : Partial n) (allows : gapSet n) : Prop where
  both : ∀ x∈b.known, ∀ y∈b.known, x.1≠y.1 → allows (gap x.1 y.1) (gap x.2 y.2)
  one : ∀ x∈b.known, ∀ a∈gapsTo x.1 b.freeRows, ∀ d∈gapsTo x.2 b.freeCols, allows a d
  none : ∀ op : Bool, ∀ a∈freeGaps b.freeRows op, ∀ d∈freeGaps b.freeCols op, allows a d

private theorem in_free {n : ℕ} (f : Finset (Fin n)) (i j : Fin n)
    (hi : i∈f) (hj : j∈f) (ne : i≠j) :
    gap i j ∈ freeGaps f (decide (i.rev=j)) := by
  apply mem_image.mpr
  exact ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ne,rfl⟩,rfl⟩

theorem old_legs {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p)
    {allows : gapSet n} (upper : Upper b allows) (i j : Fin n) (ne : i≠j) :
    allows (gap i j) (gap (p i) (p j)) := by
  rcases ext.covers i with hi | ⟨hi,ci⟩ <;> rcases ext.covers j with hj | ⟨hj,cj⟩
  · exact upper.both (i,p i) hi (j,p j) hj ne
  · exact upper.one (i,p i) hi _ (mem_image_of_mem _ hj) _ (mem_image_of_mem _ cj)
  · rw [gap_sym i j,gap_sym (p i) (p j)]
    exact upper.one (j,p j) hj _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ ci)
  · have op : decide (i.rev=j) = decide ((p i).rev=p j) := by
      rw [←central turn i]
      simp
    apply upper.none (decide (i.rev=j)) _ (in_free b.freeRows i j hi hj ne) _
    rw [op]
    exact in_free b.freeCols (p i) (p j) ci cj (p.injective.ne ne)

def admitted {n : ℕ} (allows : gapSet n) (q : ℤ) : Prop :=
  ∃ a d : Fin n, allows a.val d.val ∧ q=(a.val:ℤ)^2+(d.val:ℤ)^2

private theorem gap_lt {n : ℕ} (u v : Fin n) : gap u v< n := by
  have hu := u.isLt
  have hv := v.isLt
  unfold gap
  omega

theorem old_admitted {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p)
    {allows : gapSet n} (upper : Upper b allows) {q : ℤ} (old : q∈colors p) :
    admitted allows q := by
  obtain ⟨⟨i,j⟩,ij,he⟩ := mem_image.mp old
  have ne : i≠j := ((mem_filter.mp ij).2 : i< j).ne
  refine ⟨⟨_,gap_lt i j⟩,⟨_,gap_lt (p i) (p j)⟩,old_legs ext turn upper i j ne, ?_⟩
  change ((i:ℤ)-j)^2+((p i:ℤ)-p j)^2=q at he
  rw [gap_square,gap_square] at he
  exact he.symm

def cellValue {n : ℕ} (r c : Fin n) (t : Point n) :=
  ((r:ℤ)-t.1)^2+((c:ℤ)-t.2)^2

def pins {n : ℕ} (b : Partial n) (r c : Fin n) :=
  b.known.filter fun t => t.1≠r ∧ t.2≠c

def measurements {n : ℕ} (b : Partial n) (r c : Fin n) :=
  (pins b r c).image (cellValue r c)

/-- A list of four known, distinct, absent measurements gives exactly the
    forced assignment r ↦ rev c in the C++ branching algorithm. -/
theorem forced {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p) (bad : ¬Successful p)
    {allows : gapSet n} (upper : Upper b allows) (r c : Fin n)
    (rPair : r.rev≠r) (cPair : c.rev≠c) (fresh : Finset ℤ)
    (seen : fresh⊆measurements b r c) (absent : ∀ q∈fresh, ¬admitted allows q)
    (four : 4≤ fresh.card) : p r=c.rev := by
  let anchors := (pins b r c).image Prod.fst
  have safe (i : Fin n) (hi : i∈anchors) : i≠r ∧ p i≠c := by
    obtain ⟨t,ht,tx⟩ := mem_image.mp hi
    obtain ⟨known,row,col⟩ := mem_filter.mp ht
    rw [←tx,ext.correct t known]
    exact ⟨row,col⟩
  apply forced_cell p turn bad r c rPair cPair anchors safe
  apply four.trans
  apply card_le_card
  intro q hq
  obtain ⟨t,ht,he⟩ := mem_image.mp (seen hq)
  have know := (mem_filter.mp ht).1
  apply mem_sdiff.mpr
  refine ⟨mem_image.mpr ⟨t.1, mem_image_of_mem _ ht,?_⟩,fun old => absent q hq (old_admitted ext turn upper old)⟩
  simpa only [view,ext.correct t know,cellValue] using he

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

/-- Each coordinate of a pair is an absolute difference. The last two
    products distinguish free pairs belonging to one orbit and two orbits. -/
def offsets {n : ℕ} (b : Partial n) : Finset (ℕ×ℕ) :=
  ((b.known ×ˢ b.known).image
      (fun t => (gap t.1.1 t.2.1, gap t.1.2 t.2.2))) ∪
  (b.known.biUnion fun t => gapsTo t.1 b.freeRows ×ˢ gapsTo t.2 b.freeCols) ∪
  (freeGaps b.freeRows false ×ˢ freeGaps b.freeCols false) ∪
  (freeGaps b.freeRows true ×ˢ freeGaps b.freeCols true)

theorem offsets_upper {n : ℕ} (b : Partial n) :
    Upper b (fun a d => (a,d)∈offsets b) := by
  constructor
  · intro x hx y hy _
    apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  · intro x hx a ha d hd
    apply mem_union_left
    apply mem_union_left
    apply mem_union_right
    exact mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨ha,hd⟩⟩
  · rintro (_|_) a ha d hd
    · apply mem_union_left
      apply mem_union_right
      exact mem_product.mpr ⟨ha,hd⟩
    · apply mem_union_right
      exact mem_product.mpr ⟨ha,hd⟩

def shadow {n : ℕ} (b : Partial n) : Finset ℤ :=
  (offsets b).image (fun z => (z.1:ℤ)^2+(z.2:ℤ)^2)

theorem shadow_covers {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    colors p⊆shadow b := by
  intro q hq
  obtain ⟨a,d,allowed,eq⟩ := old_admitted ext turn (offsets_upper b) hq
  exact mem_image.mpr ⟨(a.val,d.val),allowed,eq.symm⟩

/-- A purely numerical check at the partial board supplies the forced image
    uniformly for every half-turn-symmetric completion. -/
theorem shadow_forces {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p) (bad : ¬Successful p)
    (r c : Fin n) (rPair : r.rev≠r) (cPair : c.rev≠c)
    (four : 4≤(measurements b r c \ shadow b).card) : p r=c.rev := by
  let fresh := measurements b r c \ shadow b
  apply forced ext turn bad (offsets_upper b) r c rPair cPair fresh sdiff_subset _ four
  intro q hq admitted
  obtain ⟨a,d,allowed,eq⟩ := admitted
  apply (mem_sdiff.mp hq).2
  exact mem_image.mpr ⟨(a.val,d.val),allowed,eq.symm⟩

theorem conflicting_row {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (r c y : Fin n) (rPair : r.rev≠r) (cPair : c.rev≠c)
    (known : (r,y)∈b.known) (different : y≠c.rev)
    (four : 4≤(measurements b r c \ shadow b).card) : Successful p := by
  by_contra bad
  have prev : p r=y := ext.correct (r,y) known
  exact different (prev.symm.trans (shadow_forces ext turn bad r c rPair cPair four))

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

def assign {n : ℕ} (b : Partial n) (r c : Fin n) : Partial n where
  known := insert (r.rev,c.rev) (insert (r,c) b.known)
  freeRows := (b.freeRows.erase r).erase r.rev
  freeCols := (b.freeCols.erase c).erase c.rev

theorem extends_assign {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (r c : Fin n) (matchAt : p r=c) : Extends (assign b r c) p := by
  have mirror : p r.rev=c.rev := by rw [H2SmallSwap.central turn,matchAt]
  constructor
  · intro t ht
    rcases mem_insert.mp ht with a|h
    · subst t
      exact mirror
    rcases mem_insert.mp h with a|h
    · subst t
      exact matchAt
    exact ext.correct t h
  · intro i
    by_cases hi : i=r
    · subst i
      left
      simp [assign,matchAt]
    by_cases hr : i=r.rev
    · subst i
      left
      simp [assign,mirror]
    rcases ext.covers i with h | ⟨hf,hc⟩
    · left
      exact mem_insert_of_mem (mem_insert_of_mem h)
    · right
      have ne : p i≠c := by rw [←matchAt]; exact p.injective.ne hi
      have nr : p i≠c.rev := by rw [←mirror]; exact p.injective.ne hr
      exact ⟨mem_erase.mpr ⟨hr,mem_erase.mpr ⟨hi,hf⟩⟩,
        mem_erase.mpr ⟨nr,mem_erase.mpr ⟨ne,hc⟩⟩⟩

def Closes {n : ℕ} (b : Partial n) : Prop :=
  ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p → Extends b p → Successful p

theorem branch_row {n : ℕ} {b : Partial n} (r : Fin n)
    (unknown : ∀ c : Fin n, (r,c)∉b.known)
    (branches : ∀ c∈b.freeCols, Closes (assign b r c)) : Closes b := by
  intro p turn ext
  rcases ext.covers r with h | ⟨_,free⟩
  · exact False.elim (unknown (p r) h)
  exact branches (p r) free p turn (extends_assign ext turn r (p r) rfl)

theorem branch_col {n : ℕ} {b : Partial n} (c : Fin n)
    (unknown : ∀ r : Fin n, (r,c)∉b.known)
    (branches : ∀ r∈b.freeRows, Closes (assign b r c)) : Closes b := by
  intro p turn ext
  let r := p.symm c
  have equal : p r=c := p.apply_symm_apply c
  rcases ext.covers r with h | ⟨free,_⟩
  · rw [equal] at h
    exact False.elim (unknown r h)
  exact branches r free p turn (extends_assign ext turn r c equal)

theorem forced_branch {n : ℕ} {b : Partial n} (r c : Fin n)
    (rPair : r.rev≠r) (cPair : c.rev≠c)
    (four : 4≤(measurements b r c \ shadow b).card)
    (branch : Closes (assign b r c.rev)) : Closes b := by
  intro p turn ext
  by_contra bad
  have eq := shadow_forces ext turn bad r c rPair cPair four
  exact bad (branch p turn (extends_assign ext turn r c.rev eq))

def blank (n : ℕ) : Partial n where
  known := ∅
  freeRows := univ
  freeCols := univ

theorem from_blank {n : ℕ} (done : Closes (blank n)) : AtSize n := by
  intro p turn
  apply done p turn
  constructor
  · simp [blank]
  · intro i
    right
    simp [blank]

theorem from_odd_center {m : ℕ} (i : Fin (2*m+1)) (mid : i.val=m)
    (done : Closes (assign (blank (2*m+1)) i i)) : AtSize (2*m+1) := by
  apply from_blank
  intro p turn ext
  exact done p turn (extends_assign ext turn i i (central_mid p turn i mid))

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

private theorem seen_after {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (x y : Fin n) :
    measurements b x (p y) ⊆ colors (fun j => p (Equiv.swap x y j)) := by
  intro q hq
  obtain ⟨a,h,he⟩ := mem_image.mp hq
  obtain ⟨known,row,col⟩ := mem_filter.mp h
  have equal := ext.correct a known
  have other : a.1≠y := by intro hi; apply col; rw [←equal,hi]
  have hv := visible_at_swapped p x y a.1 row other
  have eq : view p x (p y) a.1=q := by simpa only [view,equal,cellValue] using he
  rw [eq] at hv
  exact hv

def testSwap {n : ℕ} (b : Partial n) (x y : Fin n) : Bool :=
  decide (x≠y ∧ (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
    ∃ u v : Fin n, (x,u)∈b.known ∧ (y,v)∈b.known ∧
      4≤((measurements b x v ∪ measurements b y u) \ shadow b).card)

theorem testSwap_sound {n : ℕ} {b : Partial n} (x y : Fin n)
    (cert : testSwap b x y=true) : Closes b := by
  obtain ⟨ne,legal,u,v,hu,hv,four⟩ := of_decide_eq_true cert
  intro p turn ext
  have px : p x=u := ext.correct (x,u) hu
  have py : p y=v := ext.correct (y,v) hv
  refine ⟨x,y,ne,legal,four.trans (card_le_card ?_)⟩
  intro q hq
  obtain ⟨seen,absent⟩ := mem_sdiff.mp hq
  apply mem_sdiff.mpr
  refine ⟨?_,fun old => absent (shadow_covers ext turn old)⟩
  rcases mem_union.mp seen with h|h
  · apply seen_after ext x y
    rwa [py]
  · rw [Equiv.swap_comm x y]
    apply seen_after ext y x
    rwa [px]

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

/-- Children are indexed by the chosen column or row. A missing branch is
    rejected. An explicit bound on recursion rejects cyclic certificates. -/
inductive Step (n : ℕ)
  | row (r : Fin n) (children : Array ℕ)
  | col (c : Fin n) (children : Array ℕ)
  | force (r c : Fin n) (child : ℕ)
  | blocked (r c : Fin n)
  | clash (r c s t : Fin n)
  | swap (x y : Fin n)

def testFour {n : ℕ} (b : Partial n) (r c : Fin n) : Bool :=
  decide (r.rev≠r ∧ c.rev≠c ∧ 4≤(measurements b r c \ shadow b).card)

def blocked {n : ℕ} (b : Partial n) (r c : Fin n) : Prop :=
  ∃ z∈b.known, (z.1=r ∧ z.2≠c) ∨ (z.2=c ∧ z.1≠r)

private instance {n : ℕ} (b : Partial n) (r c : Fin n) : Decidable (blocked b r c) := by
  unfold blocked
  infer_instance

private theorem not_blocked {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (r c : Fin n) (equal : p r=c) : ¬ blocked b r c := by
  rintro ⟨z,hz,h|h⟩
  · have known := ext.correct z hz
    rw [h.1,equal] at known
    exact h.2 known.symm
  · apply h.2
    apply p.injective
    rw [ext.correct z hz,h.1,equal]

private theorem four_eq {n : ℕ} {b : Partial n} {p : Equiv.Perm (Fin n)}
    (ext : Extends b p) (turn : Fin.revPerm*p*Fin.revPerm=p) (bad : ¬ Successful p)
    {r c : Fin n} (ok : testFour b r c=true) : p r=c.rev := by
  obtain ⟨rPair,cPair,hn⟩ := of_decide_eq_true ok
  exact shadow_forces ext turn bad r c rPair cPair hn

def verify {n : ℕ} (steps : Array (Step n)) : ℕ → Partial n → ℕ → Bool
  | 0,_,_ => false
  | fuel+1,b,idx =>
    match steps[idx]? with
    | none => false
    | some (.row r children) =>
      decide (∀ c : Fin n, (r,c)∉b.known) &&
      (List.finRange n).all (fun c =>
        if c∈b.freeCols then
          match children[c.val]? with
          | none => false
          | some child => verify steps fuel (assign b r c) child
        else true)
    | some (.col c children) =>
      decide (∀ r : Fin n, (r,c)∉b.known) &&
      (List.finRange n).all (fun r =>
        if r∈b.freeRows then
          match children[r.val]? with
          | none => false
          | some child => verify steps fuel (assign b r c) child
        else true)
    | some (.force r c child) => testFour b r c && verify steps fuel (assign b r c.rev) child
    | some (.blocked r c) => testFour b r c && decide (blocked b r c.rev)
    | some (.clash r c s t) => testFour b r c && testFour b s t &&
      decide (blocked (assign b r c.rev) s t.rev)
    | some (.swap x y) => testSwap b x y

theorem verify_sound {n : ℕ} (steps : Array (Step n)) (fuel : ℕ) (b : Partial n) (idx : ℕ)
    (cert : verify steps fuel b idx=true) : Closes b := by
  induction fuel generalizing b idx with
  | zero => simp [verify] at cert
  | succ fuel ih =>
    cases node : steps[idx]? with
    | none => simp [verify,node] at cert
    | some s =>
      cases s with
      | row r kids =>
        simp only [verify,node,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
        apply branch_row r cert.1
        intro c hc
        have h := cert.2 c (List.mem_finRange c)
        simp only [if_pos hc] at h
        cases link : kids[c.val]? with
        | none => simp [link] at h
        | some child => exact ih _ child (by simpa [link] using h)
      | col c kids =>
        simp only [verify,node,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
        apply branch_col c cert.1
        intro r hr
        have h := cert.2 r (List.mem_finRange r)
        simp only [if_pos hr] at h
        cases link : kids[r.val]? with
        | none => simp [link] at h
        | some child => exact ih _ child (by simpa [link] using h)
      | force r c child =>
        simp only [verify,node,Bool.and_eq_true] at cert
        obtain ⟨hr,hc,h4⟩ := of_decide_eq_true cert.1
        exact forced_branch r c hr hc h4 (ih _ child cert.2)
      | blocked r c =>
        simp only [verify,node,Bool.and_eq_true,decide_eq_true_eq] at cert
        intro p turn ext
        by_contra bad
        exact not_blocked ext r _ (four_eq ext turn bad cert.1) cert.2
      | clash r c s t =>
        simp only [verify,node,Bool.and_eq_true,decide_eq_true_eq] at cert
        intro p turn ext
        by_contra bad
        have eq := four_eq ext turn bad cert.1.1
        have ext' := extends_assign ext turn r c.rev eq
        exact not_blocked ext' s _ (four_eq ext turn bad cert.1.2) cert.2
      | swap x y =>
        exact testSwap_sound x y (by simpa only [verify,node] using cert)

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

/-- Every offset allowed by the partial board must have its norm in `old`.
    The proposed mask may have additional bits set. -/
def MaskCovers {n : ℕ} (b : Partial n) (old : ℕ) : Prop :=
  (∀ x∈b.known, ∀ y∈b.known,
    old.testBit ((gap x.1 y.1)^2+(gap x.2 y.2)^2) = true) ∧
  (∀ x∈b.known, ∀ a∈gapsTo x.1 b.freeRows, ∀ d∈gapsTo x.2 b.freeCols,
    old.testBit (a^2+d^2) = true) ∧
  (∀ op : Bool, ∀ a∈freeGaps b.freeRows op, ∀ d∈freeGaps b.freeCols op,
    old.testBit (a^2+d^2) = true)

instance {n : ℕ} (b : Partial n) (old : ℕ) : Decidable (MaskCovers b old) := by
  unfold MaskCovers
  infer_instance

theorem mask_covers_shadow {n : ℕ} {b : Partial n} {old : ℕ} (ok : MaskCovers b old)
    {q : ℤ} (hq : q∈shadow b) : old.testBit q.toNat = true := by
  obtain ⟨⟨a,d⟩,legs,rfl⟩ := mem_image.mp hq
  have cast : ((a:ℤ)^2+(d:ℤ)^2).toNat=a^2+d^2 := by
    exact_mod_cast (Int.toNat_natCast (a^2+d^2))
  change old.testBit (((a:ℤ)^2+(d:ℤ)^2).toNat) = true
  rw [cast]
  rcases mem_union.mp legs with first|opposite
  · rcases mem_union.mp first with first|plain
    · rcases mem_union.mp first with pair|one
      · obtain ⟨⟨x,y⟩,mem,legsEq⟩ := mem_image.mp pair
        obtain ⟨hx,hy⟩ := mem_product.mp mem
        cases legsEq
        exact ok.1 x hx y hy
      · obtain ⟨x,hx,hg⟩ := mem_biUnion.mp one
        obtain ⟨hr,hc⟩ := mem_product.mp hg
        exact ok.2.1 x hx a hr d hc
    · obtain ⟨hr,hc⟩ := mem_product.mp plain
      exact ok.2.2 false a hr d hc
  · obtain ⟨hr,hc⟩ := mem_product.mp opposite
    exact ok.2.2 true a hr d hc

def missed (old : ℕ) (seen : Finset ℤ) : Finset ℤ :=
  seen.filter fun q => old.testBit q.toNat = false

private theorem missed_le {n : ℕ} {b : Partial n} {old : ℕ} (ok : MaskCovers b old)
    (seen : Finset ℤ) : (missed old seen).card ≤ (seen \ shadow b).card := by
  apply card_le_card
  intro q hq
  obtain ⟨observed,absent⟩ := mem_filter.mp hq
  exact mem_sdiff.mpr ⟨observed,fun hz => Bool.noConfusion (absent.symm.trans (mask_covers_shadow ok hz))⟩

def maskFour {n : ℕ} (b : Partial n) (old : ℕ) (r c : Fin n) : Bool :=
  decide (r.rev≠r ∧ c.rev≠c ∧ 4≤(missed old (measurements b r c)).card)

theorem maskFour_sound {n : ℕ} {b : Partial n} {old : ℕ} (ok : MaskCovers b old)
    (r c : Fin n) (hit : maskFour b old r c=true) : testFour b r c=true := by
  obtain ⟨hr,hc,four⟩ := of_decide_eq_true hit
  apply decide_eq_true
  exact ⟨hr,hc,four.trans (missed_le ok _)⟩

def maskSwap {n : ℕ} (b : Partial n) (old : ℕ) (x y u v : Fin n) : Bool :=
  decide (x≠y ∧ (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
    (x,u)∈b.known ∧ (y,v)∈b.known ∧
    4≤(missed old (measurements b x v ∪ measurements b y u)).card)

theorem maskSwap_sound {n : ℕ} {b : Partial n} {old : ℕ} (ok : MaskCovers b old)
    (x y u v : Fin n) (hit : maskSwap b old x y u v=true) : testSwap b x y=true := by
  obtain ⟨ne,legal,hx,hy,four⟩ := of_decide_eq_true hit
  apply decide_eq_true
  exact ⟨ne,legal,u,v,hx,hy,four.trans (missed_le ok _)⟩

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

structure MaskHint (n : ℕ) where
  old : ℕ
  colX : Fin n
  colY : Fin n

def hintedFour {n : ℕ} (hints : Array (MaskHint n)) (idx : ℕ) (b : Partial n) (r c : Fin n) : Bool :=
  match hints[idx]? with
  | none => false
  | some h => decide (MaskCovers b h.old) && maskFour b h.old r c

def hintedSwap {n : ℕ} (hints : Array (MaskHint n)) (idx : ℕ) (b : Partial n) (x y : Fin n) : Bool :=
  match hints[idx]? with
  | none => false
  | some h => decide (MaskCovers b h.old) && maskSwap b h.old x y h.colX h.colY

private theorem H2MaskedReplay_four_test {n : ℕ} (hints : Array (MaskHint n)) (idx : ℕ) (b : Partial n) (r c : Fin n)
    (hit : hintedFour hints idx b r c=true) : testFour b r c=true := by
  cases e : hints[idx]? with
  | none => simp [hintedFour,e] at hit
  | some h =>
    simp only [hintedFour,e,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact maskFour_sound hit.1 r c hit.2

private theorem H2MaskedReplay_swap_test {n : ℕ} (hints : Array (MaskHint n)) (idx : ℕ) (b : Partial n) (x y : Fin n)
    (hit : hintedSwap hints idx b x y=true) : testSwap b x y=true := by
  cases e : hints[idx]? with
  | none => simp [hintedSwap,e] at hit
  | some h =>
    simp only [hintedSwap,e,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact maskSwap_sound hit.1 x y h.colX h.colY hit.2

def verifyMasks {n : ℕ} (steps : Array (Step n)) (hints : Array (MaskHint n)) : ℕ → Partial n → ℕ → Bool
  | 0,_,_ => false
  | fuel+1,b,idx =>
    match steps[idx]? with
    | none => false
    | some (.row r children) =>
      decide (∀ c : Fin n, (r,c)∉b.known) &&
      (List.finRange n).all (fun c =>
        if c∈b.freeCols then
          match children[c.val]? with
          | none => false
          | some child => verifyMasks steps hints fuel (assign b r c) child
        else true)
    | some (.col c children) =>
      decide (∀ r : Fin n, (r,c)∉b.known) &&
      (List.finRange n).all (fun r =>
        if r∈b.freeRows then
          match children[r.val]? with
          | none => false
          | some child => verifyMasks steps hints fuel (assign b r c) child
        else true)
    | some (.force r c child) => hintedFour hints idx b r c && verifyMasks steps hints fuel (assign b r c.rev) child
    | some (.blocked r c) => hintedFour hints idx b r c && decide (blocked b r c.rev)
    | some (.clash r c s t) => hintedFour hints idx b r c && hintedFour hints idx b s t &&
      decide (blocked (assign b r c.rev) s t.rev)
    | some (.swap x y) => hintedSwap hints idx b x y

theorem verifyMasks_implies {n : ℕ} (steps : Array (Step n)) (hints : Array (MaskHint n))
    (fuel : ℕ) (b : Partial n) (idx : ℕ) (ok : verifyMasks steps hints fuel b idx=true) :
    verify steps fuel b idx=true := by
  induction fuel generalizing b idx with
  | zero => simp [verifyMasks] at ok
  | succ fuel ih =>
    cases node : steps[idx]? with
    | none => simp [verifyMasks,node] at ok
    | some s =>
      cases s with
      | row r kids =>
        simp only [verify,verifyMasks,node,Bool.and_eq_true,List.all_eq_true] at ok ⊢
        refine ⟨ok.1,fun c hc => ?_⟩
        have pass := ok.2 c hc
        by_cases free : c∈b.freeCols
        · simp only [if_pos free] at pass ⊢
          cases link : kids[c.val]? with
          | none => simp [link] at pass
          | some child => exact ih _ child (by simpa only [link] using pass)
        · simp [free]
      | col c kids =>
        simp only [verify,verifyMasks,node,Bool.and_eq_true,List.all_eq_true] at ok ⊢
        refine ⟨ok.1,fun r hr => ?_⟩
        have pass := ok.2 r hr
        by_cases free : r∈b.freeRows
        · simp only [if_pos free] at pass ⊢
          cases link : kids[r.val]? with
          | none => simp [link] at pass
          | some child => exact ih _ child (by simpa only [link] using pass)
        · simp [free]
      | force r c child =>
        simp only [verify,verifyMasks,node,Bool.and_eq_true] at ok ⊢
        exact ⟨H2MaskedReplay_four_test hints idx b r c ok.1,ih _ child ok.2⟩
      | blocked r c =>
        simp only [verify,verifyMasks,node,Bool.and_eq_true] at ok ⊢
        exact ⟨H2MaskedReplay_four_test hints idx b r c ok.1,ok.2⟩
      | clash r c s t =>
        simp only [verify,verifyMasks,node,Bool.and_eq_true] at ok ⊢
        exact ⟨⟨H2MaskedReplay_four_test hints idx b r c ok.1.1,H2MaskedReplay_four_test hints idx b s t ok.1.2⟩,ok.2⟩
      | swap x y =>
        simp only [verify,verifyMasks,node] at ok ⊢
        exact H2MaskedReplay_swap_test hints idx b x y ok

theorem verifyMasks_sound {n : ℕ} (steps : Array (Step n)) (hints : Array (MaskHint n))
    (fuel : ℕ) (b : Partial n) (idx : ℕ) (ok : verifyMasks steps hints fuel b idx=true) : Closes b :=
  verify_sound steps fuel b idx (verifyMasks_implies steps hints fuel b idx ok)

end H2PartialCover
end

noncomputable section
namespace H2PartialExample
open H2SmallSwap H2PartialCover


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes1 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,5,6,7,8,9,10,0,0],
  .blocked 0 10,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 11,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence1 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451549962596979935820613171774665388944953486918127142086193308576772685626964015469438245,0,0⟩,
  ⟨559936185544451549962596979935820616541772819645949058859283791089601267514040467027165510549015766309,0,3⟩,
  ⟨559936185544451549962596979935820616541774426583993317849559333051693608676642989230159293341851067685,0,4⟩,
  ⟨559936185544451549962596979935820616541774426583993317849559333051693608676642989230159293341851067685,0,5⟩,
  ⟨559936185544451549962596979935820616541774426583993317849559333051693608676642989230159293341851067685,0,6⟩,
  ⟨559936185544451549962596979935820616541774426583993317849559333051693608676642989230159293341851067685,0,7⟩,
  ⟨559936185544451549962596979935820616541774426583993317849559333051693608676642989230159293341851067685,0,8⟩,
  ⟨559936185544451549962596979935820616541774426583993317849559333051693608676642989230159293341851067685,0,4⟩,
  ⟨559936185544451549962596979935820616541772819645949058859283791089601267514040467027165510549015766309,0,10⟩,
  ⟨559936185544451549962596979935820613171774665388944953486918127142086195843877973142085767008875848997,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed1 : Closes (assign (assign (blank 14) 0 0) 1 1) :=
  verifyMasks_sound H2Masked14Col0_nodes1 H2Masked14Col0_evidence1 2 (assign (assign (blank 14) 0 0) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes12 : Array (Step 14) := #[
  .row 4 #[0,1,0,2,3,4,5,6,7,8,9,0,10,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence12 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639419855691800632712362945090424059087281360588464717588802537193659594102577440037,0,2⟩,
  ⟨559936185544451052639419855720070128459341815363714271557140262643001010817114241456106420947918398757,0,2⟩,
  ⟨559936185544451052639419855720070131829335148757544251736523523619494654316003331891011054644275586341,0,2⟩,
  ⟨559936185544451052639419855720070131829335148708504388582719502072193617660381257524787735729970488613,0,2⟩,
  ⟨559936185544451052639419855720070131829335148757544245707829443854091980246296690184142603628878112037,0,2⟩,
  ⟨559936185544451052639419855720070131829335148757544245707829443854091980246296690184142603628878112037,0,2⟩,
  ⟨559936185544451052639419855720070131829335148708504388582719502072193617660381257524787735729970488613,0,2⟩,
  ⟨559936185544451052639419855720070131829335148757544245890516974295882981501264001025878976020545414437,0,2⟩,
  ⟨559936185544451052639419855720070128459341815363714271557140262643001010817114241456106420947918398757,0,2⟩,
  ⟨559936185544451052639419855691800578792469610789144471214752823880106288518198524828797651551289484581,0,2⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed12 : Closes (assign (assign (blank 14) 0 0) 1 2) :=
  verifyMasks_sound H2Masked14Col0_nodes12 H2Masked14Col0_evidence12 2 (assign (assign (blank 14) 0 0) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes24 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence24 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855720070131828922153124432976620868890163962444316660404104598626946933728549,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed24 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes24 H2Masked14Col0_evidence24 1 (assign (assign (assign (blank 14) 0 0) 1 3) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes25 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence25 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448010825985488701546752999197402554600063735901863484539214279218701605,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed25 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes25 H2Masked14Col0_evidence25 1 (assign (assign (assign (blank 14) 0 0) 1 3) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes26 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence26 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448068115872156399721307749049864034384919209663522735217962436949058853,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed26 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes26 H2Masked14Col0_evidence26 1 (assign (assign (assign (blank 14) 0 0) 1 3) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes27 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence27 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014196390198237772019925558432290762909561620361620481395195565712677,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed27 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes27 H2Masked14Col0_evidence27 1 (assign (assign (assign (blank 14) 0 0) 1 3) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes28 : Array (Step 14) := #[
  .row 2 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 11,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence28 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570177448010825979073457598321403416638606999503966645976673045004958712603941,0,3⟩,
  ⟨559936185544451052639360570170380625936865297331247002074983511902018163101844144196007758268659541285,0,3⟩,
  ⟨559936185544451052639360570170380625936865297334311975618695641647899838394395149891148960130210866469,0,3⟩,
  ⟨559936185544451052639360570170380625936865297334311999002008127983707617953195653762695714661727610149,0,3⟩,
  ⟨559936185544451052639360570170380625936865297334311999184695832650070482728656257852231092118719178021,0,3⟩,
  ⟨559936185544451052639360570170380625936865297334311975618695641605364542529277841958227134201239840037,0,3⟩,
  ⟨559936185544451052639360570170380625936865297331247002074983511902018163101844144196007758268659541285,0,4⟩,
  ⟨559936185544451052639360570170380622566865536139265131400444964543689570914444701297017383146948535589,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed28 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes28 H2Masked14Col0_evidence28 2 (assign (assign (assign (blank 14) 0 0) 1 3) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes37 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence37 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014195978822099974213955885578858798830945664650329306967593033540901,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed37 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes37 H2Masked14Col0_evidence37 1 (assign (assign (assign (blank 14) 0 0) 1 3) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes38 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence38 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014195978822098442466703858003417417692222009028390979064067190564133,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed38 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes38 H2Masked14Col0_evidence38 1 (assign (assign (assign (blank 14) 0 0) 1 3) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes39 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence39 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014195978822098441719876521327326026490139059510370356019885661103397,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed39 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes39 H2Masked14Col0_evidence39 1 (assign (assign (assign (blank 14) 0 0) 1 3) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes40 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence40 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448010825985488701546753010615384096247742784368151240135175370280674597,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed40 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes40 H2Masked14Col0_evidence40 1 (assign (assign (assign (blank 14) 0 0) 1 3) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes41 : Array (Step 14) := #[
  .row 3 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence41 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570170380625936865284728003656455447616508689763976713649215232246274239898917,0,3⟩,
  ⟨559936185544451052639360570170380622566871951386278524848995195364794837329179204177344746012678694181,0,3⟩,
  ⟨559936185544451052639360570170380622566871951383213562997296164266136507507031565164296336074050250021,0,3⟩,
  ⟨559936185544451052639360570170380622566871951383213539613269966971689816248074241703768021579129562405,0,3⟩,
  ⟨559936185544451052639360570170380622566871951383213539613269966971689816248074241703768021579129562405,0,3⟩,
  ⟨559936185544451052639360570170380622566871951383213539613269966971689816248074241703768021579129562405,0,3⟩,
  ⟨559936185544451052639360570170380622566871951383213533767263417648078143274878585810107267768311489829,0,3⟩,
  ⟨559936185544451052639360570170380622566871951334173705506096927925682618495726719401730197637802894629,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed41 : Closes (assign (assign (assign (blank 14) 0 0) 1 3) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes41 H2Masked14Col0_evidence41 2 (assign (assign (assign (blank 14) 0 0) 1 3) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed23 : Closes (assign (assign (blank 14) 0 0) 1 3) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed24
    | exact H2Masked14Col0_closed25
    | exact H2Masked14Col0_closed26
    | exact H2Masked14Col0_closed27
    | exact H2Masked14Col0_closed28
    | exact H2Masked14Col0_closed37
    | exact H2Masked14Col0_closed38
    | exact H2Masked14Col0_closed39
    | exact H2Masked14Col0_closed40
    | exact H2Masked14Col0_closed41
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes51 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence51 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800632712362945090424059087281360588464717588802537193659594102577440037,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed51 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes51 H2Masked14Col0_evidence51 1 (assign (assign (assign (blank 14) 0 0) 1 4) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes52 : Array (Step 14) := #[
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence52 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448068115872156399721307749049864034384919209663522735217962436949058853,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed52 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes52 H2Masked14Col0_evidence52 1 (assign (assign (assign (blank 14) 0 0) 1 4) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes53 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence53 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079413186309190779684559988463182453421130655138027439016052663589,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed53 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes53 H2Masked14Col0_evidence53 1 (assign (assign (assign (blank 14) 0 0) 1 4) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes54 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence54 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079830990203763108237977452038876855648501825574674440974939596069,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed54 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes54 H2Masked14Col0_evidence54 1 (assign (assign (assign (blank 14) 0 0) 1 4) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes55 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence55 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079419626618636277500800237420133276420728637304592163178292847909,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed55 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes55 H2Masked14Col0_evidence55 1 (assign (assign (assign (blank 14) 0 0) 1 4) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes56 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence56 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178511709419852870916937905752595678099481621749675858877933015342130469,0,4⟩,
  ⟨559936185544451052639360570142111126820304469806521359586954724030231028064671861452302743774388692261,0,4⟩,
  ⟨559936185544451052639360570142111126820306076747630609658917441878360635114353467122614100656811025701,0,5⟩,
  ⟨559936185544451052639360570142111126820306076747632106235924959594989392154067913887721882385661699365,0,4⟩,
  ⟨559936185544451052639360570142111126820306076747630609840936037416764016356259816503445132167729259813,0,4⟩,
  ⟨559936185544451052639360570142111126820306076747630609658917441878360635114353467122614100656811025701,0,8⟩,
  ⟨559936185544451052639360570142111126820304469806521359586954724030231028064671861452302743774388692261,0,10⟩,
  ⟨559936185544451052639360570142111123450306315552583747902780921614789566316656803678061932157422937381,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed56 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes56 H2Masked14Col0_evidence56 2 (assign (assign (assign (blank 14) 0 0) 1 4) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes65 : Array (Step 14) := #[
  .swap 0 8]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence65 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079419614064433555016277023165531638308890492345172109846564447525,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed65 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes65 H2Masked14Col0_evidence65 1 (assign (assign (assign (blank 14) 0 0) 1 4) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes66 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence66 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079413186309190781146061625794085371624815487854310458671985206565,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed66 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes66 H2Masked14Col0_evidence66 1 (assign (assign (assign (blank 14) 0 0) 1 4) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes67 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence67 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079418007126388547748581149322792855908119907160868224307329115429,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed67 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes67 H2Masked14Col0_evidence67 1 (assign (assign (assign (blank 14) 0 0) 1 4) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes68 : Array (Step 14) := #[
  .row 3 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence68 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570142111126820304469759013997820468807119726876390369115649736317241518335269,0,12⟩,
  ⟨559936185544451052639360570142111123450312743349204622079682437396192089361760049764300313547685373221,0,4⟩,
  ⟨559936185544451052639360570142111123450311136414225377555120268614583705503031289498038404388996130085,0,4⟩,
  ⟨559936185544451052639360570142111123450311136414225377555164870445263133670871794417600998681225864485,0,4⟩,
  ⟨559936185544451052639360570142111123450311136414225377555164870445263133670871794417600998681225864485,0,4⟩,
  ⟨559936185544451052639360570142111123450311136414225377555120268614583705503031289498038404388996130085,0,4⟩,
  ⟨559936185544451052639360570142111123450311136411160363089406895434099748199157527561306530754850071845,0,4⟩,
  ⟨559936185544451052639360570142111123450311136365184023487091921242273059932834466027376378057411929381,0,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed68 : Closes (assign (assign (assign (blank 14) 0 0) 1 4) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes68 H2Masked14Col0_evidence68 2 (assign (assign (assign (blank 14) 0 0) 1 4) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed50 : Closes (assign (assign (blank 14) 0 0) 1 4) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed51
    | exact H2Masked14Col0_closed52
    | exact H2Masked14Col0_closed53
    | exact H2Masked14Col0_closed54
    | exact H2Masked14Col0_closed55
    | exact H2Masked14Col0_closed56
    | exact H2Masked14Col0_closed65
    | exact H2Masked14Col0_closed66
    | exact H2Masked14Col0_closed67
    | exact H2Masked14Col0_closed68
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes78 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence78 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800578792880986928474777109796478168454380755498706944055105484924265765,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed78 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes78 H2Masked14Col0_evidence78 1 (assign (assign (assign (blank 14) 0 0) 1 5) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes79 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence79 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014196390198237772019925558432290762909561620361620481395195565712677,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed79 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes79 H2Masked14Col0_evidence79 1 (assign (assign (assign (blank 14) 0 0) 1 5) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes80 : Array (Step 14) := #[
  .swap 0 4]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence80 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079830990203763108237977452038876855648501825574674440974939596069,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed80 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes80 H2Masked14Col0_evidence80 1 (assign (assign (assign (blank 14) 0 0) 1 5) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes81 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence81 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937655853443638212078832766510528507596548847565622193887257893,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed81 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes81 H2Masked14Col0_evidence81 1 (assign (assign (assign (blank 14) 0 0) 1 5) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes82 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence82 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937668456686989677308805676511266772685476189855595936909501733,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed82 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes82 H2Masked14Col0_evidence82 1 (assign (assign (assign (blank 14) 0 0) 1 5) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes83 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence83 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937655904016014444813166863290767384502953168763446131024078117,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed83 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes83 H2Masked14Col0_evidence83 1 (assign (assign (assign (blank 14) 0 0) 1 5) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes84 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence84 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937655853444386500917146188804648794230899584471686031349261605,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed84 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes84 H2Masked14Col0_evidence84 1 (assign (assign (assign (blank 14) 0 0) 1 5) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes85 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence85 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789937894707435156002896912401705151449510978436860842013837632805,0,5⟩,
  ⟨559936185544451052639360570142111072900816083893929006181066610614116557583192778788897761470329529637,0,5⟩,
  ⟨559936185544451052639360570142111072900824118581085333434694138171628832433640559997237607530279347493,0,5⟩,
  ⟨559936185544451052639360570142111072900817690831973288555368349530362838490097091333788190333658866981,0,6⟩,
  ⟨559936185544451052639360570142111072900817690831973288555368349530362838490097091333788190333658866981,0,5⟩,
  ⟨559936185544451052639360570142111072900817690828908297473592144547831331303723764433061481424262407461,0,5⟩,
  ⟨559936185544451052639360570142111072900816083893929006181066610571581261718075470855975935541358503205,0,5⟩,
  ⟨559936185544451052639360570142111069530824357389101965999925238338395195579598898952703993261415867685,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed85 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes85 H2Masked14Col0_evidence85 2 (assign (assign (assign (blank 14) 0 0) 1 5) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes94 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence94 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789936287769392392140125138173868655507238286361861740187377607973,0,5⟩,
  ⟨559936185544451052639360570142111072900822511643041055455646444318062178497848721937780084521527813413,0,5⟩,
  ⟨559936185544451052639360570142111069530829178252276089742690006484115975485970351631021689344313664805,0,4⟩,
  ⟨559936185544451052639360570142111069530829178252276095588741157298114324636363034220384653324221556005,0,6⟩,
  ⟨559936185544451052639360570142111069530829178252276095588741157298114324636363034220384653324221556005,0,5⟩,
  ⟨559936185544451052639360570142111069530829178252276089742690006824398342406908815094396296776081876261,0,5⟩,
  ⟨559936185544451052639360570142111069530829178249211081122269558440608344293205669120208524383576532261,0,10⟩,
  ⟨559936185544451052639360570142111069530822750451059202137153464110559368956843127382828881694248281381,0,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed94 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes94 H2Masked14Col0_evidence94 2 (assign (assign (assign (blank 14) 0 0) 1 5) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes103 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence103 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900824118584150328901332415864798974740114739645020655987765683493,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed103 : Closes (assign (assign (assign (blank 14) 0 0) 1 5) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes103 H2Masked14Col0_evidence103 1 (assign (assign (assign (blank 14) 0 0) 1 5) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed77 : Closes (assign (assign (blank 14) 0 0) 1 5) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed78
    | exact H2Masked14Col0_closed79
    | exact H2Masked14Col0_closed80
    | exact H2Masked14Col0_closed81
    | exact H2Masked14Col0_closed82
    | exact H2Masked14Col0_closed83
    | exact H2Masked14Col0_closed84
    | exact H2Masked14Col0_closed85
    | exact H2Masked14Col0_closed94
    | exact H2Masked14Col0_closed103
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes105 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence105 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800578792469623343347946372619263549710801527725518673972827688277517605,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed105 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes105 H2Masked14Col0_evidence105 1 (assign (assign (assign (blank 14) 0 0) 1 6) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes106 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence106 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570177448010825979073457598321403416638606999503966645976673045004958712603941,0,6⟩,
  ⟨559936185544451052639360570170380625936865297331246984718937944751193029175644962648364801912093418789,0,6⟩,
  ⟨559936185544451052639360570170380622566871963940482019006026107046514420043208459981710624104994186533,0,6⟩,
  ⟨559936185544451052639360570170380622566871963940482024852032657390973193303850531179909174649853191461,0,5⟩,
  ⟨559936185544451052639360570170380622566871963940482024852032657390962808710133461524652113657194751269,0,1⟩,
  ⟨559936185544451052639360570170380622566871963940482019006026107046514420043208459981710624104994186533,0,1⟩,
  ⟨559936185544451052639360570170380622566871963937417010385561058873739194971001909830793241774142137637,0,10⟩,
  ⟨559936185544451052639360570170380622566865536139265131400444964543689570914444701297017383146948535589,0,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed106 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes106 H2Masked14Col0_evidence106 2 (assign (assign (assign (blank 14) 0 0) 1 6) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes115 : Array (Step 14) := #[
  .swap 0 4]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence115 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079419626618636277500800237420133276420728637304592163178292847909,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed115 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes115 H2Masked14Col0_evidence115 1 (assign (assign (assign (blank 14) 0 0) 1 6) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes116 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence116 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937668456686989677308805676511266772685476189855595936909501733,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed116 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes116 H2Masked14Col0_evidence116 1 (assign (assign (assign (blank 14) 0 0) 1 6) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes117 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence117 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526292317355191405692020911115758597461582567362469855768225061,0,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed117 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes117 H2Masked14Col0_evidence117 1 (assign (assign (assign (blank 14) 0 0) 1 6) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes118 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence118 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526292318887686946557909769474105624611891750981208977951827237,0,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed118 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes118 H2Masked14Col0_evidence118 1 (assign (assign (assign (blank 14) 0 0) 1 6) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes119 : Array (Step 14) := #[
  .swap 0 8]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence119 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526292317357436455608376803166049433074142960353264808534353189,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed119 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes119 H2Masked14Col0_evidence119 1 (assign (assign (assign (blank 14) 0 0) 1 6) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes120 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 4,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence120 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526531122308325265719697782961572221737790166778564217190884645,0,6⟩,
  ⟨559936185544451052639360570142111072900404720308802198827201969443466689356935120937561700226236294437,0,6⟩,
  ⟨559936185544451052639360570142111072900412754995958502697516923893167620126805835190529937165400810789,0,6⟩,
  ⟨559936185544451052639360570142111072900406327246846457818191134911619259262323903063705912537012118821,0,12⟩,
  ⟨559936185544451052639360570142111072900406327246846457818191134911619259262323903063705912537012118821,0,12⟩,
  ⟨559936185544451052639360570142111072900406327243781466736414930269370118996889039626353811059383870757,0,6⟩,
  ⟨559936185544451052639360570142111072900404720308802198827201969443466689356935120937561700226236294437,0,10⟩,
  ⟨559936185544451052639360570142111069530412993803975135262748023719651616351825710682621715464769119525,0,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed120 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes120 H2Masked14Col0_evidence120 2 (assign (assign (assign (blank 14) 0 0) 1 6) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes129 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 10,
  .swap 0 3,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence129 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789524924184265561402947923895407443200403561555154069822499071269,0,6⟩,
  ⟨559936185544451052639360570142111072900411148057914224718469230039600965874101347074015063782473475365,0,6⟩,
  ⟨559936185544451052639360570142111069530417814667149259005557392334922356741664844407360885975374243109,0,6⟩,
  ⟨559936185544451052639360570142111069530417814667149264851563942679370745408589845950302375527574807845,0,12⟩,
  ⟨559936185544451052639360570142111069530417814667149264851563942679381130002306915605559436520233248037,0,1⟩,
  ⟨559936185544451052639360570142111069530417814667149259005557392334922356741664844407360885975374243109,0,12⟩,
  ⟨559936185544451052639360570142111069530417814664084250385092344162147131669458294256443503644522194213,0,10⟩,
  ⟨559936185544451052639360570142111069530411386865932371399976249832097507612901085722667645017328592165,0,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed129 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes129 H2Masked14Col0_evidence129 2 (assign (assign (assign (blank 14) 0 0) 1 6) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes138 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence138 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412754999023498164155201240738483529201887883323149949997557029,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed138 : Closes (assign (assign (assign (blank 14) 0 0) 1 6) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes138 H2Masked14Col0_evidence138 1 (assign (assign (assign (blank 14) 0 0) 1 6) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed104 : Closes (assign (assign (blank 14) 0 0) 1 6) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed105
    | exact H2Masked14Col0_closed106
    | exact H2Masked14Col0_closed115
    | exact H2Masked14Col0_closed116
    | exact H2Masked14Col0_closed117
    | exact H2Masked14Col0_closed118
    | exact H2Masked14Col0_closed119
    | exact H2Masked14Col0_closed120
    | exact H2Masked14Col0_closed129
    | exact H2Masked14Col0_closed138
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes140 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence140 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800578792469610790676971140123624736490302139542995652880677882392093989,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed140 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes140 H2Masked14Col0_evidence140 1 (assign (assign (assign (blank 14) 0 0) 1 7) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes141 : Array (Step 14) := #[
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence141 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014195978822099974213955885578858798830945664650329306967593033540901,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed141 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes141 H2Masked14Col0_evidence141 1 (assign (assign (assign (blank 14) 0 0) 1 7) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes142 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence142 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178511709419852870916937905752595678099481621749675858877933015342130469,0,7⟩,
  ⟨559936185544451052639360570142111126820298042057410811467234867338604619039356610281331492971638826277,0,7⟩,
  ⟨559936185544451052639360570142111126820306076744567115337549821788305549809227324534299729910803342629,0,7⟩,
  ⟨559936185544451052639360570142111126820299648995455070458224032806757188944745392407475705282414650661,0,1⟩,
  ⟨559936185544451052639360570142111126820299648995455070458224032806757188944745392407475705282414650661,0,8⟩,
  ⟨559936185544451052639360570142111126820299648992390079376447828164508048679310528970123603804786402597,0,7⟩,
  ⟨559936185544451052639360570142111126820298042057410811467234867338604619039356610281331492971638826277,0,7⟩,
  ⟨559936185544451052639360570142111123450306315552583747902780921614789566316656803678061932157422937381,0,7⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed142 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes142 H2Masked14Col0_evidence142 2 (assign (assign (assign (blank 14) 0 0) 1 7) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes151 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence151 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937655904016014444813166863290767384502953168763446131024078117,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed151 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes151 H2Masked14Col0_evidence151 1 (assign (assign (assign (blank 14) 0 0) 1 7) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes152 : Array (Step 14) := #[
  .swap 0 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence152 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526292318887686946557909769474105624611891750981208977951827237,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed152 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes152 H2Masked14Col0_evidence152 1 (assign (assign (assign (blank 14) 0 0) 1 7) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes153 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence153 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526279764684216173196382097895259209279059546270320049882801445,0,7⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed153 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes153 H2Masked14Col0_evidence153 1 (assign (assign (assign (blank 14) 0 0) 1 7) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes154 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence154 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518569638096860471532080338132141529038641548441199559714085,0,7⟩,
  ⟨559936185544451052639360570142111072900411135459269154921354164557643133915722145489209061573714650405,0,7⟩,
  ⟨559936185544451052639360570142111072900412742397313408066336867814314193860862198545264782903545832741,0,4⟩,
  ⟨559936185544451052639360570142111072900412742446353247835981061820704987944927073217978817109095228709,0,7⟩,
  ⟨559936185544451052639360570142111072900412742397313390528361821334032005568683322215269758645243880741,0,7⟩,
  ⟨559936185544451052639360570142111072900412742397313408066336867814314193860862198545264782903545832741,0,9⟩,
  ⟨559936185544451052639360570142111072900411135459269154921354164557642484878614828635755495261673497893,0,7⟩,
  ⟨559936185544451052639360570142111069530412981251304906857499858017028196554026562809062016394389234981,0,7⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed154 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes154 H2Masked14Col0_evidence154 2 (assign (assign (assign (blank 14) 0 0) 1 7) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes163 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 9,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence163 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518569637350033224058969741072833555267145686414411305461029,0,7⟩,
  ⟨559936185544451052639360570142111072900404707756131223594706330630246189968752597916469550420350870821,0,7⟩,
  ⟨559936185544451052639360570142111072900412742443287527465021285079947120738623312169437787359515387173,0,7⟩,
  ⟨559936185544451052639360570142111072900406314694175482585695496098398759874141380042613762731126695205,0,12⟩,
  ⟨559936185544451052639360570142111072900406314694175482585695496098398759874141380042613762731126695205,0,1⟩,
  ⟨559936185544451052639360570142111072900406314691110491503919291456149619608706516605261661253498447141,0,7⟩,
  ⟨559936185544451052639360570142111072900404707756131223594706330630246189968752597916469550420350870821,0,7⟩,
  ⟨559936185544451052639360570142111069530412981251304160030252384906431116963643187661529565658883695909,0,7⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed163 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes163 H2Masked14Col0_evidence163 2 (assign (assign (assign (blank 14) 0 0) 1 7) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes172 : Array (Step 14) := #[
  .swap 0 10]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence172 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159524672826641453955416864147206767644121034754957229463413597477,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed172 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes172 H2Masked14Col0_evidence172 1 (assign (assign (assign (blank 14) 0 0) 1 7) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes173 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence173 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412742446352522931659562427517984141019364862231000144112133413,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed173 : Closes (assign (assign (assign (blank 14) 0 0) 1 7) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes173 H2Masked14Col0_evidence173 1 (assign (assign (assign (blank 14) 0 0) 1 7) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed139 : Closes (assign (assign (blank 14) 0 0) 1 7) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed140
    | exact H2Masked14Col0_closed141
    | exact H2Masked14Col0_closed142
    | exact H2Masked14Col0_closed151
    | exact H2Masked14Col0_closed152
    | exact H2Masked14Col0_closed153
    | exact H2Masked14Col0_closed154
    | exact H2Masked14Col0_closed163
    | exact H2Masked14Col0_closed172
    | exact H2Masked14Col0_closed173
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes175 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence175 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800578792469610789145223888096049295109163415887373714552774356549117221,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed175 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes175 H2Masked14Col0_evidence175 1 (assign (assign (assign (blank 14) 0 0) 1 8) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes176 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence176 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014195978822098442466703858003417417692222009028390979064067190564133,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed176 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes176 H2Masked14Col0_evidence176 1 (assign (assign (assign (blank 14) 0 0) 1 8) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes177 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence177 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079419614064433555016277023165531638308890492345172109846564447525,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed177 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes177 H2Masked14Col0_evidence177 1 (assign (assign (assign (blank 14) 0 0) 1 8) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes178 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence178 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159937655853444386500917146188804648794230899584471686031349261605,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed178 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes178 H2Masked14Col0_evidence178 1 (assign (assign (assign (blank 14) 0 0) 1 8) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes179 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence179 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526292317357436455608376803166049433074142960353264808534353189,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed179 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes179 H2Masked14Col0_evidence179 1 (assign (assign (assign (blank 14) 0 0) 1 8) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes180 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence180 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518569638096860471532080338132141529038641548441199559714085,0,8⟩,
  ⟨559936185544451052639360570142111072900411135508307492085474993116610180504451064870283221337210496293,0,8⟩,
  ⟨559936185544451052639360570142111072900412742446351768613725581261393408126698972778375202287052530981,0,4⟩,
  ⟨559936185544451052639360570142111072900412742446353271036739647961341086466497217289983394215206724901,0,8⟩,
  ⟨559936185544451052639360570142111072900412742446351774641750725783115710668689119905706643997274285349,0,8⟩,
  ⟨559936185544451052639360570142111072900412742446351768613725581261393408126698972778375202287052530981,0,1⟩,
  ⟨559936185544451052639360570142111072900411135508307492085474993159145476369568372803205047266181522725,0,8⟩,
  ⟨559936185544451052639360570142111069530412981251304906857499858017028196554026562809062016394389234981,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed180 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes180 H2Masked14Col0_evidence180 2 (assign (assign (assign (blank 14) 0 0) 1 8) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes189 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence189 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159526279714114084990378403893165311167985215618063291065512109349,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed189 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes189 H2Masked14Col0_evidence189 1 (assign (assign (assign (blank 14) 0 0) 1 8) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes190 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 11,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence190 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518568105602781196483528359934109899645207358510885462484261,0,8⟩,
  ⟨559936185544451052639360570142111072900404707754599452959366181698236044378464137626473604412983354661,0,8⟩,
  ⟨559936185544451052639360570142111072900412742441755780212993709298283615094029226767735276401904198949,0,8⟩,
  ⟨559936185544451052639360570142111072900406314692643735333667920657028005744202827759542920197942158629,0,8⟩,
  ⟨559936185544451052639360570142111072900406314692643735333667920657028005744202827759542920197942158629,0,7⟩,
  ⟨559936185544451052639360570142111072900406314689578744251891715674486113964112431203559150295887258917,0,4⟩,
  ⟨559936185544451052639360570142111072900404707754599452959366181740771340243581445559395430341954381093,0,10⟩,
  ⟨559936185544451052639360570142111069530412981249772412778224809465049978239987565723201662133040719141,0,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed190 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes190 H2Masked14Col0_evidence190 2 (assign (assign (assign (blank 14) 0 0) 1 8) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes199 : Array (Step 14) := #[
  .swap 0 10]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence199 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159524672825109706703389288705825628920465412816629325937570620709,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed199 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes199 H2Masked14Col0_evidence199 1 (assign (assign (assign (blank 14) 0 0) 1 8) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes200 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence200 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412742444820775679631986991453757400503406415518324859390534949,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed200 : Closes (assign (assign (assign (blank 14) 0 0) 1 8) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes200 H2Masked14Col0_evidence200 1 (assign (assign (assign (blank 14) 0 0) 1 8) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed174 : Closes (assign (assign (blank 14) 0 0) 1 8) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed175
    | exact H2Masked14Col0_closed176
    | exact H2Masked14Col0_closed177
    | exact H2Masked14Col0_closed178
    | exact H2Masked14Col0_closed179
    | exact H2Masked14Col0_closed180
    | exact H2Masked14Col0_closed189
    | exact H2Masked14Col0_closed190
    | exact H2Masked14Col0_closed199
    | exact H2Masked14Col0_closed200
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes202 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence202 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800578792469610789144471214752823880106288518198524828797651551289484581,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed202 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes202 H2Masked14Col0_evidence202 1 (assign (assign (assign (blank 14) 0 0) 1 9) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes203 : Array (Step 14) := #[
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence203 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448014195978822098441719876521327326026490139059510370356019885661103397,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed203 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes203 H2Masked14Col0_evidence203 1 (assign (assign (assign (blank 14) 0 0) 1 9) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes204 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence204 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079413186309190781146061625794085371624815487854310458671985206565,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed204 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes204 H2Masked14Col0_evidence204 1 (assign (assign (assign (blank 14) 0 0) 1 9) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes205 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence205 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789937894707435156002896912401705151449510978436860842013837632805,0,9⟩,
  ⟨559936185544451052639360570142111072900822511594001217136754928797320029052835655212709515735632061733,0,9⟩,
  ⟨559936185544451052639360570142111072900824118584150301132399892818470698749477148151745776345050129701,0,9⟩,
  ⟨559936185544451052639360570142111072900824118535110467208762248135847346385907649173019735653107508517,0,9⟩,
  ⟨559936185544451052639360570142111072900824118535110467208762248135847346385907649173019735653107508517,0,9⟩,
  ⟨559936185544451052639360570142111072900824118535110443824691449351003593880667254275946124435174860069,0,9⟩,
  ⟨559936185544451052639360570142111072900822511594001217136754928797320029052835655212709515735632061733,0,9⟩,
  ⟨559936185544451052639360570142111069530824357389101965999925238338395195579598898952703993261415867685,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed205 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes205 H2Masked14Col0_evidence205 2 (assign (assign (assign (blank 14) 0 0) 1 9) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes214 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 6,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence214 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526531122308325265719697782961572221737790166778564217190884645,0,9⟩,
  ⟨559936185544451052639360570142111072900411148057912746946921826135093098382250372108532951028986160421,0,9⟩,
  ⟨559936185544451052639360570142111072900412754999021997018884543983222705431931977778844307911408493861,0,5⟩,
  ⟨559936185544451052639360570142111072900412754999023493595892061699851462471646424543952089640259167525,0,9⟩,
  ⟨559936185544451052639360570142111072900412754999021997200903139521626086673838327159675339422326727973,0,9⟩,
  ⟨559936185544451052639360570142111072900412754999021997018884543983222705431931977778844307911408493861,0,1⟩,
  ⟨559936185544451052639360570142111072900411148057912746946921826135093098382250372108532951028986160421,0,9⟩,
  ⟨559936185544451052639360570142111069530412993803975135262748023719651616351825710682621715464769119525,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed214 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes214 H2Masked14Col0_evidence214 2 (assign (assign (assign (blank 14) 0 0) 1 9) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes223 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 7,
  .swap 0 7,
  .swap 0 11,
  .swap 0 7,
  .swap 0 7,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence223 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518569637350033224058969741072833555267145686414411305461029,0,9⟩,
  ⟨559936185544451052639360570142111072900411135505241771714426187321872598994067849087440801223100736805,0,3⟩,
  ⟨559936185544451052639360570142111072900412742446351021786388905170002206043749454757752158105523070245,0,1⟩,
  ⟨559936185544451052639360570142111072900412742446352518363396422886630963083463901522859939834373743909,0,1⟩,
  ⟨559936185544451052639360570142111072900412742446351021968407500708405587285655804138583189616441304357,0,6⟩,
  ⟨559936185544451052639360570142111072900412742446351021786388905170002206043749454757752158105523070245,0,1⟩,
  ⟨559936185544451052639360570142111072900411135505241771714426187321872598994067849087440801223100736805,0,1⟩,
  ⟨559936185544451052639360570142111069530412981251304160030252384906431116963643187661529565658883695909,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed223 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes223 H2Masked14Col0_evidence223 2 (assign (assign (assign (blank 14) 0 0) 1 9) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes232 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 11,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence232 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518568105602781196483528359934109899645207358510885462484261,0,9⟩,
  ⟨559936185544451052639360570142111072900411135454671663915054499923974811713224321983207184607256913189,0,9⟩,
  ⟨559936185544451052639360570142111072900412742444820747910699463945125481409865814922243445216674981157,0,9⟩,
  ⟨559936185544451052639360570142111072900412742395780913987061819262502129046296315943517404524732359973,0,6⟩,
  ⟨559936185544451052639360570142111072900412742395780913987061819262502129046296315943517404524732359973,0,7⟩,
  ⟨559936185544451052639360570142111072900412742395780890602991020477658376541055921046443793306799711525,0,5⟩,
  ⟨559936185544451052639360570142111072900411135454671663915054499923974811713224321983207184607256913189,0,10⟩,
  ⟨559936185544451052639360570142111069530412981249772412778224809465049978239987565723201662133040719141,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed232 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes232 H2Masked14Col0_evidence232 2 (assign (assign (assign (blank 14) 0 0) 1 9) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes241 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence241 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159519852007911191812031451754824024350526642773165496464764708133,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed241 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes241 H2Masked14Col0_evidence241 1 (assign (assign (assign (blank 14) 0 0) 1 9) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes242 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence242 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789524911630062092091177236530208745780591645099871989702516417829,0,9⟩,
  ⟨559936185544451052639360570142111072900411135503710749560602790369996453023030678257368562832573343013,0,9⟩,
  ⟨559936185544451052639360570142111069530417802112945789693697503009776617309073601797798920619971454245,0,9⟩,
  ⟨559936185544451052639360570142111069530417802112945789693697501988929516546877181427317788462116381989,0,6⟩,
  ⟨559936185544451052639360570142111069530417802112945789693697501988929516546877181427317788462116381989,0,9⟩,
  ⟨559936185544451052639360570142111069530417802112945789693697503009776617309073601797798920619971454245,0,12⟩,
  ⟨559936185544451052639360570142111069530417802109880775227225904492542618818387625439797002694622061861,0,9⟩,
  ⟨559936185544451052639360570142111069530411374311728902088205562466898789910679565615715140950094652709,0,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed242 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes242 H2Masked14Col0_evidence242 2 (assign (assign (assign (blank 14) 0 0) 1 9) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes251 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence251 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412742444820023006288761576450882502814557529763202054130902309,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed251 : Closes (assign (assign (assign (blank 14) 0 0) 1 9) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes251 H2Masked14Col0_evidence251 1 (assign (assign (assign (blank 14) 0 0) 1 9) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed201 : Closes (assign (assign (blank 14) 0 0) 1 9) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed202
    | exact H2Masked14Col0_closed203
    | exact H2Masked14Col0_closed204
    | exact H2Masked14Col0_closed205
    | exact H2Masked14Col0_closed214
    | exact H2Masked14Col0_closed223
    | exact H2Masked14Col0_closed232
    | exact H2Masked14Col0_closed241
    | exact H2Masked14Col0_closed242
    | exact H2Masked14Col0_closed251
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes253 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence253 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800578792468003851100216620400175452370381015116788530248888817313785125,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed253 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes253 H2Masked14Col0_evidence253 1 (assign (assign (assign (blank 14) 0 0) 1 10) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes254 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence254 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570177448010825985488701546753010615384096247742784368151240135175370280674597,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed254 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes254 H2Masked14Col0_evidence254 1 (assign (assign (assign (blank 14) 0 0) 1 10) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes255 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence255 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178515079418007126388547748581149322792855908119907160868224307329115429,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed255 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes255 H2Masked14Col0_evidence255 1 (assign (assign (assign (blank 14) 0 0) 1 10) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes256 : Array (Step 14) := #[
  .row 2 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence256 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789936287769392392140125138173868655507238286361861740187377607973,0,10⟩,
  ⟨559936185544451052639360570142111072900822511594001215686582070027270667405050967378931863724737570085,0,10⟩,
  ⟨559936185544451052639360570142111072900822511646106046538002643240609063290226417371315697015131088165,0,10⟩,
  ⟨559936185544451052639360570142111072900822511597066212613606686108960771293509793799073386429846791461,0,10⟩,
  ⟨559936185544451052639360570142111072900822511597066212613606686108960122256402476945619820117805638949,0,10⟩,
  ⟨559936185544451052639360570142111072900822511597066189230383402753936080913982666368606638551279740197,0,8⟩,
  ⟨559936185544451052639360570142111072900822511594001215686582070027270667405050967378931863724737570085,0,9⟩,
  ⟨559936185544451052639360570142111069530822750451059202137153464110559368956843127382828881694248281381,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed256 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes256 H2Masked14Col0_evidence256 2 (assign (assign (assign (blank 14) 0 0) 1 10) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes265 : Array (Step 14) := #[
  .row 2 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence265 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789524924184265561402947923895407443200403561555154069822499071269,0,10⟩,
  ⟨559936185544451052639360570142111072900411148057914242074514797190426099800300528621658020139039597861,0,10⟩,
  ⟨559936185544451052639360570142111072900411148060979215618226926893772479227734226383877396071619896613,0,10⟩,
  ⟨559936185544451052639360570142111072900411148060979239001539413272115554651652038188345976532107666725,0,10⟩,
  ⟨559936185544451052639360570142111072900411148060979239184227117938478419427112642277881353989099234597,0,10⟩,
  ⟨559936185544451052639360570142111072900411148060979215618226926936307775092851534316799222000590923045,0,12⟩,
  ⟨559936185544451052639360570142111072900411148057914242074514797190426099800300528621658020139039597861,0,10⟩,
  ⟨559936185544451052639360570142111069530411386865932371399976249832097507612901085722667645017328592165,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed265 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes265 H2Masked14Col0_evidence265 2 (assign (assign (assign (blank 14) 0 0) 1 10) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes274 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence274 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159524672826641453955416864147206767644121034754957229463413597477,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed274 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes274 H2Masked14Col0_evidence274 1 (assign (assign (assign (blank 14) 0 0) 1 10) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes275 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence275 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178461159524672825109706703389288705825628920465412816629325937570620709,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed275 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes275 H2Masked14Col0_evidence275 1 (assign (assign (assign (blank 14) 0 0) 1 10) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes276 : Array (Step 14) := #[
  .row 2 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence276 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789524911630062092091177236530208745780591645099871989702516417829,0,10⟩,
  ⟨559936185544451052639360570142111072900411135503710772945342437286058107361007061999238319134913996069,0,10⟩,
  ⟨559936185544451052639360570142111072900404707754598704681945849477307236219357611181788894234815112485,0,10⟩,
  ⟨559936185544451052639360570142111072900404707754598728065258423308218609848472587968302868961019962661,0,10⟩,
  ⟨559936185544451052639360570142111072900404707754598728065258423308218609848472587968302868961019962661,0,10⟩,
  ⟨559936185544451052639360570142111072900404707754598704681945849519842532084474919114710720163786138917,0,10⟩,
  ⟨559936185544451052639360570142111072900404707751533736984240443662260606231090266435062193028897056037,0,10⟩,
  ⟨559936185544451052639360570142111069530411374311728902088205562466898789910679565615715140950094652709,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed276 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes276 H2Masked14Col0_evidence276 2 (assign (assign (assign (blank 14) 0 0) 1 10) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes285 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence285 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570149178457789531339428213992998728687843008000434358247910189476149598758181,0,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed285 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes285 H2Masked14Col0_evidence285 1 (assign (assign (assign (blank 14) 0 0) 1 10) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes286 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence286 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900411135506775768411936113148714974999732821231214439320155202853,0,1⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed286 : Closes (assign (assign (assign (blank 14) 0 0) 1 10) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes286 H2Masked14Col0_evidence286 1 (assign (assign (assign (blank 14) 0 0) 1 10) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed252 : Closes (assign (assign (blank 14) 0 0) 1 10) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed253
    | exact H2Masked14Col0_closed254
    | exact H2Masked14Col0_closed255
    | exact H2Masked14Col0_closed256
    | exact H2Masked14Col0_closed265
    | exact H2Masked14Col0_closed274
    | exact H2Masked14Col0_closed275
    | exact H2Masked14Col0_closed276
    | exact H2Masked14Col0_closed285
    | exact H2Masked14Col0_closed286
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes288 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence288 : Array (MaskHint 14) := #[
  ⟨559936185544451052639419855691800575422476277346273147198075509740070394365005965932345572905962579237,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed288 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 2 1) :=
  verifyMasks_sound H2Masked14Col0_nodes288 H2Masked14Col0_evidence288 1 (assign (assign (assign (blank 14) 0 0) 1 11) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes289 : Array (Step 14) := #[
  .row 2 #[0,0,0,1,2,3,4,5,6,7,8,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence289 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570170380625936865284728003656455447616508689763976713649215232246274239898917,0,11⟩,
  ⟨559936185544451052639360570170380622566871951337238690742535867320044924052155601431575636325078279461,0,11⟩,
  ⟨559936185544451052639360570170380622566871951386278553896250860111124350772812143321108838350077699365,0,11⟩,
  ⟨559936185544451052639360570170380622566871951337238696588542416643656596866894932591855620128161277221,0,11⟩,
  ⟨559936185544451052639360570170380622566871951337238696771230121310019461642355536681390997585152845093,0,11⟩,
  ⟨559936185544451052639360570170380622566871951337238696588631619624450719359461075464946213574185198885,0,11⟩,
  ⟨559936185544451052639360570170380622566871951337238690742536041544616787572648894679374641390402544933,0,11⟩,
  ⟨559936185544451052639360570170380622566871951334173705506096927925682618495726719401730197637802894629,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed289 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 3 1) :=
  verifyMasks_sound H2Masked14Col0_nodes289 H2Masked14Col0_evidence289 2 (assign (assign (assign (blank 14) 0 0) 1 11) 3 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes298 : Array (Step 14) := #[
  .row 2 #[0,0,0,1,2,3,4,5,6,7,8,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence298 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570142111126820304469759013997820468807119726876390369115649736317241518335269,0,11⟩,
  ⟨559936185544451052639360570142111123450312743300163291395635684126436162607650794470856223454238483749,0,11⟩,
  ⟨559936185544451052639360570142111123450312743352268139785075906331550118760903650694403239897801827621,0,5⟩,
  ⟨559936185544451052639360570142111123450312743303229779055044090048953621386300921755790323094618776869,0,11⟩,
  ⟨559936185544451052639360570142111123450312743303228282660055167870728245588492824371513572876686337317,0,7⟩,
  ⟨559936185544451052639360570142111123450312743303228282477367462864083013892093756818603587987926557989,0,11⟩,
  ⟨559936185544451052639360570142111123450312743300163291395635858351008005845734484066984804572311463205,0,11⟩,
  ⟨559936185544451052639360570142111123450311136365184023487091921242273059932834466027376378057411929381,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed298 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 4 1) :=
  verifyMasks_sound H2Masked14Col0_nodes298 H2Masked14Col0_evidence298 2 (assign (assign (assign (blank 14) 0 0) 1 11) 4 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes307 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence307 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900824118584150328901332415864798974740114739645020655987765683493,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed307 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 5 1) :=
  verifyMasks_sound H2Masked14Col0_nodes307 H2Masked14Col0_evidence307 1 (assign (assign (assign (blank 14) 0 0) 1 11) 5 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes308 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence308 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412754999023498164155201240738483529201887883323149949997557029,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed308 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 6 1) :=
  verifyMasks_sound H2Masked14Col0_nodes308 H2Masked14Col0_evidence308 1 (assign (assign (assign (blank 14) 0 0) 1 11) 6 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes309 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence309 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412742446352522931659562427517984141019364862231000144112133413,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed309 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 7 1) :=
  verifyMasks_sound H2Masked14Col0_nodes309 H2Masked14Col0_evidence309 1 (assign (assign (assign (blank 14) 0 0) 1 11) 7 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes310 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence310 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412742444820775679631986991453757400503406415518324859390534949,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed310 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 8 1) :=
  verifyMasks_sound H2Masked14Col0_nodes310 H2Masked14Col0_evidence310 1 (assign (assign (assign (blank 14) 0 0) 1 11) 8 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes311 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence311 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900412742444820023006288761576450882502814557529763202054130902309,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed311 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 9 1) :=
  verifyMasks_sound H2Masked14Col0_nodes311 H2Masked14Col0_evidence311 1 (assign (assign (assign (blank 14) 0 0) 1 11) 9 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes312 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence312 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111072900411135506775768411936113148714974999732821231214439320155202853,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed312 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 10 1) :=
  verifyMasks_sound H2Masked14Col0_nodes312 H2Masked14Col0_evidence312 1 (assign (assign (assign (blank 14) 0 0) 1 11) 10 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes313 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence313 : Array (MaskHint 14) := #[
  ⟨559936185544451052639360570142111069530419409001948698989254635507921583860916563192874718390180521253,0,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed313 : Closes (assign (assign (assign (blank 14) 0 0) 1 11) 11 1) :=
  verifyMasks_sound H2Masked14Col0_nodes313 H2Masked14Col0_evidence313 1 (assign (assign (assign (blank 14) 0 0) 1 11) 11 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed287 : Closes (assign (assign (blank 14) 0 0) 1 11) := by
  apply branch_col 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed288
    | exact H2Masked14Col0_closed289
    | exact H2Masked14Col0_closed298
    | exact H2Masked14Col0_closed307
    | exact H2Masked14Col0_closed308
    | exact H2Masked14Col0_closed309
    | exact H2Masked14Col0_closed310
    | exact H2Masked14Col0_closed311
    | exact H2Masked14Col0_closed312
    | exact H2Masked14Col0_closed313
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_nodes314 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,5,6,7,8,9,10,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 11,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col0_evidence314 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨559936185544451052639360570149178457789526518568104853030767329794368755379901079982588754475500315941,0,12⟩,
  ⟨559936185544451052639360570149178461159524672825108958403132993741883827050063573867668498015640233253,0,12⟩,
  ⟨559936185544451052639360570149178461159526279763153217393408535703976168212666096070662280808475534629,0,4⟩,
  ⟨559936185544451052639360570149178461159526279763153217393408535703976168212666096070662280808475534629,0,5⟩,
  ⟨559936185544451052639360570149178461159526279763153217393408535703976168212666096070662280808475534629,0,6⟩,
  ⟨559936185544451052639360570149178461159526279763153217393408535703976168212666096070662280808475534629,0,7⟩,
  ⟨559936185544451052639360570149178461159526279763153217393408535703976168212666096070662280808475534629,0,8⟩,
  ⟨559936185544451052639360570149178461159526279763153217393408535703976168212666096070662280808475534629,0,4⟩,
  ⟨559936185544451052639360570149178461159524672825108958403132993741883827050063573867668498015640233253,0,12⟩,
  ⟨559936185544451052639360570149178457789526518568104853030767329794368752844599879526129951482093905189,0,12⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed314 : Closes (assign (assign (blank 14) 0 0) 1 12) :=
  verifyMasks_sound H2Masked14Col0_nodes314 H2Masked14Col0_evidence314 2 (assign (assign (blank 14) 0 0) 1 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col0_closed0 : Closes (assign (blank 14) 0 0) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col0_closed1
    | exact H2Masked14Col0_closed12
    | exact H2Masked14Col0_closed23
    | exact H2Masked14Col0_closed50
    | exact H2Masked14Col0_closed77
    | exact H2Masked14Col0_closed104
    | exact H2Masked14Col0_closed139
    | exact H2Masked14Col0_closed174
    | exact H2Masked14Col0_closed201
    | exact H2Masked14Col0_closed252
    | exact H2Masked14Col0_closed287
    | exact H2Masked14Col0_closed314
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem H2Masked14Col0_partial : Closes (assign (blank 14) 0 0) := H2Masked14Col0_closed0
end H2PartialExample
end

noncomputable section
namespace H2PartialCover
open Finset H2SmallSwap H2PartialSound

private theorem rev_square {n : ℕ} (a b : Fin n) :
    ((a.rev:ℤ)-b.rev)^2=((a:ℤ)-b)^2 := by
  have hv (i : Fin n) : (i.rev:ℤ)=(n:ℤ)-1-i := by
    have L := i.isLt
    change ((i.rev.val:ℕ):ℤ)=(n:ℤ)-1-i
    rw [Fin.val_rev]
    omega
  rw [hv,hv]
  ring

theorem flip_colors {n : ℕ} (f : Fin n → Fin n) :
    colors (fun i => (f i).rev)=colors f := by
  unfold colors
  apply image_congr
  intro q _
  dsimp only
  rw [rev_square]

/-- Column reflection keeps the row pair and both entire color sets. A
    certificate with half the first-column choices therefore suffices. -/
theorem first_half {n : ℕ} (r : Fin n) (rPair : r.rev≠r)
    (small : ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p →
      (p r).val< n/2 → Successful p) : AtSize n := by
  intro p turn
  by_cases low : (p r).val< n/2
  · exact small p turn low
  let q := Fin.revPerm*p
  have hq : Fin.revPerm*q*Fin.revPerm=q := by
    apply Equiv.ext
    intro i
    change (p i.rev).rev.rev = (p i).rev
    simpa using H2SmallSwap.central turn i
  have distinct : (p r).rev≠p r := by
    rw [←H2SmallSwap.central turn r]
    exact p.injective.ne rPair
  have different : (p r).rev.val ≠ (p r).val := by
    intro e
    exact distinct (Fin.ext e)
  have bound := (p r).isLt
  have little : (q r).val< n/2 := by
    change (p r).rev.val< n/2
    rw [Fin.val_rev] at different ⊢
    omega
  obtain ⟨x,y,xy,legal,g⟩ := small q hq little
  refine ⟨x,y,xy,legal,?_⟩
  change 4≤(colors (fun i => (p (Equiv.swap x y i)).rev) \ colors (fun i => (p i).rev)).card at g
  rwa [flip_colors,flip_colors] at g

theorem extends_blank {n : ℕ} (p : Equiv.Perm (Fin n)) : Extends (blank n) p := by
  constructor
  · simp [blank]
  · intro i
    right
    simp [blank]

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2SmallSwap H2PartialSound

private theorem pair_color {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) (ne : i≠j) :
    ((i:ℤ)-j)^2+((f i:ℤ)-f j)^2 ∈ colors f := by
  apply mem_image.mpr
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · refine ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
    change ((j:ℤ)-i)^2+((f j:ℤ)-f i)^2=((i:ℤ)-j)^2+((f i:ℤ)-f j)^2
    ring

private theorem subset_inverse {n : ℕ} (p : Equiv.Perm (Fin n)) : colors p⊆colors p.symm := by
  intro q hq
  obtain ⟨⟨i,j⟩,pair,eq⟩ := mem_image.mp hq
  have ne:=((mem_filter.mp pair).2 : i< j).ne
  have seen:=pair_color p.symm (p i) (p j) (p.injective.ne ne)
  simp only [Equiv.symm_apply_apply] at seen
  change ((i:ℤ)-j)^2+((p i:ℤ)-p j)^2=q at eq
  rwa [←eq,add_comm]

theorem inverse_colors {n : ℕ} (p : Equiv.Perm (Fin n)) : colors p.symm=colors p :=
  Subset.antisymm (subset_inverse p.symm) (subset_inverse p)

theorem inverse_central {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    Fin.revPerm*p.symm*Fin.revPerm=p.symm := by
  apply Equiv.ext
  intro i
  change (p.symm i.rev).rev=p.symm i
  apply p.injective
  rw [central turn,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Fin.rev_rev]

private theorem transpose_swap {n : ℕ} (p : Equiv.Perm (Fin n)) (u v : Fin n) :
    (p*Equiv.swap (p.symm u) (p.symm v)).symm=p.symm*Equiv.swap u v := by
  apply Equiv.ext
  intro z
  change Equiv.swap (p.symm u) (p.symm v) (p.symm z)=p.symm (Equiv.swap u v z)
  by_cases hu : z=u
  · subst z
    simp
  by_cases hv : z=v
  · subst z
    simp
  rw [Equiv.swap_apply_of_ne_of_ne (p.symm.injective.ne hu) (p.symm.injective.ne hv),
      Equiv.swap_apply_of_ne_of_ne hu hv]

theorem successful_of_inverse {n : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (h : Successful p.symm) : Successful p := by
  obtain ⟨u,v,ne,legal,hit⟩:=h
  refine ⟨p.symm u,p.symm v,p.symm.injective.ne ne,?_,?_⟩
  · intro i belongs collides
    apply legal (p i)
    · rcases belongs with e|e <;> rw [e,Equiv.apply_symm_apply] <;> tauto
    · rw [←central turn i]
      rcases collides with e|e <;> rw [e,Equiv.apply_symm_apply] <;> tauto
  · change 4≤(colors (p.symm*Equiv.swap u v) \ colors p.symm).card at hit
    rw [←transpose_swap,inverse_colors,inverse_colors] at hit
    exact hit

def edgeDepth {n : ℕ} (i : Fin n) := min i.val i.rev.val

theorem edgeDepth_rev {n : ℕ} (i : Fin n) : edgeDepth i.rev=edgeDepth i := by
  simp [edgeDepth,min_comm]

private theorem low_depth {n : ℕ} (i : Fin n) (low : i.val< n/2) : edgeDepth i=i.val := by
  unfold edgeDepth
  rw [min_eq_left]
  rw [Fin.val_rev]
  omega

/-- Transposition orders the depths of the two edge rooks. Column reflection
    then chooses the lower representative of the first image. -/
theorem first_boundary {n : ℕ} (r : Fin n) (pair : r.rev≠r)
    (check : ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p →
     (p r).val< n/2 → (p r).val≤ edgeDepth (p.symm r) → Successful p) : AtSize n := by
  have ordered (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p)
      (le : edgeDepth (p r)≤ edgeDepth (p.symm r)) : Successful p := by
    by_cases low : (p r).val< n/2
    · exact check p turn low (by simpa only [low_depth (p r) low] using le)
    let q := Fin.revPerm*p
    have qt : Fin.revPerm*q*Fin.revPerm=q := by
      apply Equiv.ext
      intro i
      change (p i.rev).rev.rev=(p i).rev
      simpa using central turn i
    have nofix : (p r).rev≠p r := by
      rw [←central turn r]
      exact p.injective.ne pair
    have dn : (p r).rev.val≠(p r).val := fun e => nofix (Fin.ext e)
    have qlow : (q r).val< n/2 := by
      change (p r).rev.val< n/2
      have bound:=(p r).isLt
      rw [Fin.val_rev] at dn ⊢
      omega
    have first : edgeDepth (q r)=edgeDepth (p r) := edgeDepth_rev (p r)
    have second : edgeDepth (q.symm r)=edgeDepth (p.symm r) := by
      change edgeDepth (p.symm r.rev)=_
      rw [central (inverse_central p turn),edgeDepth_rev]
    have ord : (q r).val≤ edgeDepth (q.symm r) := by
      rw [←low_depth _ qlow,first,second]
      exact le
    obtain ⟨x,y,ne,legal,hit⟩ := check q qt qlow ord
    refine ⟨x,y,ne,legal,?_⟩
    change 4≤(colors (fun i => (p (Equiv.swap x y i)).rev) \ colors (fun i => (p i).rev)).card at hit
    rwa [flip_colors,flip_colors] at hit
  intro p turn
  rcases le_total (edgeDepth (p r)) (edgeDepth (p.symm r)) with le|le
  · exact ordered p turn le
  · exact successful_of_inverse p turn (ordered p.symm (inverse_central p turn) le)

theorem first_boundary_cases {n : ℕ} (r : Fin n) (pair : r.rev≠r)
    (check : ∀ (p : Equiv.Perm (Fin n)), Fin.revPerm*p*Fin.revPerm=p →
      ∀ a : Fin n, p r=a → a.val< n/2 → ∀ v : Fin n, p v=r → v.rev≠v → a.val≤ edgeDepth v → Successful p) : AtSize n := by
  apply first_boundary r pair
  intro p turn low ordered
  have separate : (p.symm r).rev≠p.symm r := by
    rw [←central (inverse_central p turn) r]
    exact p.symm.injective.ne pair
  exact check p turn (p r) rfl low (p.symm r) (p.apply_symm_apply r) separate ordered

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset

structure GapBands where
  ordinary : ℕ
  opposite : ℕ

def GapBands.select (g : GapBands) (op : Bool) : ℕ := if op then g.opposite else g.ordinary

structure LegMatrix where
  rows : ℕ
  cols : ℕ
  rowGaps : GapBands
  colGaps : GapBands
  table : Array ℕ

def LegMatrix.atGap (t : LegMatrix) (a : ℕ) := (t.table[a]?).getD 0

def deltaMask {n : ℕ} (entries : ℕ) (x : Fin n) :=
  (entries >>> x.val) ||| (entries >>> x.rev.val)

def containedBits (a b : ℕ) : Prop := a &&& b = a

private theorem containedBits.apply {a b i : ℕ} (inc : containedBits a b) (bit : a.testBit i=true) :
    b.testBit i=true := by
  have h := congrArg (fun v : ℕ => v.testBit i) inc
  simpa only [Nat.testBit_and,bit,Bool.true_and] using h

private theorem gap_below {n : ℕ} (x y : Fin n) : gap x y< n := by
  have hx:=x.isLt
  have hy:=y.isLt
  unfold gap
  omega

private theorem delta_hit {n : ℕ} (f : ℕ) (x y : Fin n)
    (bits : f.testBit y.val=true ∧ f.testBit y.rev.val=true) :
    (deltaMask f x).testBit (gap x y)=true := by
  simp only [deltaMask,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  by_cases xy : x.val≤ y.val
  · left
    simpa only [show x.val+gap x y=y.val by unfold gap;omega] using bits.1
  · right
    have h : x.rev.val+gap x y=y.rev.val := by
      have hx:=x.isLt
      have hy:=y.isLt
      simp only [Fin.val_rev,gap]
      omega
    simpa only [h] using bits.2

def CoordinatesCover {n : ℕ} (free : Finset (Fin n)) (f : ℕ) : Prop :=
  ∀ i∈free, f.testBit i.val=true ∧ f.testBit i.rev.val=true

def BandsCover {n : ℕ} (free : Finset (Fin n)) (g : GapBands) : Prop :=
  ∀ i∈free, ∀ j∈free, i≠j → (g.select (decide (i.rev=j))).testBit (gap i j)=true

private theorem in_band {n : ℕ} {free : Finset (Fin n)} {g : GapBands} (cover : BandsCover free g)
    {op : Bool} {a : ℕ} (ha : a∈freeGaps free op) : (g.select op).testBit a=true ∧ a< n := by
  obtain ⟨⟨i,j⟩,pair,eq⟩ := mem_image.mp ha
  obtain ⟨p,ne,opEq⟩ := mem_filter.mp pair
  obtain ⟨hi,hj⟩ := mem_product.mp p
  cases eq
  exact ⟨opEq ▸ cover i hi j hj ne,gap_below i j⟩

def MatrixValid {n : ℕ} (b : Partial n) (old : ℕ) (t : LegMatrix) : Prop :=
  CoordinatesCover b.freeRows t.rows ∧ CoordinatesCover b.freeCols t.cols ∧
  BandsCover b.freeRows t.rowGaps ∧ BandsCover b.freeCols t.colGaps ∧
  (∀ x∈b.known, ∀ y∈b.known, (t.atGap (gap x.1 y.1)).testBit (gap x.2 y.2)=true) ∧
  (∀ x∈b.known, ∀ a : Fin n, (deltaMask t.rows x.1).testBit a.val=true →
    containedBits (deltaMask t.cols x.2) (t.atGap a.val)) ∧
  (∀ op : Bool, ∀ a : Fin n, (t.rowGaps.select op).testBit a.val=true →
    containedBits (t.colGaps.select op) (t.atGap a.val)) ∧
  (∀ a d : Fin n, (t.atGap a.val).testBit d.val=true → old.testBit (a.val^2+d.val^2)=true)

set_option synthInstance.maxSize 4096 in
instance {n : ℕ} (b : Partial n) (old : ℕ) (t : LegMatrix) : Decidable (MatrixValid b old t) := by
  unfold MatrixValid CoordinatesCover BandsCover containedBits
  infer_instance

theorem matrix_covers {n : ℕ} {b : Partial n} {old : ℕ} {t : LegMatrix} (checked : MatrixValid b old t) :
    MaskCovers b old := by
  obtain ⟨rows,cols,rb,cb,fixed,one,zero,norm⟩ := checked
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    exact norm ⟨_,gap_below x.1 y.1⟩ ⟨_,gap_below x.2 y.2⟩ (fixed x hx y hy)
  · intro x hx a ha d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    apply norm ⟨_,gap_below x.1 i⟩ ⟨_,gap_below x.2 j⟩
    exact (one x hx ⟨_,gap_below x.1 i⟩ (delta_hit t.rows x.1 i (rows i hi))).apply
      (delta_hit t.cols x.2 j (cols j hj))
  · intro op a ha d hd
    obtain ⟨ar,boundA⟩ := in_band rb ha
    obtain ⟨dc,boundD⟩ := in_band cb hd
    exact norm ⟨a,boundA⟩ ⟨d,boundD⟩ ((zero op ⟨a,boundA⟩ ar).apply dc)

end H2PartialCover
end

noncomputable section
namespace H2PartialCover
open Finset H2PartialSound H2SmallSwap

structure MatrixHint (n : ℕ) where
  old : ℕ
  colX : Fin n
  colY : Fin n
  legs : LegMatrix

def matrixFour {n : ℕ} (hints : Array (MatrixHint n)) (idx : ℕ) (b : Partial n) (r c : Fin n) : Bool :=
  match hints[idx]? with
  | none => false
  | some h => decide (MatrixValid b h.old h.legs) && maskFour b h.old r c

def matrixSwap {n : ℕ} (hints : Array (MatrixHint n)) (idx : ℕ) (b : Partial n) (x y : Fin n) : Bool :=
  match hints[idx]? with
  | none => false
  | some h => decide (MatrixValid b h.old h.legs) && maskSwap b h.old x y h.colX h.colY

private theorem H2MatrixReplay_four_test {n : ℕ} (hints : Array (MatrixHint n)) (idx : ℕ) (b : Partial n) (r c : Fin n)
    (hit : matrixFour hints idx b r c=true) : testFour b r c=true := by
  cases e : hints[idx]? with
  | none => simp [matrixFour,e] at hit
  | some h =>
    simp only [matrixFour,e,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact maskFour_sound (matrix_covers hit.1) r c hit.2

private theorem H2MatrixReplay_swap_test {n : ℕ} (hints : Array (MatrixHint n)) (idx : ℕ) (b : Partial n) (x y : Fin n)
    (hit : matrixSwap hints idx b x y=true) : testSwap b x y=true := by
  cases e : hints[idx]? with
  | none => simp [matrixSwap,e] at hit
  | some h =>
    simp only [matrixSwap,e,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact maskSwap_sound (matrix_covers hit.1) x y h.colX h.colY hit.2

def verifyMatrix {n : ℕ} (steps : Array (Step n)) (hints : Array (MatrixHint n)) : ℕ → Partial n → ℕ → Bool
  | 0,_,_ => false
  | fuel+1,b,idx =>
    match steps[idx]? with
    | none => false
    | some (.row r children) =>
      decide (∀ c : Fin n, (r,c)∉b.known) &&
      (List.finRange n).all (fun c =>
        if c∈b.freeCols then
          match children[c.val]? with
          | none => false
          | some child => verifyMatrix steps hints fuel (assign b r c) child
        else true)
    | some (.col c children) =>
      decide (∀ r : Fin n, (r,c)∉b.known) &&
      (List.finRange n).all (fun r =>
        if r∈b.freeRows then
          match children[r.val]? with
          | none => false
          | some child => verifyMatrix steps hints fuel (assign b r c) child
        else true)
    | some (.force r c child) => matrixFour hints idx b r c && verifyMatrix steps hints fuel (assign b r c.rev) child
    | some (.blocked r c) => matrixFour hints idx b r c && decide (blocked b r c.rev)
    | some (.clash r c s t) => matrixFour hints idx b r c && matrixFour hints idx b s t &&
      decide (blocked (assign b r c.rev) s t.rev)
    | some (.swap x y) => matrixSwap hints idx b x y

theorem verifyMatrix_implies {n : ℕ} (steps : Array (Step n)) (hints : Array (MatrixHint n))
    (fuel : ℕ) (b : Partial n) (idx : ℕ) (ok : verifyMatrix steps hints fuel b idx=true) :
    verify steps fuel b idx=true := by
  induction fuel generalizing b idx with
  | zero => simp [verifyMatrix] at ok
  | succ fuel ih =>
    cases node : steps[idx]? with
    | none => simp [verifyMatrix,node] at ok
    | some s =>
      cases s with
      | row r kids =>
        simp only [verify,verifyMatrix,node,Bool.and_eq_true,List.all_eq_true] at ok ⊢
        refine ⟨ok.1,fun c hc => ?_⟩
        have pass := ok.2 c hc
        by_cases free : c∈b.freeCols
        · simp only [if_pos free] at pass ⊢
          cases link : kids[c.val]? with
          | none => simp [link] at pass
          | some child => exact ih _ child (by simpa only [link] using pass)
        · simp [free]
      | col c kids =>
        simp only [verify,verifyMatrix,node,Bool.and_eq_true,List.all_eq_true] at ok ⊢
        refine ⟨ok.1,fun r hr => ?_⟩
        have pass := ok.2 r hr
        by_cases free : r∈b.freeRows
        · simp only [if_pos free] at pass ⊢
          cases link : kids[r.val]? with
          | none => simp [link] at pass
          | some child => exact ih _ child (by simpa only [link] using pass)
        · simp [free]
      | force r c child =>
        simp only [verify,verifyMatrix,node,Bool.and_eq_true] at ok ⊢
        exact ⟨H2MatrixReplay_four_test hints idx b r c ok.1,ih _ child ok.2⟩
      | blocked r c =>
        simp only [verify,verifyMatrix,node,Bool.and_eq_true] at ok ⊢
        exact ⟨H2MatrixReplay_four_test hints idx b r c ok.1,ok.2⟩
      | clash r c s t =>
        simp only [verify,verifyMatrix,node,Bool.and_eq_true] at ok ⊢
        exact ⟨⟨H2MatrixReplay_four_test hints idx b r c ok.1.1,H2MatrixReplay_four_test hints idx b s t ok.1.2⟩,ok.2⟩
      | swap x y =>
        simp only [verify,verifyMatrix,node] at ok ⊢
        exact H2MatrixReplay_swap_test hints idx b x y ok

theorem verifyMatrix_sound {n : ℕ} (steps : Array (Step n)) (hints : Array (MatrixHint n))
    (fuel : ℕ) (b : Partial n) (idx : ℕ) (ok : verifyMatrix steps hints fuel b idx=true) : Closes b :=
  verify_sound steps fuel b idx (verifyMatrix_implies steps hints fuel b idx ok)

end H2PartialCover
end

noncomputable section
namespace H2PartialExample
open H2SmallSwap H2PartialCover H2PartialSound

theorem H2Boundary14Col0_class (p : Equiv.Perm (Fin 14)) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (q : p 0=0) (v : Fin 14) (pv : p v=0) (distinct : v.rev≠v)
    (order : 0≤ edgeDepth v) : Successful p := by
  have base:=extends_blank p
  have edge:=extends_assign base turn (0:Fin 14) 0 q
  exact H2Masked14Col0_partial p turn edge

end H2PartialExample
end

noncomputable section
namespace H2PartialExample
open H2SmallSwap H2PartialCover


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes2 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence2 : Array (MaskHint 14) := #[
  ⟨2486616182048933210780281234067501095496926653711144059565106391767412157417318266578213,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed2 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 2) :=
  verifyMasks_sound H2Masked14Col1_nodes2 H2Masked14Col1_evidence2 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes3 : Array (Step 14) := #[
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence3 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851615198256393677658364260484785445,0,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed3 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 3) :=
  verifyMasks_sound H2Masked14Col1_nodes3 H2Masked14Col1_evidence3 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes4 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence4 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851635480665997329328788207736071461,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed4 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 4) :=
  verifyMasks_sound H2Masked14Col1_nodes4 H2Masked14Col1_evidence4 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes5 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence5 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851635480665997329328788207736071461,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed5 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 5) :=
  verifyMasks_sound H2Masked14Col1_nodes5 H2Masked14Col1_evidence5 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 5) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes6 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence6 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851635480665997329328788207736071461,1,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed6 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 6) :=
  verifyMasks_sound H2Masked14Col1_nodes6 H2Masked14Col1_evidence6 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 6) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes7 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence7 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851635480665997329328788207736071461,1,7⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed7 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 7) :=
  verifyMasks_sound H2Masked14Col1_nodes7 H2Masked14Col1_evidence7 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 7) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes8 : Array (Step 14) := #[
  .row 3 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 3,
  .swap 1 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence8 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨2486616182048933210776911248768794421826462922931584922585898544396838445874018197579045,1,0⟩,
  ⟨2486616182048933210776911240734156306870815432428126777584998095934487645002367130543397,1,0⟩,
  ⟨2486616182048933210776911240734156306876661438977110107539929004118742856039871133656357,1,8⟩,
  ⟨2486616182048933210776911240734156306876661438977450389906533029932149173296928726066469,1,8⟩,
  ⟨2486616182048933210776911240734156306876661438977450389906533029932149173296928726066469,1,8⟩,
  ⟨2486616182048933210776911240734156306876661438977110107539929004118742856039871133656357,1,9⟩,
  ⟨2486616182048933210776911240734156306870815432428126777605280505538139315426314381829413,0,8⟩,
  ⟨2486616182048933210776911240734104200531511545221774460882620832986279935763047427482917,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed8 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 8) :=
  verifyMasks_sound H2Masked14Col1_nodes8 H2Masked14Col1_evidence8 2 (assign (assign (assign (blank 14) 0 1) 1 0) 2 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes17 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence17 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851635480665997329328788207736071461,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed17 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 9) :=
  verifyMasks_sound H2Masked14Col1_nodes17 H2Masked14Col1_evidence17 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes18 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence18 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911248768846528171612816687260851615198256393677658364260484785445,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed18 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 10) :=
  verifyMasks_sound H2Masked14Col1_nodes18 H2Masked14Col1_evidence18 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes19 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence19 : Array (MaskHint 14) := #[
  ⟨2486616182048933210776911240734107265522593276825271922642884888378086201085421436675365,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed19 : Closes (assign (assign (assign (blank 14) 0 1) 1 0) 2 11) :=
  verifyMasks_sound H2Masked14Col1_nodes19 H2Masked14Col1_evidence19 1 (assign (assign (assign (blank 14) 0 1) 1 0) 2 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed1 : Closes (assign (assign (blank 14) 0 1) 1 0) := by
  apply branch_row 2 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed2
    | exact H2Masked14Col1_closed3
    | exact H2Masked14Col1_closed4
    | exact H2Masked14Col1_closed5
    | exact H2Masked14Col1_closed6
    | exact H2Masked14Col1_closed7
    | exact H2Masked14Col1_closed8
    | exact H2Masked14Col1_closed17
    | exact H2Masked14Col1_closed18
    | exact H2Masked14Col1_closed19
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes20 : Array (Step 14) := #[
  .col 0 #[0,0,1,2,3,4,5,6,7,8,9,10,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence20 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989293004926533779078160568919543386281413061212337443552547562917953855298333037700389,1,0⟩,
  ⟨1989292945639174838174986702331032140327888217377222246631425376248531742658875083859237,1,2⟩,
  ⟨1989292945639174838228485346523770663097213023724263088963494311663922218353541835531557,1,2⟩,
  ⟨1989292945639174838174565864540500689997574032258714510520587129746559096771848590206245,1,2⟩,
  ⟨1989292945639174838174565453176915180042951638571875860442619429317501494581030276179237,1,2⟩,
  ⟨1989292945639174838174565453164362509067719142933062639943231246794480402431224390755621,1,2⟩,
  ⟨1989292945639174838174565453164361360444352331829841165303247518413329594440720215057701,1,2⟩,
  ⟨1989292945639174838174565453189469383509340495187554730534423707651557356410990547576101,1,2⟩,
  ⟨1989292945639174838174986702331032140327899635358763894310473842536287338619966145832229,1,2⟩,
  ⟨1989292945640984089568898518717805231858871220264156334312327535897837249288697927836965,1,2⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed20 : Closes (assign (assign (blank 14) 0 1) 1 2) :=
  verifyMasks_sound H2Masked14Col1_nodes20 H2Masked14Col1_evidence20 2 (assign (assign (blank 14) 0 1) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes31 : Array (Step 14) := #[
  .col 0 #[0,0,1,2,3,4,5,6,7,8,9,10,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence31 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989293004926505509575674009950412411707653156781225223714895980604813351134026398049573,1,3⟩,
  ⟨1989292945639174838232276582570978137846676254047012626054291338339477336756534403015973,1,3⟩,
  ⟨1989292945639146568678818880887073962549327962059613237922604715622790372694701083338021,1,3⟩,
  ⟨1989292945639146568678819292238108334024258725996497025848211383838010501474835695543589,1,3⟩,
  ⟨1989292945639146568678818880874522824069636332309658375770243683408952899284017381516581,1,3⟩,
  ⟨1989292945639146568678818880861970153094403836670845155270855500885931807134211496092965,1,3⟩,
  ⟨1989292945639146568678818880861969004471037025567623680630871772504780999143707320395045,1,3⟩,
  ⟨1989292945639146568678818880887073962550789463696944140840808400455506655714357015880997,1,3⟩,
  ⟨1989292945639146568679240128421704805086675785332301033990989794723902987018404783072549,1,3⟩,
  ⟨1989292945640955820069781953082068087259444692718916251396897456974022701456288118088997,1,3⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed31 : Closes (assign (assign (blank 14) 0 1) 1 3) :=
  verifyMasks_sound H2Masked14Col1_nodes31 H2Masked14Col1_evidence31 2 (assign (assign (blank 14) 0 1) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes43 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence43 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754527992250462425675671898805213398345086378215417069355996161317,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed43 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes43 H2Masked14Col1_evidence43 1 (assign (assign (assign (blank 14) 0 1) 1 4) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes44 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence44 : Array (MaskHint 14) := #[
  ⟨1989292945639174838178357107040568365594813864783117373409293705267174575320464360875301,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed44 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes44 H2Masked14Col1_evidence44 1 (assign (assign (assign (blank 14) 0 1) 1 4) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes45 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence45 : Array (MaskHint 14) := #[
  ⟨1989292945639146568678819298690919495020573626304006496214066862120060194047172753630501,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed45 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes45 H2Masked14Col1_evidence45 1 (assign (assign (assign (blank 14) 0 1) 1 4) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes46 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence46 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331510191590194018748053823008213454792968458380672008332581,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed46 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes46 H2Masked14Col1_evidence46 1 (assign (assign (assign (blank 14) 0 1) 1 4) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes47 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence47 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405344064011960466234602295656020377240442774338196037464106277,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed47 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes47 H2Masked14Col1_evidence47 1 (assign (assign (assign (blank 14) 0 1) 1 4) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes48 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence48 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331511340985233738963482435520989057919753246046231578682661,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed48 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes48 H2Masked14Col1_evidence48 1 (assign (assign (assign (blank 14) 0 1) 1 4) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes49 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence49 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331510192338482857061476117128500089143705364444509470336293,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed49 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes49 H2Masked14Col1_evidence49 1 (assign (assign (assign (blank 14) 0 1) 1 4) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes50 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence50 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405356618215432701097767298137784996258107695332104621465675045,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed50 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes50 H2Masked14Col1_evidence50 1 (assign (assign (assign (blank 14) 0 1) 1 4) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes51 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence51 : Array (MaskHint 14) := #[
  ⟨1989292945639146568625320652891295032834813396068405781345992161651600225582334740931877,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed51 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes51 H2Masked14Col1_evidence51 1 (assign (assign (assign (blank 14) 0 1) 1 4) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes52 : Array (Step 14) := #[
  .row 3 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence52 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945640955820015862471123854031608933376911941805251837794708950936646071239451941,1,4⟩,
  ⟨1989292945640955820015862469516919053855323172699912389864013672545075797983877202847013,1,4⟩,
  ⟨1989292945640955820015862469516919053861169223850726399264858910667426140546489831007525,1,4⟩,
  ⟨1989292945640955820015862469516919053861169223850726399264858910667426140546489831007525,1,4⟩,
  ⟨1989292945640955820015862469516919053861169223850726399264858910667426140546489831007525,1,4⟩,
  ⟨1989292945640955820015862469516919053861169223851066681631779849130889515153921599218981,1,4⟩,
  ⟨1989292945640955820015862469516919053855323172699912389881760780948271009604831047722277,1,4⟩,
  ⟨1989292945640955820015862469516965027207250809813447180018079303281080201318181685830949,1,4⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed52 : Closes (assign (assign (assign (blank 14) 0 1) 1 4) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes52 H2Masked14Col1_evidence52 2 (assign (assign (assign (blank 14) 0 1) 1 4) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed42 : Closes (assign (assign (blank 14) 0 1) 1 4) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed43
    | exact H2Masked14Col1_closed44
    | exact H2Masked14Col1_closed45
    | exact H2Masked14Col1_closed46
    | exact H2Masked14Col1_closed47
    | exact H2Masked14Col1_closed48
    | exact H2Masked14Col1_closed49
    | exact H2Masked14Col1_closed50
    | exact H2Masked14Col1_closed51
    | exact H2Masked14Col1_closed52
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes62 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence62 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754116628665335594938494684181152907134173526453719563318228034853,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed62 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes62 H2Masked14Col1_evidence62 1 (assign (assign (assign (blank 14) 0 1) 1 5) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes63 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence63 : Array (MaskHint 14) := #[
  ⟨1989292945639174838178356695676983237267499010941648724677509523713939065686751668741413,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed63 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes63 H2Masked14Col1_evidence63 1 (assign (assign (assign (blank 14) 0 1) 1 5) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes64 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence64 : Array (MaskHint 14) := #[
  ⟨1989292945639146568678818887327383408047144157532849902827724759162174296193044860773669,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed64 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes64 H2Masked14Col1_evidence64 1 (assign (assign (assign (blank 14) 0 1) 1 5) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes65 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence65 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405344113433445081482891133124471429569212472230405052961269029,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed65 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes65 H2Masked14Col1_evidence65 1 (assign (assign (assign (blank 14) 0 1) 1 5) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes66 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence66 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993967973721516262690679621130807679275509699004705413310850341,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed66 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes66 H2Masked14Col1_evidence66 1 (assign (assign (assign (blank 14) 0 1) 1 5) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes67 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence67 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993967975254011803556568479489154706425818882623444535494452517,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed67 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes67 H2Masked14Col1_evidence67 1 (assign (assign (assign (blank 14) 0 1) 1 5) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes68 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence68 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993967974103891859782462259779254089957879242728073924586120485,1,5⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed68 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes68 H2Masked14Col1_evidence68 1 (assign (assign (assign (blank 14) 0 1) 1 5) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes69 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence69 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985958342865810251375510295628604686875096758088605166944527653,1,5⟩,
  ⟨1989292945639146568621529000659636192134124994908440432510203256715899302024449887708453,1,5⟩,
  ⟨1989292945639146568621528994231936119946553377562926444796839133044475949476820746118437,1,5⟩,
  ⟨1989292945639146568621528994231887080089245669119799260059049717939092053107529726960933,1,5⟩,
  ⟨1989292945639146568621528994231887080089245758322780054181542284081965143700975750882597,1,5⟩,
  ⟨1989292945639146568621528994231887080089245669119458977691970323150600149824910870848805,1,5⟩,
  ⟨1989292945639146568621528994231884015098163892740592063145552846627087326893278546502949,1,5⟩,
  ⟨1989292945639146568621528992624949037332495675251268079923038640408905944400945038632229,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed69 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes69 H2Masked14Col1_evidence69 2 (assign (assign (assign (blank 14) 0 1) 1 5) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes78 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence78 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568625320235099905622599580482934892050928646452990654025649265013302565,1,5⟩,
  ⟨1989292945639146568621950248194267034670011450348268599332683358250244031317317023835429,1,3⟩,
  ⟨1989292945639146568621950241766563897497204063172871016663838271423616537588888329659685,1,13⟩,
  ⟨1989292945639146568621950241766514857639896354729743842310167204412802312255028705240357,1,13⟩,
  ⟨1989292945639146568621950241766514857639896354729743842310167204412802312255028705240357,1,13⟩,
  ⟨1989292945639146568621950241766514857639896354729403549558969461529740737936978454390053,1,13⟩,
  ⟨1989292945639146568621950241766514857634050348180420229988315357765083726610092933915941,1,10⟩,
  ⟨1989292945639146568621950241766560832482554814492482064199310619831712253741036937291045,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed78 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes78 H2Masked14Col1_evidence78 2 (assign (assign (assign (blank 14) 0 1) 1 5) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes87 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence87 : Array (MaskHint 14) := #[
  ⟨1989292945640955820015862059760321011146730030621872180589135649895663069885579948074277,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed87 : Closes (assign (assign (assign (blank 14) 0 1) 1 5) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes87 H2Masked14Col1_evidence87 1 (assign (assign (assign (blank 14) 0 1) 1 5) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed61 : Closes (assign (assign (blank 14) 0 1) 1 5) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed62
    | exact H2Masked14Col1_closed63
    | exact H2Masked14Col1_closed64
    | exact H2Masked14Col1_closed65
    | exact H2Masked14Col1_closed66
    | exact H2Masked14Col1_closed67
    | exact H2Masked14Col1_closed68
    | exact H2Masked14Col1_closed69
    | exact H2Masked14Col1_closed78
    | exact H2Masked14Col1_closed87
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes89 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence89 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754116616112664619705999045367932407745991003432627413512342611237,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed89 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes89 H2Masked14Col1_evidence89 1 (assign (assign (assign (blank 14) 0 1) 1 6) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes90 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence90 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639174838178356689236675324241656164454257889597428623977083082889498623092005,1,6⟩,
  ⟨1989292945639174838174986702330987696454779423424166970894378330792397887453021527745829,1,3⟩,
  ⟨1989292945639174838174986695903284559281972036248769398612345349585825052238204722619685,1,4⟩,
  ⟨1989292945639174838174986695903235520921242004432486802114653834206829381971027363767589,1,0⟩,
  ⟨1989292945639174838174986695903235519424664327805642213874080565505355569843352439760165,1,0⟩,
  ⟨1989292945639174838174986695903235519424664327805301931507476539691949252586294847350053,1,9⟩,
  ⟨1989292945639174838174986695903235519418818321256318602181300329220895824691155634103589,1,6⟩,
  ⟨1989292945639174838174986695903232454410015079124912968658355171030389711677450796541221,1,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed90 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes90 H2Masked14Col1_evidence90 2 (assign (assign (assign (blank 14) 0 1) 1 6) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes99 : Array (Step 14) := #[
  .swap 0 4]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence99 : Array (MaskHint 14) := #[
  ⟨1989292945639146568678818887314830737071911572691055888205844010496280113449792951428389,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed99 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes99 H2Masked14Col1_evidence99 1 (assign (assign (assign (blank 14) 0 1) 1 6) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes100 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence100 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331560763966426663879164492212614655390924950382921999852837,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed100 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes100 H2Masked14Col1_evidence100 1 (assign (assign (assign (blank 14) 0 1) 1 6) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes101 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence101 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985933235992859362496073044526510409458798531232765292121040165,1,6⟩,
  ⟨1989292945639146568621529000634532384174134401318897700429631693922529478677792489350437,1,6⟩,
  ⟨1989292945639146568621528994206829247001327014143500127496343216848703788444044412462373,1,4⟩,
  ⟨1989292945639146568621528994206780207144018592076526579393861099205651381591005455590693,1,6⟩,
  ⟨1989292945639146568621528994206780207144018592076526579393861099205651381591005455590693,1,8⟩,
  ⟨1989292945639146568621528994206780207144019305700032660391474406954827988792134537192741,1,9⟩,
  ⟨1989292945639146568621528994206780207138173299151049331064981283833717503546621148144933,1,6⟩,
  ⟨1989292945639146568621528992599842162885029030158368315121367625588155447790844499076389,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed101 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes101 H2Masked14Col1_evidence101 2 (assign (assign (assign (blank 14) 0 1) 1 6) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes110 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence110 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993955421050540848220872875448338196441764465089447303428056357,1,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed110 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes110 H2Masked14Col1_evidence110 1 (assign (assign (assign (blank 14) 0 1) 1 6) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes111 : Array (Step 14) := #[
  .swap 0 8]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence111 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993955421434413204963450291146995275044057695448051793624704293,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed111 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes111 H2Masked14Col1_evidence111 1 (assign (assign (assign (blank 14) 0 1) 1 6) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes112 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 9,
  .swap 0 4,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence112 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985945790194835019593495334077997222361380213336431170371855653,1,6⟩,
  ⟨1989292945639146568621529000647083521158892499269627295169011361815079153313927803577637,1,6⟩,
  ⟨1989292945639146568621528994219383448971320881924113224297609406846483386002201948595493,1,4⟩,
  ⟨1989292945639146568621528994219334410610590850107830627800234804117544773085398765544741,1,0⟩,
  ⟨1989292945639146568621528994219334409114013173480986039559661535416070960957723841537317,1,13⟩,
  ⟨1989292945639146568621528994219334409114013173480645757192740596952607586350292073325861,1,9⟩,
  ⟨1989292945639146568621528994219331344122931397101778925784078542122615507758809211086117,1,6⟩,
  ⟨1989292945639146568621528992612396366357263893236258677107725869720936655172778373555493,1,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed112 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes112 H2Masked14Col1_evidence112 2 (assign (assign (assign (blank 14) 0 1) 1 6) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes121 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 3,
  .swap 0 10,
  .swap 0 3,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence121 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568625320235087352951624347987296078830429258270467632933499459127878949,1,6⟩,
  ⟨1989292945639146568621950248181714363694778954709455378833612088377279996517885314213157,1,3⟩,
  ⟨1989292945639146568621950241754011226521971567534057806549043805970250702500075102676261,1,13⟩,
  ⟨1989292945639146568621950241753962188161241535717775210051352290591255032232897743824165,1,0⟩,
  ⟨1989292945639146568621950241753962186664663859090930621810779021889781220105222819816741,1,13⟩,
  ⟨1989292945639146568621950241753962186664663859090590339444174996076374902848165227406629,1,13⟩,
  ⟨1989292945639146568621950241753962186658817852541607010117998785605321474953026014160165,1,6⟩,
  ⟨1989292945639146568621950241754008161507322318853668843699922437308691161591231051867429,1,6⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed121 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes121 H2Masked14Col1_evidence121 2 (assign (assign (assign (blank 14) 0 1) 1 6) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes130 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence130 : Array (MaskHint 14) := #[
  ⟨1989292945640955820015862059747768340171497534983058960089747467372641977735774062650661,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed130 : Closes (assign (assign (assign (blank 14) 0 1) 1 6) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes130 H2Masked14Col1_evidence130 1 (assign (assign (assign (blank 14) 0 1) 1 6) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed88 : Closes (assign (assign (blank 14) 0 1) 1 6) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed89
    | exact H2Masked14Col1_closed90
    | exact H2Masked14Col1_closed99
    | exact H2Masked14Col1_closed100
    | exact H2Masked14Col1_closed101
    | exact H2Masked14Col1_closed110
    | exact H2Masked14Col1_closed111
    | exact H2Masked14Col1_closed112
    | exact H2Masked14Col1_closed121
    | exact H2Masked14Col1_closed130
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes132 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence132 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754116616111132872453971469931868181005475044985914738227621012773,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed132 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes132 H2Masked14Col1_evidence132 1 (assign (assign (assign (blank 14) 0 1) 1 7) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes133 : Array (Step 14) := #[
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence133 : Array (MaskHint 14) := #[
  ⟨1989292945639174838178356695664429036041592164354244028191954093933945072989335985726757,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed133 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes133 H2Masked14Col1_evidence133 1 (assign (assign (assign (blank 14) 0 1) 1 7) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes134 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 4,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence134 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568678818879280089944172217771083408425144260600827672376000182891193637,1,7⟩,
  ⟨1989292945639146568675448893981383268999513000230899589351059040265345632157247118648613,1,7⟩,
  ⟨1989292945639146568675448887553683196811941382885385518499939494900401535269468514952485,1,4⟩,
  ⟨1989292945639146568675448887553634158451211351069102922002564892171462922352665331901733,1,0⟩,
  ⟨1989292945639146568675448887553634156954633674442258333761991623469989110224990407894309,1,8⟩,
  ⟨1989292945639146568675448887553634156954633674441918051395070685006525735617558639682853,1,9⟩,
  ⟨1989292945639146568675448887553631091963551898063051220006691039780185327450023028729125,1,7⟩,
  ⟨1989292945639146568675448885946696112701306717570728918365347806381313914138298986931493,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed134 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes134 H2Masked14Col1_evidence134 2 (assign (assign (assign (blank 14) 0 1) 1 7) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes143 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence143 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331559232219174636303728427985874139432478237707637278254373,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed143 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes143 H2Masked14Col1_evidence143 1 (assign (assign (assign (blank 14) 0 1) 1 7) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes144 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence144 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985933234461112110468497565926987803825532151598264078428415269,1,7⟩,
  ⟨1989292945639146568621529000634530852426882373743461636202891177964082766002507767751973,1,7⟩,
  ⟨1989292945639146568621528994206827715254074986568064063269602700890257075768759690863909,1,7⟩,
  ⟨1989292945639146568621528994206778675396766564501090515167120583247204668915720733992229,1,7⟩,
  ⟨1989292945639146568621528994206778675396766564501090515167120583247204668915720733992229,1,7⟩,
  ⟨1989292945639146568621528994206778675396767278124596596164733890996381276116849815594277,1,7⟩,
  ⟨1989292945639146568621528994206778675390921271575613266838240767875270790871336426546469,1,7⟩,
  ⟨1989292945639146568621528992599840631137777002582974786190492226937641656941488748504357,1,7⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed144 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes144 H2Masked14Col1_evidence144 2 (assign (assign (assign (blank 14) 0 1) 1 7) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes153 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 2 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence153 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985920681790136877883829996484229443570159505214525891843335461,1,7⟩,
  ⟨1989292945639146568621529000621978181451649878104648415703502995441061673852701882328357,1,7⟩,
  ⟨1989292945639146568621528994194275044278842490929250842770214518367235983618953805440293,1,4⟩,
  ⟨1989292945639146568621528994194226004421534068862277294667732400724183576765914848568613,1,7⟩,
  ⟨1989292945639146568621528994194226004421534068862277294667732400724183576765914848568613,1,8⟩,
  ⟨1989292945639146568621528994194226004421534782485783375665345708473360183967043930170661,1,9⟩,
  ⟨1989292945639146568621528994194226004415688775936800046338852585352249698721530541122853,1,7⟩,
  ⟨1989292945639146568621528992587287960162544595972917787950076117264245856380063562736933,11,13⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed153 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes153 H2Masked14Col1_evidence153 2 (assign (assign (assign (blank 14) 0 1) 1 7) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes162 : Array (Step 14) := #[
  .swap 0 8]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence162 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993955419901917664097561432788648247893748511829312671441102117,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed162 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes162 H2Masked14Col1_evidence162 1 (assign (assign (assign (blank 14) 0 1) 1 7) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes163 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 4,
  .swap 0 4,
  .swap 0 2,
  .swap 0 1,
  .swap 0 4]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence163 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985945788663087767565919898013770481845421766623755885650257189,1,7⟩,
  ⟨1989292945639146568621529000647081989411640471694191230942270845856632440638643081979173,1,7⟩,
  ⟨1989292945639146568621528994219381917224068854348677160070868890888036673326917226997029,1,4⟩,
  ⟨1989292945639146568621528994219332878863338822532394563573494288159098060410114043946277,1,13⟩,
  ⟨1989292945639146568621528994219332877366761145905549975332921019457624248282439119938853,1,13⟩,
  ⟨1989292945639146568621528994219332877366761145905209692966000080994160873675007351727397,1,9⟩,
  ⟨1989292945639146568621528994219329812375679369526342861557338026164168795083524489487653,1,7⟩,
  ⟨1989292945639146568621528992612394834610011865660865148176850471070422864323422622983461,1,13⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed163 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes163 H2Masked14Col1_evidence163 2 (assign (assign (assign (blank 14) 0 1) 1 7) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes172 : Array (Step 14) := #[
  .swap 0 10]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence172 : Array (MaskHint 14) := #[
  ⟨1989292945639146568625320241515155703281591695639532436128652550318370723251206365783333,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed172 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes172 H2Masked14Col1_evidence172 1 (assign (assign (assign (blank 14) 0 1) 1 7) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes173 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence173 : Array (MaskHint 14) := #[
  ⟨1989292945640955820015862059747766808424245507407622895863006951414195265060489341052197,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed173 : Closes (assign (assign (assign (blank 14) 0 1) 1 7) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes173 H2Masked14Col1_evidence173 1 (assign (assign (assign (blank 14) 0 1) 1 7) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed131 : Closes (assign (assign (blank 14) 0 1) 1 7) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed132
    | exact H2Masked14Col1_closed133
    | exact H2Masked14Col1_closed134
    | exact H2Masked14Col1_closed143
    | exact H2Masked14Col1_closed144
    | exact H2Masked14Col1_closed153
    | exact H2Masked14Col1_closed162
    | exact H2Masked14Col1_closed163
    | exact H2Masked14Col1_closed172
    | exact H2Masked14Col1_closed173
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes175 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence175 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754116616111132125626634793840476978922525526965291694046091552037,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed175 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes175 H2Masked14Col1_evidence175 1 (assign (assign (assign (blank 14) 0 1) 1 8) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes176 : Array (Step 14) := #[
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence176 : Array (MaskHint 14) := #[
  ⟨1989292945639174838178356695664429033798187151051308048749297875714450637817479532258597,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed176 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes176 H2Masked14Col1_evidence176 1 (assign (assign (assign (blank 14) 0 1) 1 8) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes177 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence177 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568678818879280089943425389720783507899346119099811108334806121020007717,1,8⟩,
  ⟨1989292945639146568675448893981383268252685663554808115011062212728775736097729039181093,1,8⟩,
  ⟨1989292945639146568675448887553683196065114046209294127297698089057352383550099897591077,1,4⟩,
  ⟨1989292945639146568675448887553634156207806337766166942559908673951968487180808878433573,1,8⟩,
  ⟨1989292945639146568675448887553634156207806426969147736682401240094841577774254902355237,1,8⟩,
  ⟨1989292945639146568675448887553634156207806337765826660192829279163476583898190022321445,1,8⟩,
  ⟨1989292945639146568675448887553631091216724561386959745646411802639963760966557697975589,1,8⟩,
  ⟨1989292945639146568675448885946696111954478667270791174183324327720308566346549266097445,1,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed177 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes177 H2Masked14Col1_evidence177 2 (assign (assign (assign (blank 14) 0 1) 1 8) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes186 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence186 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331559229975769623000792448543217921212983802535780824786213,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed186 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes186 H2Masked14Col1_evidence186 1 (assign (assign (assign (blank 14) 0 1) 1 8) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes187 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence187 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985933234460365282418284777853274922044276695569548431754405157,1,8⟩,
  ⟨1989292945639146568621529000634530851680054323530636344126409828667837101113120495379749,1,8⟩,
  ⟨1989292945639146568621528994206827714507246936355238771172838941990359740455425167205669,1,4⟩,
  ⟨1989292945639146568621528994206778674650121915529665652983312567447757694224878731142437,1,8⟩,
  ⟨1989292945639146568621528994206778674649939317027980084241029672986541249440867763496229,1,8⟩,
  ⟨1989292945639146568621528994206778674649939227911771304067970132096483940803515291936037,1,8⟩,
  ⟨1989292945639146568621528994206778674644093221362787974741477008975373455558001902888229,1,8⟩,
  ⟨1989292945639146568621528992599840630390948952370149494093728468037744321628154224846117,1,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed187 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes187 H2Masked14Col1_evidence187 2 (assign (assign (assign (blank 14) 0 1) 1 8) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes196 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence196 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985920681789390049833617208410516561788904049185810245169325349,1,8⟩,
  ⟨1989292945639146568621529000621978180704821827891823123627021646144816008963314609956133,1,8⟩,
  ⟨1989292945639146568621528994194275043532014440716425550673450759467338648305619281782053,1,0⟩,
  ⟨1989292945639146568621528994194226003674889419890852432483924384924736602075072845718821,1,8⟩,
  ⟨1989292945639146568621528994194226003674706821389166863741641490463520157291061878072613,1,8⟩,
  ⟨1989292945639146568621528994194226003674706732272958083568581949573462848653709406512421,1,8⟩,
  ⟨1989292945639146568621528994194226003668860725723974754242088826452352363408196017464613,1,8⟩,
  ⟨1989292945639146568621528992587287959415716545760092495853312358364348521066729039078693,1,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed196 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes196 H2Masked14Col1_evidence196 2 (assign (assign (assign (blank 14) 0 1) 1 8) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes205 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence205 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985920680639270105345712917775772484298528176766687000745354533,1,8⟩,
  ⟨1989292945639146568621529000621977030584878142988584207848897744348049204186149725545765,1,3⟩,
  ⟨1989292945639146568621528994194273893388686685014401791142821617275674769917236464723237,1,8⟩,
  ⟨1989292945639146568621528994194224853554945735074385530655233508380785579254001513669925,1,8⟩,
  ⟨1989292945639146568621528994194224853554763047369719167790458047776696043876544522102053,1,8⟩,
  ⟨1989292945639146568621528994194224853531378976570934324037952807381798970265326589453605,1,8⟩,
  ⟨1989292945639146568621528994194224853548917040820735838463964924655585558631031133054245,1,8⟩,
  ⟨1989292945639146568621528992587286809295954656531712001715038255742940345732560907019557,1,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed205 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes205 H2Masked14Col1_evidence205 2 (assign (assign (assign (blank 14) 0 1) 1 8) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes214 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,0,4,5,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 4,
  .swap 0 4,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence214 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985945788662339478013982624049758271542264553377716238875501861,1,8⟩,
  ⟨1989292945639146568621529000647081988663351633380768853663787923883694591135521818682661,1,8⟩,
  ⟨1989292945639146568621528994219381916475780016035595148317344738675734613195324445304101,1,4⟩,
  ⟨1989292945639146568621528994219332876618472307592127681212634385106887342218601657935141,1,13⟩,
  ⟨1989292945639146568621528994219332876618472396795108475335126951249760432812047681856805,1,13⟩,
  ⟨1989292945639146568621528994219332876618472307592127681212475928781858813543414570034469,1,9⟩,
  ⟨1989292945639146568621528994219329811627390531212920484278855104191230945580403226191141,1,8⟩,
  ⟨1989292945639146568621528992612394833861722313723596501076623307576701233512016969606437,1,8⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed214 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes214 H2Masked14Col1_evidence214 2 (assign (assign (assign (blank 14) 0 1) 1 8) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes223 : Array (Step 14) := #[
  .swap 0 10]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence223 : Array (MaskHint 14) := #[
  ⟨1989292945639146568625320241515155701038186682336596456685996332098876288079349912315173,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed223 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes223 H2Masked14Col1_evidence223 1 (assign (assign (assign (blank 14) 0 1) 1 8) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes224 : Array (Step 14) := #[
  .swap 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence224 : Array (MaskHint 14) := #[
  ⟨1989292945640955820015862059747766807677418170731531504660924001896174642016307811591461,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed224 : Closes (assign (assign (assign (blank 14) 0 1) 1 8) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes224 H2Masked14Col1_evidence224 1 (assign (assign (assign (blank 14) 0 1) 1 8) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed174 : Closes (assign (assign (blank 14) 0 1) 1 8) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed175
    | exact H2Masked14Col1_closed176
    | exact H2Masked14Col1_closed177
    | exact H2Masked14Col1_closed186
    | exact H2Masked14Col1_closed187
    | exact H2Masked14Col1_closed196
    | exact H2Masked14Col1_closed205
    | exact H2Masked14Col1_closed214
    | exact H2Masked14Col1_closed223
    | exact H2Masked14Col1_closed224
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes226 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence226 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754116616111132124176551138051221739767306982004604635481220982053,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed226 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes226 H2Masked14Col1_evidence226 1 (assign (assign (assign (blank 14) 0 1) 1 9) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes227 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence227 : Array (MaskHint 14) := #[
  ⟨1989292945639174838178356695664429035293314744022363381750715925870963762886589585696037,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed227 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes227 H2Masked14Col1_evidence227 1 (assign (assign (assign (blank 14) 0 1) 1 9) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes228 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence228 : Array (MaskHint 14) := #[
  ⟨1989292945639146568678818887314780164719074505543252504555489082723849381613297978451237,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed228 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes228 H2Masked14Col1_evidence228 1 (assign (assign (assign (blank 14) 0 1) 1 9) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes229 : Array (Step 14) := #[
  .swap 0 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence229 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624899405331510191590205436729595470687261921080724054341763070305573,1,0⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed229 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes229 H2Masked14Col1_evidence229 1 (assign (assign (assign (blank 14) 0 1) 1 9) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes230 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence230 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898993967924681658967113841541664361799461046563525762162688927013,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed230 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes230 H2Masked14Col1_evidence230 1 (assign (assign (assign (blank 14) 0 1) 1 9) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes231 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 7,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence231 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985920681789365216526590951855688580708321485785778199593362725,1,9⟩,
  ⟨1989292945639146568621529000621978180703372502461370618409087742860681978875467867235621,1,3⟩,
  ⟨1989292945639146568621528994194226003673256737820149622451919297171375252188590559864101,1,9⟩,
  ⟨1989292945639146568621528994194226003673440139061550052364875040271825612811083080672549,1,9⟩,
  ⟨1989292945639146568621528994194226003673257451356883689500099579667736077433626089104677,1,0⟩,
  ⟨1989292945639146568621528994194226003673256737820149622451919297171375252188590559864101,1,0⟩,
  ⟨1989292945639146568621528994194226003667411400293522249044437332771870003744296526030117,1,9⟩,
  ⟨1989292945639146568621528992587287959390883149530855146902838711638912030441237439194405,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed231 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes231 H2Masked14Col1_evidence231 2 (assign (assign (assign (blank 14) 0 1) 1 9) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes240 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 8,
  .swap 0 5,
  .swap 0 5,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence240 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985920680639245271994085170823234219827557323367791920116278565,1,9⟩,
  ⟨1989292945639146568621529000621977030560043988534010108836004137854368601041297143637285,1,3⟩,
  ⟨1989292945639146568621528994194224855026506569541989657039370857538312095334436642891045,1,0⟩,
  ⟨1989292945639146568621528994194224853530111580619811431663573049440927818584218710451493,1,13⟩,
  ⟨1989292945639146568621528994194224853529928892915145068798797588836838283206761718883621,1,13⟩,
  ⟨1989292945639146568621528994194224853529928892915145068798797588836838283206761718883621,1,8⟩,
  ⟨1989292945639146568621528994194224853524082886366161739471353727765556625910125802431781,1,9⟩,
  ⟨1989292945639146568621528992587286809271121304903965049176773784772086946837480277943589,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed240 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes240 H2Masked14Col1_evidence240 2 (assign (assign (assign (blank 14) 0 1) 1 9) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes249 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,0,3,4,5,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence249 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985945788662316106208593698397848494146514706260703849232082213,1,9⟩,
  ⟨1989292945639146568621529000647081988663363185166781609450142415478869971754394177643813,1,9⟩,
  ⟨1989292945639146568621528994219332878115061491403154418503075574380842680557202153284901,1,9⟩,
  ⟨1989292945639146568621528994219332876618483814776309840647254479074052654165706975618341,1,9⟩,
  ⟨1989292945639146568621528994219332876618483814776309840647254479074052654165706975618341,1,9⟩,
  ⟨1989292945639146568621528994219332876618483814776309840647096022749024125490519887717669,1,9⟩,
  ⟨1989292945639146568621528994219329811627402082998933240065209595786406326199275585152293,1,9⟩,
  ⟨1989292945639146568621528992612394833838350508334670849166845911826854116499627326186789,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed249 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes249 H2Masked14Col1_evidence249 2 (assign (assign (assign (blank 14) 0 1) 1 9) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes258 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence258 : Array (MaskHint 14) := #[
  ⟨1989292945639146568625320241515155702533302857326110142008365915967633817187368903779621,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed258 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes258 H2Masked14Col1_evidence258 1 (assign (assign (assign (blank 14) 0 1) 1 9) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes259 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence259 : Array (MaskHint 14) := #[
  ⟨1989292945640955820015862059747766807675968087075742249421768783351213954957742941021477,1,9⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed259 : Closes (assign (assign (assign (blank 14) 0 1) 1 9) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes259 H2Masked14Col1_evidence259 1 (assign (assign (assign (blank 14) 0 1) 1 9) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed225 : Closes (assign (assign (blank 14) 0 1) 1 9) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed226
    | exact H2Masked14Col1_closed227
    | exact H2Masked14Col1_closed228
    | exact H2Masked14Col1_closed229
    | exact H2Masked14Col1_closed230
    | exact H2Masked14Col1_closed231
    | exact H2Masked14Col1_closed240
    | exact H2Masked14Col1_closed249
    | exact H2Masked14Col1_closed258
    | exact H2Masked14Col1_closed259
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes261 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence261 : Array (MaskHint 14) := #[
  ⟨1989293004926505509521754116616111132118319483419109138857591956331224568545603273237797,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed261 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 2 0) :=
  verifyMasks_sound H2Masked14Col1_nodes261 H2Masked14Col1_evidence261 1 (assign (assign (assign (blank 14) 0 1) 1 10) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes262 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence262 : Array (MaskHint 14) := #[
  ⟨1989292945639174838178356689236676858257342580684896541196987314065888554168111278204197,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed262 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 3 0) :=
  verifyMasks_sound H2Masked14Col1_nodes262 H2Masked14Col1_evidence262 1 (assign (assign (assign (blank 14) 0 1) 1 10) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes263 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence263 : Array (MaskHint 14) := #[
  ⟨1989292945639146568678818880887073962549328318871536414412574980194282735068485179024677,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed263 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 4 0) :=
  verifyMasks_sound H2Masked14Col1_nodes263 H2Masked14Col1_evidence263 1 (assign (assign (assign (blank 14) 0 1) 1 10) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes264 : Array (Step 14) := #[
  .row 2 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 5,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence264 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624899397296816905327545247493683699565622099363248138115334003893541,1,10⟩,
  ⟨1989292945639146568621529405570413224431178955297219065907571149649537281131751725737253,1,10⟩,
  ⟨1989292945639146568621529405570364184597255273051046045513926794032716622867909846639909,1,0⟩,
  ⟨1989292945639146568621529405570364184597437960755712408358736757683211545171793762723109,1,6⟩,
  ⟨1989292945639146568621529405570364184597255273051046045493961297079122009794336771155237,1,7⟩,
  ⟨1989292945639146568621529405570364184597255273051046045493644384429064952443962595353893,1,8⟩,
  ⟨1989292945639146568621529405570364184573871246853751598802702339755661481479841850467621,1,10⟩,
  ⟨1989292945639146568621529403963423075353029182903145199796372243773027858026934027298085,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed264 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 5 0) :=
  verifyMasks_sound H2Masked14Col1_nodes264 H2Masked14Col1_evidence264 2 (assign (assign (assign (blank 14) 0 1) 1 10) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes273 : Array (Step 14) := #[
  .row 2 #[0,0,1,0,2,3,4,5,6,7,0,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence273 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985933231395372740255305499763112292442936437465747936490431781,1,10⟩,
  ⟨1989292945639146568621528994206827714499940498604694068398369840401067116661982308476197,1,4⟩,
  ⟨1989292945639146568621528994206778674642632076537380248333525998317801205336077317317925,1,10⟩,
  ⟨1989292945639146568621528994206778674642815477778780678226199331814599895534622586840357,1,10⟩,
  ⟨1989292945639146568621528994206778674642632879277095109483916437353383450750611619194149,1,10⟩,
  ⟨1989292945639146568621528994206778674642632076537380248313243588714149534912130066031909,1,10⟩,
  ⟨1989292945639146568621528994206778674642632790161226601293501030507191317010072433206565,1,10⟩,
  ⟨1989292945639146568621528992599837565398406789390871403948845975100681429448612805748005,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed273 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 6 0) :=
  verifyMasks_sound H2Masked14Col1_nodes273 H2Masked14Col1_evidence273 2 (assign (assign (assign (blank 14) 0 1) 1 10) 6 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes282 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence282 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898987527668873505070163308729070413551476612343024545788371281189,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed282 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 7 0) :=
  verifyMasks_sound H2Masked14Col1_nodes282 H2Masked14Col1_evidence282 1 (assign (assign (assign (blank 14) 0 1) 1 10) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes283 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence283 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898987527667724881703352205507595773567748231192216555284195583269,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed283 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 8 0) :=
  verifyMasks_sound H2Masked14Col1_nodes283 H2Masked14Col1_evidence283 1 (assign (assign (assign (blank 14) 0 1) 1 10) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes284 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence284 : Array (MaskHint 14) := #[
  ⟨1989292945639146568624898987552772682961455790334828055983504376181917873125933891069221,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed284 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 9 0) :=
  verifyMasks_sound H2Masked14Col1_nodes284 H2Masked14Col1_evidence284 1 (assign (assign (assign (blank 14) 0 1) 1 10) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes285 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence285 : Array (MaskHint 14) := #[
  ⟨1989292945639146568625320235087403525497342111970184949133685770450314204429981658260773,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed285 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 10 0) :=
  verifyMasks_sound H2Masked14Col1_nodes285 H2Masked14Col1_evidence285 1 (assign (assign (assign (blank 14) 0 1) 1 10) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes286 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence286 : Array (MaskHint 14) := #[
  ⟨1989292945640955820015862059747766807670110662544876990049623168128941556494080897590565,1,10⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed286 : Closes (assign (assign (assign (blank 14) 0 1) 1 10) 11 0) :=
  verifyMasks_sound H2Masked14Col1_nodes286 H2Masked14Col1_evidence286 1 (assign (assign (assign (blank 14) 0 1) 1 10) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed260 : Closes (assign (assign (blank 14) 0 1) 1 10) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed261
    | exact H2Masked14Col1_closed262
    | exact H2Masked14Col1_closed263
    | exact H2Masked14Col1_closed264
    | exact H2Masked14Col1_closed273
    | exact H2Masked14Col1_closed282
    | exact H2Masked14Col1_closed283
    | exact H2Masked14Col1_closed284
    | exact H2Masked14Col1_closed285
    | exact H2Masked14Col1_closed286
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes287 : Array (Step 14) := #[
  .col 0 #[0,0,1,2,3,4,5,6,7,8,9,10,0,0],
  .swap 0 2,
  .swap 0 3,
  .swap 0 4,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence287 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989293004926505509521754121436876223547067797630212066887976049625297953267215525881125,1,0⟩,
  ⟨1989292945639174838174986702331032140327888217377222246631425376248531742658875083859237,1,0⟩,
  ⟨1989292945639146568675448892374497330337201137028009849221144301760592272654321153615141,1,0⟩,
  ⟨1989292945639146568621529410391227357237562145562461270778237119843229151072627908289829,1,11⟩,
  ⟨1989292945639146568621528999027641847282939751875622620700269419414171548881809594262821,1,11⟩,
  ⟨1989292945639146568621528999015089176307707256236809400200881236891150456732003708839205,1,11⟩,
  ⟨1989292945639146568621528999015088027684340445133587925560897508509999648741499533141285,1,11⟩,
  ⟨1989292945639146568621528999040196050749328608491301490792073697748227410711769865659685,1,11⟩,
  ⟨1989292945639146568621950248181758807567887748662510654568123832632957392920745463915813,1,11⟩,
  ⟨1989292945640955820019232057901925729073192710453780548404182169047324875149615197201701,1,11⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed287 : Closes (assign (assign (blank 14) 0 1) 1 11) :=
  verifyMasks_sound H2Masked14Col1_nodes287 H2Masked14Col1_evidence287 2 (assign (assign (blank 14) 0 1) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_nodes298 : Array (Step 14) := #[
  .row 2 #[0,0,1,2,3,4,5,6,7,8,9,10,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 1 2,
  .swap 1 2,
  .swap 0 2,
  .swap 0 2,
  .swap 1 2,
  .swap 1 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Masked14Col1_evidence298 : Array (MaskHint 14) := #[
  ⟨0,0,0⟩,
  ⟨1989292945639146568624898985920680255396470502913801659036625554537744275633026012423461,1,13⟩,
  ⟨1989292945639146568621529000622025688071156665889913134174734279500518161351727109252389,1,13⟩,
  ⟨1989292945639146568621529000622025688071156665889913134195016689104169831775674360538405,13,4⟩,
  ⟨1989292945639146568621529000622025688071156665889913134195016689104169831775674360538405,13,5⟩,
  ⟨1989292945639146568621529000622025688071156665889913134195016689104169831775674360538405,1,6⟩,
  ⟨1989292945639146568621529000622025688071156665889913134195016689104169831775674360538405,1,7⟩,
  ⟨1989292945639146568621529000622025688071156665889913134195016689104169831775674360538405,13,8⟩,
  ⟨1989292945639146568621529000622025688071156665889913134195016689104169831775674360538405,13,9⟩,
  ⟨1989292945639146568621529000622025688071156665889913134174734279500518161351727109252389,1,13⟩,
  ⟨1989292945639146568624898985920680255396470502913801659036625554537744275633026012423461,1,13⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed298 : Closes (assign (assign (blank 14) 0 1) 1 13) :=
  verifyMasks_sound H2Masked14Col1_nodes298 H2Masked14Col1_evidence298 2 (assign (assign (blank 14) 0 1) 1 13) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Masked14Col1_closed0 : Closes (assign (blank 14) 0 1) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Masked14Col1_closed1
    | exact H2Masked14Col1_closed20
    | exact H2Masked14Col1_closed31
    | exact H2Masked14Col1_closed42
    | exact H2Masked14Col1_closed61
    | exact H2Masked14Col1_closed88
    | exact H2Masked14Col1_closed131
    | exact H2Masked14Col1_closed174
    | exact H2Masked14Col1_closed225
    | exact H2Masked14Col1_closed260
    | exact H2Masked14Col1_closed287
    | exact H2Masked14Col1_closed298
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem H2Masked14Col1_partial : Closes (assign (blank 14) 0 1) := H2Masked14Col1_closed0
end H2PartialExample
end

noncomputable section
namespace H2PartialExample
open H2SmallSwap H2PartialCover H2PartialSound

theorem H2Boundary14Col1_class (p : Equiv.Perm (Fin 14)) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (q : p 0=1) (v : Fin 14) (pv : p v=0) (distinct : v.rev≠v)
    (order : 1≤ edgeDepth v) : Successful p := by
  have base:=extends_blank p
  have edge:=extends_assign base turn (0:Fin 14) 1 q
  exact H2Masked14Col1_partial p turn edge

end H2PartialExample
end

namespace H2PartialCover
open Finset H2SmallSwap H2PartialSound
theorem oriented_for {n : ℕ} (r : Fin n) (pair : r.rev≠r) (P : ℕ → Prop)
    (check : ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p →
     (p r).val<n/2 → (p r).val≤edgeDepth (p.symm r) → P (p r).val → Successful p) :
    ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p → P (min (edgeDepth (p r)) (edgeDepth (p.symm r))) → Successful p := by
  have ordered (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p)
      (le : edgeDepth (p r)≤edgeDepth (p.symm r)) (hp : P (edgeDepth (p r))) : Successful p := by
    by_cases low : (p r).val<n/2
    · exact check p turn low (by simpa only [low_depth (p r) low] using le) (by simpa only [low_depth (p r) low] using hp)
    let q := Fin.revPerm*p
    have qt : Fin.revPerm*q*Fin.revPerm=q := by
      apply Equiv.ext
      intro i
      change (p i.rev).rev.rev=(p i).rev
      simpa using central turn i
    have nofix : (p r).rev≠p r := by
      rw [←central turn r]
      exact p.injective.ne pair
    have dn : (p r).rev.val≠(p r).val := fun e => nofix (Fin.ext e)
    have qlow : (q r).val<n/2 := by
      change (p r).rev.val<n/2
      have bound:=(p r).isLt
      rw [Fin.val_rev] at dn ⊢
      omega
    have first : edgeDepth (q r)=edgeDepth (p r) := edgeDepth_rev (p r)
    have second : edgeDepth (q.symm r)=edgeDepth (p.symm r) := by
      change edgeDepth (p.symm r.rev)=_
      rw [central (inverse_central p turn),edgeDepth_rev]
    have ord : (q r).val≤edgeDepth (q.symm r) := by
      rw [←low_depth _ qlow,first,second]
      exact le
    obtain ⟨x,y,ne,legal,hit⟩ := check q qt qlow ord (by rwa [←low_depth _ qlow,first])
    refine ⟨x,y,ne,legal,?_⟩
    change 4≤(colors (fun i => (p (Equiv.swap x y i)).rev) \ colors (fun i => (p i).rev)).card at hit
    rwa [flip_colors,flip_colors] at hit
  intro p turn hp
  rcases le_total (edgeDepth (p r)) (edgeDepth (p.symm r)) with le|le
  · exact ordered p turn le (by simpa [min_eq_left le] using hp)
  · exact successful_of_inverse p turn (ordered p.symm (inverse_central p turn) le (by simpa [min_eq_right le] using hp))


end H2PartialCover

open H2PartialCover H2PartialSound H2SmallSwap H2PartialExample
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p turn band
  refine oriented_for (0 : Fin 14) (by decide) (fun a => a ≤ 1) ?_ p turn band
  intro q qt low ord inband
  have sep : (q.symm 0).rev ≠ q.symm 0 := by
    rw [←H2SmallSwap.central (inverse_central q qt)]
    exact q.symm.injective.ne (by decide)
  have each (a : Fin 14) (qa : q 0 = a) : Successful q := by
    rw [qa] at low ord inband
    fin_cases a <;> first
      | exact H2Boundary14Col0_class q qt qa (q.symm 0) (q.apply_symm_apply 0) sep ord
      | exact H2Boundary14Col1_class q qt qa (q.symm 0) (q.apply_symm_apply 0) sep ord
      | exfalso; revert inband low; decide +kernel
  exact each (q 0) rfl
