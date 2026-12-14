import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1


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
namespace H2PartialExample
open H2SmallSwap H2PartialCover


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes1 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,4,0,5,12,13,14,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 1 4,
  .swap 0 1,
  .row 2 #[0,0,6,7,0,8,0,9,0,10,11,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 5,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 8,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed1 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 1 0) :=
  verify_sound H2Tree13Col4_nodes1 3 (assign (assign (assign (blank 13) 6 6) 0 4) 1 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes16 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,4,0,11,0,18,25,32,0],
  .swap 1 2,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,5,6,7,0,8,9,10,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .col 1 #[0,0,0,12,13,14,0,15,16,17,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .col 1 #[0,0,0,19,20,21,0,22,23,24,0,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,26,27,28,0,29,30,31,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 2 #[0,0,0,33,34,35,0,36,37,38,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed16 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 2 0) :=
  verify_sound H2Tree13Col4_nodes16 3 (assign (assign (assign (blank 13) 6 6) 0 4) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes55 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,4,0,11,0,18,25,32,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .col 1 #[0,0,5,0,6,7,0,8,9,0,10,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 1 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .col 1 #[0,0,12,0,13,14,0,15,16,0,17,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2,
  .col 1 #[0,0,19,0,20,21,0,22,23,0,24,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2,
  .col 1 #[0,0,26,0,27,28,0,29,30,0,31,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 9]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed55 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 3 0) :=
  verify_sound H2Tree13Col4_nodes55 3 (assign (assign (assign (blank 13) 6 6) 0 4) 3 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes88 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,4,0,11,0,18,19,20,0],
  .swap 0 1,
  .swap 1 4,
  .swap 1 4,
  .col 1 #[0,0,5,6,0,7,0,8,0,9,10,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,12,13,0,14,0,15,0,16,17,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 1 8,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed88 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 4 0) :=
  verify_sound H2Tree13Col4_nodes88 3 (assign (assign (assign (blank 13) 6 6) 0 4) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes109 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,10,0,11,0,18,25,32,0],
  .swap 0 1,
  .swap 1 5,
  .col 1 #[0,0,4,5,6,0,0,0,7,8,9,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 5,
  .swap 0 5,
  .swap 0 1,
  .blocked 0 1,
  .col 1 #[0,0,12,13,14,0,0,0,15,16,17,0,0],
  .swap 0 1,
  .swap 1 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,19,20,21,0,0,0,22,23,24,0,0],
  .swap 0 1,
  .swap 0 5,
  .swap 0 1,
  .swap 0 4,
  .swap 0 3,
  .swap 0 1,
  .col 1 #[0,0,26,27,28,0,0,0,29,30,31,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .row 2 #[0,0,33,34,0,35,0,36,0,37,38,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed109 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 5 0) :=
  verify_sound H2Tree13Col4_nodes109 3 (assign (assign (assign (blank 13) 6 6) 0 4) 5 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes148 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,10,0,17,0,18,25,32,0],
  .swap 0 1,
  .swap 1 7,
  .col 1 #[0,0,4,5,6,0,0,0,7,8,9,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 7,
  .swap 0 1,
  .col 1 #[0,0,11,12,13,0,0,0,14,15,16,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 2,
  .blocked 0 11,
  .col 1 #[0,0,19,20,21,0,0,0,22,23,24,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 3,
  .swap 0 2,
  .col 1 #[0,0,26,27,28,0,0,0,29,30,31,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed148 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 7 0) :=
  verify_sound H2Tree13Col4_nodes148 3 (assign (assign (assign (blank 13) 6 6) 0 4) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes181 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,10,0,17,0,24,31,32,0],
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,4,5,0,6,0,7,0,8,9,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,11,12,0,13,0,14,0,15,16,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,18,19,0,20,0,21,0,22,23,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,25,26,0,27,0,28,0,29,30,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 1 4,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed181 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 8 0) :=
  verify_sound H2Tree13Col4_nodes181 3 (assign (assign (assign (blank 13) 6 6) 0 4) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes214 : Array (Step 13) := #[
  .row 1 #[0,1,2,3,0,10,0,17,0,24,31,32,0],
  .swap 1 9,
  .swap 1 9,
  .col 1 #[0,0,4,0,5,6,0,7,8,0,9,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 1 2,
  .col 1 #[0,0,11,0,12,13,0,14,15,0,16,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 3,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,18,0,19,20,0,21,22,0,23,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 3,
  .swap 0 5,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,25,0,26,27,0,28,29,0,30,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed214 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 9 0) :=
  verify_sound H2Tree13Col4_nodes214 3 (assign (assign (assign (blank 13) 6 6) 0 4) 9 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes247 : Array (Step 13) := #[
  .row 1 #[0,1,8,15,0,22,0,29,0,36,37,38,0],
  .col 2 #[0,0,0,2,3,4,0,5,6,7,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,9,10,11,0,12,13,14,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,16,17,18,0,19,20,21,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .col 1 #[0,0,0,23,24,25,0,26,27,28,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,30,31,32,0,33,34,35,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 2,
  .swap 0 1,
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed247 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 10 0) :=
  verify_sound H2Tree13Col4_nodes247 3 (assign (assign (assign (blank 13) 6 6) 0 4) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col4_nodes286 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,4,0,11,18,19,20,0,0],
  .swap 1 2,
  .swap 1 9,
  .swap 1 4,
  .row 2 #[0,0,5,6,0,7,0,8,0,9,10,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 2,
  .swap 0 1,
  .swap 0 1,
  .row 2 #[0,0,12,13,0,14,0,15,0,16,17,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 2,
  .swap 0 1,
  .swap 0 1,
  .swap 1 4,
  .swap 1 3,
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed286 : Closes (assign (assign (assign (blank 13) 6 6) 0 4) 11 0) :=
  verify_sound H2Tree13Col4_nodes286 3 (assign (assign (assign (blank 13) 6 6) 0 4) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col4_closed0 : Closes (assign (assign (blank 13) 6 6) 0 4) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Tree13Col4_closed1
    | exact H2Tree13Col4_closed16
    | exact H2Tree13Col4_closed55
    | exact H2Tree13Col4_closed88
    | exact H2Tree13Col4_closed109
    | exact H2Tree13Col4_closed148
    | exact H2Tree13Col4_closed181
    | exact H2Tree13Col4_closed214
    | exact H2Tree13Col4_closed247
    | exact H2Tree13Col4_closed286
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem H2Tree13Col4_partial : Closes (assign (assign (blank 13) 6 6) 0 4) := H2Tree13Col4_closed0
end H2PartialExample
end

noncomputable section
namespace H2PartialExample
open H2SmallSwap H2PartialCover


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes1 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,4,0,11,18,19,26,0,0],
  .swap 0 1,
  .swap 1 3,
  .swap 0 1,
  .row 2 #[0,0,5,6,7,0,0,0,8,9,10,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .row 2 #[0,0,12,13,14,0,0,0,15,16,17,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .row 2 #[0,0,20,21,22,0,0,0,23,24,25,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 1 2,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed1 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 1 0) :=
  verify_sound H2Tree13Col5_nodes1 3 (assign (assign (assign (blank 13) 6 6) 0 5) 1 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes28 : Array (Step 13) := #[
  .row 1 #[0,1,2,9,10,0,0,0,17,24,31,38,0],
  .swap 1 2,
  .col 1 #[0,0,0,3,4,5,0,6,7,8,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,0,11,12,13,0,14,15,16,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,0,18,19,20,0,21,22,23,0,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,25,26,27,0,28,29,30,0,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,0,32,33,34,0,35,36,37,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed28 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 2 0) :=
  verify_sound H2Tree13Col5_nodes28 3 (assign (assign (assign (blank 13) 6 6) 0 5) 2 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes68 : Array (Step 13) := #[
  .swap 1 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed68 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 1) :=
  verify_sound H2Tree13Col5_nodes68 1 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes69 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed69 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 2) :=
  verify_sound H2Tree13Col5_nodes69 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes76 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed76 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 3) :=
  verify_sound H2Tree13Col5_nodes76 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes83 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed83 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 4) :=
  verify_sound H2Tree13Col5_nodes83 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes90 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 3 8,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed90 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 8) :=
  verify_sound H2Tree13Col5_nodes90 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes97 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 1 2,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed97 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 9) :=
  verify_sound H2Tree13Col5_nodes97 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes104 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed104 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 10) :=
  verify_sound H2Tree13Col5_nodes104 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes111 : Array (Step 13) := #[
  .row 2 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 1 3,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed111 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 11) :=
  verify_sound H2Tree13Col5_nodes111 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed67 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 3 0) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Tree13Col5_closed68
    | exact H2Tree13Col5_closed69
    | exact H2Tree13Col5_closed76
    | exact H2Tree13Col5_closed83
    | exact H2Tree13Col5_closed90
    | exact H2Tree13Col5_closed97
    | exact H2Tree13Col5_closed104
    | exact H2Tree13Col5_closed111
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes118 : Array (Step 13) := #[
  .row 1 #[0,1,2,9,10,0,0,0,17,24,31,38,0],
  .swap 1 4,
  .col 1 #[0,0,3,4,0,5,0,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 2,
  .swap 0 4,
  .col 1 #[0,0,11,12,0,13,0,14,0,15,16,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 4,
  .swap 0 1,
  .swap 3 8,
  .swap 0 1,
  .col 1 #[0,0,18,19,0,20,0,21,0,22,23,0,0],
  .swap 0 1,
  .swap 0 4,
  .swap 0 1,
  .swap 0 4,
  .swap 1 8,
  .swap 0 1,
  .col 1 #[0,0,25,26,0,27,0,28,0,29,30,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 1 8,
  .swap 0 1,
  .col 1 #[0,0,32,33,0,34,0,35,0,36,37,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .row 2 #[0,0,39,40,41,0,0,0,42,43,44,0,0],
  .swap 0 2,
  .swap 0 4,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed118 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 4 0) :=
  verify_sound H2Tree13Col5_nodes118 3 (assign (assign (assign (blank 13) 6 6) 0 5) 4 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes164 : Array (Step 13) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed164 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 1) :=
  verify_sound H2Tree13Col5_nodes164 1 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes165 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed165 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 2) :=
  verify_sound H2Tree13Col5_nodes165 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes172 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 4,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed172 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 3) :=
  verify_sound H2Tree13Col5_nodes172 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes179 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed179 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 4) :=
  verify_sound H2Tree13Col5_nodes179 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes186 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed186 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 8) :=
  verify_sound H2Tree13Col5_nodes186 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes193 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 4,
  .swap 0 4,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed193 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 9) :=
  verify_sound H2Tree13Col5_nodes193 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes200 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 4,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed200 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 10) :=
  verify_sound H2Tree13Col5_nodes200 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes207 : Array (Step 13) := #[
  .row 2 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed207 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 11) :=
  verify_sound H2Tree13Col5_nodes207 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed163 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 5 0) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Tree13Col5_closed164
    | exact H2Tree13Col5_closed165
    | exact H2Tree13Col5_closed172
    | exact H2Tree13Col5_closed179
    | exact H2Tree13Col5_closed186
    | exact H2Tree13Col5_closed193
    | exact H2Tree13Col5_closed200
    | exact H2Tree13Col5_closed207
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes214 : Array (Step 13) := #[
  .row 1 #[0,1,2,9,16,0,0,0,23,30,37,44,0],
  .swap 0 1,
  .col 1 #[0,0,3,4,5,0,0,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,10,11,12,0,0,0,13,14,15,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,17,18,19,0,0,0,20,21,22,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,24,25,26,0,0,0,27,28,29,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .col 1 #[0,0,31,32,33,0,0,0,34,35,36,0,0],
  .swap 0 5,
  .swap 0 1,
  .swap 0 4,
  .swap 0 4,
  .swap 0 1,
  .swap 0 2,
  .col 1 #[0,0,38,39,40,0,0,0,41,42,43,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 5]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed214 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 7 0) :=
  verify_sound H2Tree13Col5_nodes214 3 (assign (assign (assign (blank 13) 6 6) 0 5) 7 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes259 : Array (Step 13) := #[
  .row 1 #[0,1,2,9,16,0,0,0,23,30,31,38,0],
  .swap 1 8,
  .col 1 #[0,0,3,4,0,5,0,6,0,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,10,11,0,12,0,13,0,14,15,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 2,
  .col 1 #[0,0,17,18,0,19,0,20,0,21,22,0,0],
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 2,
  .col 1 #[0,0,24,25,0,26,0,27,0,28,29,0,0],
  .swap 0 1,
  .swap 3 8,
  .swap 0 1,
  .swap 0 1,
  .swap 1 3,
  .swap 0 1,
  .swap 0 4,
  .col 1 #[0,0,32,33,0,34,0,35,0,36,37,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 4,
  .swap 0 1,
  .swap 0 1,
  .swap 1 4]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed259 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 8 0) :=
  verify_sound H2Tree13Col5_nodes259 3 (assign (assign (assign (blank 13) 6 6) 0 5) 8 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes299 : Array (Step 13) := #[
  .row 2 #[0,0,1,2,3,0,0,0,4,5,6,0,0],
  .swap 0 1,
  .swap 1 2,
  .swap 1 2,
  .swap 1 2,
  .swap 1 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed299 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 1) :=
  verify_sound H2Tree13Col5_nodes299 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes306 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 1 3,
  .swap 0 3,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed306 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 2) :=
  verify_sound H2Tree13Col5_nodes306 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes313 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 0 3,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed313 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 3) :=
  verify_sound H2Tree13Col5_nodes313 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes320 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3,
  .swap 0 3,
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed320 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 4) :=
  verify_sound H2Tree13Col5_nodes320 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes327 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 1 2,
  .swap 0 3,
  .swap 0 1,
  .swap 0 3,
  .swap 0 1,
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed327 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 8) :=
  verify_sound H2Tree13Col5_nodes327 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes334 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 3,
  .swap 0 3,
  .swap 0 3,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed334 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 9) :=
  verify_sound H2Tree13Col5_nodes334 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes341 : Array (Step 13) := #[
  .col 1 #[0,0,1,0,2,3,0,4,5,0,6,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed341 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 10) :=
  verify_sound H2Tree13Col5_nodes341 2 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes348 : Array (Step 13) := #[
  .swap 1 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed348 : Closes (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 11) :=
  verify_sound H2Tree13Col5_nodes348 1 (assign (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed298 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 9 0) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Tree13Col5_closed299
    | exact H2Tree13Col5_closed306
    | exact H2Tree13Col5_closed313
    | exact H2Tree13Col5_closed320
    | exact H2Tree13Col5_closed327
    | exact H2Tree13Col5_closed334
    | exact H2Tree13Col5_closed341
    | exact H2Tree13Col5_closed348
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes349 : Array (Step 13) := #[
  .row 1 #[0,1,2,9,16,0,0,0,23,30,31,32,0],
  .swap 1 10,
  .col 1 #[0,0,0,3,4,5,0,6,7,8,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .col 1 #[0,0,0,10,11,12,0,13,14,15,0,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .col 1 #[0,0,0,17,18,19,0,20,21,22,0,0,0],
  .swap 0 3,
  .swap 0 2,
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .col 1 #[0,0,0,24,25,26,0,27,28,29,0,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 0 1,
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed349 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 10 0) :=
  verify_sound H2Tree13Col5_nodes349 3 (assign (assign (assign (blank 13) 6 6) 0 5) 10 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Tree13Col5_nodes382 : Array (Step 13) := #[
  .col 1 #[0,0,1,2,9,10,0,17,18,19,20,0,0],
  .swap 0 1,
  .row 2 #[0,0,3,4,5,0,0,0,6,7,8,0,0],
  .swap 0 1,
  .swap 0 1,
  .swap 1 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 2,
  .swap 1 8,
  .row 2 #[0,0,11,12,13,0,0,0,14,15,16,0,0],
  .swap 0 5,
  .swap 0 1,
  .swap 0 1,
  .swap 1 2,
  .swap 0 1,
  .swap 0 1,
  .swap 1 5,
  .swap 1 4,
  .swap 1 3,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed382 : Closes (assign (assign (assign (blank 13) 6 6) 0 5) 11 0) :=
  verify_sound H2Tree13Col5_nodes382 3 (assign (assign (assign (blank 13) 6 6) 0 5) 11 0) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Tree13Col5_closed0 : Closes (assign (assign (blank 13) 6 6) 0 5) := by
  apply branch_col 0 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Tree13Col5_closed1
    | exact H2Tree13Col5_closed28
    | exact H2Tree13Col5_closed67
    | exact H2Tree13Col5_closed118
    | exact H2Tree13Col5_closed163
    | exact H2Tree13Col5_closed214
    | exact H2Tree13Col5_closed259
    | exact H2Tree13Col5_closed298
    | exact H2Tree13Col5_closed349
    | exact H2Tree13Col5_closed382
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem H2Tree13Col5_partial : Closes (assign (assign (blank 13) 6 6) 0 5) := H2Tree13Col5_closed0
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

namespace H2PartialCover
open H2SmallSwap H2PartialSound
theorem half_for {n : ℕ} (r : Fin n) (rPair : r.rev≠r) (P : ℕ → Prop)
    (small : ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p →
      (p r).val<n/2 → P (p r).val → Successful p) : ∀ p : Equiv.Perm (Fin n), Fin.revPerm*p*Fin.revPerm=p → P (min (p r).val (p r).rev.val) → Successful p := by
  intro p turn band
  by_cases low : (p r).val<n/2
  · apply small p turn low
    have e : (p r).val ≤ (p r).rev.val := by rw [Fin.val_rev]; omega
    simpa only [min_eq_left e] using band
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
  have little : (q r).val<n/2 := by
    change (p r).rev.val<n/2
    rw [Fin.val_rev] at different ⊢
    omega
  obtain ⟨x,y,xy,legal,g⟩ := small q hq little (by
    change P (p r).rev.val
    have e : (p r).rev.val ≤ (p r).val := by rw [Fin.val_rev]; omega
    simpa only [min_eq_right e] using band)
  refine ⟨x,y,xy,legal,?_⟩
  change 4≤(colors (fun i => (p (Equiv.swap x y i)).rev) \ colors (fun i => (p i).rev)).card at g
  rwa [flip_colors,flip_colors] at g


end H2PartialCover

open H2PartialCover H2PartialSound H2SmallSwap H2PartialExample
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro p turn band
  refine half_for (0 : Fin 13) (by decide) (fun a => 4 ≤ a) ?_ p turn band
  intro q qt low inband
  have center : q 6 = 6 := central_mid (m := 6) q qt 6 rfl
  have init := extends_assign (extends_blank q) qt (6 : Fin 13) 6 center
  have each (a : Fin 13) (qa : q 0 = a) : Successful q := by
    rw [qa] at low inband
    have ab := extends_assign init qt (0 : Fin 13) a qa
    fin_cases a <;> first
      | exact H2Tree13Col4_partial q qt ab
      | exact H2Tree13Col5_partial q qt ab
      | exfalso; revert inband low; decide +kernel
  exact each (q 0) rfl
