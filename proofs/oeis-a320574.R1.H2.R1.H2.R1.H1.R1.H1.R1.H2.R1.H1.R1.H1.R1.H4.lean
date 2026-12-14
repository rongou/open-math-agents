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
namespace H2PartialExample.Sub14_6_6
open H2SmallSwap H2PartialCover


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes1 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence1 : Array (MatrixHint 14) := #[
  ⟨7067388259115144260976461424401860354598208204173632154241478755928646949,6,1,⟨3900,3900,⟨510,680⟩,⟨510,680⟩,#[1,12286,4094,4094,4094,4094,4606,2046,2046,1982,1982,2110,64,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed1 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 1) :=
  verifyMatrix_sound H2Boundary14Col6_nodes1 H2Boundary14Col6_evidence1 1 (assign (assign (assign (blank 14) 0 6) 6 0) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes2 : Array (Step 14) := #[
  .row 2 #[0,1,0,2,3,4,0,0,5,6,7,0,8,0],
  .swap 0 1,
  .swap 1 6,
  .swap 1 6,
  .swap 1 6,
  .blocked 0 1,
  .swap 1 6,
  .swap 1 6,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence2 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨8034690223540000624957935776115741398797411292205637799650597,6,2,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,2046,4350,3070,1022,990,2526,1054,576,32,2]⟩⟩,
  ⟨6427755244296950186909646832154902741363825691023151201658149,2,0,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,3582,3070,3822,1774,1262,366,528,32,2]⟩⟩,
  ⟨6427755244296950186735762542658303186534041266625517645604133,2,0,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,3070,3546,1406,1406,254,520,32,2]⟩⟩,
  ⟨6427755244296950186735762542658303186534041266625517645604133,2,0,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,3070,3510,1534,1534,124,516,32,2]⟩⟩,
  ⟨6427755244296950186735767859570286326197532881853758766982437,0,0,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,3070,3510,1534,1534,124,514,32,2]⟩⟩,
  ⟨6427755244296950186735762542658303186534041266625517645604133,2,0,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,3070,3546,1406,1406,126,516,32,2]⟩⟩,
  ⟨6427755244296950186735422260291382248070577892018085877392677,2,0,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,2558,3070,3822,1774,1262,110,520,32,2]⟩⟩,
  ⟨6427752179282471940256285380815275047250797672035946920813861,6,2,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,6142,254,3070,1022,990,2526,30,544,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed2 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 2) :=
  verifyMatrix_sound H2Boundary14Col6_nodes2 H2Boundary14Col6_evidence2 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes11 : Array (Step 14) := #[
  .col 1 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 4,
  .swap 0 1,
  .swap 0 5,
  .swap 1 6,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence11 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨6427755244296938322913546813142295522488659631930502909666597,6,1,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,3070,4862,1502,2046,1534,2430,574,192,16,2]⟩⟩,
  ⟨1527269300476860475973362893097389001634426241033509,6,3,⟨2868,2868,⟨222,552⟩,⟨222,552⟩,#[1,12286,4094,3070,7166,4030,1502,2558,1534,574,358,190,16,2]⟩⟩,
  ⟨1527281476683398841205963550124684421905521795540261,6,1,⟨3372,2868,⟨366,648⟩,⟨222,552⟩,#[1,12286,4094,7166,4094,3070,1502,2046,766,878,382,190,16,2]⟩⟩,
  ⟨1527269701890274299403865757728897532335069192398117,6,3,⟨3612,2868,⟨454,672⟩,⟨222,552⟩,#[1,9726,8190,4094,4030,4030,1502,766,510,894,382,190,16,2]⟩⟩,
  ⟨1527269345078351122913895493157407475804294310405413,6,12,⟨3612,2868,⟨454,672⟩,⟨222,552⟩,#[1,13822,4094,4094,4030,4094,1502,766,510,894,382,190,16,2]⟩⟩,
  ⟨1527270415513780370016885348408421188318214829253925,3,0,⟨3372,2868,⟨366,648⟩,⟨222,552⟩,#[1,12286,8190,3070,4094,3070,1502,2046,254,878,382,190,16,2]⟩⟩,
  ⟨1527280718458402123652411359385144597595517303006501,6,3,⟨2868,2868,⟨222,552⟩,⟨222,552⟩,#[1,12286,4094,7166,3070,4030,1502,2558,1534,574,358,190,16,2]⟩⟩,
  ⟨6427752178557385154320722233585671693058339043604410112812325,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,7166,766,1502,2046,1534,2430,62,160,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed11 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 3) :=
  verifyMatrix_sound H2Boundary14Col6_nodes11 H2Boundary14Col6_evidence11 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes21 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence21 : Array (MatrixHint 14) := #[
  ⟨6427752179304406596682681352964657631004741423379707927602469,6,1,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,3582,5118,2046,1758,1790,2302,318,96,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed21 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 1) :=
  verifyMatrix_sound H2Boundary14Col6_nodes21 H2Boundary14Col6_evidence21 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes22 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence22 : Array (MatrixHint 14) := #[
  ⟨1527281833321432411287351120202900744653431213794597,6,2,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,2046,3546,1406,894,254,32,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed22 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 2) :=
  verifyMatrix_sound H2Boundary14Col6_nodes22 H2Boundary14Col6_evidence22 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes23 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence23 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888069803420045476320179738776053029,6,3,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3006,1022,510,118,48,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed23 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 3) :=
  verifyMatrix_sound H2Boundary14Col6_nodes23 H2Boundary14Col6_evidence23 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes24 : Array (Step 14) := #[
  .swap 1 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence24 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888718840527362329773746050817205541,4,0,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16382,8190,8190,8190,4094,2046,3070,510,510,120,36,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed24 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 5) :=
  verifyMatrix_sound H2Boundary14Col6_nodes24 H2Boundary14Col6_evidence24 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 5) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes25 : Array (Step 14) := #[
  .row 3 #[0,1,2,3,0,0,0,0,0,0,4,5,6,0],
  .swap 0 3,
  .blocked 0 1,
  .swap 0 2,
  .swap 1 6,
  .swap 0 7,
  .swap 1 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence25 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨1498050730138709774921679094476884181271828361520421,6,1,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12190,3694,3822,4606,1726,1646,2286,254,312,66,34,8,2]⟩⟩,
  ⟨1496589585487866902723887105972371434238453617141029,0,0,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14174,5566,7678,2942,3578,2038,1022,378,248,34,34,8,2]⟩⟩,
  ⟨1496589585226530127336036585650347202297041845101861,6,8,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16182,7134,7134,1534,2934,990,476,508,120,18,34,8,2]⟩⟩,
  ⟨1496589585226530127985073692967200655863353886254373,4,0,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16150,7134,8158,1534,2934,990,476,508,122,10,34,8,2]⟩⟩,
  ⟨1496589585313642413937116349236365691721329560397093,6,13,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14110,5566,7678,894,3578,2038,1022,378,124,18,34,8,2]⟩⟩,
  ⟨1496589183899888474942229126572731352955449417016613,4,0,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12062,3950,7918,510,1726,1646,2286,254,56,34,34,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed25 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 8) :=
  verifyMatrix_sound H2Boundary14Col6_nodes25 H2Boundary14Col6_evidence25 2 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes32 : Array (Step 14) := #[
  .swap 1 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence32 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888069803420045476320179738776053029,4,0,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3006,1022,510,118,40,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed32 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 10) :=
  verifyMatrix_sound H2Boundary14Col6_nodes32 H2Boundary14Col6_evidence32 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes33 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence33 : Array (MatrixHint 14) := #[
  ⟨1527281833495656983150871613496148543658496538060069,6,11,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,8190,2814,2046,3546,1406,894,126,48,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed33 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 11) :=
  verifyMatrix_sound H2Boundary14Col6_nodes33 H2Boundary14Col6_evidence33 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes34 : Array (Step 14) := #[
  .blocked 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence34 : Array (MatrixHint 14) := #[
  ⟨6427752178557396572301923598897799220882631264958069406573861,0,0,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,7678,1022,2046,1758,1790,2302,62,32,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed34 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 12) :=
  verifyMatrix_sound H2Boundary14Col6_nodes34 H2Boundary14Col6_evidence34 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) 2 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed20 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 4) := by
  apply branch_row 2 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Boundary14Col6_closed21
    | exact H2Boundary14Col6_closed22
    | exact H2Boundary14Col6_closed23
    | exact H2Boundary14Col6_closed24
    | exact H2Boundary14Col6_closed25
    | exact H2Boundary14Col6_closed32
    | exact H2Boundary14Col6_closed33
    | exact H2Boundary14Col6_closed34
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes35 : Array (Step 14) := #[
  .col 1 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 1 6,
  .swap 0 1,
  .swap 1 6,
  .swap 0 1,
  .swap 0 5,
  .swap 0 4,
  .swap 0 3,
  .blocked 0 11]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence35 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨6427752179304395446310422370020007801609068473806386705605925,5,0,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,4094,5118,1998,2046,1918,2174,188,72,4,2]⟩⟩,
  ⟨1527269701890274299403865757728897532335069192398117,6,5,⟨2868,3612,⟨222,552⟩,⟨454,672⟩,#[1,12286,4094,4094,8190,4030,1998,2558,1918,700,126,60,4,2]⟩⟩,
  ⟨1502436261059546553392145827932026802255863794246949,5,0,⟨3372,3612,⟨366,648⟩,⟨454,672⟩,#[1,12286,4094,8190,3966,4094,1998,2046,510,766,126,60,4,2]⟩⟩,
  ⟨1502424129454153235821173692837792267741978426746149,6,5,⟨3612,3612,⟨454,672⟩,⟨454,672⟩,#[1,10238,8190,3966,3902,4030,1998,998,510,766,126,60,4,2]⟩⟩,
  ⟨1502424174055643632882419975909231118881710652400933,6,12,⟨3612,3612,⟨454,672⟩,⟨454,672⟩,#[1,14334,4094,3966,4030,4094,1998,1014,510,766,126,60,4,2]⟩⟩,
  ⟨1502424843078004905713097361644271206294772732273957,6,12,⟨3372,3612,⟨366,648⟩,⟨454,672⟩,#[1,12286,8190,4094,3966,4094,1998,2046,510,766,126,60,4,2]⟩⟩,
  ⟨1525819618234485044164710539183936845276504321828133,6,12,⟨2868,3612,⟨222,552⟩,⟨454,672⟩,#[1,12286,4094,8190,4094,4030,1998,2558,1918,700,126,60,4,2]⟩⟩,
  ⟨6427752178557385511132645410075641957629831405978194208498981,0,0,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,8190,1022,1998,2046,1918,2174,60,40,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed35 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 5) :=
  verifyMatrix_sound H2Boundary14Col6_nodes35 H2Boundary14Col6_evidence35 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 5) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes44 : Array (Step 14) := #[
  .col 1 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 2,
  .swap 1 7,
  .swap 0 4,
  .swap 0 5,
  .swap 0 5,
  .swap 0 4,
  .swap 0 3,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence44 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨6427752179304395089498499193530037537037576111432602609919269,6,1,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,4094,5118,2030,2046,1918,2174,60,72,2,2]⟩⟩,
  ⟨1527269345078351122913895493157407475804294310405413,8,13,⟨2868,3612,⟨222,552⟩,⟨454,672⟩,#[1,12286,4094,4094,8190,4030,2030,2558,1918,700,126,60,2,2]⟩⟩,
  ⟨1502435948849113773963421846431970985178802710521125,6,1,⟨3372,3612,⟨366,648⟩,⟨454,672⟩,#[1,12286,4094,8190,3966,4094,2030,2046,510,766,126,60,2,2]⟩⟩,
  ⟨1502424174055643632882419975909231118881710652400933,6,1,⟨3612,3612,⟨454,672⟩,⟨454,672⟩,#[1,10238,8190,3966,4030,4030,2030,1014,510,766,126,60,2,2]⟩⟩,
  ⟨1502423817243720456392449711337738756507926556714277,6,12,⟨3612,3612,⟨454,672⟩,⟨454,672⟩,#[1,14334,4094,3966,3902,4094,2030,998,510,766,126,60,2,2]⟩⟩,
  ⟨1502424887679495302774343644715707751591495744234789,6,12,⟨3372,3612,⟨366,648⟩,⟨454,672⟩,#[1,12286,8190,4094,3966,4094,2030,2046,510,766,126,60,2,2]⟩⟩,
  ⟨1525819261422561867674740274612446788745729439835429,6,12,⟨2868,3612,⟨222,552⟩,⟨454,672⟩,#[1,12286,4094,8190,4094,4030,2030,2558,1918,700,126,60,2,2]⟩⟩,
  ⟨6427752178557385154320722233585671693058339043604410112812325,6,12,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,8190,1022,2030,2046,1918,2174,188,40,2,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed44 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 8) :=
  verifyMatrix_sound H2Boundary14Col6_nodes44 H2Boundary14Col6_evidence44 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes54 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence54 : Array (MatrixHint 14) := #[
  ⟨6427752179304395535513062881775579429288478189792400961316133,6,1,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,3582,5118,2046,1758,1790,2302,62,96,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed54 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 1) :=
  verifyMatrix_sound H2Boundary14Col6_nodes54 H2Boundary14Col6_evidence54 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes55 : Array (Step 14) := #[
  .swap 1 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence55 : Array (MatrixHint 14) := #[
  ⟨1527281833321432411287351120202900744653431213794597,9,0,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,2046,3546,1406,894,126,32,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed55 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 2) :=
  verifyMatrix_sound H2Boundary14Col6_nodes55 H2Boundary14Col6_evidence55 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes56 : Array (Step 14) := #[
  .swap 1 7]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence56 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888069803420045476320179738776053029,9,13,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3006,1022,510,118,48,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed56 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 3) :=
  verifyMatrix_sound H2Boundary14Col6_nodes56 H2Boundary14Col6_evidence56 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes57 : Array (Step 14) := #[
  .row 3 #[0,1,2,3,0,0,0,0,0,0,4,5,6,0],
  .swap 0 3,
  .swap 0 6,
  .swap 1 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence57 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨1498039624367600906671354609689184402387798383273253,6,1,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12062,3950,3822,4606,1982,1662,2286,254,56,66,36,4,2]⟩⟩,
  ⟨1496589585487861585811903966308879819010212495762725,6,0,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14110,5566,7678,2942,4090,1526,1022,378,124,34,36,4,2]⟩⟩,
  ⟨1496589585226530127336036585650347202297041845101861,9,3,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16158,7134,7134,1534,2934,990,476,508,122,18,36,4,2]⟩⟩,
  ⟨1496589585226530127985073692967200655863353886254373,6,9,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16190,7134,8158,1534,2934,990,476,508,120,10,36,4,2]⟩⟩,
  ⟨1496589585313637097025133209572874076493088439018789,6,9,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14174,5566,7678,894,4090,1526,1022,378,248,18,36,4,2]⟩⟩,
  ⟨1496589585313302048493445674215660260625956524664101,6,12,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12190,3694,7918,510,1982,1662,2286,254,312,34,36,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed57 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 5) :=
  verifyMatrix_sound H2Boundary14Col6_nodes57 H2Boundary14Col6_evidence57 2 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 5) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes64 : Array (Step 14) := #[
  .swap 1 7]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence64 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888718840527362329773746050817205541,9,13,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16382,8190,8190,8190,4094,2046,3070,510,510,120,34,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed64 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 8) :=
  verifyMatrix_sound H2Boundary14Col6_nodes64 H2Boundary14Col6_evidence64 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 8) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes65 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence65 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888069803420045476320179738776053029,6,9,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3006,1022,510,118,40,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed65 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 10) :=
  verifyMatrix_sound H2Boundary14Col6_nodes65 H2Boundary14Col6_evidence65 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes66 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence66 : Array (MatrixHint 14) := #[
  ⟨1527281833495656983150871613496148543658496538060069,6,11,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,8190,2814,2046,3546,1406,894,254,48,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed66 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 11) :=
  verifyMatrix_sound H2Boundary14Col6_nodes66 H2Boundary14Col6_evidence66 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes67 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence67 : Array (MatrixHint 14) := #[
  ⟨6427752178557385511132305127708721019166368031370762440287525,6,12,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,7678,1022,2046,1758,1790,2302,318,32,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed67 : Closes (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 12) :=
  verifyMatrix_sound H2Boundary14Col6_nodes67 H2Boundary14Col6_evidence67 1 (assign (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) 2 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed53 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 9) := by
  apply branch_row 2 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Boundary14Col6_closed54
    | exact H2Boundary14Col6_closed55
    | exact H2Boundary14Col6_closed56
    | exact H2Boundary14Col6_closed57
    | exact H2Boundary14Col6_closed64
    | exact H2Boundary14Col6_closed65
    | exact H2Boundary14Col6_closed66
    | exact H2Boundary14Col6_closed67
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes68 : Array (Step 14) := #[
  .col 1 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 2,
  .swap 0 1,
  .swap 0 4,
  .swap 1 7,
  .swap 0 5,
  .swap 0 4,
  .swap 0 1,
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence68 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨6427752179304406507480040841209086003325331707393693671892261,6,1,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,3070,5886,1502,2046,1534,2430,62,192,8,2]⟩⟩,
  ⟨1527280718458402123652411359385144597595517303006501,6,10,⟨2868,2868,⟨222,552⟩,⟨222,552⟩,#[1,12286,4094,3070,7166,4030,1502,2558,1534,574,358,190,8,2]⟩⟩,
  ⟨1525819975046067938287759865291968138885865862997285,6,1,⟨3372,2868,⟨366,648⟩,⟨222,552⟩,#[1,12286,4094,7166,4094,4094,1502,2046,254,878,382,190,8,2]⟩⟩,
  ⟨1525819618234485044164710539183936845276504321828133,10,13,⟨3612,2868,⟨454,672⟩,⟨222,552⟩,#[1,9726,8190,4094,4030,4030,1502,766,510,894,382,190,8,2]⟩⟩,
  ⟨1525819261422561867674740274612446788745729439835429,6,12,⟨3612,2868,⟨454,672⟩,⟨222,552⟩,#[1,13822,4094,4094,4030,4094,1502,766,510,894,382,190,8,2]⟩⟩,
  ⟨1525820331857991114777730129863460501259649958683941,6,12,⟨3372,2868,⟨366,648⟩,⟨222,552⟩,#[1,12286,8190,3070,4094,4094,1502,2046,766,878,382,190,8,2]⟩⟩,
  ⟨1525819216821071220734207674552428314575861370463525,6,10,⟨2868,2868,⟨222,552⟩,⟨222,552⟩,#[1,12286,4094,7166,3070,4030,1502,2558,1534,574,358,190,8,2]⟩⟩,
  ⟨6427755243548478304079980597958774459964461877043745541989669,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,7166,1790,1502,2046,1534,2430,574,160,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed68 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 10) :=
  verifyMatrix_sound H2Boundary14Col6_nodes68 H2Boundary14Col6_evidence68 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes77 : Array (Step 14) := #[
  .row 2 #[0,1,0,2,3,4,0,0,5,6,7,0,8,0],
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
private def H2Boundary14Col6_evidence77 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨6427752179282471940256285380815275047250797672035946920813861,6,11,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,2046,6398,1022,1022,990,2526,30,576,16,2]⟩⟩,
  ⟨6427755243548478660891558175169840646408999249581856748086565,6,11,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,3582,1022,3822,1774,1262,110,528,16,2]⟩⟩,
  ⟨6427755243548478660717673885673241091579214825184223192032549,6,11,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,1022,3546,1406,1406,126,520,16,2]⟩⟩,
  ⟨6427755243548478660717673885673241091579214825184223192032549,6,11,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,1022,3510,1534,1534,124,516,16,2]⟩⟩,
  ⟨6427755243548478660717679202585224231242706440412464313410853,6,11,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,1022,3510,1534,1534,124,514,16,2]⟩⟩,
  ⟨6427755243548478660717673885673241091579214825184223192032549,6,11,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,1022,3546,1406,1406,254,516,16,2]⟩⟩,
  ⟨6427755243548478660717333603306320153115751450576791423821093,6,11,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,2558,1022,3822,1774,1262,366,520,16,2]⟩⟩,
  ⟨8034690222792990689780158816171375554818174224377445302543653,6,11,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,6142,2302,1022,1022,990,2526,1054,544,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed77 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 11) :=
  verifyMatrix_sound H2Boundary14Col6_nodes77 H2Boundary14Col6_evidence77 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes86 : Array (Step 14) := #[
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
private def H2Boundary14Col6_evidence86 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨7067388259113537318335440715626969826501122548260417393384035209021105445,6,12,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,2046,6398,510,1022,990,926,30,2080,32,2]⟩⟩,
  ⟨7067388259113537321400449336002990652035844993749677766312348608617653541,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,11262,4094,4094,4094,5886,510,2046,1534,1470,62,2064,32,2]⟩⟩,
  ⟨7067388259113537321400455182009539635365150887550545168069819800579613989,6,12,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,11774,4094,4094,4094,5118,510,1758,1790,1726,62,2056,32,2]⟩⟩,
  ⟨7067388259113537321400455182009539975647517808489008631444427232347825445,6,12,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12286,4094,4094,4094,5118,510,2046,1918,1854,60,2052,32,2]⟩⟩,
  ⟨7067388259113537321400455182009539975647517808489008631444427232347825445,6,12,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12286,4094,4094,4094,5118,510,2046,1918,1854,188,2050,32,2]⟩⟩,
  ⟨7067388259113537321400455182009539635365150887550545168069819800579613989,6,12,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,11774,4094,4094,4094,5118,510,1758,1790,1726,318,2052,32,2]⟩⟩,
  ⟨7067388259113537321400449336002990652035844993749677766312348608617653541,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,11262,4094,4094,4094,4862,510,2046,1534,1470,574,2056,32,2]⟩⟩,
  ⟨7067388259115144256379699705813483032371204738790089971086229621156750629,6,12,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,4094,4350,510,1022,990,926,1054,2064,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed86 : Closes (assign (assign (assign (blank 14) 0 6) 6 0) 1 12) :=
  verifyMatrix_sound H2Boundary14Col6_nodes86 H2Boundary14Col6_evidence86 2 (assign (assign (assign (blank 14) 0 6) 6 0) 1 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed0 : Closes (assign (assign (blank 14) 0 6) 6 0) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Boundary14Col6_closed1
    | exact H2Boundary14Col6_closed2
    | exact H2Boundary14Col6_closed11
    | exact H2Boundary14Col6_closed20
    | exact H2Boundary14Col6_closed35
    | exact H2Boundary14Col6_closed44
    | exact H2Boundary14Col6_closed53
    | exact H2Boundary14Col6_closed68
    | exact H2Boundary14Col6_closed77
    | exact H2Boundary14Col6_closed86
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem Sub14_6_6_partial : Closes (assign (assign (blank 14) 0 6) 6 0) := H2Boundary14Col6_closed0
end H2PartialExample.Sub14_6_6


namespace H2PartialExample.Sub14_6_7
open H2SmallSwap H2PartialCover


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes1 : Array (Step 14) := #[
  .row 1 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 2,
  .swap 0 2,
  .swap 0 6,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence1 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨8034690223541462215798247473156437649773000665818739756115237,6,2,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,6142,2302,1022,1022,990,2526,1054,576,32,2]⟩⟩,
  ⟨6427755243548649484600124519022008888137922725866665447662885,6,1,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,7166,1790,1502,2046,1534,2430,574,192,16,2]⟩⟩,
  ⟨6427752178557579260006589961762574681486720800335526398141733,6,1,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,7678,1022,2046,1758,1790,2302,318,96,8,2]⟩⟩,
  ⟨6427752178557568109634330978817924852091047850762205176145189,6,1,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,8190,1022,2030,2046,1918,2174,188,72,4,2]⟩⟩,
  ⟨6427752178557567752822407802327954587519555488388421080458533,6,13,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,8190,1022,1998,2046,1918,2174,60,72,2,2]⟩⟩,
  ⟨6427752178557568198836971490573496479770457566748219431855397,6,1,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,7678,1022,2046,1758,1790,2302,62,96,4,2]⟩⟩,
  ⟨6427752178557579170803949450007003053807311084349512142431525,6,1,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,7166,766,1502,2046,1534,2430,62,192,8,2]⟩⟩,
  ⟨6427752178534183012739882292572495846757187675378663434888485,6,11,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,6142,254,3070,1022,990,2526,30,576,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed1 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 1) :=
  verifyMatrix_sound H2Boundary14Col6_nodes1 H2Boundary14Col6_evidence1 2 (assign (assign (assign (blank 14) 0 6) 7 0) 2 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes10 : Array (Step 14) := #[
  .swap 0 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence10 : Array (MatrixHint 14) := #[
  ⟨7067388259115144257912220104784913963037894935503154104548669054189446437,6,2,⟨5946,5946,⟨1022,2216⟩,⟨1022,2216⟩,#[1,14334,6142,8190,8190,8190,6142,4094,2046,1022,1534,2216,126,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed10 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 2) :=
  verifyMatrix_sound H2Boundary14Col6_nodes10 H2Boundary14Col6_evidence10 1 (assign (assign (assign (blank 14) 0 6) 7 0) 2 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes11 : Array (Step 14) := #[
  .row 1 #[0,1,2,0,3,4,0,0,5,6,0,7,8,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 7,
  .swap 0 7,
  .swap 0 7,
  .swap 1 6,
  .swap 1 6,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence11 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨7067388259113537322932944876868879510394192020899986949931087730801255717,6,1,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,11262,4094,4094,4094,4862,510,2046,1534,1470,574,2064,64,2]⟩⟩,
  ⟨6427755244296767499204980469290127280759736155645694210090277,6,2,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,2558,1022,3822,1774,1262,366,528,32,2]⟩⟩,
  ⟨1498051087125197888069803420045476320179738776053029,6,0,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3070,1022,510,118,48,8,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,0,⟨1848,6678,⟨118,168⟩,⟨1422,2592⟩,#[1,16350,8158,7166,8190,4094,2030,3070,1022,254,124,24,4,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,0,⟨1848,6678,⟨118,168⟩,⟨1422,2592⟩,#[1,16382,8158,7166,8190,4094,1998,3070,1022,254,124,24,2,2]⟩⟩,
  ⟨1498051087125197888069803420045476320179738776053029,9,13,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3070,1022,510,118,48,4,2]⟩⟩,
  ⟨6427755243548661348596224538034616107013088784959313739654437,11,13,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,2558,3070,3822,1774,1262,110,528,16,2]⟩⟩,
  ⟨7067388259113537322932944876868879510394192020899986949931087730801255717,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,11262,4094,4094,4094,766,4606,2046,1534,1470,62,2064,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed11 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 3) :=
  verifyMatrix_sound H2Boundary14Col6_nodes11 H2Boundary14Col6_evidence11 2 (assign (assign (assign (blank 14) 0 6) 7 0) 2 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes20 : Array (Step 14) := #[
  .row 1 #[0,1,2,3,0,4,0,0,5,0,6,7,8,0],
  .swap 0 1,
  .swap 0 6,
  .swap 0 1,
  .swap 0 7,
  .swap 0 7,
  .swap 0 1,
  .swap 0 6,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence20 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨7067388259113537322932950722875428493723497914700854351688558922763216165,6,1,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,11774,4094,4094,4094,5118,510,1758,1790,1726,318,2056,64,2]⟩⟩,
  ⟨6427755244296767499031096179793527725929951731248060654036261,6,13,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,1022,3546,1406,1406,254,520,32,2]⟩⟩,
  ⟨1503897093674521499742618159376341452258362506224933,6,3,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,15870,8190,7166,8190,3838,1502,3070,1022,886,118,136,16,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,0,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16334,8190,8190,8190,4094,2030,3070,510,252,120,8,4,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,0,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16350,8190,8190,8190,4094,1998,3070,510,252,122,8,2,2]⟩⟩,
  ⟨1503897093674521499742618159376341452258362506224933,6,10,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,15870,8190,7166,8190,3838,1502,3070,1022,886,118,136,8,2]⟩⟩,
  ⟨6427755243548661348422340248538016552183304360561680183600421,6,13,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,3070,3546,1406,1406,126,520,16,2]⟩⟩,
  ⟨7067388259113537322932950722875428493723497914700854351688558922763216165,6,12,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,11774,4094,4094,4094,1022,4606,1758,1790,1726,62,2056,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed20 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 4) :=
  verifyMatrix_sound H2Boundary14Col6_nodes20 H2Boundary14Col6_evidence20 2 (assign (assign (assign (blank 14) 0 6) 7 0) 2 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes30 : Array (Step 14) := #[
  .swap 1 2]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence30 : Array (MatrixHint 14) := #[
  ⟨7067388259113537322932950722875428834005864835639317815063166354531427621,1,5,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12286,4094,4094,4094,5118,510,2046,1918,1854,188,2052,64,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed30 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 1) :=
  verifyMatrix_sound H2Boundary14Col6_nodes30 H2Boundary14Col6_evidence30 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes31 : Array (Step 14) := #[
  .swap 0 7]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence31 : Array (MatrixHint 14) := #[
  ⟨6427755244296767499031096179793527725929951731248060654036261,6,0,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,1022,3574,1534,1534,124,516,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed31 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 2) :=
  verifyMatrix_sound H2Boundary14Col6_nodes31 H2Boundary14Col6_evidence31 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes32 : Array (Step 14) := #[
  .swap 0 7]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence32 : Array (MatrixHint 14) := #[
  ⟨1503897093674521500391655266693194905824674547377445,6,0,⟨1848,6678,⟨118,168⟩,⟨1422,2592⟩,#[1,16350,8158,7166,8190,4094,1502,3070,1022,894,124,132,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed32 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 3) :=
  verifyMatrix_sound H2Boundary14Col6_nodes32 H2Boundary14Col6_evidence32 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes33 : Array (Step 14) := #[
  .swap 0 7]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence33 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888718840527362329773746050817205541,6,0,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16382,8190,8190,8190,4094,2046,3070,510,510,120,36,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed33 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 4) :=
  verifyMatrix_sound H2Boundary14Col6_nodes33 H2Boundary14Col6_evidence33 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes34 : Array (Step 14) := #[
  .row 3 #[0,1,2,3,0,0,0,0,0,0,4,5,6,0],
  .swap 1 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence34 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨1496589540711811651432199391144223715329233512703269,9,1,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12062,3950,7918,510,1726,1774,2286,254,56,66,36,4,2]⟩⟩,
  ⟨1496589585313637013948383473010909653522277526283557,6,9,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14110,5566,7678,894,3578,1974,1022,378,124,34,36,4,2]⟩⟩,
  ⟨1496589585226530127985073692967200655863353886254373,6,9,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16158,7134,8158,1534,2934,990,476,508,122,18,36,4,2]⟩⟩,
  ⟨1496589585226530127985073692967200655863353886254373,6,9,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16190,7134,7134,1534,2934,990,476,508,120,10,36,4,2]⟩⟩,
  ⟨1496589585487861668888653702861399509015284118070565,6,9,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14174,5566,7678,2942,3578,1974,1022,378,248,18,36,4,2]⟩⟩,
  ⟨1498039668969091303732600892760620947684521395234085,6,12,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12190,3694,3822,4606,1726,1774,2286,254,312,34,36,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed34 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 9) :=
  verifyMatrix_sound H2Boundary14Col6_nodes34 H2Boundary14Col6_evidence34 2 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes41 : Array (Step 14) := #[
  .row 3 #[0,1,2,0,3,0,0,0,0,4,0,5,6,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 6,
  .swap 0 6,
  .swap 0 1,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence41 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨1496589094697247796383804005793035232295179360019749,6,10,⟨816,2580,⟨18,40⟩,⟨132,544⟩,#[1,12222,3934,7038,510,1854,1498,2394,510,60,68,132,8,2]⟩⟩,
  ⟨1496589585313296720547831710160937568287536763249957,6,10,⟨816,4626,⟨18,40⟩,⟨264,2080⟩,#[1,14270,6038,6902,878,3310,1174,726,622,110,36,132,8,2]⟩⟩,
  ⟨1496589585313642413937116349236365691721192121443621,6,13,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,15806,6622,7134,1910,3068,1500,1022,886,122,12,132,8,2]⟩⟩,
  ⟨1496589585313642413288079237083808959696363381466405,6,13,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,15806,6622,7134,1910,3068,1500,1022,886,120,4,132,8,2]⟩⟩,
  ⟨1496589585487521375488101940011427423780543355036965,6,10,⟨816,4626,⟨18,40⟩,⟨264,2080⟩,#[1,14334,5782,6902,2926,3310,1174,726,622,364,20,132,8,2]⟩⟩,
  ⟨1503896602883902310974822429956616647393459022734629,6,10,⟨816,2580,⟨18,40⟩,⟨132,544⟩,#[1,12222,3934,2942,4606,1854,1498,2394,382,572,36,132,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed41 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 10) :=
  verifyMatrix_sound H2Boundary14Col6_nodes41 H2Boundary14Col6_evidence41 2 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes48 : Array (Step 14) := #[
  .swap 1 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence48 : Array (MatrixHint 14) := #[
  ⟨6427755243548661348422340248538016552183304360561680183600421,11,13,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,3070,3574,1534,1534,124,516,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed48 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 11) :=
  verifyMatrix_sound H2Boundary14Col6_nodes48 H2Boundary14Col6_evidence48 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes49 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence49 : Array (MatrixHint 14) := #[
  ⟨7067388259113537322932950722875428834005864835639317815063166354531427621,6,12,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12286,4094,4094,4094,1022,4606,2046,1918,1854,60,2052,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed49 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 12) :=
  verifyMatrix_sound H2Boundary14Col6_nodes49 H2Boundary14Col6_evidence49 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) 1 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed29 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 5) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Boundary14Col6_closed30
    | exact H2Boundary14Col6_closed31
    | exact H2Boundary14Col6_closed32
    | exact H2Boundary14Col6_closed33
    | exact H2Boundary14Col6_closed34
    | exact H2Boundary14Col6_closed41
    | exact H2Boundary14Col6_closed48
    | exact H2Boundary14Col6_closed49
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes51 : Array (Step 14) := #[
  .swap 0 7]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence51 : Array (MatrixHint 14) := #[
  ⟨7067388259113537322932950722875428834005864835639317815063166354531427621,6,0,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12286,4094,4094,4094,5118,510,2046,1918,1854,60,2050,64,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed51 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 1) :=
  verifyMatrix_sound H2Boundary14Col6_nodes51 H2Boundary14Col6_evidence51 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 1) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes52 : Array (Step 14) := #[
  .blocked 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence52 : Array (MatrixHint 14) := #[
  ⟨6427755244296767499031101496705510865593443346476301775414565,0,0,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,1022,3574,1534,1534,124,514,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed52 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 2) :=
  verifyMatrix_sound H2Boundary14Col6_nodes52 H2Boundary14Col6_evidence52 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 2) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes53 : Array (Step 14) := #[
  .row 3 #[0,1,2,0,3,0,0,0,0,4,0,5,6,0],
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 0 1,
  .swap 1 3,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence53 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨1503896602883902310974822429956616647393459022734629,6,3,⟨816,2580,⟨18,40⟩,⟨132,544⟩,#[1,12222,3934,7038,510,1854,1498,2394,382,572,68,130,16,2]⟩⟩,
  ⟨1498051086950632940378018534657145466535433817171237,6,3,⟨816,4626,⟨18,40⟩,⟨264,2080⟩,#[1,14334,5782,6902,878,3566,1182,726,622,364,36,130,16,2]⟩⟩,
  ⟨1498051086863861030923559782586754796779798693029157,6,3,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,15806,6622,7134,1910,4092,476,1022,886,120,12,130,16,2]⟩⟩,
  ⟨1498051086863861030274522680105604621672003350701349,6,3,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,15790,6622,7134,1910,4092,476,1022,886,122,4,130,16,2]⟩⟩,
  ⟨1498051087124857595318288764507635322028440408958245,3,11,⟨816,4626,⟨18,40⟩,⟨264,2080⟩,#[1,14270,6038,6902,2926,3566,1182,726,622,110,20,130,16,2]⟩⟩,
  ⟨1498039178353037051622959224337995919353744230589733,6,3,⟨816,2580,⟨18,40⟩,⟨132,544⟩,#[1,12222,3934,2942,4606,1854,1498,2394,510,60,36,130,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed53 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 3) :=
  verifyMatrix_sound H2Boundary14Col6_nodes53 H2Boundary14Col6_evidence53 2 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 3) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes60 : Array (Step 14) := #[
  .row 3 #[0,1,2,3,0,0,0,0,0,0,4,5,6,0],
  .swap 0 3,
  .swap 0 1,
  .swap 0 1,
  .swap 0 6,
  .swap 0 6,
  .swap 1 3]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence60 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨1496589228501378872003475409644167898252172428977445,6,1,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12190,3694,7918,510,1982,1790,2286,254,312,66,34,8,2]⟩⟩,
  ⟨1496589585313642330860366612674401268750518647661861,6,4,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14174,5566,7678,894,4090,1462,1022,378,248,34,34,8,2]⟩⟩,
  ⟨1496589585226530127985073692967200655863353886254373,6,4,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16182,7134,8158,1534,2934,990,476,508,120,18,34,8,2]⟩⟩,
  ⟨1496589585226530127985073692967200655863353886254373,6,13,⟨816,6150,⟨18,40⟩,⟨1026,2560⟩,#[1,16150,7134,7134,1534,2934,990,476,508,122,10,34,8,2]⟩⟩,
  ⟨1496589585487866985800636842524891124243525239448869,6,13,⟨816,5130,⟨18,40⟩,⟨516,2176⟩,#[1,14110,5566,7678,2942,4090,1462,1022,378,124,18,34,8,2]⟩⟩,
  ⟨1498050685537219377860432811405447635975105349559589,4,12,⟨816,3084,⟨18,40⟩,⟨258,640⟩,#[1,12062,3950,3822,4606,1982,1790,2286,254,56,34,34,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed60 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 4) :=
  verifyMatrix_sound H2Boundary14Col6_nodes60 H2Boundary14Col6_evidence60 2 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 4) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes67 : Array (Step 14) := #[
  .swap 0 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence67 : Array (MatrixHint 14) := #[
  ⟨1498051087125197888718840527362329773746050817205541,6,13,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16382,8190,8190,8190,4094,2046,3070,510,510,120,34,4,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed67 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 9) :=
  verifyMatrix_sound H2Boundary14Col6_nodes67 H2Boundary14Col6_evidence67 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes68 : Array (Step 14) := #[
  .swap 0 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence68 : Array (MatrixHint 14) := #[
  ⟨1503897093674521500391655266693194905824674547377445,6,13,⟨1848,6678,⟨118,168⟩,⟨1422,2592⟩,#[1,16350,8158,7166,8190,4094,1502,3070,1022,894,124,130,8,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed68 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 10) :=
  verifyMatrix_sound H2Boundary14Col6_nodes68 H2Boundary14Col6_evidence68 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes69 : Array (Step 14) := #[
  .swap 0 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence69 : Array (MatrixHint 14) := #[
  ⟨6427755243548661348422345565449999691846795975789921304978725,6,13,⟨1848,5658,⟨118,168⟩,⟨846,2208⟩,#[1,14334,6142,8190,6142,3070,3070,3574,1534,1534,124,514,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed69 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 11) :=
  verifyMatrix_sound H2Boundary14Col6_nodes69 H2Boundary14Col6_evidence69 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes70 : Array (Step 14) := #[
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence70 : Array (MatrixHint 14) := #[
  ⟨7067388259113537322932950722875428834005864835639317815063166354531427621,6,12,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12286,4094,4094,4094,1022,4606,2046,1918,1854,188,2050,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed70 : Closes (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 12) :=
  verifyMatrix_sound H2Boundary14Col6_nodes70 H2Boundary14Col6_evidence70 1 (assign (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) 1 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed50 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 8) := by
  apply branch_row 1 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Boundary14Col6_closed51
    | exact H2Boundary14Col6_closed52
    | exact H2Boundary14Col6_closed53
    | exact H2Boundary14Col6_closed60
    | exact H2Boundary14Col6_closed67
    | exact H2Boundary14Col6_closed68
    | exact H2Boundary14Col6_closed69
    | exact H2Boundary14Col6_closed70
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes71 : Array (Step 14) := #[
  .row 1 #[0,1,2,3,0,4,0,0,5,0,6,7,8,0],
  .swap 0 2,
  .swap 2 6,
  .swap 0 12,
  .swap 0 6,
  .swap 0 6,
  .swap 0 1,
  .swap 1 6,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence71 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨7067388259113537322932950722875428493723497914700854351688558922763216165,6,9,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,11774,4094,4094,4094,5118,510,1758,1790,1726,62,2052,64,2]⟩⟩,
  ⟨6427755244296767499031096179793527725929951731248060654036261,9,13,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,1022,3546,1406,1406,126,516,32,2]⟩⟩,
  ⟨1503897093674521499742618159376341452258362506224933,6,10,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,15870,8190,7166,8190,3838,1502,3070,1022,886,118,132,16,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,13,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16350,8190,8190,8190,4094,2030,3070,510,252,122,12,4,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,13,⟨1848,7182,⟨118,168⟩,⟨1798,2688⟩,#[1,16334,8190,8190,8190,4094,1998,3070,510,252,120,12,2,2]⟩⟩,
  ⟨1503897093674521499742618159376341452258362506224933,6,10,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,15870,8190,7166,8190,3838,1502,3070,1022,886,118,132,8,2]⟩⟩,
  ⟨6427755243548661348422340248538016552183304360561680183600421,11,13,⟨1848,5418,⟨118,168⟩,⟨692,2184⟩,#[1,14334,6142,7678,6142,2814,3070,3546,1406,1406,254,516,16,2]⟩⟩,
  ⟨7067388259113537322932950722875428493723497914700854351688558922763216165,6,12,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,11774,4094,4094,4094,1022,4606,1758,1790,1726,318,2052,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed71 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 9) :=
  verifyMatrix_sound H2Boundary14Col6_nodes71 H2Boundary14Col6_evidence71 2 (assign (assign (assign (blank 14) 0 6) 7 0) 2 9) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes80 : Array (Step 14) := #[
  .row 1 #[0,1,2,0,3,4,0,0,5,6,0,7,8,0],
  .swap 1 2,
  .swap 0 1,
  .swap 1 7,
  .swap 0 6,
  .swap 0 6,
  .swap 0 1,
  .swap 0 6,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence80 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨7067388259113537322932944876868879510394192020899986949931087730801255717,1,10,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,11262,4094,4094,4094,5886,510,2046,1534,1470,62,2056,64,2]⟩⟩,
  ⟨6427755244296767499030755897426606787466488356640628885824805,6,2,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,3582,1022,3822,1774,1262,110,520,32,2]⟩⟩,
  ⟨1498051087125197888069803420045476320179738776053029,4,0,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3070,1022,510,118,40,8,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,13,⟨1848,6678,⟨118,168⟩,⟨1422,2592⟩,#[1,16382,8158,7166,8190,4094,2030,3070,1022,254,124,8,4,2]⟩⟩,
  ⟨1498051087125197888718840527362329773746050817205541,6,13,⟨1848,6678,⟨118,168⟩,⟨1422,2592⟩,#[1,16350,8158,7166,8190,4094,1998,3070,1022,254,124,8,2,2]⟩⟩,
  ⟨1498051087125197888069803420045476320179738776053029,6,9,⟨1848,6438,⟨118,168⟩,⟨1242,2568⟩,#[1,16382,8190,7166,7678,3838,2046,3070,1022,510,118,40,4,2]⟩⟩,
  ⟨6427755243548661348421999966171095613719840985954248415388965,6,13,⟨1848,4914,⟨118,168⟩,⟨410,2088⟩,#[1,13310,6142,8190,6142,3582,3070,3822,1774,1262,366,520,16,2]⟩⟩,
  ⟨7067388259113537322932944876868879510394192020899986949931087730801255717,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,11262,4094,4094,4094,1790,4606,2046,1534,1470,574,2056,32,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed80 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 10) :=
  verifyMatrix_sound H2Boundary14Col6_nodes80 H2Boundary14Col6_evidence80 2 (assign (assign (assign (blank 14) 0 6) 7 0) 2 10) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes89 : Array (Step 14) := #[
  .swap 2 6]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence89 : Array (MatrixHint 14) := #[
  ⟨7067388259115144257912220104784913963037894935503154104548669054189446437,11,13,⟨5946,5946,⟨1022,2216⟩,⟨1022,2216⟩,#[1,14334,6142,8190,6142,8190,6142,4094,2046,1022,1534,2232,126,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed89 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 11) :=
  verifyMatrix_sound H2Boundary14Col6_nodes89 H2Boundary14Col6_evidence89 1 (assign (assign (assign (blank 14) 0 6) 7 0) 2 11) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_nodes90 : Array (Step 14) := #[
  .row 1 #[0,0,1,2,3,4,0,0,5,6,7,8,0,0],
  .swap 0 1,
  .swap 0 2,
  .swap 0 6,
  .swap 0 2,
  .swap 0 6,
  .swap 0 2,
  .swap 0 2,
  .swap 0 1]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private def H2Boundary14Col6_evidence90 : Array (MatrixHint 14) := #[
  ⟨0,0,0,⟨0,0,⟨0,0⟩,⟨0,0⟩,#[]⟩⟩,
  ⟨6427752179280827750914288115032295901813991853638833996703013,6,2,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,2046,6398,1022,1022,990,2526,30,544,32,2]⟩⟩,
  ⟨6427752179305673992634144527705958327409075949668247574816037,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,3070,5886,1502,2046,1534,2430,62,160,16,2]⟩⟩,
  ⟨6427752179304223908978014990099882170400651888002250936034597,6,13,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,3582,5118,2046,1758,1790,2302,62,32,8,2]⟩⟩,
  ⟨6427752179304212847808736801277724907147852029022375737959717,6,12,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,4094,5118,2030,2046,1918,2174,60,40,4,2]⟩⟩,
  ⟨6427752179304212490996813624787754642576359666648591642273061,6,13,⟨1848,3612,⟨118,168⟩,⟨454,672⟩,#[1,12254,4094,4094,4094,5118,1998,2046,1918,2174,188,40,2,2]⟩⟩,
  ⟨6427752179304212847808396518910803968684388654414943969748261,6,12,⟨1848,3372,⟨118,168⟩,⟨366,648⟩,#[1,12286,4094,4094,3582,5118,2046,1758,1790,2302,318,32,4,2]⟩⟩,
  ⟨6427755244295305640756071989160857409482482500087927071450405,6,12,⟨1848,2868,⟨118,168⟩,⟨222,552⟩,#[1,12286,4094,4094,3070,4862,1502,2046,1534,2430,574,160,8,2]⟩⟩,
  ⟨8034690223541462215798247473156437649773000665818739756115237,6,11,⟨1848,1848,⟨118,168⟩,⟨118,168⟩,#[1,10238,2046,2046,2046,4350,3070,1022,990,2526,1054,544,16,2]⟩⟩]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed90 : Closes (assign (assign (assign (blank 14) 0 6) 7 0) 2 12) :=
  verifyMatrix_sound H2Boundary14Col6_nodes90 H2Boundary14Col6_evidence90 2 (assign (assign (assign (blank 14) 0 6) 7 0) 2 12) 0 (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem H2Boundary14Col6_closed0 : Closes (assign (assign (blank 14) 0 6) 7 0) := by
  apply branch_row 2 (by decide +kernel)
  intro choice membership
  fin_cases choice <;> first
    | exact H2Boundary14Col6_closed1
    | exact H2Boundary14Col6_closed10
    | exact H2Boundary14Col6_closed11
    | exact H2Boundary14Col6_closed20
    | exact H2Boundary14Col6_closed29
    | exact H2Boundary14Col6_closed50
    | exact H2Boundary14Col6_closed71
    | exact H2Boundary14Col6_closed80
    | exact H2Boundary14Col6_closed89
    | exact H2Boundary14Col6_closed90
    | exfalso; revert membership; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem Sub14_6_7_partial : Closes (assign (assign (blank 14) 0 6) 7 0) := H2Boundary14Col6_closed0
end H2PartialExample.Sub14_6_7


namespace H2PartialExample
open H2SmallSwap H2PartialCover H2PartialSound

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem H2Boundary14Col6_class (p : Equiv.Perm (Fin 14)) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (q : p 0=6) (v : Fin 14) (pv : p v=0) (distinct : v.rev≠v)
    (order : 6≤ edgeDepth v) : Successful p := by
  have base:=extends_blank p
  have edge:=extends_assign base turn (0:Fin 14) 6 q
  have corners:=extends_assign edge turn v 0 pv
  fin_cases v <;> first
    | exact Sub14_6_6.Sub14_6_6_partial p turn corners
    | exact Sub14_6_7.Sub14_6_7_partial p turn corners
    | exfalso; revert order; decide +kernel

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
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro p turn band
  refine oriented_for (0 : Fin 14) (by decide) (fun a => 6 ≤ a) ?_ p turn band
  intro q qt low ord inband
  have sep : (q.symm 0).rev ≠ q.symm 0 := by
    rw [←H2SmallSwap.central (inverse_central q qt)]
    exact q.symm.injective.ne (by decide)
  have each (a : Fin 14) (qa : q 0 = a) : Successful q := by
    rw [qa] at low ord inband
    fin_cases a <;> first
      | exact H2Boundary14Col6_class q qt qa (q.symm 0) (q.apply_symm_apply 0) sep ord
      | exfalso; revert inband low; decide +kernel
  exact each (q 0) rfl
