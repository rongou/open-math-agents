import OMAStatements.S_mo_455518

/-! Credit: @gearashi. This formalizes the orbit-matching strategy investigated by
@grp06 and @kenja-b. Hall deficiency is supermodular. Among families attaining
maximum deficiency, the largest contains all its translates under automorphisms.
Consequently it suffices to test unions of orbits, with ordinary cardinalities
retaining the orbit weights. Moving the lowest or highest part of an antichain
to its full adjacent shadow then pushes the whole antichain into a peak level. -/

namespace OMA.R_mo_455518_R1
open Finset OMA.S_mo_455518
open scoped Classical

/-- The neighbors of a family X on the other side M of an incidence graph. -/
private noncomputable def neighbors {α : Type} (M : Finset α) (q : α → α → Prop) (X : Finset α) :=
  M.filter (fun y => ∃ x ∈ X, q x y)

/-- Stability under all automorphisms of the indicated adjacent-rank incidence graph. -/
private def Stable {α : Type} [DecidableEq α] (L M : Finset α) (q : α → α → Prop) (X : Finset α) : Prop :=
  ∀ e : Equiv.Perm α, L.image e = L → M.image e = M →
    (∀ x ∈ L, ∀ y ∈ M, q x y ↔ q (e x) (e y)) → X.image e = X

/-- Inserting an outside ideal brings at least two new neighbors. Deleting a
member loses at most one. Both properties hold at a largest maximizer of deficiency. -/
private def Saturated {α : Type} [DecidableEq α] (L M : Finset α) (q : α → α → Prop) (X : Finset α) : Prop :=
  (∀ v ∈ L, v ∉ X → (neighbors M q X).card+2 ≤ (neighbors M q (insert v X)).card) ∧
  (∀ v ∈ X, (neighbors M q X).card ≤ (neighbors M q (X.erase v)).card+1)

/-- A maximum-deficiency witness can be taken to be a union of complete symmetry orbits. -/
private theorem hall_of_stable {α : Type} [DecidableEq α] (L M : Finset α) (q : α → α → Prop)
    (test : ∀ X ⊆ L, Stable L M q X → Saturated L M q X → X.card ≤ (neighbors M q X).card) :
    ∀ X ⊆ L, X.card ≤ (neighbors M q X).card := by
  classical
  let N := neighbors M q
  let d (X : Finset α) : ℤ := X.card - (N X).card
  obtain ⟨P,hP,largest⟩ := exists_max_image L.powerset d ⟨∅,by simp⟩
  let best := L.powerset.filter (fun X => d X = d P)
  obtain ⟨A,hA,prefer⟩ := exists_max_image best card ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨hA,da⟩ := mem_filter.mp hA
  have aL := mem_powerset.mp hA
  have max (X) (h : X ⊆ L) : d X ≤ d A := da.symm ▸ largest X (mem_powerset.mpr h)
  have together (B : Finset α) (sub : B ⊆ L) (tie : d B = d A) : B ⊆ A := by
    have cover : N (A ∪ B) = N A ∪ N B := by
      ext y
      simp only [N,neighbors,mem_filter,mem_union]
      grind
    have shared : N (A ∩ B) ⊆ N A ∩ N B := by
      intro y hy
      obtain ⟨ym,x,hx,xy⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨ym,x,(mem_inter.mp hx).1,xy⟩,
        mem_filter.mpr ⟨ym,x,(mem_inter.mp hx).2,xy⟩⟩
    have hu := max (A ∪ B) (union_subset aL sub)
    have hi := max (A ∩ B) (inter_subset_left.trans aL)
    have du : d (A ∪ B) = d A := by
      have h₁ := card_union_add_card_inter A B
      have h₂ := card_union_add_card_inter (N A) (N B)
      have h₃ := card_le_card shared
      dsimp only [d] at tie hi hu ⊢
      rw [cover] at hu ⊢
      omega
    have sz := prefer (A ∪ B) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset aL sub),du.trans da⟩)
    exact (eq_of_subset_of_card_le subset_union_left sz) ▸ subset_union_right
  have stable : Stable L M q A := by
    intro e el em rel
    have img (s : Finset α) (x) : e x ∈ s.image e ↔ x ∈ s := by
      constructor
      · intro h
        obtain ⟨y,hy,eq⟩ := mem_image.mp h
        exact e.injective eq ▸ hy
      · exact mem_image_of_mem _
    have ein {s : Finset α} (hs : s.image e = s) {x} : e x ∈ s ↔ x ∈ s := by
      conv_lhs => rw [← hs]
      exact img _ _
    have sub : A.image e ⊆ L := by
      rintro _ h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (ein el).2 (aL hx)
    have equiv : (N A).image e = N (A.image e) := by
      ext y
      obtain ⟨v,rfl⟩ := e.surjective y
      rw [img]
      constructor
      · intro h
        obtain ⟨vm,x,hx,xv⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(ein em).2 vm,e x,mem_image_of_mem _ hx,(rel _ (aL hx) _ vm).1 xv⟩
      · intro h
        obtain ⟨vm,z,hz,hzv⟩ := mem_filter.mp h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨(ein em).1 vm,x,hx,(rel _ (aL hx) _ ((ein em).1 vm)).2 hzv⟩
    have tie : d (A.image e) = d A := by simp [d,← equiv,card_image_of_injective _ e.injective]
    exact eq_of_subset_of_card_le (together _ sub tie) (by simp [card_image_of_injective _ e.injective])
  have saturated : Saturated L M q A := by
    constructor
    · intro v vm va
      have inc : insert v A ⊆ L := insert_subset vm aL
      have strict : d (insert v A) < d A := lt_of_le_of_ne (max _ inc)
        (fun eq => va (together _ inc eq (mem_insert_self _ _)))
      have sz := card_insert_of_notMem va
      dsimp only [d] at strict
      change (N A).card+2 ≤ (N (insert v A)).card
      omega
    · intro v va
      have h := max (A.erase v) ((erase_subset _ _).trans aL)
      have sz := card_erase_of_mem va
      have pos := card_pos.mpr ⟨v,va⟩
      dsimp only [d] at h
      change (N A).card ≤ (N (A.erase v)).card+1
      omega
  have h := test A aL stable saturated
  intro X xL
  have bestX := max X xL
  change A.card ≤ (N A).card at h
  dsimp [d] at bestX
  change X.card ≤ (N X).card
  omega

private def separated {α : Type} (q : α → α → Prop) (A : Finset α) :=
  ∀ x ∈ A, ∀ y ∈ A, q x y → x = y

/-- Raise all members of an antichain at its lowest remaining rank simultaneously.
The direction q can be inclusion or reverse inclusion. -/
private theorem liftRanks {α : Type} [DecidableEq α] (L : Finset α) (rank : α → ℕ)
    (q : α → α → Prop) (trans : ∀ {x y z}, q x y → q y z → q x z)
    (strict : ∀ x ∈ L, ∀ y ∈ L, q x y → rank y ≤ rank x → x = y)
    (A : Finset α) (sub : A ⊆ L) (anti : separated q A) (top : ℕ) (cap : ∀ x ∈ A, rank x ≤ top)
    (p : ℕ) (pt : p ≤ top) (hall : ∀ r < p, ∀ X ⊆ L.filter (fun x => rank x = r),
      X.card ≤ (neighbors (L.filter (fun x => rank x = r+1)) q X).card) :
    ∃ B ⊆ L, A.card ≤ B.card ∧ separated q B ∧ ∀ x ∈ B, p ≤ rank x ∧ rank x ≤ top := by
  classical
  induction p with
  | zero => exact ⟨A,sub,le_rfl,anti,fun x hx => ⟨Nat.zero_le _,cap x hx⟩⟩
  | succ p ih =>
    obtain ⟨B,bl,ab,sep,rangeB⟩ := ih (by omega) (fun r hr => hall r (by omega))
    let X := B.filter (fun x => rank x = p)
    let Y := B \ X
    let Z := neighbors (L.filter (fun x => rank x = p+1)) q X
    have xL : X ⊆ L.filter (fun x => rank x = p) := fun _ hx =>
      mem_filter.mpr ⟨bl (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    have cx : X.card ≤ Z.card := hall p (by omega) X xL
    have yl {x} (hx : x ∈ Y) : x ∈ B := (mem_sdiff.mp hx).1
    have yr {x} (hx : x ∈ Y) : p+1 ≤ rank x := by
      have lo := (rangeB x (yl hx)).1
      have ne : rank x ≠ p := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨yl hx,h⟩)
      omega
    have zinfo {z} (hz : z ∈ Z) :
        z ∈ L ∧ rank z = p+1 ∧ ∃ x ∈ B, rank x = p ∧ q x z := by
      obtain ⟨hz,x,hx,r⟩ := mem_filter.mp hz
      exact ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,r⟩
    have exclude {z y} (hz : z ∈ Z) (hy : y ∈ Y) (zy : q z y) : False := by
      obtain ⟨_,_,x,hx,xr,xz⟩ := zinfo hz
      have e := sep x hx y (yl hy) (trans xz zy)
      have := yr hy
      rw [e] at xr
      omega
    have dis : Disjoint Y Z := disjoint_left.mpr (by
      intro z hy hz
      obtain ⟨_,_,x,hx,xr,xz⟩ := zinfo hz
      have e := sep x hx z (yl hy) xz
      have := yr hy
      rw [e] at xr
      omega)
    refine ⟨Y ∪ Z,union_subset (fun _ h => bl (yl h)) (fun _ h => (zinfo h).1),?_,?_,?_⟩
    · rw [card_union_of_disjoint dis]
      have h : Y.card = B.card-X.card := card_sdiff_of_subset (filter_subset _ _)
      have := card_le_card (filter_subset (fun x => rank x = p) B)
      omega
    · intro x hx y hy le
      rcases mem_union.mp hx with xY | xZ <;> rcases mem_union.mp hy with yY | yZ
      · exact sep x (yl xY) y (yl yY) le
      · exact strict _ (bl (yl xY)) _ (zinfo yZ).1 le ((zinfo yZ).2.1 ▸ yr xY)
      · exact (exclude xZ yY le).elim
      · exact strict _ (zinfo xZ).1 _ (zinfo yZ).1 le (by rw [(zinfo xZ).2.1,(zinfo yZ).2.1])
    · intro x hx
      rcases mem_union.mp hx with y | z
      · exact ⟨yr y,(rangeB x (yl y)).2⟩
      · rw [(zinfo z).2.1]
        exact ⟨le_rfl,pt⟩

/-- The rank consisting of the ideals of cardinality r. -/
private noncomputable def level (n r : ℕ) := (ideals n).filter (fun D => D.card = r)

/-- Hall's lower-shadow inequality above a largest rank, restricted to symmetric families. -/
def H1 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card=j)).card ≤ ((ideals n).filter (fun D => D.card=p)).card) →
    ∀ r : ℕ, p ≤ r → r < n →
    let L := (ideals n).filter (fun D => D.card=r+1)
    let M := (ideals n).filter (fun D => D.card=r)
    let q := fun (a b : Finset ℕ) => b ⊆ a
    let N := fun (Y : Finset (Finset ℕ)) => M.filter (fun b => ∃ a ∈ Y, q a b)
    ∀ X ⊆ L,
      (∀ e : Equiv.Perm (Finset ℕ), L.image e = L → M.image e = M →
        (∀ a ∈ L, ∀ b ∈ M, q a b ↔ q (e a) (e b)) → X.image e = X) →
      ((∀ v ∈ L, v ∉ X → (N X).card+2 ≤ (N (insert v X)).card) ∧
        (∀ v ∈ X, (N X).card ≤ (N (X.erase v)).card+1)) →
      X.card ≤ (N X).card

/-- Hall expansion from each rank below a peak toward the next larger rank. -/
def H2 : Prop := ∀ n p : ℕ, p ≤ n →
    (∀ j ≤ n, ((ideals n).filter (fun D => D.card=j)).card ≤ ((ideals n).filter (fun D => D.card=p)).card) →
    ∀ r : ℕ, r < p →
    let L := (ideals n).filter (fun D => D.card=r)
    let M := (ideals n).filter (fun D => D.card=r+1)
    let q := fun (a b : Finset ℕ) => a ⊆ b
    let N := fun (Y : Finset (Finset ℕ)) => M.filter (fun b => ∃ a ∈ Y, q a b)
    ∀ X ⊆ L,
      (∀ e : Equiv.Perm (Finset ℕ), L.image e = L → M.image e = M →
        (∀ a ∈ L, ∀ b ∈ M, q a b ↔ q (e a) (e b)) → X.image e = X) →
      ((∀ v ∈ L, v ∉ X → (N X).card+2 ≤ (N (insert v X)).card) ∧
        (∀ v ∈ X, (N X).card ≤ (N (X.erase v)).card+1)) →
      X.card ≤ (N X).card

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_455518.main := by
  classical
  intro down up n A sub anti
  have bound (D) (h : D ∈ ideals n) : D.card ≤ n := by
    have hD : D ⊆ Icc 1 n := mem_powerset.mp (mem_filter.mp h).1
    simpa using card_le_card hD
  obtain ⟨p,mem,maximal⟩ := exists_max_image (range (n+1)) (fun j => (level n j).card)
    ⟨0,by simp⟩
  have pn : p ≤ n := by simpa using mem
  have peak (j) (le : j ≤ n) : (level n j).card ≤ (level n p).card :=
    maximal j (by simpa using le)
  have sep : separated (fun a b => a ⊆ b) A := by
    intro a ha b hb le
    by_contra ne
    exact anti ha hb ne le
  have upHall (r) (rp : r < p) := hall_of_stable (level n r) (level n (r+1)) (fun a b => a ⊆ b)
    (by simpa only [level,Stable,Saturated,neighbors] using up n p pn peak r rp)
  obtain ⟨B,bL,sizeB,sB,rB⟩ := liftRanks (ideals n) Finset.card (fun a b => a ⊆ b)
    (fun xy yz => xy.trans yz) (fun _ _ _ _ => eq_of_subset_of_card_le)
    A sub sep n (fun x hx => bound x (sub hx)) p pn upHall
  let rev (D : Finset ℕ) := n-D.card
  have levelRev (r) (hr : r ≤ n) : (ideals n).filter (fun D => rev D = r) = level n (n-r) := by
    apply filter_congr
    intro D hD
    have := bound D hD
    dsimp [rev]
    omega
  have downHall (r) (rp : r < n-p) :
      ∀ X ⊆ (ideals n).filter (fun D => rev D = r),
        X.card ≤ (neighbors ((ideals n).filter (fun D => rev D = r+1)) (fun a b => b ⊆ a) X).card := by
    rw [levelRev _ (by omega),levelRev _ (by omega),show n-r = (n-(r+1))+1 by omega]
    apply hall_of_stable
    simpa only [level,Stable,Saturated,neighbors] using down n p pn peak (n-(r+1)) (by omega) (by omega)
  have strict (x) (hx : x ∈ ideals n) (y) (hy : y ∈ ideals n) (s : y ⊆ x) (h : rev y ≤ rev x) : x = y := by
    have := bound x hx
    have := bound y hy
    dsimp [rev] at h
    exact (eq_of_subset_of_card_le s (by omega)).symm
  obtain ⟨C,cL,sizeC,_,rC⟩ := liftRanks (ideals n) rev (fun a b => b ⊆ a)
    (fun yx zy => zy.trans yx) strict B bL (fun x hx y hy le => (sB y hy x hx le).symm)
    (n-p) (by intro x hx; have := (rB x hx).1; dsimp [rev]; omega) (n-p) le_rfl downHall
  refine ⟨p,sizeB.trans (sizeC.trans (card_le_card ?_))⟩
  intro x hx
  have h := rC x hx
  have := bound x (cL hx)
  dsimp [rev] at h
  exact mem_filter.mpr ⟨cL hx,by omega⟩

end OMA.R_mo_455518_R1
