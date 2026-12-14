import OMAReductions.R_oeis_a377334_R1
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.R_oeis_a377334_R1_H1_R1

open OMA.S_oeis_a377334 Finset
open scoped BigOperators

private abbrev Reach (S : Finset Cell) := Relation.ReflTransGen
  (fun a b : Cell => a ∈ S ∧ b ∈ S ∧ FaceAdjacent a b)

private def positiveCell (q : Cell) : Prop := ∀ i, 0 ≤ q i
private def absoluteCell (x : Cell) : Cell := fun i => |x i|
private def signedCell (m : Finset (Fin 3)) (x : Cell) : Cell := fun i => if i ∈ m then -x i else x i
private def support (x : Cell) : Finset (Fin 3) := univ.filter fun i => x i ≠ 0
private def negativeMask (x : Cell) : Finset (Fin 3) := univ.filter fun i => x i < 0
private def orbit (q : Cell) : Finset Cell := (support q).powerset.image fun m => signedCell m q
private def reflect (Q : Finset Cell) : Finset Cell := Q.biUnion orbit
private def fold (S : Finset Cell) := S.image absoluteCell
private def weight (Q : Finset Cell) := ∑ q ∈ Q,2^(support q).card
private def walls (Q : Finset Cell) : Prop := ∀ i : Fin 3, ∃ q ∈ Q,q i=0
private def permutations (Q : Finset Cell) : Prop := ∀ q ∈ Q,∀ σ : Equiv.Perm (Fin 3),(fun i => q (σ i)) ∈ Q

private theorem abs_positive (x : Cell) : positiveCell (absoluteCell x) := fun i => abs_nonneg (x i)
private theorem abs_eq {q : Cell} (h : positiveCell q) : absoluteCell q=q := by
  funext i
  exact abs_of_nonneg (h i)

private theorem abs_signed (m : Finset (Fin 3)) (x : Cell) : absoluteCell (signedCell m x)=absoluteCell x := by
  funext i
  by_cases hi : i ∈ m <;> simp [absoluteCell,signedCell,hi]

private theorem restore (x : Cell) : signedCell (negativeMask x) (absoluteCell x)=x := by
  funext i
  by_cases hn : x i < 0
  · simp [signedCell,negativeMask,absoluteCell,hn,abs_of_neg hn]
  · simp [signedCell,negativeMask,absoluteCell,hn,abs_of_nonneg (le_of_not_gt hn)]

private theorem orbit_iff {q x : Cell} (hq : positiveCell q) : x ∈ orbit q ↔ absoluteCell x=q := by
  constructor
  · intro h
    obtain ⟨m,_,rfl⟩ := mem_image.mp h
    exact (abs_signed m q).trans (abs_eq hq)
  · rintro rfl
    apply mem_image.mpr
    refine ⟨negativeMask x,mem_powerset.mpr ?_,restore x⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,abs_ne_zero.mpr (ne_of_lt (mem_filter.mp hi).2)⟩

private theorem reflect_iff {Q : Finset Cell} (positive : ∀ q ∈ Q,positiveCell q) (x : Cell) :
    x ∈ reflect Q ↔ absoluteCell x ∈ Q := by
  constructor
  · intro h
    obtain ⟨q,hq,hx⟩ := mem_biUnion.mp h
    simpa only [(orbit_iff (positive q hq)).mp hx] using hq
  · intro h
    exact mem_biUnion.mpr ⟨absoluteCell x,h,(orbit_iff (abs_positive x)).mpr rfl⟩

private theorem orbit_card (q : Cell) : (orbit q).card = 2^(support q).card := by
  apply Eq.trans (card_image_of_injOn ?_) (card_powerset _)
  intro m hm t ht eq
  have sm := mem_powerset.mp hm
  have st := mem_powerset.mp ht
  ext i
  have si := congrFun eq i
  change (if i ∈ m then -q i else q i)=(if i ∈ t then -q i else q i) at si
  by_cases am : i ∈ m <;> by_cases at' : i ∈ t <;> simp_all only [if_true,if_false,iff_self]
  · have nz := (mem_filter.mp (sm am)).2; omega
  · have nz := (mem_filter.mp (st at')).2; omega

/-- Each nonzero coordinate contributes independently one sign bit.
Different octant cells have disjoint sign orbits. -/
theorem reflected_card (Q : Finset Cell) (positive : ∀ q ∈ Q,positiveCell q) : (reflect Q).card=weight Q := by
  unfold reflect weight
  rw [card_biUnion]
  · exact sum_congr rfl fun q _ => orbit_card q
  · intro a ha b hb ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (((orbit_iff (positive _ ha)).mp hx).symm.trans ((orbit_iff (positive _ hb)).mp hy))

private theorem folded_positive (S : Finset Cell) : ∀ q ∈ fold S,positiveCell q := by
  rintro q hq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hq
  exact abs_positive x

private theorem signs_mem {S : Finset Cell} (h : FullySymmetric S) (m : Finset (Fin 3)) {x : Cell} (hx : x ∈ S) :
    signedCell m x ∈ S := by
  change (fun i => if i ∈ m then -x i else x i) ∈ S
  simpa only [Equiv.refl_apply,decide_eq_true_eq] using h x hx (Equiv.refl _) (fun i => decide (i ∈ m))

private theorem abs_mem {S : Finset Cell} (h : FullySymmetric S) {x : Cell} (hx : x ∈ S) : absoluteCell x ∈ S := by
  have e : signedCell (negativeMask x) x=absoluteCell x := by
    funext i
    by_cases hn : x i < 0
    · simp [signedCell,negativeMask,absoluteCell,hn,abs_of_neg hn]
    · simp [signedCell,negativeMask,absoluteCell,hn,abs_of_nonneg (le_of_not_gt hn)]
  exact e ▸ signs_mem h _ hx

theorem reconstruct (S : Finset Cell) (h : FullySymmetric S) : reflect (fold S)=S := by
  ext x
  rw [reflect_iff (folded_positive S)]
  constructor
  · intro hx
    obtain ⟨y,hy,same⟩ := mem_image.mp hx
    have hh : absoluteCell x ∈ S := same ▸ abs_mem h hy
    exact restore x ▸ signs_mem h (negativeMask x) hh
  · intro hx
    exact mem_image.mpr ⟨x,hx,rfl⟩

private theorem fold_reflect (Q : Finset Cell) (positive : ∀ q ∈ Q,positiveCell q) : fold (reflect Q)=Q := by
  ext q
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (reflect_iff positive _).mp hx
  · intro h
    have e := abs_eq (positive _ h)
    exact mem_image.mpr ⟨q,(reflect_iff positive q).mpr (by rw [e]; exact h),e⟩

private theorem fold_perms {S : Finset Cell} (hs : FullySymmetric S) : permutations (fold S) := by
  intro q hq σ
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  exact mem_image.mpr ⟨fun j => x (σ j), hs x hx σ (fun _ => false),rfl⟩

private theorem reflect_symmetric {Q : Finset Cell} (pos : ∀ q ∈ Q,positiveCell q) (perm : permutations Q) :
    FullySymmetric (reflect Q) := by
  intro x hx σ s
  apply (reflect_iff pos _).mpr
  have e : absoluteCell (fun i => if s i then -x (σ i) else x (σ i)) = (fun i => absoluteCell x (σ i)) := by
    funext i
    cases hs : s i <;> simp [absoluteCell,hs]
  rw [e]
  exact perm _ ((reflect_iff pos _).mp hx) σ

private theorem abs_adj {x y : Cell} (adj : FaceAdjacent x y) : FaceAdjacent (absoluteCell x) (absoluteCell y) := by
  obtain ⟨i,hi,others⟩ := adj
  refine ⟨i,?_,fun j hj => congrArg abs (others j hj)⟩
  change abs (abs (x i) - abs (y i)) = 1
  simp only [abs_eq_max_neg] at *
  omega

private theorem signed_adj (m : Finset (Fin 3)) {x y : Cell} (adj : FaceAdjacent x y) :
    FaceAdjacent (signedCell m x) (signedCell m y) := by
  obtain ⟨i,hi,others⟩ := adj
  refine ⟨i,?_,fun j hj => by simp only [signedCell,others j hj]⟩
  by_cases hm : i ∈ m <;> simpa [signedCell,hm,neg_add_eq_sub,abs_sub_comm] using hi

private theorem reverse_path {S : Finset Cell} {x y : Cell} (r : Reach S x y) : Reach S y x := by
  induction r with
  | refl => exact .refl
  | tail r hs ih =>
    obtain ⟨hx,hy,i,hi,others⟩ := hs
    exact ih.head ⟨hy,hx,i,by rwa [abs_sub_comm],fun j hj => (others j hj).symm⟩

theorem fold_connected (S : Finset Cell) (h : FaceConnected S) : FaceConnected (fold S) := by
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := h.1
    exact ⟨absoluteCell x,mem_image.mpr ⟨x,hx,rfl⟩⟩
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (h.2 x hx y hy).lift absoluteCell (fun x y edge =>
      ⟨mem_image.mpr ⟨x,edge.1,rfl⟩,mem_image.mpr ⟨y,edge.2.1,rfl⟩,abs_adj edge.2.2⟩)


private theorem reflect_contains {Q : Finset Cell} (pos : ∀ q ∈ Q,positiveCell q) {q : Cell} (hq : q ∈ Q) :
    q ∈ reflect Q := (reflect_iff pos _).mpr (by rw [abs_eq (pos _ hq)]; exact hq)

private theorem signed_in {Q : Finset Cell} (pos : ∀ q ∈ Q,positiveCell q) (m : Finset (Fin 3))
    {q : Cell} (hq : q ∈ Q) : signedCell m q ∈ reflect Q := by
  rw [reflect_iff pos,abs_signed,abs_eq (pos _ hq)]
  exact hq

private theorem step_bounds {a b : Cell} (h : FaceAdjacent a b) (i : Fin 3) : a i ≤ b i+1 ∧ b i ≤ a i+1 := by
  obtain ⟨j,hj,rest⟩ := h
  by_cases e : i=j
  · subst j; simp only [abs_eq_max_neg] at hj; omega
  · rw [rest i e]; omega

private theorem reflect_walls {Q : Finset Cell} (pos : ∀ q ∈ Q,positiveCell q) (h : FaceConnected (reflect Q)) :
    walls Q := by
  intro i
  by_contra missing
  have nz (x : Cell) (hx : x ∈ reflect Q) : x i ≠ 0 := by
    intro eq
    exact missing ⟨absoluteCell x,(reflect_iff pos _).mp hx,by simp [absoluteCell,eq]⟩
  obtain ⟨x,hx⟩ := h.1
  let q := absoluteCell x
  have hq : q ∈ Q := (reflect_iff pos _).mp hx
  have qs := reflect_contains pos hq
  have qi : 0 < q i := lt_of_le_of_ne (pos _ hq i) (nz q qs).symm
  have keep (y : Cell) (r : Reach (reflect Q) q y) : 0 < y i := by
    induction r with
    | refl => exact qi
    | tail r edge ih =>
      have ne := nz _ edge.2.1
      have diff := step_bounds edge.2.2 i
      omega
  have impossible := keep (signedCell {i} q) (h.2 _ qs _ (signed_in pos _ hq))
  change 0 < (if i ∈ ({i} : Finset (Fin 3)) then -q i else q i) at impossible
  simp only [mem_singleton_self,if_true] at impossible
  omega

private theorem wall_gluing {Q : Finset Cell} (pos : ∀ q ∈ Q,positiveCell q)
    (connected : FaceConnected Q) (hits : walls Q) : FaceConnected (reflect Q) := by
  have liftSign (m : Finset (Fin 3)) {a b : Cell} (r : Reach Q a b) :
      Reach (reflect Q) (signedCell m a) (signedCell m b) :=
    r.lift (signedCell m) (fun _ _ edge => ⟨signed_in pos _ edge.1,signed_in pos _ edge.2.1,signed_adj _ edge.2.2⟩)
  have bridge (m : Finset (Fin 3)) (q : Cell) (hq : q ∈ Q) : Reach (reflect Q) (signedCell m q) q := by
    induction m using Finset.induction_on with
    | empty =>
      have e : signedCell ∅ q=q := by funext j; simp [signedCell]
      rw [e]
    | @insert i m fresh ih =>
      obtain ⟨a,ha,wall⟩ := hits i
      have eq : signedCell (insert i m) a=signedCell m a := by
        funext j
        by_cases same : j=i
        · subst j; simp [signedCell,wall]
        · simp [signedCell,same]
      have out := liftSign (insert i m) (connected.2 q hq a ha)
      rw [eq] at out
      exact (out.trans (liftSign m (connected.2 a ha q hq))).trans ih
  obtain ⟨a,ha⟩ := connected.1
  refine ⟨⟨a,reflect_contains pos ha⟩,?_⟩
  intro x hx y hy
  have qx := (reflect_iff pos _).mp hx
  have qy := (reflect_iff pos _).mp hy
  have left := bridge (negativeMask x) (absoluteCell x) qx
  have right := bridge (negativeMask y) (absoluteCell y) qy
  rw [restore] at left right
  have middle : Reach (reflect Q) (absoluteCell x) (absoluteCell y) :=
    (connected.2 _ qx _ qy).lift id (fun _ _ edge => ⟨reflect_contains pos edge.1,reflect_contains pos edge.2.1,edge.2.2⟩)
  exact (left.trans middle).trans (reverse_path right)

/-- The octants glue to a connected polycube exactly when the octant
shape is connected and meets all three reflecting coordinate planes. -/
theorem connectivity_iff (Q : Finset Cell) (pos : ∀ q ∈ Q,positiveCell q) :
    FaceConnected (reflect Q) ↔ FaceConnected Q ∧ walls Q := by
  constructor
  · intro h
    have c := fold_connected (reflect Q) h
    rw [fold_reflect Q pos] at c
    exact ⟨c,reflect_walls pos h⟩
  · rintro ⟨c,w⟩
    exact wall_gluing pos c w

private def shapeFamily (n : ℕ) : Set (Finset Cell) :=
  {Q | (∀ q ∈ Q,positiveCell q) ∧ permutations Q ∧ FaceConnected Q ∧ walls Q ∧ weight Q=n}

/-- A bijection, preserving total volume, between symmetric polycubes
and weighted shapes in the nonnegative octant. -/
theorem octant_count (n : ℕ) : polycubeCount n=(shapeFamily n).ncard := by
  apply Set.ncard_congr (fun S _ => fold S)
  · rintro S ⟨sz,con,sy⟩
    have pos := folded_positive S
    have rc : FaceConnected (reflect (fold S)) := by rwa [reconstruct S sy]
    refine ⟨pos,fold_perms sy,fold_connected _ con,reflect_walls pos rc,?_⟩
    rw [← reflected_card _ pos,reconstruct _ sy,sz]
  · rintro S T ⟨_,_,ss⟩ ⟨_,_,st⟩ eq
    simpa only [reconstruct S ss,reconstruct T st] using congrArg reflect eq
  · rintro Q ⟨pos,perm,con,w,sz⟩
    exact ⟨reflect Q,⟨(reflected_card _ pos).trans sz,wall_gluing pos con w,reflect_symmetric pos perm⟩,fold_reflect _ pos⟩


private def halfWeight (B : Finset Cell) := ∑ q ∈ B, 2^((support q).card-1)

private theorem positive_support {q : Cell} (hq : q ≠ 0) : 0 < (support q).card := by
  apply card_pos.mpr
  by_contra empty
  apply hq
  funext i
  by_contra ne
  exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩

private theorem double_weight (B : Finset Cell) (hz : 0 ∉ B) : weight B=2*halfWeight B := by
  unfold weight halfWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  have h : 0 < (support q).card := positive_support (fun eq => hz (eq ▸ hq))
  rw [←Nat.pow_succ']
  congr 1
  omega

private theorem with_origin (B : Finset Cell) (hz : 0 ∉ B) : weight (insert 0 B)=2*halfWeight B+1 := by
  unfold weight
  rw [sum_insert hz]
  have z : support 0=∅ := by ext j; simp [support]
  rw [z,card_empty,pow_zero]
  change 1+weight B=_
  rw [double_weight B hz,Nat.add_comm]

private theorem cardinal_parity (Q : Finset Cell) : 2 ∣ weight Q ↔ 0 ∉ Q := by
  by_cases hz : 0 ∈ Q
  · have no : 0 ∉ Q.erase 0 := notMem_erase _ _
    have e := with_origin (Q.erase 0) no
    rw [insert_erase hz] at e
    simp only [hz,not_true_eq_false,iff_false]
    omega
  · rw [double_weight _ hz]
    simp [hz]

private def touchesOrigin (B : Finset Cell) : Prop :=
  ∀ q ∈ B,∃ a ∈ B,FaceAdjacent 0 a ∧ Reach B a q

/-- Adding the origin connects the octant exactly when every component
in the punctured octant contains a face neighbor of the origin. -/
theorem insert_origin_iff (B : Finset Cell) (hz : 0 ∉ B) :
    FaceConnected (insert 0 B) ↔ touchesOrigin B := by
  constructor
  · intro connected q hq
    have cover (y : Cell) (r : Reach (insert 0 B) 0 y) :
        y=0 ∨ ∃ a ∈ B, FaceAdjacent 0 a ∧ Reach B a y := by
      induction r with
      | refl => exact Or.inl rfl
      | @tail b c r edge ih =>
        by_cases hc : c=0
        · exact Or.inl hc
        · have cb := (mem_insert.mp edge.2.1).resolve_left hc
          apply Or.inr
          by_cases hb : b=0
          · exact ⟨c,cb,hb ▸ edge.2.2,.refl⟩
          · obtain ⟨a,ha,adj,path⟩ := ih.resolve_left hb
            exact ⟨a,ha,adj,path.tail ⟨(mem_insert.mp edge.1).resolve_left hb,cb,edge.2.2⟩⟩
    exact (cover q (connected.2 0 (mem_insert_self _ _) q (mem_insert_of_mem hq))).resolve_left (fun eq => hz (eq ▸ hq))
  · intro touch
    have fromZero (q : Cell) (h : q ∈ insert 0 B) : Reach (insert 0 B) 0 q := by
      rcases mem_insert.mp h with e | hq
      · subst q; exact .refl
      · obtain ⟨a,ha,adj,path⟩ := touch q hq
        have p : Reach (insert 0 B) a q := path.lift id (fun _ _ edge =>
          ⟨mem_insert_of_mem edge.1,mem_insert_of_mem edge.2.1,edge.2.2⟩)
        exact p.head ⟨mem_insert_self _ _,mem_insert_of_mem ha,adj⟩
    exact ⟨⟨0,mem_insert_self _ _⟩,fun a ha b hb => (reverse_path (fromZero a ha)).trans (fromZero b hb)⟩

private def baseShape (k : ℕ) (B : Finset Cell) : Prop :=
  0 ∉ B ∧ (∀ q ∈ B,positiveCell q) ∧ permutations B ∧ halfWeight B=k

private def evenShapes (k : ℕ) : Set (Finset Cell) := {B | baseShape k B ∧ FaceConnected B ∧ walls B}
private def oddShapes (k : ℕ) : Set (Finset Cell) := {B | baseShape k B ∧ touchesOrigin B}

private theorem permutations_erase (Q : Finset Cell) (perm : permutations Q) : permutations (Q.erase 0) := by
  intro q hq σ
  obtain ⟨ne,inside⟩ := mem_erase.mp hq
  apply mem_erase.mpr
  refine ⟨?_,perm q inside σ⟩
  intro bad
  apply ne
  funext j
  simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using congrFun bad (σ.symm j)

private theorem permutations_insert (B : Finset Cell) (perm : permutations B) : permutations (insert 0 B) := by
  intro q hq σ
  rcases mem_insert.mp hq with rfl | inside
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (perm _ inside _)

theorem even_count (k : ℕ) : polycubeCount (2*k)=(evenShapes k).ncard := by
  rw [octant_count]
  have eq : shapeFamily (2*k)=evenShapes k := by
    ext Q
    constructor
    · rintro ⟨pos,perm,con,wall,sz⟩
      have hz := (cardinal_parity Q).mp (sz ▸ dvd_mul_right 2 k)
      have d := double_weight Q hz
      exact ⟨⟨hz,pos,perm,by omega⟩,con,wall⟩
    · rintro ⟨⟨hz,pos,perm,sz⟩,con,wall⟩
      exact ⟨pos,perm,con,wall,by rw [double_weight _ hz,sz]⟩
  rw [eq]

theorem odd_count (k : ℕ) : polycubeCount (2*k+1)=(oddShapes k).ncard := by
  rw [octant_count]
  apply Set.ncard_congr (fun Q _ => Q.erase 0)
  · rintro Q ⟨pos,perm,con,wall,sz⟩
    have hz : 0 ∈ Q := by
      by_contra hn
      have e := double_weight Q hn
      omega
    have no : 0 ∉ Q.erase 0 := notMem_erase _ _
    have d := with_origin (Q.erase 0) no
    rw [insert_erase hz] at d
    exact ⟨⟨no,fun q hq => pos _ (mem_erase.mp hq).2,permutations_erase _ perm,by omega⟩,
      (insert_origin_iff _ no).mp (by rwa [insert_erase hz])⟩
  · rintro Q R ⟨_,_,_,_,sq⟩ ⟨_,_,_,_,sr⟩ eq
    have origin {S : Finset Cell} (sz : weight S=2*k+1) : 0 ∈ S := by
      by_contra hz
      have d := double_weight S hz
      omega
    simpa only [insert_erase (origin sq),insert_erase (origin sr)] using congrArg (insert 0) eq
  · rintro B ⟨⟨hz,pos,perm,sz⟩,touch⟩
    have positive : ∀ q ∈ insert 0 B,positiveCell q := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact fun _ => le_rfl
      · exact pos _ hq
    have allWalls : walls (insert 0 B) := fun _ => ⟨0,mem_insert_self _ _,rfl⟩
    exact ⟨insert 0 B,⟨positive,permutations_insert B perm,(insert_origin_iff B hz).mpr touch,allWalls,
        by rw [with_origin _ hz,sz]⟩,erase_insert hz⟩

def H1 : Prop := ∀ k : ℕ, polycubeCount (2*k)=(evenShapes k).ncard ∧
    polycubeCount (2*k+1)=(oddShapes k).ncard

theorem H1_holds : H1 := fun k => ⟨even_count k,odd_count k⟩

def H2 : Prop := ∀ k : ℕ,31 ≤ k → ((oddShapes (k-1)).ncard < (evenShapes k).ncard ↔ 3 ∣ k)

theorem main : H1 → H2 → OMA.R_oeis_a377334_R1.H1 := by
  intro desc sizes k hk
  rw [show 2*k-1=2*(k-1)+1 by omega,(desc (k-1)).2,(desc k).1]
  exact sizes k hk

theorem equivalent : H2 ↔ OMA.R_oeis_a377334_R1.H1 := by
  refine ⟨main H1_holds,?_⟩
  intro old k hk
  simpa only [show 2*k-1=2*(k-1)+1 by omega,odd_count,even_count] using old k hk

end OMA.R_oeis_a377334_R1_H1_R1
