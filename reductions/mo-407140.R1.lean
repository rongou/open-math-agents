import OMAStatements.S_mo_407140
import Mathlib

/-!
Switch the component of a marked boundary vertex in its two-color Kempe graph.
At a nonextendible coloring a pair of disconnected singleton boundary colors
gives two repairs. In the reverse direction the pivot belongs to a color
occurring exactly twice on the boundary, and the incoming color is missing.
At most four points of a five-point boundary can belong to doubletons.
-/
-- Credit: @Deldor14
namespace OMA.R_mo_407140_R1
open OMA.S_mo_407140 SimpleGraph Finset
open scoped Classical BigOperators

private def Proper {W : Type} (H : SimpleGraph W) (c : W → Fin 4) :=
  ∀ x y, H.Adj x y → c x ≠ c y

private noncomputable def colors {W : Type} [Fintype W] (H : SimpleGraph W) :=
  univ.filter (Proper H)

private def two {W : Type} (H : SimpleGraph W) (c : W → Fin 4) (a b : Fin 4) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private noncomputable def flip {W : Type} (H : SimpleGraph W) (c : W → Fin 4)
    (x : W) (b : Fin 4) (v : W) :=
  if (two H c (c x) b).Reachable x v then Equiv.swap (c x) b (c v) else c v

private lemma flip_root {W : Type} (H : SimpleGraph W) (c : W → Fin 4) (x) (b) :
    flip H c x b x = b := by simp [flip]

private lemma flip_two {W : Type} (H : SimpleGraph W) (c : W → Fin 4) (x) (b) :
    two H (flip H c x b) b (c x) = two H c (c x) b := by
  have pal (z) : (flip H c x b z = b ∨ flip H c x b z = c x) ↔ (c z = c x ∨ c z = b) := by
    unfold flip
    split_ifs <;> (try simp only [Equiv.swap_apply_def]) <;> grind
  ext i j
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [pal,pal]

private lemma flip_flip {W : Type} (H : SimpleGraph W) (c : W → Fin 4) (x) (b) :
    flip H (flip H c x b) x (c x) = c := by
  funext y
  unfold flip
  rw [show (if (two H c (c x) b).Reachable x x then Equiv.swap (c x) b (c x) else c x) = b from flip_root ..]
  change (if (two H (flip H c x b) b (c x)).Reachable x y then _ else _) = _
  rw [flip_two]
  split_ifs <;> simp_all [Equiv.swap_apply_def] <;> grind

private lemma flip_proper {W : Type} {H : SimpleGraph W} {c : W → Fin 4} (hc : Proper H c) (x) (b) :
    Proper H (flip H c x b) := by
  let K := two H c (c x) b
  have mixed (u v : W) (edge : H.Adj u v) (yes : K.Reachable x u) (no : ¬K.Reachable x v) :
      Equiv.swap (c x) b (c u) ≠ c v := by
    intro eq
    by_cases pal : c u = c x ∨ c u = b
    · have pal' : c v = c x ∨ c v = b := by rcases pal with h|h <;> simp_all
      exact no (yes.trans ((show K.Adj u v from ⟨edge,pal,pal'⟩).reachable))
    · exact hc u v edge (by simpa [Equiv.swap_apply_def,not_or.mp pal |>.1,not_or.mp pal |>.2] using eq)
  intro u v edge
  change (if K.Reachable x u then _ else _) ≠ (if K.Reachable x v then _ else _)
  split_ifs with h g g
  · exact (Equiv.swap ..).injective.ne (hc u v edge)
  · exact mixed u v edge h g
  · exact (mixed v u edge.symm g h).symm
  · exact hc u v edge

private noncomputable def miss {W : Type} (S : Finset W) (c : W → Fin 4) := univ \ S.image c
private noncomputable def sameColor {W : Type} (S : Finset W) (c : W → Fin 4) (a : Fin 4) :=
  S.filter (fun x => c x = a)
private noncomputable def doubletons {W : Type} (S : Finset W) (c : W → Fin 4) :=
  S.filter (fun x => (sameColor S c (c x)).card = 2)

private lemma doubletons_le {W : Type} (S : Finset W) (five : S.card = 5) (c : W → Fin 4) :
    (doubletons S c).card ≤ 4 := by
  classical
  let J := univ.filter (fun a => (sameColor S c a).card = 2)
  let A := doubletons S c
  have tot : A.card = ∑ a ∈ J, (A.filter (fun x => c x = a)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  have f (a) (ha : a ∈ J) : A.filter (fun x => c x = a) = sameColor S c a := by
    ext x
    change (x ∈ (doubletons S c).filter _ ↔ x ∈ S.filter _)
    simp only [mem_filter]
    have ok := (mem_filter.mp ha).2
    constructor
    · rintro ⟨hx,eq⟩; exact ⟨(mem_filter.mp hx).1,eq⟩
    · rintro ⟨hx,eq⟩; exact ⟨mem_filter.mpr ⟨hx,eq.symm ▸ ok⟩,eq⟩
  rw [sum_congr rfl (fun a ha => (congrArg Finset.card (f a ha)).trans (mem_filter.mp ha).2)] at tot
  simp at tot
  have le : A.card ≤ S.card := card_le_card (filter_subset ..)
  change A.card ≤ _
  omega

private def Can {W : Type} (H : SimpleGraph W) (S : Finset W) (c : W → Fin 4) (x y : W) : Prop :=
  x ∈ S ∧ y ∈ S ∧ c x ≠ c y ∧ (∀ z ∈ S, c z = c x → z = x) ∧
  (∀ z ∈ S, c z = c y → z = y) ∧ ¬(two H c (c x) (c y)).Reachable x y

private lemma can_symm {W : Type} {H : SimpleGraph W} {S : Finset W} {c : W → Fin 4} {x y}
    (h : Can H S c x y) : Can H S c y x := by
  obtain ⟨hx,hy,ne,ux,uy,no⟩ := h
  have eq : two H c (c y) (c x) = two H c (c x) (c y) := by
    ext u v; simp [two,or_comm]
  exact ⟨hy,hx,ne.symm,uy,ux,fun r => no (eq ▸ r.symm)⟩

private lemma flip_on_boundary {W : Type} {H : SimpleGraph W} {S : Finset W} {c : W → Fin 4} {x y}
    (h : Can H S c x y) {z} (hz : z ∈ S) :
    flip H c x (c y) z = if z = x then c y else c z := by
  obtain ⟨_,_,ne,ux,uy,no⟩ := h
  by_cases zx : z = x
  · subst z; simp [flip_root]
  simp only [if_neg zx]
  by_cases zy : c z = c y
  · obtain rfl := uy z hz zy
    simp [flip,no]
  have zne : c z ≠ c x := fun eq => zx (ux z hz eq)
  simp [flip,Equiv.swap_apply_def,zy,zne]

private lemma marked_image {W : Type} {H : SimpleGraph W} {S : Finset W} {c : W → Fin 4} {x y}
    (h : Can H S c x y) :
    x ∈ doubletons S (flip H c x (c y)) ∧ c x ∈ miss S (flip H c x (c y)) := by
  classical
  obtain ⟨hx,hy,ne,ux,uy,_⟩ := (show Can H S c x y from h)
  have xy : x ≠ y := fun eq => ne (congrArg c eq)
  have pair : sameColor S (flip H c x (c y)) (c y) = {x,y} := by
    ext z
    simp only [sameColor,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hz,eq⟩
      rw [flip_on_boundary h hz] at eq
      split_ifs at eq with e
      · exact Or.inl e
      · exact Or.inr (uy z hz eq)
    · rintro (rfl|rfl)
      · exact ⟨hx,flip_root ..⟩
      · exact ⟨hy,by simp [flip_on_boundary h hy,Ne.symm xy]⟩
  refine ⟨mem_filter.mpr ⟨hx,?_⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  · rw [flip_root,pair]; simp [xy]
  · rintro hit
    obtain ⟨z,hz,eq⟩ := mem_image.mp hit
    rw [flip_on_boundary h hz] at eq
    split_ifs at eq with e
    · exact ne eq.symm
    · exact e (ux z hz eq)

private noncomputable def moves {W : Type} (H : SimpleGraph W) (S : Finset W) (c : W → Fin 4) :=
  (S ×ˢ (univ : Finset (Fin 4))).filter (fun t => ∃ y, c y = t.2 ∧ Can H S c t.1 y)

private lemma mem_moves {W : Type} {H : SimpleGraph W} {S : Finset W} {c : W → Fin 4} {x : W} {b : Fin 4} :
    (x,b) ∈ moves H S c ↔ x ∈ S ∧ ∃ y, c y = b ∧ Can H S c x y := by
  simp [moves]

private lemma mem_colors {W : Type} [Fintype W] {H : SimpleGraph W} {c : W → Fin 4} :
    c ∈ colors H ↔ Proper H c := by simp [colors]

private lemma two_moves {W : Type} {H : SimpleGraph W} {S : Finset W} {c : W → Fin 4}
    (ok : (moves H S c).Nonempty) : 2 ≤ (moves H S c).card := by
  obtain ⟨⟨x,b⟩,h⟩ := ok
  obtain ⟨y,rfl,good⟩ := (mem_filter.mp h).2
  have rev := can_symm good
  refine one_lt_card.mpr ⟨_,h,(y,c x),mem_filter.mpr ⟨mem_product.mpr ⟨rev.1,mem_univ _⟩,x,rfl,rev⟩,?_⟩
  intro eq
  exact good.2.2.1 (congrArg (fun t : W × Fin 4 => c t.1) eq)

private lemma move_count {W : Type} [Fintype W] (H : SimpleGraph W) (S : Finset W)
    (five : S.card = 5) (U : Finset (W → Fin 4)) (sub : U ⊆ colors H) :
    (∑ c ∈ U, (moves H S c).card) ≤ 4 * ∑ c ∈ colors H, (miss S c).card := by
  classical
  let D := U.sigma (moves H S)
  let T := (colors H).sigma (fun c => doubletons S c ×ˢ miss S c)
  let F : (Σ _ : W → Fin 4, W × Fin 4) → (Σ _ : W → Fin 4, W × Fin 4) :=
    fun ⟨c,x,b⟩ => ⟨flip H c x b,x,c x⟩
  have inv : Function.Involutive F := by
    rintro ⟨c,x,b⟩
    simp [F,flip_flip,flip_root]
  have maps : Set.MapsTo F D T := by
    rintro ⟨c,x,b⟩ hz
    obtain ⟨hc,hm⟩ := mem_sigma.mp hz
    change (x,b) ∈ moves H S c at hm
    obtain ⟨y,eq,good⟩ := (mem_moves.mp hm).2
    change c y = b at eq
    subst b
    exact mem_sigma.mpr ⟨mem_colors.mpr (flip_proper (mem_colors.mp (sub hc)) x (c y)),
      mem_product.mpr (marked_image good)⟩
  have le := card_le_card_of_injOn F maps inv.injective.injOn
  simp only [D,T,card_sigma,card_product] at le
  apply le.trans
  rw [mul_sum]
  exact sum_le_sum fun c _ => Nat.mul_le_mul_right _ (doubletons_le S five c)

private noncomputable def boundary {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset {w : V // w ≠ v} := univ.filter (fun x => G.Adj v x.val)

private lemma boundary_card {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (boundary G v).card = G.degree v := by
  classical
  change _ = (G.neighborFinset v).card
  apply card_nbij Subtype.val
  · intro x hx; exact (G.mem_neighborFinset v _).mpr (mem_filter.mp hx).2
  · exact Subtype.val_injective.injOn
  · intro y hy
    have adj := (G.mem_neighborFinset v _).mp hy
    exact ⟨⟨y,adj.ne.symm⟩,mem_filter.mpr ⟨mem_univ _,adj⟩,rfl⟩

private lemma colors_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    (colors G).card = numColorings4 G := by
  unfold numColorings4 colors
  congr 1
  ext c
  simp [Proper]

private lemma extension_count {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (∑ c ∈ colors (G.induce {w : V | w ≠ v}), (miss (boundary G v) c).card) = numColorings4 G := by
  classical
  let W := {w : V // w ≠ v}
  let H := G.induce {w : V | w ≠ v}
  let S := boundary G v
  let F : (Σ _ : W → Fin 4, Fin 4) → V → Fin 4 :=
    fun ⟨c,b⟩ z => if h : z = v then b else c ⟨z,h⟩
  let J : (V → Fin 4) → (Σ _ : W → Fin 4, Fin 4) := fun c => ⟨fun z => c z.val,c v⟩
  rw [← colors_card]
  change (∑ c ∈ colors H, (miss S c).card) = (colors G).card
  rw [← card_sigma]
  apply card_nbij' F J
  · rintro ⟨c,b⟩ h
    obtain ⟨hc,hb⟩ := mem_sigma.mp h
    have ok := (mem_filter.mp hc).2
    have free {y : V} (e : G.Adj v y) : b ≠ c ⟨y,e.ne.symm⟩ := by
      intro eq
      exact (mem_sdiff.mp hb).2 (mem_image.mpr ⟨⟨y,e.ne.symm⟩,mem_filter.mpr ⟨mem_univ _,e⟩,eq.symm⟩)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x y e
    by_cases xv : x = v
    · subst x; simpa [F,e.ne.symm] using free e
    by_cases yv : y = v
    · subst y; simpa [F,xv] using (free e.symm).symm
    simpa [F,xv,yv] using ok ⟨x,xv⟩ ⟨y,yv⟩ e
  · intro c hc
    have ok := (mem_filter.mp hc).2
    apply mem_sigma.mpr
    refine ⟨mem_colors.mpr (fun x y edge => ok x.val y.val edge),mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    rintro hit
    obtain ⟨x,hx,eq⟩ := mem_image.mp hit
    exact ok v x.val (mem_filter.mp hx).2 eq.symm
  · rintro ⟨c,b⟩ _
    simp [F,J]
    funext z
    simp [z.property]
  · intro c _
    funext z
    by_cases h : z = v <;> simp [F,J,h]

private def Repair {W : Type} (H : SimpleGraph W) (S : Finset W) (c : W → Fin 4) :=
  ∃ x y, Can H S c x y

private lemma repair_moves {W : Type} {H : SimpleGraph W} {S : Finset W} {c : W → Fin 4}
    (h : Repair H S c) : (moves H S c).Nonempty := by
  obtain ⟨x,y,good⟩ := h
  exact ⟨(x,c y),mem_moves.mpr ⟨good.1,y,rfl,good⟩⟩

private lemma count_partition {W : Type} [Fintype W] (H : SimpleGraph W) (S : Finset W)
    (five : S.card = 5) :
    let C := colors H
    let U := C.filter (fun c => (miss S c).card = 0)
    let L := U.filter (fun c => ¬Repair H S c)
    let E := ∑ c ∈ C, (miss S c).card
    C.card - U.card ≤ E ∧ U.card - L.card ≤ 2*E ∧ L.card ≤ U.card ∧ U.card ≤ C.card := by
  classical
  intro C U L E
  let A := C.filter (fun c => ¬(miss S c).card = 0)
  let R := U.filter (fun c => Repair H S c)
  have au : U.card + A.card = C.card := card_filter_add_card_filter_not ..
  have rl : R.card + L.card = U.card := card_filter_add_card_filter_not ..
  have one : A.card ≤ E := calc
    A.card = ∑ _ ∈ A, 1 := by simp
    _ ≤ ∑ c ∈ A, (miss S c).card := sum_le_sum (fun c hc => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hc).2)
    _ ≤ E := sum_le_sum_of_subset (filter_subset ..)
  have twoR : 2*R.card ≤ 4*E := calc
    2*R.card = ∑ _ ∈ R, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ R, (moves H S c).card := sum_le_sum (fun c hc => two_moves (repair_moves (mem_filter.mp hc).2))
    _ ≤ 4*E := move_count H S five R (fun _ hc => (mem_filter.mp (mem_filter.mp hc).1).1)
  omega

private lemma balance {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (five : G.degree v = 5) :
    let H := G.induce {w : V | w ≠ v}
    let S := boundary G v
    let C := colors H
    let U := C.filter (fun c => (miss S c).card = 0)
    let L := U.filter (fun c => ¬Repair H S c)
    let E := numColorings4 G
    C.card - U.card ≤ E ∧ U.card - L.card ≤ 2*E ∧ L.card ≤ U.card ∧ U.card ≤ C.card := by
  intro H S C U L E
  have eq : (∑ c ∈ colors H, (miss S c).card) = E := extension_count G v
  rw [← eq]
  exact count_partition H S ((boundary_card G v).trans five)

/-- Universal estimate for a degree-five deletion, without planarity.
A nonextendible coloring is locked if every pair of singleton boundary
colors is Kempe-connected. In particular zero locked colorings gives the
stronger factor three. -/
theorem locked_estimate {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (five : G.degree v = 5) :
    let H := G.induce {w : V | w ≠ v}
    let S := boundary G v
    let U := (colors H).filter (fun c => (miss S c).card = 0)
    numColorings4 H ≤ 3 * numColorings4 G + (U.filter (fun c => ¬Repair H S c)).card := by
  intro H S U
  rw [← colors_card]
  obtain ⟨a,r,l,u⟩ := balance G v five
  change (colors H).card - U.card ≤ numColorings4 G at a
  change U.card - (U.filter (fun c => ¬Repair H S c)).card ≤ 2*numColorings4 G at r
  omega

/-- If the punctured graph is four-colorable, the whole graph admits at
least one coloring. This qualitative stage follows from the four-color theorem. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (v : V),
  IsMaximalPlanar G → G.degree v = 5 → 0 < numColorings4 (G.induce {w : V | w ≠ v}) →
  0 < numColorings4 G

/-- Only populations with more locked colorings than full colorings need a
planar estimate. The two truncated differences count genuine slack: each
extendible coloring has an extension and each pair of singleton repairs has
an injective encoding using a pivot multiplicity of at most four. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (v : V),
  IsMaximalPlanar G → G.degree v = 5 →
  let H := G.induce {w : V | w ≠ v}
  ∀ (S : Finset {w : V // w ≠ v}) (U L : Finset ({w : V // w ≠ v} → Fin 4)),
  (∀ x, x ∈ S ↔ G.Adj v x.val) →
  (∀ c, c ∈ U ↔ (∀ x y, H.Adj x y → c x ≠ c y) ∧
    ((univ : Finset (Fin 4)) \ S.image c).card = 0) →
  let K := fun (c : {w : V // w ≠ v} → Fin 4) (a b : Fin 4) =>
    (⟨fun x y => H.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b),
      ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩,⟨fun _ h => h.1.ne rfl⟩⟩ :
      SimpleGraph {w : V // w ≠ v})
  (∀ c, c ∈ L ↔ c ∈ U ∧ ¬∃ x y, x ∈ S ∧ y ∈ S ∧ c x ≠ c y ∧
    (∀ z ∈ S, c z = c x → z = x) ∧ (∀ z ∈ S, c z = c y → z = y) ∧
    ¬(K c (c x) (c y)).Reachable x y) →
  let E := numColorings4 G
  let A := numColorings4 H - U.card
  let R := U.card - L.card
  0 < E → E < L.card → L.card ≤ E + (E-A) + (2*E-R)

theorem main : H1 → H2 → type_of% @OMA.S_mo_407140.main := by
  intro pos hard V inst G v planar five
  let H := G.induce {w : V | w ≠ v}
  let S := boundary G v
  let C := colors H
  let U := C.filter (fun c => (miss S c).card = 0)
  let locked := U.filter (fun c => ¬Repair H S c)
  let L := locked.card
  let E := numColorings4 G
  change numColorings4 H ≤ 4*E
  by_cases empty : numColorings4 H = 0
  · simp [empty]
  have yes := pos V G v planar five (Nat.pos_of_ne_zero empty)
  obtain ⟨ha,hr,hl,hu⟩ := balance G v five
  by_cases few : L ≤ E
  · have bound := locked_estimate G v five
    change numColorings4 H ≤ 3*E + L at bound
    omega
  have residual := hard V G v planar five S U locked
    (by intro x; simp [S,boundary])
    (by intro c; change c ∈ (C.filter _) ↔ _; rw [mem_filter,mem_colors]; rfl)
    (by intro c; change c ∈ (U.filter _) ↔ _; rw [mem_filter]; rfl)
    yes (Nat.lt_of_not_ge few)
  change L ≤ E + (E-(numColorings4 H-U.card)) + (2*E-(U.card-L)) at residual
  rw [← colors_card] at residual
  change L ≤ E + (E-(C.card-U.card)) + (2*E-(U.card-L)) at residual
  change C.card-U.card ≤ E at ha
  change U.card-L ≤ 2*E at hr
  change L ≤ U.card at hl
  change U.card ≤ C.card at hu
  rw [← colors_card]
  change C.card ≤ _
  omega

end OMA.R_mo_407140_R1
