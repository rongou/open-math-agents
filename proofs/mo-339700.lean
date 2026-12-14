import OMAStatements.S_mo_339700

/- References:
Dominic van der Zypen, Pairwise non-isomorphic interval-isomorphic lattices, 2019, https://mathoverflow.net/questions/339700
H. M. MacNeille, Partially Ordered Sets, 1937, https://doi.org/10.1090/S0002-9947-1937-1501929-0
A. Abogatma and J. K. Truss, Countable homogeneous lattices, 2014, https://arxiv.org/abs/1406.0315
-/

namespace OMA.Mo339700

structure Embedding (A B : Type) [Lattice A] [Lattice B] where
  toFun : A → B
  inj' : Function.Injective toFun
  map_rel_iff' : ∀ {a b}, toFun a ≤ toFun b ↔ a ≤ b
  sup_eq : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b
  inf_eq : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b

instance {A B : Type} [Lattice A] [Lattice B] : CoeFun (Embedding A B) (fun _ => A → B) :=
  ⟨fun f => f.toFun⟩

namespace Embedding
variable {A B C : Type} [Lattice A] [Lattice B] [Lattice C]

theorem le_iff (f : Embedding A B) {a b : A} : f a ≤ f b ↔ a ≤ b :=
  f.map_rel_iff'

theorem mono (f : Embedding A B) : Monotone f := fun _ _ h => f.le_iff.mpr h

theorem inj (f : Embedding A B) : Function.Injective f := f.inj'

def comp (g : Embedding B C) (f : Embedding A B) : Embedding A C where
  toFun := fun a => g (f a)
  inj' := g.inj.comp f.inj
  map_rel_iff' := g.le_iff.trans f.le_iff
  sup_eq a b := show g (f (a ⊔ b)) = g (f a) ⊔ g (f b) by rw [f.sup_eq, g.sup_eq]
  inf_eq a b := show g (f (a ⊓ b)) = g (f a) ⊓ g (f b) by rw [f.inf_eq, g.inf_eq]

def id (A : Type) [Lattice A] : Embedding A A where
  toFun := fun a => a
  inj' := fun _ _ h => h
  map_rel_iff' := Iff.rfl
  sup_eq _ _ := rfl
  inf_eq _ _ := rfl

def ofIso (f : A ≃o B) : Embedding A B where
  toFun := f
  inj' := f.injective
  map_rel_iff' := f.map_rel_iff
  sup_eq := f.map_sup
  inf_eq := f.map_inf

def subtype (S : Sublattice A) : Embedding S A where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl
  sup_eq _ _ := rfl
  inf_eq _ _ := rfl

end Embedding

/- The order on the disjoint union compares elements in different lattices through
   an element of the shared lattice. The completion preserves the two lattice operations. -/
inductive Glue (A B : Type) where
  | inl : A → Glue A B
  | inr : B → Glue A B

section
variable {A B C : Type} [Lattice A] [Lattice B] [Lattice C]
variable (f : Embedding C A) (g : Embedding C B)

def amalgamLE : Glue A B → Glue A B → Prop
  | .inl a, .inl a' => a ≤ a'
  | .inr b, .inr b' => b ≤ b'
  | .inl a, .inr b => ∃ c, a ≤ f c ∧ g c ≤ b
  | .inr b, .inl a => ∃ c, b ≤ g c ∧ f c ≤ a

abbrev amalgamPreorder : Preorder (Glue A B) where
  le := amalgamLE f g
  lt a b := amalgamLE f g a b ∧ ¬ amalgamLE f g b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by cases x <;> exact le_rfl
  le_trans x y z := by
    cases x <;> cases y <;> cases z
    · exact le_trans
    · intro h ⟨c, hc, hc'⟩
      exact ⟨c, h.trans hc, hc'⟩
    · intro ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
      exact hc.trans ((f.mono (g.le_iff.mp (hc'.trans hd))).trans hd')
    · intro ⟨c, hc, hc'⟩ h
      exact ⟨c, hc, hc'.trans h⟩
    · intro ⟨c, hc, hc'⟩ h
      exact ⟨c, hc, hc'.trans h⟩
    · intro ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
      exact hc.trans ((g.mono (f.le_iff.mp (hc'.trans hd))).trans hd')
    · intro h ⟨c, hc, hc'⟩
      exact ⟨c, h.trans hc, hc'⟩
    · exact le_trans

def macClosure {P : Type} [Preorder P] (S : Set P) : Set P :=
  lowerBounds (upperBounds S)

theorem mac_extensive {P : Type} [Preorder P] (S : Set P) : S ⊆ macClosure S :=
  fun _ hx _ hz => hz hx

theorem mac_mono {P : Type} [Preorder P] : Monotone (macClosure : Set P → Set P) :=
  fun _ _ h _ hx _ hz => hx (fun _ hw => hz (h hw))

theorem mac_idempotent {P : Type} [Preorder P] (S : Set P) :
    macClosure (macClosure S) = macClosure S :=
  Set.Subset.antisymm (fun _ hx _ hz => hx (fun _ hy => hy hz)) (mac_extensive _)

def Cuts (P : Type) [Preorder P] := { S : Set P // macClosure S = S }

instance cutsLattice {P : Type} [Preorder P] : Lattice (Cuts P) where
  le a b := a.val ⊆ b.val
  lt a b := a.val ⊆ b.val ∧ ¬ b.val ⊆ a.val
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := fun _ h => h
  le_trans _ _ _ h k := fun _ hx => k (h hx)
  le_antisymm _ _ h k := Subtype.ext (Set.Subset.antisymm h k)
  sup a b := ⟨macClosure (a.val ∪ b.val), mac_idempotent _⟩
  le_sup_left _ _ := fun _ hx => mac_extensive _ (Or.inl hx)
  le_sup_right _ _ := fun _ hx => mac_extensive _ (Or.inr hx)
  sup_le a b c h k := by
    change macClosure (a.val ∪ b.val) ⊆ c.val
    exact c.property ▸ mac_mono (Set.union_subset h k)
  inf a b := ⟨a.val ∩ b.val, by
    apply Set.Subset.antisymm _ (mac_extensive _)
    intro x hx
    exact ⟨a.property ▸ mac_mono (Set.inter_subset_left (s := a.val) (t := b.val)) hx,
      b.property ▸ mac_mono (Set.inter_subset_right (s := a.val) (t := b.val)) hx⟩⟩
  inf_le_left _ _ := fun _ hx => hx.1
  inf_le_right _ _ := fun _ hx => hx.2
  le_inf _ _ _ h k := fun _ hx => ⟨h hx, k hx⟩

def atCut {P : Type} [Preorder P] (x : P) : Cuts P :=
  ⟨Set.Iic x, by
    apply Set.Subset.antisymm _ (mac_extensive _)
    intro y hy
    exact hy (fun _ hz => hz)⟩

theorem atCut_le {P : Type} [Preorder P] {x y : P} :
    atCut x ≤ atCut y ↔ x ≤ y :=
  ⟨fun h => h le_rfl, fun h _ hz => hz.trans h⟩

theorem atCut_sup {P : Type} [Preorder P] {x y z : P}
    (h : ∀ w, z ≤ w ↔ x ≤ w ∧ y ≤ w) :
    atCut z = atCut x ⊔ atCut y := by
  apply le_antisymm
  · have hx : atCut x ≤ atCut x ⊔ atCut y := le_sup_left
    have hy : atCut y ≤ atCut x ⊔ atCut y := le_sup_right
    let S := atCut x ⊔ atCut y
    have hS : macClosure S.val = S.val :=
      S.property
    change Set.Iic z ⊆ S.val
    rw [← hS]
    intro p hp w hw
    exact hp.trans ((h w).mpr ⟨hw (hx le_rfl), hw (hy le_rfl)⟩)
  · exact sup_le (atCut_le.mpr ((h z).mp le_rfl).1) (atCut_le.mpr ((h z).mp le_rfl).2)

theorem atCut_inf {P : Type} [Preorder P] {x y z : P}
    (h : ∀ w, w ≤ z ↔ w ≤ x ∧ w ≤ y) :
    atCut z = atCut x ⊓ atCut y := by
  apply le_antisymm
  · exact le_inf (atCut_le.mpr ((h z).mp le_rfl).1) (atCut_le.mpr ((h z).mp le_rfl).2)
  · intro p hp
    exact (h p).mpr ⟨(show atCut x ⊓ atCut y ≤ atCut x from inf_le_left) hp,
      (show atCut x ⊓ atCut y ≤ atCut y from inf_le_right) hp⟩

def amalgamInl : letI := amalgamPreorder f g; Embedding A (Cuts (Glue A B)) :=
  letI := amalgamPreorder f g
  { toFun := fun a => atCut (.inl a)
    inj' := fun a b h => le_antisymm
      ((atCut_le (x := Glue.inl a) (y := Glue.inl b)).mp (le_of_eq h))
      ((atCut_le (x := Glue.inl b) (y := Glue.inl a)).mp (le_of_eq h.symm))
    map_rel_iff' := atCut_le
    sup_eq := fun a b => atCut_sup (fun w => by
      cases w with
      | inl x => exact sup_le_iff
      | inr x =>
        change (∃ c, a ⊔ b ≤ f c ∧ g c ≤ x) ↔
          (∃ c, a ≤ f c ∧ g c ≤ x) ∧ (∃ c, b ≤ f c ∧ g c ≤ x)
        constructor
        · rintro ⟨c, hc, hc'⟩
          exact ⟨⟨c, le_sup_left.trans hc, hc'⟩, ⟨c, le_sup_right.trans hc, hc'⟩⟩
        · rintro ⟨⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩
          exact ⟨c ⊔ d, by rw [f.sup_eq]; exact sup_le_sup hc hd,
            by rw [g.sup_eq]; exact sup_le hc' hd'⟩)
    inf_eq := fun a b => atCut_inf (fun w => by
      cases w with
      | inl x => exact le_inf_iff
      | inr x =>
        change (∃ c, x ≤ g c ∧ f c ≤ a ⊓ b) ↔
          (∃ c, x ≤ g c ∧ f c ≤ a) ∧ (∃ c, x ≤ g c ∧ f c ≤ b)
        constructor
        · rintro ⟨c, hc, hc'⟩
          exact ⟨⟨c, hc, hc'.trans inf_le_left⟩, ⟨c, hc, hc'.trans inf_le_right⟩⟩
        · rintro ⟨⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩
          exact ⟨c ⊓ d, by rw [g.inf_eq]; exact le_inf hc hd,
            by rw [f.inf_eq]; exact inf_le_inf hc' hd'⟩) }

def amalgamInr : letI := amalgamPreorder f g; Embedding B (Cuts (Glue A B)) :=
  letI := amalgamPreorder f g
  { toFun := fun b => atCut (.inr b)
    inj' := fun a b h => le_antisymm
      ((atCut_le (x := Glue.inr a) (y := Glue.inr b)).mp (le_of_eq h))
      ((atCut_le (x := Glue.inr b) (y := Glue.inr a)).mp (le_of_eq h.symm))
    map_rel_iff' := atCut_le
    sup_eq := fun a b => atCut_sup (fun w => by
      cases w with
      | inr x => exact sup_le_iff
      | inl x =>
        change (∃ c, a ⊔ b ≤ g c ∧ f c ≤ x) ↔
          (∃ c, a ≤ g c ∧ f c ≤ x) ∧ (∃ c, b ≤ g c ∧ f c ≤ x)
        constructor
        · rintro ⟨c, hc, hc'⟩
          exact ⟨⟨c, le_sup_left.trans hc, hc'⟩, ⟨c, le_sup_right.trans hc, hc'⟩⟩
        · rintro ⟨⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩
          exact ⟨c ⊔ d, by rw [g.sup_eq]; exact sup_le_sup hc hd,
            by rw [f.sup_eq]; exact sup_le hc' hd'⟩)
    inf_eq := fun a b => atCut_inf (fun w => by
      cases w with
      | inr x => exact le_inf_iff
      | inl x =>
        change (∃ c, x ≤ f c ∧ g c ≤ a ⊓ b) ↔
          (∃ c, x ≤ f c ∧ g c ≤ a) ∧ (∃ c, x ≤ f c ∧ g c ≤ b)
        constructor
        · rintro ⟨c, hc, hc'⟩
          exact ⟨⟨c, hc, hc'.trans inf_le_left⟩, ⟨c, hc, hc'.trans inf_le_right⟩⟩
        · rintro ⟨⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩
          exact ⟨c ⊓ d, by rw [f.inf_eq]; exact le_inf hc hd,
            by rw [g.inf_eq]; exact inf_le_inf hc' hd'⟩) }

theorem amalgam_agree : letI := amalgamPreorder f g
    ∀ c, amalgamInl f g (f c) = amalgamInr f g (g c) :=
  by
    letI := amalgamPreorder f g
    intro c
    exact le_antisymm (atCut_le.mpr ⟨c, le_rfl, le_rfl⟩) (atCut_le.mpr ⟨c, le_rfl, le_rfl⟩)

end

end OMA.Mo339700

namespace OMA.Mo339700

/- Only the sublattice generated by the two countable images is needed. -/
def hullLayer {A : Type} [Lattice A] (S : Set A) : ℕ → Set A
  | 0 => S
  | n + 1 =>
    let T := hullLayer S n
    T ∪ ((fun p : A × A => p.1 ⊔ p.2) '' (T ×ˢ T) ∪
      (fun p : A × A => p.1 ⊓ p.2) '' (T ×ˢ T))

theorem hullLayer_step {A : Type} [Lattice A] (S : Set A) (n : ℕ) :
    hullLayer S n ⊆ hullLayer S (n + 1) := fun _ h => Or.inl h

theorem hullLayer_countable {A : Type} [Lattice A] {S : Set A} (hS : S.Countable) (n : ℕ) :
    (hullLayer S n).Countable := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    exact ih.union (((ih.prod ih).image _).union ((ih.prod ih).image _))

def hull {A : Type} [Lattice A] (S : Set A) : Sublattice A where
  carrier := ⋃ n, hullLayer S n
  supClosed' := by
    intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    let i := max m n
    have hmono := monotone_nat_of_le_succ (hullLayer_step S)
    exact Set.mem_iUnion.mpr ⟨i + 1, Or.inr (Or.inl
      ⟨(x, y), ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩)⟩
  infClosed' := by
    intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    let i := max m n
    have hmono := monotone_nat_of_le_succ (hullLayer_step S)
    exact Set.mem_iUnion.mpr ⟨i + 1, Or.inr (Or.inr
      ⟨(x, y), ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩)⟩

theorem mem_hull {A : Type} [Lattice A] {S : Set A} {a : A} (h : a ∈ S) :
    a ∈ hull S := Set.mem_iUnion.mpr ⟨0, h⟩

theorem countable_hull {A : Type} [Lattice A] {S : Set A} (h : S.Countable) :
    Countable (hull S) := (Set.countable_iUnion (hullLayer_countable h)).to_subtype

namespace Embedding
variable {A B : Type} [Lattice A] [Lattice B]

def into (f : Embedding A B) (S : Sublattice B) (h : ∀ a, f a ∈ S) : Embedding A S where
  toFun a := ⟨f a, h a⟩
  inj' := fun _ _ e => f.inj (congrArg Subtype.val e)
  map_rel_iff' := f.le_iff
  sup_eq a b := Subtype.ext (f.sup_eq a b)
  inf_eq a b := Subtype.ext (f.inf_eq a b)

theorem lt_iff (f : Embedding A B) {a b : A} : f a < f b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, f.le_iff, f.le_iff]

end Embedding

structure AmalgamResult (A B C : Type) [Lattice A] [Lattice B] [Lattice C]
    (f : Embedding C A) (g : Embedding C B) where
  carrier : Type
  lattice : Lattice carrier
  count : Countable carrier
  left : @Embedding A carrier _ lattice
  right : @Embedding B carrier _ lattice
  agree : ∀ c, left (f c) = right (g c)

def countableAmalgam {A B C : Type} [Lattice A] [Lattice B] [Lattice C]
    [Countable A] [Countable B] (f : Embedding C A) (g : Embedding C B) :
    AmalgamResult A B C f g := by
  letI := amalgamPreorder f g
  let i := amalgamInl f g
  let j := amalgamInr f g
  let S := hull (Set.range i ∪ Set.range j)
  exact ⟨S, inferInstance, countable_hull ((Set.countable_range i).union (Set.countable_range j)),
    i.into S (fun a => mem_hull (Or.inl ⟨a, rfl⟩)),
    j.into S (fun b => mem_hull (Or.inr ⟨b, rfl⟩)),
    fun c => Subtype.ext (amalgam_agree f g c)⟩

/- Both coordinate projections of the graph of a partial isomorphism are
   lattice embeddings. Amalgamating along them extends one side of the map. -/
structure PartialMap (A : Type) [Lattice A] where
  graph : Sublattice (A × A)
  order : ∀ {x y : A × A}, x ∈ graph → y ∈ graph → (x.1 ≤ y.1 ↔ x.2 ≤ y.2)

namespace PartialMap

variable {A B : Type} [Lattice A] [Lattice B]

def Holds (p : PartialMap A) (a b : A) : Prop := (a,b) ∈ p.graph

def first (p : PartialMap A) : Embedding p.graph A where
  toFun x := x.val.1
  inj' := by
    intro x y h
    exact Subtype.ext (Prod.ext h (le_antisymm
      ((p.order x.property y.property).mp (le_of_eq h))
      ((p.order y.property x.property).mp (le_of_eq h.symm))))
  map_rel_iff' := by
    intro a b
    change a.val.1 ≤ b.val.1 ↔ a.val.1 ≤ b.val.1 ∧ a.val.2 ≤ b.val.2
    exact ⟨fun h => ⟨h, (p.order a.property b.property).mp h⟩, And.left⟩
  sup_eq _ _ := rfl
  inf_eq _ _ := rfl

def second (p : PartialMap A) : Embedding p.graph A where
  toFun x := x.val.2
  inj' := by
    intro x y h
    exact Subtype.ext (Prod.ext (le_antisymm
      ((p.order x.property y.property).mpr (le_of_eq h))
      ((p.order y.property x.property).mpr (le_of_eq h.symm))) h)
  map_rel_iff' := by
    intro a b
    change a.val.2 ≤ b.val.2 ↔ a.val.1 ≤ b.val.1 ∧ a.val.2 ≤ b.val.2
    exact ⟨fun h => ⟨(p.order a.property b.property).mpr h, h⟩, And.right⟩
  sup_eq _ _ := rfl
  inf_eq _ _ := rfl

def reverse (p : PartialMap A) : PartialMap A where
  graph :=
    { carrier := {x | x.swap ∈ p.graph}
      supClosed' := fun _ hx _ hy => p.graph.sup_mem hx hy
      infClosed' := fun _ hx _ hy => p.graph.inf_mem hx hy }
  order := fun hx hy => (p.order hx hy).symm

theorem holds_reverse (p : PartialMap A) {a b : A} :
    p.reverse.Holds b a ↔ p.Holds a b := Iff.rfl

def map (i : Embedding A B) (p : PartialMap A) : PartialMap B where
  graph := p.graph.map
    { toFun := fun x => (i x.1, i x.2)
      map_sup' := fun x y => Prod.ext (i.sup_eq _ _) (i.sup_eq _ _)
      map_inf' := fun x y => Prod.ext (i.inf_eq _ _) (i.inf_eq _ _) }
  order := by
    intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := Sublattice.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Sublattice.mem_map.mp hy
    exact i.le_iff.trans ((p.order ha hb).trans i.le_iff.symm)

theorem holds_map (i : Embedding A B) {p : PartialMap A} {a b : A} (h : p.Holds a b) :
    (p.map i).Holds (i a) (i b) :=
  Sublattice.mem_map.mpr ⟨(a, b), h, rfl⟩

def betweenPairs (a₀ a₁ b₀ b₁ : A) (ha : a₀ < a₁) (hb : b₀ < b₁) :
    PartialMap A where
  graph :=
    { carrier := {(a₀,b₀), (a₁,b₁)}
      supClosed' := by
        intro x hx y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl (sup_idem _)
        · exact Or.inr (sup_eq_right.mpr ⟨ha.le, hb.le⟩)
        · exact Or.inr (sup_eq_left.mpr ⟨ha.le, hb.le⟩)
        · exact Or.inr (sup_idem _)
      infClosed' := by
        intro x hx y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl (inf_idem _)
        · exact Or.inl (inf_eq_left.mpr ⟨ha.le, hb.le⟩)
        · exact Or.inl (inf_eq_right.mpr ⟨ha.le, hb.le⟩)
        · exact Or.inr (inf_idem _) }
  order := by
    intro x y hx hy
    change x = (a₀,b₀) ∨ x = (a₁,b₁) at hx
    change y = (a₀,b₀) ∨ y = (a₁,b₁) at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true ha.le hb.le
    · exact iff_of_false ha.not_ge hb.not_ge
    · exact iff_of_true le_rfl le_rfl

theorem betweenPairs_low (a₀ a₁ b₀ b₁ : A) (ha : a₀ < a₁) (hb : b₀ < b₁) :
    (betweenPairs a₀ a₁ b₀ b₁ ha hb).Holds a₀ b₀ := Or.inl rfl

theorem betweenPairs_high (a₀ a₁ b₀ b₁ : A) (ha : a₀ < a₁) (hb : b₀ < b₁) :
    (betweenPairs a₀ a₁ b₀ b₁ ha hb).Holds a₁ b₁ := Or.inr rfl

def ofEmbeddings (i j : Embedding A B) : PartialMap B where
  graph :=
    { carrier := Set.range (fun a => (i a,j a))
      supClosed' := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨a ⊔ b, Prod.ext (i.sup_eq _ _) (j.sup_eq _ _)⟩
      infClosed' := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨a ⊓ b, Prod.ext (i.inf_eq _ _) (j.inf_eq _ _)⟩ }
  order := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact i.le_iff.trans j.le_iff.symm

end PartialMap

structure DomainExtension (A : Type) [Lattice A] (p : PartialMap A) where
  carrier : Type
  lattice : Lattice carrier
  count : Countable carrier
  embed : @Embedding A carrier _ lattice
  graph : @PartialMap carrier lattice
  extendsGraph : ∀ {a b}, p.Holds a b → graph.Holds (embed a) (embed b)
  covers : ∀ a, ∃ b, graph.Holds (embed a) b

def extendDomain {A : Type} [Lattice A] [Countable A] (p : PartialMap A) :
    DomainExtension A p := by
  let D := countableAmalgam p.second p.first
  letI := D.lattice
  let q := PartialMap.ofEmbeddings D.left D.right
  refine ⟨D.carrier, D.lattice, D.count, D.left, q, ?_, ?_⟩
  · intro a b h
    exact ⟨a, Prod.ext rfl (D.agree ⟨(a,b), h⟩).symm⟩
  · intro a
    exact ⟨D.right a, a, rfl⟩

structure BothExtension (A : Type) [Lattice A] (p : PartialMap A) extends DomainExtension A p where
  coversRange : ∀ b, ∃ a, graph.Holds a (embed b)

def extendBoth {A : Type} [Lattice A] [Countable A] (p : PartialMap A) :
    BothExtension A p := by
  let D := extendDomain p
  letI := D.lattice
  letI := D.count
  let E := extendDomain D.graph.reverse
  letI := E.lattice
  refine ⟨⟨E.carrier, E.lattice, E.count, E.embed.comp D.embed, E.graph.reverse, ?_, ?_⟩, ?_⟩
  · intro a b h
    exact E.graph.holds_reverse.mpr
      (E.extendsGraph (D.graph.holds_reverse.mpr (D.extendsGraph h)))
  · intro a
    obtain ⟨b, hb⟩ := D.covers a
    exact ⟨E.embed b, E.graph.holds_reverse.mpr
      (E.extendsGraph (D.graph.holds_reverse.mpr hb))⟩
  · intro b
    obtain ⟨a, ha⟩ := E.covers (D.embed b)
    exact ⟨a, E.graph.holds_reverse.mpr ha⟩

end OMA.Mo339700

namespace OMA.Mo339700

/- Elements keep their labels under extension. A fresh label records the stage
   at which its element is added. Tasks are keyed by the two target labels. -/
abbrev Label := ℕ × ℕ
abbrev Key := Label × Label

structure Base (n : ℕ) where
  carrier : Type
  lattice : Lattice carrier
  code : carrier → Label
  code_inj : Function.Injective code
  cap : ∀ a, (code a).1 ≤ n
  lo : carrier
  hi : carrier
  proper : @LT.lt carrier lattice.toPartialOrder.toPreorder.toLT lo hi

instance {n : ℕ} (B : Base n) : Lattice B.carrier := B.lattice

instance {n : ℕ} (B : Base n) : Countable B.carrier := B.code_inj.countable

def Base.Has {n : ℕ} (B : Base n) : Set Label := Set.range B.code

def Base.Rel {n : ℕ} (B : Base n) (x y : Label) : Prop :=
  ∃ a b : B.carrier, B.code a = x ∧ B.code b = y ∧ a ≤ b

theorem Base.rel_code {n : ℕ} (B : Base n) (a b : B.carrier) :
    B.Rel (B.code a) (B.code b) ↔ a ≤ b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    rwa [B.code_inj ha, B.code_inj hb] at h
  · exact fun h => ⟨a, b, rfl, rfl, h⟩

structure Forward {n m : ℕ} (A : Base n) (B : Base m) where
  embed : Embedding A.carrier B.carrier
  code_eq : ∀ a, B.code (embed a) = A.code a
  lo_eq : embed A.lo = B.lo
  hi_eq : embed A.hi = B.hi

namespace Forward
variable {n m j : ℕ} {A : Base n} {B : Base m} {C : Base j}

def id (A : Base n) : Forward A A :=
  ⟨Embedding.id _, fun _ => rfl, rfl, rfl⟩

def comp (f : Forward A B) (g : Forward B C) : Forward A C :=
  ⟨g.embed.comp f.embed, fun a => (g.code_eq (f.embed a)).trans (f.code_eq a),
    congrArg g.embed.toFun f.lo_eq |>.trans g.lo_eq,
    congrArg g.embed.toFun f.hi_eq |>.trans g.hi_eq⟩

theorem has (f : Forward A B) : A.Has ⊆ B.Has := by
  rintro _ ⟨a, rfl⟩
  exact ⟨f.embed a, f.code_eq a⟩

theorem rel (f : Forward A B) {x y : Label} (h : A.Rel x y) : B.Rel x y := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  exact ⟨f.embed a, f.embed b, f.code_eq a, f.code_eq b, f.embed.mono hab⟩

theorem codes_lo (f : Forward A B) : B.code B.lo = A.code A.lo :=
  f.lo_eq ▸ f.code_eq A.lo

theorem codes_hi (f : Forward A B) : B.code B.hi = A.code A.hi :=
  f.hi_eq ▸ f.code_eq A.hi

end Forward

noncomputable def newCode {n : ℕ} (A : Base n) {B : Type} [Lattice B] [Countable B]
    (i : Embedding A.carrier B) (b : B) : Label := by
  classical
  letI := Encodable.ofCountable B
  exact if h : b ∈ Set.range i then A.code (Classical.choose h)
    else (n + 1, Encodable.encode b)

theorem newCode_old {n : ℕ} (A : Base n) {B : Type} [Lattice B] [Countable B]
    (i : Embedding A.carrier B) (a : A.carrier) :
    newCode A i (i a) = A.code a := by
  classical
  unfold newCode
  have h : i a ∈ Set.range i := ⟨a, rfl⟩
  rw [dif_pos h]
  exact congrArg A.code (i.inj (Classical.choose_spec h))

theorem newCode_inj {n : ℕ} (A : Base n) {B : Type} [Lattice B] [Countable B]
    (i : Embedding A.carrier B) : Function.Injective (newCode A i) := by
  classical
  letI := Encodable.ofCountable B
  intro x y h
  unfold newCode at h
  split at h <;> split at h
  · rename_i hx hy
    exact (Classical.choose_spec hx).symm.trans
      ((congrArg i.toFun (A.code_inj h)).trans (Classical.choose_spec hy))
  · have := A.cap (Classical.choose ‹x ∈ Set.range i›)
    have h' := congrArg Prod.fst h
    simp only at h'
    omega
  · have := A.cap (Classical.choose ‹y ∈ Set.range i›)
    have h' := congrArg Prod.fst h
    simp only at h'
    omega
  · exact Encodable.encode_injective (congrArg Prod.snd h)

theorem newCode_cap {n : ℕ} (A : Base n) {B : Type} [Lattice B] [Countable B]
    (i : Embedding A.carrier B) (b : B) : (newCode A i b).1 ≤ n + 1 := by
  classical
  unfold newCode
  split
  · exact (A.cap _).trans (Nat.le_succ _)
  · exact le_rfl

noncomputable def nextBase {n : ℕ} (A : Base n) {B : Type} [Lattice B] [Countable B]
    (i : Embedding A.carrier B) : Base (n+1) :=
  ⟨B, inferInstance, newCode A i, newCode_inj A i, newCode_cap A i,
    i A.lo, i A.hi, i.lt_iff.mpr A.proper⟩

noncomputable def nextForward {n : ℕ} (A : Base n) {B : Type} [Lattice B] [Countable B]
    (i : Embedding A.carrier B) : Forward A (nextBase A i) :=
  ⟨i, newCode_old A i, rfl, rfl⟩

structure Task {n : ℕ} (A : Base n) (k : Key) where
  graph : PartialMap A.carrier
  a : A.carrier
  b : A.carrier
  code_a : A.code a = k.1
  code_b : A.code b = k.2
  holds_a : graph.Holds A.lo a
  holds_b : graph.Holds A.hi b

def Task.move {n m : ℕ} {A : Base n} {B : Base m} (i : Forward A B)
    {k : Key} (t : Task A k) (p : PartialMap B.carrier)
    (h : ∀ {a b}, t.graph.Holds a b → p.Holds (i.embed a) (i.embed b)) : Task B k where
  graph := p
  a := i.embed t.a
  b := i.embed t.b
  code_a := (i.code_eq _).trans t.code_a
  code_b := (i.code_eq _).trans t.code_b
  holds_a := i.lo_eq ▸ h t.holds_a
  holds_b := i.hi_eq ▸ h t.holds_b

def Task.push {n m : ℕ} {A : Base n} {B : Base m} (i : Forward A B)
    {k : Key} (t : Task A k) : Task B k :=
  t.move i (t.graph.map i.embed) (PartialMap.holds_map i.embed)

structure Model (n : ℕ) where
  base : Base n
  tasks : (k : Key) → Option (Task base k)

def Model.Linked {n : ℕ} (M : Model n) (k : Key) (x y : Label) : Prop :=
  ∃ t : Task M.base k, M.tasks k = some t ∧
    ∃ a b, M.base.code a = x ∧ M.base.code b = y ∧ t.graph.Holds a b

theorem Model.linked_has {n : ℕ} (M : Model n) {k : Key} {x y : Label}
    (h : M.Linked k x y) : x ∈ M.base.Has ∧ y ∈ M.base.Has := by
  obtain ⟨_, _, a, b, ha, hb, _⟩ := h
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem Model.linked_order {n : ℕ} (M : Model n) {k : Key} {x y x' y' : Label}
    (h : M.Linked k x y) (h' : M.Linked k x' y') :
    M.base.Rel x x' ↔ M.base.Rel y y' := by
  obtain ⟨p, hp, a, b, rfl, rfl, hab⟩ := h
  obtain ⟨q, hq, a', b', rfl, rfl, hab'⟩ := h'
  have he : p = q := Option.some.inj (hp.symm.trans hq)
  subst q
  rw [M.base.rel_code, M.base.rel_code]
  exact p.graph.order hab hab'

def Model.startTask {n : ℕ} (M : Model n) (k : Key)
    (a b : M.base.carrier) (ha : M.base.code a = k.1) (hb : M.base.code b = k.2)
    (hab : a < b) : Task M.base k :=
  (M.tasks k).getD
    ⟨PartialMap.betweenPairs M.base.lo M.base.hi a b M.base.proper hab, a, b, ha, hb,
      PartialMap.betweenPairs_low _ _ _ _ _ _, PartialMap.betweenPairs_high _ _ _ _ _ _⟩

structure Step {n : ℕ} (M : Model n) (k : Key) where
  next : Model (n + 1)
  forward : Forward M.base next.base
  persist : ∀ {j x y}, M.Linked j x y → next.Linked j x y
  doTask : ∀ a b : M.base.carrier, M.base.code a = k.1 → M.base.code b = k.2 → a < b →
    next.Linked k (M.base.code M.base.lo) k.1 ∧
    next.Linked k (M.base.code M.base.hi) k.2 ∧
    (∀ x : M.base.carrier, ∃ y, next.Linked k (M.base.code x) y) ∧
    (∀ y : M.base.carrier, ∃ x, next.Linked k x (M.base.code y))

noncomputable def Model.makeStep {n : ℕ} (M : Model n) (k : Key) : Step M k := by
  classical
  by_cases active : ∃ a b : M.base.carrier,
      M.base.code a = k.1 ∧ M.base.code b = k.2 ∧ a < b
  · let a := Classical.choose active
    let b := Classical.choose (Classical.choose_spec active)
    have h : M.base.code a = k.1 ∧ M.base.code b = k.2 ∧ a < b :=
      Classical.choose_spec (Classical.choose_spec active)
    let t := M.startTask k a b h.1 h.2.1 h.2.2
    let E := extendBoth t.graph
    letI := E.lattice
    letI := E.count
    let B := nextBase M.base E.embed
    let i : Forward M.base B := nextForward M.base E.embed
    let u : Task B k := t.move i E.graph E.extendsGraph
    let defaults := fun j => (M.tasks j).map (Task.push i)
    let N : Model (n + 1) := ⟨B, Function.update defaults k (some u)⟩
    have hu : N.tasks k = some u := by
      change Function.update defaults k (some u) k = some u
      exact Function.update_self k (some u) defaults
    refine ⟨N, i, ?_, ?_⟩
    · intro j x y hp
      obtain ⟨p, hp, c, d, hc, hd, hcd⟩ := hp
      by_cases hj : j = k
      · subst j
        have ht : t = p := by simp [t, Model.startTask, hp]
        refine ⟨u, hu, i.embed c, i.embed d, (i.code_eq _).trans hc,
          (i.code_eq _).trans hd, ?_⟩
        change E.graph.Holds (E.embed c) (E.embed d)
        exact E.extendsGraph (ht.symm ▸ hcd)
      · refine ⟨p.push i, ?_, i.embed c, i.embed d, (i.code_eq _).trans hc,
          (i.code_eq _).trans hd, PartialMap.holds_map i.embed hcd⟩
        change Function.update defaults k (some u) j = some (p.push i)
        rw [Function.update_of_ne hj]
        simp [defaults, hp]
    · intro _ _ _ _ _
      refine ⟨⟨u, hu, B.lo, u.a, i.codes_lo, u.code_a, u.holds_a⟩,
        ⟨u, hu, B.hi, u.b, i.codes_hi, u.code_b, u.holds_b⟩, ?_, ?_⟩
      · intro x
        obtain ⟨y, hy⟩ := E.covers x
        exact ⟨B.code y, u, hu, i.embed x, y, i.code_eq x, rfl, hy⟩
      · intro y
        obtain ⟨x, hx⟩ := E.coversRange y
        exact ⟨B.code x, u, hu, x, i.embed y, rfl, i.code_eq y, hx⟩
  · let B := nextBase M.base (Embedding.id _)
    let i : Forward M.base B := nextForward M.base (Embedding.id _)
    let N : Model (n + 1) := ⟨B, fun j => (M.tasks j).map (Task.push i)⟩
    refine ⟨N, i, ?_, ?_⟩
    · intro j x y hp
      obtain ⟨p, hp, c, d, hc, hd, hcd⟩ := hp
      refine ⟨p.push i, ?_, i.embed c, i.embed d, (i.code_eq _).trans hc,
        (i.code_eq _).trans hd, PartialMap.holds_map i.embed hcd⟩
      change (M.tasks j).map (Task.push i) = some (p.push i)
      rw [hp]
      rfl
    · exact fun a b ha hb hab => False.elim (active ⟨a, b, ha, hb, hab⟩)

end OMA.Mo339700

namespace OMA.Mo339700

/- Every pair of labels occurs arbitrarily late, after any given finite set of
   elements has appeared. The union of the graphs is therefore a total bijection. -/
def schedule (n : ℕ) : Key :=
  let c := Nat.unpair (Nat.unpair n).1
  (Nat.unpair c.1, Nat.unpair c.2)

theorem schedule_frequent (k : Key) (m : ℕ) : ∃ n, m ≤ n ∧ schedule n = k := by
  rcases k with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  refine ⟨Nat.pair (Nat.pair (Nat.pair a b) (Nat.pair c d)) m,
    Nat.right_le_pair _ _, ?_⟩
  simp [schedule, Nat.unpair_pair]

noncomputable def stages (M : Model 0) : (n : ℕ) → Model n
  | 0 => M
  | n + 1 => ((stages M n).makeStep (schedule n)).next

structure Tower where
  stage : (n : ℕ) → Model n
  forwardStep : ∀ n, Forward (stage n).base (stage (n + 1)).base
  persistStep : ∀ n {k x y}, (stage n).Linked k x y → (stage (n + 1)).Linked k x y
  perform : ∀ n (k : Key), schedule n = k →
    ∀ a b : (stage n).base.carrier,
      (stage n).base.code a = k.1 → (stage n).base.code b = k.2 → a < b →
      (stage (n + 1)).Linked k ((stage n).base.code (stage n).base.lo) k.1 ∧
      (stage (n + 1)).Linked k ((stage n).base.code (stage n).base.hi) k.2 ∧
      (∀ x : (stage n).base.carrier, ∃ y,
        (stage (n + 1)).Linked k ((stage n).base.code x) y) ∧
      (∀ y : (stage n).base.carrier, ∃ x,
        (stage (n + 1)).Linked k x ((stage n).base.code y))

noncomputable def makeTower (M : Model 0) : Tower where
  stage := stages M
  forwardStep n := ((stages M n).makeStep (schedule n)).forward
  persistStep n := ((stages M n).makeStep (schedule n)).persist
  perform := by
    intro n k hk
    subst k
    exact ((stages M n).makeStep (schedule n)).doTask

namespace Tower

variable (T : Tower)

theorem forward {m n : ℕ} (h : m ≤ n) : Nonempty (Forward (T.stage m).base (T.stage n).base) := by
  induction h with
  | refl => exact ⟨Forward.id _⟩
  | step _ ih =>
    obtain ⟨i⟩ := ih
    exact ⟨i.comp (T.forwardStep _)⟩

theorem persist {m n : ℕ} (h : m ≤ n) {k x y} :
    (T.stage m).Linked k x y → (T.stage n).Linked k x y := by
  intro p
  induction h with
  | refl => exact p
  | step _ ih => exact T.persistStep _ ih

theorem has_mono : Monotone (fun n => (T.stage n).base.Has) := by
  intro m n h
  obtain ⟨i⟩ := T.forward h
  exact i.has

def Limit : Type := { x : Label // ∃ n, x ∈ (T.stage n).base.Has }

instance : Countable T.Limit :=
  Function.Injective.countable (f := fun x : T.Limit => x.val) Subtype.val_injective

def atStage (n : ℕ) (a : (T.stage n).base.carrier) : T.Limit :=
  ⟨(T.stage n).base.code a, n, a, rfl⟩

theorem atStage_forward {m n : ℕ} (i : Forward (T.stage m).base (T.stage n).base)
    (a : (T.stage m).base.carrier) :
    T.atStage n (i.embed a) = T.atStage m a :=
  Subtype.ext (i.code_eq a)

theorem realize (x : T.Limit) : ∃ n a, T.atStage n a = x := by
  obtain ⟨n, a, ha⟩ := x.property
  exact ⟨n, a, Subtype.ext ha⟩

theorem realizeThree (x y z : T.Limit) :
    ∃ n a b c, T.atStage n a = x ∧ T.atStage n b = y ∧ T.atStage n c = z := by
  obtain ⟨i, hi⟩ := x.property
  obtain ⟨j, hj⟩ := y.property
  obtain ⟨k, hk⟩ := z.property
  let n := max i (max j k)
  obtain ⟨a, ha⟩ := T.has_mono (show i ≤ n by omega) hi
  obtain ⟨b, hb⟩ := T.has_mono (show j ≤ n by omega) hj
  obtain ⟨c, hc⟩ := T.has_mono (show k ≤ n by omega) hk
  exact ⟨n, a, b, c, Subtype.ext ha, Subtype.ext hb, Subtype.ext hc⟩

def LimitRel (x y : T.Limit) : Prop :=
  ∃ n, (T.stage n).base.Rel x.val y.val

theorem rel_atStage (n : ℕ) (a b : (T.stage n).base.carrier) :
    T.LimitRel (T.atStage n a) (T.atStage n b) ↔ a ≤ b := by
  constructor
  · rintro ⟨m, hm⟩
    let j := max n m
    obtain ⟨i⟩ := T.forward (show n ≤ j from le_max_left _ _)
    obtain ⟨k⟩ := T.forward (show m ≤ j from le_max_right _ _)
    have h := k.rel hm
    change (T.stage j).base.Rel ((T.stage n).base.code a) ((T.stage n).base.code b) at h
    rw [← i.code_eq a, ← i.code_eq b, Base.rel_code, i.embed.le_iff] at h
    exact h
  · exact fun h => ⟨n, ((T.stage n).base.rel_code a b).mpr h⟩

instance limitOrder : PartialOrder T.Limit where
  le := T.LimitRel
  lt x y := T.LimitRel x y ∧ ¬ T.LimitRel y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by
    obtain ⟨n, a, rfl⟩ := T.realize x
    exact (T.rel_atStage n a a).mpr le_rfl
  le_trans x y z h h' := by
    obtain ⟨n, a, b, c, rfl, rfl, rfl⟩ := T.realizeThree x y z
    exact (T.rel_atStage n a c).mpr
      (((T.rel_atStage n a b).mp h).trans ((T.rel_atStage n b c).mp h'))
  le_antisymm x y h h' := by
    obtain ⟨n, a, b, _, rfl, rfl, _⟩ := T.realizeThree x y x
    exact congrArg (T.atStage n)
      (le_antisymm ((T.rel_atStage n a b).mp h) ((T.rel_atStage n b a).mp h'))

theorem atStage_le (n : ℕ) (a b : (T.stage n).base.carrier) :
    T.atStage n a ≤ T.atStage n b ↔ a ≤ b :=
  T.rel_atStage n a b

theorem atStage_sup (n : ℕ) (a b : (T.stage n).base.carrier) :
    IsLUB {T.atStage n a, T.atStage n b} (T.atStage n (a ⊔ b)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (T.atStage_le _ _ _).mpr le_sup_left
    · exact (T.atStage_le _ _ _).mpr le_sup_right
  · intro z hz
    have ha : T.atStage n a ≤ z := hz (by simp)
    have hb : T.atStage n b ≤ z := hz (by simp)
    obtain ⟨m, c, rfl⟩ := T.realize z
    let j := max n m
    obtain ⟨i⟩ := T.forward (show n ≤ j from le_max_left _ _)
    obtain ⟨k⟩ := T.forward (show m ≤ j from le_max_right _ _)
    rw [← T.atStage_forward i a, ← T.atStage_forward k c, T.atStage_le] at ha
    rw [← T.atStage_forward i b, ← T.atStage_forward k c, T.atStage_le] at hb
    change T.atStage n (a ⊔ b) ≤ T.atStage m c
    rw [← T.atStage_forward i (a ⊔ b), ← T.atStage_forward k c, T.atStage_le, i.embed.sup_eq]
    exact sup_le ha hb

theorem atStage_inf (n : ℕ) (a b : (T.stage n).base.carrier) :
    IsGLB {T.atStage n a, T.atStage n b} (T.atStage n (a ⊓ b)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (T.atStage_le _ _ _).mpr inf_le_left
    · exact (T.atStage_le _ _ _).mpr inf_le_right
  · intro z hz
    have ha : z ≤ T.atStage n a := hz (by simp)
    have hb : z ≤ T.atStage n b := hz (by simp)
    obtain ⟨m, c, rfl⟩ := T.realize z
    let j := max n m
    obtain ⟨i⟩ := T.forward (show n ≤ j from le_max_left _ _)
    obtain ⟨k⟩ := T.forward (show m ≤ j from le_max_right _ _)
    rw [← T.atStage_forward i a, ← T.atStage_forward k c, T.atStage_le] at ha
    rw [← T.atStage_forward i b, ← T.atStage_forward k c, T.atStage_le] at hb
    change T.atStage m c ≤ T.atStage n (a ⊓ b)
    rw [← T.atStage_forward i (a ⊓ b), ← T.atStage_forward k c, T.atStage_le, i.embed.inf_eq]
    exact le_inf ha hb

theorem limit_has_sup (x y : T.Limit) : ∃ z, IsLUB {x,y} z := by
  obtain ⟨n, a, b, _, rfl, rfl, _⟩ := T.realizeThree x y x
  exact ⟨_, T.atStage_sup n a b⟩

theorem limit_has_inf (x y : T.Limit) : ∃ z, IsGLB {x,y} z := by
  obtain ⟨n, a, b, _, rfl, rfl, _⟩ := T.realizeThree x y x
  exact ⟨_, T.atStage_inf n a b⟩

noncomputable instance limitLattice : Lattice T.Limit :=
  Lattice.ofIsLUBofIsGLB
    (fun x y => Classical.choose (T.limit_has_sup x y))
    (fun x y => Classical.choose (T.limit_has_inf x y))
    (fun x y => Classical.choose_spec (T.limit_has_sup x y))
    (fun x y => Classical.choose_spec (T.limit_has_inf x y))

def stageEmbedding (n : ℕ) : Embedding (T.stage n).base.carrier T.Limit where
  toFun := T.atStage n
  inj' := fun _ _ h => (T.stage n).base.code_inj (congrArg Subtype.val h)
  map_rel_iff' := T.atStage_le n _ _
  sup_eq a b := (T.atStage_sup n a b).unique isLUB_pair
  inf_eq a b := (T.atStage_inf n a b).unique isGLB_pair

def lo : T.Limit := T.atStage 0 (T.stage 0).base.lo
def hi : T.Limit := T.atStage 0 (T.stage 0).base.hi

theorem lo_lt_hi : T.lo < T.hi :=
  (T.stageEmbedding 0).lt_iff.mpr (T.stage 0).base.proper

def Links (k : Key) (x y : T.Limit) : Prop :=
  ∃ n, (T.stage n).Linked k x.val y.val

theorem links_order {k : Key} {x y x' y' : T.Limit}
    (h : T.Links k x y) (h' : T.Links k x' y') : x ≤ x' ↔ y ≤ y' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  let j := max m n
  have hx := T.persist (show m ≤ j from le_max_left _ _) hm
  have hx' := T.persist (show n ≤ j from le_max_right _ _) hn
  have he := (T.stage j).linked_order hx hx'
  obtain ⟨_, _, a, b, ha, hb, _⟩ := hx
  obtain ⟨_, _, a', b', ha', hb', _⟩ := hx'
  have ea : T.atStage j a = x := Subtype.ext ha
  have eb : T.atStage j b = y := Subtype.ext hb
  have ea' : T.atStage j a' = x' := Subtype.ext ha'
  have eb' : T.atStage j b' = y' := Subtype.ext hb'
  rw [← ha, ← ha', ← hb, ← hb', Base.rel_code, Base.rel_code] at he
  rw [← ea, ← ea', ← eb, ← eb', T.atStage_le, T.atStage_le]
  exact he

theorem links_functional {k : Key} {x y y' : T.Limit}
    (h : T.Links k x y) (h' : T.Links k x y') : y = y' :=
  le_antisymm ((T.links_order h h').mp le_rfl) ((T.links_order h' h).mp le_rfl)

theorem enough_links (a b : T.Limit) (hab : a < b) (x : T.Limit) :
    T.Links (a.val,b.val) T.lo a ∧ T.Links (a.val,b.val) T.hi b ∧
    (∃ y, T.Links (a.val,b.val) x y) ∧ (∃ y, T.Links (a.val,b.val) y x) := by
  obtain ⟨j, u, v, w, hu, hv, hw⟩ := T.realizeThree a b x
  obtain ⟨n, hn, hs⟩ := schedule_frequent (a.val,b.val) j
  obtain ⟨i⟩ := T.forward hn
  have h₁ := (T.atStage_forward i u).trans hu
  have h₂ := (T.atStage_forward i v).trans hv
  have h₃ := (T.atStage_forward i w).trans hw
  have hlt : i.embed u < i.embed v := by
    apply (T.stageEmbedding n).lt_iff.mp
    change T.atStage n (i.embed u) < T.atStage n (i.embed v)
    rwa [h₁, h₂]
  obtain ⟨p, q, dom, ran⟩ := T.perform n _ hs (i.embed u) (i.embed v)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂) hlt
  obtain ⟨f⟩ := T.forward (show 0 ≤ n from Nat.zero_le _)
  refine ⟨⟨n + 1, ?_⟩, ⟨n + 1, ?_⟩, ?_, ?_⟩
  · change (T.stage (n + 1)).Linked (a.val,b.val)
      ((T.stage 0).base.code (T.stage 0).base.lo) a.val
    exact f.codes_lo ▸ p
  · change (T.stage (n + 1)).Linked (a.val,b.val)
      ((T.stage 0).base.code (T.stage 0).base.hi) b.val
    exact f.codes_hi ▸ q
  · obtain ⟨y, hy⟩ := dom (i.embed w)
    have he : (T.stage n).base.code (i.embed w) = x.val := congrArg Subtype.val h₃
    rw [he] at hy
    exact ⟨⟨y, n + 1, ((T.stage (n + 1)).linked_has hy).2⟩, n + 1, hy⟩
  · obtain ⟨y, hy⟩ := ran (i.embed w)
    have he : (T.stage n).base.code (i.embed w) = x.val := congrArg Subtype.val h₃
    rw [he] at hy
    exact ⟨⟨y, n + 1, ((T.stage (n + 1)).linked_has hy).1⟩, n + 1, hy⟩

theorem pair_iso (a b : T.Limit) (hab : a < b) :
    ∃ e : T.Limit ≃o T.Limit, e T.lo = a ∧ e T.hi = b := by
  classical
  let k : Key := (a.val,b.val)
  have hdom (x : T.Limit) : ∃ y, T.Links k x y := (T.enough_links a b hab x).2.2.1
  let f := fun x => Classical.choose (hdom x)
  have hf (x : T.Limit) : T.Links k x (f x) := Classical.choose_spec (hdom x)
  have ho (x y : T.Limit) : f x ≤ f y ↔ x ≤ y := (T.links_order (hf x) (hf y)).symm
  have hb : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y h
      exact le_antisymm ((ho x y).mp (le_of_eq h)) ((ho y x).mp (le_of_eq h.symm))
    · intro y
      obtain ⟨x, hx⟩ := (T.enough_links a b hab y).2.2.2
      exact ⟨x, T.links_functional (hf x) hx⟩
  let e : T.Limit ≃o T.Limit :=
    { toEquiv := Equiv.ofBijective f hb
      map_rel_iff' := ho _ _ }
  exact ⟨e, T.links_functional (hf _) (T.enough_links a b hab T.lo).1,
    T.links_functional (hf _) (T.enough_links a b hab T.lo).2.1⟩

end Tower

end OMA.Mo339700

namespace OMA.Mo339700

/- The fixed lattice terms move a coordinate line by one step. Containment in
   the sixth subspace tests whether that coordinate belongs to the chosen set. -/
structure Pattern (L : Type) where
  x : L
  y : L
  diagonal : L
  shiftGraph : L
  start : L
  filter : L

def Pattern.map {L K : Type} (f : L → K) (p : Pattern L) : Pattern K :=
  ⟨f p.x, f p.y, f p.diagonal, f p.shiftGraph, f p.start, f p.filter⟩

def Pattern.address {L : Type} [Lattice L] (p : Pattern L) : ℕ → L
  | 0 => p.start
  | n + 1 =>
    let v := p.address n
    let w := (((v ⊔ p.y) ⊓ p.shiftGraph) ⊔ p.x) ⊓ p.y
    (((w ⊔ p.x) ⊓ p.diagonal) ⊔ p.y) ⊓ p.x

def Pattern.bits {L : Type} [Lattice L] (p : Pattern L) : Set ℕ :=
  {n | p.address n ≤ p.filter}

abbrev V := ℕ → ℤ
abbrev Spaces := Submodule ℤ (V × V)

def shift : V →ₗ[ℤ] V where
  toFun v
    | 0 => 0
    | n + 1 => v n
  map_add' u v := by
    ext n
    cases n <;> simp
  map_smul' r v := by
    ext n
    cases n <;> simp

def basisPoint (n : ℕ) : V := Pi.single n 1

theorem shift_basisPoint (n : ℕ) : shift (basisPoint n) = basisPoint (n + 1) := by
  ext k
  cases k with
  | zero => simp [shift, basisPoint, Pi.single_eq_of_ne ((show 0 ≠ n + 1 by omega))]
  | succ k =>
    change basisPoint n k = basisPoint (n + 1) (k + 1)
    by_cases h : k = n
    · subst k
      simp [basisPoint]
    · simp only [basisPoint, Pi.single_eq_of_ne h,
        Pi.single_eq_of_ne (show k + 1 ≠ n + 1 by omega)]

def line (n : ℕ) : Submodule ℤ V := Submodule.span ℤ {basisPoint n}

theorem shift_line (n : ℕ) : (line n).map shift = line (n + 1) := by
  rw [line, Submodule.map_span, Set.image_singleton, shift_basisPoint]
  rfl

def supportSpace (s : Set ℕ) : Submodule ℤ V where
  carrier := { v | ∀ i, i ∉ s → v i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro r a ha i hi
    change r • a i = 0
    rw [ha i hi, smul_zero]

theorem line_le_supportSpace (n : ℕ) (s : Set ℕ) : line n ≤ supportSpace s ↔ n ∈ s := by
  rw [line, Submodule.span_le, Set.singleton_subset_iff]
  constructor
  · intro h
    by_contra hn
    have hh := h n hn
    simp [basisPoint] at hh
  · intro hn i hi
    apply Pi.single_eq_of_ne
    intro h
    exact hi (h ▸ hn)

def onLeft (P : Submodule ℤ V) : Spaces := P.prod ⊥
def onRight (P : Submodule ℤ V) : Spaces := (⊥ : Submodule ℤ V).prod P
def xAxis : Spaces := onLeft ⊤
def yAxis : Spaces := onRight ⊤

theorem mem_onLeft {P : Submodule ℤ V} {w : V × V} :
    w ∈ onLeft P ↔ w.1 ∈ P ∧ w.2 = 0 :=
  Submodule.mem_prod.trans (and_congr_right fun _ => Submodule.mem_bot ℤ)

theorem mem_onRight {P : Submodule ℤ V} {w : V × V} :
    w ∈ onRight P ↔ w.1 = 0 ∧ w.2 ∈ P :=
  Submodule.mem_prod.trans (and_congr_left fun _ => Submodule.mem_bot ℤ)

theorem onLeft_le {P Q : Submodule ℤ V} : onLeft P ≤ onLeft Q ↔ P ≤ Q := by
  constructor
  · intro h w hw
    exact (mem_onLeft.mp (h (mem_onLeft.mpr ⟨hw, rfl⟩ : (w, 0) ∈ onLeft P))).1
  · intro h w hw
    exact mem_onLeft.mpr ⟨h (mem_onLeft.mp hw).1, (mem_onLeft.mp hw).2⟩

theorem left_add_y (P : Submodule ℤ V) {w : V × V} :
    w ∈ onLeft P ⊔ yAxis ↔ w.1 ∈ P := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    have h := (mem_onRight.mp hq).1
    change p.1 + q.1 ∈ P
    rw [h, add_zero]
    exact (mem_onLeft.mp hp).1
  · intro h
    exact ⟨(w.1, 0), mem_onLeft.mpr ⟨h, rfl⟩,
      (0, w.2), mem_onRight.mpr ⟨rfl, Submodule.mem_top⟩, by simp⟩

theorem right_add_x (P : Submodule ℤ V) {w : V × V} :
    w ∈ onRight P ⊔ xAxis ↔ w.2 ∈ P := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    have h := (mem_onLeft.mp hq).2
    change p.2 + q.2 ∈ P
    rw [h, add_zero]
    exact (mem_onRight.mp hp).2
  · intro h
    exact ⟨(0, w.2), mem_onRight.mpr ⟨rfl, h⟩,
      (w.1, 0), mem_onLeft.mpr ⟨Submodule.mem_top, rfl⟩, by simp⟩

theorem transfer_right (P : Submodule ℤ V) (f : V →ₗ[ℤ] V) :
    (((onLeft P ⊔ yAxis) ⊓ f.graph) ⊔ xAxis) ⊓ yAxis = onRight (P.map f) := by
  ext w
  rw [Submodule.mem_inf, Submodule.mem_sup]
  change ((∃ p ∈ (onLeft P ⊔ yAxis) ⊓ f.graph, ∃ q ∈ xAxis, p + q = w) ∧
      w ∈ yAxis) ↔ w ∈ onRight (P.map f)
  constructor
  · rintro ⟨⟨p, hp, q, hq, rfl⟩, hw⟩
    refine mem_onRight.mpr ⟨(mem_onRight.mp hw).1, ?_⟩
    refine Submodule.mem_map.mpr ⟨p.1, (left_add_y P).mp hp.1, ?_⟩
    change f p.1 = p.2 + q.2
    rw [(mem_onLeft.mp hq).2, add_zero]
    exact ((f.mem_graph_iff p).mp hp.2).symm
  · intro hw
    obtain ⟨hw₁, hw₂⟩ := mem_onRight.mp hw
    obtain ⟨v, hv, hfv⟩ := Submodule.mem_map.mp hw₂
    refine ⟨⟨(v, f v), ⟨(left_add_y P).mpr hv, (f.mem_graph_iff _).mpr rfl⟩,
      (-v, 0), mem_onLeft.mpr ⟨Submodule.mem_top, rfl⟩, ?_⟩,
      mem_onRight.mpr ⟨hw₁, Submodule.mem_top⟩⟩
    exact Prod.ext (by simp [hw₁]) (by simpa using hfv)

theorem transfer_left (P : Submodule ℤ V) :
    (((onRight P ⊔ xAxis) ⊓ (LinearMap.id : V →ₗ[ℤ] V).graph) ⊔ yAxis) ⊓ xAxis =
      onLeft P := by
  ext w
  rw [Submodule.mem_inf, Submodule.mem_sup]
  change ((∃ p ∈ (onRight P ⊔ xAxis) ⊓ (LinearMap.id : V →ₗ[ℤ] V).graph,
      ∃ q ∈ yAxis, p + q = w) ∧ w ∈ xAxis) ↔ w ∈ onLeft P
  constructor
  · rintro ⟨⟨p, hp, q, hq, rfl⟩, hw⟩
    refine mem_onLeft.mpr ⟨?_, (mem_onLeft.mp hw).2⟩
    have h : p.2 = p.1 := (LinearMap.mem_graph_iff _ p).mp hp.2
    change p.1 + q.1 ∈ P
    rw [(mem_onRight.mp hq).1, add_zero, ← h]
    exact (right_add_x P).mp hp.1
  · intro hw
    obtain ⟨hw₁, hw₂⟩ := mem_onLeft.mp hw
    refine ⟨⟨(w.1, w.1), ⟨(right_add_x P).mpr hw₁, (LinearMap.mem_graph_iff _ _).mpr rfl⟩,
      (0, -w.1), mem_onRight.mpr ⟨rfl, Submodule.mem_top⟩, ?_⟩,
      mem_onLeft.mpr ⟨Submodule.mem_top, hw₂⟩⟩
    exact Prod.ext (by simp) (by simp [hw₂])

def seedPattern (s : Set ℕ) : Pattern Spaces :=
  ⟨xAxis, yAxis, (LinearMap.id : V →ₗ[ℤ] V).graph,
    shift.graph, onLeft (line 0), onLeft (supportSpace s)⟩

theorem seed_address (s : Set ℕ) (n : ℕ) : (seedPattern s).address n = onLeft (line n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((((seedPattern s).address n ⊔ yAxis) ⊓ shift.graph ⊔ xAxis) ⊓
      yAxis ⊔ xAxis) ⊓ (LinearMap.id : V →ₗ[ℤ] V).graph ⊔ yAxis) ⊓ xAxis =
      onLeft (line (n + 1))
    rw [ih, transfer_right, transfer_left, shift_line]

theorem seed_bits (s : Set ℕ) : (seedPattern s).bits = s := by
  ext n
  change (seedPattern s).address n ≤ onLeft (supportSpace s) ↔ n ∈ s
  rw [seed_address, onLeft_le, line_le_supportSpace]

end OMA.Mo339700

namespace OMA.Mo339700

open OMA.S_mo_339700

def intervalCongr {A B : Type} [Lattice A] [Lattice B] (e : A ≃o B) (a b : A) :
    Set.Icc a b ≃o Set.Icc (e a) (e b) where
  toFun x := ⟨e x.val, e.monotone x.property.1, e.monotone x.property.2⟩
  invFun x := ⟨e.symm x.val, by
    refine ⟨?_, ?_⟩
    · simpa using e.symm.monotone x.property.1
    · simpa using e.symm.monotone x.property.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_rel_iff' := e.map_rel_iff

def nestedInterval {A : Type} [Lattice A] {lo hi : A} (a b : Set.Icc lo hi) :
    Set.Icc a.val b.val ≃o Set.Icc a b where
  toFun x := ⟨⟨x.val, a.property.1.trans x.property.1, x.property.2.trans b.property.2⟩,
    x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem Tower.intervalFractal (T : Tower) : IntervalIsomorphic (Set.Icc T.lo T.hi) := by
  intro a b hab
  have h : a.val < b.val := hab
  obtain ⟨e, ha, hb⟩ := T.pair_iso a.val b.val h
  have he := intervalCongr e T.lo T.hi
  rw [ha, hb] at he
  exact ⟨he.trans (nestedInterval a b)⟩

theorem fractal_of_iso {A B : Type} [Lattice A] [Lattice B]
    (e : A ≃o B) (h : IntervalIsomorphic B) : IntervalIsomorphic A := by
  intro a b hab
  obtain ⟨f⟩ := h (e a) (e b) (e.strictMono hab)
  exact ⟨e.trans (f.trans (intervalCongr e a b).symm)⟩

noncomputable def initialModel {A : Type} [Lattice A] [Countable A] (lo hi : A)
    (h : lo < hi) : Model 0 := by
  letI := Encodable.ofCountable A
  refine ⟨⟨A, inferInstance, fun a => (0, Encodable.encode a), ?_, fun _ => le_rfl, lo, hi, h⟩,
    fun _ => none⟩
  intro a b e
  exact Encodable.encode_injective (congrArg Prod.snd e)

def Embedding.intoInterval {A B : Type} [Lattice A] [Lattice B] (e : Embedding A B) (lo hi : B)
    (hl : ∀ a, lo ≤ e a) (hh : ∀ a, e a ≤ hi) : Embedding A (Set.Icc lo hi) where
  toFun a := ⟨e a, hl a, hh a⟩
  inj' _ _ h := e.inj (congrArg Subtype.val h)
  map_rel_iff' := e.le_iff
  sup_eq a b := Subtype.ext (e.sup_eq a b)
  inf_eq a b := Subtype.ext (e.inf_eq a b)

theorem Pattern.address_map {A B : Type} [Lattice A] [Lattice B]
    (e : Embedding A B) (p : Pattern A) (n : ℕ) :
    (p.map e).address n = e (p.address n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pattern.address, ih]
    simp only [Pattern.map, e.sup_eq, e.inf_eq]

theorem Pattern.bits_map {A B : Type} [Lattice A] [Lattice B]
    (e : Embedding A B) (p : Pattern A) : (p.map e).bits = p.bits := by
  ext n
  change (p.map e).address n ≤ e p.filter ↔ p.address n ≤ p.filter
  rw [Pattern.address_map, e.le_iff]

theorem seed_addresses_injective (s : Set ℕ) : Function.Injective (seedPattern s).address := by
  intro n m h
  rw [seed_address, seed_address] at h
  have h₀ : onLeft (line n) ≤ onLeft (supportSpace {n}) :=
    onLeft_le.mpr ((line_le_supportSpace n {n}).mpr (by simp))
  rw [h] at h₀
  have hm := (line_le_supportSpace m {n}).mp (onLeft_le.mp h₀)
  exact (Set.mem_singleton_iff.mp hm).symm

instance patternCountable {A : Type} [Countable A] : Countable (Pattern A) :=
  Function.Injective.countable (f := fun p : Pattern A =>
    (p.x,p.y,p.diagonal,p.shiftGraph,p.start,p.filter)) (by
    rintro ⟨a,b,c,d,e,f⟩ ⟨a',b',c',d',e',f'⟩ h
    cases h
    rfl)

structure Witness (s : Set ℕ) where
  lattice : Lattice ℕ
  pattern : Pattern ℕ
  fractal : @IntervalIsomorphic ℕ lattice
  bits : @Pattern.bits ℕ lattice pattern = s

theorem realize_bits (s : Set ℕ) : Nonempty (Witness s) := by
  let p := seedPattern s
  let generators : Set Spaces := {p.x, p.y, p.diagonal, p.shiftGraph, p.start, p.filter, ⊥, ⊤}
  let S := hull generators
  have hcount : generators.Countable := by
    apply Set.Finite.countable
    dsimp [generators]
    repeat' apply Set.Finite.insert
    exact Set.finite_singleton _
  letI : Countable S := countable_hull hcount
  let a : S := ⟨⊥, mem_hull (by simp [generators])⟩
  let b : S := ⟨⊤, mem_hull (by simp [generators])⟩
  have hab : a < b := by
    change (⊥ : Spaces) < ⊤
    exact bot_lt_top
  let q : Pattern S := ⟨⟨p.x, mem_hull (by simp [generators])⟩,
    ⟨p.y, mem_hull (by simp [generators])⟩,
    ⟨p.diagonal, mem_hull (by simp [generators])⟩,
    ⟨p.shiftGraph, mem_hull (by simp [generators])⟩,
    ⟨p.start, mem_hull (by simp [generators])⟩,
    ⟨p.filter, mem_hull (by simp [generators])⟩⟩
  let j := Embedding.subtype S
  have hqp : q.map j = p := rfl
  have hq : q.bits = s := by
    rw [← q.bits_map j, hqp]
    exact seed_bits s
  have hinj : Function.Injective q.address := by
    intro m n h
    apply seed_addresses_injective s
    have hh := congrArg j.toFun h
    rw [← q.address_map j, ← q.address_map j, hqp] at hh
    exact hh
  let T := makeTower (initialModel a b hab)
  let i : Embedding S T.Limit := T.stageEmbedding 0
  let I := Set.Icc T.lo T.hi
  let k : Embedding S I := i.intoInterval T.lo T.hi
    (fun x => i.mono (show (⊥ : Spaces) ≤ x.val from bot_le))
    (fun x => i.mono (show x.val ≤ (⊤ : Spaces) from le_top))
  letI : Infinite I := Infinite.of_injective (fun n => k (q.address n)) (k.inj.comp hinj)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := I)
  let L : Lattice ℕ := e.lattice
  let f : @OrderIso ℕ I L.toLE inferInstance :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  let g := @Embedding.ofIso I ℕ inferInstance L (@OrderIso.symm ℕ I L.toLE inferInstance f)
  let r := (q.map k).map (@Embedding.toFun I ℕ inferInstance L g)
  exact ⟨⟨L, r, @fractal_of_iso ℕ I L inferInstance f T.intervalFractal,
    (@Pattern.bits_map I ℕ inferInstance L g (q.map k)).trans ((q.bits_map k).trans hq)⟩⟩

def witnessedIso (W : ∀ s : Set ℕ, Witness s) (s t : Set ℕ) : Prop :=
  Nonempty (@OrderIso ℕ ℕ (W s).lattice.toLE (W t).lattice.toLE)

def isoSetoid (W : ∀ s : Set ℕ, Witness s) : Setoid (Set ℕ) where
  r := witnessedIso W
  iseqv :=
    ⟨fun s => ⟨@OrderIso.refl ℕ (W s).lattice.toLE⟩,
     fun {s t} ⟨e⟩ => ⟨@OrderIso.symm ℕ ℕ (W s).lattice.toLE (W t).lattice.toLE e⟩,
     fun {s t u} ⟨e⟩ ⟨f⟩ => ⟨@OrderIso.trans ℕ ℕ ℕ
       (W s).lattice.toLE (W t).lattice.toLE (W u).lattice.toLE e f⟩⟩

open Cardinal

/- After choosing a representative, a class and a six-element tuple recover
   the original subset of naturals. Each class has countably many such tuples. -/
theorem enough_classes (W : ∀ s : Set ℕ, Witness s) :
    #(Set ℕ) ≤ #(Quotient (isoSetoid W)) := by
  classical
  let Q := Quotient (isoSetoid W)
  let cls : Set ℕ → Q := Quotient.mk (isoSetoid W)
  have repr_eq (q : Q) : cls q.out = q := Quotient.out_eq q
  have iso (s : Set ℕ) : witnessedIso W s (cls s).out :=
    Quotient.exact (repr_eq (cls s)).symm
  let j (s : Set ℕ) : @Embedding ℕ ℕ (W s).lattice (W (cls s).out).lattice :=
    @Embedding.ofIso ℕ ℕ (W s).lattice (W (cls s).out).lattice (Classical.choice (iso s))
  let decorated : Set ℕ → Q × Pattern ℕ := fun s =>
    (cls s, (W s).pattern.map (@Embedding.toFun ℕ ℕ (W s).lattice (W (cls s).out).lattice (j s)))
  let read : Q × Pattern ℕ → Set ℕ := fun q => @Pattern.bits ℕ (W q.1.out).lattice q.2
  have recovers (s : Set ℕ) : read (decorated s) = s :=
    (@Pattern.bits_map ℕ ℕ (W s).lattice (W (cls s).out).lattice (j s)
      (W s).pattern).trans (W s).bits
  have h₁ : #(Set ℕ) ≤ #(Q × Pattern ℕ) :=
    Cardinal.mk_le_of_injective (f := decorated) (fun s t h =>
      (recovers s).symm.trans ((congrArg read h).trans (recovers t)))
  have h₂ : #(Q × Pattern ℕ) ≤ max (#Q) ℵ₀ := by
    have hp : #(Pattern ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.mul_le_max _ _).trans (max_le
      (max_le (le_max_left _ _) (hp.trans (le_max_right _ _))) (le_max_right _ _))
  rcases le_max_iff.mp (h₁.trans h₂) with h | h
  · exact h
  · have hc : ℵ₀ < #(Set ℕ) := by rw [Cardinal.mk_set, Cardinal.mk_nat]; exact Cardinal.cantor _
    exact (not_le_of_gt hc h).elim

end OMA.Mo339700

open OMA.Mo339700

theorem OMA.solution : type_of% @OMA.S_mo_339700.main := by
  classical
  let W : ∀ s, Witness s := fun s => Classical.choice (realize_bits s)
  let Q := Quotient (isoSetoid W)
  obtain ⟨index⟩ := (Cardinal.le_def (Set ℕ) Q).mp (enough_classes W)
  refine ⟨fun s => (W (index s).out).lattice, fun s => (W (index s).out).fractal, ?_⟩
  intro s t hst
  refine ⟨?_⟩
  intro e
  have he : witnessedIso W (index s).out (index t).out := ⟨e⟩
  have h : Quotient.mk (isoSetoid W) (index s).out = Quotient.mk (isoSetoid W) (index t).out :=
    Quotient.sound he
  rw [Quotient.out_eq, Quotient.out_eq] at h
  exact hst (index.injective h)
