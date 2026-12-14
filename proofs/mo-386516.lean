import OMAStatements.S_mo_386516

namespace OMA.Mo386516

universe u v
open Set

section Completion

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

-- Regular lower sets give the Boolean completion of a preorder.
abbrev RO (P : Type u) [Preorder P] := Heyting.Regular (LowerSet P)

def reg (s : LowerSet P) : RO P := Heyting.Regular.toRegular s

theorem mem_compl_lower {p : P} {s : LowerSet P} :
    p ∈ (sᶜ : LowerSet P) ↔ ∀ q ≤ p, q ∉ s := by
  have aux (t : LowerSet P) : p ∈ t ↔ LowerSet.Iic p ≤ t :=
    ⟨fun h _ hq => t.lower hq h, fun h => h le_rfl⟩
  rw [aux, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  constructor
  · intro h q hqp hq
    exact LowerSet.notMem_bot (h (LowerSet.mem_inf_iff.mpr ⟨hqp, hq⟩))
  · intro h q hq
    obtain ⟨hqp, hqs⟩ := LowerSet.mem_inf_iff.mp hq
    exact (h q hqp hqs).elim

theorem mem_reg {p : P} {s : LowerSet P} :
    p ∈ (reg s).val ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ s := by
  classical
  change p ∈ (sᶜᶜ : LowerSet P) ↔ _
  simp only [mem_compl_lower, not_forall, not_not, exists_prop]

theorem reg_le {s : LowerSet P} {a : RO P} : reg s ≤ a ↔ s ≤ a.val :=
  Heyting.Regular.gi.gc s a

theorem le_reg (s : LowerSet P) : s ≤ (reg s).val := le_compl_compl

instance : CompleteBooleanAlgebra (RO P) where
  __ := (inferInstance : BooleanAlgebra (Heyting.Regular (LowerSet P)))
  sSup s := reg (sSup (Subtype.val '' s))
  sInf s := reg (sInf (Subtype.val '' s))
  isLUB_sSup s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact (le_sSup (show a.val ∈ Subtype.val '' s from ⟨a, ha, rfl⟩)).trans
        (le_reg _)
    · intro a ha
      exact reg_le.mpr (sSup_le (by rintro _ ⟨b, hb, rfl⟩; exact ha hb))
  isGLB_sInf s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact reg_le.mpr (sInf_le (show a.val ∈ Subtype.val '' s from ⟨a, ha, rfl⟩))
    · intro a ha
      exact (le_sInf (by rintro _ ⟨b, hb, rfl⟩; exact ha hb)).trans (le_reg _)

theorem mem_rosSup {p : P} {s : Set (RO P)} :
    p ∈ (sSup s).val ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ a ∈ s, r ∈ a.val := by
  change p ∈ (reg (sSup (Subtype.val '' s))).val ↔ _
  simp only [mem_reg, LowerSet.mem_sSup_iff]
  constructor
  · intro h q hq
    obtain ⟨r, hr, _, ⟨a, ha, rfl⟩, hm⟩ := h q hq
    exact ⟨r, hr, a, ha, hm⟩
  · intro h q hq
    obtain ⟨r, hr, a, ha, hm⟩ := h q hq
    exact ⟨r, hr, a.val, ⟨a, ha, rfl⟩, hm⟩

theorem mem_rosInf {p : P} {s : Set (RO P)} :
    p ∈ (sInf s).val ↔ ∀ a ∈ s, p ∈ a.val := by
  refine ⟨fun h a ha => (sInf_le ha : sInf s ≤ a) h, fun h => ?_⟩
  exact le_reg _ (LowerSet.mem_sInf_iff.mpr (by rintro _ ⟨a, ha, rfl⟩; exact h a ha))

theorem mem_rocompl {p : P} {a : RO P} :
    p ∈ aᶜ.val ↔ ∀ q ≤ p, q ∉ a.val :=
  mem_compl_lower

theorem ro_ne_bot {p : P} {a : RO P} (h : p ∈ a.val) : a ≠ ⊥ := by
  intro ha
  exact LowerSet.notMem_bot (ha ▸ h)

theorem exists_mem_ro {a : RO P} (h : a ≠ ⊥) : ∃ p, p ∈ a.val := by
  classical
  by_contra! h'
  apply h
  exact Subtype.val_injective (LowerSet.ext (Set.eq_empty_iff_forall_notMem.mpr h'))

def cone (p : P) : RO P := reg (LowerSet.Iic p)

theorem mem_cone (p : P) : p ∈ (cone p).val := le_reg _ le_rfl

theorem cone_le {p : P} {a : RO P} : cone p ≤ a ↔ p ∈ a.val :=
  reg_le.trans ⟨fun h => h le_rfl, fun h _ hq => a.val.lower hq h⟩

theorem cone_mono : Monotone (cone : P → RO P) :=
  fun _ _ h => cone_le.mpr ((cone _).val.lower h (mem_cone _))

theorem cone_compatible {p q r : P} (hp : r ∈ (cone p).val) (hq : r ∈ (cone q).val) :
    ∃ t, t ≤ p ∧ t ≤ q := by
  obtain ⟨s, hrs, hsp⟩ := mem_reg.mp hp r le_rfl
  obtain ⟨t, hst, htq⟩ := mem_reg.mp hq s hrs
  exact ⟨t, hst.trans hsp, htq⟩

theorem not_atom_of_split
    (hs : ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬ ∃ t, t ≤ q ∧ t ≤ r)
    (a : RO P) : ¬ IsAtom a := by
  intro ha
  obtain ⟨p, hp⟩ := exists_mem_ro ha.1
  obtain ⟨q, hq, r, hr, hqr⟩ := hs p
  have hql : cone q ≤ a := (cone_mono hq).trans (cone_le.mpr hp)
  have hrl : cone r ≤ a := (cone_mono hr).trans (cone_le.mpr hp)
  have hneq : cone q ≠ a := by
    intro he
    have hm : r ∈ (cone q).val := he ▸ hrl (mem_cone r)
    exact hqr (cone_compatible hm (mem_cone r))
  exact ro_ne_bot (mem_cone q) (ha.2 _ (lt_of_le_of_ne hql hneq))

def preLower (f : P → Q) (hm : Monotone f) (s : LowerSet Q) : LowerSet P :=
  ⟨f ⁻¹' (s : Set Q), fun _ _ h hr => s.lower (hm h) hr⟩

def Lifts (f : P → Q) : Prop :=
  ∀ (p : P) (q : Q), q ≤ f p → ∃ r ≤ p, f r = q

theorem pre_mem_compl (f : P → Q) (hm : Monotone f) (hl : Lifts f)
    (s : LowerSet Q) (p : P) :
    p ∈ ((preLower f hm s)ᶜ : LowerSet P) ↔ f p ∈ (sᶜ : LowerSet Q) := by
  rw [mem_compl_lower, mem_compl_lower]
  constructor
  · intro h q hq hqs
    obtain ⟨r, hr, he⟩ := hl p q hq
    exact h r hr (show f r ∈ s from he.symm ▸ hqs)
  · exact fun h r hr => h (f r) (hm hr)

def pull (f : P → Q) (hm : Monotone f) (hl : Lifts f) (a : RO Q) : RO P :=
  ⟨preLower f hm a.val, by
    change (preLower f hm a.val)ᶜᶜ = preLower f hm a.val
    apply LowerSet.ext
    ext p
    have hcomp : (preLower f hm a.val)ᶜ = preLower f hm (a.valᶜ) :=
      LowerSet.ext (Set.ext (pre_mem_compl f hm hl a.val))
    rw [hcomp]
    exact (pre_mem_compl f hm hl _ _).trans (by rw [show a.valᶜᶜ = a.val from a.prop]; rfl)⟩

theorem mem_pull (f : P → Q) (hm : Monotone f) (hl : Lifts f)
    (a : RO Q) (p : P) : p ∈ (pull f hm hl a).val ↔ f p ∈ a.val := Iff.rfl

def pullHom (f : P → Q) (hm : Monotone f) (hl : Lifts f) : CompleteLatticeHom (RO Q) (RO P) where
  toFun := pull f hm hl
  map_sInf' s := by
    apply Subtype.val_injective
    apply LowerSet.ext
    ext p
    change f p ∈ (sInf s).val ↔ p ∈ (sInf (pull f hm hl '' s)).val
    simp only [mem_rosInf, Set.forall_mem_image, mem_pull]
  map_sSup' s := by
    apply Subtype.val_injective
    apply LowerSet.ext
    ext p
    change f p ∈ (sSup s).val ↔ p ∈ (sSup (pull f hm hl '' s)).val
    simp only [mem_rosSup, Set.exists_mem_image, mem_pull]
    constructor
    · intro h q hq
      obtain ⟨r, hr, a, ha, hmem⟩ := h (f q) (hm hq)
      obtain ⟨t, ht, he⟩ := hl q r hr
      exact ⟨t, ht, a, ha, he.symm ▸ hmem⟩
    · intro h q hq
      obtain ⟨r, hr, he⟩ := hl p q hq
      obtain ⟨t, ht, a, ha, hmem⟩ := h r hr
      exact ⟨f t, he ▸ hm ht, a, ha, hmem⟩

theorem pull_injective (f : P → Q) (hm : Monotone f) (hl : Lifts f)
    (hf : Function.Surjective f) : Function.Injective (pull f hm hl) := by
  intro a b h
  apply Subtype.val_injective
  apply LowerSet.ext
  ext q
  obtain ⟨p, rfl⟩ := hf q
  change p ∈ (pull f hm hl a).val ↔ p ∈ (pull f hm hl b).val
  rw [h]

def pullInvolution (f : P → P) (hm : Monotone f) (hf : Function.Involutive f) :
    RO P ≃o RO P := by
  have hl : Lifts f := fun p q hq => ⟨f q, hf p ▸ hm hq, hf q⟩
  have hi (a : RO P) : pull f hm hl (pull f hm hl a) = a := by
    apply Subtype.val_injective
    apply LowerSet.ext
    exact Set.ext (fun p => by
      change f (f p) ∈ a.val ↔ p ∈ a.val
      rw [hf p])
  refine ⟨⟨pull f hm hl, pull f hm hl, hi, hi⟩, ?_⟩
  intro a b
  constructor
  · intro h p hp
    have h' : f p ∈ (pull f hm hl a).val := by
      change f (f p) ∈ a.val
      rwa [hf p]
    have ht : f p ∈ (pull f hm hl b).val := h h'
    change f (f p) ∈ b.val at ht
    rwa [hf p] at ht
  · intro h p hp
    exact h hp

end Completion

variable {X : Type u}

def Agree (d : Set X) (f g : X → Bool) : Prop :=
  ∀ j ∈ d, f j = g j

theorem Agree.trans {d : Set X} {f g k : X → Bool}
    (h : Agree d f g) (h' : Agree d g k) : Agree d f k :=
  fun j hj => (h j hj).trans (h' j hj)

theorem Agree.mono {d e : Set X} {f g : X → Bool}
    (h : Agree e f g) (hd : d ⊆ e) : Agree d f g :=
  fun j hj => h j (hd hj)

structure Trees (X : Type u) where
  dom : Set X
  countable : dom.Countable
  row : ℕ → X → Bool

-- The rows of a refinement restrict to exactly the rows on the old domain.
def Refines (q p : Trees X) : Prop :=
  p.dom ⊆ q.dom ∧
  (∀ n, ∃ m, Agree p.dom (q.row n) (p.row m)) ∧
  (∀ m, ∃ n, Agree p.dom (q.row n) (p.row m))

instance : Preorder (Trees X) where
  le := Refines
  le_refl p := ⟨Subset.rfl, fun n => ⟨n, fun _ _ => rfl⟩,
    fun n => ⟨n, fun _ _ => rfl⟩⟩
  le_trans p q r hpq hqr := by
    change Refines p q at hpq
    change Refines q r at hqr
    refine ⟨hqr.1.trans hpq.1, ?_, ?_⟩
    · intro n
      obtain ⟨m, hm⟩ := hpq.2.1 n
      obtain ⟨k, hk⟩ := hqr.2.1 m
      exact ⟨k, (hm.mono hqr.1).trans hk⟩
    · intro k
      obtain ⟨m, hm⟩ := hqr.2.2 k
      obtain ⟨n, hn⟩ := hpq.2.2 m
      exact ⟨n, (hn.mono hqr.1).trans hm⟩

theorem refines {q p : Trees X} (h : q ≤ p) : Refines q p := h

structure Marked (X : Type u) where
  base : Trees X
  mark : ℕ

def val (p : Marked X) : X → Bool := p.base.row p.mark

instance : Preorder (Marked X) where
  le q p := q.base ≤ p.base ∧ Agree p.base.dom (val q) (val p)
  le_refl p := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans p q r hpq hqr :=
    ⟨hpq.1.trans hqr.1, (hpq.2.mono (refines hqr.1).1).trans hqr.2⟩

theorem marked_le {p q : Marked X} (h : q ≤ p) :
    q.base ≤ p.base ∧ Agree p.base.dom (val q) (val p) := h

theorem lift_base {q : Trees X} {p : Marked X} (h : q ≤ p.base) :
    ∃ r : Marked X, r ≤ p ∧ r.base = q := by
  obtain ⟨n, hn⟩ := (refines h).2.2 p.mark
  exact ⟨⟨q, n⟩, ⟨h, hn⟩, rfl⟩

theorem fresh [Uncountable X] (p : Trees X) : ∃ j, j ∉ p.dom := by
  by_contra! h
  exact Set.not_countable_univ (p.countable.mono (fun j _ => h j))

noncomputable def addBit (p : Trees X) (j : X) (b : Bool) : Trees X := by
  classical
  exact ⟨insert j p.dom, p.countable.insert j, fun n => Function.update (p.row n) j b⟩

theorem addBit_le (p : Trees X) {j : X} (h : j ∉ p.dom) (b : Bool) :
    addBit p j b ≤ p := by
  classical
  have ha (n : ℕ) : Agree p.dom ((addBit p j b).row n) (p.row n) := by
    intro k hk
    exact Function.update_of_ne (ne_of_mem_of_not_mem hk h) _ _
  exact ⟨fun _ hk => Or.inr hk, fun n => ⟨n, ha n⟩, fun n => ⟨n, ha n⟩⟩

theorem addBit_dom (p : Trees X) (j : X) (b : Bool) : j ∈ (addBit p j b).dom :=
  mem_insert j p.dom

theorem addBit_row (p : Trees X) (j : X) (b : Bool) (n : ℕ) :
    (addBit p j b).row n j = b := by
  classical
  exact Function.update_self j b (p.row n)

noncomputable def fork (p : Trees X) (j : X) : Trees X := by
  classical
  exact ⟨insert j p.dom, p.countable.insert j, fun n =>
    Function.update (p.row (Nat.unpair n).2) j (decide ((Nat.unpair n).1 = 1))⟩

theorem fork_dom (p : Trees X) (j : X) : j ∈ (fork p j).dom :=
  mem_insert j p.dom

theorem fork_over (p : Trees X) {j : X} (h : j ∉ p.dom) (b : Bool) (n : ℕ) :
    ∃ m, Agree p.dom ((fork p j).row m) (p.row n) ∧ (fork p j).row m j = b := by
  classical
  refine ⟨Nat.pair (if b then 1 else 0) n, ?_, ?_⟩
  · intro k hk
    simp [fork, Nat.unpair_pair, Function.update_of_ne (ne_of_mem_of_not_mem hk h)]
  · cases b <;> simp [fork, Nat.unpair_pair]

theorem fork_le (p : Trees X) {j : X} (h : j ∉ p.dom) : fork p j ≤ p := by
  classical
  refine ⟨fun _ hk => Or.inr hk, ?_, fun n => ?_⟩
  · intro n
    exact ⟨(Nat.unpair n).2, fun _ hk =>
      Function.update_of_ne (ne_of_mem_of_not_mem hk h) _ _⟩
  · obtain ⟨m, hm, _⟩ := fork_over p h false n
    exact ⟨m, hm⟩

theorem addBit_marked (p : Marked X) {j : X} (h : j ∉ p.base.dom) (b : Bool) :
    (⟨addBit p.base j b, p.mark⟩ : Marked X) ≤ p := by
  classical
  exact ⟨addBit_le p.base h b, fun _ hk =>
    Function.update_of_ne (ne_of_mem_of_not_mem hk h) _ _⟩

-- Forgetting the mark lifts every refinement of the base.
def incl : CompleteLatticeHom (RO (Trees X)) (RO (Marked X)) :=
  pullHom Marked.base (fun _ _ h => (marked_le h).1) (fun _ _ h => lift_base h)

theorem incl_injective : Function.Injective (incl (X := X)) :=
  pull_injective Marked.base (fun _ _ h => (marked_le h).1)
    (fun _ _ h => lift_base h) (fun p => ⟨⟨p, 0⟩, rfl⟩)

theorem mem_incl {p : Marked X} {a : RO (Trees X)} :
    p ∈ (incl a).val ↔ p.base ∈ a.val := Iff.rfl

theorem cone_le_incl (p : Marked X) : cone p ≤ incl (cone p.base) :=
  cone_le.mpr (mem_incl.mpr (mem_cone p.base))

def bitLower (j : X) (b : Bool) : LowerSet (Marked X) :=
  ⟨{p | j ∈ p.base.dom ∧ val p j = b}, by
    intro p q hpq hq
    exact ⟨(refines (marked_le hpq).1).1 hq.1, ((marked_le hpq).2 j hq.1).trans hq.2⟩⟩

theorem bitLower_compl (j : X) (b : Bool) :
    (bitLower j b)ᶜ = bitLower j (!b) := by
  apply LowerSet.ext
  exact Set.ext (fun p => by
    change p ∈ (bitLower j b)ᶜ ↔ p ∈ bitLower j (!b)
    rw [show p ∈ (bitLower j b)ᶜ ↔ ∀ q ≤ p, q ∉ bitLower j b from mem_compl_lower]
    change (∀ q ≤ p, ¬ (j ∈ q.base.dom ∧ val q j = b)) ↔ j ∈ p.base.dom ∧ val p j = !b
    constructor
    · intro h
      have hj : j ∈ p.base.dom := by
        by_contra hn
        exact h ⟨addBit p.base j b, p.mark⟩ (addBit_marked p hn b)
          ⟨addBit_dom _ _ _, addBit_row _ _ _ _⟩
      have hne : val p j ≠ b := fun he => h p le_rfl ⟨hj, he⟩
      exact ⟨hj, by cases b <;> cases hv : val p j <;> simp_all⟩
    · intro h q hqp hq
      have hne : b = !b := hq.2.symm.trans (((marked_le hqp).2 j h.1).trans h.2)
      cases b <;> contradiction)

def bit (j : X) (b : Bool) : RO (Marked X) :=
  ⟨bitLower j b, by
    change (bitLower j b)ᶜᶜ = bitLower j b
    rw [bitLower_compl, bitLower_compl, Bool.not_not]⟩

theorem mem_bit {p : Marked X} {j : X} {b : Bool} :
    p ∈ (bit j b).val ↔ j ∈ p.base.dom ∧ val p j = b := Iff.rfl

theorem extends_base {p : Marked X} {a : Trees X} (h : p ∈ (incl (cone a)).val) :
    ∃ q ≤ p, q.base ≤ a := by
  obtain ⟨s, hs, hsa⟩ := mem_reg.mp (mem_incl.mp h) p.base le_rfl
  obtain ⟨q, hq, he⟩ := lift_base hs
  exact ⟨q, hq, he.symm ▸ hsa⟩

theorem cone_from_bits {p : Marked X} {a : RO (Marked X)}
    (hb : a ≤ incl (cone p.base)) (hc : ∀ j ∈ p.base.dom, a ≤ bit j (val p j)) :
    a ≤ cone p := by
  intro r hr
  apply mem_reg.mpr
  intro q hq
  have ha := a.val.lower hq hr
  obtain ⟨t, ht, htb⟩ := extends_base (hb ha)
  have ht' := a.val.lower ht ha
  exact ⟨t, ht, (show t ≤ p from ⟨htb, fun j hj => (mem_bit.mp (hc j hj ht')).2⟩)⟩

theorem bit_dense (p : Marked X) (j : X) :
    ∃ q ≤ p, ∃ b, q ∈ (bit j b).val := by
  classical
  by_cases hj : j ∈ p.base.dom
  · exact ⟨p, le_rfl, val p j, ⟨hj, rfl⟩⟩
  · exact ⟨⟨addBit p.base j false, p.mark⟩, addBit_marked p hj false, false,
      ⟨addBit_dom _ _ _, addBit_row _ _ _ _⟩⟩

theorem bit_iSup (j : X) : (⨆ b : Bool, bit j b) = ⊤ := by
  apply top_unique
  intro p _
  apply mem_rosSup.mpr
  intro q _
  obtain ⟨r, hr, b, hb⟩ := bit_dense q j
  exact ⟨r, hr, bit j b, ⟨b, rfl⟩, hb⟩

theorem alt_dense (φ : RO (Marked X) ≃o RO (Marked X)) (p : Marked X) (j : X) :
    ∃ q ≤ p, ∃ b, q ∈ (φ (bit j b)).val := by
  have h : (⨆ b : Bool, φ (bit j b)) = ⊤ := by
    rw [← φ.map_iSup, bit_iSup, φ.map_top]
  have hm : p ∈ (⨆ b : Bool, φ (bit j b)).val := by
    rw [h]
    exact LowerSet.mem_top
  obtain ⟨q, hq, _, ⟨b, rfl⟩, hqb⟩ := mem_rosSup.mp hm p le_rfl
  exact ⟨q, hq, b, hqb⟩

theorem row_fork_dense {p q : Trees X} {j : X} (h : j ∉ p.dom)
    (hq : q ≤ fork p j) (b : Bool) (m : ℕ) :
    ∃ n, Agree p.dom (q.row n) (p.row m) ∧ q.row n j = b := by
  obtain ⟨k, hk, hkb⟩ := fork_over p h b m
  obtain ⟨n, hn⟩ := (refines hq).2.2 k
  exact ⟨n, ((hn.mono (refines (fork_le p h)).1).trans hk),
    (hn j (fork_dom p j)).trans hkb⟩

structure FusionStep (φ : RO (Marked X) ≃o RO (Marked X)) (p : Marked X) where
  coord : X
  unused : coord ∉ p.base.dom
  next : Marked X
  projects : next.base ≤ fork p.base coord
  descends : next ≤ p
  alternative : Bool
  decides : next ∈ (φ (bit coord alternative)).val

theorem step_exists [Uncountable X] (φ : RO (Marked X) ≃o RO (Marked X))
    (p : Marked X) : Nonempty (FusionStep φ p) := by
  obtain ⟨j, hj⟩ := fresh p.base
  obtain ⟨k, hk, _⟩ := fork_over p.base hj false p.mark
  have hkp : (⟨fork p.base j, k⟩ : Marked X) ≤ p := ⟨fork_le p.base hj, hk⟩
  obtain ⟨q, hq, b, hb⟩ := alt_dense φ ⟨fork p.base j, k⟩ j
  exact ⟨⟨j, hj, q, (marked_le hq).1, hq.trans hkp, b, hb⟩⟩

noncomputable def glue (d : ℕ → Set X) (f : ℕ → X → Bool) (j : X) : Bool := by
  classical
  exact if h : ∃ n, j ∈ d n then f h.choose j else false

theorem glue_agree {d : ℕ → Set X} {f : ℕ → X → Bool}
    (h : ∀ k n, k ≤ n → Agree (d k) (f n) (f k)) (n : ℕ) :
    Agree (d n) (glue d f) (f n) := by
  classical
  intro j hj
  have hx : ∃ k, j ∈ d k := ⟨n, hj⟩
  rw [glue, dif_pos hx]
  rcases le_total hx.choose n with hkn | hnk
  · exact (h hx.choose n hkn j hx.choose_spec).symm
  · exact h n hx.choose hnk j hj

noncomputable def liftRow {q p : Trees X} (h : q ≤ p) (m : ℕ) : ℕ :=
  ((refines h).2.2 m).choose

theorem liftRow_agree {q p : Trees X} (h : q ≤ p) (m : ℕ) :
    Agree p.dom (q.row (liftRow h m)) (p.row m) :=
  ((refines h).2.2 m).choose_spec

theorem row_path (p : ℕ → Trees X) (hp : Antitone p) (n k : ℕ) :
    ∃ g : X → Bool, Agree (p n).dom g ((p n).row k) ∧
      ∀ i, ∃ l, Agree (p i).dom g ((p i).row l) := by
  let m : ℕ → ℕ := Nat.rec k (fun i l => liftRow (hp (Nat.le_succ (n + i))) l)
  let q (i : ℕ) : Marked X := ⟨p (n + i), m i⟩
  have hq : Antitone q := by
    apply antitone_nat_of_succ_le
    intro i
    exact ⟨hp (Nat.le_succ (n + i)), liftRow_agree (hp (Nat.le_succ (n + i))) (m i)⟩
  let g := glue (fun i => (q i).base.dom) (val ∘ q)
  have hg (i : ℕ) : Agree (q i).base.dom g (val (q i)) :=
    glue_agree (fun _ _ hij => (marked_le (hq hij)).2) i
  refine ⟨g, hg 0, fun i => ?_⟩
  have hni : (q i).base ≤ p i := hp (Nat.le_add_left i n)
  obtain ⟨l, hl⟩ := (refines hni).2.1 (m i)
  exact ⟨l, ((hg i).mono (refines hni).1).trans hl⟩

theorem seal_alternative [Uncountable X] {φ : RO (Marked X) ≃o RO (Marked X)}
    (hfix : ∀ a : RO (Trees X), φ (incl a) = incl a)
    (p : Marked X) {j₀ : X} {b₀ : Bool}
    (hseed : p ∈ (bit j₀ (!b₀)).val) (halt : p ∈ (φ (bit j₀ b₀)).val) : False := by
  classical
  let chain : ℕ → Marked X := Nat.rec p (fun _ q => (Classical.choice (step_exists φ q)).next)
  let step (n : ℕ) := Classical.choice (step_exists φ (chain n))
  have hs (n : ℕ) : chain (n + 1) ≤ chain n := (step n).descends
  have hc : Antitone chain := antitone_nat_of_succ_le hs
  have hbase : Antitone (fun n => (chain n).base) := fun _ _ h => (marked_le (hc h)).1
  have hdomain (n : ℕ) : (step n).coord ∈ (chain (n + 1)).base.dom :=
    (refines (step n).projects).1 (fork_dom _ _)
  -- Each earlier row gets a continuation differing from the proposed second mark.
  have hpaths (n m : ℕ) : ∃ f : X → Bool,
      Agree (chain n).base.dom f ((chain n).base.row m) ∧
      f (step n).coord = !(step n).alternative ∧
      ∀ k, ∃ l, Agree (chain k).base.dom f ((chain k).base.row l) := by
    obtain ⟨l, hl, hv⟩ :=
      row_fork_dense (step n).unused (step n).projects (!(step n).alternative) m
    obtain ⟨f, hf, hall⟩ := row_path _ hbase (n + 1) l
    exact ⟨f, (hf.mono (refines (marked_le (hs n)).1).1).trans hl,
      (hf _ (hdomain n)).trans hv, hall⟩
  let g (n m : ℕ) := (hpaths n m).choose
  have hg (n m : ℕ) := (hpaths n m).choose_spec
  let original := glue (fun n => (chain n).base.dom) (val ∘ chain)
  have ho (n : ℕ) : Agree (chain n).base.dom original (val (chain n)) :=
    glue_agree (fun _ _ h => (marked_le (hc h)).2) n
  let limit : Trees X :=
    ⟨⋃ n, (chain n).base.dom, Set.countable_iUnion (fun n => (chain n).base.countable),
      fun m => match m with
        | 0 => original
        | k + 1 => g (Nat.unpair k).1 (Nat.unpair k).2⟩
  let q : Marked X := ⟨limit, 0⟩
  have hq (n : ℕ) : q ≤ chain n := by
    refine ⟨⟨fun _ h => mem_iUnion.mpr ⟨n, h⟩, ?_, ?_⟩, ho n⟩
    · intro m
      cases m with
      | zero => exact ⟨(chain n).mark, ho n⟩
      | succ k => exact (hg (Nat.unpair k).1 (Nat.unpair k).2).2.2 n
    · intro m
      exact ⟨Nat.pair n m + 1, by
        change Agree (chain n).base.dom (g (Nat.unpair (Nat.pair n m)).1
          (Nat.unpair (Nat.pair n m)).2) ((chain n).base.row m)
        rw [Nat.unpair_pair]
        exact (hg n m).1⟩
  have hqseed : q ∈ (φ (bit j₀ b₀)).val := (φ (bit j₀ b₀)).val.lower (hq 0) halt
  have hqalt (n : ℕ) : q ∈ (φ (bit (step n).coord (step n).alternative)).val :=
    (φ (bit (step n).coord (step n).alternative)).val.lower (hq (n + 1)) (step n).decides
  have unmap {a c : RO (Marked X)} (h : a ≤ φ c) : φ.symm a ≤ c := by
    simpa only [OrderIso.symm_apply_apply] using φ.symm.monotone h
  have hn : φ.symm (cone q) ≠ ⊥ := by
    intro he
    have hh := congrArg (fun a => φ a) he
    rw [φ.apply_symm_apply, φ.map_bot] at hh
    exact ro_ne_bot (mem_cone q) hh
  obtain ⟨r, hr⟩ := exists_mem_ro hn
  have hproj : φ.symm (cone q) ≤ incl (cone q.base) :=
    unmap (by rw [hfix]; exact cone_le_incl q)
  obtain ⟨t, ht, htb⟩ := extends_base (hproj hr)
  have hbit {j : X} {b : Bool} (h : q ∈ (φ (bit j b)).val) : val t j = b :=
    (mem_bit.mp ((bit j b).val.lower ht ((unmap (cone_le.mpr h)) hr))).2
  obtain ⟨m, hm⟩ := (refines htb).2.1 t.mark
  cases m with
  | zero =>
    have hj : j₀ ∈ (chain 0).base.dom := (mem_bit.mp hseed).1
    have hv : val t j₀ = !b₀ :=
      (hm j₀ (mem_iUnion.mpr ⟨0, hj⟩)).trans ((ho 0 j₀ hj).trans (mem_bit.mp hseed).2)
    have he := (hbit hqseed).symm.trans hv
    cases b₀ <;> contradiction
  | succ k =>
    let n := (Nat.unpair k).1
    let m := (Nat.unpair k).2
    have hj : (step n).coord ∈ limit.dom := mem_iUnion.mpr ⟨n + 1, hdomain n⟩
    have hv := (hm (step n).coord hj).trans (hg n m).2.1
    have he := (hbit (hqalt n)).symm.trans hv
    exact (show (step n).alternative ≠ !(step n).alternative from
      (fun b : Bool => (by cases b <;> decide : b ≠ !b)) _) he

theorem bit_compl (j : X) (b : Bool) : (bit j b)ᶜ = bit j (!b) :=
  Subtype.val_injective (bitLower_compl j b)

theorem fixes_bit_le [Uncountable X] (φ : RO (Marked X) ≃o RO (Marked X))
    (hfix : ∀ a : RO (Trees X), φ (incl a) = incl a) (j : X) (b : Bool) :
    φ (bit j b) ≤ bit j b := by
  classical
  intro p hp
  by_contra hn
  have hex : ∃ q ≤ p, q ∈ (bit j (!b)).val := by
    by_contra! h
    have hc : p ∈ ((bit j (!b))ᶜ).val := mem_rocompl.mpr h
    rw [bit_compl, Bool.not_not] at hc
    exact hn hc
  obtain ⟨q, hq, hb⟩ := hex
  exact seal_alternative hfix q hb ((φ (bit j b)).val.lower hq hp)

theorem rigid [Uncountable X] (φ : RO (Marked X) ≃o RO (Marked X))
    (hfix : ∀ a : RO (Trees X), φ (incl a) = incl a) : φ = OrderIso.refl _ := by
  have hinv (a : RO (Trees X)) : φ.symm (incl a) = incl a := by
    exact (congrArg (fun b => φ.symm b) (hfix a).symm).trans (φ.symm_apply_apply _)
  have hcone (ψ : RO (Marked X) ≃o RO (Marked X))
      (hψ : ∀ a : RO (Trees X), ψ (incl a) = incl a) (p : Marked X) :
      ψ (cone p) ≤ cone p := by
    apply cone_from_bits
    · rw [← hψ]
      exact ψ.monotone (cone_le_incl p)
    · intro j hj
      exact (ψ.monotone (cone_le.mpr (mem_bit.mpr ⟨hj, rfl⟩))).trans
        (fixes_bit_le ψ hψ _ _)
  have he (p : Marked X) : φ (cone p) = cone p :=
    le_antisymm (hcone φ hfix p) (by
      simpa only [OrderIso.apply_symm_apply] using φ.monotone (hcone φ.symm hinv p))
  apply OrderIso.ext
  funext a
  change φ a = a
  apply Subtype.val_injective
  apply LowerSet.ext
  exact Set.ext (fun p => by
    change p ∈ (φ a).val ↔ p ∈ a.val
    calc
      p ∈ (φ a).val ↔ cone p ≤ φ a := cone_le.symm
      _ ↔ φ (cone p) ≤ φ a := by rw [he p]
      _ ↔ cone p ≤ a := φ.le_iff_le
      _ ↔ p ∈ a.val := cone_le)

def emptyTree (X : Type u) : Trees X := ⟨∅, Set.countable_empty, fun _ _ => false⟩

theorem incompatible {p q : Trees X} {j : X} (hp : j ∈ p.dom) (hq : j ∈ q.dom)
    (hfalse : ∀ n, p.row n j = false) (htrue : ∀ n, q.row n j = true) :
    ¬ ∃ t, t ≤ p ∧ t ≤ q := by
  rintro ⟨t, htp, htq⟩
  obtain ⟨m, hm⟩ := (refines htp).2.1 0
  obtain ⟨n, hn⟩ := (refines htq).2.1 0
  exact Bool.false_ne_true (((hm j hp).trans (hfalse m)).symm.trans
    ((hn j hq).trans (htrue n)))

theorem tree_atomless [Uncountable X] (a : RO (Trees X)) : ¬ IsAtom a := by
  apply not_atom_of_split _ a
  intro p
  obtain ⟨j, hj⟩ := fresh p
  exact ⟨addBit p j false, addBit_le p hj false, addBit p j true, addBit_le p hj true,
    incompatible (addBit_dom _ _ _) (addBit_dom _ _ _) (addBit_row _ _ _) (addBit_row _ _ _)⟩

theorem marked_atomless [Uncountable X] (a : RO (Marked X)) : ¬ IsAtom a := by
  apply not_atom_of_split _ a
  intro p
  obtain ⟨j, hj⟩ := fresh p.base
  refine ⟨⟨addBit p.base j false, p.mark⟩, addBit_marked p hj false,
    ⟨addBit p.base j true, p.mark⟩, addBit_marked p hj true, ?_⟩
  rintro ⟨t, ht, ht'⟩
  exact incompatible (addBit_dom _ _ _) (addBit_dom _ _ _) (addBit_row _ _ _)
    (addBit_row _ _ _) ⟨t.base, (marked_le ht).1, (marked_le ht').1⟩

theorem incl_proper [Uncountable X] : ¬ Function.Surjective (incl (X := X)) := by
  intro hs
  obtain ⟨j, hj⟩ := fresh (emptyTree X)
  let p := fork (emptyTree X) j
  obtain ⟨m, _, hm⟩ := fork_over (emptyTree X) hj true 0
  obtain ⟨n, _, hn⟩ := fork_over (emptyTree X) hj false 0
  obtain ⟨a, ha⟩ := hs (bit j true)
  have hm' : (⟨p, m⟩ : Marked X) ∈ (bit j true).val := ⟨fork_dom _ _, hm⟩
  rw [← ha] at hm'
  have hn' : (⟨p, n⟩ : Marked X) ∈ (incl a).val := mem_incl.mpr (mem_incl.mp hm')
  rw [ha] at hn'
  exact Bool.false_ne_true (hn.symm.trans (mem_bit.mp hn').2)

def flipTree (p : Trees X) : Trees X :=
  ⟨p.dom, p.countable, fun n j => !(p.row n j)⟩

theorem flipTree_mono : Monotone (flipTree : Trees X → Trees X) := by
  intro p q hpq
  obtain ⟨h, hf, hg⟩ := refines hpq
  refine ⟨h, ?_, ?_⟩
  · intro n
    obtain ⟨m, hm⟩ := hf n
    exact ⟨m, fun j hj => congrArg Bool.not (hm j hj)⟩
  · intro m
    obtain ⟨n, hn⟩ := hg m
    exact ⟨n, fun j hj => congrArg Bool.not (hn j hj)⟩

theorem flipTree_twice : Function.Involutive (flipTree : Trees X → Trees X) := by
  intro p
  cases p
  simp [flipTree]

def flipMark (p : Marked X) : Marked X := ⟨flipTree p.base, p.mark⟩

theorem flipMark_mono : Monotone (flipMark : Marked X → Marked X) :=
  fun _ _ h => ⟨flipTree_mono (marked_le h).1, fun j hj =>
    congrArg Bool.not ((marked_le h).2 j hj)⟩

theorem flipMark_twice : Function.Involutive (flipMark : Marked X → Marked X) := by
  intro p
  cases p with
  | mk base mark =>
    exact congrArg (fun q => Marked.mk q mark) (flipTree_twice base)

theorem involution_ne_refl {P : Type u} [Preorder P] {f : P → P}
    (hm : Monotone f) (hf : Function.Involutive f) (p : P)
    (h : ¬ ∃ q, q ≤ p ∧ q ≤ f p) : pullInvolution f hm hf ≠ OrderIso.refl _ := by
  intro he
  have hh : f p ∈ (pullInvolution f hm hf (cone p)).val := by
    change f (f p) ∈ (cone p).val
    rw [hf p]
    exact mem_cone p
  rw [he] at hh
  exact h (cone_compatible hh (mem_cone (f p)))

theorem tree_nonrigid [Uncountable X] : ∃ φ : RO (Trees X) ≃o RO (Trees X),
    φ ≠ OrderIso.refl _ := by
  obtain ⟨j, _⟩ := fresh (emptyTree X)
  let p := addBit (emptyTree X) j false
  have hj : j ∈ p.dom := addBit_dom _ _ _
  have hf (n : ℕ) : p.row n j = false := addBit_row _ _ _ _
  have ht (n : ℕ) : (flipTree p).row n j = true := by simp [flipTree, hf]
  exact ⟨_, involution_ne_refl flipTree_mono flipTree_twice p (incompatible hj hj hf ht)⟩

theorem marked_nonrigid [Uncountable X] : ∃ φ : RO (Marked X) ≃o RO (Marked X),
    φ ≠ OrderIso.refl _ := by
  obtain ⟨j, _⟩ := fresh (emptyTree X)
  let p : Marked X := ⟨addBit (emptyTree X) j false, 0⟩
  have hj : j ∈ p.base.dom := addBit_dom _ _ _
  have hf (n : ℕ) : p.base.row n j = false := addBit_row _ _ _ _
  have ht (n : ℕ) : (flipMark p).base.row n j = true := by simp [flipMark, flipTree, hf]
  refine ⟨_, involution_ne_refl flipMark_mono flipMark_twice p ?_⟩
  rintro ⟨q, hq, hq'⟩
  exact incompatible (p := p.base) (q := (flipMark p).base) hj hj hf ht ⟨q.base, (marked_le hq).1, (marked_le hq').1⟩

instance : Uncountable (ULift.{u} (Set ℕ)) := by
  apply (uncountable_iff_not_countable _).mpr
  intro h
  have hc : Countable (Set ℕ) := Equiv.ulift.countable_iff.mp h
  have hle := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_set, Cardinal.mk_nat] at hle
  exact (not_le_of_gt (Cardinal.cantor Cardinal.aleph0)) hle

end OMA.Mo386516

open OMA.Mo386516

theorem OMA.solution : type_of% @OMA.S_mo_386516.main := by
  refine ⟨RO (Trees (ULift (Set ℕ))), RO (Marked (ULift (Set ℕ))), inferInstance,
    inferInstance, incl, incl_injective, incl_proper, rigid, tree_nonrigid,
    marked_nonrigid, tree_atomless, marked_atomless⟩
