import OMAStatements.S_mo_513076
import Mathlib
-- Credit: @pankajarm

namespace OMA.X513076

open OMA.S_mo_513076

theorem open_congr (X : TopSpace) {U V : X.carrier → Prop} (h : ∀ x, U x ↔ V x)
    (hU : X.IsOpen U) : X.IsOpen V := by
  have : U = V := funext fun x => propext (h x)
  rw [← this]; exact hU

theorem lc_iff (X : TopSpace) (S : X.carrier → Prop) :
    IsLocallyClosed X S ↔ ∃ W : X.carrier → Prop,
      X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x) := by
  constructor
  · rintro ⟨U, C, hU, hC, h⟩
    refine ⟨U, hU, fun x hx => ((h x).1 hx).1, ?_⟩
    refine open_congr X ?_ (X.isOpen_inter _ _ hU hC)
    intro x; rw [h x]; tauto
  · rintro ⟨W, hW, hSW, hO⟩
    refine ⟨W, fun x => ¬ (W x ∧ ¬ S x), hW, ?_, ?_⟩
    · show X.IsOpen (fun x => ¬ ¬ (W x ∧ ¬ S x))
      exact open_congr X (fun x => not_not.symm) hO
    · intro x; constructor
      · intro hx; exact ⟨hSW x hx, fun h => h.2 hx⟩
      · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩

theorem lc_pull (X Y : TopSpace) (f : ContMap X Y) (T : Y.carrier → Prop)
    (hT : IsLocallyClosed Y T) : IsLocallyClosed X (fun x => T (f.fn x)) := by
  obtain ⟨U, C, hU, hC, h⟩ := hT
  exact ⟨fun x => U (f.fn x), fun x => C (f.fn x), f.isOpen_preimage U hU,
    f.isOpen_preimage (fun y => ¬ C y) hC, fun x => h (f.fn x)⟩

theorem part_one (X : TopSpace) (S : X.carrier → Prop) :
      (IsClosed X S → IsLocallyClosed X S) ∧
      (IsLocallyClosed X S ↔
        ∃ W : X.carrier → Prop,
          X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x)) ∧
      (∀ (ι : Type) (W : ι → X.carrier → Prop),
        (∀ i, X.IsOpen (W i)) →
        (∀ x, S x → ∃ i, W i x) →
        (∀ i, X.IsOpen (fun x => W i x ∧ ¬ S x)) →
        IsLocallyClosed X S) ∧
      (∀ (Y : TopSpace) (f : ContMap X Y) (T : Y.carrier → Prop),
        IsLocallyClosed Y T → IsLocallyClosed X (fun x => T (f.fn x))) := by
  refine ⟨?_, lc_iff X S, ?_, fun Y f T hT => lc_pull X Y f T hT⟩
  · intro hS
    exact ⟨fun _ => True, S, X.isOpen_univ, hS, fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
  · intro ι W hW hS hD
    rw [lc_iff]
    refine ⟨fun x => ∃ i, W i x, ?_, hS, ?_⟩
    · refine open_congr X ?_ (X.isOpen_sUnion (fun U => ∃ i, U = W i) ?_)
      · intro x; constructor
        · rintro ⟨U, ⟨i, rfl⟩, hx⟩; exact ⟨i, hx⟩
        · rintro ⟨i, hx⟩; exact ⟨W i, ⟨i, rfl⟩, hx⟩
      · rintro U ⟨i, rfl⟩; exact hW i
    · refine open_congr X ?_ (X.isOpen_sUnion (fun U => ∃ i, U = fun x => W i x ∧ ¬ S x) ?_)
      · intro x; constructor
        · rintro ⟨U, ⟨i, rfl⟩, hx⟩; exact ⟨⟨i, hx.1⟩, hx.2⟩
        · rintro ⟨⟨i, hx⟩, hn⟩; exact ⟨_, ⟨i, rfl⟩, hx, hn⟩
      · rintro U ⟨i, rfl⟩; exact hD i

def discT (α : Type) : TopSpace where
  carrier := α
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_empty := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

def indT : TopSpace where
  carrier := Bool × Bool
  IsOpen := fun W => (∀ p, ¬ W p) ∨ (∀ p, W p)
  isOpen_univ := Or.inr fun _ => trivial
  isOpen_empty := Or.inl fun _ h => h
  isOpen_inter := by
    intro U V hU hV
    rcases hU with hU | hU
    · exact Or.inl fun p h => hU p h.1
    rcases hV with hV | hV
    · exact Or.inl fun p h => hV p h.2
    · exact Or.inr fun p => ⟨hU p, hV p⟩
  isOpen_sUnion := by
    intro F hF
    by_cases h1 : ∃ U, F U ∧ ∀ p, U p
    · obtain ⟨U, hU, hU'⟩ := h1
      exact Or.inr fun p => ⟨U, hU, hU' p⟩
    · refine Or.inl ?_
      rintro p ⟨U, hU, hp⟩
      rcases hF U hU with h | h
      · exact h p hp
      · exact h1 ⟨U, hU, h⟩

def diagT : TopSpace where
  carrier := Bool × Bool
  IsOpen := fun W => (∀ p, ¬ W p) ∨ (∀ p, W p ↔ p.1 = p.2) ∨ (∀ p, W p)
  isOpen_univ := Or.inr (Or.inr fun _ => trivial)
  isOpen_empty := Or.inl fun _ h => h
  isOpen_inter := by
    intro U V hU hV
    rcases hU with hU | hU | hU
    · exact Or.inl fun p h => hU p h.1
    · rcases hV with hV | hV | hV
      · exact Or.inl fun p h => hV p h.2
      · exact Or.inr (Or.inl fun p => by show U p ∧ V p ↔ _; rw [hU p, hV p]; tauto)
      · exact Or.inr (Or.inl fun p => by show U p ∧ V p ↔ _; rw [hU p]; exact ⟨fun h => h.1, fun h => ⟨h, hV p⟩⟩)
    · rcases hV with hV | hV | hV
      · exact Or.inl fun p h => hV p h.2
      · exact Or.inr (Or.inl fun p => by show U p ∧ V p ↔ _; rw [hV p]; exact ⟨fun h => h.2, fun h => ⟨hU p, h⟩⟩)
      · exact Or.inr (Or.inr fun p => ⟨hU p, hV p⟩)
  isOpen_sUnion := by
    intro F hF
    by_cases h1 : ∃ U, F U ∧ ∀ p, U p
    · obtain ⟨U, hU, hU'⟩ := h1
      exact Or.inr (Or.inr fun p => ⟨U, hU, hU' p⟩)
    by_cases h2 : ∃ U, F U ∧ ∀ p, U p ↔ p.1 = p.2
    · obtain ⟨V, hV, hV'⟩ := h2
      refine Or.inr (Or.inl fun p => ⟨?_, fun h => ⟨V, hV, (hV' p).2 h⟩⟩)
      rintro ⟨U, hU, hp⟩
      rcases hF U hU with h | h | h
      · exact absurd hp (h p)
      · exact (h p).1 hp
      · exact absurd ⟨U, hU, h⟩ h1
    · refine Or.inl ?_
      rintro p ⟨U, hU, hp⟩
      rcases hF U hU with h | h | h
      · exact h p hp
      · exact h2 ⟨U, hU, h⟩
      · exact h1 ⟨U, hU, h⟩


def P1 : AlgSpacePres where
  U := discT Bool
  UxU := discT (Bool × Bool)
  carrier_eq := rfl
  rel := fun p => p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

def P2 : AlgSpacePres where
  U := discT Bool
  UxU := diagT
  carrier_eq := rfl
  rel := fun p => p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

def P3 : AlgSpacePres where
  U := discT Bool
  UxU := indT
  carrier_eq := rfl
  rel := fun p => p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

theorem p1_sep : IsSeparated P1 ∧ IsLocallySeparated P1 ∧
      ∃ x y : P1.U.carrier, x ≠ y ∧ ¬ P1.rel (P1.carrier_eq.mpr (x, y)) := by
  refine ⟨trivial, ⟨fun _ => True, P1.rel, trivial, trivial,
    fun p => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩, true, false, fun h => Bool.noConfusion h, ?_⟩
  show ¬ (true = false)
  decide

theorem p2_sep : IsLocallySeparated P2 ∧ ¬ IsSeparated P2 := by
  refine ⟨⟨P2.rel, fun _ => True, Or.inr (Or.inl fun p => Iff.rfl), Or.inl fun _ h => h trivial,
    fun p => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩, ?_⟩
  intro h
  change (∀ p : Bool × Bool, ¬ ¬ p.1 = p.2) ∨ (∀ p : Bool × Bool, ¬ p.1 = p.2 ↔ p.1 = p.2) ∨
    (∀ p : Bool × Bool, ¬ p.1 = p.2) at h
  rcases h with h | h | h
  · exact h (true, false) (by decide)
  · exact absurd ((h (true, false)).1 (by decide)) (by decide)
  · exact h (true, true) rfl

theorem p3_sep : ¬ IsLocallySeparated P3 := by
  rintro ⟨U, C, hU, hC, h⟩
  change (∀ p, ¬ U p) ∨ (∀ p, U p) at hU
  change (∀ p, ¬ ¬ C p) ∨ (∀ p, ¬ C p) at hC
  have htt := (h (true, true)).1 rfl
  have hU' : ∀ p, U p := by
    rcases hU with hU | hU
    · exact absurd htt.1 (hU _)
    · exact hU
  have hC' : ∀ p, ¬ ¬ C p := by
    rcases hC with hC | hC
    · exact hC
    · exact absurd htt.2 (hC _)
  have := (h (true, false)).2 ⟨hU' _, not_not.mp (hC' _)⟩
  exact Bool.noConfusion (this : true = false)

end OMA.X513076

theorem OMA.solution : type_of% @OMA.S_mo_513076.main := by
  refine ⟨fun X S => OMA.X513076.part_one X S, ?_, ⟨_, OMA.X513076.p1_sep⟩,
    ⟨_, OMA.X513076.p2_sep⟩, ⟨_, OMA.X513076.p3_sep⟩⟩
  intro P
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨U, C, hU, hC, h⟩ x
    exact ⟨fun y => U (P.carrier_eq.mpr (x, y)), fun y => C (P.carrier_eq.mpr (x, y)),
      P.slice_open x U hU, P.slice_open x (fun p => ¬ C p) hC, fun y => h _⟩
  · intro hP T fg
    exact OMA.X513076.lc_pull T P.UxU fg P.rel hP
  · intro W C _ hC h hCW
    unfold OMA.S_mo_513076.IsSeparated OMA.S_mo_513076.IsClosed
    refine OMA.X513076.open_congr P.UxU ?_ hC
    intro p; rw [h p]; exact ⟨fun h1 h2 => h1 h2.2, fun h1 h2 => h1 ⟨hCW p h2, h2⟩⟩
