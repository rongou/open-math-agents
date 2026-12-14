import Mathlib.Init

namespace OMA.S_mo_230576

/-!
# Relative Local Compactness for Locales (mo-230576)

Reference: https://mathoverflow.net/questions/230576

We formalize frames, frame homomorphisms (opposite to locale morphisms), the classical
way-below relation, and the relative way-below relation `RelWayBelow f` associated with
a frame homomorphism `f : FrameHom FM FL` (as stated in `mo-230576`), together with
relative local compactness:
1. Structural order properties of `RelWayBelow f`: reflexivity bound (`a <= b`),
   sandwich monotonicity, closure under finite joins (`bot` and binary `sup`), and
   `f`-locality (descent along arbitrary joins of `f`-images).
2. Comparison with classical local compactness: `WayBelow FL a b -> RelWayBelow f a b`,
   and exact equivalence `RelWayBelow (terminalHom FL) a b <-> WayBelow FL a b` over the
   terminal locale `propFrame`, hence `IsRelLocallyCompact (terminalHom FL) <-> IsLocallyCompact FL`.
3. Functoriality under composition: `RelWayBelow (compHom f g) a b -> RelWayBelow f a b`.
4. Surjective frame homomorphisms (sublocale inclusions, including identities and
   locale diagonals): every surjective `f` satisfies `RelWayBelow f x x` for all `x`
   and is therefore relatively locally compact.
5. Finite locales: every element of a finite frame satisfies `WayBelow FL a a`, so every
   frame homomorphism into a finite frame (in particular, every morphism between finite
   locales) is relatively locally compact.
-/

/-- A frame (complete Heyting algebra / lattice of opens of a locale). -/
structure Frame (L : Type) where
  le : L → L → Prop
  bot : L
  top : L
  inf : L → L → L
  sup : L → L → L
  sSup : (L → Prop) → L
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le a b → le a c → le a (inf b c)
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  le_sSup : ∀ {S : L → Prop} {a}, S a → le a (sSup S)
  sSup_le : ∀ {S : L → Prop} {b}, (∀ a, S a → le a b) → le (sSup S) b
  inf_sSup_eq : ∀ (a : L) (S : L → Prop),
    inf a (sSup S) = sSup (fun z => ∃ s, S s ∧ z = inf a s)

/-- A frame homomorphism `FM -> FL` (corresponding to a locale morphism `X -> Y`). -/
structure FrameHom {M L : Type} (FM : Frame M) (FL : Frame L) where
  toFun : M → L
  map_top : toFun FM.top = FL.top
  map_inf : ∀ u v, toFun (FM.inf u v) = FL.inf (toFun u) (toFun v)
  map_sSup : ∀ S : M → Prop,
    toFun (FM.sSup S) = FL.sSup (fun y => ∃ u, S u ∧ y = toFun u)

/-- Composition of frame homomorphisms. -/
def compHom {N M L : Type} {FN : Frame N} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (g : FrameHom FN FM) : FrameHom FN FL where
  toFun u := f.toFun (g.toFun u)
  map_top := by rw [g.map_top, f.map_top]
  map_inf u v := by rw [g.map_inf, f.map_inf]
  map_sSup S := by
    rw [g.map_sSup, f.map_sSup]
    apply FL.le_antisymm
    · apply FL.sSup_le
      rintro y ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact FL.le_sSup ⟨u, hu, rfl⟩
    · apply FL.sSup_le
      rintro y ⟨u, hu, rfl⟩
      exact FL.le_sSup ⟨g.toFun u, ⟨u, hu, rfl⟩, rfl⟩

/-- The frame of opens of the terminal locale (truth values `Prop`). -/
def propFrame : Frame Prop where
  le p q := p → q
  bot := False
  top := True
  inf p q := p ∧ q
  sup p q := p ∨ q
  sSup S := ∃ p, S p ∧ p
  le_refl _ h := h
  le_trans h₁ h₂ hp := h₂ (h₁ hp)
  le_antisymm h₁ h₂ := propext ⟨h₁, h₂⟩
  bot_le _ h := False.elim h
  le_top _ _ := trivial
  inf_le_left _ _ h := h.1
  inf_le_right _ _ h := h.2
  le_inf h₁ h₂ ha := ⟨h₁ ha, h₂ ha⟩
  le_sup_left _ _ h := Or.inl h
  le_sup_right _ _ h := Or.inr h
  sup_le h₁ h₂ h := h.elim h₁ h₂
  le_sSup hS ha := ⟨_, hS, ha⟩
  sSup_le hS := fun ⟨_, hu, ha⟩ => hS _ hu ha
  inf_sSup_eq a S := by
    apply propext
    constructor
    · rintro ⟨ha, s, hS, hs⟩
      exact ⟨a ∧ s, ⟨s, hS, rfl⟩, ha, hs⟩
    · rintro ⟨_, ⟨s, hS, rfl⟩, ha, hs⟩
      exact ⟨ha, s, hS, hs⟩

/-- The canonical frame homomorphism from `propFrame` to any frame `FL`
(corresponding to the unique locale morphism `X -> 1`). -/
def terminalHom {L : Type} (FL : Frame L) : FrameHom propFrame FL where
  toFun p := FL.sSup (fun y => p ∧ y = FL.top)
  map_top := by
    apply FL.le_antisymm
    · exact FL.le_top _
    · exact FL.le_sSup ⟨trivial, rfl⟩
  map_inf u v := by
    apply FL.le_antisymm
    · apply FL.sSup_le
      rintro y ⟨⟨hu, hv⟩, rfl⟩
      exact FL.le_inf (FL.le_sSup ⟨hu, rfl⟩) (FL.le_sSup ⟨hv, rfl⟩)
    · rw [FL.inf_sSup_eq]
      apply FL.sSup_le
      rintro z ⟨s, ⟨hv, rfl⟩, rfl⟩
      apply FL.le_trans (FL.inf_le_left _ _)
      apply FL.sSup_le
      rintro y ⟨hu, rfl⟩
      exact FL.le_sSup ⟨⟨hu, hv⟩, rfl⟩
  map_sSup S := by
    apply FL.le_antisymm
    · apply FL.sSup_le
      rintro y ⟨⟨u, hu, hud⟩, rfl⟩
      exact FL.le_trans (FL.le_sSup ⟨hud, rfl⟩) (FL.le_sSup ⟨u, hu, rfl⟩)
    · apply FL.sSup_le
      rintro y ⟨u, hu, rfl⟩
      apply FL.sSup_le
      rintro z ⟨hud, rfl⟩
      exact FL.le_sSup ⟨⟨u, hu, hud⟩, rfl⟩

/-- An ideal of a frame: downward closed, contains `bot`, and closed under binary joins. -/
def IsIdeal {L : Type} (F : Frame L) (I : L → Prop) : Prop :=
  I F.bot ∧
  (∀ {a b}, F.le a b → I b → I a) ∧
  (∀ {a b}, I a → I b → I (F.sup a b))

/-- An `f`-relative ideal (saturated under joins of `f`-images restricted by `x`),
as defined in `mo-230576`. -/
def IsRelIdeal {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (I : L → Prop) : Prop :=
  IsIdeal FL I ∧
  (∀ (x : L) (S : M → Prop),
    (∀ u, S u → I (FL.inf x (f.toFun u))) →
    I (FL.inf x (FL.sSup (fun y => ∃ u, S u ∧ y = f.toFun u))))

/-- Classical way-below relation `a << b` in a frame. -/
def WayBelow {L : Type} (F : Frame L) (a b : L) : Prop :=
  ∀ I : L → Prop, IsIdeal F I → F.le b (F.sSup I) → I a

/-- Relative way-below relation `a <<_f b` over `f : FrameHom FM FL`. -/
def RelWayBelow {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a b : L) : Prop :=
  ∀ I : L → Prop, IsRelIdeal f I → FL.le b (FL.sSup I) → I a

/-- Classical local compactness (continuity) of a frame. -/
def IsLocallyCompact {L : Type} (F : Frame L) : Prop :=
  ∀ b : L, b = F.sSup (fun a => WayBelow F a b)

/-- Relative local compactness of a frame homomorphism `f`. -/
def IsRelLocallyCompact {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) : Prop :=
  ∀ b : L, b = FL.sSup (fun a => RelWayBelow f a b)

/-- A frame with finitely many elements, witnessed by an exhaustive list. -/
def IsFiniteType (L : Type) : Prop :=
  ∃ elems : List L, ∀ x : L, x ∈ elems

theorem main :
    (∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL),
      (∀ a b, RelWayBelow f a b → FL.le a b) ∧
      (∀ a' a b b', FL.le a' a → RelWayBelow f a b → FL.le b b' → RelWayBelow f a' b') ∧
      (∀ b, RelWayBelow f FL.bot b) ∧
      (∀ a₁ a₂ b, RelWayBelow f a₁ b → RelWayBelow f a₂ b → RelWayBelow f (FL.sup a₁ a₂) b) ∧
      (∀ (x b : L) (S : M → Prop),
        (∀ u, S u → RelWayBelow f (FL.inf x (f.toFun u)) b) →
        RelWayBelow f (FL.inf x (f.toFun (FM.sSup S))) b)) ∧
    (∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (a b : L),
      WayBelow FL a b → RelWayBelow f a b) ∧
    (∀ {L : Type} (FL : Frame L),
      (∀ a b, RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b) ∧
      (IsRelLocallyCompact (terminalHom FL) ↔ IsLocallyCompact FL)) ∧
    (∀ {N M L : Type} {FN : Frame N} {FM : Frame M} {FL : Frame L}
      (f : FrameHom FM FL) (g : FrameHom FN FM) (a b : L),
      RelWayBelow (compHom f g) a b → RelWayBelow f a b) ∧
    (∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL),
      (∀ y : L, ∃ u : M, f.toFun u = y) →
      (∀ x : L, RelWayBelow f x x) ∧ IsRelLocallyCompact f) ∧
    (∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL),
      IsFiniteType L →
      (∀ x : L, WayBelow FL x x) ∧ IsLocallyCompact FL ∧ IsRelLocallyCompact f) := by
  sorry

end OMA.S_mo_230576
