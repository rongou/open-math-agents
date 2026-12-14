import Mathlib.Order.CompleteBooleanAlgebra

/-!
# MathOverflow 114427: Relations on partial orders and forcing equivalence

We formalize the five forcing-strength relations `◁₁, ◁₂, ◁₃, ◁₄, ◁₅` and forcing equivalence `~`
on forcing notions (represented by their regular open completions, i.e., nontrivial complete
Boolean algebras in `Type`).

- `Rel1 Q P` (`Q ◁₁ P`): every `P`-extension contains a `Q`-extension, equivalently there exists
  a complete Boolean homomorphism `Q → P`.
- `Rel2 Q P` (`Q ◁₂ P`): every `P`-extension contains a `Q`-extension meeting any given nonzero
  condition `q ∈ Q`, equivalently for every `q ≠ ⊥` there is a complete Boolean homomorphism
  `f : Q → P` with `f q = ⊤`.
- `Rel3 Q P` (`Q ◁₃ P`): every `Q`-extension is contained in a `P`-extension, equivalently densely
  many cones of `Q` completely embed into cones of `P`.
- `Rel4 Q P` (`Q ◁₄ P`): `Q` completely embeds into `P` (there exists an injective complete
  Boolean homomorphism `Q → P`).
- `Rel5 Q P` (`Q ◁₅ P`): every `Q`-extension equals a `P`-extension, equivalently densely many
  cones of `Q` are completely isomorphic to cones of `P`.
- `ForcingEquiv Q P` (`Q ~ P`): `Rel5 Q P ∧ Rel5 P Q`.

The main theorem settles both Question 1 (antisymmetry up to forcing equivalence and preorder
properties of all five relations, including homogeneity-reflexivity of `Rel2` and incomparability
of `Rel5`) and Question 2 (the complete classification of all 20 ordered pairwise implications
and non-implications among `Rel1`–`Rel5`).
-/

namespace OMA.S_mo_114427

/-- A forcing notion represented by its regular open completion: a nontrivial complete Boolean
algebra in `Type`. -/
structure ForcingAlgebra where
  carrier : Type
  cba : CompleteBooleanAlgebra carrier
  nontrivial : Nontrivial carrier

instance (B : ForcingAlgebra) : CompleteBooleanAlgebra B.carrier := B.cba
instance (B : ForcingAlgebra) : Nontrivial B.carrier := B.nontrivial

/-- A complete Boolean algebra homomorphism between forcing algebras. -/
structure CompleteBoolHom (Q P : ForcingAlgebra) where
  toFun : Q.carrier → P.carrier
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_compl' : ∀ x, toFun xᶜ = (toFun x)ᶜ
  map_sSup' : ∀ S : Set Q.carrier, toFun (sSup S) = sSup (toFun '' S)

/-- A complete Boolean algebra isomorphism between forcing algebras. -/
structure CompleteBoolIso (Q P : ForcingAlgebra) where
  toHom : CompleteBoolHom Q P
  invHom : CompleteBoolHom P Q
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- The relativized complete Boolean algebra (cone) `B ↾ b = {x : B // x ≤ b}` below a nonzero
condition `b ≠ ⊥`. -/
def Cone (B : ForcingAlgebra) (b : B.carrier) (hb : b ≠ ⊥) : ForcingAlgebra where
  carrier := {x : B.carrier // x ≤ b}
  cba :=
    { le := fun x y => x.1 ≤ y.1
      lt := fun x y => x.1 ≤ y.1 ∧ ¬ y.1 ≤ x.1
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun _ => le_rfl
      le_trans := fun _ _ _ => le_trans
      le_antisymm := fun _ _ h1 h2 => Subtype.ext (le_antisymm h1 h2)
      sup := fun x y => ⟨x.1 ⊔ y.1, sup_le x.2 y.2⟩
      le_sup_left := fun _ _ => le_sup_left
      le_sup_right := fun _ _ => le_sup_right
      sup_le := fun _ _ _ => sup_le
      inf := fun x y => ⟨x.1 ⊓ y.1, le_trans inf_le_left x.2⟩
      inf_le_left := fun _ _ => inf_le_left
      inf_le_right := fun _ _ => inf_le_right
      le_inf := fun _ _ _ => le_inf
      sSup := fun S => ⟨sSup (Subtype.val '' S), sSup_le fun _ hx => by
        rcases hx with ⟨y, _, rfl⟩; exact y.2⟩
      isLUB_sSup := fun S =>
        ⟨fun x hx => le_sSup ⟨x, hx, rfl⟩,
         fun z hz => sSup_le fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact hz hx⟩
      sInf := fun S => ⟨b ⊓ sInf (Subtype.val '' S), inf_le_left⟩
      isGLB_sInf := fun S =>
        ⟨fun x hx => show b ⊓ sInf (Subtype.val '' S) ≤ x.1 from le_trans inf_le_right (sInf_le ⟨x, hx, rfl⟩),
         fun z hz => le_inf z.2 (le_sInf fun _ hy => by rcases hy with ⟨x, hx, rfl⟩; exact hz hx)⟩
      top := ⟨b, le_rfl⟩
      le_top := fun x => x.2
      bot := ⟨⊥, bot_le⟩
      bot_le := fun _ => bot_le
      le_sup_inf := fun x y z => le_sup_inf (x := x.1) (y := y.1) (z := z.1)
      compl := fun x => ⟨b ⊓ x.1ᶜ, inf_le_left⟩
      inf_compl_le_bot := fun x =>
        le_trans (inf_le_inf_left x.1 inf_le_right) (BooleanAlgebra.inf_compl_le_bot x.1)
      top_le_sup_compl := fun x => by
        show b ≤ x.1 ⊔ (b ⊓ x.1ᶜ)
        rw [sup_inf_left]
        exact le_inf (le_sup_of_le_right le_rfl) (le_trans le_top (BooleanAlgebra.top_le_sup_compl x.1)) }
  nontrivial := ⟨⟨⟨⊥, bot_le⟩, ⟨b, le_rfl⟩, fun h => hb (congrArg Subtype.val h).symm⟩⟩

/-- `Q ◁₁ P`: every `P`-extension contains a `Q`-extension (there exists a complete Boolean
homomorphism `Q → P`). -/
def Rel1 (Q P : ForcingAlgebra) : Prop :=
  Nonempty (CompleteBoolHom Q P)

/-- `Q ◁₂ P`: every `P`-extension contains a `Q`-extension meeting any nonzero condition `q ∈ Q`. -/
def Rel2 (Q P : ForcingAlgebra) : Prop :=
  ∀ q : Q.carrier, q ≠ ⊥ → ∃ f : CompleteBoolHom Q P, f.toFun q = ⊤

/-- `Q ◁₃ P`: every `Q`-extension is contained in a `P`-extension (densely many cones of `Q`
completely embed into cones of `P`). -/
def Rel3 (Q P : ForcingAlgebra) : Prop :=
  ∀ q : Q.carrier, q ≠ ⊥ →
    ∃ (q' : Q.carrier) (hq' : q' ≠ ⊥), q' ≤ q ∧
      ∃ (p : P.carrier) (hp : p ≠ ⊥) (f : CompleteBoolHom (Cone Q q' hq') (Cone P p hp)),
        Function.Injective f.toFun

/-- `Q ◁₄ P`: `Q` completely embeds into `P`. -/
def Rel4 (Q P : ForcingAlgebra) : Prop :=
  ∃ f : CompleteBoolHom Q P, Function.Injective f.toFun

/-- `Q ◁₅ P`: every `Q`-extension equals a `P`-extension (densely many cones of `Q` are
completely isomorphic to cones of `P`). -/
def Rel5 (Q P : ForcingAlgebra) : Prop :=
  ∀ q : Q.carrier, q ≠ ⊥ →
    ∃ (q' : Q.carrier) (hq' : q' ≠ ⊥), q' ≤ q ∧
      ∃ (p : P.carrier) (hp : p ≠ ⊥), Nonempty (CompleteBoolIso (Cone Q q' hq') (Cone P p hp))

/-- Forcing equivalence `Q ~ P`: every `Q`-extension equals a `P`-extension and vice versa. -/
def ForcingEquiv (Q P : ForcingAlgebra) : Prop :=
  Rel5 Q P ∧ Rel5 P Q

/-- A forcing algebra is homogeneous if every nonzero cone is completely isomorphic to the whole
algebra. -/
def IsHomogeneous (P : ForcingAlgebra) : Prop :=
  ∀ (p : P.carrier) (hp : p ≠ ⊥), Nonempty (CompleteBoolIso (Cone P p hp) P)

/-- Complete characterization of antisymmetry, preorder properties, and all 20 pairwise
implications among the five forcing relations `Rel1`–`Rel5`. -/
theorem main :
    -- (1) Preorder properties of Rel1, Rel3, Rel4, Rel5 and forcing equivalence
    ((∀ P, Rel1 P P) ∧ (∀ A B C, Rel1 A B → Rel1 B C → Rel1 A C)) ∧
    ((∀ P, Rel3 P P) ∧ (∀ A B C, Rel3 A B → Rel3 B C → Rel3 A C)) ∧
    ((∀ P, Rel4 P P) ∧ (∀ A B C, Rel4 A B → Rel4 B C → Rel4 A C)) ∧
    ((∀ P, Rel5 P P) ∧ (∀ A B C, Rel5 A B → Rel5 B C → Rel5 A C)) ∧
    -- (2) Rel2 is transitive, not reflexive in general, but reflexive on homogeneous algebras
    ((∀ A B C, Rel2 A B → Rel2 B C → Rel2 A C) ∧
     (¬ ∀ P, Rel2 P P) ∧
     (∀ P, IsHomogeneous P → Rel2 P P)) ∧
    -- (3) Antisymmetry up to ForcingEquiv: holds for Rel5, fails for Rel1, Rel3, Rel4
    ((∀ Q P, Rel5 Q P → Rel5 P Q → ForcingEquiv Q P) ∧
     (¬ ∀ Q P, Rel1 Q P → Rel1 P Q → ForcingEquiv Q P) ∧
     (¬ ∀ Q P, Rel3 Q P → Rel3 P Q → ForcingEquiv Q P) ∧
     (¬ ∀ Q P, Rel4 Q P → Rel4 P Q → ForcingEquiv Q P) ∧
     (∃ Q P, Rel4 Q P ∧ ¬ Rel5 Q P ∧ ¬ Rel5 P Q)) ∧
    -- (4) All 5 valid pairwise implications among Rel1–Rel5
    ((∀ Q P, Rel5 Q P → Rel3 Q P) ∧
     (∀ Q P, Rel4 Q P → Rel1 Q P) ∧
     (∀ Q P, Rel4 Q P → Rel3 Q P) ∧
     (∀ Q P, Rel2 Q P → Rel1 Q P) ∧
     (∀ Q P, Rel2 Q P → Rel3 Q P)) ∧
    -- (5) All 15 invalid pairwise implications among Rel1–Rel5
    ((¬ ∀ Q P, Rel1 Q P → Rel2 Q P) ∧
     (¬ ∀ Q P, Rel1 Q P → Rel3 Q P) ∧
     (¬ ∀ Q P, Rel1 Q P → Rel4 Q P) ∧
     (¬ ∀ Q P, Rel1 Q P → Rel5 Q P) ∧
     (¬ ∀ Q P, Rel2 Q P → Rel4 Q P) ∧
     (¬ ∀ Q P, Rel2 Q P → Rel5 Q P) ∧
     (¬ ∀ Q P, Rel3 Q P → Rel1 Q P) ∧
     (¬ ∀ Q P, Rel3 Q P → Rel2 Q P) ∧
     (¬ ∀ Q P, Rel3 Q P → Rel4 Q P) ∧
     (¬ ∀ Q P, Rel3 Q P → Rel5 Q P) ∧
     (¬ ∀ Q P, Rel4 Q P → Rel2 Q P) ∧
     (¬ ∀ Q P, Rel4 Q P → Rel5 Q P) ∧
     (¬ ∀ Q P, Rel5 Q P → Rel1 Q P) ∧
     (¬ ∀ Q P, Rel5 Q P → Rel2 Q P) ∧
     (¬ ∀ Q P, Rel5 Q P → Rel4 Q P)) := by
  sorry

end OMA.S_mo_114427
