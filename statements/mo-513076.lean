import Mathlib.Logic.Basic

/-!
# Locally separated algebraic spaces (MO 513076)

Formalization of the structural properties and separation hierarchy of locally
separated algebraic spaces (algebraic spaces whose diagonal `Delta_F : F -> F x F`,
equivalently the presenting etale equivalence relation `R <= U x_S U`, is a
locally closed immersion):

1. **Topological characterization of locally closed subsets**:
   - Every closed subset is locally closed (separated implies locally separated).
   - Open-neighborhood criterion: `S` is locally closed iff `S` is closed inside
     some open neighborhood `W` (`S <= W` with `W` and `W \ S` open).
   - Zariski-local cover criterion (why every scheme is locally separated): if
     an open family `{W_i}` covers `S` and `S ∩ W_i` is closed in `W_i` for
     every `i`, then `S` is locally closed.
   - Pullback permanence: preimages of locally closed subsets along continuous
     maps are locally closed.
2. **Structural consequences for locally separated algebraic spaces**:
   - Equivalence classes (fibers `[x]_R <= U`) of a locally separated
     presentation are locally closed in `U`.
   - Coincidence / equalizer loci `Eq_R(f, g) = {t | (f t, g t) ∈ R}` are
     locally closed in `T` for every continuous pair map `T -> U x_S U`.
   - Upgrade to separatedness: if `R = W ∩ C` with `C <= W`, then `R` is closed.
3. **Strict 3-tier separation hierarchy witnesses**:
   - Separated (`IsClosed R`, nontrivial discrete space on `Bool`).
   - Locally separated but NOT separated (3-point line-with-two-origins model).
   - NOT locally separated (`Sierp x Sierp` diagonal).
-/

namespace OMA.S_mo_513076

/-- Concrete topological space structure. -/
structure TopSpace where
  carrier : Type
  IsOpen : (carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_empty : IsOpen (fun _ => False)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (carrier → Prop) → Prop),
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- Continuous map between concrete topological spaces. -/
structure ContMap (X Y : TopSpace) where
  fn : X.carrier → Y.carrier
  isOpen_preimage : ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (fn x))

/-- A subset `C` is closed if its complement is open. -/
def IsClosed (X : TopSpace) (C : X.carrier → Prop) : Prop :=
  X.IsOpen (fun x => ¬ C x)

/-- A subset `S` is locally closed if it is the intersection of an open subset
    and a closed subset. -/
def IsLocallyClosed (X : TopSpace) (S : X.carrier → Prop) : Prop :=
  ∃ (U C : X.carrier → Prop),
    X.IsOpen U ∧ IsClosed X C ∧ ∀ x, S x ↔ (U x ∧ C x)

/-- Algebraic-space presentation `R <= U x_S U`: a chart `U`, a topology `UxU`
    on `U x U` (modeling the scheme/fiber-product topology on `U x_S U`) with
    continuous slices `y ↦ (x, y)`, and an equivalence relation `rel` on `U`. -/
structure AlgSpacePres where
  U : TopSpace
  UxU : TopSpace
  carrier_eq : UxU.carrier = (U.carrier × U.carrier)
  rel : UxU.carrier → Prop
  rel_refl : ∀ x : U.carrier, rel (carrier_eq.mpr (x, x))
  rel_symm : ∀ x y : U.carrier,
    rel (carrier_eq.mpr (x, y)) → rel (carrier_eq.mpr (y, x))
  rel_trans : ∀ x y z : U.carrier,
    rel (carrier_eq.mpr (x, y)) → rel (carrier_eq.mpr (y, z)) →
    rel (carrier_eq.mpr (x, z))
  slice_open : ∀ (x : U.carrier) (W : UxU.carrier → Prop),
    UxU.IsOpen W → U.IsOpen (fun y => W (carrier_eq.mpr (x, y)))

/-- Separated algebraic-space presentation (`R <= U x_S U` is closed). -/
def IsSeparated (P : AlgSpacePres) : Prop :=
  IsClosed P.UxU P.rel

/-- Locally separated algebraic-space presentation (`R <= U x_S U` is locally closed). -/
def IsLocallySeparated (P : AlgSpacePres) : Prop :=
  IsLocallyClosed P.UxU P.rel

/-- Main theorem for MO 513076:
    1. Fundamental characterization of locally closed subsets (closed ->
       locally closed, open-neighborhood criterion, Zariski-local open-cover
       criterion, and continuous pullback permanence).
    2. Structural consequences for locally separated algebraic-space
       presentations (locally closed fibers, locally closed coincidence loci,
       and upgrade to separatedness when `C <= W`).
    3. Strict 3-tier separation hierarchy witnesses:
       (a) nontrivial separated presentation,
       (b) locally separated but non-separated presentation (line with two origins),
       (c) non-locally-separated presentation. -/
theorem main :
    (∀ (X : TopSpace) (S : X.carrier → Prop),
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
        IsLocallyClosed Y T → IsLocallyClosed X (fun x => T (f.fn x)))) ∧
    (∀ (P : AlgSpacePres),
      (IsLocallySeparated P →
        ∀ x : P.U.carrier, IsLocallyClosed P.U (fun y => P.rel (P.carrier_eq.mpr (x, y)))) ∧
      (IsLocallySeparated P →
        ∀ (T : TopSpace) (fg : ContMap T P.UxU),
          IsLocallyClosed T (fun t => P.rel (fg.fn t))) ∧
      (∀ (W C : P.UxU.carrier → Prop),
        P.UxU.IsOpen W → IsClosed P.UxU C →
        (∀ p, P.rel p ↔ (W p ∧ C p)) →
        (∀ p, C p → W p) →
        IsSeparated P)) ∧
    (∃ P : AlgSpacePres,
      IsSeparated P ∧ IsLocallySeparated P ∧
      ∃ x y : P.U.carrier, x ≠ y ∧ ¬ P.rel (P.carrier_eq.mpr (x, y))) ∧
    (∃ P : AlgSpacePres,
      IsLocallySeparated P ∧ ¬ IsSeparated P) ∧
    (∃ P : AlgSpacePres,
      ¬ IsLocallySeparated P) := by
  sorry

end OMA.S_mo_513076
