import Mathlib.Init

/-!
# Primary Decomposition for Noetherian Schemes (MO 322012)

Formalization of global primary decomposition of the zero ideal sheaf on a
Noetherian scheme (EGA IV, §3; Bourbaki, *Commutative Algebra*, Ch. IV, §2):

Given a Noetherian scheme `X` with finite set of associated points
`Ass(O_X) = {x₁, ..., xₙ}`:
1. **Existence & Affine Compatibility**: There exist quasicoherent ideal sheaves
   `I₁, ..., Iₙ ⊆ O_X` such that `I₁ ∩ ... ∩ Iₙ = 0` is a global minimal
   primary decomposition, and for every affine open `U ⊆ X`, excluding the
   components with `Iᵢ(U) = O_X(U)` yields a minimal primary decomposition of
   `(0)` on `U`.
2. **First Uniqueness Theorem**: The associated points of the primary components
   of any minimal primary decomposition of `0` are precisely `Ass(O_X)`.
3. **Second Uniqueness Theorem**: For every isolated (minimal) point
   `x ∈ Ass(O_X)`, the `x`-primary component is unique across all minimal
   primary decompositions of `0`.
-/

namespace OMA.S_mo_322012

/-- Duplicate-free predicate on a list. -/
def ListNoDup {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ListNoDup l

/-- Finite intersection (infimum) of a `Fin n`-indexed family in a bounded meet-semilattice. -/
def finInf {L : Type} (inf : L → L → L) (top : L) : {n : Nat} → (Fin n → L) → L
  | 0, _ => top
  | _ + 1, f => inf (finInf inf top (fun i => f i.castSucc)) (f (Fin.last _))

/-- Finite intersection of all entries `f i` satisfying a predicate `P i` (represented via
`DecidablePred`), omitting terms where `P i` fails by substituting `top`. -/
def finInfWhere {L : Type} (inf : L → L → L) (top : L) {n : Nat}
    (P : Fin n → Prop) [DecidablePred P] (f : Fin n → L) : L :=
  finInf inf top (fun i => if P i then f i else top)

/--
A Noetherian scheme together with its bounded lattice of quasicoherent ideal
sheaves `Ideal`, open subsets `Open` (including affine opens `IsAffine`),
associated points `Ass I J x` of subquotients `J / I`, specialization order
`specializes`, and stalk equality `locEq x I J` at `x ∈ X`.
-/
structure NoetherianScheme where
  Pt : Type
  Open : Type
  memOpen : Pt → Open → Prop
  IsAffine : Open → Prop
  /-- Bounded lattice of quasicoherent ideal sheaves of `O_X`. -/
  Ideal : Type
  le : Ideal → Ideal → Prop
  bot : Ideal
  top : Ideal
  inf : Ideal → Ideal → Ideal
  sup : Ideal → Ideal → Ideal
  le_refl : ∀ I, le I I
  le_trans : ∀ {I J K}, le I J → le J K → le I K
  le_antisymm : ∀ {I J}, le I J → le J I → I = J
  bot_le : ∀ I, le bot I
  le_top : ∀ I, le I top
  inf_le_left : ∀ I J, le (inf I J) I
  inf_le_right : ∀ I J, le (inf I J) J
  le_inf : ∀ {K I J}, le K I → le K J → le K (inf I J)
  le_sup_left : ∀ I J, le I (sup I J)
  le_sup_right : ∀ I J, le J (sup I J)
  sup_le : ∀ {I J K}, le I K → le J K → le (sup I J) K
  /-- Noetherian ascending chain condition on quasicoherent ideal sheaves. -/
  acc_max : ∀ P : Ideal → Prop, (∃ I, P I) →
    ∃ M, P M ∧ ∀ K, P K → le M K → K = M
  /-- Associated points `x ∈ Ass(J / I)` for `I ≤ J`. -/
  Ass : Ideal → Ideal → Pt → Prop
  ass_empty_iff_eq : ∀ {I J}, le I J → ((∀ x, ¬ Ass I J x) ↔ I = J)
  ass_mono_sub : ∀ {I K J x}, le I K → le K J → Ass I K x → Ass I J x
  ass_ses : ∀ {I K J x}, le I K → le K J → Ass I J x → Ass I K x ∨ Ass K J x
  ass_inf_embed : ∀ {I1 I2 J x}, le I1 J → le I2 J →
    Ass (inf I1 I2) J x → Ass I1 J x ∨ Ass I2 J x
  ass_inf_sup : ∀ {I J x}, Ass (inf I J) I x → Ass J (sup I J) x
  ass_witness_sub : ∀ {I J y}, le I J → Ass I J y →
    ∃ K, le I K ∧ le K J ∧ I ≠ K ∧ ∀ z, Ass I K z ↔ z = y
  /-- Finiteness of `Ass(O_X)` on a Noetherian scheme. -/
  assTopList : List Pt
  assTopList_nodup : ListNoDup assTopList
  assTopList_spec : ∀ x, x ∈ assTopList ↔ Ass bot top x
  /-- Equality of quasicoherent ideal sheaves on an open subset `U ⊆ X`. -/
  eqOn : Open → Ideal → Ideal → Prop
  eqOn_refl : ∀ U I, eqOn U I I
  eqOn_symm : ∀ {U I J}, eqOn U I J → eqOn U J I
  eqOn_trans : ∀ {U I J K}, eqOn U I J → eqOn U J K → eqOn U I K
  eqOn_inf : ∀ {U I1 J1 I2 J2}, eqOn U I1 J1 → eqOn U I2 J2 →
    eqOn U (inf I1 I2) (inf J1 J2)
  eqOn_iff_no_ass_in : ∀ {U I J}, le I J →
    (eqOn U I J ↔ ∀ x, memOpen x U → ¬ Ass I J x)
  /-- Specialization (`x ∈ closure {y}`) and stalk equality `I_x = J_x`. -/
  specializes : Pt → Pt → Prop
  specializes_refl : ∀ x, specializes x x
  locEq : Pt → Ideal → Ideal → Prop
  locEq_refl : ∀ x I, locEq x I I
  locEq_symm : ∀ {x I J}, locEq x I J → locEq x J I
  locEq_trans : ∀ {x I J K}, locEq x I J → locEq x J K → locEq x I K
  locEq_inf : ∀ {x I1 J1 I2 J2}, locEq x I1 J1 → locEq x I2 J2 →
    locEq x (inf I1 I2) (inf J1 J2)
  locEq_sup : ∀ {x I1 J1 I2 J2}, locEq x I1 J1 → locEq x I2 J2 →
    locEq x (sup I1 I2) (sup J1 J2)
  locEq_iff_no_ass_gen : ∀ {x I J}, le I J →
    (locEq x I J ↔ ∀ y, Ass I J y → ¬ specializes y x)

/-- A quasicoherent ideal sheaf `I ⊆ O_X` is `x`-primary if `Ass(O_X / I) = {x}`. -/
def IsPrimary (S : NoetherianScheme) (I : S.Ideal) (x : S.Pt) : Prop :=
  ∀ z, S.Ass I S.top z ↔ z = x

/-- A quasicoherent ideal sheaf `I` is `x`-primary on an open `U` if `x ∈ U` and
`Ass((O_X / I)|_U) = {x}`. -/
def IsPrimaryOn (S : NoetherianScheme) (U : S.Open) (I : S.Ideal) (x : S.Pt) : Prop :=
  S.memOpen x U ∧ ∀ z, S.memOpen z U → (S.Ass I S.top z ↔ z = x)

/-- A global minimal primary decomposition of `0 = bot` in `O_X`. -/
structure MinimalPrimaryDecomp (S : NoetherianScheme) where
  n : Nat
  ideals : Fin n → S.Ideal
  pts : Fin n → S.Pt
  primary : ∀ i, IsPrimary S (ideals i) (pts i)
  pts_inj : ∀ i j, pts i = pts j → i = j
  inf_eq_bot : finInf S.inf S.top ideals = S.bot
  irredundant : ∀ k : Fin n,
    finInfWhere S.inf S.top (fun i => i ≠ k) ideals ≠ S.bot

/-- An open restriction `(I_i|_U)` (excluding terms with `I_i|_U = O_U`) is a minimal
primary decomposition of `(0)` on `U`. -/
def IsMinimalPrimaryDecompOn (S : NoetherianScheme) (U : S.Open)
    {n : Nat} (ideals : Fin n → S.Ideal) (pts : Fin n → S.Pt) : Prop :=
  (∀ i, S.eqOn U (ideals i) S.top ↔ ¬ S.memOpen (pts i) U) ∧
  (∀ i, ¬ S.eqOn U (ideals i) S.top → IsPrimaryOn S U (ideals i) (pts i)) ∧
  (∀ i j, ¬ S.eqOn U (ideals i) S.top → ¬ S.eqOn U (ideals j) S.top →
    pts i = pts j → i = j) ∧
  S.eqOn U (finInf S.inf S.top ideals) S.bot ∧
  (∀ k : Fin n, ¬ S.eqOn U (ideals k) S.top →
    ¬ S.eqOn U (finInfWhere S.inf S.top (fun i => i ≠ k) ideals) S.bot)

/-- A point `x ∈ Ass(O_X)` is isolated (minimal) if no other associated point
specializes to `x`. -/
def IsIsolatedAss (S : NoetherianScheme) (x : S.Pt) : Prop :=
  S.Ass S.bot S.top x ∧ ∀ y, S.Ass S.bot S.top y → S.specializes y x → y = x

/--
**Main Theorem (MO 322012 / Global Primary Decomposition for Noetherian Schemes)**:
For every Noetherian scheme `S`:
1. There exists a global minimal primary decomposition `D : MinimalPrimaryDecomp S`
   such that for every affine open `U` of `S`, excluding the trivial terms
   `I_i(U) = O_X(U)` produces a minimal primary decomposition of `(0)` on `U`.
2. (First Uniqueness) For any `D : MinimalPrimaryDecomp S`, the set of associated
   points `{D.pts i}` coincides with `Ass(O_X)`.
3. (Second Uniqueness) For any isolated `x ∈ Ass(O_X)` and any two minimal primary
   decompositions `D₁, D₂ : MinimalPrimaryDecomp S`, their `x`-primary components
   are equal.
-/
theorem main :
    ∀ (S : NoetherianScheme),
      (∃ D : MinimalPrimaryDecomp S,
        ∀ U : S.Open, S.IsAffine U → IsMinimalPrimaryDecompOn S U D.ideals D.pts) ∧
      (∀ D : MinimalPrimaryDecomp S, ∀ x : S.Pt,
        (∃ i : Fin D.n, D.pts i = x) ↔ S.Ass S.bot S.top x) ∧
      (∀ (x : S.Pt), IsIsolatedAss S x →
        ∀ (D1 D2 : MinimalPrimaryDecomp S) (i1 : Fin D1.n) (i2 : Fin D2.n),
          D1.pts i1 = x → D2.pts i2 = x → D1.ideals i1 = D2.ideals i2) := by
  sorry

end OMA.S_mo_322012
