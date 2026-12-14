import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# MathOverflow 248145: Elementary classes of groups

Following Osin, Day, von Neumann, and Chou, a class of groups `B` is **SQ-closed** if it is
closed under group isomorphism, taking subgroups, and taking quotients. The **elementary closure**
`ElemClosure B` is the minimal class of groups containing `B` and closed under isomorphism,
subgroups, quotients, group extensions, and directed unions of subgroups.

When `B = BaseFA` is the class of finite or abelian groups, `ElemClosure BaseFA` is the class
of elementary amenable groups. We formalize:
1. Closure-operator properties of `ElemClosure` (extensivity, monotonicity, idempotence, and
   SQ-closedness).
2. SQ-closedness of the classical base class `BaseFA` and of three natural non-trivial classes of
   amenable groups: nilpotent groups (`Group.IsNilpotent`), solvable groups (`Group.IsSolvable`),
   and locally finite groups (`IsLocallyFinite`).
3. Genuine separating witnesses showing that each of these three classes strictly extends `BaseFA`
   and that solvable and locally finite groups are incomparable:
   - `Multiplicative ℤ × DihedralGroup 4` is nilpotent, infinite, and non-abelian;
   - `Multiplicative ℤ × Equiv.Perm (Fin 3)` is solvable, non-nilpotent, infinite, and non-abelian;
   - `(ℕ → ℤˣ) × Equiv.Perm (Fin 3)` is locally finite, infinite, and non-abelian;
   - `Equiv.Perm (Fin 5)` is locally finite and non-solvable.
4. Every solvable (hence every nilpotent) group and every locally finite group lies in the
   elementary amenable class `ElemClosure BaseFA`.
5. Consequently, adjoining nilpotent, solvable, or locally finite groups to `BaseFA` leaves the
   elementary closure invariant.
-/

namespace OMA.S_mo_248145

/-- A class of groups is SQ-closed (Osin) if it is closed under group isomorphism, taking
subgroups, and taking quotients by normal subgroups. -/
def IsSQClosed (B : ∀ (G : Type) [Group G], Prop) : Prop :=
  (∀ {G H : Type} [Group G] [Group H], (G ≃* H) → B G → B H) ∧
  (∀ {G : Type} [Group G] (H : Subgroup G), B G → B H) ∧
  (∀ {G : Type} [Group G] (N : Subgroup G) [N.Normal], B G → B (G ⧸ N))

/-- Osin / Day–von Neumann–Chou elementary closure of a base class of groups `B`: the minimal
class containing `B` and closed under isomorphism, subgroups, quotients, extensions, and
directed unions of subgroups. -/
def ElemClosure (B : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] : Prop :=
  ∀ C : ∀ (H : Type) [Group H], Prop,
    (∀ (H : Type) [Group H], B H → C H) →
    (∀ (H K : Type) [Group H] [Group K], (H ≃* K) → C H → C K) →
    (∀ (H : Type) [Group H] (K : Subgroup H), C H → C K) →
    (∀ (H : Type) [Group H] (N : Subgroup H) [N.Normal], C H → C (H ⧸ N)) →
    (∀ (H : Type) [Group H] (N : Subgroup H) [N.Normal], C N → C (H ⧸ N) → C H) →
    (∀ (H : Type) [Group H] (ι : Type) [Nonempty ι] (F : ι → Subgroup H),
      Directed (· ≤ ·) F → (⨆ i, F i) = ⊤ → (∀ i, C (F i)) → C H) →
    C G

/-- The Day–von Neumann–Chou base class of finite or abelian groups. -/
def BaseFA (G : Type) [Group G] : Prop :=
  Finite G ∨ ∀ a b : G, a * b = b * a

/-- A group is locally finite if every finitely generated subgroup is finite. -/
def IsLocallyFinite (G : Type) [Group G] : Prop :=
  ∀ s : Finset G, Finite (Subgroup.closure (s : Set G))

theorem main :
    (∀ (B : ∀ (G : Type) [Group G], Prop),
      (∀ (G : Type) [Group G], B G → ElemClosure B G) ∧
      (∀ (G : Type) [Group G], ElemClosure (ElemClosure B) G ↔ ElemClosure B G) ∧
      IsSQClosed (ElemClosure B)) ∧
    (∀ (B₁ B₂ : ∀ (G : Type) [Group G], Prop),
      (∀ (G : Type) [Group G], B₁ G → B₂ G) →
      ∀ (G : Type) [Group G], ElemClosure B₁ G → ElemClosure B₂ G) ∧
    (IsSQClosed BaseFA ∧
      IsSQClosed (fun G _ => Group.IsNilpotent G) ∧
      IsSQClosed (fun G _ => Group.IsSolvable G) ∧
      IsSQClosed IsLocallyFinite) ∧
    ((Group.IsNilpotent (Multiplicative ℤ × DihedralGroup 4) ∧
        ¬ BaseFA (Multiplicative ℤ × DihedralGroup 4)) ∧
      (Group.IsSolvable (Multiplicative ℤ × Equiv.Perm (Fin 3)) ∧
        ¬ Group.IsNilpotent (Multiplicative ℤ × Equiv.Perm (Fin 3)) ∧
        ¬ BaseFA (Multiplicative ℤ × Equiv.Perm (Fin 3))) ∧
      (IsLocallyFinite ((ℕ → ℤˣ) × Equiv.Perm (Fin 3)) ∧
        ¬ BaseFA ((ℕ → ℤˣ) × Equiv.Perm (Fin 3))) ∧
      (IsLocallyFinite (Equiv.Perm (Fin 5)) ∧
        ¬ Group.IsSolvable (Equiv.Perm (Fin 5)))) ∧
    (∀ (G : Type) [Group G],
      (Group.IsSolvable G → ElemClosure BaseFA G) ∧
      (IsLocallyFinite G → ElemClosure BaseFA G)) ∧
    (∀ (G : Type) [Group G],
      (ElemClosure (fun H _ => BaseFA H ∨ Group.IsNilpotent H) G ↔ ElemClosure BaseFA G) ∧
      (ElemClosure (fun H _ => BaseFA H ∨ Group.IsSolvable H) G ↔ ElemClosure BaseFA G) ∧
      (ElemClosure (fun H _ => BaseFA H ∨ IsLocallyFinite H) G ↔ ElemClosure BaseFA G)) := by
  sorry

end OMA.S_mo_248145
