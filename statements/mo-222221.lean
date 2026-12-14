import Mathlib.Logic.Basic

/-!
# Relation between ramification locus of a tower and of its constant field extension (MO 222221)

Formalization of Stichtenoth (*Algebraic Function Fields and Codes*, 2nd ed.,
Remark 7.2.22) for a step `F_i -> F_{i+1}` of a tower of algebraic function
fields over a finite field `F_q` and its constant field extension
`F'_i = F_i L -> F'_{i+1} = F_{i+1} L` (`L / F_q` algebraic, hence Galois):

1. **Diamond ramification equality**: From tower multiplicativity of
   ramification indices `e(P'/P) * e(P'_1/P') = e(P_1/P) * e(P'_1/P_1)` and
   unramifiedness of constant field extensions (`e(P'/P) = e(P'_1/P_1) = 1`),
   every place `P'_1` of `F'_{i+1}` satisfies `e(P'_1/P') = e(P_1/P)`.
2. **Existential equivalence (without Galois)**: A place `P` of `F_i` ramifies
   in `F_{i+1}/F_i` iff there exists at least one place `P'` of `F'_i` over `P`
   that ramifies in `F'_{i+1}/F'_i`.
3. **Galois uniformity & Stichtenoth's equivalence**: Because `L / F_q` is
   Galois, `Gal(L / F_q)` acts equivariantly on places preserving ramification
   indices and transitively on the fiber over `P`. Hence all places `P'` over
   `P` share the exact same ramification index spectrum, and `P` ramifies in
   `F_{i+1}/F_i` iff EVERY place `P'` over `P` ramifies in `F'_{i+1}/F'_i`.
4. **Resolution of the Case 1 + Case 2 doubt**: Even when `P` admits both a
   ramified extension `P_1` (`e > 1`) and an unramified extension `P_2`
   (`e = 1`), every place `Q` over `P` still admits a ramified extension
   lying over `P_1` (via Galois transport).
5. **Necessity of Galois transitivity (explicit counterexample)**: Without
   transitivity on the fiber over `P`, an explicit finite Case 1 + Case 2
   diagram satisfies unramifiedness, multiplicativity, and surjectivity while
   `P` ramifies, `P'` ramifies, and `Q` over `P` is unramified.
6. **Full tower ramification locus**: For a tower `F_0 -> F_1 -> ...` and its
   constant field extension `F'_0 -> F'_1 -> ...`, a place `P` of `F_0` lies
   in the ramification locus of `F` iff EVERY place `P'` of `F'_0` over `P`
   lies in the ramification locus of `F'`.
-/

namespace OMA.S_mo_222221

/-- A commutative square of place sets `(F_i -> F_{i+1})` and its constant field
    extension `(F'_i -> F'_{i+1})` with ramification indices and multiplicativity. -/
structure ConstExtStep where
  PlaceBot : Type
  PlaceBotUp : Type
  PlaceTop : Type
  PlaceTopUp : Type
  rBot : PlaceBotUp → PlaceBot
  rTop : PlaceTopUp → PlaceTop
  rLeft : PlaceTop → PlaceBot
  rRight : PlaceTopUp → PlaceBotUp
  comm : ∀ P'_1, rBot (rRight P'_1) = rLeft (rTop P'_1)
  eBot : PlaceBotUp → Nat
  eTop : PlaceTopUp → Nat
  eLeft : PlaceTop → Nat
  eRight : PlaceTopUp → Nat
  mult : ∀ P'_1, eLeft (rTop P'_1) * eTop P'_1 = eBot (rRight P'_1) * eRight P'_1
  unramLeft : ∀ P', eLeft P' = 1
  unramRight : ∀ P'_1, eRight P'_1 = 1
  surjLeft : ∀ P, ∃ P', rLeft P' = P
  surjRight : ∀ P_1, ∃ P'_1, rRight P'_1 = P_1

/-- A place `P` of `F_i` ramifies in `F_{i+1}/F_i` if some place `P_1` over `P` has `e(P_1/P) > 1`. -/
def RamifiesBot (S : ConstExtStep) (P : S.PlaceBot) : Prop :=
  ∃ P_1, S.rBot P_1 = P ∧ 1 < S.eBot P_1

/-- A place `P'` of `F'_i` ramifies in `F'_{i+1}/F'_i` if some place `P'_1` over `P'` has `e(P'_1/P') > 1`. -/
def RamifiesTop (S : ConstExtStep) (P' : S.PlaceTop) : Prop :=
  ∃ P'_1, S.rTop P'_1 = P' ∧ 1 < S.eTop P'_1

/-- Equivariant Galois action of `Gamma = Gal(L / F_q)` on a constant field extension step,
    acting transitively on each fiber `rLeft^{-1}(P)` and preserving ramification indices. -/
structure GaloisStepAction (S : ConstExtStep) where
  Gamma : Type
  actTop : Gamma → S.PlaceTop → S.PlaceTop
  actTopUp : Gamma → S.PlaceTopUp → S.PlaceTopUp
  equiv_rTop : ∀ σ P'_1, S.rTop (actTopUp σ P'_1) = actTop σ (S.rTop P'_1)
  equiv_rRight : ∀ σ P'_1, S.rRight (actTopUp σ P'_1) = S.rRight P'_1
  pres_eTop : ∀ σ P'_1, S.eTop (actTopUp σ P'_1) = S.eTop P'_1
  trans_fiber : ∀ P' Q', S.rLeft P' = S.rLeft Q' → ∃ σ, actTop σ P' = Q'

/-- Explicit finite non-Galois Case 1 + Case 2 counterexample:
    `PlaceBot = {P}` (`Unit`), `PlaceBotUp = {P_1, P_2}` (`Bool`, with `e(P_1/P) = 2`, `e(P_2/P) = 1`),
    `PlaceTop = {P', Q}` (`Bool`, `true = P'`, `false = Q`),
    `PlaceTopUp = {P'_1, P'_2}` (`Bool`, `P'_1` over `(P', P_1)` with `e = 2`, `P'_2` over `(Q, P_2)` with `e = 1`). -/
def nonGaloisStep : ConstExtStep where
  PlaceBot := Unit
  PlaceBotUp := Bool
  PlaceTop := Bool
  PlaceTopUp := Bool
  rBot := fun _ => ()
  rTop := fun b => b
  rLeft := fun _ => ()
  rRight := fun b => b
  comm := fun _ => rfl
  eBot := fun b => if b then 2 else 1
  eTop := fun b => if b then 2 else 1
  eLeft := fun _ => 1
  eRight := fun _ => 1
  mult := fun b => by cases b <;> rfl
  unramLeft := fun _ => rfl
  unramRight := fun _ => rfl
  surjLeft := fun u => by cases u; exact ⟨true, rfl⟩
  surjRight := fun b => ⟨b, rfl⟩

/-- A tower of function fields `F_0 -> F_1 -> ...` and its constant field extension
    `F'_0 -> F'_1 -> ...` with an equivariant Galois action transitive on `F'_0 / F_0` fibers. -/
structure ConstExtTower where
  PlaceBot : Nat → Type
  PlaceTop : Nat → Type
  stepBot : ∀ i, PlaceBot (i + 1) → PlaceBot i
  stepTop : ∀ i, PlaceTop (i + 1) → PlaceTop i
  rLevel : ∀ i, PlaceTop i → PlaceBot i
  commStep : ∀ i P', stepBot i (rLevel (i + 1) P') = rLevel i (stepTop i P')
  eBot : ∀ i, PlaceBot (i + 1) → Nat
  eTop : ∀ i, PlaceTop (i + 1) → Nat
  eLevel : ∀ i, PlaceTop i → Nat
  mult : ∀ i P', eLevel i (stepTop i P') * eTop i P' = eBot i (rLevel (i + 1) P') * eLevel (i + 1) P'
  unramLevel : ∀ i P', eLevel i P' = 1
  surjLevel : ∀ i P, ∃ P', rLevel i P' = P
  Gamma : Type
  actTop : ∀ i, Gamma → PlaceTop i → PlaceTop i
  equiv_stepTop : ∀ i σ P', stepTop i (actTop (i + 1) σ P') = actTop i σ (stepTop i P')
  pres_eTop : ∀ i σ P', eTop i (actTop (i + 1) σ P') = eTop i P'
  trans_base : ∀ P' Q', rLevel 0 P' = rLevel 0 Q' → ∃ σ, actTop 0 σ P' = Q'

/-- Iterated restriction from level `i` down to level `0` in the base tower `F`. -/
def projBot (T : ConstExtTower) : ∀ i, T.PlaceBot i → T.PlaceBot 0
  | 0, P => P
  | i + 1, P => projBot T i (T.stepBot i P)

/-- Iterated restriction from level `i` down to level `0` in the extended tower `F'`. -/
def projTop (T : ConstExtTower) : ∀ i, T.PlaceTop i → T.PlaceTop 0
  | 0, P' => P'
  | i + 1, P' => projTop T i (T.stepTop i P')

/-- A place `P` of `F_0` lies in the ramification locus of the tower `F` if some
    extension `P_{i+1}` at some level `i + 1` above `P` has `e(P_{i+1} / P_i) > 1`. -/
def InRamLocusBot (T : ConstExtTower) (P : T.PlaceBot 0) : Prop :=
  ∃ (i : Nat) (P_next : T.PlaceBot (i + 1)),
    projBot T (i + 1) P_next = P ∧ 1 < T.eBot i P_next

/-- A place `P'` of `F'_0` lies in the ramification locus of `F'` if some
    extension `P'_{i+1}` at some level `i + 1` above `P'` has `e(P'_{i+1} / P'_i) > 1`. -/
def InRamLocusTop (T : ConstExtTower) (P' : T.PlaceTop 0) : Prop :=
  ∃ (i : Nat) (P'_next : T.PlaceTop (i + 1)),
    projTop T (i + 1) P'_next = P' ∧ 1 < T.eTop i P'_next

/-- Main theorem for MO 222221 (*Relation between ramification locus of a tower
    and of its constant field extension*, Stichtenoth Remark 7.2.22):
    1. Pointwise ramification equality `e(P'_1/P') = e(P_1/P)` and existential
       equivalence without Galois;
    2. Galois uniformity of ramification index spectra across each fiber `rLeft^{-1}(P)`;
    3. Full Stichtenoth equivalence (`P` ramifies iff EVERY `P'` over `P` ramifies)
       and explicit Case 1 + Case 2 resolution;
    4. Concrete finite counterexample showing Galois transitivity is necessary;
    5. Tower-level ramification locus invariance `P in V(F) <-> forall P'|P, P' in V(F')`. -/
theorem main :
    -- Part 1: Pointwise ramification equality & existential equivalence (without Galois)
    (∀ (S : ConstExtStep),
      (∀ P'_1, S.eTop P'_1 = S.eBot (S.rRight P'_1)) ∧
      (∀ P, RamifiesBot S P ↔ ∃ P', S.rLeft P' = P ∧ RamifiesTop S P')) ∧
    -- Part 2: Galois uniformity of ramification spectra across fiber rLeft^{-1}(P)
    (∀ (S : ConstExtStep) (G : GaloisStepAction S) (P' Q' : S.PlaceTop),
      S.rLeft P' = S.rLeft Q' →
      ∀ e : Nat,
        (∃ P'_1, S.rTop P'_1 = P' ∧ S.eTop P'_1 = e) ↔
        (∃ Q'_1, S.rTop Q'_1 = Q' ∧ S.eTop Q'_1 = e)) ∧
    -- Part 3: Full Stichtenoth Remark 7.2.22 equivalence & Case 1 + Case 2 resolution
    (∀ (S : ConstExtStep) (G : GaloisStepAction S) (P : S.PlaceBot),
      (RamifiesBot S P ↔ ∀ P', S.rLeft P' = P → RamifiesTop S P') ∧
      (∀ P_1 P_2, S.rBot P_1 = P → 1 < S.eBot P_1 → S.rBot P_2 = P → S.eBot P_2 = 1 →
        ∀ Q, S.rLeft Q = P →
          ∃ Q_1, S.rTop Q_1 = Q ∧ S.rRight Q_1 = P_1 ∧ 1 < S.eTop Q_1)) ∧
    -- Part 4: Necessity of Galois transitivity (explicit non-Galois Case 1 + Case 2 witness)
    (RamifiesBot nonGaloisStep () ∧
      RamifiesTop nonGaloisStep true ∧
      nonGaloisStep.rLeft false = () ∧
      ¬ RamifiesTop nonGaloisStep false) ∧
    -- Part 5: Full tower ramification locus invariance
    (∀ (T : ConstExtTower) (P : T.PlaceBot 0),
      InRamLocusBot T P ↔ ∀ P', T.rLevel 0 P' = P → InRamLocusTop T P') := by
  sorry

end OMA.S_mo_222221
