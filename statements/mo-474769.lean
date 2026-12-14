import Mathlib.Computability.Halting

/-!
# Undecidability of Strictness for Computably Presented Quasi-Categories

Formalization of MathOverflow 474769 (*Is strictness decidable?*):
Given a computable family of quasi-categories (simplicial sets with inner horn fillers)
`haltSSet c` indexed by partial recursive codes `c : Nat.Partrec.Code`, constructed by gating
the Eilenberg-MacLane Kan complex `K(Z/2Z, 2)` on the least halting step of `c` on input `0`:
1. For every `c : Nat.Partrec.Code`, `haltSSet c` is a Kan complex (and hence a quasi-category).
2. `haltSSet c` is a strict 1-category (unique inner horn fillers) iff `haltSSet c` has
   essentially discrete hom-spaces (every self-2-morphism is null-homotopic) iff `c` does not
   halt on `0`.
3. By reduction from the halting problem (`ComputablePred.halting_problem`), neither
   `IsStrict1Category (haltSSet c)` nor `HasDiscreteHomSpaces (haltSSet c)` is a
   `ComputablePred` on `Nat.Partrec.Code`.
4. Explicit concrete halting (`Nat.Partrec.Code.zero`) and diverging
   (`Nat.Partrec.Code.rfind' (Nat.Partrec.Code.succ.comp Nat.Partrec.Code.zero)`) codes witness
   both outcomes.
-/

namespace OMA.S_mo_474769

section SimplicialSets

/-- A simplicial set given by types of `n`-simplices with face and degeneracy maps satisfying
the five standard simplicial identities. -/
structure SSet where
  obj : ℕ → Type
  face : ∀ n, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ n, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ n (i j : Fin (n + 2)) (x : obj (n + 2)),
    i ≤ j → face n i (face (n + 1) j.succ x) = face n j (face (n + 1) i.castSucc x)
  degen_degen : ∀ n (i j : Fin (n + 1)) (x : obj n),
    i ≤ j → degen (n + 1) j.succ (degen n i x) = degen (n + 1) i.castSucc (degen n j x)
  face_degen_lt : ∀ n (i : Fin (n + 2)) (j : Fin (n + 2)) (x : obj (n + 1)),
    ∀ (hij : i < j),
    face (n + 1) i.castSucc (degen (n + 1) j x) =
      degen n ⟨j.val - 1, by have := j.isLt; have : i.val < j.val := hij; omega⟩ (face n ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩ x)
  face_degen_eq_left : ∀ n (j : Fin (n + 1)) (x : obj n),
    face n j.castSucc (degen n j x) = x
  face_degen_eq_right : ∀ n (j : Fin (n + 1)) (x : obj n),
    face n j.succ (degen n j x) = x
  face_degen_gt : ∀ n (i : Fin (n + 3)) (j : Fin (n + 2)) (x : obj (n + 1)),
    ∀ (hji : j.val + 1 < i.val),
    face (n + 1) i (degen (n + 1) j x) =
      degen n ⟨j.val, by have := i.isLt; omega⟩ (face n ⟨i.val - 1, by have := i.isLt; omega⟩ x)

/-- Compatibility condition for a horn `Lambda^{n+2}_k -> X` (for `n : Nat`, dimension `n + 2`). -/
def IsCompatibleHorn (X : SSet) (n : ℕ) (k : Fin (n + 3))
    (horn : ∀ j : Fin (n + 3), j ≠ k → X.obj (n + 1)) : Prop :=
  ∀ (i j : Fin (n + 2)) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
    i ≤ j → X.face n i (horn j.succ hj) = X.face n j (horn i.castSucc hi)

/-- A Kan complex: every horn `Lambda^{n+2}_k` (`0 <= k <= n + 2`) has a filler. -/
def IsKanComplex (X : SSet) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 3)) (horn : ∀ j : Fin (n + 3), j ≠ k → X.obj (n + 1)),
    IsCompatibleHorn X n k horn →
    ∃ τ : X.obj (n + 2), ∀ (j : Fin (n + 3)) (hj : j ≠ k), X.face (n + 1) j τ = horn j hj

/-- A quasi-category (infinity-category): every inner horn `Lambda^{n+2}_k`
(`0 < k < n + 2`) has a filler. -/
def IsQuasiCategory (X : SSet) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 3)),
    0 < k.val → k.val < n + 2 →
    ∀ (horn : ∀ j : Fin (n + 3), j ≠ k → X.obj (n + 1)),
    IsCompatibleHorn X n k horn →
    ∃ τ : X.obj (n + 2), ∀ (j : Fin (n + 3)) (hj : j ≠ k), X.face (n + 1) j τ = horn j hj

/-- Strict 1-category (nerve characterization): every inner horn `Lambda^{n+2}_k`
(`0 < k < n + 2`) has a unique filler. -/
def IsStrict1Category (X : SSet) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 3)),
    0 < k.val → k.val < n + 2 →
    ∀ (horn : ∀ j : Fin (n + 3), j ≠ k → X.obj (n + 1)),
    IsCompatibleHorn X n k horn →
    ∃! τ : X.obj (n + 2), ∀ (j : Fin (n + 3)) (hj : j ≠ k), X.face (n + 1) j τ = horn j hj

/-- Essentially discrete hom-spaces (homotopy 1-category condition): every self-2-morphism
`alpha : f => f` in the right mapping space `Map^R_X(d_1 f, d_0 f)` is homotopic rel boundary
to the degenerate identity self-2-morphism `s_1 f`. -/
def HasDiscreteHomSpaces (X : SSet) : Prop :=
  ∀ (f : X.obj 1) (α : X.obj 2),
    X.face 1 0 α = X.degen 0 0 (X.face 0 0 f) →
    X.face 1 1 α = f →
    X.face 1 2 α = f →
    ∃ γ : X.obj 3,
      X.face 2 0 γ = X.degen 1 0 (X.degen 0 0 (X.face 0 0 f)) ∧
      X.face 2 1 γ = X.degen 1 1 f ∧
      X.face 2 2 γ = α ∧
      X.face 2 3 γ = X.degen 1 1 f

end SimplicialSets

section HaltingQuasiCategory

/-- Normalized `Z/2Z`-valued 2-cocycles on `Delta^n`, forming the `n`-simplices of the
Eilenberg-MacLane Kan complex `K(Z/2Z, 2)`. -/
structure Z2Cocycle (n : ℕ) where
  val : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Bool
  norm : ∀ i j k, ¬ (i < j ∧ j < k) → val i j k = false
  cocycle : ∀ i j k l, i < j → j < k → k < l →
    xor (xor (val j k l) (val i k l)) (xor (val i j l) (val i j k)) = false

/-- Predicate asserting that a 2-cocycle is identically `false`. -/
def Z2Cocycle.isZero {n : ℕ} (z : Z2Cocycle n) : Prop :=
  ∀ i j k, z.val i j k = false

instance instDecidableZ2CocycleIsZero {n : ℕ} (z : Z2Cocycle n) : Decidable z.isZero := by
  unfold Z2Cocycle.isZero
  infer_instance

/-- Face map on `Z2Cocycle` by pulling back along `Fin.succAbove`. -/
def Z2Cocycle.face {n : ℕ} (m : Fin (n + 2)) (z : Z2Cocycle (n + 1)) : Z2Cocycle n where
  val i j k := z.val (m.succAbove i) (m.succAbove j) (m.succAbove k)
  norm _ _ _ h := z.norm _ _ _ (fun ⟨h1, h2⟩ =>
    h ⟨(Fin.succAbove_lt_succAbove_iff (p := m)).mp h1,
       (Fin.succAbove_lt_succAbove_iff (p := m)).mp h2⟩)
  cocycle _ _ _ _ h1 h2 h3 := z.cocycle _ _ _ _
    ((Fin.succAbove_lt_succAbove_iff (p := m)).mpr h1)
    ((Fin.succAbove_lt_succAbove_iff (p := m)).mpr h2)
    ((Fin.succAbove_lt_succAbove_iff (p := m)).mpr h3)

/-- Degeneracy map on `Z2Cocycle` by pulling back along `Fin.predAbove`. -/
def Z2Cocycle.degen {n : ℕ} (m : Fin (n + 1)) (z : Z2Cocycle n) : Z2Cocycle (n + 1) where
  val i j k := z.val (m.predAbove i) (m.predAbove j) (m.predAbove k)
  norm i j k h := z.norm _ _ _ (fun ⟨h1, h2⟩ => by
    have hij : i < j := lt_of_not_ge (fun hge =>
      not_lt_of_ge (Fin.predAbove_right_monotone m hge) h1)
    have hjk : j < k := lt_of_not_ge (fun hge =>
      not_lt_of_ge (Fin.predAbove_right_monotone m hge) h2)
    exact h ⟨hij, hjk⟩)
  cocycle i j k l h1 h2 h3 := by
    have hab : m.predAbove i ≤ m.predAbove j := Fin.predAbove_right_monotone m (le_of_lt h1)
    have hbc : m.predAbove j ≤ m.predAbove k := Fin.predAbove_right_monotone m (le_of_lt h2)
    have hcd : m.predAbove k ≤ m.predAbove l := Fin.predAbove_right_monotone m (le_of_lt h3)
    rcases lt_or_eq_of_le hab with hab_lt | hab_eq
    · rcases lt_or_eq_of_le hbc with hbc_lt | hbc_eq
      · rcases lt_or_eq_of_le hcd with hcd_lt | hcd_eq
        · exact z.cocycle _ _ _ _ hab_lt hbc_lt hcd_lt
        · rw [hcd_eq]
          rw [z.norm (m.predAbove j) (m.predAbove l) (m.predAbove l) (fun ⟨_, h⟩ => lt_irrefl _ h),
              z.norm (m.predAbove i) (m.predAbove l) (m.predAbove l) (fun ⟨_, h⟩ => lt_irrefl _ h)]
          simp
      · rw [hbc_eq]
        rw [z.norm (m.predAbove k) (m.predAbove k) (m.predAbove l) (fun ⟨h, _⟩ => lt_irrefl _ h),
            z.norm (m.predAbove i) (m.predAbove k) (m.predAbove k) (fun ⟨_, h⟩ => lt_irrefl _ h)]
        simp
    · rw [hab_eq]
      rw [z.norm (m.predAbove j) (m.predAbove j) (m.predAbove l) (fun ⟨h, _⟩ => lt_irrefl _ h),
          z.norm (m.predAbove j) (m.predAbove j) (m.predAbove k) (fun ⟨h, _⟩ => lt_irrefl _ h)]
      simp

/-- `t` is the least step at which partial recursive code `c` halts on input `0`. -/
def IsLeastHalt (c : Nat.Partrec.Code) (t : ℕ) : Prop :=
  (Nat.Partrec.Code.evaln t c 0).isSome = true ∧
  ∀ s < t, (Nat.Partrec.Code.evaln s c 0).isSome = false

/-- The `n`-simplices of the halting-gated quasi-category `haltSSet c`: always contains the
trivial simplex, and contains a copy of the non-zero `n`-simplices of `K(Z/2Z, 2)` tagged by
the unique least halting step `t` whenever `c` halts on `0`. -/
inductive HaltSimplex (c : Nat.Partrec.Code) (n : ℕ) : Type
  | trivial : HaltSimplex c n
  | nontrivial (t : ℕ) (ht : IsLeastHalt c t) (z : Z2Cocycle n) (hz : ¬ z.isZero) :
      HaltSimplex c n

/-- Face map on `HaltSimplex c`. -/
def haltFace (c : Nat.Partrec.Code) (n : ℕ) (m : Fin (n + 2)) :
    HaltSimplex c (n + 1) → HaltSimplex c n
  | .trivial => .trivial
  | .nontrivial t ht z _ =>
      let z' := z.face m
      if h0 : z'.isZero then .trivial else .nontrivial t ht z' h0

/-- Degeneracy map on `HaltSimplex c`. -/
def haltDegen (c : Nat.Partrec.Code) (n : ℕ) (m : Fin (n + 1)) :
    HaltSimplex c n → HaltSimplex c (n + 1)
  | .trivial => .trivial
  | .nontrivial t ht z _ =>
      let z' := z.degen m
      if h0 : z'.isZero then .trivial else .nontrivial t ht z' h0

/-- Concrete diverging partial recursive code `rfind (succ o zero)`. -/
def divergingCode : Nat.Partrec.Code :=
  Nat.Partrec.Code.rfind' (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.zero)

end HaltingQuasiCategory

/-- Main theorem for MO-474769 (*Is strictness decidable?*):
There exists a family of simplicial sets `Q : Nat.Partrec.Code -> SSet` whose `n`-simplices,
face maps, and degeneracy maps are given explicitly by `HaltSimplex c`, `haltFace c`, and
`haltDegen c`, such that:
1. For every `c : Nat.Partrec.Code`, `Q c` is a Kan complex (hence a quasi-category).
2. For every `c : Nat.Partrec.Code`, `IsStrict1Category (Q c) <-> ¬ (c.eval 0).Dom` and
   `HasDiscreteHomSpaces (Q c) <-> ¬ (c.eval 0).Dom`.
3. Neither `IsStrict1Category (Q c)` nor `HasDiscreteHomSpaces (Q c)` is a `ComputablePred`
   on `Nat.Partrec.Code`.
4. Concrete witnesses: `Q Nat.Partrec.Code.zero` is a non-strict quasi-category without
   discrete hom-spaces, whereas `Q divergingCode` is a strict 1-category with discrete
   hom-spaces. -/
theorem main :
    ∃ Q : Nat.Partrec.Code → SSet,
      (∀ c, (Q c).obj = HaltSimplex c ∧
            HEq (Q c).face (haltFace c) ∧
            HEq (Q c).degen (haltDegen c)) ∧
      (∀ c, IsKanComplex (Q c) ∧ IsQuasiCategory (Q c)) ∧
      (∀ c, (IsStrict1Category (Q c) ↔ ¬ (c.eval 0).Dom) ∧
            (HasDiscreteHomSpaces (Q c) ↔ ¬ (c.eval 0).Dom)) ∧
      (¬ ComputablePred (fun c => IsStrict1Category (Q c)) ∧
       ¬ ComputablePred (fun c => HasDiscreteHomSpaces (Q c))) ∧
      (¬ IsStrict1Category (Q Nat.Partrec.Code.zero) ∧
       ¬ HasDiscreteHomSpaces (Q Nat.Partrec.Code.zero)) ∧
      (IsStrict1Category (Q divergingCode) ∧
       HasDiscreteHomSpaces (Q divergingCode)) := by
  sorry

end OMA.S_mo_474769
