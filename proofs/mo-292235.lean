import OMAStatements.S_mo_292235
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.ModelTheory.Graph
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Halting
import Mathlib.Tactic.Ring

namespace OMA.S_mo_292235.Proof

open FirstOrder Language

/-! ### 1. Injectivity and `castLE` invariance of `encodeRingFormula` -/

private theorem encodeRingTerm_pos {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) :
    0 < encodeRingTerm t := by
  cases t with
  | var v => rcases v with e | i; exact Empty.elim e; exact Nat.succ_pos _
  | func f ts => cases f <;> exact Nat.succ_pos _

private theorem encodeRingTerm_inj_aux {n₁ n₂ : ℕ}
    (t₁ : Language.ring.Term (Empty ⊕ Fin n₁)) (t₂ : Language.ring.Term (Empty ⊕ Fin n₂))
    (h : encodeRingTerm t₁ = encodeRingTerm t₂)
    (m : ℕ) (h₁ : n₁ ≤ m) (h₂ : n₂ ≤ m) :
    t₁.relabel (Sum.map id (Fin.castLE h₁)) = t₂.relabel (Sum.map id (Fin.castLE h₂)) := by
  induction t₁ generalizing t₂ with
  | var v₁ =>
    rcases v₁ with e | i
    · exact Empty.elim e
    · cases t₂ with
      | var v₂ =>
        rcases v₂ with e | j
        · exact Empty.elim e
        · simp only [encodeRingTerm, Nat.succ.injEq, Nat.pair_eq_pair] at h
          have hij : Fin.castLE h₁ i = Fin.castLE h₂ j := Fin.ext h.2
          simp [Term.relabel, hij]
      | func f₂ _ =>
        cases f₂ <;> simp [encodeRingTerm, Nat.pair_eq_pair] at h
  | func f₁ ts₁ ih =>
    cases t₂ with
    | var v₂ =>
      rcases v₂ with e | _
      · exact Empty.elim e
      · cases f₁ <;> simp [encodeRingTerm, Nat.pair_eq_pair] at h
    | func f₂ ts₂ =>
      cases f₁ <;> cases f₂ <;> simp [encodeRingTerm, Nat.pair_eq_pair] at h
      · have ih0 := ih 0 (ts₂ 0) h.1
        have ih1 := ih 1 (ts₂ 1) h.2
        change Term.func _ _ = Term.func _ _
        congr 1; funext k; fin_cases k <;> assumption
      · have ih0 := ih 0 (ts₂ 0) h.1
        have ih1 := ih 1 (ts₂ 1) h.2
        change Term.func _ _ = Term.func _ _
        congr 1; funext k; fin_cases k <;> assumption
      · have ih0 := ih 0 (ts₂ 0) h
        change Term.func _ _ = Term.func _ _
        congr 1; funext k; fin_cases k; exact ih0
      · change Term.func _ _ = Term.func _ _
        congr 1; funext k; exact Fin.elim0 k
      · change Term.func _ _ = Term.func _ _
        congr 1; funext k; exact Fin.elim0 k

private theorem encodeRingFormula_injective :
    ∀ {n : ℕ} {φ₁ φ₂ : Language.ring.BoundedFormula Empty n},
      encodeRingFormula φ₁ = encodeRingFormula φ₂ → φ₁ = φ₂
  | _, .falsum, .falsum, _ => rfl
  | _, .falsum, .equal _ _, h => by simp [encodeRingFormula] at h
  | _, .falsum, .imp _ _, h => by simp [encodeRingFormula] at h
  | _, .falsum, .all _, h => by simp [encodeRingFormula] at h
  | _, .equal _ _, .falsum, h => by simp [encodeRingFormula] at h
  | _, .imp _ _, .falsum, h => by simp [encodeRingFormula] at h
  | _, .all _, .falsum, h => by simp [encodeRingFormula] at h
  | _, .rel r _, _, _ => Empty.elim r
  | _, _, .rel r _, _ => Empty.elim r
  | n, .equal t₁ s₁, .equal t₂ s₂, h => by
    simp only [encodeRingFormula, Nat.succ.injEq, Nat.pair_eq_pair] at h
    have ht := encodeRingTerm_inj_aux t₁ t₂ h.2.1 n le_rfl le_rfl
    have hs := encodeRingTerm_inj_aux s₁ s₂ h.2.2 n le_rfl le_rfl
    have hid : (Sum.map (@id Empty) (Fin.castLE (le_refl n))) = id := by
      ext x; rcases x with e | i; exact Empty.elim e; rfl
    simp only [hid, Term.relabel_id] at ht hs
    subst ht hs; rfl
  | _, .equal _ _, .imp _ _, h => by simp [encodeRingFormula, Nat.pair_eq_pair] at h
  | _, .equal _ _, .all _, h => by simp [encodeRingFormula, Nat.pair_eq_pair] at h
  | _, .imp _ _, .equal _ _, h => by simp [encodeRingFormula, Nat.pair_eq_pair] at h
  | _, .all _, .equal _ _, h => by simp [encodeRingFormula, Nat.pair_eq_pair] at h
  | _, .imp f₁ g₁, .imp f₂ g₂, h => by
    simp only [encodeRingFormula, Nat.succ.injEq, Nat.pair_eq_pair] at h
    rw [encodeRingFormula_injective h.2.1, encodeRingFormula_injective h.2.2]
  | _, .imp _ _, .all _, h => by simp [encodeRingFormula, Nat.pair_eq_pair] at h
  | _, .all _, .imp _ _, h => by simp [encodeRingFormula, Nat.pair_eq_pair] at h
  | _, .all f₁, .all f₂, h => by
    simp only [encodeRingFormula, Nat.succ.injEq, Nat.pair_eq_pair] at h
    rw [encodeRingFormula_injective h.2]

private theorem encodeRingTerm_castLE {n m : ℕ} (h : n ≤ m)
    (t : Language.ring.Term (Empty ⊕ Fin n)) :
    encodeRingTerm (t.relabel (Sum.map id (Fin.castLE h))) = encodeRingTerm t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · rfl
  | func f ts ih =>
    cases f <;> simp [Term.relabel, encodeRingTerm, ih]

private theorem encodeRingFormula_castLE :
    ∀ {n m : ℕ} (h : n ≤ m) (φ : Language.ring.BoundedFormula Empty n),
      encodeRingFormula (φ.castLE h) = encodeRingFormula φ
  | _, _, _, .falsum => rfl
  | _, _, h, .equal t₁ t₂ => by
    simp only [BoundedFormula.castLE, encodeRingFormula, encodeRingTerm_castLE]
  | _, _, _, .rel r _ => Empty.elim r
  | _, _, h, .imp f₁ f₂ => by
    simp only [BoundedFormula.castLE, encodeRingFormula, encodeRingFormula_castLE h]
  | _, _, h, .all f => by
    simp only [BoundedFormula.castLE, encodeRingFormula, encodeRingFormula_castLE (Nat.succ_le_succ h)]

/-! ### 2. Formula Combinators for `Language.ring` and `Language.graph` -/

private def notF {L : Language} {n : ℕ} (φ : L.BoundedFormula Empty n) :
    L.BoundedFormula Empty n :=
  φ.imp .falsum

private def andF {L : Language} {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    L.BoundedFormula Empty n :=
  notF (φ.imp (notF ψ))

private def orF {L : Language} {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    L.BoundedFormula Empty n :=
  (notF φ).imp ψ

private def iffF {L : Language} {n : ℕ} (φ ψ : L.BoundedFormula Empty n) :
    L.BoundedFormula Empty n :=
  andF (φ.imp ψ) (ψ.imp φ)

private def exF {L : Language} {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    L.BoundedFormula Empty n :=
  notF (.all (notF φ))

private def exN : (k : ℕ) → ∀ {n : ℕ}, Language.ring.BoundedFormula Empty (n + k) →
    Language.ring.BoundedFormula Empty n
  | 0, _, φ => φ
  | k + 1, _, φ => exN k (exF φ)

private def exNG : (k : ℕ) → ∀ {n : ℕ}, Language.graph.BoundedFormula Empty (n + k) →
    Language.graph.BoundedFormula Empty n
  | 0, _, φ => φ
  | k + 1, _, φ => exNG k (exF φ)

private theorem realize_notF {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula Empty n} {v : Empty → M} {xs : Fin n → M} :
    (notF φ).Realize v xs ↔ ¬ φ.Realize v xs := by
  simp [notF, BoundedFormula.realize_imp]; rfl

private theorem realize_andF {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {φ ψ : L.BoundedFormula Empty n} {v : Empty → M} {xs : Fin n → M} :
    (andF φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  simp [andF, realize_notF, BoundedFormula.realize_imp]

private theorem realize_orF {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {φ ψ : L.BoundedFormula Empty n} {v : Empty → M} {xs : Fin n → M} :
    (orF φ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by
  simp [orF, realize_notF, BoundedFormula.realize_imp]; tauto

private theorem realize_iffF {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {φ ψ : L.BoundedFormula Empty n} {v : Empty → M} {xs : Fin n → M} :
    (iffF φ ψ).Realize v xs ↔ (φ.Realize v xs ↔ ψ.Realize v xs) := by
  simp [iffF, realize_andF, BoundedFormula.realize_imp]; tauto

private theorem realize_exF {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    {φ : L.BoundedFormula Empty (n + 1)} {v : Empty → M} {xs : Fin n → M} :
    (exF φ).Realize v xs ↔ ∃ a : M, φ.Realize v (Fin.snoc xs a) := by
  simp [exF, realize_notF, BoundedFormula.realize_all]

private def rVar {n : ℕ} (i : Fin n) : Language.ring.Term (Empty ⊕ Fin n) :=
  .var (.inr i)

private def rZero {n : ℕ} : Language.ring.Term (Empty ⊕ Fin n) :=
  .func .zero Fin.elim0

private def rMul {n : ℕ} (t₁ t₂ : Language.ring.Term (Empty ⊕ Fin n)) :
    Language.ring.Term (Empty ⊕ Fin n) :=
  .func .mul ![t₁, t₂]

private theorem realize_rVar {R : Type*} [Ring R] {n : ℕ} (i : Fin n)
    (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (rVar i).realize (Sum.elim v xs) = xs i := rfl

private theorem realize_rZero {R : Type*} [Ring R] {n : ℕ}
    (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (rZero (n := n)).realize (Sum.elim v xs) = (0 : R) := rfl

private theorem realize_rMul {R : Type*} [Ring R] {n : ℕ}
    (t₁ t₂ : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (rMul t₁ t₂).realize (Sum.elim v xs) =
      t₁.realize (Sum.elim v xs) * t₂.realize (Sum.elim v xs) := rfl

private def isNilpR {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) :
    Language.ring.BoundedFormula Empty n :=
  .equal (rMul (rMul t t) (rMul t t)) rZero

private theorem realize_isNilpR {R : Type*} [Ring R] {n : ℕ}
    (t : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (isNilpR t).Realize v xs ↔
      (t.realize (Sum.elim v xs)) ^ 4 = (0 : R) := by
  let := FirstOrder.Ring.compatibleRingOfRing R
  change ((t.realize (Sum.elim v xs) * t.realize (Sum.elim v xs)) *
    (t.realize (Sum.elim v xs) * t.realize (Sum.elim v xs)) = 0) ↔ _
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private def liftRTerm {n : ℕ} : Language.ring.Term (Empty ⊕ Fin n) →
    Language.ring.Term (Empty ⊕ Fin (n + 1)) :=
  Term.relabel (Sum.map id Fin.castSucc)

private theorem realize_liftRTerm {R : Type*} [Ring R] {n : ℕ}
    (t : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) (a : R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (liftRTerm t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  simp only [liftRTerm, Term.realize_relabel]
  congr 1; funext x; rcases x with e | i
  · exact Empty.elim e
  · simp [Fin.snoc_castSucc]

private def isVertexR {n : ℕ} (_te tz tu : Language.ring.Term (Empty ⊕ Fin n)) :
    Language.ring.BoundedFormula Empty n :=
  andF (isNilpR tu)
    (andF (.equal (rMul tu tu) rZero)
      (exF (andF (isNilpR (rVar (Fin.last n)))
        (notF (.equal (rMul (rMul (liftRTerm tu) (rVar (Fin.last n))) (liftRTerm tz)) rZero)))))

private theorem realize_eqR {R : Type*} [Ring R] {n : ℕ}
    (t₁ t₂ : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (BoundedFormula.equal t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

private theorem realize_isVertexR {R : Type*} [Ring R] {n : ℕ}
    (te tz tu : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    let u := tu.realize (Sum.elim v xs)
    let z := tz.realize (Sum.elim v xs)
    (isVertexR te tz tu).Realize v xs ↔
      u ^ 4 = 0 ∧ u * u = 0 ∧ ∃ x : R, x ^ 4 = 0 ∧ u * x * z ≠ 0 := by
  let := FirstOrder.Ring.compatibleRingOfRing R
  simp only [isVertexR, realize_andF, realize_isNilpR, realize_exF, realize_notF,
    realize_eqR, realize_rMul, realize_rZero, realize_liftRTerm, realize_rVar, Fin.snoc_last]

private def eqVertexR {n : ℕ} (te tz tu₁ tu₂ : Language.ring.Term (Empty ⊕ Fin n)) :
    Language.ring.BoundedFormula Empty n :=
  andF
    (.all ((isNilpR (rVar (Fin.last n))).imp
      (iffF
        (.equal (rMul (rMul (liftRTerm tu₁) (rVar (Fin.last n))) (liftRTerm tz)) rZero)
        (.equal (rMul (rMul (liftRTerm tu₂) (rVar (Fin.last n))) (liftRTerm tz)) rZero))))
    (.all ((isVertexR (liftRTerm te) (liftRTerm tz) (rVar (Fin.last n))).imp
      (iffF
        (.equal (rMul (rMul (liftRTerm te) (liftRTerm tu₁)) (rVar (Fin.last n))) rZero)
        (.equal (rMul (rMul (liftRTerm te) (liftRTerm tu₂)) (rVar (Fin.last n))) rZero))))

private theorem realize_eqVertexR {R : Type*} [Ring R] {n : ℕ}
    (te tz tu₁ tu₂ : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    let e := te.realize (Sum.elim v xs)
    let z := tz.realize (Sum.elim v xs)
    let u₁ := tu₁.realize (Sum.elim v xs)
    let u₂ := tu₂.realize (Sum.elim v xs)
    (eqVertexR te tz tu₁ tu₂).Realize v xs ↔
      (∀ x : R, x ^ 4 = 0 → (u₁ * x * z = 0 ↔ u₂ * x * z = 0)) ∧
      (∀ w : R, (w ^ 4 = 0 ∧ w * w = 0 ∧ ∃ x : R, x ^ 4 = 0 ∧ w * x * z ≠ 0) →
        (e * u₁ * w = 0 ↔ e * u₂ * w = 0)) := by
  let := FirstOrder.Ring.compatibleRingOfRing R
  simp only [eqVertexR, realize_andF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_isNilpR, realize_iffF, realize_eqR, realize_rMul, realize_rZero,
    realize_isVertexR, realize_liftRTerm, realize_rVar, Fin.snoc_last]

private def hasEdgeR {n : ℕ} (te tu₁ tu₂ : Language.ring.Term (Empty ⊕ Fin n)) :
    Language.ring.BoundedFormula Empty n :=
  notF (.equal (rMul (rMul te tu₁) tu₂) rZero)

private theorem realize_hasEdgeR {R : Type*} [Ring R] {n : ℕ}
    (te tu₁ tu₂ : Language.ring.Term (Empty ⊕ Fin n)) (v : Empty → R) (xs : Fin n → R) :
    let := FirstOrder.Ring.compatibleRingOfRing R
    (hasEdgeR te tu₁ tu₂).Realize v xs ↔
      te.realize (Sum.elim v xs) * tu₁.realize (Sum.elim v xs) * tu₂.realize (Sum.elim v xs) ≠ 0 := by
  let := FirstOrder.Ring.compatibleRingOfRing R
  simp only [hasEdgeR, realize_notF]
  rfl

/-! ### 3. `GraphRing` Construction and Graph Interpretation -/

section GraphRing

private structure GraphRing (V : Type) (E : V → V → Prop) where
  r0 : ZMod 3
  r1v : V → ZMod 3
  r1e : ZMod 3
  r1z : ZMod 3
  r2vv : V × V → ZMod 3
  r2ev : V → ZMod 3
  r2zv : V → ZMod 3
  r3evv : V × V → ZMod 3
  r3zvv : V × V → ZMod 3

private theorem graphRing_ext {V : Type} {E : V → V → Prop} {a b : GraphRing V E}
    (h0 : a.r0 = b.r0) (h1v : a.r1v = b.r1v) (h1e : a.r1e = b.r1e) (h1z : a.r1z = b.r1z)
    (h2vv : a.r2vv = b.r2vv) (h2ev : a.r2ev = b.r2ev) (h2zv : a.r2zv = b.r2zv)
    (h3evv : a.r3evv = b.r3evv) (h3zvv : a.r3zvv = b.r3zvv) : a = b := by
  cases a; cases b; simp only at *; subst h0 h1v h1e h1z h2vv h2ev h2zv h3evv h3zvv; rfl

private instance {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop} :
    Fintype (GraphRing V E) :=
  Fintype.ofEquiv
    (ZMod 3 × (V → ZMod 3) × ZMod 3 × ZMod 3 × (V × V → ZMod 3) × (V → ZMod 3) × (V → ZMod 3) ×
      (V × V → ZMod 3) × (V × V → ZMod 3))
    { toFun := fun ⟨a0, a1v, a1e, a1z, a2vv, a2ev, a2zv, a3evv, a3zvv⟩ =>
        ⟨a0, a1v, a1e, a1z, a2vv, a2ev, a2zv, a3evv, a3zvv⟩
      invFun := fun ⟨a0, a1v, a1e, a1z, a2vv, a2ev, a2zv, a3evv, a3zvv⟩ =>
        ⟨a0, a1v, a1e, a1z, a2vv, a2ev, a2zv, a3evv, a3zvv⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl }

private instance {V : Type} {E : V → V → Prop} : Zero (GraphRing V E) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

private instance {V : Type} {E : V → V → Prop} : One (GraphRing V E) :=
  ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

private instance {V : Type} {E : V → V → Prop} : Add (GraphRing V E) :=
  ⟨fun a b =>
    ⟨a.r0 + b.r0, a.r1v + b.r1v, a.r1e + b.r1e, a.r1z + b.r1z,
     a.r2vv + b.r2vv, a.r2ev + b.r2ev, a.r2zv + b.r2zv,
     a.r3evv + b.r3evv, a.r3zvv + b.r3zvv⟩⟩

private instance {V : Type} {E : V → V → Prop} : Neg (GraphRing V E) :=
  ⟨fun a =>
    ⟨-a.r0, -a.r1v, -a.r1e, -a.r1z, -a.r2vv, -a.r2ev, -a.r2zv, -a.r3evv, -a.r3zvv⟩⟩

private instance {V : Type} {E : V → V → Prop} : Sub (GraphRing V E) :=
  ⟨fun a b => a + -b⟩

private instance {V : Type} {E : V → V → Prop} [DecidableRel E] [LinearOrder V] :
    Mul (GraphRing V E) :=
  ⟨fun a b =>
    ⟨a.r0 * b.r0,
     fun i => a.r0 * b.r1v i + b.r0 * a.r1v i,
     a.r0 * b.r1e + b.r0 * a.r1e,
     a.r0 * b.r1z + b.r0 * a.r1z,
     fun p => a.r0 * b.r2vv p + b.r0 * a.r2vv p +
       if p.1 < p.2 then a.r1v p.1 * b.r1v p.2 + a.r1v p.2 * b.r1v p.1 else 0,
     fun i => a.r0 * b.r2ev i + b.r0 * a.r2ev i + (a.r1e * b.r1v i + b.r1e * a.r1v i),
     fun i => a.r0 * b.r2zv i + b.r0 * a.r2zv i + (a.r1z * b.r1v i + b.r1z * a.r1v i),
     fun p => a.r0 * b.r3evv p + b.r0 * a.r3evv p +
       if p.1 < p.2 ∧ E p.1 p.2 then
         a.r1e * b.r2vv p + a.r1v p.1 * b.r2ev p.2 + a.r1v p.2 * b.r2ev p.1 +
         b.r1e * a.r2vv p + b.r1v p.1 * a.r2ev p.2 + b.r1v p.2 * a.r2ev p.1
       else 0,
     fun p => a.r0 * b.r3zvv p + b.r0 * a.r3zvv p +
       if p.1 < p.2 then
         a.r1z * b.r2vv p + a.r1v p.1 * b.r2zv p.2 + a.r1v p.2 * b.r2zv p.1 +
         b.r1z * a.r2vv p + b.r1v p.1 * a.r2zv p.2 + b.r1v p.2 * a.r2zv p.1
       else 0⟩⟩

section FieldSimp
variable {V : Type} {E : V → V → Prop}

@[simp] private theorem gr_zero_r0 : (0 : GraphRing V E).r0 = 0 := rfl
@[simp] private theorem gr_zero_r1v : (0 : GraphRing V E).r1v = 0 := rfl
@[simp] private theorem gr_zero_r1e : (0 : GraphRing V E).r1e = 0 := rfl
@[simp] private theorem gr_zero_r1z : (0 : GraphRing V E).r1z = 0 := rfl
@[simp] private theorem gr_zero_r2vv : (0 : GraphRing V E).r2vv = 0 := rfl
@[simp] private theorem gr_zero_r2ev : (0 : GraphRing V E).r2ev = 0 := rfl
@[simp] private theorem gr_zero_r2zv : (0 : GraphRing V E).r2zv = 0 := rfl
@[simp] private theorem gr_zero_r3evv : (0 : GraphRing V E).r3evv = 0 := rfl
@[simp] private theorem gr_zero_r3zvv : (0 : GraphRing V E).r3zvv = 0 := rfl

@[simp] private theorem gr_one_r0 : (1 : GraphRing V E).r0 = 1 := rfl
@[simp] private theorem gr_one_r1v : (1 : GraphRing V E).r1v = 0 := rfl
@[simp] private theorem gr_one_r1e : (1 : GraphRing V E).r1e = 0 := rfl
@[simp] private theorem gr_one_r1z : (1 : GraphRing V E).r1z = 0 := rfl
@[simp] private theorem gr_one_r2vv : (1 : GraphRing V E).r2vv = 0 := rfl
@[simp] private theorem gr_one_r2ev : (1 : GraphRing V E).r2ev = 0 := rfl
@[simp] private theorem gr_one_r2zv : (1 : GraphRing V E).r2zv = 0 := rfl
@[simp] private theorem gr_one_r3evv : (1 : GraphRing V E).r3evv = 0 := rfl
@[simp] private theorem gr_one_r3zvv : (1 : GraphRing V E).r3zvv = 0 := rfl

@[simp] private theorem gr_add_r0 (a b : GraphRing V E) : (a + b).r0 = a.r0 + b.r0 := rfl
@[simp] private theorem gr_add_r1v (a b : GraphRing V E) : (a + b).r1v = a.r1v + b.r1v := rfl
@[simp] private theorem gr_add_r1e (a b : GraphRing V E) : (a + b).r1e = a.r1e + b.r1e := rfl
@[simp] private theorem gr_add_r1z (a b : GraphRing V E) : (a + b).r1z = a.r1z + b.r1z := rfl
@[simp] private theorem gr_add_r2vv (a b : GraphRing V E) : (a + b).r2vv = a.r2vv + b.r2vv := rfl
@[simp] private theorem gr_add_r2ev (a b : GraphRing V E) : (a + b).r2ev = a.r2ev + b.r2ev := rfl
@[simp] private theorem gr_add_r2zv (a b : GraphRing V E) : (a + b).r2zv = a.r2zv + b.r2zv := rfl
@[simp] private theorem gr_add_r3evv (a b : GraphRing V E) : (a + b).r3evv = a.r3evv + b.r3evv := rfl
@[simp] private theorem gr_add_r3zvv (a b : GraphRing V E) : (a + b).r3zvv = a.r3zvv + b.r3zvv := rfl

@[simp] private theorem gr_neg_r0 (a : GraphRing V E) : (-a).r0 = -a.r0 := rfl
@[simp] private theorem gr_neg_r1v (a : GraphRing V E) : (-a).r1v = -a.r1v := rfl
@[simp] private theorem gr_neg_r1e (a : GraphRing V E) : (-a).r1e = -a.r1e := rfl
@[simp] private theorem gr_neg_r1z (a : GraphRing V E) : (-a).r1z = -a.r1z := rfl
@[simp] private theorem gr_neg_r2vv (a : GraphRing V E) : (-a).r2vv = -a.r2vv := rfl
@[simp] private theorem gr_neg_r2ev (a : GraphRing V E) : (-a).r2ev = -a.r2ev := rfl
@[simp] private theorem gr_neg_r2zv (a : GraphRing V E) : (-a).r2zv = -a.r2zv := rfl
@[simp] private theorem gr_neg_r3evv (a : GraphRing V E) : (-a).r3evv = -a.r3evv := rfl
@[simp] private theorem gr_neg_r3zvv (a : GraphRing V E) : (-a).r3zvv = -a.r3zvv := rfl

variable [DecidableRel E] [LinearOrder V]
@[simp] private theorem gr_mul_r0 (a b : GraphRing V E) : (a * b).r0 = a.r0 * b.r0 := rfl
@[simp] private theorem gr_mul_r1v (a b : GraphRing V E) (i : V) :
    (a * b).r1v i = a.r0 * b.r1v i + b.r0 * a.r1v i := rfl
@[simp] private theorem gr_mul_r1e (a b : GraphRing V E) :
    (a * b).r1e = a.r0 * b.r1e + b.r0 * a.r1e := rfl
@[simp] private theorem gr_mul_r1z (a b : GraphRing V E) :
    (a * b).r1z = a.r0 * b.r1z + b.r0 * a.r1z := rfl
@[simp] private theorem gr_mul_r2vv (a b : GraphRing V E) (p : V × V) :
    (a * b).r2vv p = a.r0 * b.r2vv p + b.r0 * a.r2vv p +
      if p.1 < p.2 then a.r1v p.1 * b.r1v p.2 + a.r1v p.2 * b.r1v p.1 else 0 := rfl
@[simp] private theorem gr_mul_r2ev (a b : GraphRing V E) (i : V) :
    (a * b).r2ev i = a.r0 * b.r2ev i + b.r0 * a.r2ev i + (a.r1e * b.r1v i + b.r1e * a.r1v i) := rfl
@[simp] private theorem gr_mul_r2zv (a b : GraphRing V E) (i : V) :
    (a * b).r2zv i = a.r0 * b.r2zv i + b.r0 * a.r2zv i + (a.r1z * b.r1v i + b.r1z * a.r1v i) := rfl
@[simp] private theorem gr_mul_r3evv (a b : GraphRing V E) (p : V × V) :
    (a * b).r3evv p = a.r0 * b.r3evv p + b.r0 * a.r3evv p +
      if p.1 < p.2 ∧ E p.1 p.2 then
        a.r1e * b.r2vv p + a.r1v p.1 * b.r2ev p.2 + a.r1v p.2 * b.r2ev p.1 +
        b.r1e * a.r2vv p + b.r1v p.1 * a.r2ev p.2 + b.r1v p.2 * a.r2ev p.1
      else 0 := rfl
@[simp] private theorem gr_mul_r3zvv (a b : GraphRing V E) (p : V × V) :
    (a * b).r3zvv p = a.r0 * b.r3zvv p + b.r0 * a.r3zvv p +
      if p.1 < p.2 then
        a.r1z * b.r2vv p + a.r1v p.1 * b.r2zv p.2 + a.r1v p.2 * b.r2zv p.1 +
        b.r1z * a.r2vv p + b.r1v p.1 * a.r2zv p.2 + b.r1v p.2 * a.r2zv p.1
      else 0 := rfl

end FieldSimp

private instance {V : Type} {E : V → V → Prop} [DecidableRel E] [LinearOrder V] :
    CommRing (GraphRing V E) where
  add := (· + ·)
  add_assoc a b c := by apply graphRing_ext <;> (try funext _) <;> simp [ _root_.add_assoc ]
  zero := 0
  zero_add a := by apply graphRing_ext <;> (try funext _) <;> simp
  add_zero a := by apply graphRing_ext <;> (try funext _) <;> simp
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := by apply graphRing_ext <;> (try funext _) <;> simp
  add_comm a b := by apply graphRing_ext <;> (try funext _) <;> simp [ _root_.add_comm ]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  mul_assoc a b c := by
    apply graphRing_ext <;> (try funext p) <;> simp <;> all_goals (try by_cases hlt : p.1 < p.2 <;> simp [hlt]) <;> all_goals (try split_ifs) <;> ring
  one := 1
  one_mul a := by apply graphRing_ext <;> (try funext _) <;> simp
  mul_one a := by apply graphRing_ext <;> (try funext _) <;> simp
  zero_mul a := by apply graphRing_ext <;> (try funext _) <;> simp
  mul_zero a := by apply graphRing_ext <;> (try funext _) <;> simp
  left_distrib a b c := by
    apply graphRing_ext <;> (try funext p) <;> simp <;> all_goals (try by_cases hlt : p.1 < p.2 <;> simp [hlt]) <;> all_goals (try split_ifs) <;> ring
  right_distrib a b c := by
    apply graphRing_ext <;> (try funext p) <;> simp <;> all_goals (try by_cases hlt : p.1 < p.2 <;> simp [hlt]) <;> all_goals (try split_ifs) <;> ring
  mul_comm a b := by
    apply graphRing_ext <;> (try funext p) <;> simp <;> all_goals (try by_cases hlt : p.1 < p.2 <;> simp [hlt]) <;> all_goals (try split_ifs) <;> ring

private def grE {V : Type} {E : V → V → Prop} : GraphRing V E :=
  ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩

private def grZ {V : Type} {E : V → V → Prop} : GraphRing V E :=
  ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩

private def grV {V : Type} [DecidableEq V] {E : V → V → Prop} (i : V) : GraphRing V E :=
  ⟨0, fun j => if j = i then 1 else 0, 0, 0, 0, 0, 0, 0, 0⟩

@[simp] private theorem grE_r0 {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r0 = 0 := rfl
@[simp] private theorem grE_r1v {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r1v = 0 := rfl
@[simp] private theorem grE_r1e {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r1e = 1 := rfl
@[simp] private theorem grE_r1z {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r1z = 0 := rfl
@[simp] private theorem grE_r2vv {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r2vv = 0 := rfl
@[simp] private theorem grE_r2ev {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r2ev = 0 := rfl
@[simp] private theorem grE_r2zv {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r2zv = 0 := rfl
@[simp] private theorem grE_r3evv {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r3evv = 0 := rfl
@[simp] private theorem grE_r3zvv {V : Type} {E : V → V → Prop} : (grE : GraphRing V E).r3zvv = 0 := rfl

@[simp] private theorem grZ_r0 {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r0 = 0 := rfl
@[simp] private theorem grZ_r1v {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r1v = 0 := rfl
@[simp] private theorem grZ_r1e {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r1e = 0 := rfl
@[simp] private theorem grZ_r1z {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r1z = 1 := rfl
@[simp] private theorem grZ_r2vv {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r2vv = 0 := rfl
@[simp] private theorem grZ_r2ev {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r2ev = 0 := rfl
@[simp] private theorem grZ_r2zv {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r2zv = 0 := rfl
@[simp] private theorem grZ_r3evv {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r3evv = 0 := rfl
@[simp] private theorem grZ_r3zvv {V : Type} {E : V → V → Prop} : (grZ : GraphRing V E).r3zvv = 0 := rfl

private theorem gr_pow4_eq_zero_iff {V : Type} {E : V → V → Prop}
    [DecidableRel E] [LinearOrder V] (a : GraphRing V E) :
    a ^ 4 = 0 ↔ a.r0 = 0 := by
  have ha4 : a ^ 4 = (a * a) * (a * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  constructor
  · intro h
    have h0 : (a ^ 4).r0 = (0 : GraphRing V E).r0 := congrArg GraphRing.r0 h
    rw [ha4] at h0
    simp only [gr_mul_r0, gr_zero_r0] at h0
    have hz : ∀ x : ZMod 3, x * x * (x * x) = 0 → x = 0 := by decide
    exact hz a.r0 h0
  · intro h0
    rw [ha4]
    apply graphRing_ext <;> (try funext _) <;> simp [h0]

private theorem zmod3_two_mul_eq_zero {x y : ZMod 3} (h : x * y + x * y = 0) :
    x = 0 ∨ y = 0 := by
  have hz : ∀ a b : ZMod 3, a * b + a * b = 0 → a = 0 ∨ b = 0 := by decide
  exact hz x y h

private theorem gr_mul_z_eq {V : Type} {E : V → V → Prop} [DecidableRel E] [LinearOrder V]
    (u x : GraphRing V E) (hu0 : u.r0 = 0) (hx0 : x.r0 = 0) :
    u * x * grZ =
      ⟨0, 0, 0, 0, 0, 0, 0, 0,
        fun p => if p.1 < p.2 then u.r1v p.1 * x.r1v p.2 + u.r1v p.2 * x.r1v p.1 else 0⟩ := by
  apply graphRing_ext <;> (try funext p) <;> simp [hu0, hx0]
  all_goals (try by_cases hlt : p.1 < p.2 <;> simp [hlt])

private theorem gr_isVertex_mp {V : Type} {E : V → V → Prop}
    [DecidableRel E] [LinearOrder V] {u : GraphRing V E}
    (hu : u ^ 4 = 0 ∧ u * u = 0 ∧ ∃ x : GraphRing V E, x ^ 4 = 0 ∧ u * x * grZ ≠ 0) :
    u.r0 = 0 ∧ u.r1e = 0 ∧ u.r1z = 0 ∧
      ∃ i : V, u.r1v i ≠ 0 ∧ ∀ j : V, j ≠ i → u.r1v j = 0 := by
  rw [gr_pow4_eq_zero_iff] at hu
  rcases hu with ⟨hu0, hu2, ⟨x, hx4, huxz⟩⟩
  rw [gr_pow4_eq_zero_iff] at hx4
  rw [gr_mul_z_eq u x hu0 hx4] at huxz
  have hex : ∃ i : V, u.r1v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply huxz
    apply graphRing_ext <;> (try funext _) <;> simp [hall]
  rcases hex with ⟨i, hi⟩
  refine ⟨hu0, ?_, ?_, i, hi, ?_⟩
  · have h2ev := congrFun (congrArg GraphRing.r2ev hu2) i
    simp only [gr_mul_r2ev, gr_zero_r2ev, Pi.zero_apply, hu0, zero_mul, zero_add] at h2ev
    exact (zmod3_two_mul_eq_zero h2ev).resolve_right hi
  · have h2zv := congrFun (congrArg GraphRing.r2zv hu2) i
    simp only [gr_mul_r2zv, gr_zero_r2zv, Pi.zero_apply, hu0, zero_mul, zero_add] at h2zv
    exact (zmod3_two_mul_eq_zero h2zv).resolve_right hi
  · intro j hji
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · have h2vv := congrFun (congrArg GraphRing.r2vv hu2) (j, i)
      simp only [gr_mul_r2vv, gr_zero_r2vv, Pi.zero_apply, hu0, zero_mul, zero_add, hlt,
        ↓reduceIte] at h2vv
      have h2vv' : u.r1v j * u.r1v i + u.r1v j * u.r1v i = 0 := by
        rw [mul_comm (u.r1v i) (u.r1v j)] at h2vv; exact h2vv
      exact (zmod3_two_mul_eq_zero h2vv').resolve_right hi
    · have h2vv := congrFun (congrArg GraphRing.r2vv hu2) (i, j)
      simp only [gr_mul_r2vv, gr_zero_r2vv, Pi.zero_apply, hu0, zero_mul, zero_add, hlt,
        ↓reduceIte] at h2vv
      have h2vv' : u.r1v i * u.r1v j + u.r1v i * u.r1v j = 0 := by
        rw [mul_comm (u.r1v j) (u.r1v i)] at h2vv; exact h2vv
      exact (zmod3_two_mul_eq_zero h2vv').resolve_left hi

private theorem gr_isVertex_grV {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} [DecidableRel E] [LinearOrder V] (hcard : 2 ≤ Fintype.card V) (i : V) :
    (grV (E := E) i) ^ 4 = 0 ∧ (grV (E := E) i) * (grV (E := E) i) = 0 ∧
      ∃ x : GraphRing V E, x ^ 4 = 0 ∧ grV i * x * grZ ≠ 0 := by
  refine ⟨(gr_pow4_eq_zero_iff _).mpr rfl, ?_, ?_⟩
  · apply graphRing_ext <;> (try funext p) <;> simp [grV]
    intro hlt
    by_cases hp1 : p.1 = i <;> by_cases hp2 : p.2 = i
    · exact absurd hlt (by rw [hp1, hp2]; exact lt_irrefl _)
    · simp [hp2]
    · simp [hp1]
    · simp [hp1]
  · have hexj : ∃ j : V, j ≠ i := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card V ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b; rw [hall a, hall b]
      omega
    rcases hexj with ⟨j, hji⟩
    refine ⟨grV j, (gr_pow4_eq_zero_iff _).mpr rfl, ?_⟩
    rw [gr_mul_z_eq (grV i) (grV j) rfl rfl]
    intro h0
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · have h := congrFun (congrArg GraphRing.r3zvv h0) (j, i)
      simp [grV, hlt, Ne.symm hji] at h
    · have h := congrFun (congrArg GraphRing.r3zvv h0) (i, j)
      simp [grV, hlt, ne_of_lt hlt] at h

private theorem gr_eqVertex_iff {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} [DecidableRel E] [LinearOrder V]
    (hsym : ∀ a b, E a b → E b a) (hirr : ∀ a, ¬ E a a)
    {u₁ u₂ : GraphRing V E} {i₁ i₂ : V}
    (hu₁ : u₁.r0 = 0 ∧ u₁.r1e = 0 ∧ u₁.r1z = 0 ∧ u₁.r1v i₁ ≠ 0 ∧ ∀ j, j ≠ i₁ → u₁.r1v j = 0)
    (hu₂ : u₂.r0 = 0 ∧ u₂.r1e = 0 ∧ u₂.r1z = 0 ∧ u₂.r1v i₂ ≠ 0 ∧ ∀ j, j ≠ i₂ → u₂.r1v j = 0) :
    ((∀ x : GraphRing V E, x ^ 4 = 0 → (u₁ * x * grZ = 0 ↔ u₂ * x * grZ = 0)) ∧
     (∀ w : GraphRing V E, (w ^ 4 = 0 ∧ w * w = 0 ∧ ∃ x, x ^ 4 = 0 ∧ w * x * grZ ≠ 0) →
       (grE * u₁ * w = 0 ↔ grE * u₂ * w = 0))) ↔ i₁ = i₂ := by
  constructor
  · rintro ⟨h1, _⟩
    by_contra hne
    have hx := (h1 (grV i₁) ((gr_pow4_eq_zero_iff _).mpr rfl))
    have hLHS : u₁ * grV i₁ * grZ = 0 := by
      rw [gr_mul_z_eq u₁ (grV i₁) hu₁.1 rfl]
      apply graphRing_ext <;> (try funext p) <;> simp
      intro hlt
      by_cases hp1 : p.1 = i₁ <;> by_cases hp2 : p.2 = i₁
      · exact absurd hlt (by rw [hp1, hp2]; exact lt_irrefl _)
      · simp [grV, hp1, hp2, hu₁.2.2.2.2 p.2 hp2]
      · simp [grV, hp1, hp2, hu₁.2.2.2.2 p.1 hp1]
      · simp [grV, hp1, hp2, hu₁.2.2.2.2 p.1 hp1]
    have hRHS : u₂ * grV i₁ * grZ ≠ 0 := by
      rw [gr_mul_z_eq u₂ (grV i₁) hu₂.1 rfl]
      intro h0
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h := congrFun (congrArg GraphRing.r3zvv h0) (i₁, i₂)
        simp only [grV, hlt, ↓reduceIte] at h
        rw [if_neg (Ne.symm hne)] at h
        simp [hu₂.2.2.2.1] at h
      · have h := congrFun (congrArg GraphRing.r3zvv h0) (i₂, i₁)
        simp only [grV, hlt, ↓reduceIte] at h
        rw [if_neg (Ne.symm hne)] at h
        simp [hu₂.2.2.2.1] at h
    exact hRHS (hx.mp hLHS)
  · rintro rfl
    have hsame_z : ∀ (x : GraphRing V E), x.r0 = 0 → (u₁ * x * grZ = 0 ↔ u₂ * x * grZ = 0) := by
      intro x hx0
      have hiff : ∀ (u : GraphRing V E)
          (hu : u.r0 = 0 ∧ u.r1e = 0 ∧ u.r1z = 0 ∧ u.r1v i₁ ≠ 0 ∧ ∀ j, j ≠ i₁ → u.r1v j = 0),
          u * x * grZ = 0 ↔ ∀ j : V, j ≠ i₁ → x.r1v j = 0 := by
        intro u hu
        rw [gr_mul_z_eq u x hu.1 hx0]
        constructor
        · intro h0 j hji
          rcases lt_or_gt_of_ne hji with hlt | hlt
          · have h := congrFun (congrArg GraphRing.r3zvv h0) (j, i₁)
            simp [hlt, hu.2.2.2.2 j hji] at h
            have hz : ∀ a b : ZMod 3, a ≠ 0 → a * b = 0 → b = 0 := by decide
            exact hz _ _ hu.2.2.2.1 h
          · have h := congrFun (congrArg GraphRing.r3zvv h0) (i₁, j)
            simp [hlt, hu.2.2.2.2 j hji] at h
            have hz : ∀ a b : ZMod 3, a ≠ 0 → a * b = 0 → b = 0 := by decide
            exact hz _ _ hu.2.2.2.1 h
        · intro hall
          apply graphRing_ext <;> (try funext p) <;> simp
          intro hlt
          by_cases hp1 : p.1 = i₁
          · have hp2 : p.2 ≠ i₁ := by subst hp1; exact ne_of_gt hlt
            simp [hu.2.2.2.2 p.2 hp2, hall p.2 hp2]
          · by_cases hp2 : p.2 = i₁
            · simp [hu.2.2.2.2 p.1 hp1, hall p.1 hp1]
            · simp [hu.2.2.2.2 p.1 hp1, hu.2.2.2.2 p.2 hp2]
      rw [hiff u₁ hu₁, hiff u₂ hu₂]
    refine ⟨fun x hx4 => hsame_z x ((gr_pow4_eq_zero_iff _).mp hx4), fun w hw => ?_⟩
    have hw' := gr_isVertex_mp hw
    rcases hw' with ⟨hw0, _, _, k, hwk, hwother⟩
    have hedge : ∀ (u : GraphRing V E)
        (hu : u.r0 = 0 ∧ u.r1e = 0 ∧ u.r1z = 0 ∧ u.r1v i₁ ≠ 0 ∧ ∀ j, j ≠ i₁ → u.r1v j = 0),
        grE * u * w = 0 ↔ ¬ E i₁ k := by
      intro u hu
      have hmul : grE * u * w =
          ⟨0, 0, 0, 0, 0, 0, 0,
            fun p => if p.1 < p.2 ∧ E p.1 p.2 then u.r1v p.1 * w.r1v p.2 + u.r1v p.2 * w.r1v p.1 else 0,
            0⟩ := by
        apply graphRing_ext <;> (try funext _) <;> simp [hu.1, hw0]; all_goals (try split_ifs); all_goals ring
      rw [hmul]
      constructor
      · intro h0 hE
        have hne : i₁ ≠ k := fun h => hirr i₁ (h ▸ hE)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h := congrFun (congrArg GraphRing.r3evv h0) (i₁, k)
          simp [hlt, hE, hu.2.2.2.2 k (Ne.symm hne)] at h
          have hz : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
          exact hz _ _ hu.2.2.2.1 hwk h
        · have h := congrFun (congrArg GraphRing.r3evv h0) (k, i₁)
          simp [hlt, hsym _ _ hE, hwother i₁ hne] at h
          have hz : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
          exact hz _ _ hu.2.2.2.1 hwk h
      · intro hnotE
        apply graphRing_ext <;> (try funext p) <;> simp
        intro hlt hE
        by_cases hp1 : p.1 = i₁
        · by_cases hp2 : p.2 = k
          · exfalso; apply hnotE; rw [← hp1, ← hp2]; exact hE
          · simp [hwother p.2 hp2, hu.2.2.2.2 p.2 (by subst hp1; exact ne_of_gt hlt)]
        · by_cases hp2 : p.2 = i₁
          · by_cases hp1' : p.1 = k
            · exfalso; apply hnotE; rw [← hp2, ← hp1']; exact hsym _ _ hE
            · simp [hu.2.2.2.2 p.1 hp1, hwother p.1 hp1']
          · simp [hu.2.2.2.2 p.1 hp1, hu.2.2.2.2 p.2 hp2]
    rw [hedge u₁ hu₁, hedge u₂ hu₂]

private theorem gr_hasEdge_iff {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} [DecidableRel E] [LinearOrder V]
    (hsym : ∀ a b, E a b → E b a) (hirr : ∀ a, ¬ E a a)
    {u₁ u₂ : GraphRing V E} {i₁ i₂ : V}
    (hu₁ : u₁.r0 = 0 ∧ u₁.r1e = 0 ∧ u₁.r1z = 0 ∧ u₁.r1v i₁ ≠ 0 ∧ ∀ j, j ≠ i₁ → u₁.r1v j = 0)
    (hu₂ : u₂.r0 = 0 ∧ u₂.r1e = 0 ∧ u₂.r1z = 0 ∧ u₂.r1v i₂ ≠ 0 ∧ ∀ j, j ≠ i₂ → u₂.r1v j = 0) :
    grE * u₁ * u₂ ≠ 0 ↔ E i₁ i₂ := by
  have hmul : grE * u₁ * u₂ =
      ⟨0, 0, 0, 0, 0, 0, 0,
        fun p => if p.1 < p.2 ∧ E p.1 p.2 then u₁.r1v p.1 * u₂.r1v p.2 + u₁.r1v p.2 * u₂.r1v p.1 else 0,
        0⟩ := by
    apply graphRing_ext <;> (try funext _) <;> simp [hu₁.1, hu₂.1]; all_goals (try split_ifs); all_goals ring
  rw [hmul]
  constructor
  · intro hne
    by_contra hnotE
    apply hne
    apply graphRing_ext <;> (try funext p) <;> simp
    intro hlt hE
    by_cases hp1 : p.1 = i₁
    · by_cases hp2 : p.2 = i₂
      · exfalso; apply hnotE; rw [← hp1, ← hp2]; exact hE
      · simp [hu₂.2.2.2.2 p.2 hp2, hu₁.2.2.2.2 p.2 (by subst hp1; exact ne_of_gt hlt)]
    · by_cases hp2 : p.2 = i₁
      · by_cases hp1' : p.1 = i₂
        · exfalso; apply hnotE; rw [← hp2, ← hp1']; exact hsym _ _ hE
        · simp [hu₁.2.2.2.2 p.1 hp1, hu₂.2.2.2.2 p.1 hp1']
      · simp [hu₁.2.2.2.2 p.1 hp1, hu₁.2.2.2.2 p.2 hp2]
  · intro hE h0
    have hne : i₁ ≠ i₂ := fun h => hirr i₁ (h ▸ hE)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := congrFun (congrArg GraphRing.r3evv h0) (i₁, i₂)
      simp [hlt, hE, hu₁.2.2.2.2 i₂ (Ne.symm hne)] at h
      have hz : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
      exact hz _ _ hu₁.2.2.2.1 hu₂.2.2.2.1 h
    · have h := congrFun (congrArg GraphRing.r3evv h0) (i₂, i₁)
      simp [hlt, hsym _ _ hE, hu₂.2.2.2.2 i₁ hne] at h
      have hz : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
      exact hz _ _ hu₁.2.2.2.1 hu₂.2.2.2.1 h

end GraphRing

/-! ### 4. Translation from `Language.graph` to `Language.ring` -/

private def transGraphTerm {k : ℕ} :
    Language.graph.Term (Empty ⊕ Fin k) → Language.ring.Term (Empty ⊕ Fin (k + 2))
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var (.inr ⟨i.1 + 2, by omega⟩)

private def transGraph :
    {k : ℕ} → Language.graph.BoundedFormula Empty k → Language.ring.BoundedFormula Empty (k + 2)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => eqVertexR (rVar 0) (rVar 1) (transGraphTerm t₁) (transGraphTerm t₂)
  | _, .rel .adj ts => hasEdgeR (rVar 0) (transGraphTerm (ts 0)) (transGraphTerm (ts 1))
  | _, .imp f₁ f₂ => (transGraph f₁).imp (transGraph f₂)
  | k, .all f =>
    .all ((isVertexR (rVar 0) (rVar 1) (rVar (Fin.last (k + 2)))).imp (transGraph f))

private def ringOfGraphCond : Language.ring.BoundedFormula Empty 2 :=
  exF (exF (andF (isVertexR (rVar 0) (rVar 1) (rVar 2))
    (andF (isVertexR (rVar 0) (rVar 1) (rVar 3))
      (notF (eqVertexR (rVar 0) (rVar 1) (rVar 2) (rVar 3))))))

private theorem fin_snoc_cons_cons {α : Type*} {k : ℕ} (e z : α) (us : Fin k → α) (a : α) :
    Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) e (Fin.cons (α := fun _ => α) z us)) a =
      Fin.cons (α := fun _ => α) e (Fin.cons (α := fun _ => α) z (Fin.snoc (α := fun _ => α) us a)) := by
  ext j
  refine Fin.cases rfl (fun j' => Fin.cases rfl (fun j'' => ?_) j') j
  refine Fin.lastCases ?_ (fun i => ?_) j''
  · change Fin.snoc (α := fun _ => α) _ a (Fin.last (k + 2)) = Fin.snoc (α := fun _ => α) us a (Fin.last k)
    simp [Fin.snoc_last]
  · change Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) e (Fin.cons (α := fun _ => α) z us)) a i.castSucc.succ.succ = Fin.snoc (α := fun _ => α) us a i.castSucc
    rw [show (i.castSucc.succ.succ : Fin (k + 3)) = (i.succ.succ : Fin (k + 2)).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

private theorem transGraph_realize_graphRing {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    ∀ {k : ℕ} (φ : Language.graph.BoundedFormula Empty k)
      (vs : Fin k → V) (us : Fin k → GraphRing V G.Adj)
      (_hus : ∀ i : Fin k, (us i).r0 = 0 ∧ (us i).r1e = 0 ∧ (us i).r1z = 0 ∧
        (us i).r1v (vs i) ≠ 0 ∧ ∀ j, j ≠ vs i → (us i).r1v j = 0),
      let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
      let := G.structure
      (transGraph φ).Realize Empty.elim (Fin.cons grE (Fin.cons grZ us)) ↔
        φ.Realize Empty.elim vs
  | _, .falsum, _, _, _ => Iff.rfl
  | k, .equal t₁ t₂, vs, us, hus => by
    let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
    let := G.structure
    rcases t₁ with ⟨e | i₁⟩ | ⟨f, _⟩; · exact Empty.elim e
    · rcases t₂ with ⟨e | i₂⟩ | ⟨f, _⟩; · exact Empty.elim e
      · simp only [transGraph, realize_eqVertexR]
        have h0 : (rVar 0 : Language.ring.Term (Empty ⊕ Fin (k + 2))).realize
            (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = grE := rfl
        have h1 : (rVar 1 : Language.ring.Term (Empty ⊕ Fin (k + 2))).realize
            (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = grZ := rfl
        have ht1 : (transGraphTerm (.var (.inr i₁))).realize
            (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = us i₁ := rfl
        have ht2 : (transGraphTerm (.var (.inr i₂))).realize
            (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = us i₂ := rfl
        rw [h0, h1, ht1, ht2]
        have hbe : (BoundedFormula.equal (.var (.inr i₁) : Language.graph.Term (Empty ⊕ Fin k))
            (.var (.inr i₂))).Realize Empty.elim vs ↔ vs i₁ = vs i₂ := Iff.rfl
        rw [hbe]
        exact gr_eqVertex_iff (E := G.Adj) (u₁ := us i₁) (u₂ := us i₂) (i₁ := vs i₁) (i₂ := vs i₂)
          (fun _ _ h => (G.adj_comm _ _).mp h) (fun a => G.loopless.irrefl a) (hus i₁) (hus i₂)
      · exact Empty.elim f
    · exact Empty.elim f
  | k, .rel .adj ts, vs, us, hus => by
    let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
    let := G.structure
    have hrel : ∀ t : Language.graph.Term (Empty ⊕ Fin k),
        ∃ i : Fin k, t = .var (.inr i) := by
      intro t; rcases t with ⟨e | i⟩ | ⟨f, _⟩; exact Empty.elim e; exact ⟨i, rfl⟩; exact Empty.elim f
    rcases hrel (ts 0) with ⟨i₁, hi₁⟩
    rcases hrel (ts 1) with ⟨i₂, hi₂⟩
    simp only [transGraph, realize_hasEdgeR]
    have h0 : (rVar 0 : Language.ring.Term (Empty ⊕ Fin (k + 2))).realize
        (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = grE := rfl
    have ht1 : (transGraphTerm (ts 0)).realize
        (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = us i₁ := by rw [hi₁]; rfl
    have ht2 : (transGraphTerm (ts 1)).realize
        (Sum.elim Empty.elim (Fin.cons grE (Fin.cons grZ us))) = us i₂ := by rw [hi₂]; rfl
    rw [h0, ht1, ht2]
    have hrel_eq : (BoundedFormula.rel (L := Language.graph) graphRel.adj ts).Realize Empty.elim vs ↔
        G.Adj (vs i₁) (vs i₂) := by
      change G.Adj ((ts 0).realize (Sum.elim Empty.elim vs)) ((ts 1).realize (Sum.elim Empty.elim vs)) ↔ _
      rw [hi₁, hi₂]; rfl
    rw [hrel_eq]
    exact gr_hasEdge_iff (E := G.Adj) (u₁ := us i₁) (u₂ := us i₂) (i₁ := vs i₁) (i₂ := vs i₂)
      (fun _ _ h => (G.adj_comm _ _).mp h) (fun a => G.loopless.irrefl a) (hus i₁) (hus i₂)
  | _, .imp f₁ f₂, vs, us, hus => by
    let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
    let := G.structure
    simp only [transGraph, BoundedFormula.realize_imp]
    have ih1 := transGraph_realize_graphRing G hcard f₁ vs us hus
    have ih2 := transGraph_realize_graphRing G hcard f₂ vs us hus
    exact imp_congr ih1 ih2
  | k, .all f, vs, us, hus => by
    let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
    let := G.structure
    simp only [transGraph, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_isVertexR]
    have h0 : ∀ a : GraphRing V G.Adj, (rVar 0 : Language.ring.Term (Empty ⊕ Fin (k + 3))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.cons grE (Fin.cons grZ us)) a)) = grE := fun _ => rfl
    have h1 : ∀ a : GraphRing V G.Adj, (rVar 1 : Language.ring.Term (Empty ⊕ Fin (k + 3))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.cons grE (Fin.cons grZ us)) a)) = grZ := fun _ => rfl
    have hlast : ∀ a : GraphRing V G.Adj,
        (rVar (Fin.last (k + 2))).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.cons grE (Fin.cons grZ us)) a)) = a := by
      intro a; simp [realize_rVar, Fin.snoc_last]
    constructor
    · intro h a
      have hga := gr_isVertex_grV (E := G.Adj) hcard a
      have hres := h (grV (E := G.Adj) a)
      rw [hlast] at hres
      have h1a := h1 (grV (E := G.Adj) a)
      simp only [h1a] at hres
      have hsnoc := fin_snoc_cons_cons grE grZ us (grV (E := G.Adj) a)
      rw [hsnoc] at hres
      have hus' : ∀ i : Fin (k + 1),
          (Fin.snoc (α := fun _ => GraphRing V G.Adj) us (grV (E := G.Adj) a) i).r0 = 0 ∧
          (Fin.snoc (α := fun _ => GraphRing V G.Adj) us (grV (E := G.Adj) a) i).r1e = 0 ∧
          (Fin.snoc (α := fun _ => GraphRing V G.Adj) us (grV (E := G.Adj) a) i).r1z = 0 ∧
          (Fin.snoc (α := fun _ => GraphRing V G.Adj) us (grV (E := G.Adj) a) i).r1v (Fin.snoc (α := fun _ => V) vs a i) ≠ 0 ∧
          ∀ j : V, j ≠ Fin.snoc (α := fun _ => V) vs a i → (Fin.snoc (α := fun _ => GraphRing V G.Adj) us (grV (E := G.Adj) a) i).r1v j = 0 := by
        intro i; cases i using Fin.lastCases
        · simp [Fin.snoc_last, grV]
        · simpa [Fin.snoc_castSucc] using hus _
      exact (transGraph_realize_graphRing G hcard f (Fin.snoc (α := fun _ => V) vs a) (Fin.snoc (α := fun _ => GraphRing V G.Adj) us (grV (E := G.Adj) a)) hus').mp
        (hres hga)
    · intro h u hu
      rw [hlast] at hu
      have h1u := h1 u
      simp only [h1u] at hu
      rcases gr_isVertex_mp hu with ⟨hu0, hue, huz, a, ha, hother⟩
      have hsnoc := fin_snoc_cons_cons grE grZ us u
      rw [hsnoc]
      have hus' : ∀ i : Fin (k + 1),
          (Fin.snoc (α := fun _ => GraphRing V G.Adj) us u i).r0 = 0 ∧ (Fin.snoc (α := fun _ => GraphRing V G.Adj) us u i).r1e = 0 ∧ (Fin.snoc (α := fun _ => GraphRing V G.Adj) us u i).r1z = 0 ∧
          (Fin.snoc (α := fun _ => GraphRing V G.Adj) us u i).r1v (Fin.snoc (α := fun _ => V) vs a i) ≠ 0 ∧
          ∀ j : V, j ≠ Fin.snoc (α := fun _ => V) vs a i → (Fin.snoc (α := fun _ => GraphRing V G.Adj) us u i).r1v j = 0 := by
        intro i; cases i using Fin.lastCases
        · simpa [Fin.snoc_last] using ⟨hu0, hue, huz, ha, hother⟩
        · simpa [Fin.snoc_castSucc] using hus _
      exact (transGraph_realize_graphRing G hcard f (Fin.snoc (α := fun _ => V) vs a) (Fin.snoc (α := fun _ => GraphRing V G.Adj) us u) hus').mpr (h a)

private def ringVertexPred {R : Type} [CommRing R] (z u : R) : Prop :=
  u ^ 4 = 0 ∧ u * u = 0 ∧ ∃ x : R, x ^ 4 = 0 ∧ u * x * z ≠ 0

private def ringVertexEq {R : Type} [CommRing R] (e z : R)
    (u₁ u₂ : { u : R // ringVertexPred z u }) : Prop :=
  (∀ x : R, x ^ 4 = 0 → (u₁.1 * x * z = 0 ↔ u₂.1 * x * z = 0)) ∧
  (∀ w : R, ringVertexPred z w → (e * u₁.1 * w = 0 ↔ e * u₂.1 * w = 0))

private def ringVertexSetoid {R : Type} [CommRing R] (e z : R) :
    Setoid { u : R // ringVertexPred z u } where
  r := ringVertexEq e z
  iseqv :=
    { refl := fun _ => ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      symm := fun ⟨h1, h2⟩ => ⟨fun x hx => (h1 x hx).symm, fun w hw => (h2 w hw).symm⟩
      trans := fun ⟨h1a, h2a⟩ ⟨h1b, h2b⟩ =>
        ⟨fun x hx => (h1a x hx).trans (h1b x hx), fun w hw => (h2a w hw).trans (h2b w hw)⟩ }

private theorem transGraph_realize_ring_aux {R : Type} [CommRing R]
    (e z : R) (G : SimpleGraph (Quotient (ringVertexSetoid e z)))
    (hG : ∀ u₁ u₂ : { u : R // ringVertexPred z u },
      G.Adj (Quotient.mk (ringVertexSetoid e z) u₁) (Quotient.mk (ringVertexSetoid e z) u₂) ↔
        e * u₁.1 * u₂.1 ≠ 0) :
    ∀ {k : ℕ} (φ : Language.graph.BoundedFormula Empty k)
      (us : Fin k → { u : R // ringVertexPred z u }),
      let := FirstOrder.Ring.compatibleRingOfRing R
      let := G.structure
      (transGraph φ).Realize Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1))) ↔
        φ.Realize Empty.elim (fun i => Quotient.mk (ringVertexSetoid e z) (us i))
  | _, .falsum, _ => Iff.rfl
  | k, .equal t₁ t₂, us => by
    let := FirstOrder.Ring.compatibleRingOfRing R
    let := G.structure
    rcases t₁ with ⟨e' | i₁⟩ | ⟨f, _⟩; · exact Empty.elim e'
    · rcases t₂ with ⟨e' | i₂⟩ | ⟨f, _⟩; · exact Empty.elim e'
      · simp only [transGraph, realize_eqVertexR]
        have h0 : (rVar 0 : Language.ring.Term (Empty ⊕ Fin (k + 2))).realize
            (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = e := rfl
        have h1 : (rVar 1 : Language.ring.Term (Empty ⊕ Fin (k + 2))).realize
            (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = z := rfl
        have ht1 : (transGraphTerm (.var (.inr i₁))).realize
            (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = (us i₁).1 := rfl
        have ht2 : (transGraphTerm (.var (.inr i₂))).realize
            (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = (us i₂).1 := rfl
        rw [h0, h1, ht1, ht2]
        exact (Quotient.eq (r := ringVertexSetoid e z)).symm
      · exact Empty.elim f
    · exact Empty.elim f
  | k, .rel .adj ts, us => by
    let := FirstOrder.Ring.compatibleRingOfRing R
    let := G.structure
    have hrel : ∀ t : Language.graph.Term (Empty ⊕ Fin k),
        ∃ i : Fin k, t = .var (.inr i) := by
      intro t; rcases t with ⟨e' | i⟩ | ⟨f, _⟩; exact Empty.elim e'; exact ⟨i, rfl⟩; exact Empty.elim f
    rcases hrel (ts 0) with ⟨i₁, hi₁⟩
    rcases hrel (ts 1) with ⟨i₂, hi₂⟩
    simp only [transGraph, realize_hasEdgeR]
    have h0 : (rVar 0 : Language.ring.Term (Empty ⊕ Fin (k + 2))).realize
        (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = e := rfl
    have ht1 : (transGraphTerm (ts 0)).realize
        (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = (us i₁).1 := by
      rw [hi₁]; rfl
    have ht2 : (transGraphTerm (ts 1)).realize
        (Sum.elim Empty.elim (Fin.cons e (Fin.cons z (fun i => (us i).1)))) = (us i₂).1 := by
      rw [hi₂]; rfl
    rw [h0, ht1, ht2]
    have hrel_eq : (BoundedFormula.rel (L := Language.graph) graphRel.adj ts).Realize Empty.elim
        (fun i => Quotient.mk (ringVertexSetoid e z) (us i)) ↔
        G.Adj ⟦us i₁⟧ ⟦us i₂⟧ := by
      change G.Adj ((ts 0).realize (Sum.elim Empty.elim (fun i => ⟦us i⟧)))
        ((ts 1).realize (Sum.elim Empty.elim (fun i => ⟦us i⟧))) ↔ _
      rw [hi₁, hi₂]; rfl
    rw [hrel_eq]
    exact (hG (us i₁) (us i₂)).symm
  | _, .imp f₁ f₂, us => by
    let := FirstOrder.Ring.compatibleRingOfRing R
    let := G.structure
    simp only [transGraph, BoundedFormula.realize_imp]
    have ih1 := transGraph_realize_ring_aux e z G hG f₁ us
    have ih2 := transGraph_realize_ring_aux e z G hG f₂ us
    exact imp_congr ih1 ih2
  | k, .all f, us => by
    let := FirstOrder.Ring.compatibleRingOfRing R
    let := G.structure
    simp only [transGraph, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_isVertexR]
    have h1 : ∀ a : R, (rVar 1 : Language.ring.Term (Empty ⊕ Fin (k + 3))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.cons e (Fin.cons z (fun i => (us i).1))) a)) = z :=
      fun _ => rfl
    have hlast : ∀ a : R, (rVar (Fin.last (k + 2))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.cons e (Fin.cons z (fun i => (us i).1))) a)) = a := by
      intro a; simp [realize_rVar, Fin.snoc_last]
    constructor
    · intro h v
      refine Quotient.inductionOn v fun u => ?_
      have hsnoc : Fin.snoc (α := fun _ => R) (Fin.cons (α := fun _ => R) e (Fin.cons (α := fun _ => R) z (fun i => (us i).1))) u.1 =
          Fin.cons (α := fun _ => R) e (Fin.cons (α := fun _ => R) z (fun i => (Fin.snoc (α := fun _ => { u : R // ringVertexPred z u }) us u i).1)) := by
        rw [fin_snoc_cons_cons]; congr 2; ext i; cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      have hres := h u.1
      rw [hlast] at hres
      have h1u := h1 u.1
      simp only [h1u] at hres
      rw [hsnoc] at hres
      have ih := transGraph_realize_ring_aux e z G hG f (Fin.snoc (α := fun _ => { u : R // ringVertexPred z u }) us u)
      have hres' := ih.mp (hres u.2)
      have hfn : (fun i : Fin (k + 1) => Quotient.mk (ringVertexSetoid e z) (Fin.snoc (α := fun _ => { u : R // ringVertexPred z u }) us u i)) =
          Fin.snoc (fun i => Quotient.mk (ringVertexSetoid e z) (us i))
            (Quotient.mk (ringVertexSetoid e z) u) := by
        ext i; cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rwa [hfn] at hres'
    · intro h u hu
      rw [hlast] at hu
      have h1u := h1 u
      simp only [h1u] at hu
      let u' : { u : R // ringVertexPred z u } := ⟨u, hu⟩
      have hsnoc : Fin.snoc (α := fun _ => R) (Fin.cons (α := fun _ => R) e (Fin.cons (α := fun _ => R) z (fun i => (us i).1))) u'.1 =
          Fin.cons (α := fun _ => R) e (Fin.cons (α := fun _ => R) z (fun i => (Fin.snoc (α := fun _ => { u : R // ringVertexPred z u }) us u' i).1)) := by
        rw [fin_snoc_cons_cons]; congr 2; ext i; cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      have ih := transGraph_realize_ring_aux e z G hG f (Fin.snoc (α := fun _ => { u : R // ringVertexPred z u }) us u')
      rw [hsnoc]
      refine ih.mpr ?_
      have hfn : (fun i : Fin (k + 1) => Quotient.mk (ringVertexSetoid e z) (Fin.snoc (α := fun _ => { u : R // ringVertexPred z u }) us u' i)) =
          Fin.snoc (fun i => Quotient.mk (ringVertexSetoid e z) (us i))
            (Quotient.mk (ringVertexSetoid e z) u') := by
        ext i; cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hfn]
      exact h (Quotient.mk (ringVertexSetoid e z) u')

private theorem transGraph_realize_ring {R : Type} [CommRing R] [Finite R]
    (e z : R) (φ : Language.graph.Sentence) :
    letI := FirstOrder.Ring.compatibleRingOfRing R
    ringOfGraphCond.Realize Empty.elim ![e, z] →
    (transGraph φ).Realize Empty.elim ![e, z] →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      2 ≤ Fintype.card V ∧
      @Language.Sentence.Realize _ V G.structure φ := by
  intro hcond hφ
  let := FirstOrder.Ring.compatibleRingOfRing R
  let S := ringVertexSetoid e z
  let V := Quotient S
  have : Finite V := Quotient.finite S
  let : Fintype V := Fintype.ofFinite V
  let adj : V → V → Prop := Quotient.lift₂ (fun u₁ u₂ => e * u₁.1 * u₂.1 ≠ 0) (by
    intro u₁ u₂ u₁' u₂' h1 h2
    apply propext
    have ha : e * u₁.1 * u₂.1 ≠ 0 ↔ e * u₁'.1 * u₂.1 ≠ 0 :=
      not_congr (h1.2 u₂.1 u₂.2)
    have hb : e * u₁'.1 * u₂.1 ≠ 0 ↔ e * u₂.1 * u₁'.1 ≠ 0 := by
      rw [mul_assoc, mul_comm u₁'.1 u₂.1, ← mul_assoc]
    have hc : e * u₂.1 * u₁'.1 ≠ 0 ↔ e * u₂'.1 * u₁'.1 ≠ 0 :=
      not_congr (h2.2 u₁'.1 u₁'.2)
    have hd : e * u₂'.1 * u₁'.1 ≠ 0 ↔ e * u₁'.1 * u₂'.1 ≠ 0 := by
      rw [mul_assoc, mul_comm u₂'.1 u₁'.1, ← mul_assoc]
    exact ha.trans (hb.trans (hc.trans hd)))
  let G : SimpleGraph V :=
    { Adj := adj
      symm := ⟨by
        intro v₁ v₂
        refine Quotient.inductionOn₂ v₁ v₂ fun u₁ u₂ h => ?_
        change e * u₂.1 * u₁.1 ≠ 0
        rwa [mul_assoc, mul_comm u₂.1 u₁.1, ← mul_assoc]⟩
      loopless := ⟨by
        intro v
        refine Quotient.inductionOn v fun u h => ?_
        change e * u.1 * u.1 ≠ 0 at h
        apply h
        rw [mul_assoc, u.2.2.1, mul_zero]⟩ }
  have hcard : 2 ≤ Fintype.card V := by
    simp only [ringOfGraphCond, realize_exF, realize_andF, realize_isVertexR, realize_notF,
      realize_eqVertexR] at hcond
    rcases hcond with ⟨u₂, u₁, hu₁, hu₂, hneq⟩
    have h0 : (rVar 0 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![e, z] u₂) u₁)) = e := rfl
    have h1 : (rVar 1 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![e, z] u₂) u₁)) = z := rfl
    have h2 : (rVar 2 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![e, z] u₂) u₁)) = u₂ := rfl
    have h3 : (rVar 3 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![e, z] u₂) u₁)) = u₁ := rfl
    simp only [h1, h2] at hu₁
    simp only [h1, h3] at hu₂
    simp only [h0, h1, h2, h3] at hneq
    have hne_q : Quotient.mk S ⟨u₂, hu₁⟩ ≠ Quotient.mk S ⟨u₁, hu₂⟩ := by
      intro heq
      exact hneq ((Quotient.eq (r := S)).mp heq)
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne_q⟩
  refine ⟨V, inferInstance, G, hcard, ?_⟩
  have hcons : (![e, z] : Fin 2 → R) = Fin.cons e (Fin.cons z (fun i : Fin 0 => (Fin.elim0 i : { u : R // ringVertexPred z u }).1)) := by
    ext i; fin_cases i <;> rfl
  rw [hcons] at hφ
  have hres := (transGraph_realize_ring_aux e z G (fun _ _ => Iff.rfl) φ
    (fun i : Fin 0 => Fin.elim0 i)).mp hφ
  unfold Language.Sentence.Realize Language.Formula.Realize
  convert hres using 1


/-! ### 5. Universal Graph Formula for `Nat.Partrec.Code.evaln` -/

private def gVar {k : ℕ} (i : Fin k) : Language.graph.Term (Empty ⊕ Fin k) :=
  .var (.inr i)

private def gEq {k : ℕ} (t₁ t₂ : Language.graph.Term (Empty ⊕ Fin k)) :
    Language.graph.BoundedFormula Empty k :=
  .equal t₁ t₂

private def gAdj {k : ℕ} (t₁ t₂ : Language.graph.Term (Empty ⊕ Fin k)) :
    Language.graph.BoundedFormula Empty k :=
  .rel .adj ![t₁, t₂]

@[simp] private theorem realize_gVar {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (i : Fin k) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (gVar i).realize (Sum.elim v xs) = xs i := rfl

@[simp] private theorem realize_gEq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (t₁ t₂ : Language.graph.Term (Empty ⊕ Fin k)) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (gEq t₁ t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  Iff.rfl

@[simp] private theorem realize_gAdj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (t₁ t₂ : Language.graph.Term (Empty ⊕ Fin k)) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (gAdj t₁ t₂).Realize v xs ↔
      G.Adj (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  let := G.structure
  change G.Adj (![t₁, t₂] 0 |>.realize (Sum.elim v xs)) (![t₁, t₂] 1 |>.realize (Sum.elim v xs)) ↔ _
  rfl

private def andListG {k : ℕ} :
    List (Language.graph.BoundedFormula Empty k) → Language.graph.BoundedFormula Empty k
  | [] => notF .falsum
  | [φ] => φ
  | φ :: φs => andF φ (andListG φs)

private theorem realize_andListG {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (φs : List (Language.graph.BoundedFormula Empty k)) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (andListG φs).Realize v xs ↔ ∀ φ ∈ φs, φ.Realize v xs := by
  let := G.structure
  induction φs with
  | nil => simp [andListG, realize_notF, BoundedFormula.Realize]
  | cons φ φs ih =>
    cases φs with
    | nil => simp [andListG]
    | cons ψ ψs =>
      simp only [andListG, realize_andF, List.mem_cons] at ih ⊢
      exact (and_congr Iff.rfl ih).trans
        ⟨fun ⟨h1, h2⟩ χ hc => hc.elim (fun h => h ▸ h1) (h2 χ),
         fun h => ⟨h _ (Or.inl rfl), fun χ hc => h χ (Or.inr hc)⟩⟩

private def isDomG {k : ℕ} (hk : 12 ≤ k) (x : Fin k) : Language.graph.BoundedFormula Empty k :=
  gAdj (gVar ⟨0, by omega⟩) (gVar x)

private theorem realize_isDomG {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 12 ≤ k)
    (x : Fin k) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (isDomG hk x).Realize v xs ↔ G.Adj (xs ⟨0, by omega⟩) (xs x) := by
  let := G.structure
  simp [isDomG]

private def allDomG {k : ℕ} (hk : 12 ≤ k) (φ : Language.graph.BoundedFormula Empty (k + 1)) :
    Language.graph.BoundedFormula Empty k :=
  .all ((isDomG (by omega) (Fin.last k)).imp φ)

private theorem realize_allDomG {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 12 ≤ k)
    (φ : Language.graph.BoundedFormula Empty (k + 1)) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (allDomG hk φ).Realize v xs ↔
      ∀ a : V, G.Adj (xs ⟨0, by omega⟩) a → φ.Realize v (Fin.snoc xs a) := by
  let := G.structure
  simp only [allDomG, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_isDomG]
  constructor
  · intro h a ha
    have h' := h a
    have h0 : Fin.snoc (α := fun _ => V) xs a ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
      change Fin.snoc (α := fun _ => V) xs a (Fin.castSucc ⟨0, by omega⟩) = _
      rw [Fin.snoc_castSucc]
    have hl : Fin.snoc (α := fun _ => V) xs a (Fin.last k) = a := Fin.snoc_last (α := fun _ => V) a xs
    rw [h0, hl] at h'
    exact h' ha
  · intro h a ha
    have h0 : Fin.snoc (α := fun _ => V) xs a ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
      change Fin.snoc (α := fun _ => V) xs a (Fin.castSucc ⟨0, by omega⟩) = _
      rw [Fin.snoc_castSucc]
    have hl : Fin.snoc (α := fun _ => V) xs a (Fin.last k) = a := Fin.snoc_last (α := fun _ => V) a xs
    rw [h0, hl] at ha
    exact h a ha

private def exDomG {k : ℕ} (hk : 12 ≤ k) (φ : Language.graph.BoundedFormula Empty (k + 1)) :
    Language.graph.BoundedFormula Empty k :=
  exF (andF (isDomG (by omega) (Fin.last k)) φ)

private theorem realize_exDomG {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 12 ≤ k)
    (φ : Language.graph.BoundedFormula Empty (k + 1)) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (exDomG hk φ).Realize v xs ↔
      ∃ a : V, G.Adj (xs ⟨0, by omega⟩) a ∧ φ.Realize v (Fin.snoc xs a) := by
  let := G.structure
  simp only [exDomG, realize_exF, realize_andF, realize_isDomG]
  constructor
  · rintro ⟨a, ha, hφ⟩
    have h0 : Fin.snoc (α := fun _ => V) xs a ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
      change Fin.snoc (α := fun _ => V) xs a (Fin.castSucc ⟨0, by omega⟩) = _
      rw [Fin.snoc_castSucc]
    have hl : Fin.snoc (α := fun _ => V) xs a (Fin.last k) = a := Fin.snoc_last (α := fun _ => V) a xs
    rw [h0, hl] at ha
    exact ⟨a, ha, hφ⟩
  · rintro ⟨a, ha, hφ⟩
    refine ⟨a, ?_, hφ⟩
    have h0 : Fin.snoc (α := fun _ => V) xs a ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
      change Fin.snoc (α := fun _ => V) xs a (Fin.castSucc ⟨0, by omega⟩) = _
      rw [Fin.snoc_castSucc]
    have hl : Fin.snoc (α := fun _ => V) xs a (Fin.last k) = a := Fin.snoc_last (α := fun _ => V) a xs
    rw [h0, hl]
    exact ha

private def rel2G {k : ℕ} (hk : 12 ≤ k) (m : Fin 12) (x y : Fin k) :
    Language.graph.BoundedFormula Empty k :=
  let m' : Fin (k + 3) := Fin.castLE (Nat.le_trans hk (Nat.le_add_right k 3)) m
  let p1 : Fin (k + 3) := ⟨8, by omega⟩
  let p2 : Fin (k + 3) := ⟨9, by omega⟩
  let x' : Fin (k + 3) := Fin.castLE (Nat.le_add_right k 3) x
  let y' : Fin (k + 3) := Fin.castLE (Nat.le_add_right k 3) y
  let w : Fin (k + 3) := ⟨k, by omega⟩
  let u1 : Fin (k + 3) := ⟨k + 1, by omega⟩
  let u2 : Fin (k + 3) := ⟨k + 2, by omega⟩
  exF (exF (exF (andListG [
    gAdj (gVar m') (gVar w),
    gAdj (gVar w) (gVar u1), gAdj (gVar p1) (gVar u1), gAdj (gVar x') (gVar u1),
    gAdj (gVar w) (gVar u2), gAdj (gVar p2) (gVar u2), gAdj (gVar y') (gVar u2)
  ])))

private def rel3G {k : ℕ} (hk : 12 ≤ k) (m : Fin 12) (x y z : Fin k) :
    Language.graph.BoundedFormula Empty k :=
  let m' : Fin (k + 4) := Fin.castLE (Nat.le_trans hk (Nat.le_add_right k 4)) m
  let p1 : Fin (k + 4) := ⟨8, by omega⟩
  let p2 : Fin (k + 4) := ⟨9, by omega⟩
  let p3 : Fin (k + 4) := ⟨10, by omega⟩
  let x' : Fin (k + 4) := Fin.castLE (Nat.le_add_right k 4) x
  let y' : Fin (k + 4) := Fin.castLE (Nat.le_add_right k 4) y
  let z' : Fin (k + 4) := Fin.castLE (Nat.le_add_right k 4) z
  let w : Fin (k + 4) := ⟨k, by omega⟩
  let u1 : Fin (k + 4) := ⟨k + 1, by omega⟩
  let u2 : Fin (k + 4) := ⟨k + 2, by omega⟩
  let u3 : Fin (k + 4) := ⟨k + 3, by omega⟩
  exF (exF (exF (exF (andListG [
    gAdj (gVar m') (gVar w),
    gAdj (gVar w) (gVar u1), gAdj (gVar p1) (gVar u1), gAdj (gVar x') (gVar u1),
    gAdj (gVar w) (gVar u2), gAdj (gVar p2) (gVar u2), gAdj (gVar y') (gVar u2),
    gAdj (gVar w) (gVar u3), gAdj (gVar p3) (gVar u3), gAdj (gVar z') (gVar u3)
  ]))))

private def rel4G {k : ℕ} (hk : 12 ≤ k) (m : Fin 12) (a b c d : Fin k) :
    Language.graph.BoundedFormula Empty k :=
  let m' : Fin (k + 5) := Fin.castLE (Nat.le_trans hk (Nat.le_add_right k 5)) m
  let p1 : Fin (k + 5) := ⟨8, by omega⟩
  let p2 : Fin (k + 5) := ⟨9, by omega⟩
  let p3 : Fin (k + 5) := ⟨10, by omega⟩
  let p4 : Fin (k + 5) := ⟨11, by omega⟩
  let a' : Fin (k + 5) := Fin.castLE (Nat.le_add_right k 5) a
  let b' : Fin (k + 5) := Fin.castLE (Nat.le_add_right k 5) b
  let c' : Fin (k + 5) := Fin.castLE (Nat.le_add_right k 5) c
  let d' : Fin (k + 5) := Fin.castLE (Nat.le_add_right k 5) d
  let w : Fin (k + 5) := ⟨k, by omega⟩
  let u1 : Fin (k + 5) := ⟨k + 1, by omega⟩
  let u2 : Fin (k + 5) := ⟨k + 2, by omega⟩
  let u3 : Fin (k + 5) := ⟨k + 3, by omega⟩
  let u4 : Fin (k + 5) := ⟨k + 4, by omega⟩
  exF (exF (exF (exF (exF (andListG [
    gAdj (gVar m') (gVar w),
    gAdj (gVar w) (gVar u1), gAdj (gVar p1) (gVar u1), gAdj (gVar a') (gVar u1),
    gAdj (gVar w) (gVar u2), gAdj (gVar p2) (gVar u2), gAdj (gVar b') (gVar u2),
    gAdj (gVar w) (gVar u3), gAdj (gVar p3) (gVar u3), gAdj (gVar c') (gVar u3),
    gAdj (gVar w) (gVar u4), gAdj (gVar p4) (gVar u4), gAdj (gVar d') (gVar u4)
  ])))))

private def rel2Pred {V : Type*} (G : SimpleGraph V) (m p1 p2 x y : V) : Prop :=
  ∃ w u1 u2 : V,
    G.Adj m w ∧
    G.Adj w u1 ∧ G.Adj p1 u1 ∧ G.Adj x u1 ∧
    G.Adj w u2 ∧ G.Adj p2 u2 ∧ G.Adj y u2

private def rel3Pred {V : Type*} (G : SimpleGraph V) (m p1 p2 p3 x y z : V) : Prop :=
  ∃ w u1 u2 u3 : V,
    G.Adj m w ∧
    G.Adj w u1 ∧ G.Adj p1 u1 ∧ G.Adj x u1 ∧
    G.Adj w u2 ∧ G.Adj p2 u2 ∧ G.Adj y u2 ∧
    G.Adj w u3 ∧ G.Adj p3 u3 ∧ G.Adj z u3

private def rel4Pred {V : Type*} (G : SimpleGraph V) (m p1 p2 p3 p4 a b c d : V) : Prop :=
  ∃ w u1 u2 u3 u4 : V,
    G.Adj m w ∧
    G.Adj w u1 ∧ G.Adj p1 u1 ∧ G.Adj a u1 ∧
    G.Adj w u2 ∧ G.Adj p2 u2 ∧ G.Adj b u2 ∧
    G.Adj w u3 ∧ G.Adj p3 u3 ∧ G.Adj c u3 ∧
    G.Adj w u4 ∧ G.Adj p4 u4 ∧ G.Adj d u4

private theorem snoc3_castLE {V : Type*} {k : ℕ} (xs : Fin k → V) (w u1 u2 : V)
    (i : Fin k) :
    Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2
      (Fin.castLE (Nat.le_add_right k 3) i) = xs i := by
  have h1 : (Fin.castLE (Nat.le_add_right k 3) i : Fin (k + 3)) = i.castSucc.castSucc.castSucc := rfl
  rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem snoc4_castLE {V : Type*} {k : ℕ} (xs : Fin k → V) (w u1 u2 u3 : V)
    (i : Fin k) :
    Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3 (Fin.castLE (Nat.le_add_right k 4) i) = xs i := by
  have h1 : (Fin.castLE (Nat.le_add_right k 4) i : Fin (k + 4)) =
      i.castSucc.castSucc.castSucc.castSucc := rfl
  rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem snoc5_castLE {V : Type*} {k : ℕ} (xs : Fin k → V) (w u1 u2 u3 u4 : V)
    (i : Fin k) :
    Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3) u4
      (Fin.castLE (Nat.le_add_right k 5) i) = xs i := by
  have h1 : (Fin.castLE (Nat.le_add_right k 5) i : Fin (k + 5)) =
      i.castSucc.castSucc.castSucc.castSucc.castSucc := rfl
  rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
    Fin.snoc_castSucc]

private theorem realize_rel2G {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 12 ≤ k)
    (m : Fin 12) (x y : Fin k) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (rel2G hk m x y).Realize v xs ↔
      rel2Pred G (xs (Fin.castLE hk m)) (xs ⟨8, by omega⟩) (xs ⟨9, by omega⟩) (xs x) (xs y) := by
  let := G.structure
  simp only [rel2G, realize_exF, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_gAdj, realize_gVar, rel2Pred]
  refine exists_congr fun w => exists_congr fun u1 => exists_congr fun u2 => ?_
  have hw : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2 ⟨k, by omega⟩ = w := by
    change Fin.snoc (α := fun _ => V) _ u2 (Fin.last k).castSucc.castSucc = w
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hu1 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2 ⟨k + 1, by omega⟩ = u1 := by
    change Fin.snoc (α := fun _ => V) _ u2 (Fin.last (k + 1)).castSucc = u1
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hu2 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2 ⟨k + 2, by omega⟩ = u2 := by
    change Fin.snoc (α := fun _ => V) _ u2 (Fin.last (k + 2)) = u2
    rw [Fin.snoc_last]
  have hm := snoc3_castLE xs w u1 u2 (Fin.castLE hk m)
  have hp1 := snoc3_castLE xs w u1 u2 ⟨8, by omega⟩
  have hp2 := snoc3_castLE xs w u1 u2 ⟨9, by omega⟩
  have hx := snoc3_castLE xs w u1 u2 x
  have hy := snoc3_castLE xs w u1 u2 y
  dsimp only [Fin.castLE] at hm hp1 hp2 hx hy ⊢
  rw [hm, hw, hu1, hp1, hx, hu2, hp2, hy]

private theorem realize_rel3G {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 12 ≤ k)
    (m : Fin 12) (x y z : Fin k) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (rel3G hk m x y z).Realize v xs ↔
      rel3Pred G (xs (Fin.castLE hk m)) (xs ⟨8, by omega⟩) (xs ⟨9, by omega⟩) (xs ⟨10, by omega⟩)
        (xs x) (xs y) (xs z) := by
  let := G.structure
  simp only [rel3G, realize_exF, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_gAdj, realize_gVar, rel3Pred]
  refine exists_congr fun w => exists_congr fun u1 => exists_congr fun u2 =>
    exists_congr fun u3 => ?_
  have hw : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3 ⟨k, by omega⟩ = w := by
    change Fin.snoc (α := fun _ => V) _ u3 (Fin.last k).castSucc.castSucc.castSucc = w
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hu1 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3 ⟨k + 1, by omega⟩ = u1 := by
    change Fin.snoc (α := fun _ => V) _ u3 (Fin.last (k + 1)).castSucc.castSucc = u1
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hu2 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3 ⟨k + 2, by omega⟩ = u2 := by
    change Fin.snoc (α := fun _ => V) _ u3 (Fin.last (k + 2)).castSucc = u2
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hu3 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3 ⟨k + 3, by omega⟩ = u3 := by
    change Fin.snoc (α := fun _ => V) _ u3 (Fin.last (k + 3)) = u3
    rw [Fin.snoc_last]
  have hm := snoc4_castLE xs w u1 u2 u3 (Fin.castLE hk m)
  have hp1 := snoc4_castLE xs w u1 u2 u3 ⟨8, by omega⟩
  have hp2 := snoc4_castLE xs w u1 u2 u3 ⟨9, by omega⟩
  have hp3 := snoc4_castLE xs w u1 u2 u3 ⟨10, by omega⟩
  have hx := snoc4_castLE xs w u1 u2 u3 x
  have hy := snoc4_castLE xs w u1 u2 u3 y
  have hz := snoc4_castLE xs w u1 u2 u3 z
  dsimp only [Fin.castLE] at hm hp1 hp2 hp3 hx hy hz ⊢
  rw [hm, hw, hu1, hp1, hx, hu2, hp2, hy, hu3, hp3, hz]

private theorem realize_rel4G {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 12 ≤ k)
    (m : Fin 12) (a b c d : Fin k) (v : Empty → V) (xs : Fin k → V) :
    let := G.structure
    (rel4G hk m a b c d).Realize v xs ↔
      rel4Pred G (xs (Fin.castLE hk m)) (xs ⟨8, by omega⟩) (xs ⟨9, by omega⟩)
        (xs ⟨10, by omega⟩) (xs ⟨11, by omega⟩) (xs a) (xs b) (xs c) (xs d) := by
  let := G.structure
  simp only [rel4G, realize_exF, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_gAdj, realize_gVar, rel4Pred]
  refine exists_congr fun w => exists_congr fun u1 => exists_congr fun u2 =>
    exists_congr fun u3 => exists_congr fun u4 => ?_
  have hw : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3) u4
      ⟨k, by omega⟩ = w := by
    change Fin.snoc (α := fun _ => V) _ u4 (Fin.last k).castSucc.castSucc.castSucc.castSucc = w
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hu1 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3) u4
      ⟨k + 1, by omega⟩ = u1 := by
    change Fin.snoc (α := fun _ => V) _ u4 (Fin.last (k + 1)).castSucc.castSucc.castSucc = u1
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hu2 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3) u4
      ⟨k + 2, by omega⟩ = u2 := by
    change Fin.snoc (α := fun _ => V) _ u4 (Fin.last (k + 2)).castSucc.castSucc = u2
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hu3 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3) u4
      ⟨k + 3, by omega⟩ = u3 := by
    change Fin.snoc (α := fun _ => V) _ u4 (Fin.last (k + 3)).castSucc = u3
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hu4 : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V)
      (Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) xs w) u1) u2) u3) u4
      ⟨k + 4, by omega⟩ = u4 := by
    change Fin.snoc (α := fun _ => V) _ u4 (Fin.last (k + 4)) = u4
    rw [Fin.snoc_last]
  have hm := snoc5_castLE xs w u1 u2 u3 u4 (Fin.castLE hk m)
  have hp1 := snoc5_castLE xs w u1 u2 u3 u4 ⟨8, by omega⟩
  have hp2 := snoc5_castLE xs w u1 u2 u3 u4 ⟨9, by omega⟩
  have hp3 := snoc5_castLE xs w u1 u2 u3 u4 ⟨10, by omega⟩
  have hp4 := snoc5_castLE xs w u1 u2 u3 u4 ⟨11, by omega⟩
  have ha := snoc5_castLE xs w u1 u2 u3 u4 a
  have hb := snoc5_castLE xs w u1 u2 u3 u4 b
  have hc := snoc5_castLE xs w u1 u2 u3 u4 c
  have hd := snoc5_castLE xs w u1 u2 u3 u4 d
  dsimp only [Fin.castLE] at hm hp1 hp2 hp3 hp4 ha hb hc hd ⊢
  rw [hm, hw, hu1, hp1, ha, hu2, hp2, hb, hu3, hp3, hc, hu4, hp4, hd]


private abbrev hasLtG {k : ℕ} (hk : 12 ≤ k) (x y : Fin k) : Language.graph.BoundedFormula Empty k :=
  rel2G hk 2 x y

private abbrev hasSuccG {k : ℕ} (hk : 12 ≤ k) (x y : Fin k) : Language.graph.BoundedFormula Empty k :=
  rel2G hk 3 x y

private abbrev hasAddG {k : ℕ} (hk : 12 ≤ k) (x y z : Fin k) : Language.graph.BoundedFormula Empty k :=
  rel3G hk 4 x y z

private abbrev hasMulG {k : ℕ} (hk : 12 ≤ k) (x y z : Fin k) : Language.graph.BoundedFormula Empty k :=
  rel3G hk 5 x y z

private abbrev hasPairG {k : ℕ} (hk : 12 ≤ k) (x y z : Fin k) : Language.graph.BoundedFormula Empty k :=
  rel3G hk 6 x y z

private abbrev hasEvalG {k : ℕ} (hk : 12 ≤ k) (vk vc vn vy : Fin k) :
    Language.graph.BoundedFormula Empty k :=
  rel4G hk 7 vk vc vn vy

private def axDomOrder : Language.graph.BoundedFormula Empty 12 :=
  andListG [
    isDomG (le_refl 12) ⟨1, by omega⟩,
    allDomG (le_refl 12) (notF (hasLtG (by omega) ⟨12, by omega⟩ ⟨12, by omega⟩)),
    allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega)
      ((hasLtG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩).imp
        ((hasLtG (by omega) ⟨13, by omega⟩ ⟨14, by omega⟩).imp
          (hasLtG (by omega) ⟨12, by omega⟩ ⟨14, by omega⟩))))),
    allDomG (le_refl 12) (allDomG (by omega)
      (orF (hasLtG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩)
        (orF (gEq (gVar ⟨12, by omega⟩) (gVar ⟨13, by omega⟩))
          (hasLtG (by omega) ⟨13, by omega⟩ ⟨12, by omega⟩)))),
    allDomG (le_refl 12) (notF (hasLtG (by omega) ⟨12, by omega⟩ ⟨1, by omega⟩)),
    allDomG (le_refl 12) (allDomG (by omega)
      ((hasSuccG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩).imp
        (hasLtG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩))),
    allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega)
      ((hasSuccG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩).imp
        ((hasLtG (by omega) ⟨12, by omega⟩ ⟨14, by omega⟩).imp
          (notF (hasLtG (by omega) ⟨14, by omega⟩ ⟨13, by omega⟩)))))),
    allDomG (le_refl 12)
      (orF (gEq (gVar ⟨12, by omega⟩) (gVar ⟨1, by omega⟩))
        (exDomG (by omega) (hasSuccG (by omega) ⟨13, by omega⟩ ⟨12, by omega⟩)))
  ]

private def axArith : Language.graph.BoundedFormula Empty 12 :=
  andListG [
    allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega)
      ((hasAddG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩).imp
        (andF
          ((gEq (gVar ⟨13, by omega⟩) (gVar ⟨1, by omega⟩)).imp
            (gEq (gVar ⟨14, by omega⟩) (gVar ⟨12, by omega⟩)))
          (allDomG (by omega)
            ((hasSuccG (by omega) ⟨15, by omega⟩ ⟨13, by omega⟩).imp
              (exDomG (by omega)
                (andF (hasSuccG (by omega) ⟨16, by omega⟩ ⟨14, by omega⟩)
                  (hasAddG (by omega) ⟨12, by omega⟩ ⟨15, by omega⟩ ⟨16, by omega⟩))))))))),
    allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega)
      ((hasMulG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩).imp
        (andF
          ((gEq (gVar ⟨13, by omega⟩) (gVar ⟨1, by omega⟩)).imp
            (gEq (gVar ⟨14, by omega⟩) (gVar ⟨1, by omega⟩)))
          (allDomG (by omega)
            ((hasSuccG (by omega) ⟨15, by omega⟩ ⟨13, by omega⟩).imp
              (exDomG (by omega)
                (andF (hasAddG (by omega) ⟨16, by omega⟩ ⟨12, by omega⟩ ⟨14, by omega⟩)
                  (hasMulG (by omega) ⟨12, by omega⟩ ⟨15, by omega⟩ ⟨16, by omega⟩))))))))),
    allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega)
      ((hasPairG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩).imp
        (andF
          ((hasLtG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩).imp
            (exDomG (by omega)
              (andF (hasMulG (by omega) ⟨13, by omega⟩ ⟨13, by omega⟩ ⟨15, by omega⟩)
                (hasAddG (by omega) ⟨15, by omega⟩ ⟨12, by omega⟩ ⟨14, by omega⟩))))
          ((notF (hasLtG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩)).imp
            (exDomG (by omega) (exDomG (by omega)
              (andListG [
                hasMulG (by omega) ⟨12, by omega⟩ ⟨12, by omega⟩ ⟨15, by omega⟩,
                hasAddG (by omega) ⟨15, by omega⟩ ⟨12, by omega⟩ ⟨16, by omega⟩,
                hasAddG (by omega) ⟨16, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩
              ]))))))))
  ]

private def axEvalBase : Language.graph.BoundedFormula Empty 12 :=
  allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega) (allDomG (by omega)
    ((hasEvalG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩ ⟨15, by omega⟩).imp
      (andListG [
        notF (gEq (gVar ⟨12, by omega⟩) (gVar ⟨1, by omega⟩)),
        hasLtG (by omega) ⟨14, by omega⟩ ⟨12, by omega⟩,
        (gEq (gVar ⟨13, by omega⟩) (gVar ⟨1, by omega⟩)).imp
          (andF (hasLtG (by omega) ⟨14, by omega⟩ ⟨12, by omega⟩)
            (gEq (gVar ⟨15, by omega⟩) (gVar ⟨1, by omega⟩))),
        (hasSuccG (by omega) ⟨1, by omega⟩ ⟨13, by omega⟩).imp
          (andF (hasLtG (by omega) ⟨14, by omega⟩ ⟨12, by omega⟩)
            (hasSuccG (by omega) ⟨14, by omega⟩ ⟨15, by omega⟩)),
        allDomG (by omega)
          ((hasSuccG (by omega) ⟨1, by omega⟩ ⟨16, by omega⟩).imp
            ((hasSuccG (by omega) ⟨16, by omega⟩ ⟨13, by omega⟩).imp
              (andF (hasLtG (by omega) ⟨14, by omega⟩ ⟨12, by omega⟩)
                (exDomG (by omega) (hasPairG (by omega) ⟨15, by omega⟩ ⟨17, by omega⟩ ⟨14, by omega⟩))))),
        allDomG (by omega) (allDomG (by omega)
          ((hasSuccG (by omega) ⟨1, by omega⟩ ⟨16, by omega⟩).imp
            ((hasSuccG (by omega) ⟨16, by omega⟩ ⟨17, by omega⟩).imp
              ((hasSuccG (by omega) ⟨17, by omega⟩ ⟨13, by omega⟩).imp
                (andF (hasLtG (by omega) ⟨14, by omega⟩ ⟨12, by omega⟩)
                  (exDomG (by omega) (hasPairG (by omega) ⟨18, by omega⟩ ⟨15, by omega⟩ ⟨14, by omega⟩)))))))
      ])))))

private def axEvalStep : Language.graph.BoundedFormula Empty 12 :=
  -- Variables 12..15 = k, c, n, y; 16..19 = v1, v2, v3, v4; 20..26 = c', m, q, r, cf, cg
  allDomG (le_refl 12) (allDomG (by omega) (allDomG (by omega) (allDomG (by omega)
    ((hasEvalG (by omega) ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩ ⟨15, by omega⟩).imp
      (allDomG (by omega) (allDomG (by omega) (allDomG (by omega) (allDomG (by omega)
        ((hasSuccG (by omega) ⟨1, by omega⟩ ⟨16, by omega⟩).imp
          ((hasSuccG (by omega) ⟨16, by omega⟩ ⟨17, by omega⟩).imp
            ((hasSuccG (by omega) ⟨17, by omega⟩ ⟨18, by omega⟩).imp
              ((hasSuccG (by omega) ⟨18, by omega⟩ ⟨19, by omega⟩).imp
                ((hasLtG (by omega) ⟨18, by omega⟩ ⟨13, by omega⟩).imp
                  (exDomG (by omega) (exDomG (by omega) (exDomG (by omega) (exDomG (by omega)
                    (exDomG (by omega) (exDomG (by omega)
                      (andListG [
                        hasAddG (by omega) ⟨20, by omega⟩ ⟨19, by omega⟩ ⟨13, by omega⟩,
                        hasMulG (by omega) ⟨19, by omega⟩ ⟨21, by omega⟩ ⟨22, by omega⟩,
                        hasAddG (by omega) ⟨22, by omega⟩ ⟨23, by omega⟩ ⟨20, by omega⟩,
                        hasLtG (by omega) ⟨23, by omega⟩ ⟨19, by omega⟩,
                        hasPairG (by omega) ⟨24, by omega⟩ ⟨25, by omega⟩ ⟨21, by omega⟩,
                        -- r = 0 (pair cf cg)
                        (gEq (gVar ⟨23, by omega⟩) (gVar ⟨1, by omega⟩)).imp
                          (exDomG (by omega) (exDomG (by omega)
                            (andListG [
                              hasEvalG (by omega) ⟨12, by omega⟩ ⟨24, by omega⟩ ⟨14, by omega⟩ ⟨26, by omega⟩,
                              hasEvalG (by omega) ⟨12, by omega⟩ ⟨25, by omega⟩ ⟨14, by omega⟩ ⟨27, by omega⟩,
                              hasPairG (by omega) ⟨26, by omega⟩ ⟨27, by omega⟩ ⟨15, by omega⟩
                            ]))),
                        -- r = 1 (prec cf cg)
                        (gEq (gVar ⟨23, by omega⟩) (gVar ⟨16, by omega⟩)).imp
                          (exDomG (by omega) (exDomG (by omega)
                            (andListG [
                              hasPairG (by omega) ⟨26, by omega⟩ ⟨27, by omega⟩ ⟨14, by omega⟩,
                              (gEq (gVar ⟨27, by omega⟩) (gVar ⟨1, by omega⟩)).imp
                                (hasEvalG (by omega) ⟨12, by omega⟩ ⟨24, by omega⟩ ⟨26, by omega⟩ ⟨15, by omega⟩),
                              allDomG (by omega)
                                ((hasSuccG (by omega) ⟨28, by omega⟩ ⟨27, by omega⟩).imp
                                  (exDomG (by omega) (exDomG (by omega) (exDomG (by omega)
                                    (exDomG (by omega) (exDomG (by omega)
                                      (andListG [
                                        hasSuccG (by omega) ⟨29, by omega⟩ ⟨12, by omega⟩,
                                        hasPairG (by omega) ⟨26, by omega⟩ ⟨28, by omega⟩ ⟨31, by omega⟩,
                                        hasEvalG (by omega) ⟨29, by omega⟩ ⟨13, by omega⟩ ⟨31, by omega⟩ ⟨30, by omega⟩,
                                        hasPairG (by omega) ⟨28, by omega⟩ ⟨30, by omega⟩ ⟨32, by omega⟩,
                                        hasPairG (by omega) ⟨26, by omega⟩ ⟨32, by omega⟩ ⟨33, by omega⟩,
                                        hasEvalG (by omega) ⟨12, by omega⟩ ⟨25, by omega⟩ ⟨33, by omega⟩ ⟨15, by omega⟩
                                      ])))))))
                            ]))),
                        -- r = 2 (comp cf cg)
                        (gEq (gVar ⟨23, by omega⟩) (gVar ⟨17, by omega⟩)).imp
                          (exDomG (by omega)
                            (andF
                              (hasEvalG (by omega) ⟨12, by omega⟩ ⟨25, by omega⟩ ⟨14, by omega⟩ ⟨26, by omega⟩)
                              (hasEvalG (by omega) ⟨12, by omega⟩ ⟨24, by omega⟩ ⟨26, by omega⟩ ⟨15, by omega⟩))),
                        -- r = 3 (rfind' m)
                        (gEq (gVar ⟨23, by omega⟩) (gVar ⟨18, by omega⟩)).imp
                          (exDomG (by omega) (exDomG (by omega) (exDomG (by omega)
                            (andListG [
                              hasPairG (by omega) ⟨26, by omega⟩ ⟨27, by omega⟩ ⟨14, by omega⟩,
                              hasEvalG (by omega) ⟨12, by omega⟩ ⟨21, by omega⟩ ⟨14, by omega⟩ ⟨28, by omega⟩,
                              (gEq (gVar ⟨28, by omega⟩) (gVar ⟨1, by omega⟩)).imp
                                (gEq (gVar ⟨15, by omega⟩) (gVar ⟨27, by omega⟩)),
                              (notF (gEq (gVar ⟨28, by omega⟩) (gVar ⟨1, by omega⟩))).imp
                                (exDomG (by omega) (exDomG (by omega) (exDomG (by omega)
                                  (andListG [
                                    hasSuccG (by omega) ⟨29, by omega⟩ ⟨12, by omega⟩,
                                    hasSuccG (by omega) ⟨27, by omega⟩ ⟨30, by omega⟩,
                                    hasPairG (by omega) ⟨26, by omega⟩ ⟨30, by omega⟩ ⟨31, by omega⟩,
                                    hasEvalG (by omega) ⟨29, by omega⟩ ⟨13, by omega⟩ ⟨31, by omega⟩ ⟨15, by omega⟩
                                  ]))))
                            ]))))
                      ]))))))))))))))))))))

private def graphAxioms : Language.graph.BoundedFormula Empty 12 :=
  andListG [axDomOrder, axArith, axEvalBase, axEvalStep]

private def evalTailG (n : ℕ) : Language.graph.BoundedFormula Empty (12 + n + 1) :=
  exDomG (by omega) (exDomG (by omega)
    (hasEvalG (by omega) ⟨12 + n + 1, by omega⟩ ⟨12 + n, by omega⟩ ⟨1, by omega⟩ ⟨12 + n + 2, by omega⟩))

private def wrapNatChainG :
    (k : ℕ) → Language.graph.BoundedFormula Empty (12 + k + 1) →
      Language.graph.BoundedFormula Empty 13
  | 0, φ => φ
  | k + 1, φ =>
    wrapNatChainG k (exDomG (by omega)
      (andF (hasSuccG (by omega) ⟨12 + k, by omega⟩ ⟨12 + k + 1, by omega⟩) φ))

private def eq12_1G : Language.graph.BoundedFormula Empty 13 :=
  gEq (gVar ⟨12, by omega⟩) (gVar ⟨1, by omega⟩)

private def graphHaltingSentence (n : ℕ) : Language.graph.Sentence :=
  exNG 12 (andF graphAxioms
    (exDomG (le_refl 12) (andF eq12_1G
      (wrapNatChainG n (evalTailG n)))))


private theorem fin_snoc_lt {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) (i : Fin (n + 1))
    (h : i.1 < n) : Fin.snoc (α := fun _ => α) xs a i = xs ⟨i.1, h⟩ := by
  rcases i with ⟨val, _⟩
  change Fin.snoc (α := fun _ => α) xs a (⟨val, h⟩ : Fin n).castSucc = xs ⟨val, h⟩
  rw [Fin.snoc_castSucc]

private theorem fin_snoc_eq {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) (i : Fin (n + 1))
    (h : i.1 = n) : Fin.snoc (α := fun _ => α) xs a i = a := by
  have : i = Fin.last n := Fin.ext h
  rw [this, Fin.snoc_last]

private theorem fin_snoc_val {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) (k : ℕ) (hk : k < n + 1) :
    Fin.snoc (α := fun _ => α) xs a ⟨k, hk⟩ = if h : k < n then xs ⟨k, h⟩ else a := by
  by_cases h : k < n
  · simp [h, fin_snoc_lt xs a ⟨k, hk⟩ h]
  · have heq : (⟨k, hk⟩ : Fin (n + 1)).1 = n := by dsimp; omega
    simp [h, fin_snoc_eq xs a ⟨k, hk⟩ heq]

private theorem fin_snoc_append {V : Type*} {n k : ℕ} (xs : Fin n → V) (ys : Fin k → V) (a : V) :
    Fin.snoc (α := fun _ => V) (Fin.append xs ys) a = Fin.append xs (Fin.snoc (α := fun _ => V) ys a) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change _ = Fin.append xs (Fin.snoc (α := fun _ => V) ys a) (Fin.natAdd n (Fin.last k))
    rw [Fin.append_right, Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc]
    cases j using Fin.addCases with
    | left j₁ =>
      change Fin.append xs ys (Fin.castAdd k j₁) =
        Fin.append xs (Fin.snoc (α := fun _ => V) ys a) (Fin.castAdd (k + 1) j₁)
      rw [Fin.append_left, Fin.append_left]
    | right j₂ =>
      change Fin.append xs ys (Fin.natAdd n j₂) =
        Fin.append xs (Fin.snoc (α := fun _ => V) ys a) (Fin.natAdd n j₂.castSucc)
      rw [Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem fin_snoc_append_init {V : Type*} {n k : ℕ} (xs : Fin n → V) (ys : Fin (k + 1) → V) :
    Fin.snoc (α := fun _ => V) (Fin.append xs (Fin.init ys)) (ys (Fin.last k)) = Fin.append xs ys := by
  rw [fin_snoc_append, Fin.snoc_init_self]

private theorem realize_exNG {V : Type*} [Language.graph.Structure V] :
    ∀ (k : ℕ) {n : ℕ} (φ : Language.graph.BoundedFormula Empty (n + k))
      (v : Empty → V) (xs : Fin n → V),
      (exNG k φ).Realize v xs ↔ ∃ ys : Fin k → V, φ.Realize v (Fin.append xs ys)
  | 0, n, φ, v, xs => by
    simp only [exNG]
    have h_app : ∀ ys : Fin 0 → V, Fin.append xs ys = xs := by
      intro ys; funext i; cases i using Fin.addCases with
      | left j => exact Fin.append_left xs ys j
      | right j => exact Fin.elim0 j
    constructor
    · intro h; refine ⟨Fin.elim0, ?_⟩; rwa [h_app]
    · rintro ⟨ys, h⟩; rwa [h_app] at h
  | k + 1, n, φ, v, xs => by
    simp only [exNG]
    rw [realize_exNG k (exF φ) v xs]
    constructor
    · rintro ⟨ys, h⟩
      rw [realize_exF] at h
      rcases h with ⟨a, ha⟩
      refine ⟨Fin.snoc (α := fun _ => V) ys a, ?_⟩
      rwa [← fin_snoc_append]
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ?_⟩
      rw [realize_exF]
      refine ⟨ys (Fin.last k), ?_⟩
      rwa [fin_snoc_append_init]

private theorem realize_wrapNatChainG {V : Type*} {G : SimpleGraph V} (ms : Fin 12 → V) :
    ∀ (k : ℕ) (φ : Language.graph.BoundedFormula Empty (12 + (k + 1)))
      (x₀ : V) (_hdom0 : G.Adj (ms 0) x₀),
      let := G.structure
      (wrapNatChainG k φ).Realize Empty.elim (Fin.snoc ms x₀) →
      ∃ (xs : Fin (k + 1) → V),
        xs 0 = x₀ ∧ (∀ i, G.Adj (ms 0) (xs i)) ∧
        (∀ i : Fin k, rel2Pred G (ms 3) (ms 8) (ms 9) (xs i.castSucc) (xs i.succ)) ∧
        φ.Realize Empty.elim (Fin.append ms xs)
  | 0, φ, x₀, hdom0, h => by
    let := G.structure
    have h_app : Fin.append ms (![x₀] : Fin 1 → V) = Fin.snoc (α := fun _ => V) ms x₀ := by
      funext i
      cases i using Fin.addCases with
      | left j =>
        change Fin.append ms (![x₀] : Fin 1 → V) (Fin.castAdd 1 j) = Fin.snoc (α := fun _ => V) ms x₀ j.castSucc
        rw [Fin.append_left, Fin.snoc_castSucc]
      | right j =>
        fin_cases j
        change Fin.append ms (![x₀] : Fin 1 → V) (Fin.natAdd 12 0) = Fin.snoc (α := fun _ => V) ms x₀ (Fin.last 12)
        rw [Fin.append_right, Fin.snoc_last]; rfl
    refine ⟨![x₀], rfl, fun i => by fin_cases i; exact hdom0, fun i => Fin.elim0 i, ?_⟩
    exact (congrArg (φ.Realize Empty.elim) h_app).mpr h
  | k + 1, φ, x₀, hdom0, h => by
    let := G.structure
    rcases realize_wrapNatChainG ms k _ x₀ hdom0 h with ⟨xs, hx0, hdom, hsucc, hstep⟩
    simp only [realize_exDomG] at hstep
    rcases hstep with ⟨x_next, hdom_next, hand⟩
    simp only [realize_andF, hasSuccG, realize_rel2G] at hand
    rcases hand with ⟨hs_next, hφ⟩
    have hms3 : Fin.snoc (α := fun _ => V) (Fin.append ms xs) x_next (Fin.castLE (by omega) (3 : Fin 12)) = ms 3 := by
      simp [Fin.snoc, Fin.append, Fin.addCases, show 3 < 12 + (k + 1) by omega]; congr 1
    have hms8 : Fin.snoc (α := fun _ => V) (Fin.append ms xs) x_next ⟨8, by omega⟩ = ms 8 := by
      simp [Fin.snoc, Fin.append, Fin.addCases, show 8 < 12 + (k + 1) by omega]
    have hms9 : Fin.snoc (α := fun _ => V) (Fin.append ms xs) x_next ⟨9, by omega⟩ = ms 9 := by
      simp [Fin.snoc, Fin.append, Fin.addCases, show 9 < 12 + (k + 1) by omega]
    have hxk : Fin.snoc (α := fun _ => V) (Fin.append ms xs) x_next ⟨12 + k, by omega⟩ = xs (Fin.last k) := by
      rw [Fin.snoc, dif_pos (show 12 + k < 12 + (k + 1) by omega)]
      change Fin.append ms xs (Fin.natAdd 12 (Fin.last k)) = xs (Fin.last k)
      rw [Fin.append_right]
    have hxlast : Fin.snoc (α := fun _ => V) (Fin.append ms xs) x_next ⟨12 + k + 1, by omega⟩ = x_next := by
      simp [Fin.snoc, show ¬ (12 + k + 1 < 12 + (k + 1)) by omega]
    rw [hms3, hms8, hms9, hxk, hxlast] at hs_next
    refine ⟨Fin.snoc (α := fun _ => V) xs x_next, ?_, ?_, ?_, ?_⟩
    · change Fin.snoc (α := fun _ => V) xs x_next (0 : Fin (k + 1)).castSucc = x₀
      rw [Fin.snoc_castSucc, hx0]
    · intro i; cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hdom_next
      | cast j => rw [Fin.snoc_castSucc]; exact hdom j
    · intro i; cases i using Fin.lastCases with
      | last =>
        change rel2Pred G (ms 3) (ms 8) (ms 9) (Fin.snoc (α := fun _ => V) xs x_next (Fin.last k).castSucc)
          (Fin.snoc (α := fun _ => V) xs x_next (Fin.last (k + 1)))
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hs_next
      | cast j =>
        change rel2Pred G (ms 3) (ms 8) (ms 9)
          (Fin.snoc (α := fun _ => V) xs x_next (j.castSucc : Fin (k + 1)).castSucc)
          (Fin.snoc (α := fun _ => V) xs x_next (j.succ : Fin (k + 1)).castSucc)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hsucc j
    · rwa [← fin_snoc_append]

private theorem graphHaltingSentence_sound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    @Language.Sentence.Realize _ V G.structure (graphHaltingSentence n) →
    ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom := by
  intro hsent
  let := G.structure
  unfold Language.Sentence.Realize Language.Formula.Realize at hsent
  simp only [graphHaltingSentence] at hsent
  rw [realize_exNG (V := V)] at hsent
  rcases hsent with ⟨ms', hbody⟩
  let ms : Fin 12 → V := fun i => Fin.append (default : Fin 0 → V) ms' i
  have hbody' : (andF graphAxioms (exDomG (le_refl 12) (andF eq12_1G
      (wrapNatChainG n (evalTailG n))))).Realize Empty.elim ms := by
    convert hbody using 2
  rw [realize_andF] at hbody'
  rcases hbody' with ⟨hax, hex0⟩
  simp only [realize_exDomG] at hex0
  rcases hex0 with ⟨x₀, hx0_dom, hx0_eq_and⟩
  simp only [eq12_1G, realize_andF, realize_gEq, realize_gVar] at hx0_eq_and
  rcases hx0_eq_and with ⟨hx0_eq, hchain⟩
  have hms1 : Fin.snoc (α := fun _ => V) ms x₀ ⟨1, by omega⟩ = ms 1 := by simp [Fin.snoc]
  have hms12 : Fin.snoc (α := fun _ => V) ms x₀ ⟨12, by omega⟩ = x₀ := by simp [Fin.snoc]
  rw [hms1, hms12] at hx0_eq
  subst hx0_eq
  rcases realize_wrapNatChainG ms n (evalTailG n) (ms 1) hx0_dom hchain with
    ⟨xs, hxs0, hxs_dom, hxs_succ, htail⟩
  -- Unpack evalTailG
  simp only [evalTailG, realize_exDomG, hasEvalG, realize_rel4G] at htail
  rcases htail with ⟨vk_val, hvk_dom, vy_val, hvy_dom, heval⟩
  -- Define domain D and relations
  let D := { x : V // G.Adj (ms 0) x }
  let vZero : D := ⟨ms 1, hx0_dom⟩
  let lt : D → D → Prop := fun x y => rel2Pred G (ms 2) (ms 8) (ms 9) x.1 y.1
  let succ : D → D → Prop := fun x y => rel2Pred G (ms 3) (ms 8) (ms 9) x.1 y.1
  let add : D → D → D → Prop := fun x y z => rel3Pred G (ms 4) (ms 8) (ms 9) (ms 10) x.1 y.1 z.1
  let mul : D → D → D → Prop := fun x y z => rel3Pred G (ms 5) (ms 8) (ms 9) (ms 10) x.1 y.1 z.1
  let pair : D → D → D → Prop := fun x y z => rel3Pred G (ms 6) (ms 8) (ms 9) (ms 10) x.1 y.1 z.1
  let evalR : D → D → D → D → Prop := fun k c n y =>
    rel4Pred G (ms 7) (ms 8) (ms 9) (ms 10) (ms 11) k.1 c.1 n.1 y.1
  -- Extract graphAxioms components
  simp only [graphAxioms, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hax
  rcases hax with ⟨hdom, harith, hebase, hestep⟩
  -- Unpack axDomOrder
  simp only [axDomOrder, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hdom
  rcases hdom with ⟨_, h_irrefl, h_trans, h_trich, h_not_lt0, h_succ_lt, h_no_betw, h_pred⟩
  have hlt_irrefl : ∀ x : D, ¬ lt x x := by
    intro x; simp only [realize_allDomG, realize_notF, realize_rel2G] at h_irrefl
    have := h_irrefl x.1 x.2; simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this; exact this
  have hlt_trans : ∀ x y z : D, lt x y → lt y z → lt x z := by
    intro x y z h1 h2
    simp only [realize_allDomG, BoundedFormula.realize_imp, realize_rel2G] at h_trans
    have := h_trans x.1 x.2 y.1 y.2 z.1 z.2
    simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this
    exact this h1 h2
  have hlt_trich : ∀ x y : D, lt x y ∨ x = y ∨ lt y x := by
    intro x y
    simp only [realize_allDomG, realize_orF, realize_gEq, realize_gVar, realize_rel2G] at h_trich
    have := h_trich x.1 x.2 y.1 y.2
    simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)
  have hnot_lt0 : ∀ x : D, ¬ lt x vZero := by
    intro x; simp only [realize_allDomG, realize_notF, realize_rel2G] at h_not_lt0
    have := h_not_lt0 x.1 x.2; simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this; exact this
  have hsucc_lt : ∀ x y : D, succ x y → lt x y := by
    intro x y h1
    simp only [realize_allDomG, BoundedFormula.realize_imp, realize_rel2G] at h_succ_lt
    have := h_succ_lt x.1 x.2 y.1 y.2
    simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this; exact this h1
  have hsucc_no_betw : ∀ x y z : D, succ x y → lt x z → ¬ lt z y := by
    intro x y z h1 h2
    simp only [realize_allDomG, BoundedFormula.realize_imp, realize_notF, realize_rel2G] at h_no_betw
    have := h_no_betw x.1 x.2 y.1 y.2 z.1 z.2
    simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this; exact this h1 h2
  have heq_zero_or_succ : ∀ y : D, y = vZero ∨ ∃ x : D, succ x y := by
    intro y
    simp only [realize_allDomG, realize_orF, realize_gEq, realize_gVar, realize_exDomG, realize_rel2G] at h_pred
    have := h_pred y.1 y.2
    simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at this
    rcases this with h | ⟨x, hx, hs⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨⟨x, hx⟩, hs⟩
  -- Define val : D → ℕ
  let : DecidablePred (fun x : V => G.Adj (ms 0) x) := Classical.decPred _
  let : DecidableEq D := Classical.decEq D
  let : Fintype D := Subtype.fintype (fun x => G.Adj (ms 0) x)
  let : DecidableRel lt := Classical.decRel lt
  let val : D → ℕ := fun x => (Finset.univ.filter (fun z : D => lt z x)).card
  have hlt_val : ∀ x y : D, lt x y → val x < val y := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, ?_⟩
      simp [Finset.mem_filter, hlt_irrefl]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hlt_trans z x y hz hxy
  have hval_inj : ∀ x y : D, val x = val y → x = y := by
    intro x y hxy
    rcases hlt_trich x y with h | rfl | h
    · exact absurd hxy (ne_of_lt (hlt_val x y h))
    · rfl
    · exact absurd hxy (ne_of_gt (hlt_val y x h))
  have hval_zero : val vZero = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _; exact hnot_lt0 z
  have hlt_iff_val : ∀ x y : D, lt x y ↔ val x < val y := by
    intro x y
    refine ⟨hlt_val x y, fun h => ?_⟩
    rcases hlt_trich x y with h' | rfl | h'
    · exact h'
    · exact absurd h (lt_irrefl _)
    · exact absurd (hlt_val y x h') (not_lt.mpr (le_of_lt h))
  have hval_succ : ∀ x y : D, succ x y → val y = val x + 1 := by
    intro x y hxy
    have heq : Finset.univ.filter (fun z : D => lt z y) =
        insert x (Finset.univ.filter (fun z : D => lt z x)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hzy
        rcases hlt_trich z x with hzx | rfl | hxz
        · exact Or.inr hzx
        · exact Or.inl rfl
        · exact absurd hzy (hsucc_no_betw x y z hxy hxz)
      · rintro (rfl | hzx)
        · exact hsucc_lt z y hxy
        · exact hlt_trans z x y hzx (hsucc_lt x y hxy)
    change (Finset.univ.filter (fun z : D => lt z y)).card = _
    rw [heq, Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, hlt_irrefl]
  have hexists_val_le : ∀ (x : D) (m : ℕ), m ≤ val x → ∃ z : D, val z = m := by
    intro x m hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm
    induction d generalizing x with
    | zero => exact ⟨x, by omega⟩
    | succ d ih =>
      have hxne : x ≠ vZero := by
        intro heq; rw [heq, hval_zero] at hd; omega
      rcases (heq_zero_or_succ x).resolve_left hxne with ⟨x', hx'⟩
      have hvx' := hval_succ x' x hx'
      exact ih x' (by omega) (by omega)
  have hexists_succ_of_val : ∀ (x y : D), val x + 1 = val y → succ x y := by
    intro x y hxy
    have hyne : y ≠ vZero := by intro heq; rw [heq, hval_zero] at hxy; omega
    rcases (heq_zero_or_succ y).resolve_left hyne with ⟨x', hx'⟩
    have hvx' := hval_succ x' y hx'
    have hx'eq : x' = x := hval_inj x' x (by omega)
    rwa [← hx'eq]
  -- Unpack axArith
  simp only [axArith, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at harith
  rcases harith with ⟨h_add_ax, h_mul_ax, h_pair_ax⟩
  have hadd_sound : ∀ x y z : D, add x y z → val x + val y = val z := by
    intro x y z hxyz
    have H : ∀ (m : ℕ) (y z : D), val y = m → add x y z → val x + m = val z := by
      intro m
      induction m with
      | zero =>
        intro y z hy0 hadd
        have hyz : y = vZero := hval_inj y vZero (by rw [hy0, hval_zero])
        simp only [realize_allDomG, BoundedFormula.realize_imp, realize_andF,
          realize_gEq, realize_gVar, realize_rel3G] at h_add_ax
        have h1 := (h_add_ax x.1 x.2 y.1 y.2 z.1 z.2 hadd).1
        simp only [Nat.reduceLT, Nat.reduceAdd, fin_snoc_val, ↓reduceDIte] at h1
        have hzx : z = x := Subtype.ext (h1 (congrArg Subtype.val hyz))
        rw [hzx, Nat.add_zero]
      | succ m ih =>
        intro y z hym hadd
        have hyne : y ≠ vZero := by intro heq; rw [heq, hval_zero] at hym; omega
        rcases (heq_zero_or_succ y).resolve_left hyne with ⟨y', hy'⟩
        have hvy' : val y' = m := by have := hval_succ y' y hy'; omega
        simp only [realize_allDomG, BoundedFormula.realize_imp, realize_andF,
          realize_gEq, realize_gVar, realize_exDomG, realize_rel2G, realize_rel3G] at h_add_ax
        have h2 := (h_add_ax x.1 x.2 y.1 y.2 z.1 z.2 hadd).2 y'.1 y'.2
        simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at h2
        rcases h2 hy' with ⟨z', hz'_dom, hz's, hadd'⟩
        have hvz' := hval_succ ⟨z', hz'_dom⟩ z hz's
        have ih' := ih y' ⟨z', hz'_dom⟩ hvy' hadd'
        omega
    exact H (val y) y z rfl hxyz
  have hmul_sound : ∀ x y z : D, mul x y z → val x * val y = val z := by
    intro x y z hxyz
    have H : ∀ (m : ℕ) (y z : D), val y = m → mul x y z → val x * m = val z := by
      intro m
      induction m with
      | zero =>
        intro y z hy0 hmul
        have hyz : y = vZero := hval_inj y vZero (by rw [hy0, hval_zero])
        simp only [realize_allDomG, BoundedFormula.realize_imp, realize_andF,
          realize_gEq, realize_gVar, realize_rel3G] at h_mul_ax
        have h1 := (h_mul_ax x.1 x.2 y.1 y.2 z.1 z.2 hmul).1
        simp only [Nat.reduceLT, Nat.reduceAdd, fin_snoc_val, ↓reduceDIte] at h1
        have hz0 : z = vZero := Subtype.ext (h1 (congrArg Subtype.val hyz))
        rw [hz0, hval_zero, Nat.mul_zero]
      | succ m ih =>
        intro y z hym hmul
        have hyne : y ≠ vZero := by intro heq; rw [heq, hval_zero] at hym; omega
        rcases (heq_zero_or_succ y).resolve_left hyne with ⟨y', hy'⟩
        have hvy' : val y' = m := by have := hval_succ y' y hy'; omega
        simp only [realize_allDomG, BoundedFormula.realize_imp, realize_andF,
          realize_gEq, realize_gVar, realize_exDomG, realize_rel2G, realize_rel3G] at h_mul_ax
        have h2 := (h_mul_ax x.1 x.2 y.1 y.2 z.1 z.2 hmul).2 y'.1 y'.2
        simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at h2
        rcases h2 hy' with ⟨z', hz'_dom, hadd', hmul'⟩
        have ih' := ih y' ⟨z', hz'_dom⟩ hvy' hmul'
        have hadd'' := hadd_sound ⟨z', hz'_dom⟩ x z hadd'
        rw [Nat.mul_succ, ih', hadd'']
    exact H (val y) y z rfl hxyz
  have hpair_sound : ∀ a b p : D, pair a b p → Nat.pair (val a) (val b) = val p := by
    intro a b p habp
    simp only [realize_allDomG, BoundedFormula.realize_imp, realize_andF, realize_notF,
      realize_exDomG, realize_rel2G, realize_rel3G, realize_andListG, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h_pair_ax
    have h12 := h_pair_ax a.1 a.2 b.1 b.2 p.1 p.2
    simp only [Nat.reduceLT, Nat.reduceAdd, fin_snoc_val, ↓reduceDIte] at h12
    rcases h12 habp with ⟨hlt_case, hge_case⟩
    rw [Nat.pair]
    split_ifs with hlt_ab
    · rcases hlt_case ((hlt_iff_val a b).mpr hlt_ab) with ⟨sq, hsq_dom, hmul, hadd⟩
      have h1 := hmul_sound b b ⟨sq, hsq_dom⟩ hmul
      have h2 := hadd_sound ⟨sq, hsq_dom⟩ a p hadd
      omega
    · have hnlt : ¬ lt a b := fun h => hlt_ab ((hlt_iff_val a b).mp h)
      rcases hge_case hnlt with ⟨sq, hsq_dom, s1, hs1_dom, hmul, hadd1, hadd2⟩
      have h1 := hmul_sound a a ⟨sq, hsq_dom⟩ hmul
      have h2 := hadd_sound ⟨sq, hsq_dom⟩ a ⟨s1, hs1_dom⟩ hadd1
      have h3 := hadd_sound ⟨s1, hs1_dom⟩ b p hadd2
      omega
  -- Eval soundness by Prod.Lex well-founded induction on (val k, val c)
  have heval_sound : ∀ (p : ℕ × ℕ), ∀ (k c vn vy : D),
      p = (val k, val c) → evalR k c vn vy →
      val vy ∈ Nat.Partrec.Code.evaln (val k) (Nat.Partrec.Code.ofNatCode (val c)) (val vn) := by
    intro p
    refine (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction
      (C := fun p : ℕ × ℕ => ∀ (k c vn vy : D), p = (val k, val c) → evalR k c vn vy →
        val vy ∈ Nat.Partrec.Code.evaln (val k) (Nat.Partrec.Code.ofNatCode (val c)) (val vn)) p ?_
    rintro ⟨kv, cv⟩ ih k c vn vy hp hev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    simp only [axEvalBase, realize_allDomG, BoundedFormula.realize_imp, realize_andListG,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      realize_notF, realize_gEq, realize_gVar, realize_andF, realize_exDomG,
      realize_rel2G, realize_rel3G, realize_rel4G] at hebase
    have hbase := hebase k.1 k.2 c.1 c.2 vn.1 vn.2 vy.1 vy.2
    simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at hbase
    rcases hbase hev with ⟨hk0, hnk_all, hc0, hc1, hc2, hc3⟩
    have hk_pos : 0 < val k := by
      by_contra h0
      have hk_eq : val k = 0 := by omega
      exact hk0 (congrArg Subtype.val (hval_inj k vZero (by rw [hk_eq, hval_zero])))
    obtain ⟨k0, hk0_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    have hnk_le : val vn ≤ k0 := by
      have := (hlt_iff_val vn k).mp hnk_all
      omega
    by_cases hc_lt4 : val c < 4
    · have hc_cases : val c = 0 ∨ val c = 1 ∨ val c = 2 ∨ val c = 3 := by omega
      rcases hc_cases with hcv | hcv | hcv | hcv
      · have hceq : c = vZero := hval_inj c vZero (by rw [hcv, hval_zero])
        rcases hc0 (congrArg Subtype.val hceq) with ⟨_, hy0⟩
        have hyeq : vy = vZero := Subtype.ext hy0
        have hy' : val vy = 0 := by rw [hyeq, hval_zero]
        rw [hcv, hk0_eq, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln]
        simp [hnk_le, hy']
      · have hsc : succ vZero c := hexists_succ_of_val vZero c (by rw [hval_zero, hcv])
        rcases hc1 hsc with ⟨_, hny⟩
        have hy' : val vy = val vn + 1 := hval_succ vn vy hny
        rw [hcv, hk0_eq, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln]
        simp [hnk_le, hy']
      · obtain ⟨v1, hv1⟩ := hexists_val_le c 1 (by omega)
        have hs01 : succ vZero v1 := hexists_succ_of_val vZero v1 (by rw [hval_zero, hv1])
        have hs12 : succ v1 c := hexists_succ_of_val v1 c (by rw [hv1, hcv])
        have h2 := hc2 v1.1 v1.2
        rcases h2 hs01 hs12 with ⟨_, b, hb_dom, hpair⟩
        have hp' := hpair_sound vy ⟨b, hb_dom⟩ vn hpair
        have hy' : val vy = (val vn).unpair.1 := by rw [← hp', Nat.unpair_pair]
        rw [hcv, hk0_eq, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln]
        simp [hnk_le, hy']
      · obtain ⟨v1, hv1⟩ := hexists_val_le c 1 (by omega)
        obtain ⟨v2, hv2⟩ := hexists_val_le c 2 (by omega)
        have hs01 : succ vZero v1 := hexists_succ_of_val vZero v1 (by rw [hval_zero, hv1])
        have hs12 : succ v1 v2 := hexists_succ_of_val v1 v2 (by rw [hv1, hv2])
        have hs23 : succ v2 c := hexists_succ_of_val v2 c (by rw [hv2, hcv])
        have h3 := hc3 v1.1 v1.2 v2.1 v2.2
        rcases h3 hs01 hs12 hs23 with ⟨_, a, ha_dom, hpair⟩
        have hp' := hpair_sound ⟨a, ha_dom⟩ vy vn hpair
        have hy' : val vy = (val vn).unpair.2 := by rw [← hp', Nat.unpair_pair]
        rw [hcv, hk0_eq, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln]
        simp [hnk_le, hy']
    · have hc_ge4 : 4 ≤ val c := by omega
      obtain ⟨v1, hv1⟩ := hexists_val_le c 1 (by omega)
      obtain ⟨v2, hv2⟩ := hexists_val_le c 2 (by omega)
      obtain ⟨v3, hv3⟩ := hexists_val_le c 3 (by omega)
      obtain ⟨v4, hv4⟩ := hexists_val_le c 4 hc_ge4
      have hs01 : succ vZero v1 := hexists_succ_of_val vZero v1 (by rw [hval_zero, hv1])
      have hs12 : succ v1 v2 := hexists_succ_of_val v1 v2 (by rw [hv1, hv2])
      have hs23 : succ v2 v3 := hexists_succ_of_val v2 v3 (by rw [hv2, hv3])
      have hs34 : succ v3 v4 := hexists_succ_of_val v3 v4 (by rw [hv3, hv4])
      have hlt3c : lt v3 c := (hlt_iff_val v3 c).mpr (by omega)
      simp only [axEvalStep, realize_allDomG, BoundedFormula.realize_imp, realize_exDomG,
        realize_andListG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, realize_gEq, realize_gVar, realize_andF, realize_notF,
        realize_rel2G, realize_rel3G, realize_rel4G] at hestep
      have hst := hestep k.1 k.2 c.1 c.2 vn.1 vn.2 vy.1 vy.2 hev v1.1 v1.2 v2.1 v2.2 v3.1 v3.2 v4.1 v4.2
      simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte] at hst
      rcases hst hs01 hs12 hs23 hs34 hlt3c with
        ⟨c', hc'_dom, m, hm_dom, q, hq_dom, r, hr_dom, cf, hcf_dom, cg, hcg_dom,
          hadd_c', hmul_q, hadd_q, hlt_r, hpair_m, hr0, hr1, hr2, hr3⟩
      have hvc' := hadd_sound ⟨c', hc'_dom⟩ v4 c hadd_c'
      have hvq := hmul_sound v4 ⟨m, hm_dom⟩ ⟨q, hq_dom⟩ hmul_q
      rw [hv4] at hvc' hvq
      have hvrq := hadd_sound ⟨q, hq_dom⟩ ⟨r, hr_dom⟩ ⟨c', hc'_dom⟩ hadd_q
      have hvr4 : val ⟨r, hr_dom⟩ < 4 := by have := (hlt_iff_val ⟨r, hr_dom⟩ v4).mp hlt_r; omega
      have hvm := hpair_sound ⟨cf, hcf_dom⟩ ⟨cg, hcg_dom⟩ ⟨m, hm_dom⟩ hpair_m
      have hcf_le_m : val ⟨cf, hcf_dom⟩ ≤ val ⟨m, hm_dom⟩ := by
        rw [← hvm]; exact Nat.left_le_pair _ _
      have hcg_le_m : val ⟨cg, hcg_dom⟩ ≤ val ⟨m, hm_dom⟩ := by
        rw [← hvm]; exact Nat.right_le_pair _ _
      have hm_lt_c : val ⟨m, hm_dom⟩ < val c := by omega
      have hcf_lt_c : val ⟨cf, hcf_dom⟩ < val c := by omega
      have hcg_lt_c : val ⟨cg, hcg_dom⟩ < val c := by omega
      obtain ⟨c'0, hc'0, hc'0_eq⟩ : ∃ c'0, val c = c'0 + 4 ∧ c'0 = 4 * val ⟨m, hm_dom⟩ + val ⟨r, hr_dom⟩ :=
        ⟨val ⟨c', hc'_dom⟩, by omega, by omega⟩
      have hdiv2 : c'0.div2.div2 = val ⟨m, hm_dom⟩ := by
        simp only [Nat.div2_val]; omega
      have hbodd : ∀ x : ℕ, x.bodd.toNat = x % 2 := fun x => by
        have h1 := Nat.bodd_add_div2 x
        rw [Nat.div2_val] at h1
        cases hx : x.bodd <;> simp [hx] at h1 ⊢ <;> omega
      have hb1_eq : c'0.bodd.toNat = c'0 % 2 := hbodd c'0
      have hb2_eq : c'0.div2.bodd.toNat = (c'0 / 2) % 2 := by rw [hbodd, Nat.div2_val]
      have hr_cases : val ⟨r, hr_dom⟩ = 0 ∨ val ⟨r, hr_dom⟩ = 1 ∨ val ⟨r, hr_dom⟩ = 2 ∨ val ⟨r, hr_dom⟩ = 3 := by omega
      rcases hr_cases with hrv | hrv | hrv | hrv
      · have hreq : r = vZero.1 := congrArg Subtype.val (hval_inj ⟨r, hr_dom⟩ vZero (by rw [hrv, hval_zero]))
        rcases hr0 hreq with ⟨yf, hyf_dom, yg, hyg_dom, hevf, hevg, hpair_y⟩
        have ihf := ih (val k, val ⟨cf, hcf_dom⟩) (Prod.Lex.right _ hcf_lt_c) k ⟨cf, hcf_dom⟩ vn ⟨yf, hyf_dom⟩ rfl hevf
        have ihg := ih (val k, val ⟨cg, hcg_dom⟩) (Prod.Lex.right _ hcg_lt_c) k ⟨cg, hcg_dom⟩ vn ⟨yg, hyg_dom⟩ rfl hevg
        have hpy := hpair_sound ⟨yf, hyf_dom⟩ ⟨yg, hyg_dom⟩ vy hpair_y
        have hb1 : c'0.bodd = false := by cases h : c'0.bodd <;> simp [h] at hb1_eq ⊢; omega
        have hb2 : c'0.div2.bodd = false := by cases h : c'0.div2.bodd <;> simp [h] at hb2_eq ⊢; omega
        rw [hc'0, Nat.Partrec.Code.ofNatCode]
        simp only [hb1, hb2, hdiv2, ← hvm, Nat.unpair_pair]
        rw [hk0_eq, Nat.Partrec.Code.evaln]
        simp only [Option.mem_def] at ihf ihg ⊢
        rw [hk0_eq] at ihf ihg
        simp [hnk_le, ihf, ihg, hpy]
      · have hreq : r = v1.1 := congrArg Subtype.val (hval_inj ⟨r, hr_dom⟩ v1 (by rw [hrv, hv1]))
        rcases hr1 hreq with ⟨a, ha_dom, b, hb_dom, hpair_ab, hb0, hbsucc⟩
        have hpab := hpair_sound ⟨a, ha_dom⟩ ⟨b, hb_dom⟩ vn hpair_ab
        have hunp : (val vn).unpair = (val ⟨a, ha_dom⟩, val ⟨b, hb_dom⟩) := by
          rw [← hpab, Nat.unpair_pair]
        have hb1 : c'0.bodd = true := by cases h : c'0.bodd <;> simp [h] at hb1_eq ⊢; omega
        have hb2 : c'0.div2.bodd = false := by cases h : c'0.div2.bodd <;> simp [h] at hb2_eq ⊢; omega
        rw [hc'0, Nat.Partrec.Code.ofNatCode]
        simp only [hb1, hb2, hdiv2, ← hvm, Nat.unpair_pair]
        rw [hk0_eq, Nat.Partrec.Code.evaln]
        by_cases hbz : val ⟨b, hb_dom⟩ = 0
        · have hbeq : b = vZero.1 := congrArg Subtype.val (hval_inj ⟨b, hb_dom⟩ vZero (by rw [hbz, hval_zero]))
          have hevf := hb0 hbeq
          have ihf := ih (val k, val ⟨cf, hcf_dom⟩) (Prod.Lex.right _ hcf_lt_c) k ⟨cf, hcf_dom⟩ ⟨a, ha_dom⟩ vy rfl hevf
          simp only [Option.mem_def] at ihf ⊢
          rw [hk0_eq] at ihf
          simp [hnk_le, Nat.unpaired, hunp, hbz, ihf]
        · obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hbz
          have hbne : (⟨b, hb_dom⟩ : D) ≠ vZero := by intro heq; rw [heq, hval_zero] at hb'; omega
          rcases (heq_zero_or_succ ⟨b, hb_dom⟩).resolve_left hbne with ⟨b'_d, hb'_succ⟩
          have hvb'_d : val b'_d = b' := by have := hval_succ b'_d ⟨b, hb_dom⟩ hb'_succ; omega
          have hbs := hbsucc b'_d.1 b'_d.2
          rcases hbs hb'_succ with ⟨k', hk'_dom, i, hi_dom, ab', hab'_dom, ab'i, hab'i_dom, arg, harg_dom,
            hsk', hp_ab', hev_k', hp_b'i, hp_arg, hev_cg⟩
          have hvk' : val ⟨k', hk'_dom⟩ = k0 := by have := hval_succ ⟨k', hk'_dom⟩ k hsk'; omega
          have hk'_lt : val ⟨k', hk'_dom⟩ < val k := by omega
          have ih_rec := ih (val ⟨k', hk'_dom⟩, val c) (Prod.Lex.left _ _ hk'_lt)
            ⟨k', hk'_dom⟩ c ⟨ab', hab'_dom⟩ ⟨i, hi_dom⟩ rfl hev_k'
          have ih_cg := ih (val k, val ⟨cg, hcg_dom⟩) (Prod.Lex.right _ hcg_lt_c)
            k ⟨cg, hcg_dom⟩ ⟨arg, harg_dom⟩ vy rfl hev_cg
          have hp1 := hpair_sound ⟨a, ha_dom⟩ b'_d ⟨ab', hab'_dom⟩ hp_ab'
          have hp2 := hpair_sound b'_d ⟨i, hi_dom⟩ ⟨ab'i, hab'i_dom⟩ hp_b'i
          have hp3 := hpair_sound ⟨a, ha_dom⟩ ⟨ab'i, hab'i_dom⟩ ⟨arg, harg_dom⟩ hp_arg
          simp only [Option.mem_def] at ih_rec ih_cg ⊢
          rw [hvk', hc'0, Nat.Partrec.Code.ofNatCode] at ih_rec
          simp only [hb1, hb2, hdiv2, ← hvm, Nat.unpair_pair] at ih_rec
          rw [hk0_eq] at ih_cg
          simp [hnk_le, Nat.unpaired, hunp, hb', ← hvb'_d, hp1, ih_rec, hp2, hp3, ih_cg]
      · have hreq : r = v2.1 := congrArg Subtype.val (hval_inj ⟨r, hr_dom⟩ v2 (by rw [hrv, hv2]))
        rcases hr2 hreq with ⟨yg, hyg_dom, hevg, hevf⟩
        have ihg := ih (val k, val ⟨cg, hcg_dom⟩) (Prod.Lex.right _ hcg_lt_c) k ⟨cg, hcg_dom⟩ vn ⟨yg, hyg_dom⟩ rfl hevg
        have ihf := ih (val k, val ⟨cf, hcf_dom⟩) (Prod.Lex.right _ hcf_lt_c) k ⟨cf, hcf_dom⟩ ⟨yg, hyg_dom⟩ vy rfl hevf
        have hb1 : c'0.bodd = false := by cases h : c'0.bodd <;> simp [h] at hb1_eq ⊢; omega
        have hb2 : c'0.div2.bodd = true := by cases h : c'0.div2.bodd <;> simp [h] at hb2_eq ⊢; omega
        rw [hc'0, Nat.Partrec.Code.ofNatCode]
        simp only [hb1, hb2, hdiv2, ← hvm, Nat.unpair_pair]
        rw [hk0_eq, Nat.Partrec.Code.evaln]
        simp only [Option.mem_def] at ihg ihf ⊢
        rw [hk0_eq] at ihg ihf
        simp [hnk_le, ihg, ihf]
      · have hreq : r = v3.1 := congrArg Subtype.val (hval_inj ⟨r, hr_dom⟩ v3 (by rw [hrv, hv3]))
        rcases hr3 hreq with ⟨a, ha_dom, st, hst_dom, x, hx_dom, hpair_ast, hevm, hx0, hxne⟩
        have hpast := hpair_sound ⟨a, ha_dom⟩ ⟨st, hst_dom⟩ vn hpair_ast
        have hunp : (val vn).unpair = (val ⟨a, ha_dom⟩, val ⟨st, hst_dom⟩) := by
          rw [← hpast, Nat.unpair_pair]
        have ihm := ih (val k, val ⟨m, hm_dom⟩) (Prod.Lex.right _ hm_lt_c) k ⟨m, hm_dom⟩ vn ⟨x, hx_dom⟩ rfl hevm
        have hb1 : c'0.bodd = true := by cases h : c'0.bodd <;> simp [h] at hb1_eq ⊢; omega
        have hb2 : c'0.div2.bodd = true := by cases h : c'0.div2.bodd <;> simp [h] at hb2_eq ⊢; omega
        rw [hc'0, Nat.Partrec.Code.ofNatCode]
        simp only [hb1, hb2, hdiv2]
        rw [hk0_eq, Nat.Partrec.Code.evaln]
        simp only [Option.mem_def] at ihm ⊢
        rw [hk0_eq] at ihm
        by_cases hxz : val ⟨x, hx_dom⟩ = 0
        · have hxeq : x = vZero.1 := congrArg Subtype.val (hval_inj ⟨x, hx_dom⟩ vZero (by rw [hxz, hval_zero]))
          have hyst := hx0 hxeq
          have hvy_st : vy = ⟨st, hst_dom⟩ := Subtype.ext hyst
          simp [hnk_le, Nat.unpaired, hunp, hpast, ihm, hxz, hvy_st]
        · have hxneq : x ≠ vZero.1 := fun h => hxz (by have : (⟨x, hx_dom⟩ : D) = vZero := Subtype.ext h; rw [this, hval_zero])
          rcases hxne hxneq with ⟨k', hk'_dom, st', hst'_dom, n', hn'_dom, hsk', hsst', hp_ast', hev_k'⟩
          have hvk' : val ⟨k', hk'_dom⟩ = k0 := by have := hval_succ ⟨k', hk'_dom⟩ k hsk'; omega
          have hk'_lt : val ⟨k', hk'_dom⟩ < val k := by omega
          have ih_rec := ih (val ⟨k', hk'_dom⟩, val c) (Prod.Lex.left _ _ hk'_lt)
            ⟨k', hk'_dom⟩ c ⟨n', hn'_dom⟩ vy rfl hev_k'
          have hvst' : val ⟨st', hst'_dom⟩ = val ⟨st, hst_dom⟩ + 1 := hval_succ ⟨st, hst_dom⟩ ⟨st', hst'_dom⟩ hsst'
          have hp' := hpair_sound ⟨a, ha_dom⟩ ⟨st', hst'_dom⟩ ⟨n', hn'_dom⟩ hp_ast'
          simp only [Option.mem_def] at ih_rec
          rw [hvk', hc'0, Nat.Partrec.Code.ofNatCode] at ih_rec
          simp only [hb1, hb2, hdiv2] at ih_rec
          simp [hnk_le, Nat.unpaired, hunp, hpast, ihm, hxz, ← hvst', hp', ih_rec]
  -- Finally apply heval_sound to xs (Fin.last n)
  have hxs_val : ∀ i : Fin (n + 1), val ⟨xs i, hxs_dom i⟩ = i.1 := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have h0 : (⟨xs 0, hxs_dom 0⟩ : D) = vZero := Subtype.ext hxs0
      rw [h0, hval_zero]; rfl
    | succ j ih =>
      have hs := hxs_succ j
      have hv := hval_succ ⟨xs j.castSucc, hxs_dom _⟩ ⟨xs j.succ, hxs_dom _⟩ hs
      rw [ih] at hv
      exact hv
  have hvk_eq : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.append ms xs) vk_val) vy_val
      ⟨12 + n + 1, by omega⟩ = vk_val := by
    change Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.append ms xs) vk_val) vy_val (Fin.last (12 + (n + 1))).castSucc = vk_val
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hvy_eq : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.append ms xs) vk_val) vy_val
      ⟨12 + n + 2, by omega⟩ = vy_val := by
    change Fin.snoc (α := fun _ => V) _ vy_val (Fin.last (12 + n + 2)) = vy_val
    rw [Fin.snoc_last]
  have hxn_eq : Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.append ms xs) vk_val) vy_val
      ⟨12 + n, by omega⟩ = xs (Fin.last n) := by
    have h1 : (⟨12 + n, by omega⟩ : Fin (12 + n + 3)) = (⟨12 + n, by omega⟩ : Fin (12 + n + 1)).castSucc.castSucc := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have h2 : (⟨12 + n, by omega⟩ : Fin (12 + n + 1)) = Fin.natAdd 12 (Fin.last n) := by ext; simp
    rw [h2, Fin.append_right]
  have hms_eq : ∀ (m : Fin 12), Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) (Fin.append ms xs) vk_val) vy_val
      (Fin.castLE (by omega) m) = ms m := by
    intro m
    have h1 : (Fin.castLE (by omega) m : Fin (12 + n + 3)) = (Fin.castAdd (n + 1) m).castSucc.castSucc := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]
  have hev' : evalR ⟨vk_val, hvk_dom⟩ ⟨xs (Fin.last n), hxs_dom _⟩ vZero ⟨vy_val, hvy_dom⟩ := by
    convert heval using 1
    · exact (hms_eq 7).symm
    · exact (hms_eq 8).symm
    · exact (hms_eq 9).symm
    · exact (hms_eq 10).symm
    · exact (hms_eq 11).symm
    · exact hvk_eq.symm
    · exact hxn_eq.symm
    · exact (hms_eq 1).symm
    · exact hvy_eq.symm
  have hmem := heval_sound (val ⟨vk_val, hvk_dom⟩, val ⟨xs (Fin.last n), hxs_dom _⟩)
    ⟨vk_val, hvk_dom⟩ ⟨xs (Fin.last n), hxs_dom _⟩ vZero ⟨vy_val, hvy_dom⟩ rfl hev'
  rw [hxs_val (Fin.last n), hval_zero] at hmem
  exact Part.dom_iff_mem.mpr ⟨val ⟨vy_val, hvy_dom⟩, Nat.Partrec.Code.evaln_sound hmem⟩

-- ============================================================================
-- Part 5.4: Completeness of `graphHaltingSentence`
-- ============================================================================

private inductive EvalnFits (N : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | zero {k m : ℕ} (hk : k ≤ N) (hmk : m < k) : EvalnFits N k 0 m 0
  | succ {k m : ℕ} (hk : k ≤ N) (hmk : m < k) (hm1 : m + 1 ≤ N) : EvalnFits N k 1 m (m + 1)
  | left {k m : ℕ} (hk : k ≤ N) (hmk : m < k) : EvalnFits N k 2 m m.unpair.1
  | right {k m : ℕ} (hk : k ≤ N) (hmk : m < k) : EvalnFits N k 3 m m.unpair.2
  | pair {k c' m cf cg yf yg : ℕ} (hk : k ≤ N) (hc : c' + 4 ≤ N) (hmk : m < k)
      (hc' : c' = 4 * Nat.pair cf cg)
      (hf : EvalnFits N k cf m yf) (hg : EvalnFits N k cg m yg)
      (hy : Nat.pair yf yg ≤ N) : EvalnFits N k (c' + 4) m (Nat.pair yf yg)
  | prec_zero {k c' a cf cg y : ℕ} (hk : k ≤ N) (hc : c' + 4 ≤ N) (hmk : Nat.pair a 0 < k)
      (hc' : c' = 4 * Nat.pair cf cg + 1)
      (hf : EvalnFits N k cf a y) : EvalnFits N k (c' + 4) (Nat.pair a 0) y
  | prec_succ {k0 c' a b' cf cg i y : ℕ} (hk : k0 + 1 ≤ N) (hc : c' + 4 ≤ N)
      (hmk : Nat.pair a (b' + 1) < k0 + 1)
      (hc' : c' = 4 * Nat.pair cf cg + 1)
      (hi : EvalnFits N k0 (c' + 4) (Nat.pair a b') i)
      (harg : Nat.pair a (Nat.pair b' i) ≤ N)
      (hg : EvalnFits N (k0 + 1) cg (Nat.pair a (Nat.pair b' i)) y) :
      EvalnFits N (k0 + 1) (c' + 4) (Nat.pair a (b' + 1)) y
  | comp {k c' m cf cg yg y : ℕ} (hk : k ≤ N) (hc : c' + 4 ≤ N) (hmk : m < k)
      (hc' : c' = 4 * Nat.pair cf cg + 2)
      (hg : EvalnFits N k cg m yg) (hf : EvalnFits N k cf yg y) :
      EvalnFits N k (c' + 4) m y
  | rfind_zero {k c' a st m : ℕ} (hk : k ≤ N) (hc : c' + 4 ≤ N) (hmk : Nat.pair a st < k)
      (hc' : c' = 4 * m + 3)
      (hm : EvalnFits N k m (Nat.pair a st) 0) :
      EvalnFits N k (c' + 4) (Nat.pair a st) st
  | rfind_succ {k0 c' a st m x y : ℕ} (hk : k0 + 1 ≤ N) (hc : c' + 4 ≤ N)
      (hmk : Nat.pair a st < k0 + 1)
      (hc' : c' = 4 * m + 3) (hx : x ≠ 0)
      (hm : EvalnFits N (k0 + 1) m (Nat.pair a st) x)
      (hn' : Nat.pair a (st + 1) ≤ N)
      (hrec : EvalnFits N k0 (c' + 4) (Nat.pair a (st + 1)) y) :
      EvalnFits N (k0 + 1) (c' + 4) (Nat.pair a st) y

private theorem EvalnFits.mono {N₁ N₂ k c m y : ℕ} (hle : N₁ ≤ N₂)
    (h : EvalnFits N₁ k c m y) : EvalnFits N₂ k c m y := by
  induction h with
  | zero hk hmk => exact .zero (le_trans hk hle) hmk
  | succ hk hmk hm1 => exact .succ (le_trans hk hle) hmk (le_trans hm1 hle)
  | left hk hmk => exact .left (le_trans hk hle) hmk
  | right hk hmk => exact .right (le_trans hk hle) hmk
  | pair hk hc hmk hc' _ _ hy ihf ihg =>
    exact .pair (le_trans hk hle) (le_trans hc hle) hmk hc' ihf ihg (le_trans hy hle)
  | prec_zero hk hc hmk hc' _ ihf =>
    exact .prec_zero (le_trans hk hle) (le_trans hc hle) hmk hc' ihf
  | prec_succ hk hc hmk hc' _ harg _ ihi ihg =>
    exact .prec_succ (le_trans hk hle) (le_trans hc hle) hmk hc' ihi (le_trans harg hle) ihg
  | comp hk hc hmk hc' _ _ ihg ihf =>
    exact .comp (le_trans hk hle) (le_trans hc hle) hmk hc' ihg ihf
  | rfind_zero hk hc hmk hc' _ ihm =>
    exact .rfind_zero (le_trans hk hle) (le_trans hc hle) hmk hc' ihm
  | rfind_succ hk hc hmk hc' hx _ hn' _ ihm ihrec =>
    exact .rfind_succ (le_trans hk hle) (le_trans hc hle) hmk hc' hx ihm (le_trans hn' hle) ihrec

private theorem EvalnFits.le_bound {N k c m y : ℕ} (h : EvalnFits N k c m y) :
    k ≤ N ∧ m < k ∧ y ≤ N := by
  induction h with
  | zero hk hmk => exact ⟨hk, hmk, Nat.zero_le _⟩
  | succ hk hmk hm1 => exact ⟨hk, hmk, hm1⟩
  | left hk hmk => exact ⟨hk, hmk, le_trans (Nat.unpair_left_le _) (by omega)⟩
  | right hk hmk => exact ⟨hk, hmk, le_trans (Nat.unpair_right_le _) (by omega)⟩
  | pair hk _ hmk _ _ _ hy _ _ => exact ⟨hk, hmk, hy⟩
  | prec_zero hk _ hmk _ _ ihf => exact ⟨hk, hmk, ihf.2.2⟩
  | prec_succ hk _ hmk _ _ _ _ _ ihg => exact ⟨hk, hmk, ihg.2.2⟩
  | comp hk _ hmk _ _ _ _ ihf => exact ⟨hk, hmk, ihf.2.2⟩
  | @rfind_zero _ _ a st _ hk _ hmk _ _ _ =>
    exact ⟨hk, hmk, le_trans (Nat.right_le_pair a st) (by omega)⟩
  | rfind_succ hk _ hmk _ _ _ _ _ _ ihrec => exact ⟨hk, hmk, ihrec.2.2⟩

private theorem exists_evalnFits :
    ∀ (p : ℕ × ℕ) (k c m y : ℕ), p = (k, c) →
      y ∈ Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode c) m →
      ∃ N, EvalnFits N k c m y := by
  intro p
  refine (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction
    (C := fun p : ℕ × ℕ => ∀ (k c m y : ℕ), p = (k, c) →
      y ∈ Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode c) m →
      ∃ N, EvalnFits N k c m y) p ?_
  rintro ⟨kv, cv⟩ ih k c m y hp hev
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  cases kv with
  | zero =>
    rw [Nat.Partrec.Code.evaln] at hev
    simp at hev
  | succ k0 =>
    match cv with
    | 0 =>
      rw [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln] at hev
      by_cases hle : m ≤ k0
      · simp [Option.mem_def, hle] at hev
        subst hev
        exact ⟨k0 + 1, .zero (le_refl _) (by omega)⟩
      · simp [Option.mem_def, hle] at hev
    | 1 =>
      rw [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln] at hev
      by_cases hle : m ≤ k0
      · simp [Option.mem_def, hle] at hev
        subst hev
        exact ⟨max (k0 + 1) (m + 1), .succ (le_max_left _ _) (by omega) (le_max_right _ _)⟩
      · simp [Option.mem_def, hle] at hev
    | 2 =>
      rw [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln] at hev
      by_cases hle : m ≤ k0
      · simp [Option.mem_def, hle] at hev
        subst hev
        exact ⟨k0 + 1, .left (le_refl _) (by omega)⟩
      · simp [Option.mem_def, hle] at hev
    | 3 =>
      rw [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln] at hev
      by_cases hle : m ≤ k0
      · simp [Option.mem_def, hle] at hev
        subst hev
        exact ⟨k0 + 1, .right (le_refl _) (by omega)⟩
      · simp [Option.mem_def, hle] at hev
    | c' + 4 =>
      have hbodd : ∀ x : ℕ, x.bodd.toNat = x % 2 := fun x => by
        have h1 := Nat.bodd_add_div2 x
        rw [Nat.div2_val] at h1
        cases hx : x.bodd <;> simp [hx] at h1 ⊢ <;> omega
      set q := c'.div2.div2 with hq_def
      have hq_val : q = c' / 4 := by rw [hq_def, Nat.div2_val, Nat.div2_val]; omega
      set cf := q.unpair.1 with hcf_def
      set cg := q.unpair.2 with hcg_def
      have hq_pair : Nat.pair cf cg = q := Nat.pair_unpair q
      have hq_lt : q < c' + 4 := by omega
      have hcf_lt : cf < c' + 4 := lt_of_le_of_lt (Nat.unpair_left_le q) hq_lt
      have hcg_lt : cg < c' + 4 := lt_of_le_of_lt (Nat.unpair_right_le q) hq_lt
      rw [Nat.Partrec.Code.ofNatCode] at hev
      cases hb1 : c'.bodd <;> cases hb2 : c'.div2.bodd
      · -- r = 0: pair
        have hc'_eq : c' = 4 * Nat.pair cf cg := by
          have h1 := hbodd c'; have h2 := hbodd c'.div2
          rw [hb1] at h1; rw [hb2, Nat.div2_val] at h2; simp at h1 h2; omega
        simp only [hb1, hb2, ← hq_def, ← hcf_def, ← hcg_def] at hev
        rw [Nat.Partrec.Code.evaln] at hev
        by_cases hle : m ≤ k0
        · simp [Option.mem_def, hle] at hev
          cases hf_ev : Nat.Partrec.Code.evaln (k0 + 1) (Nat.Partrec.Code.ofNatCode cf) m with
          | none => simp [hf_ev, Seq.seq] at hev
          | some yf =>
            cases hg_ev : Nat.Partrec.Code.evaln (k0 + 1) (Nat.Partrec.Code.ofNatCode cg) m with
            | none => simp [hf_ev, hg_ev, Seq.seq] at hev
            | some yg =>
              simp [hf_ev, hg_ev, Seq.seq] at hev
              subst hev
              obtain ⟨N1, hN1⟩ := ih (k0 + 1, cf) (Prod.Lex.right _ hcf_lt) (k0 + 1) cf m yf rfl hf_ev
              obtain ⟨N2, hN2⟩ := ih (k0 + 1, cg) (Prod.Lex.right _ hcg_lt) (k0 + 1) cg m yg rfl (Option.mem_def.mpr hg_ev)
              let N := max N1 (max N2 (max (k0 + 1) (max (c' + 4) (Nat.pair yf yg))))
              refine ⟨N, .pair (by omega) (by omega) (by omega) hc'_eq
                (hN1.mono (by omega)) (hN2.mono (by omega)) (by omega)⟩
        · simp [Option.mem_def, hle] at hev
      · -- r = 2: comp
        have hc'_eq : c' = 4 * Nat.pair cf cg + 2 := by
          have h1 := hbodd c'; have h2 := hbodd c'.div2
          rw [hb1] at h1; rw [hb2, Nat.div2_val] at h2; simp at h1 h2; omega
        simp only [hb1, hb2, ← hq_def, ← hcf_def, ← hcg_def] at hev
        rw [Nat.Partrec.Code.evaln] at hev
        by_cases hle : m ≤ k0
        · simp [Option.mem_def, hle, Option.bind_eq_some_iff] at hev
          rcases hev with ⟨yg, hg_ev, hf_ev⟩
          obtain ⟨N1, hN1⟩ := ih (k0 + 1, cg) (Prod.Lex.right _ hcg_lt) (k0 + 1) cg m yg rfl (Option.mem_def.mpr hg_ev)
          obtain ⟨N2, hN2⟩ := ih (k0 + 1, cf) (Prod.Lex.right _ hcf_lt) (k0 + 1) cf yg y rfl (Option.mem_def.mpr hf_ev)
          let N := max N1 (max N2 (max (k0 + 1) (c' + 4)))
          refine ⟨N, .comp (by omega) (by omega) (by omega) hc'_eq
            (hN1.mono (by omega)) (hN2.mono (by omega))⟩
        · simp [Option.mem_def, hle] at hev
      · -- r = 1: prec
        have hc'_eq : c' = 4 * Nat.pair cf cg + 1 := by
          have h1 := hbodd c'; have h2 := hbodd c'.div2
          rw [hb1] at h1; rw [hb2, Nat.div2_val] at h2; simp at h1 h2; omega
        simp only [hb1, hb2, ← hq_def, ← hcf_def, ← hcg_def] at hev
        rw [Nat.Partrec.Code.evaln] at hev
        by_cases hle : m ≤ k0
        · simp [Option.mem_def, hle, Nat.unpaired] at hev
          have hm_pair : m = Nat.pair m.unpair.1 m.unpair.2 := (Nat.pair_unpair m).symm
          generalize ha_eq : m.unpair.1 = a at hev hm_pair
          generalize hb_eq : m.unpair.2 = b at hev hm_pair
          cases b with
          | zero =>
            obtain ⟨N1, hN1⟩ := ih (k0 + 1, cf) (Prod.Lex.right _ hcf_lt) (k0 + 1) cf a y rfl hev
            let N := max N1 (max (k0 + 1) (c' + 4))
            rw [hm_pair]
            refine ⟨N, .prec_zero (by omega) (by omega) (by omega) hc'_eq (hN1.mono (by omega))⟩
          | succ b' =>
            simp [Option.bind_eq_some_iff] at hev
            rcases hev with ⟨i, hi_ev, hg_ev⟩
            have hi_ev' : i ∈ Nat.Partrec.Code.evaln k0 (Nat.Partrec.Code.ofNatCode (c' + 4)) (Nat.pair a b') := by
              rw [Nat.Partrec.Code.ofNatCode]
              simpa [hb1, hb2, ← hq_def, ← hcf_def, ← hcg_def] using hi_ev
            obtain ⟨N1, hN1⟩ := ih (k0, c' + 4) (Prod.Lex.left _ _ (Nat.lt_succ_self k0))
              k0 (c' + 4) (Nat.pair a b') i rfl hi_ev'
            obtain ⟨N2, hN2⟩ := ih (k0 + 1, cg) (Prod.Lex.right _ hcg_lt)
              (k0 + 1) cg (Nat.pair a (Nat.pair b' i)) y rfl (Option.mem_def.mpr hg_ev)
            let N := max N1 (max N2 (max (k0 + 1) (max (c' + 4) (Nat.pair a (Nat.pair b' i)))))
            rw [hm_pair]
            refine ⟨N, .prec_succ (by omega) (by omega) (by omega) hc'_eq
              (hN1.mono (by omega)) (by omega) (hN2.mono (by omega))⟩
        · simp [Option.mem_def, hle] at hev
      · -- r = 3: rfind'
        have hc'_eq : c' = 4 * q + 3 := by
          have h1 := hbodd c'; have h2 := hbodd c'.div2
          rw [hb1] at h1; rw [hb2, Nat.div2_val] at h2; simp at h1 h2; omega
        simp only [hb1, hb2, ← hq_def] at hev
        rw [Nat.Partrec.Code.evaln] at hev
        by_cases hle : m ≤ k0
        · simp [Option.mem_def, hle, Nat.unpaired, Option.bind_eq_some_iff] at hev
          have hm_pair : m = Nat.pair m.unpair.1 m.unpair.2 := (Nat.pair_unpair m).symm
          generalize ha_eq : m.unpair.1 = a at hev hm_pair
          generalize hst_eq : m.unpair.2 = st at hev hm_pair
          rcases hev with ⟨x, hx_ev, hrest⟩
          obtain ⟨N1, hN1⟩ := ih (k0 + 1, q) (Prod.Lex.right _ hq_lt) (k0 + 1) q (Nat.pair a st) x rfl (by rw [← hm_pair]; simpa [Option.mem_def] using hx_ev)
          by_cases hx0 : x = 0
          · subst hx0
            simp only [↓reduceIte, Option.some.injEq] at hrest
            subst hrest
            let N := max N1 (max (k0 + 1) (c' + 4))
            rw [hm_pair]
            exact ⟨N, .rfind_zero (by omega) (by omega) (by omega) hc'_eq (hN1.mono (by omega))⟩
          · simp only [hx0, ↓reduceIte] at hrest
            have hrec_ev : y ∈ Nat.Partrec.Code.evaln k0 (Nat.Partrec.Code.ofNatCode (c' + 4)) (Nat.pair a (st + 1)) := by
              rw [Nat.Partrec.Code.ofNatCode]
              simpa [hb1, hb2, ← hq_def] using hrest
            obtain ⟨N2, hN2⟩ := ih (k0, c' + 4) (Prod.Lex.left _ _ (Nat.lt_succ_self k0))
              k0 (c' + 4) (Nat.pair a (st + 1)) y rfl hrec_ev
            let N := max N1 (max N2 (max (k0 + 1) (max (c' + 4) (Nat.pair a (st + 1)))))
            rw [hm_pair]
            exact ⟨N, .rfind_succ (by omega) (by omega) (by omega) hc'_eq hx0
              (hN1.mono (by omega)) (by omega) (hN2.mono (by omega))⟩
        · simp [Option.mem_def, hle] at hev

private def tupleHolds (N : ℕ) (t : Fin 6) (a b c d : Fin (N + 1)) : Prop :=
  match t with
  | 0 => a.1 < b.1 ∧ c.1 = 0 ∧ d.1 = 0
  | 1 => a.1 + 1 = b.1 ∧ c.1 = 0 ∧ d.1 = 0
  | 2 => a.1 + b.1 = c.1 ∧ d.1 = 0
  | 3 => a.1 * b.1 = c.1 ∧ d.1 = 0
  | 4 => Nat.pair a.1 b.1 = c.1 ∧ d.1 = 0
  | 5 => EvalnFits N a.1 b.1 c.1 d.1

private def proj4 {α : Type*} (p : Fin 4) (a b c d : α) : α :=
  match p with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private inductive CompV (N : ℕ) : Type
  | dom (x : Fin (N + 1))
  | mDom
  | mTag (t : Fin 6)
  | mPos (p : Fin 4)
  | tup (t : Fin 6) (a b c d : Fin (N + 1))
  | slot (t : Fin 6) (a b c d : Fin (N + 1)) (p : Fin 4)

private def compVEquiv (N : ℕ) :
    CompV N ≃ Fin (N + 1) ⊕ Unit ⊕ Fin 6 ⊕ Fin 4 ⊕
      (Fin 6 × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) ⊕
      (Fin 6 × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin 4) where
  toFun
    | .dom x => Sum.inl x
    | .mDom => Sum.inr (Sum.inl ())
    | .mTag t => Sum.inr (Sum.inr (Sum.inl t))
    | .mPos p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | .tup t a b c d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, a, b, c, d)))))
    | .slot t a b c d p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, a, b, c, d, p)))))
  invFun
    | Sum.inl x => .dom x
    | Sum.inr (Sum.inl ()) => .mDom
    | Sum.inr (Sum.inr (Sum.inl t)) => .mTag t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => .mPos p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, a, b, c, d))))) => .tup t a b c d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, a, b, c, d, p))))) => .slot t a b c d p
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with x | ⟨⟩ | t | p | ⟨t, a, b, c, d⟩ | ⟨t, a, b, c, d, p⟩ <;> rfl

private instance instFintypeCompV (N : ℕ) : Fintype (CompV N) :=
  Fintype.ofEquiv _ (compVEquiv N).symm

private def compDirEdge (N : ℕ) : CompV N → CompV N → Prop
  | .mDom, .dom _ => True
  | .mTag t, .tup t' a b c d => t = t' ∧ tupleHolds N t a b c d
  | .tup t a b c d, .slot t' a' b' c' d' _ =>
      t = t' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d'
  | .slot _ _ _ _ _ p, .mPos p' => p = p'
  | .slot _ a b c d p, .dom x => x = proj4 p a b c d
  | _, _ => False

private def compGraph (N : ℕ) : SimpleGraph (CompV N) where
  Adj u v := compDirEdge N u v ∨ compDirEdge N v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by cases u <;> simp [compDirEdge] at h⟩

private def compMs (N : ℕ) : Fin 12 → CompV N
  | 0 => .mDom
  | 1 => .dom ⟨0, Nat.zero_lt_succ N⟩
  | 2 => .mTag 0
  | 3 => .mTag 1
  | 4 => .mTag 2
  | 5 => .mTag 3
  | 6 => .mTag 4
  | 7 => .mTag 5
  | 8 => .mPos 0
  | 9 => .mPos 1
  | 10 => .mPos 2
  | 11 => .mPos 3

private theorem compGraph_mDom_iff (N : ℕ) (v : CompV N) :
    (compGraph N).Adj .mDom v ↔ ∃ x : Fin (N + 1), v = .dom x := by
  cases v <;> simp [compGraph, compDirEdge]

private theorem compGraph_slot_of_tup_mPos (N : ℕ) (t : Fin 6) (a b c d : Fin (N + 1))
    (p : Fin 4) (u : CompV N) (h1 : (compGraph N).Adj (.tup t a b c d) u)
    (h2 : (compGraph N).Adj u (.mPos p)) :
    u = .slot t a b c d p := by
  cases u <;> simp [compGraph, compDirEdge] at h1 h2
  rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
  subst h2; rfl

private theorem compGraph_rel2_iff (N : ℕ) (t : Fin 6) (x y : Fin (N + 1))
    (ht : ∀ a b c d, tupleHolds N t a b c d → c.1 = 0 ∧ d.1 = 0) :
    rel2Pred (compGraph N) (.mTag t) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔
      tupleHolds N t x y ⟨0, Nat.zero_lt_succ N⟩ ⟨0, Nat.zero_lt_succ N⟩ := by
  constructor
  · rintro ⟨w, u1, u2, hmw, hwu1, hu1p, hu1x, hwu2, hu2p, hu2y⟩
    cases w <;> simp [compGraph, compDirEdge] at hmw
    rcases hmw with ⟨rfl, hth⟩
    have hu1 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 0 u1 hwu1 hu1p.symm
    have hu2 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 1 u2 hwu2 hu2p.symm
    subst hu1 hu2
    simp [compGraph, compDirEdge, proj4] at hu1x hu2y
    subst hu1x hu2y
    obtain ⟨hc0, hd0⟩ := ht _ _ _ _ hth
    have hc : _ = (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) := Fin.ext hc0
    have hd : _ = (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) := Fin.ext hd0
    rw [hc, hd] at hth
    exact hth
  · intro hth
    refine ⟨.tup t x y ⟨0, Nat.zero_lt_succ N⟩ ⟨0, Nat.zero_lt_succ N⟩,
      .slot t x y ⟨0, Nat.zero_lt_succ N⟩ ⟨0, Nat.zero_lt_succ N⟩ 0,
      .slot t x y ⟨0, Nat.zero_lt_succ N⟩ ⟨0, Nat.zero_lt_succ N⟩ 1, ?_⟩
    exact ⟨Or.inl ⟨rfl, hth⟩, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, Or.inr rfl,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, Or.inr rfl⟩

private theorem compGraph_rel3_iff (N : ℕ) (t : Fin 6) (x y z : Fin (N + 1))
    (ht : ∀ a b c d, tupleHolds N t a b c d → d.1 = 0) :
    rel3Pred (compGraph N) (.mTag t) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
      tupleHolds N t x y z ⟨0, Nat.zero_lt_succ N⟩ := by
  constructor
  · rintro ⟨w, u1, u2, u3, hmw, hwu1, hu1p, hu1x, hwu2, hu2p, hu2y, hwu3, hu3p, hu3z⟩
    cases w <;> simp [compGraph, compDirEdge] at hmw
    rcases hmw with ⟨rfl, hth⟩
    have hu1 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 0 u1 hwu1 hu1p.symm
    have hu2 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 1 u2 hwu2 hu2p.symm
    have hu3 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 2 u3 hwu3 hu3p.symm
    subst hu1 hu2 hu3
    simp [compGraph, compDirEdge, proj4] at hu1x hu2y hu3z
    subst hu1x hu2y hu3z
    have hd : _ = (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) := Fin.ext (ht _ _ _ _ hth)
    rw [hd] at hth
    exact hth
  · intro hth
    refine ⟨.tup t x y z ⟨0, Nat.zero_lt_succ N⟩,
      .slot t x y z ⟨0, Nat.zero_lt_succ N⟩ 0,
      .slot t x y z ⟨0, Nat.zero_lt_succ N⟩ 1,
      .slot t x y z ⟨0, Nat.zero_lt_succ N⟩ 2, ?_⟩
    exact ⟨Or.inl ⟨rfl, hth⟩, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, Or.inr rfl,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, Or.inr rfl,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inr rfl, Or.inr rfl⟩

private theorem compGraph_rel4_iff (N : ℕ) (k c m y : Fin (N + 1)) :
    rel4Pred (compGraph N) (.mTag 5) (.mPos 0) (.mPos 1) (.mPos 2) (.mPos 3)
        (.dom k) (.dom c) (.dom m) (.dom y) ↔
      EvalnFits N k.1 c.1 m.1 y.1 := by
  constructor
  · rintro ⟨w, u1, u2, u3, u4, hmw, hwu1, hu1p, hu1a, hwu2, hu2p, hu2b,
      hwu3, hu3p, hu3c, hwu4, hu4p, hu4d⟩
    cases w <;> simp [compGraph, compDirEdge] at hmw
    rcases hmw with ⟨rfl, hth⟩
    have hu1 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 0 u1 hwu1 hu1p.symm
    have hu2 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 1 u2 hwu2 hu2p.symm
    have hu3 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 2 u3 hwu3 hu3p.symm
    have hu4 := compGraph_slot_of_tup_mPos N _ _ _ _ _ 3 u4 hwu4 hu4p.symm
    subst hu1 hu2 hu3 hu4
    simp [compGraph, compDirEdge, proj4] at hu1a hu2b hu3c hu4d
    subst hu1a hu2b hu3c hu4d
    exact hth
  · intro hth
    refine ⟨.tup 5 k c m y,
      .slot 5 k c m y 0, .slot 5 k c m y 1, .slot 5 k c m y 2, .slot 5 k c m y 3, ?_⟩
    simp [compGraph, compDirEdge, proj4, tupleHolds, hth]

private theorem compGraph_axDomOrder (N : ℕ) :
    let := (compGraph N).structure
    axDomOrder.Realize Empty.elim (compMs N) := by
  let := (compGraph N).structure
  have hlt : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 < y.1 := by
    intro x y
    rw [compGraph_rel2_iff N 0 x y (fun _ _ _ _ h => h.2)]
    simp [tupleHolds]
  have hsucc : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 + 1 = y.1 := by
    intro x y
    rw [compGraph_rel2_iff N 1 x y (fun _ _ _ _ h => h.2)]
    simp [tupleHolds]
  simp only [axDomOrder, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_isDomG, realize_allDomG, realize_exDomG,
    realize_notF, realize_orF, realize_gEq, realize_gVar, BoundedFormula.realize_imp,
    realize_rel2G]
  simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [compMs, compGraph, compDirEdge]
  · intro x hx
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    change ¬ rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom a)
    rw [hlt]; omega
  · intro x hx y hy z hz hxy hyz
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    rcases (compGraph_mDom_iff N z).mp hz with ⟨c, rfl⟩
    change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom b) at hxy
    change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom b) (.dom c) at hyz
    change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom c)
    rw [hlt] at hxy hyz ⊢; omega
  · intro x hx y hy
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom b) ∨
      CompV.dom a = CompV.dom b ∨
      rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom b) (.dom a)
    rw [hlt, hlt]
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (congrArg CompV.dom (Fin.ext h)))
    · exact Or.inr (Or.inr h)
  · intro x hx
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    change ¬ rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom ⟨0, _⟩)
    rw [hlt]; dsimp; omega
  · intro x hx y hy hxy
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a) (.dom b) at hxy
    change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom b)
    rw [hsucc] at hxy; rw [hlt]; omega
  · intro x hx y hy z hz hxy hxz
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    rcases (compGraph_mDom_iff N z).mp hz with ⟨c, rfl⟩
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a) (.dom b) at hxy
    change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom c) at hxz
    change ¬ rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom c) (.dom b)
    rw [hsucc] at hxy; rw [hlt] at hxz ⊢; omega
  · intro x hx
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    by_cases ha : a.1 = 0
    · exact Or.inl (congrArg CompV.dom (Fin.ext ha))
    · refine Or.inr ⟨.dom ⟨a.1 - 1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
      change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨a.1 - 1, _⟩) (.dom a)
      rw [hsucc]; dsimp; omega

private theorem compGraph_axArith (N : ℕ) :
    let := (compGraph N).structure
    axArith.Realize Empty.elim (compMs N) := by
  let := (compGraph N).structure
  have hlt : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 < y.1 := by
    intro x y; rw [compGraph_rel2_iff N 0 x y (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hsucc : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 + 1 = y.1 := by
    intro x y; rw [compGraph_rel2_iff N 1 x y (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hadd : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        x.1 + y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 2 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hmul : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        x.1 * y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 3 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hpair : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        Nat.pair x.1 y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 4 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  simp only [axArith, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_allDomG, realize_exDomG, realize_andF,
    realize_notF, realize_gEq, realize_gVar, BoundedFormula.realize_imp,
    realize_rel2G, realize_rel3G]
  simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte]
  refine ⟨?_, ?_, ?_⟩
  · -- add
    intro x hx y hy z hz hxyz
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    rcases (compGraph_mDom_iff N z).mp hz with ⟨c, rfl⟩
    change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom a) (.dom b) (.dom c) at hxyz
    rw [hadd] at hxyz
    refine ⟨?_, ?_⟩
    · intro hb0
      have hb : b.1 = 0 := congrArg Fin.val (CompV.dom.inj hb0)
      exact congrArg CompV.dom (Fin.ext (by omega))
    · intro y' hy' hsy
      rcases (compGraph_mDom_iff N y').mp hy' with ⟨b', rfl⟩
      change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom b') (.dom b) at hsy
      rw [hsucc] at hsy
      refine ⟨.dom ⟨a.1 + b'.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_⟩
      · change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨a.1 + b'.1, _⟩) (.dom c)
        rw [hsucc]; dsimp; omega
      · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom a) (.dom b') (.dom ⟨a.1 + b'.1, _⟩)
        rw [hadd]
  · -- mul
    intro x hx y hy z hz hxyz
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    rcases (compGraph_mDom_iff N z).mp hz with ⟨c, rfl⟩
    change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) (.dom a) (.dom b) (.dom c) at hxyz
    rw [hmul] at hxyz
    refine ⟨?_, ?_⟩
    · intro hb0
      have hb : b.1 = 0 := congrArg Fin.val (CompV.dom.inj hb0)
      exact congrArg CompV.dom (Fin.ext (by rw [← hxyz, hb, Nat.mul_zero]))
    · intro y' hy' hsy
      rcases (compGraph_mDom_iff N y').mp hy' with ⟨b', rfl⟩
      change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom b') (.dom b) at hsy
      rw [hsucc] at hsy
      have hle : a.1 * b'.1 ≤ c.1 := by rw [← hxyz, ← hsy, Nat.mul_succ]; omega
      refine ⟨.dom ⟨a.1 * b'.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom ⟨a.1 * b'.1, _⟩) (.dom a) (.dom c)
        rw [hadd]; rw [← hxyz, ← hsy, Nat.mul_succ]
      · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) (.dom a) (.dom b') (.dom ⟨a.1 * b'.1, _⟩)
        rw [hmul]
  · -- pair
    intro x hx y hy z hz hxyz
    rcases (compGraph_mDom_iff N x).mp hx with ⟨a, rfl⟩
    rcases (compGraph_mDom_iff N y).mp hy with ⟨b, rfl⟩
    rcases (compGraph_mDom_iff N z).mp hz with ⟨c, rfl⟩
    change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) (.dom a) (.dom b) (.dom c) at hxyz
    rw [hpair] at hxyz
    refine ⟨?_, ?_⟩
    · intro hab
      change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom b) at hab
      rw [hlt] at hab
      rw [Nat.pair, if_pos hab] at hxyz
      refine ⟨.dom ⟨b.1 * b.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) (.dom b) (.dom b) (.dom ⟨b.1 * b.1, _⟩)
        rw [hmul]
      · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom ⟨b.1 * b.1, _⟩) (.dom a) (.dom c)
        rw [hadd]; exact hxyz
    · intro hnab
      have hge : ¬ a.1 < b.1 := fun h => hnab (by
        change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a) (.dom b)
        exact (hlt a b).mpr h)
      rw [Nat.pair, if_neg hge] at hxyz
      refine ⟨.dom ⟨a.1 * a.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨a.1 * a.1 + a.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) (.dom a) (.dom a) (.dom ⟨a.1 * a.1, _⟩)
        rw [hmul]
      · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom ⟨a.1 * a.1, _⟩) (.dom a) (.dom ⟨a.1 * a.1 + a.1, _⟩)
        rw [hadd]
      · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom ⟨a.1 * a.1 + a.1, _⟩) (.dom b) (.dom c)
        rw [hadd]; exact hxyz

private theorem compGraph_axEvalBase (N : ℕ) :
    let := (compGraph N).structure
    axEvalBase.Realize Empty.elim (compMs N) := by
  let := (compGraph N).structure
  have hlt : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 < y.1 := by
    intro x y; rw [compGraph_rel2_iff N 0 x y (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hsucc : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 + 1 = y.1 := by
    intro x y; rw [compGraph_rel2_iff N 1 x y (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hpair : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        Nat.pair x.1 y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 4 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  simp only [axEvalBase, realize_allDomG, BoundedFormula.realize_imp, realize_andListG,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_notF, realize_gEq, realize_gVar, realize_andF, realize_exDomG,
    realize_rel2G, realize_rel3G, realize_rel4G]
  simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte]
  intro vk hvk vc hvc vn hvn vy hvy hev
  rcases (compGraph_mDom_iff N vk).mp hvk with ⟨⟨kv, hkv⟩, rfl⟩
  rcases (compGraph_mDom_iff N vc).mp hvc with ⟨⟨cv, hcv⟩, rfl⟩
  rcases (compGraph_mDom_iff N vn).mp hvn with ⟨⟨mv, hmv⟩, rfl⟩
  rcases (compGraph_mDom_iff N vy).mp hvy with ⟨⟨yv, hyv⟩, rfl⟩
  change rel4Pred (compGraph N) (.mTag 5) (.mPos 0) (.mPos 1) (.mPos 2) (.mPos 3)
    (.dom ⟨kv, hkv⟩) (.dom ⟨cv, hcv⟩) (.dom ⟨mv, hmv⟩) (.dom ⟨yv, hyv⟩) at hev
  rw [compGraph_rel4_iff] at hev
  dsimp only at hev
  have hbd := hev.le_bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk0
    have hk : kv = 0 := congrArg Fin.val (CompV.dom.inj hk0)
    omega
  · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom ⟨mv, hmv⟩) (.dom ⟨kv, hkv⟩)
    exact (hlt ⟨mv, hmv⟩ ⟨kv, hkv⟩).mpr hbd.2.1
  · intro hc0
    have hc : cv = 0 := congrArg Fin.val (CompV.dom.inj hc0)
    refine ⟨?_, ?_⟩
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom ⟨mv, hmv⟩) (.dom ⟨kv, hkv⟩)
      exact (hlt ⟨mv, hmv⟩ ⟨kv, hkv⟩).mpr hbd.2.1
    · cases hev with
      | zero => exact congrArg CompV.dom (Fin.ext rfl)
      | _ => simp at hc
  · intro hsc
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨0, _⟩) (.dom ⟨cv, hcv⟩) at hsc
    rw [hsucc] at hsc; dsimp only at hsc
    refine ⟨?_, ?_⟩
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom ⟨mv, hmv⟩) (.dom ⟨kv, hkv⟩)
      exact (hlt ⟨mv, hmv⟩ ⟨kv, hkv⟩).mpr hbd.2.1
    · change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨mv, hmv⟩) (.dom ⟨yv, hyv⟩)
      rw [hsucc]
      cases hev with
      | succ => rfl
      | _ => simp at hsc
  · intro v1 hv1 hs01 hs12
    rcases (compGraph_mDom_iff N v1).mp hv1 with ⟨a1, rfl⟩
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨0, _⟩) (.dom a1) at hs01
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a1) (.dom ⟨cv, hcv⟩) at hs12
    rw [hsucc] at hs01 hs12; dsimp only at hs01 hs12
    refine ⟨?_, ?_⟩
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom ⟨mv, hmv⟩) (.dom ⟨kv, hkv⟩)
      exact (hlt ⟨mv, hmv⟩ ⟨kv, hkv⟩).mpr hbd.2.1
    · cases hev with
      | left =>
        have hb_le : mv.unpair.2 ≤ mv := Nat.unpair_right_le mv
        refine ⟨.dom ⟨mv.unpair.2, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
        change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) (.dom ⟨mv.unpair.1, hyv⟩) (.dom ⟨mv.unpair.2, _⟩) (.dom ⟨mv, hmv⟩)
        rw [hpair]; exact Nat.pair_unpair mv
      | _ => omega
  · intro v1 hv1 v2 hv2 hs01 hs12 hs23
    rcases (compGraph_mDom_iff N v1).mp hv1 with ⟨a1, rfl⟩
    rcases (compGraph_mDom_iff N v2).mp hv2 with ⟨a2, rfl⟩
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨0, _⟩) (.dom a1) at hs01
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a1) (.dom a2) at hs12
    change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a2) (.dom ⟨cv, hcv⟩) at hs23
    rw [hsucc] at hs01 hs12 hs23; dsimp only at hs01 hs12 hs23
    refine ⟨?_, ?_⟩
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom ⟨mv, hmv⟩) (.dom ⟨kv, hkv⟩)
      exact (hlt ⟨mv, hmv⟩ ⟨kv, hkv⟩).mpr hbd.2.1
    · cases hev with
      | right =>
        have ha_le : mv.unpair.1 ≤ mv := Nat.unpair_left_le mv
        refine ⟨.dom ⟨mv.unpair.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
        change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) (.dom ⟨mv.unpair.1, _⟩) (.dom ⟨mv.unpair.2, hyv⟩) (.dom ⟨mv, hmv⟩)
        rw [hpair]; exact Nat.pair_unpair mv
      | _ => omega

private theorem compGraph_axEvalStep (N : ℕ) :
    let := (compGraph N).structure
    axEvalStep.Realize Empty.elim (compMs N) := by
  let := (compGraph N).structure
  have hlt : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 < y.1 := by
    intro x y; rw [compGraph_rel2_iff N 0 x y (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hsucc : ∀ x y : Fin (N + 1),
      rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom x) (.dom y) ↔ x.1 + 1 = y.1 := by
    intro x y; rw [compGraph_rel2_iff N 1 x y (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hadd : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        x.1 + y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 2 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hmul : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        x.1 * y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 3 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  have hpair : ∀ x y z : Fin (N + 1),
      rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) (.dom x) (.dom y) (.dom z) ↔
        Nat.pair x.1 y.1 = z.1 := by
    intro x y z; rw [compGraph_rel3_iff N 4 x y z (fun _ _ _ _ h => h.2)]; simp [tupleHolds]
  simp only [axEvalStep, realize_allDomG, BoundedFormula.realize_imp, realize_exDomG,
    realize_andListG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, realize_gEq, realize_gVar, realize_andF, realize_notF,
    realize_rel2G, realize_rel3G, realize_rel4G]
  simp only [Nat.reduceLT, Nat.reduceAdd, Fin.castLE, fin_snoc_val, ↓reduceDIte]
  intro vk hvk vc hvc vn hvn vy hvy hev v1 hv1 v2 hv2 v3 hv3 v4 hv4 hs01 hs12 hs23 hs34 hlt3c
  rcases (compGraph_mDom_iff N vk).mp hvk with ⟨⟨kv, hkv⟩, rfl⟩
  rcases (compGraph_mDom_iff N vc).mp hvc with ⟨⟨cv, hcv⟩, rfl⟩
  rcases (compGraph_mDom_iff N vn).mp hvn with ⟨⟨mv, hmv⟩, rfl⟩
  rcases (compGraph_mDom_iff N vy).mp hvy with ⟨⟨yv, hyv⟩, rfl⟩
  rcases (compGraph_mDom_iff N v1).mp hv1 with ⟨a1, rfl⟩
  rcases (compGraph_mDom_iff N v2).mp hv2 with ⟨a2, rfl⟩
  rcases (compGraph_mDom_iff N v3).mp hv3 with ⟨a3, rfl⟩
  rcases (compGraph_mDom_iff N v4).mp hv4 with ⟨a4, rfl⟩
  change rel4Pred (compGraph N) (.mTag 5) (.mPos 0) (.mPos 1) (.mPos 2) (.mPos 3)
    (.dom ⟨kv, hkv⟩) (.dom ⟨cv, hcv⟩) (.dom ⟨mv, hmv⟩) (.dom ⟨yv, hyv⟩) at hev
  rw [compGraph_rel4_iff] at hev
  dsimp only at hev
  change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom ⟨0, _⟩) (.dom a1) at hs01
  change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a1) (.dom a2) at hs12
  change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a2) (.dom a3) at hs23
  change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom a3) (.dom a4) at hs34
  change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) (.dom a3) (.dom ⟨cv, hcv⟩) at hlt3c
  rw [hsucc] at hs01 hs12 hs23 hs34; dsimp only at hs01 hs12 hs23 hs34
  rw [hlt] at hlt3c; dsimp only at hlt3c
  have ha1 : a1.1 = 1 := by omega
  have ha2 : a2.1 = 2 := by omega
  have ha3 : a3.1 = 3 := by omega
  have ha4 : a4.1 = 4 := by omega
  cases hev with
  | zero | succ | left | right => omega
  | @pair _ c' _ cf cg yf yg hk hc _ hc' hf hg hy =>
    have hcf_le : cf ≤ Nat.pair cf cg := Nat.left_le_pair cf cg
    have hcg_le : cg ≤ Nat.pair cf cg := Nat.right_le_pair cf cg
    have hyf_le : yf ≤ Nat.pair yf yg := Nat.left_le_pair yf yg
    have hyg_le : yg ≤ Nat.pair yf yg := Nat.right_le_pair yf yg
    refine ⟨.dom ⟨c', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨4 * Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cf, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hmul]; dsimp; rw [ha4]
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) _ _; rw [hlt]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
    · intro _
      refine ⟨.dom ⟨yf, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨yg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · exact (compGraph_rel4_iff N ⟨kv, hkv⟩ ⟨cf, by omega⟩ ⟨mv, hmv⟩ ⟨yf, by omega⟩).mpr hf
      · exact (compGraph_rel4_iff N ⟨kv, hkv⟩ ⟨cg, by omega⟩ ⟨mv, hmv⟩ ⟨yg, by omega⟩).mpr hg
      · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
  | @prec_zero _ c' a cf cg _ hk hc hmk hc' hf =>
    have hcf_le : cf ≤ Nat.pair cf cg := Nat.left_le_pair cf cg
    have hcg_le : cg ≤ Nat.pair cf cg := Nat.right_le_pair cf cg
    have ha_le : a ≤ Nat.pair a 0 := Nat.left_le_pair a 0
    refine ⟨.dom ⟨c', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨4 * Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cf, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hmul]; dsimp; rw [ha4]
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) _ _; rw [hlt]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro _
      refine ⟨.dom ⟨a, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
      · intro _; exact (compGraph_rel4_iff N ⟨kv, hkv⟩ ⟨cf, by omega⟩ ⟨a, by omega⟩ ⟨yv, hyv⟩).mpr hf
      · intro vb' hvb' hsb'
        rcases (compGraph_mDom_iff N vb').mp hvb' with ⟨b', rfl⟩
        change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom b') (.dom ⟨0, _⟩) at hsb'
        rw [hsucc] at hsb'; dsimp at hsb'; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
  | @prec_succ k0 c' a b' cf cg i _ hk hc hmk hc' hi harg hg =>
    have hcf_le : cf ≤ Nat.pair cf cg := Nat.left_le_pair cf cg
    have hcg_le : cg ≤ Nat.pair cf cg := Nat.right_le_pair cf cg
    have ha_le : a ≤ Nat.pair a (b' + 1) := Nat.left_le_pair a (b' + 1)
    have hb_le : b' + 1 ≤ Nat.pair a (b' + 1) := Nat.right_le_pair a (b' + 1)
    have hi_le : i ≤ N := hi.le_bound.2.2
    have hab'_le : Nat.pair a b' ≤ N := by have := hi.le_bound; omega
    have hb'i_le : Nat.pair b' i ≤ N := le_trans (Nat.right_le_pair a (Nat.pair b' i)) harg
    refine ⟨.dom ⟨c', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨4 * Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cf, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hmul]; dsimp; rw [ha4]
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) _ _; rw [hlt]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro _
      refine ⟨.dom ⟨a, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨b' + 1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
      · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
      · intro vb' hvb' hsb'
        rcases (compGraph_mDom_iff N vb').mp hvb' with ⟨b'', rfl⟩
        change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) (.dom b'') (.dom ⟨b' + 1, _⟩) at hsb'
        rw [hsucc] at hsb'; dsimp at hsb'
        have hb''_eq : b''.1 = b' := by omega
        refine ⟨.dom ⟨k0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
          .dom ⟨i, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
          .dom ⟨Nat.pair a b', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
          .dom ⟨Nat.pair b' i, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
          .dom ⟨Nat.pair a (Nat.pair b' i), by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) _ _; rw [hsucc]
        · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]; dsimp; rw [hb''_eq]
        · exact (compGraph_rel4_iff N ⟨k0, by omega⟩ ⟨c' + 4, hcv⟩ ⟨Nat.pair a b', by omega⟩ ⟨i, by omega⟩).mpr hi
        · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]; dsimp; rw [hb''_eq]
        · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
        · exact (compGraph_rel4_iff N ⟨k0 + 1, hkv⟩ ⟨cg, by omega⟩ ⟨Nat.pair a (Nat.pair b' i), by omega⟩ ⟨yv, hyv⟩).mpr hg
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
  | @comp _ c' _ cf cg yg _ hk hc _ hc' hg hf =>
    have hcf_le : cf ≤ Nat.pair cf cg := Nat.left_le_pair cf cg
    have hcg_le : cg ≤ Nat.pair cf cg := Nat.right_le_pair cf cg
    have hyg_le : yg ≤ N := hg.le_bound.2.2
    refine ⟨.dom ⟨c', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨4 * Nat.pair cf cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨2, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cf, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨cg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hmul]; dsimp; rw [ha4]
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) _ _; rw [hlt]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro _
      refine ⟨.dom ⟨yg, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_⟩
      · exact (compGraph_rel4_iff N ⟨kv, hkv⟩ ⟨cg, by omega⟩ ⟨mv, hmv⟩ ⟨yg, by omega⟩).mpr hg
      · exact (compGraph_rel4_iff N ⟨kv, hkv⟩ ⟨cf, by omega⟩ ⟨yg, by omega⟩ ⟨yv, hyv⟩).mpr hf
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
  | @rfind_zero _ c' a _ m0 hk hc hmk hc' hm0 =>
    have hcf_le : m0.unpair.1 ≤ m0 := Nat.unpair_left_le m0
    have hcg_le : m0.unpair.2 ≤ m0 := Nat.unpair_right_le m0
    have ha_le : a ≤ Nat.pair a yv := Nat.left_le_pair a yv
    have hst_le : yv ≤ Nat.pair a yv := Nat.right_le_pair a yv
    refine ⟨.dom ⟨c', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨m0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨4 * m0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨3, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨m0.unpair.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨m0.unpair.2, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hmul]; dsimp; rw [ha4]
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) _ _; rw [hlt]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]; exact Nat.pair_unpair m0
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro _
      refine ⟨.dom ⟨a, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨yv, hyv⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
      · exact (compGraph_rel4_iff N ⟨kv, hkv⟩ ⟨m0, by omega⟩ ⟨Nat.pair a yv, hmv⟩ ⟨0, by omega⟩).mpr hm0
      · intro _; exact congrArg CompV.dom (Fin.ext rfl)
      · intro hne; exact absurd rfl hne
  | @rfind_succ k0 c' a st m0 x _ hk hc hmk hc' hx hm0 hn' hrec =>
    have hcf_le : m0.unpair.1 ≤ m0 := Nat.unpair_left_le m0
    have hcg_le : m0.unpair.2 ≤ m0 := Nat.unpair_right_le m0
    have ha_le : a ≤ Nat.pair a st := Nat.left_le_pair a st
    have hst_le : st ≤ Nat.pair a st := Nat.right_le_pair a st
    have hst1_le : st + 1 ≤ Nat.pair a (st + 1) := Nat.right_le_pair a (st + 1)
    have hx_le : x ≤ N := hm0.le_bound.2.2
    refine ⟨.dom ⟨c', by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨m0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨4 * m0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨3, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨m0.unpair.1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
      .dom ⟨m0.unpair.2, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 3) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hmul]; dsimp; rw [ha4]
    · change rel3Pred (compGraph N) (.mTag 2) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hadd]; dsimp; omega
    · change rel2Pred (compGraph N) (.mTag 0) (.mPos 0) (.mPos 1) _ _; rw [hlt]; dsimp; omega
    · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]; exact Nat.pair_unpair m0
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro h; exfalso; have := congrArg Fin.val (CompV.dom.inj h); dsimp at this; omega
    · intro _
      refine ⟨.dom ⟨a, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨st, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
        .dom ⟨x, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
      · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
      · exact (compGraph_rel4_iff N ⟨k0 + 1, hkv⟩ ⟨m0, by omega⟩ ⟨Nat.pair a st, hmv⟩ ⟨x, by omega⟩).mpr hm0
      · intro hx0; exfalso; exact hx (congrArg Fin.val (CompV.dom.inj hx0))
      · intro _
        refine ⟨.dom ⟨k0, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
          .dom ⟨st + 1, by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
          .dom ⟨Nat.pair a (st + 1), by omega⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
        · change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) _ _; rw [hsucc]
        · change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1) _ _; rw [hsucc]
        · change rel3Pred (compGraph N) (.mTag 4) (.mPos 0) (.mPos 1) (.mPos 2) _ _ _; rw [hpair]
        · exact (compGraph_rel4_iff N ⟨k0, by omega⟩ ⟨c' + 4, hcv⟩ ⟨Nat.pair a (st + 1), by omega⟩ ⟨yv, hyv⟩).mpr hrec

private theorem realize_wrapNatChainG_mpr {V : Type*} {G : SimpleGraph V}
    (ms : Fin 12 → V) :
    ∀ (k : ℕ) (φ : Language.graph.BoundedFormula Empty (12 + k + 1)) (xs : Fin (k + 1) → V),
      (∀ i : Fin (k + 1), G.Adj (ms 0) (xs i)) →
      (∀ i : Fin k, rel2Pred G (ms 3) (ms 8) (ms 9) (xs i.castSucc) (xs i.succ)) →
      (let := G.structure; φ.Realize Empty.elim (Fin.append (m := 12) (n := k + 1) ms xs)) →
      (let := G.structure; (wrapNatChainG k φ).Realize Empty.elim (Fin.snoc ms (xs 0)))
  | 0, φ, xs, _, _, hφ => by
    let := G.structure
    have heq : Fin.append (m := 12) (n := 1) ms xs = Fin.snoc (α := fun _ => V) ms (xs 0) := by
      ext i
      cases i using Fin.lastCases with
      | last =>
        change Fin.append (m := 12) (n := 1) ms xs (Fin.natAdd 12 0) = _
        rw [Fin.append_right, Fin.snoc_last]
      | cast j =>
        change Fin.append (m := 12) (n := 1) ms xs (Fin.castAdd 1 j) = _
        rw [Fin.append_left, Fin.snoc_castSucc]
    rwa [← heq]
  | k + 1, φ, xs, hdom, hsucc, hφ => by
    let := G.structure
    let xs' : Fin (k + 1) → V := fun i => xs i.castSucc
    have hxs'0 : xs' 0 = xs 0 := rfl
    rw [wrapNatChainG, ← hxs'0]
    refine realize_wrapNatChainG_mpr ms k _ xs' (fun i => hdom i.castSucc)
      (fun i => hsucc i.castSucc) ?_
    simp only [realize_exDomG]
    have h0 : Fin.append (m := 12) (n := k + 1) ms xs' ⟨0, by omega⟩ = ms 0 := by
      change Fin.append (m := 12) (n := k + 1) ms xs' (Fin.castAdd (k + 1) 0) = ms 0
      rw [Fin.append_left]
    refine ⟨xs (Fin.last (k + 1)), by rw [h0]; exact hdom _, ?_⟩
    have happ : Fin.snoc (α := fun _ => V) (Fin.append (m := 12) (n := k + 1) ms xs')
        (xs (Fin.last (k + 1))) = Fin.append (m := 12) (n := k + 2) ms xs := by
      ext i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        change xs (Fin.last (k + 1)) = Fin.append (m := 12) (n := k + 2) ms xs (Fin.natAdd 12 (Fin.last (k + 1)))
        rw [Fin.append_right]
      | cast j =>
        rw [Fin.snoc_castSucc]
        by_cases hj : j.1 < 12
        · have h1 : Fin.append (m := 12) (n := k + 1) ms xs' j =
              Fin.append (m := 12) (n := k + 1) ms xs' (Fin.castAdd (k + 1) ⟨j.1, hj⟩) :=
            congrArg _ (Fin.ext rfl)
          have h2 : Fin.append (m := 12) (n := k + 2) ms xs j.castSucc =
              Fin.append (m := 12) (n := k + 2) ms xs (Fin.castAdd (k + 2) ⟨j.1, hj⟩) :=
            congrArg _ (Fin.ext rfl)
          rw [h1, h2, Fin.append_left, Fin.append_left]
        · have h1 : Fin.append (m := 12) (n := k + 1) ms xs' j =
              Fin.append (m := 12) (n := k + 1) ms xs' (Fin.natAdd 12 ⟨j.1 - 12, by omega⟩) :=
            congrArg _ (Fin.ext (by dsimp; omega))
          have h2 : Fin.append (m := 12) (n := k + 2) ms xs j.castSucc =
              Fin.append (m := 12) (n := k + 2) ms xs (Fin.natAdd 12 (⟨j.1 - 12, by omega⟩ : Fin (k + 1)).castSucc) :=
            congrArg _ (Fin.ext (by dsimp; omega))
          rw [h1, h2, Fin.append_right, Fin.append_right]
    rw [realize_andF, happ]
    refine ⟨?_, hφ⟩
    simp only [realize_rel2G]
    have hm : ∀ m : Fin 12, Fin.append (m := 12) (n := k + 2) ms xs (Fin.castLE (by omega) m) = ms m := fun m => by
      have : (Fin.castLE (by omega) m : Fin (12 + (k + 1) + 1)) = Fin.castAdd (k + 2) m := rfl
      rw [this, Fin.append_left]
    have hk1 : Fin.append (m := 12) (n := k + 2) ms xs ⟨12 + k, by omega⟩ = xs (Fin.last k).castSucc := by
      have : (⟨12 + k, by omega⟩ : Fin (12 + (k + 1) + 1)) = Fin.natAdd 12 (Fin.last k).castSucc :=
        Fin.ext (by simp)
      rw [this, Fin.append_right]
    have hk2 : Fin.append (m := 12) (n := k + 2) ms xs ⟨12 + k + 1, by omega⟩ = xs (Fin.last k).succ := by
      have : (⟨12 + k + 1, by omega⟩ : Fin (12 + (k + 1) + 1)) = Fin.natAdd 12 (Fin.last k).succ :=
        Fin.ext (by simp; omega)
      rw [this, Fin.append_right]
    have h8 : Fin.append (m := 12) (n := k + 2) ms xs ⟨8, by omega⟩ = ms 8 := hm 8
    have h9 : Fin.append (m := 12) (n := k + 2) ms xs ⟨9, by omega⟩ = ms 9 := hm 9
    rw [hm 3, h8, h9, hk1, hk2]
    exact hsucc (Fin.last k)

private theorem graphHaltingSentence_complete (n : ℕ)
    (hdom : ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      2 ≤ Fintype.card V ∧
      @Language.Sentence.Realize _ V G.structure (graphHaltingSentence n) := by
  obtain ⟨Y, hY⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨K, hK⟩ := Nat.Partrec.Code.evaln_complete.mp hY
  obtain ⟨N0, hN0⟩ := exists_evalnFits (K, n) K n 0 Y rfl hK
  let N := max N0 (max K (max n (max Y 4)))
  have hfits : EvalnFits N K n 0 Y := hN0.mono (le_max_left _ _)
  refine ⟨CompV N, instFintypeCompV N, compGraph N, ?_, ?_⟩
  · have hne : (CompV.mDom : CompV N) ≠ CompV.mPos 0 := by intro h; cases h
    have h2 : 1 < Fintype.card (CompV N) := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
    omega
  · let := (compGraph N).structure
    simp only [Language.Sentence.Realize, Language.Formula.Realize, graphHaltingSentence, realize_exNG]
    refine ⟨compMs N, ?_⟩
    have hdef : (default : Empty → CompV N) = Empty.elim := Subsingleton.elim _ _
    have hms_eq : Fin.append (default : Fin 0 → CompV N) (compMs N) = compMs N := by
      ext i; simp [Fin.append, Fin.addCases]
    rw [hdef, hms_eq]
    rw [realize_andF]
    refine ⟨?_, ?_⟩
    · simp only [graphAxioms, realize_andListG, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨compGraph_axDomOrder N, compGraph_axArith N, compGraph_axEvalBase N, compGraph_axEvalStep N⟩
    · simp only [realize_exDomG]
      refine ⟨.dom ⟨0, Nat.zero_lt_succ N⟩, (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩, ?_⟩
      rw [realize_andF]
      refine ⟨?_, ?_⟩
      · simp only [Nat.reduceLT, Nat.reduceAdd, eq12_1G, realize_gEq, realize_gVar, fin_snoc_val, ↓reduceDIte]
        rfl
      · refine realize_wrapNatChainG_mpr (compMs N) n (evalTailG n)
            (fun i : Fin (n + 1) => .dom ⟨i.1, by omega⟩)
            (fun i => (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩) ?_ ?_
        · intro i
          change rel2Pred (compGraph N) (.mTag 1) (.mPos 0) (.mPos 1)
            (.dom ⟨i.1, by omega⟩) (.dom ⟨i.1 + 1, by omega⟩)
          rw [compGraph_rel2_iff N 1 _ _ (fun _ _ _ _ h => h.2)]
          simp [tupleHolds]
        · simp only [evalTailG, realize_exDomG, realize_rel4G]
          have hm0 : Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩)
              ⟨0, by omega⟩ = .mDom := by
            change Fin.append _ _ (Fin.castAdd (n + 1) 0) = _
            rw [Fin.append_left]; rfl
          refine ⟨.dom ⟨K, by omega⟩, by rw [hm0]; exact (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩,
            .dom ⟨Y, by omega⟩, ?_, ?_⟩
          · rw [fin_snoc_lt _ _ ⟨0, by omega⟩ (by dsimp; omega), hm0]
            exact (compGraph_mDom_iff N _).mpr ⟨_, rfl⟩
          · have hms_get : ∀ m : Fin 12,
                Fin.snoc (α := fun _ => CompV N)
                  (Fin.snoc (α := fun _ => CompV N)
                    (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                    (.dom ⟨K, by omega⟩))
                  (.dom ⟨Y, by omega⟩) (Fin.castLE (by omega) m) = compMs N m := by
              intro m
              have h1 : (Fin.castLE (by omega) m : Fin (12 + n + 3)) =
                  (Fin.castAdd (n + 1) m).castSucc.castSucc := rfl
              rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]
            have hvk : Fin.snoc (α := fun _ => CompV N)
                (Fin.snoc (α := fun _ => CompV N)
                  (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                  (.dom ⟨K, by omega⟩))
                (.dom ⟨Y, by omega⟩) ⟨12 + n + 1, by omega⟩ = .dom ⟨K, by omega⟩ := by
              change Fin.snoc _ _ (Fin.last (12 + (n + 1))).castSucc = _
              rw [Fin.snoc_castSucc, Fin.snoc_last]
            have hvy : Fin.snoc (α := fun _ => CompV N)
                (Fin.snoc (α := fun _ => CompV N)
                  (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                  (.dom ⟨K, by omega⟩))
                (.dom ⟨Y, by omega⟩) ⟨12 + n + 2, by omega⟩ = .dom ⟨Y, by omega⟩ := by
              change Fin.snoc _ _ (Fin.last (12 + n + 2)) = _
              rw [Fin.snoc_last]
            have hxn : Fin.snoc (α := fun _ => CompV N)
                (Fin.snoc (α := fun _ => CompV N)
                  (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                  (.dom ⟨K, by omega⟩))
                (.dom ⟨Y, by omega⟩) ⟨12 + n, by omega⟩ = .dom ⟨n, by omega⟩ := by
              have h1 : (⟨12 + n, by omega⟩ : Fin (12 + n + 3)) =
                  (⟨12 + n, by omega⟩ : Fin (12 + n + 1)).castSucc.castSucc := rfl
              rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
              have h2 : (⟨12 + n, by omega⟩ : Fin (12 + n + 1)) = Fin.natAdd 12 (Fin.last n) := by
                ext; simp
              rw [h2, Fin.append_right]; rfl
            have h8 : Fin.snoc (α := fun _ => CompV N) (Fin.snoc (α := fun _ => CompV N)
                (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                (.dom ⟨K, by omega⟩)) (.dom ⟨Y, by omega⟩) ⟨8, by omega⟩ = compMs N 8 := hms_get 8
            have h9 : Fin.snoc (α := fun _ => CompV N) (Fin.snoc (α := fun _ => CompV N)
                (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                (.dom ⟨K, by omega⟩)) (.dom ⟨Y, by omega⟩) ⟨9, by omega⟩ = compMs N 9 := hms_get 9
            have h10 : Fin.snoc (α := fun _ => CompV N) (Fin.snoc (α := fun _ => CompV N)
                (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                (.dom ⟨K, by omega⟩)) (.dom ⟨Y, by omega⟩) ⟨10, by omega⟩ = compMs N 10 := hms_get 10
            have h11 : Fin.snoc (α := fun _ => CompV N) (Fin.snoc (α := fun _ => CompV N)
                (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                (.dom ⟨K, by omega⟩)) (.dom ⟨Y, by omega⟩) ⟨11, by omega⟩ = compMs N 11 := hms_get 11
            have h1 : Fin.snoc (α := fun _ => CompV N) (Fin.snoc (α := fun _ => CompV N)
                (Fin.append (compMs N) (fun i : Fin (n + 1) => CompV.dom ⟨i.1, by omega⟩))
                (.dom ⟨K, by omega⟩)) (.dom ⟨Y, by omega⟩) ⟨1, by omega⟩ = compMs N 1 := hms_get 1
            rw [hms_get 7, h8, h9, h10, h11, hvk, hxn, h1, hvy]
            exact (compGraph_rel4_iff N ⟨K, by omega⟩ ⟨n, by omega⟩ ⟨0, by omega⟩ ⟨Y, by omega⟩).mpr hfits

-- ============================================================================
-- Part 6: Reduction from Halting Problem to `finCommRingTheory` + `Primrec`
-- ============================================================================

private def ringNegSentenceOfCode (n : ℕ) : Language.ring.Sentence :=
  BoundedFormula.all (BoundedFormula.all (ringOfGraphCond.imp (notF (transGraph (graphHaltingSentence n)))))

private theorem ringOfGraphCond_graphRing {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
    ringOfGraphCond.Realize Empty.elim ![grE (E := G.Adj), grZ (E := G.Adj)] := by
  let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
  have h1lt : 1 < Fintype.card V := by omega
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h1lt
  simp only [ringOfGraphCond, realize_exF, realize_andF, realize_notF,
    realize_isVertexR, realize_eqVertexR]
  refine ⟨grV (E := G.Adj) a, grV (E := G.Adj) b, ?_, ?_, ?_⟩
  · have h1 : (rVar 1 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grZ (E := G.Adj) := by
      simp [rVar]
    have h2 : (rVar 2 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grV (E := G.Adj) a := by
      simp [rVar]
    rw [h1, h2]
    exact gr_isVertex_grV hcard a
  · have h1 : (rVar 1 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grZ (E := G.Adj) := by
      simp [rVar]
    have h3 : (rVar 3 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grV (E := G.Adj) b := by
      simp [rVar]
    rw [h1, h3]
    exact gr_isVertex_grV hcard b
  · have h0 : (rVar 0 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grE (E := G.Adj) := by
      simp [rVar]
    have h1 : (rVar 1 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grZ (E := G.Adj) := by
      simp [rVar]
    have h2 : (rVar 2 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grV (E := G.Adj) a := by
      simp [rVar]
    have h3 : (rVar 3 : Language.ring.Term (Empty ⊕ Fin 4)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![grE (E := G.Adj), grZ (E := G.Adj)] (grV (E := G.Adj) a)) (grV (E := G.Adj) b))) = grV (E := G.Adj) b := by
      simp [rVar]
    rw [h0, h1, h2, h3]
    intro heq
    have ha : (grV (E := G.Adj) a).r0 = 0 ∧ (grV (E := G.Adj) a).r1e = 0 ∧ (grV (E := G.Adj) a).r1z = 0 ∧
        (grV (E := G.Adj) a).r1v a ≠ 0 ∧ ∀ j, j ≠ a → (grV (E := G.Adj) a).r1v j = 0 := by
      simp [grV]
    have hb : (grV (E := G.Adj) b).r0 = 0 ∧ (grV (E := G.Adj) b).r1e = 0 ∧ (grV (E := G.Adj) b).r1z = 0 ∧
        (grV (E := G.Adj) b).r1v b ≠ 0 ∧ ∀ j, j ≠ b → (grV (E := G.Adj) b).r1v j = 0 := by
      simp [grV]
    exact hab ((gr_eqVertex_iff (E := G.Adj) (fun _ _ h => G.symm.symm _ _ h) (fun u h => G.loopless.irrefl u h) ha hb).mp heq)

private theorem ringNegSentenceOfCode_mem_iff (n : ℕ) :
    ringNegSentenceOfCode n ∈ finCommRingTheory ↔
      ¬ ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom := by
  constructor
  · intro hmem hdom
    obtain ⟨V, hfin, G, hcard, hreal⟩ := graphHaltingSentence_complete n hdom
    classical
    let : Fintype V := hfin
    let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    have hR := hmem (GraphRing V G.Adj)
    let := FirstOrder.Ring.compatibleRingOfRing (GraphRing V G.Adj)
    simp only [Language.Sentence.Realize, Language.Formula.Realize, ringNegSentenceOfCode,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_notF] at hR
    have hdef : (default : Empty → GraphRing V G.Adj) = Empty.elim := Subsingleton.elim _ _
    have hsnoc : Fin.snoc (α := fun _ => GraphRing V G.Adj)
        (Fin.snoc (α := fun _ => GraphRing V G.Adj) (default : Fin 0 → GraphRing V G.Adj) grE) grZ =
        ![grE (E := G.Adj), grZ (E := G.Adj)] := by
      ext i; fin_cases i <;> rfl
    have hR' := hR grE grZ
    rw [hdef, hsnoc] at hR'
    apply hR' (ringOfGraphCond_graphRing G hcard)
    have hcons : ![grE (E := G.Adj), grZ (E := G.Adj)] =
        Fin.cons grE (Fin.cons grZ (default : Fin 0 → GraphRing V G.Adj)) := by
      ext i; fin_cases i <;> rfl
    rw [hcons]
    let := G.structure
    have hdefV : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
    rw [Language.Sentence.Realize, Language.Formula.Realize, hdefV] at hreal
    exact (transGraph_realize_graphRing G hcard (graphHaltingSentence n) default default
      (fun i => Fin.elim0 i)).mpr hreal
  · intro hndom R _ _
    let := FirstOrder.Ring.compatibleRingOfRing R
    simp only [Language.Sentence.Realize, Language.Formula.Realize, ringNegSentenceOfCode,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_notF]
    intro e z hcond htr
    have hdef : (default : Empty → R) = Empty.elim := Subsingleton.elim _ _
    have hsnoc : Fin.snoc (α := fun _ => R)
        (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) e) z = ![e, z] := by
      ext i; fin_cases i <;> rfl
    rw [hdef, hsnoc] at hcond htr
    obtain ⟨V, hfin, G, _, hreal⟩ := transGraph_realize_ring e z (graphHaltingSentence n) hcond htr
    let : Fintype V := hfin
    exact hndom (graphHaltingSentence_sound G n hreal)

-- Pure `ℕ` encoding functions matching `encodeRingFormula (ringNegSentenceOfCode n)`
private def encVar (i : ℕ) : ℕ := Nat.pair 0 i + 1
private def encZero : ℕ := Nat.pair 1 0 + 1
private def encMul (a b : ℕ) : ℕ := Nat.pair 5 (Nat.pair a b) + 1
private def encEq (a b : ℕ) : ℕ := Nat.pair 0 (Nat.pair a b) + 1
private def encImp (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b) + 1
private def encAll (a : ℕ) : ℕ := Nat.pair 2 a + 1
private def encNot (a : ℕ) : ℕ := encImp a 0
private def encAnd (a b : ℕ) : ℕ := encNot (encImp a (encNot b))
private def encEx (a : ℕ) : ℕ := encNot (encAll (encNot a))
private def encNilp (t : ℕ) : ℕ := encEq (encMul (encMul t t) (encMul t t)) encZero

private def encIsVertex (m : ℕ) : ℕ :=
  encAnd (encNilp (encVar m))
    (encAnd (encEq (encMul (encVar m) (encVar m)) encZero)
      (encEx (encAnd (encNilp (encVar (m + 1)))
        (encNot (encEq (encMul (encMul (encVar m) (encVar (m + 1))) (encVar 1)) encZero)))))

private def encHasEdge (a b : ℕ) : ℕ :=
  encNot (encEq (encMul (encMul (encVar 0) (encVar a)) (encVar b)) encZero)

private def encExG (k body : ℕ) : ℕ :=
  encNot (encAll (encImp (encIsVertex (k + 2)) (encNot body)))

private def encExDomG (k body : ℕ) : ℕ :=
  encExG k (encAnd (encHasEdge 2 (k + 2)) body)

private def encHasSuccG (k x y : ℕ) : ℕ :=
  encExG k (encExG (k + 1) (encExG (k + 2)
    (encAnd (encHasEdge 5 (k + 2))
      (encAnd (encHasEdge (k + 2) (k + 3))
        (encAnd (encHasEdge 10 (k + 3))
          (encAnd (encHasEdge (x + 2) (k + 3))
            (encAnd (encHasEdge (k + 2) (k + 4))
              (encAnd (encHasEdge 11 (k + 4))
                (encHasEdge (y + 2) (k + 4))))))))))

private def encEvalTailG (n : ℕ) : ℕ :=
  let k := 12 + n + 3
  encExDomG (12 + n + 1) (encExDomG (12 + n + 2)
    (encExG k (encExG (k + 1) (encExG (k + 2) (encExG (k + 3) (encExG (k + 4)
      (encAnd (encHasEdge 9 (k + 2))
        (encAnd (encHasEdge (k + 2) (k + 3))
          (encAnd (encHasEdge 10 (k + 3))
            (encAnd (encHasEdge (12 + n + 3) (k + 3))
              (encAnd (encHasEdge (k + 2) (k + 4))
                (encAnd (encHasEdge 11 (k + 4))
                  (encAnd (encHasEdge (12 + n + 2) (k + 4))
                    (encAnd (encHasEdge (k + 2) (k + 5))
                      (encAnd (encHasEdge 12 (k + 5))
                        (encAnd (encHasEdge 3 (k + 5))
                          (encAnd (encHasEdge (k + 2) (k + 6))
                            (encAnd (encHasEdge 13 (k + 6))
                              (encHasEdge (12 + n + 4) (k + 6))))))))))))))))))))

private def encWrapStep (k acc : ℕ) : ℕ :=
  encExDomG (12 + k + 1) (encAnd (encHasSuccG (12 + k + 2) (12 + k) (12 + k + 1)) acc)

private def encWrapChain (n acc : ℕ) : ℕ :=
  (List.range n).reverse.foldl (fun a k => encWrapStep k a) acc

private def encExNG : ℕ → ℕ → ℕ → ℕ
  | 0, _, body => body
  | k + 1, base, body => encExNG k base (encExG (base + k) body)

private def encOuterWrap (cCond cAx cEq12 : ℕ) (body : ℕ) : ℕ :=
  encAll (encAll (encImp cCond
    (encNot (encExNG 12 0 (encAnd cAx (encExDomG 12 (encAnd cEq12 body)))))))

private def eq12_1_code : ℕ :=
  encodeRingFormula (transGraph eq12_1G)

private def encRingNegSentence (n : ℕ) : ℕ :=
  encOuterWrap (encodeRingFormula ringOfGraphCond) (encodeRingFormula (transGraph graphAxioms)) eq12_1_code (encWrapChain n (encEvalTailG n))

-- Structural rewrite lemmas (avoiding `Nat.pair` numeral reduction in the kernel)
private theorem enc_imp {k : ℕ} (φ ψ : Language.ring.BoundedFormula Empty k) :
    encodeRingFormula (φ.imp ψ) = encImp (encodeRingFormula φ) (encodeRingFormula ψ) := rfl

private theorem enc_all {k : ℕ} (φ : Language.ring.BoundedFormula Empty (k + 1)) :
    encodeRingFormula (BoundedFormula.all φ) = encAll (encodeRingFormula φ) := rfl

private theorem enc_notF {k : ℕ} (φ : Language.ring.BoundedFormula Empty k) :
    encodeRingFormula (notF φ) = encNot (encodeRingFormula φ) := rfl

private theorem enc_andF {k : ℕ} (φ ψ : Language.ring.BoundedFormula Empty k) :
    encodeRingFormula (andF φ ψ) = encAnd (encodeRingFormula φ) (encodeRingFormula ψ) := rfl

private theorem enc_exF {k : ℕ} (φ : Language.ring.BoundedFormula Empty (k + 1)) :
    encodeRingFormula (exF φ) = encEx (encodeRingFormula φ) := rfl

private theorem enc_isVertexR (m : ℕ) (hm : 1 ≤ m) :
    encodeRingFormula (isVertexR (n := m + 1) (rVar ⟨0, by omega⟩) (rVar ⟨1, by omega⟩) (rVar (Fin.last m))) =
      encIsVertex m := by
  simp only [isVertexR, isNilpR, encIsVertex, encNilp, enc_andF, enc_exF, enc_notF,
    liftRTerm, rVar, rMul, rZero, encodeRingFormula, encodeRingTerm, encEq, encMul, encVar, encZero,
    Term.relabel, Sum.map, Fin.val_last, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem enc_transGraph_notF {k : ℕ} (φ : Language.graph.BoundedFormula Empty k) :
    encodeRingFormula (transGraph (notF φ)) = encNot (encodeRingFormula (transGraph φ)) := rfl

private theorem enc_transGraph_andF {k : ℕ} (φ ψ : Language.graph.BoundedFormula Empty k) :
    encodeRingFormula (transGraph (andF φ ψ)) =
      encAnd (encodeRingFormula (transGraph φ)) (encodeRingFormula (transGraph ψ)) := rfl

private theorem enc_transGraph_gAdj {k : ℕ} (x y : Fin k) :
    encodeRingFormula (transGraph (gAdj (gVar x) (gVar y))) = encHasEdge (x.1 + 2) (y.1 + 2) := by
  simp only [gAdj, gVar, transGraph, transGraphTerm, hasEdgeR, enc_notF, encHasEdge,
    rVar, rMul, rZero, encodeRingFormula, encodeRingTerm, encEq, encMul, encVar, encZero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem enc_transGraph_exF {k : ℕ}
    (φ : Language.graph.BoundedFormula Empty (k + 1)) :
    encodeRingFormula (transGraph (exF φ)) = encExG k (encodeRingFormula (transGraph φ)) := by
  have hv := enc_isVertexR (k + 2) (by omega)
  simp only [exF, notF, transGraph, enc_imp, enc_all, encExG, encNot, encAll, encImp]
  exact congrArg (fun x => encImp (encAll (encImp x (encImp (encodeRingFormula (transGraph φ)) 0))) 0) hv

private theorem enc_transGraph_exDomG {k : ℕ} (hk : 12 ≤ k)
    (φ : Language.graph.BoundedFormula Empty (k + 1)) :
    encodeRingFormula (transGraph (exDomG hk φ)) =
      encExDomG k (encodeRingFormula (transGraph φ)) := by
  simp only [exDomG, enc_transGraph_exF, enc_transGraph_andF, isDomG, enc_transGraph_gAdj,
    encExDomG, Fin.val_last]

private theorem enc_transGraph_hasSuccG {k : ℕ} (hk : 12 ≤ k) (x y : Fin k) :
    encodeRingFormula (transGraph (hasSuccG hk x y)) = encHasSuccG k x.1 y.1 := by
  simp only [hasSuccG, rel2G, andListG, enc_transGraph_exF, enc_transGraph_andF,
    enc_transGraph_gAdj, encHasSuccG, Fin.val_castLE]
  rfl

private theorem enc_transGraph_evalTailG (n : ℕ) :
    encodeRingFormula (transGraph (evalTailG n)) = encEvalTailG n := by
  simp only [evalTailG, hasEvalG, rel4G, andListG, enc_transGraph_exDomG, enc_transGraph_exF,
    enc_transGraph_andF, enc_transGraph_gAdj, encEvalTailG, Fin.val_castLE]
  rfl

private theorem enc_transGraph_wrapNatChainG :
    ∀ (k : ℕ) (φ : Language.graph.BoundedFormula Empty (12 + k + 1)),
      encodeRingFormula (transGraph (wrapNatChainG k φ)) =
        encWrapChain k (encodeRingFormula (transGraph φ))
  | 0, _ => rfl
  | k + 1, φ => by
    rw [wrapNatChainG, enc_transGraph_wrapNatChainG k]
    simp only [encWrapChain, List.range_succ, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, List.foldl_cons,
      enc_transGraph_exDomG, enc_transGraph_andF, enc_transGraph_hasSuccG, encWrapStep]

private theorem enc_transGraph_exNG :
    ∀ (k base : ℕ) (φ : Language.graph.BoundedFormula Empty (base + k)),
      encodeRingFormula (transGraph (exNG k φ)) =
        encExNG k base (encodeRingFormula (transGraph φ))
  | 0, _, _ => rfl
  | k + 1, base, φ => by
    rw [exNG, enc_transGraph_exNG k base, enc_transGraph_exF]
    rfl

private theorem encodeRingFormula_ringNegSentenceOfCode (n : ℕ) :
    encodeRingFormula (ringNegSentenceOfCode n) = encRingNegSentence n := by
  unfold ringNegSentenceOfCode graphHaltingSentence encRingNegSentence encOuterWrap eq12_1_code
  rw [enc_all, enc_all, enc_imp, enc_notF, enc_transGraph_exNG 12 0, enc_transGraph_andF,
    enc_transGraph_exDomG, enc_transGraph_andF, enc_transGraph_wrapNatChainG,
    enc_transGraph_evalTailG]

-- Primrec proofs for pure `ℕ` encoders
private theorem primrec_natPair : Primrec₂ Nat.pair := Primrec.encode

private theorem primrec_encVar : Primrec encVar :=
  Primrec.succ.comp (primrec_natPair.comp (Primrec.const 0) Primrec.id)

private theorem primrec_encMul : Primrec₂ encMul :=
  Primrec.succ.comp (primrec_natPair.comp (Primrec.const 5) (primrec_natPair.comp Primrec.fst Primrec.snd))

private theorem primrec_encEq : Primrec₂ encEq :=
  Primrec.succ.comp (primrec_natPair.comp (Primrec.const 0) (primrec_natPair.comp Primrec.fst Primrec.snd))

private theorem primrec_encImp : Primrec₂ encImp :=
  Primrec.succ.comp (primrec_natPair.comp (Primrec.const 1) (primrec_natPair.comp Primrec.fst Primrec.snd))

private theorem primrec_encAll : Primrec encAll :=
  Primrec.succ.comp (primrec_natPair.comp (Primrec.const 2) Primrec.id)

private theorem primrec_encNot : Primrec encNot :=
  primrec_encImp.comp Primrec.id (Primrec.const 0)

private theorem primrec_encAnd : Primrec₂ encAnd :=
  primrec_encNot.comp (primrec_encImp.comp Primrec.fst (primrec_encNot.comp Primrec.snd))

private theorem primrec_encEx : Primrec encEx :=
  primrec_encNot.comp (primrec_encAll.comp (primrec_encNot.comp Primrec.id))

private theorem primrec_encNilp : Primrec encNilp :=
  primrec_encEq.comp
    (primrec_encMul.comp (primrec_encMul.comp Primrec.id Primrec.id)
      (primrec_encMul.comp Primrec.id Primrec.id))
    (Primrec.const encZero)

private theorem primrec_encIsVertex : Primrec encIsVertex := by
  have hm1 : Primrec (fun m : ℕ => m + 1) := Primrec.succ
  have hvm : Primrec (fun m : ℕ => encVar m) := primrec_encVar
  have hvm1 : Primrec (fun m : ℕ => encVar (m + 1)) := primrec_encVar.comp hm1
  exact primrec_encAnd.comp (primrec_encNilp.comp hvm)
    (primrec_encAnd.comp
      (primrec_encEq.comp (primrec_encMul.comp hvm hvm) (Primrec.const encZero))
      (primrec_encEx.comp (primrec_encAnd.comp (primrec_encNilp.comp hvm1)
        (primrec_encNot.comp (primrec_encEq.comp
          (primrec_encMul.comp (primrec_encMul.comp hvm hvm1) (Primrec.const (encVar 1)))
          (Primrec.const encZero))))))

private theorem primrec_encHasEdge : Primrec₂ encHasEdge :=
  primrec_encNot.comp (primrec_encEq.comp
    (primrec_encMul.comp (primrec_encMul.comp (Primrec.const (encVar 0))
      (primrec_encVar.comp Primrec.fst)) (primrec_encVar.comp Primrec.snd))
    (Primrec.const encZero))

private theorem primrec_encExG : Primrec₂ encExG :=
  primrec_encNot.comp (primrec_encAll.comp
    (primrec_encImp.comp
      (primrec_encIsVertex.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)))
      (primrec_encNot.comp Primrec.snd)))

private theorem primrec_encExDomG : Primrec₂ encExDomG :=
  primrec_encExG.comp Primrec.fst
    (primrec_encAnd.comp
      (primrec_encHasEdge.comp (Primrec.const 2)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)))
      Primrec.snd)

private theorem primrec_encHasSuccG_step :
    Primrec (fun k : ℕ => encHasSuccG (12 + k + 2) (12 + k) (12 + k + 1)) := by
  have hlin (c : ℕ) : Primrec (fun k : ℕ => 12 + k + c) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 12) Primrec.id) (Primrec.const c)
  have hk0 : Primrec (fun k : ℕ => 12 + k + 2) := hlin 2
  have hk1 : Primrec (fun k : ℕ => 12 + k + 2 + 1) := Primrec.nat_add.comp hk0 (Primrec.const 1)
  have hk2 : Primrec (fun k : ℕ => 12 + k + 2 + 2) := Primrec.nat_add.comp hk0 (Primrec.const 2)
  have hk3 : Primrec (fun k : ℕ => 12 + k + 2 + 3) := Primrec.nat_add.comp hk0 (Primrec.const 3)
  have hk4 : Primrec (fun k : ℕ => 12 + k + 2 + 4) := Primrec.nat_add.comp hk0 (Primrec.const 4)
  have hx2 : Primrec (fun k : ℕ => 12 + k + 2) := hlin 2
  have hy2 : Primrec (fun k : ℕ => 12 + k + 1 + 2) := Primrec.nat_add.comp (hlin 1) (Primrec.const 2)
  exact primrec_encExG.comp hk0
    (primrec_encExG.comp hk1
      (primrec_encExG.comp hk2
        (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 5) hk2)
          (primrec_encAnd.comp (primrec_encHasEdge.comp hk2 hk3)
            (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 10) hk3)
              (primrec_encAnd.comp (primrec_encHasEdge.comp hx2 hk3)
                (primrec_encAnd.comp (primrec_encHasEdge.comp hk2 hk4)
                  (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 11) hk4)
                    (primrec_encHasEdge.comp hy2 hk4)))))))))

private theorem primrec_encEvalTailG : Primrec encEvalTailG := by
  have hlin (c : ℕ) : Primrec (fun n : ℕ => 12 + n + c) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 12) Primrec.id) (Primrec.const c)
  have hk : Primrec (fun n : ℕ => 12 + n + 3) := hlin 3
  have hk1 : Primrec (fun n : ℕ => 12 + n + 3 + 1) := Primrec.nat_add.comp hk (Primrec.const 1)
  have hk2 : Primrec (fun n : ℕ => 12 + n + 3 + 2) := Primrec.nat_add.comp hk (Primrec.const 2)
  have hk3 : Primrec (fun n : ℕ => 12 + n + 3 + 3) := Primrec.nat_add.comp hk (Primrec.const 3)
  have hk4 : Primrec (fun n : ℕ => 12 + n + 3 + 4) := Primrec.nat_add.comp hk (Primrec.const 4)
  have hk5 : Primrec (fun n : ℕ => 12 + n + 3 + 5) := Primrec.nat_add.comp hk (Primrec.const 5)
  have hk6 : Primrec (fun n : ℕ => 12 + n + 3 + 6) := Primrec.nat_add.comp hk (Primrec.const 6)
  exact primrec_encExDomG.comp (hlin 1)
    (primrec_encExDomG.comp (hlin 2)
      (primrec_encExG.comp hk
        (primrec_encExG.comp hk1
          (primrec_encExG.comp hk2
            (primrec_encExG.comp hk3
              (primrec_encExG.comp hk4
                (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 9) hk2)
                  (primrec_encAnd.comp (primrec_encHasEdge.comp hk2 hk3)
                    (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 10) hk3)
                      (primrec_encAnd.comp (primrec_encHasEdge.comp (hlin 3) hk3)
                        (primrec_encAnd.comp (primrec_encHasEdge.comp hk2 hk4)
                          (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 11) hk4)
                            (primrec_encAnd.comp (primrec_encHasEdge.comp (hlin 2) hk4)
                              (primrec_encAnd.comp (primrec_encHasEdge.comp hk2 hk5)
                                (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 12) hk5)
                                  (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 3) hk5)
                                    (primrec_encAnd.comp (primrec_encHasEdge.comp hk2 hk6)
                                      (primrec_encAnd.comp (primrec_encHasEdge.comp (Primrec.const 13) hk6)
                                        (primrec_encHasEdge.comp (hlin 4) hk6)))))))))))))))))))

private theorem primrec_encExNG : ∀ (k base : ℕ), Primrec (encExNG k base)
  | 0, _ => Primrec.id
  | k + 1, base =>
    (primrec_encExNG k base).comp (primrec_encExG.comp (Primrec.const (base + k)) Primrec.id)

private theorem primrec_encOuterWrap (cCond cAx cEq12 : ℕ) :
    Primrec (encOuterWrap cCond cAx cEq12) :=
  primrec_encAll.comp (primrec_encAll.comp
    (primrec_encImp.comp (Primrec.const cCond)
      (primrec_encNot.comp ((primrec_encExNG 12 0).comp
        (primrec_encAnd.comp (Primrec.const cAx)
          (primrec_encExDomG.comp (Primrec.const 12)
            (primrec_encAnd.comp (Primrec.const cEq12) Primrec.id)))))))

private theorem primrec_encWrapStep : Primrec₂ (fun (a : ℕ) (k : ℕ) => encWrapStep k a) :=
  primrec_encExDomG.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 12) Primrec.snd) (Primrec.const 1))
    (primrec_encAnd.comp (primrec_encHasSuccG_step.comp Primrec.snd) Primrec.fst)

private theorem primrec_encRingNegSentence : Primrec encRingNegSentence := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => encWrapStep p.2 p.1) :=
    primrec_encWrapStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec (fun n : ℕ => encWrapChain n (encEvalTailG n)) :=
    Primrec.list_foldl (f := fun n => (List.range n).reverse) (g := encEvalTailG)
      (h := fun _ p => encWrapStep p.2 p.1)
      (Primrec.list_reverse.comp Primrec.list_range) primrec_encEvalTailG hstep
  exact (primrec_encOuterWrap (encodeRingFormula ringOfGraphCond)
    (encodeRingFormula (transGraph graphAxioms)) eq12_1_code).comp hfold

private theorem main_proof :
    ¬ ComputablePred (fun n : ℕ => ∃ φ ∈ finCommRingTheory, encodeRingFormula φ = n) := by
  intro hcomp
  have hf_prim : Primrec (fun n : ℕ => encodeRingFormula (ringNegSentenceOfCode n)) := by
    convert primrec_encRingNegSentence using 1
    funext n
    exact encodeRingFormula_ringNegSentenceOfCode n
  rcases hcomp with ⟨instP, hP⟩
  have h1 : ComputablePred (fun n : ℕ =>
      ∃ φ ∈ finCommRingTheory, encodeRingFormula φ = encodeRingFormula (ringNegSentenceOfCode n)) :=
    ⟨fun n => instP (encodeRingFormula (ringNegSentenceOfCode n)), hP.comp hf_prim.to_comp⟩
  have h2 : ComputablePred (fun n : ℕ => ¬ ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom) := by
    convert h1 using 1
    funext n
    apply propext
    rw [← ringNegSentenceOfCode_mem_iff]
    constructor
    · intro h; exact ⟨ringNegSentenceOfCode n, h, rfl⟩
    · rintro ⟨φ, hφ, heq⟩
      rw [← encodeRingFormula_injective heq]
      exact hφ
  rcases h2 with ⟨inst2, h2c⟩
  have h3 : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    have hcomp' : ComputablePred (fun c : Nat.Partrec.Code =>
        ¬ ((Nat.Partrec.Code.ofNatCode (Encodable.encode c)).eval 0).Dom) :=
      ⟨fun c => inst2 (Encodable.encode c), h2c.comp (Primrec.encode (α := Nat.Partrec.Code)).to_comp⟩
    convert hcomp' using 1
    funext c
    simp only [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]
  have h4 : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    convert h3.not using 1
    funext c; exact propext not_not.symm
  exact ComputablePred.halting_problem 0 h4

end OMA.S_mo_292235.Proof

theorem OMA.solution : type_of% @OMA.S_mo_292235.main :=
  OMA.S_mo_292235.Proof.main_proof
