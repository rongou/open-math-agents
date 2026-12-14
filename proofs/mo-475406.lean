import OMAStatements.S_mo_475406
import Mathlib

/-!
# MathOverflow 475406: no 5-connected planar graph is perfect

Proof outline. Suppose `G` is 5-connected, planar (a genus-0 rotation system `σ`) and has no odd
hole (an induced odd cycle of length at least 5; an odd hole is never perfect). Work with the map
`(σ, reverse)` on the darts; faces are the cycles of `φ = σ * reverse`.
* Removing darts keeps a spherical map spherical; the combinatorial Jordan facts
  (`twice_contra`, `chord_contra`) follow by counting `V - E + F`.
* Faces, and the new face `C(X)` left after deleting `X = {v}` or `X = {u, v}` (an edge), are
  induced cycles, since `G - X - Y` is connected for `|Y| ≤ 2` (`face_hole`).
* Hence odd faces are triangles, the faces at each vertex have even total length (Lemma 2,
  `sum_even`), and the faces on the two sides of an edge are both triangles or both not
  (Lemma 3, `tri_symm`).
* So either every face is a triangle (then all degrees are even, so at least 6, against
  `E = 3V - 6`), or none is (then `E ≤ 2V - 4`, against minimum degree 5).
-/


/-! P1 (core): multiplying a permutation by a transposition merges or splits cycles.

`numOrbits π` counts the cycles of `π` on a finite type, fixed points included.
* If `a` and `b` lie in different cycles of `π`, then `swap a b * π` has one cycle fewer.
* If they lie in the same cycle (and `a ≠ b`), it has one cycle more.
-/

namespace OMA.M475406

/-! ## Combinatorial planarity (rotation systems), used by the core argument -/

section OldDefs
variable {n : ℕ}

/-- A rotation system: a permutation of the darts that fixes tails and acts transitively on the
darts leaving each vertex. -/
def IsRotation (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart) : Prop :=
  (∀ d, (σ d).fst = d.fst) ∧ ∀ d d' : G.Dart, d.fst = d'.fst → ∃ k : ℕ, (σ ^ k) d = d'

/-- The face permutation of a rotation system: reverse the dart, then rotate. -/
def facePerm (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (Equiv.mk SimpleGraph.Dart.symm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_symm
    SimpleGraph.Dart.symm_symm).trans σ

/-- The number of faces: the number of orbits of the face permutation. -/
noncomputable def numFaces (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ)))

/-- Combinatorial planarity: a rotation system of genus 0. -/
def CombPlanar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
    (n : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) = 2

/-- 5-connectivity (set form). -/
def IsFiveConnected (G : SimpleGraph (Fin n)) : Prop :=
  5 < n ∧ ∀ S : Set (Fin n), S.ncard < 5 → (G.induce Sᶜ).Connected

end OldDefs

open Equiv Equiv.Perm Function


variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of cycles of `π`, fixed points included. -/
noncomputable def numOrbits (π : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid π))

/-- If every step of `f` stays in a `g`-cycle, then `f`-cycles are inside `g`-cycles. -/
lemma sameCycle_of_step {f g : Perm α} (h : ∀ z, SameCycle g z (f z)) {x y : α}
    (hxy : SameCycle f x y) : SameCycle g x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih (by exact ⟨n, by simp⟩)).trans (h _)

/-- A forward-invariant set contains the whole cycle of each of its points. -/
lemma mem_of_sameCycle {f : Perm α} {A : Set α} (hA : ∀ z ∈ A, f z ∈ A) {x y : α}
    (hx : x ∈ A) (hxy : SameCycle f x y) : y ∈ A := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hA _ (ih (by exact ⟨n, by simp⟩))

lemma minimalPeriod_pos' (π : Perm α) (x : α) : 0 < minimalPeriod π x := by
  apply IsPeriodicPt.minimalPeriod_pos (orderOf_pos π)
  show (⇑π)^[orderOf π] x = x
  rw [← coe_pow, pow_orderOf_eq_one]; rfl

/-- Merge step: if `a`, `b` are in different cycles, the cycle of `a` under `swap a b * π`
reaches `b`. -/
lemma sameCycle_swap_mul_of_not (π : Perm α) {a b : α} (h : ¬ SameCycle π a b) :
    SameCycle (swap a b * π) a b := by
  set p := minimalPeriod π a with hp
  have hp0 : 0 < p := minimalPeriod_pos' π a
  have key : ∀ j < p, ((swap a b * π) ^ j) a = (π ^ j) a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply, ← Perm.mul_apply π,
        ← pow_succ']
      apply swap_apply_of_ne_of_ne
      · intro he
        have : IsPeriodicPt π (j + 1) a := by
          show (⇑π)^[j + 1] a = a; rw [← coe_pow]; exact he
        exact absurd (this.minimalPeriod_le (by omega)) (by omega)
      · intro he; exact h ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩
  refine ⟨(p : ℤ), ?_⟩
  rw [zpow_natCast]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [hq, pow_succ', Perm.mul_apply, key q (by omega), Perm.mul_apply, ← Perm.mul_apply π,
    ← pow_succ', ← hq]
  have : (π ^ p) a = a := by
    have := isPeriodicPt_minimalPeriod π a
    rw [← hp] at this
    show (π ^ p) a = a
    rw [coe_pow]; exact this
  rw [this, swap_apply_left]

/-- Merge, characterization of the new cycles. -/
lemma sameCycle_swap_mul_iff_of_not (π : Perm α) {a b : α} (h : ¬ SameCycle π a b) (x y : α) :
    SameCycle (swap a b * π) x y ↔ SameCycle π x y ∨
      ((SameCycle π a x ∨ SameCycle π b x) ∧ (SameCycle π a y ∨ SameCycle π b y)) := by
  set π' := swap a b * π
  have hab : SameCycle π' a b := sameCycle_swap_mul_of_not π h
  have hba : SameCycle π' b a := by
    have := sameCycle_swap_mul_of_not π (a := b) (b := a) (fun h' => h h'.symm)
    rwa [swap_comm] at this
  constructor
  · intro hxy
    -- the relation on the right is invariant under π'-steps
    let R : α → α → Prop := fun x y => SameCycle π x y ∨
      ((SameCycle π a x ∨ SameCycle π b x) ∧ (SameCycle π a y ∨ SameCycle π b y))
    have hstep : ∀ z, R x z → R x (π' z) := by
      intro z hz
      have hz' : π' z = π z ∨ (π z = a ∧ π' z = b) ∨ (π z = b ∧ π' z = a) := by
        show swap a b (π z) = π z ∨ (π z = a ∧ swap a b (π z) = b) ∨
          (π z = b ∧ swap a b (π z) = a)
        by_cases h1 : π z = a
        · right; left; exact ⟨h1, by rw [h1, swap_apply_left]⟩
        by_cases h2 : π z = b
        · right; right; exact ⟨h2, by rw [h2, swap_apply_right]⟩
        left; exact swap_apply_of_ne_of_ne h1 h2
      rcases hz' with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e]
        rcases hz with hz | ⟨hx, hz⟩
        · left; exact hz.trans (sameCycle_apply_right.mpr SameCycle.rfl)
        · right; refine ⟨hx, ?_⟩
          rcases hz with hz | hz
          · left; exact hz.trans (sameCycle_apply_right.mpr SameCycle.rfl)
          · right; exact hz.trans (sameCycle_apply_right.mpr SameCycle.rfl)
      · rw [e2]
        have hza : SameCycle π a z := by
          rw [← e1]; exact (sameCycle_apply_left.mpr SameCycle.rfl)
        rcases hz with hz | ⟨hx, _⟩
        · right; exact ⟨Or.inl (hza.trans hz.symm), Or.inr SameCycle.rfl⟩
        · right; exact ⟨hx, Or.inr SameCycle.rfl⟩
      · rw [e2]
        have hzb : SameCycle π b z := by
          rw [← e1]; exact (sameCycle_apply_left.mpr SameCycle.rfl)
        rcases hz with hz | ⟨hx, _⟩
        · right; exact ⟨Or.inr (hzb.trans hz.symm), Or.inl SameCycle.rfl⟩
        · right; exact ⟨hx, Or.inl SameCycle.rfl⟩
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    induction n with
    | zero => left; simp only [pow_zero, Perm.one_apply]; exact SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hstep _ (ih (by exact ⟨n, by simp⟩))
  · rintro (hxy | ⟨hx, hy⟩)
    · apply sameCycle_of_step _ hxy
      intro z
      by_cases h1 : π z = a
      · have hza : SameCycle π' z b := by
          refine ⟨1, ?_⟩; simp [π', h1]
        rw [h1]; exact hza.trans hba
      by_cases h2 : π z = b
      · have hzb : SameCycle π' z a := by
          refine ⟨1, ?_⟩; simp [π', h2]
        rw [h2]; exact hzb.trans hab
      refine ⟨1, ?_⟩; simp [π', swap_apply_of_ne_of_ne h1 h2]
    · have step : ∀ z, SameCycle π' z (π z) := by
        intro z
        by_cases h1 : π z = a
        · have : SameCycle π' z b := ⟨1, by simp [π', h1]⟩
          rw [h1]; exact this.trans hba
        by_cases h2 : π z = b
        · have : SameCycle π' z a := ⟨1, by simp [π', h2]⟩
          rw [h2]; exact this.trans hab
        exact ⟨1, by simp [π', swap_apply_of_ne_of_ne h1 h2]⟩
      have hx' : SameCycle π' a x ∨ SameCycle π' b x :=
        hx.imp (sameCycle_of_step step) (sameCycle_of_step step)
      have hy' : SameCycle π' a y ∨ SameCycle π' b y :=
        hy.imp (sameCycle_of_step step) (sameCycle_of_step step)
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact hx'.symm.trans hy'
      · exact hx'.symm.trans (hab.trans hy')
      · exact hx'.symm.trans (hba.trans hy')
      · exact hx'.symm.trans hy'

/-- Split step: if `a ≠ b` are in the same cycle, `swap a b * π` separates them. -/
lemma not_sameCycle_swap_mul_of (π : Perm α) {a b : α} (hab : a ≠ b) (h : SameCycle π a b) :
    ¬ SameCycle (swap a b * π) a b := by
  classical
  have hex : ∃ m, 0 < m ∧ (π ^ m) a = b := by
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    refine ⟨i, Nat.pos_of_ne_zero ?_, hi⟩
    rintro rfl; exact hab (by simpa using hi)
  set m := Nat.find hex with hm
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hmb : (π ^ m) a = b := (Nat.find_spec hex).2
  have hmin : ∀ k, 0 < k → k < m → (π ^ k) a ≠ b := fun k hk hkm hkb =>
    Nat.find_min hex hkm ⟨hk, hkb⟩
  let A : Set α := {z | ∃ j < m, (π ^ j) a = z}
  have hA : ∀ z ∈ A, (swap a b * π) z ∈ A := by
    rintro z ⟨j, hj, rfl⟩
    rw [Perm.mul_apply, ← Perm.mul_apply π, ← pow_succ']
    by_cases h1 : (π ^ (j + 1)) a = a
    · exfalso
      rcases Nat.lt_or_ge (j + 1) m with hlt | hge
      · apply hmin (m - (j + 1)) (by omega) (by omega)
        rw [← hmb]
        conv_rhs => rw [show m = (m - (j + 1)) + (j + 1) by omega, pow_add, Perm.mul_apply, h1]
      · have : j + 1 = m := by omega
        rw [this, hmb] at h1; exact hab h1.symm
    by_cases h2 : (π ^ (j + 1)) a = b
    · rw [h2, swap_apply_right]; exact ⟨0, hm0, by simp⟩
    · rw [swap_apply_of_ne_of_ne h1 h2]
      refine ⟨j + 1, ?_, rfl⟩
      rcases Nat.lt_or_ge (j + 1) m with hlt | hge
      · exact hlt
      · exfalso; apply h2; rw [show j + 1 = m by omega, hmb]
  intro hs
  obtain ⟨j, hj, hjb⟩ := mem_of_sameCycle hA ⟨0, hm0, by simp⟩ hs
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hab (by simpa using hjb)
  · exact hmin j hj0 hj hjb

/-- Merge: different cycles become one. -/
theorem numOrbits_swap_mul_of_not_sameCycle (π : Perm α) {a b : α} (h : ¬ SameCycle π a b) :
    numOrbits (swap a b * π) + 1 = numOrbits π := by
  classical
  set π' := swap a b * π
  have hiff := sameCycle_swap_mul_iff_of_not π h
  let f : Quotient (SameCycle.setoid π) → Quotient (SameCycle.setoid π') :=
    Quotient.map id (fun x y hxy => (hiff x y).mpr (Or.inl hxy))
  let qb := Quotient.mk (SameCycle.setoid π) b
  let g : {q // q ≠ qb} → Quotient (SameCycle.setoid π') := fun q => f q.1
  have hg : Bijective g := by
    constructor
    · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q2
      have heq' : Quotient.mk (SameCycle.setoid π') x = Quotient.mk _ y := heq
      have hs : SameCycle π' x y := Quotient.exact heq'
      have hxb : ¬ SameCycle π x b := fun hx => hq1 (Quotient.sound hx)
      have hyb : ¬ SameCycle π y b := fun hy => hq2 (Quotient.sound hy)
      apply Subtype.ext
      apply Quotient.sound
      show SameCycle π x y
      rcases (hiff x y).mp hs with hxy | ⟨hx, hy⟩
      · exact hxy
      · rcases hx with hx | hx
        · rcases hy with hy | hy
          · exact hx.symm.trans hy
          · exact absurd hy.symm hyb
        · exact absurd hx.symm hxb
    · intro q'
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q'
      by_cases hy : SameCycle π y b
      · refine ⟨⟨Quotient.mk _ a, fun e => h (Quotient.exact e)⟩, ?_⟩
        show Quotient.mk (SameCycle.setoid π') a = Quotient.mk _ y
        exact Quotient.sound ((hiff a y).mpr (Or.inr ⟨Or.inl SameCycle.rfl, Or.inr hy.symm⟩))
      · exact ⟨⟨Quotient.mk _ y, fun e => hy (Quotient.exact e)⟩, rfl⟩
  have e1 : numOrbits π' = Nat.card {q // q ≠ qb} :=
    (Nat.card_congr (Equiv.ofBijective g hg)).symm
  have e2 : Nat.card {q // q ≠ qb} + 1 = numOrbits π := by
    rw [← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe qb)
  rw [e1, e2]

/-- Split: one cycle becomes two. -/
theorem numOrbits_swap_mul_of_sameCycle (π : Perm α) {a b : α} (hab : a ≠ b)
    (h : SameCycle π a b) : numOrbits (swap a b * π) = numOrbits π + 1 := by
  have := numOrbits_swap_mul_of_not_sameCycle (swap a b * π) (not_sameCycle_swap_mul_of π hab h)
  rw [swap_mul_self_mul] at this
  omega

/-! ## Counting classes when two classes are joined -/

/-- If `t` is obtained from `s` by joining the classes of `a` and `b` (which differ in `s`),
then `t` has one class fewer. -/
lemma card_quotient_join {β : Type*} [Finite β] (s t : Setoid β) {a b : β}
    (hst : ∀ x y, s x y → t x y) (htab : t a b) (hsab : ¬ s a b)
    (ht : ∀ x y, t x y → s x y ∨ ((s a x ∨ s b x) ∧ (s a y ∨ s b y))) :
    Nat.card (Quotient t) + 1 = Nat.card (Quotient s) := by
  classical
  let f : Quotient s → Quotient t := Quotient.map id hst
  let qb := Quotient.mk s b
  let g : {q // q ≠ qb} → Quotient t := fun q => f q.1
  have hg : Bijective g := by
    constructor
    · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q2
      have heq' : Quotient.mk t x = Quotient.mk t y := heq
      have hs : t x y := Quotient.exact heq'
      have hxb : ¬ s x b := fun hx => hq1 (Quotient.sound hx)
      have hyb : ¬ s y b := fun hy => hq2 (Quotient.sound hy)
      apply Subtype.ext
      apply Quotient.sound
      show s x y
      rcases ht x y hs with hxy | ⟨hx, hy⟩
      · exact hxy
      · rcases hx with hx | hx
        · rcases hy with hy | hy
          · exact s.iseqv.trans (s.iseqv.symm hx) hy
          · exact absurd (s.iseqv.symm hy) hyb
        · exact absurd (s.iseqv.symm hx) hxb
    · intro q'
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q'
      by_cases hy : s y b
      · refine ⟨⟨Quotient.mk s a, fun e => hsab (Quotient.exact e)⟩, ?_⟩
        show Quotient.mk t a = Quotient.mk t y
        exact Quotient.sound (t.iseqv.trans htab (hst _ _ (s.iseqv.symm hy)))
      · exact ⟨⟨Quotient.mk s y, fun e => hy (Quotient.exact e)⟩, rfl⟩
  have e1 : Nat.card (Quotient t) = Nat.card {q // q ≠ qb} :=
    (Nat.card_congr (Equiv.ofBijective g hg)).symm
  have e2 : Nat.card {q // q ≠ qb} + 1 = Nat.card (Quotient s) := by
    rw [← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe qb)
  rw [e1, e2]

/-- A setoid that contains every step of `f` contains its cycles. -/
lemma setoid_of_sameCycle {β : Type*} [Finite β] (r : Setoid β) {f : Perm β}
    (h : ∀ z, r z (f z)) {x y : β} (hxy : SameCycle f x y) : r x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => exact r.iseqv.refl x
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact r.iseqv.trans (ih ⟨n, by simp⟩) (h _)

/-- The equivalence closure lies below any setoid containing the relation. -/
lemma eqvGen_le_setoid {β : Type*} {r : β → β → Prop} (s : Setoid β)
    (h : ∀ x y, r x y → s x y) {x y : β} (hxy : Relation.EqvGen r x y) : s x y := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl x => exact s.iseqv.refl x
  | symm x y _ ih => exact s.iseqv.symm ih
  | trans x y z _ _ ih1 ih2 => exact s.iseqv.trans ih1 ih2

/-! ## P2: combinatorial maps and the Euler inequality

A map on a finite set of darts `D` is a pair of permutations: `σ` (rotation at vertices) and an
involution `τ` (reversal of darts) without fixed points. Vertices are cycles of `σ`, edges are
cycles of `τ`, faces are cycles of `σ * τ`. Components are classes of the equivalence generated by
the two permutations. A dart `d` with `σ d = d` is a vertex of degree one; an edge both of whose
darts are fixed by `σ` is a component on its own (`V - E + F = 2 - 1 + 1 = 2`). -/

section Maps

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- One step of the connectivity relation of a map. -/
def Step (σ τ : Perm D) (x y : D) : Prop := y = σ x ∨ y = τ x

/-- Components of a map. -/
def compSetoid (σ τ : Perm D) : Setoid D := Relation.EqvGen.setoid (Step σ τ)

noncomputable def numComp (σ τ : Perm D) : ℕ := Nat.card (Quotient (compSetoid σ τ))

/-- `V - E + F`. -/
noncomputable def eulerChar (σ τ : Perm D) : ℤ :=
  (numOrbits σ : ℤ) - numOrbits τ + numOrbits (σ * τ)

lemma comp_step_left (σ τ : Perm D) (x : D) : compSetoid σ τ x (σ x) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

lemma comp_step_right (σ τ : Perm D) (x : D) : compSetoid σ τ x (τ x) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

lemma comp_of_sameCycle_face (σ τ : Perm D) {x y : D} (h : SameCycle (σ * τ) x y) :
    compSetoid σ τ x y :=
  setoid_of_sameCycle _ (fun z => (compSetoid σ τ).iseqv.trans (comp_step_right σ τ z)
    (comp_step_left σ τ (τ z))) h

/-- Components after removing the dart `d` from its vertex: `σ₁ = swap d (σ d) * σ`. -/
lemma comp_removal (σ τ : Perm D) (d : D) :
    let σ₁ := swap d (σ d) * σ
    (∀ x y, compSetoid σ₁ τ x y → compSetoid σ τ x y) ∧
    (∀ x y, compSetoid σ τ x y → compSetoid σ₁ τ x y ∨
      ((compSetoid σ₁ τ d x ∨ compSetoid σ₁ τ (σ d) x) ∧
       (compSetoid σ₁ τ d y ∨ compSetoid σ₁ τ (σ d) y))) := by
  intro σ₁
  set s := compSetoid σ₁ τ
  set t := compSetoid σ τ
  constructor
  · intro x y hxy
    apply eqvGen_le_setoid t _ hxy
    rintro x y (rfl | rfl)
    · show t x (swap d (σ d) (σ x))
      by_cases h1 : σ x = d
      · rw [h1, swap_apply_left]
        exact t.iseqv.trans (h1 ▸ comp_step_left σ τ x) (comp_step_left σ τ d)
      by_cases h2 : σ x = σ d
      · rw [h2, swap_apply_right, σ.injective h2]
      rw [swap_apply_of_ne_of_ne h1 h2]; exact comp_step_left σ τ x
    · exact comp_step_right σ τ x
  · let U : D → Prop := fun z => s d z ∨ s (σ d) z
    have hU : ∀ x y, s x y → U y → U x := by
      rintro x y hxy (h | h)
      · exact Or.inl (s.iseqv.trans h (s.iseqv.symm hxy))
      · exact Or.inr (s.iseqv.trans h (s.iseqv.symm hxy))
    let R : Setoid D :=
      { r := fun x y => s x y ∨ (U x ∧ U y)
        iseqv := by
          refine ⟨fun x => Or.inl (s.iseqv.refl x), ?_, ?_⟩
          · rintro x y (h | ⟨h1, h2⟩)
            · exact Or.inl (s.iseqv.symm h)
            · exact Or.inr ⟨h2, h1⟩
          · rintro x y z (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
            · exact Or.inl (s.iseqv.trans h h')
            · exact Or.inr ⟨hU x y h h1', h2'⟩
            · exact Or.inr ⟨h1, hU z y (s.iseqv.symm h') h2⟩
            · exact Or.inr ⟨h1, h2'⟩ }
    intro x y hxy
    have := eqvGen_le_setoid R ?_ hxy
    · exact this
    rintro x y (rfl | rfl)
    · by_cases h1 : σ x = d
      · right
        constructor
        · right
          have : σ₁ x = σ d := by
            show swap d (σ d) (σ x) = σ d; rw [h1, swap_apply_left]
          exact s.iseqv.symm (this ▸ comp_step_left σ₁ τ x)
        · left; rw [h1]
      by_cases h0 : x = d
      · subst h0; right
        exact ⟨Or.inl (s.iseqv.refl _), Or.inr (s.iseqv.refl _)⟩
      have h2 : σ x ≠ σ d := fun e => h0 (σ.injective e)
      left
      have : σ₁ x = σ x := by
        show swap d (σ d) (σ x) = σ x; exact swap_apply_of_ne_of_ne h1 h2
      exact this ▸ comp_step_left σ₁ τ x
    · left; exact comp_step_right σ₁ τ x

lemma numComp_removal (σ τ : Perm D) (d : D) :
    let σ₁ := swap d (σ d) * σ
    (compSetoid σ₁ τ d (σ d) → numComp σ₁ τ = numComp σ τ) ∧
    (¬ compSetoid σ₁ τ d (σ d) → numComp σ τ + 1 = numComp σ₁ τ) := by
  intro σ₁
  obtain ⟨h1, h2⟩ := comp_removal σ τ d
  set s := compSetoid σ₁ τ
  set t := compSetoid σ τ
  constructor
  · intro hd
    apply Nat.card_congr
    refine Quotient.congr (Equiv.refl _) (fun x y => ⟨fun h => h1 x y h, fun h => ?_⟩)
    rcases h2 x y h with h | ⟨hx, hy⟩
    · exact h
    · have hx' : s d x := hx.elim id (fun h => s.iseqv.trans hd h)
      have hy' : s d y := hy.elim id (fun h => s.iseqv.trans hd h)
      exact s.iseqv.trans (s.iseqv.symm hx') hy'
  · intro hd
    exact card_quotient_join s t h1 (comp_step_left σ τ d) hd h2


/-! ### The base case: no rotation -/

lemma sameCycle_involutive_iff {τ : Perm D} (hτ : ∀ x, τ (τ x) = x) {x y : D} :
    SameCycle τ x y ↔ y = x ∨ y = τ x := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih ⟨n, by simp⟩ with h | h
      · right; rw [h]
      · left; rw [h, hτ]
  · rintro (rfl | rfl)
    · exact SameCycle.rfl
    · exact ⟨1, by simp⟩

lemma numOrbits_one : numOrbits (1 : Perm D) = Fintype.card D := by
  unfold numOrbits
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective (Quotient.mk (SameCycle.setoid (1 : Perm D)))
    ⟨fun x y h => sameCycle_one.mp (Quotient.exact h), Quotient.mk_surjective⟩).symm

lemma numComp_one (τ : Perm D) : numComp 1 τ = numOrbits τ := by
  unfold numComp numOrbits
  apply Nat.card_congr
  refine Quotient.congr (Equiv.refl _) (fun x y => ⟨fun h => ?_, fun h => ?_⟩)
  · refine eqvGen_le_setoid (SameCycle.setoid τ) ?_ h
    rintro x y (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · exact setoid_of_sameCycle (compSetoid 1 τ) (comp_step_right 1 τ) h

lemma two_mul_numOrbits (τ : Perm D) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) :
    2 * numOrbits τ = Fintype.card D := by
  classical
  have hout : ∀ x : D, (Quotient.mk (SameCycle.setoid τ) x).out = x ∨
      (Quotient.mk (SameCycle.setoid τ) x).out = τ x := by
    intro x
    have : SameCycle τ x (Quotient.mk (SameCycle.setoid τ) x).out :=
      (SameCycle.setoid τ).iseqv.symm (Quotient.exact (Quotient.out_eq _))
    exact (sameCycle_involutive_iff hτ).mp this
  let e : D ≃ Quotient (SameCycle.setoid τ) × Bool :=
    { toFun := fun x => (Quotient.mk _ x, decide (x = (Quotient.mk (SameCycle.setoid τ) x).out))
      invFun := fun p => if p.2 then p.1.out else τ p.1.out
      left_inv := by
        intro x
        dsimp only
        by_cases h : x = (Quotient.mk (SameCycle.setoid τ) x).out
        · rw [if_pos (decide_eq_true h)]; exact h.symm
        · rw [if_neg (by simpa using h)]
          rcases hout x with h' | h'
          · exact absurd h'.symm h
          · rw [h', hτ]
      right_inv := by
        rintro ⟨q, b⟩
        cases b
        · have hq : Quotient.mk (SameCycle.setoid τ) (τ q.out) = q :=
            (Quotient.sound (show SameCycle τ (τ q.out) q.out from ⟨1, by simp [hτ]⟩)).trans
              (Quotient.out_eq q)
          simp [hq, hf]
        · simp [Quotient.out_eq] }
  unfold numOrbits
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]
  ring

/-! ### Euler's inequality -/

/-- Euler's inequality for maps: `V - E + F ≤ 2 · (number of components)`. -/
theorem euler_le (τ : Perm D) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) (σ : Perm D) :
    eulerChar σ τ ≤ 2 * numComp σ τ := by
  induction hn : σ.support.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  by_cases hσ : σ = 1
  · subst hσ
    have h1 := numOrbits_one (D := D)
    have h2 := numComp_one τ
    have h3 := two_mul_numOrbits τ hτ hf
    unfold eulerChar; rw [one_mul, h1, h2]; omega
  · obtain ⟨d, hd⟩ : ∃ d, σ d ≠ d := by
      by_contra h; push Not at h; exact hσ (Equiv.Perm.ext (fun x => by simpa using h x))
    obtain ⟨hc1, hc2⟩ := numComp_removal σ τ d
    have hlt : (swap d (σ d) * σ).support.card < n := hn ▸ card_support_swap_mul hd
    have IH := ih _ hlt (swap d (σ d) * σ) rfl
    have hV : numOrbits (swap d (σ d) * σ) = numOrbits σ + 1 :=
      numOrbits_swap_mul_of_sameCycle σ (fun h => hd h.symm) ⟨1, by simp⟩
    have hF : swap d (σ d) * σ * τ = swap d (σ d) * (σ * τ) := by rw [mul_assoc]
    unfold eulerChar at IH ⊢
    rw [hF, hV] at IH
    by_cases hface : SameCycle (σ * τ) d (σ d)
    · have hF1 := numOrbits_swap_mul_of_sameCycle (σ * τ) (fun h => hd h.symm) hface
      have hc : numComp (swap d (σ d) * σ) τ ≤ numComp σ τ + 1 := by
        by_cases hs : compSetoid (swap d (σ d) * σ) τ d (σ d)
        · rw [hc1 hs]; omega
        · rw [← hc2 hs]
      rw [hF1] at IH; push_cast at IH; omega
    · have hF1 := numOrbits_swap_mul_of_not_sameCycle (σ * τ) hface
      have hs : compSetoid (swap d (σ d) * σ) τ d (σ d) := by
        by_contra hs
        have hns : ¬ SameCycle (swap d (σ d) * (σ * τ)) d (σ d) := fun h =>
          hs (comp_of_sameCycle_face _ τ (hF ▸ h))
        have := numOrbits_swap_mul_of_not_sameCycle _ hns
        rw [swap_mul_self_mul] at this
        omega
      rw [hc1 hs] at IH; push_cast at IH; omega


/-! ### Removing a dart from a map of genus 0 -/

/-- In a map whose components are all spheres (`V - E + F = 2c`), removing a dart `d` from its
vertex keeps all components spheres, and it splits a face exactly when it disconnects. -/
theorem removal_sphere (τ : Perm D) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) (σ : Perm D)
    {d : D} (hd : σ d ≠ d) (h0 : eulerChar σ τ = 2 * numComp σ τ) :
    eulerChar (swap d (σ d) * σ) τ = 2 * numComp (swap d (σ d) * σ) τ ∧
    (SameCycle (σ * τ) d (σ d) ↔ ¬ compSetoid (swap d (σ d) * σ) τ d (σ d)) := by
  obtain ⟨hc1, hc2⟩ := numComp_removal σ τ d
  have IH := euler_le τ hτ hf (swap d (σ d) * σ)
  have hV : numOrbits (swap d (σ d) * σ) = numOrbits σ + 1 :=
    numOrbits_swap_mul_of_sameCycle σ (fun h => hd h.symm) ⟨1, by simp⟩
  have hF : swap d (σ d) * σ * τ = swap d (σ d) * (σ * τ) := by rw [mul_assoc]
  unfold eulerChar at IH h0 ⊢
  rw [hF, hV] at IH ⊢
  by_cases hface : SameCycle (σ * τ) d (σ d)
  · have hF1 := numOrbits_swap_mul_of_sameCycle (σ * τ) (fun h => hd h.symm) hface
    by_cases hs : compSetoid (swap d (σ d) * σ) τ d (σ d)
    · rw [hc1 hs, hF1] at IH; push_cast at IH; omega
    · have := hc2 hs
      rw [hF1, ← this]; rw [hF1, ← this] at IH; push_cast at IH ⊢
      exact ⟨by omega, iff_of_true hface hs⟩
  · have hF1 := numOrbits_swap_mul_of_not_sameCycle (σ * τ) hface
    have hs : compSetoid (swap d (σ d) * σ) τ d (σ d) := by
      by_contra hs
      have hns : ¬ SameCycle (swap d (σ d) * (σ * τ)) d (σ d) := fun h =>
        hs (comp_of_sameCycle_face _ τ (hF ▸ h))
      have := numOrbits_swap_mul_of_not_sameCycle _ hns
      rw [swap_mul_self_mul] at this
      omega
    rw [hc1 hs]; push_cast
    exact ⟨by omega, iff_of_false hface (not_not.mpr hs)⟩


/-! ### Freezing a set of darts, and comparing components -/

/-- Freeze the darts satisfying `P` (a `σ`-invariant set): they become fixed points. -/
def freeze (σ : Perm D) (P : D → Prop) [DecidablePred P] (hP : ∀ z, P (σ z) ↔ P z) :
    Perm D where
  toFun z := if P z then z else σ z
  invFun z := if P z then z else σ⁻¹ z
  left_inv z := by
    by_cases h : P z
    · simp [h]
    · have : ¬ P (σ z) := by rwa [hP]
      simp [h, this]
  right_inv z := by
    by_cases h : P z
    · simp [h]
    · have h' : ¬ P (σ⁻¹ z) := fun h2 => h (by simpa using (hP (σ⁻¹ z)).mpr h2)
      show (if P (if P z then z else σ⁻¹ z) then (if P z then z else σ⁻¹ z)
        else σ (if P z then z else σ⁻¹ z)) = z
      rw [if_neg h, if_neg h']; simp

lemma freeze_apply_of_not (σ : Perm D) (P : D → Prop) [DecidablePred P]
    (hP : ∀ z, P (σ z) ↔ P z) {z : D} (h : ¬ P z) : freeze σ P hP z = σ z := by
  show (if P z then z else σ z) = σ z
  rw [if_neg h]

lemma freeze_apply_of (σ : Perm D) (P : D → Prop) [DecidablePred P]
    (hP : ∀ z, P (σ z) ↔ P z) {z : D} (h : P z) : freeze σ P hP z = z := by
  show (if P z then z else σ z) = z
  rw [if_pos h]

/-- If `σ'` agrees with `σ` off `P`, the components of the frozen map refine those of `σ'`. -/
lemma comp_freeze_le (σ σ' τ : Perm D) (P : D → Prop) [DecidablePred P]
    (hP : ∀ z, P (σ z) ↔ P z) (hagree : ∀ z, ¬ P z → σ' z = σ z) {x y : D}
    (h : compSetoid (freeze σ P hP) τ x y) : compSetoid σ' τ x y := by
  refine eqvGen_le_setoid _ ?_ h
  rintro z w (rfl | rfl)
  · by_cases hz : P z
    · rw [freeze_apply_of σ P hP hz]
    · rw [freeze_apply_of_not σ P hP hz, ← hagree z hz]; exact comp_step_left σ' τ z
  · exact comp_step_right σ' τ z

/-- If every step of `σ` stays in a component of `σ'`, then `σ'` has at most as many components. -/
lemma numComp_le_of_step (σ σ' τ : Perm D) (h : ∀ z, compSetoid σ' τ z (σ z)) :
    numComp σ' τ ≤ numComp σ τ := by
  have hle : ∀ x y, compSetoid σ τ x y → compSetoid σ' τ x y := by
    intro x y hxy
    refine eqvGen_le_setoid _ ?_ hxy
    rintro z w (rfl | rfl)
    · exact h z
    · exact comp_step_right σ' τ z
  unfold numComp
  exact Nat.card_le_card_of_surjective (Quotient.map id hle)
    (fun q => by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk _ y, rfl⟩)

lemma pred_of_sameCycle {σ : Perm D} {P : D → Prop} (hP : ∀ z, P (σ z) ↔ P z) {x y : D}
    (hx : P x) (h : SameCycle σ x y) : P y :=
  mem_of_sameCycle (A := {z | P z}) (fun z hz => (hP z).mpr hz) hx h

/-! ### Faces of a spherical map visit each vertex once (unless it is a cut vertex) -/

/-- In a spherical map, two distinct darts at a vertex (the set `P` of its darts) cannot lie on
the same face, provided the rest of the map keeps all of them connected (the frozen map). -/
theorem twice_contra (τ : Perm D) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) (σ : Perm D)
    (h0 : eulerChar σ τ = 2 * numComp σ τ) (P : D → Prop) [DecidablePred P]
    (hP : ∀ z, P (σ z) ↔ P z) {c₁ c₂ : D} (hne : c₁ ≠ c₂) (hσ : SameCycle σ c₁ c₂)
    (hface : SameCycle (σ * τ) c₁ c₂) (hP₁ : P c₁)
    (hconn : ∀ z₁ z₂, P z₁ → P z₂ → compSetoid (freeze σ P hP) τ z₁ z₂) : False := by
  have hP₂ : P c₂ := pred_of_sameCycle hP hP₁ hσ
  have hV := numOrbits_swap_mul_of_sameCycle σ hne hσ
  have hF : swap c₁ c₂ * σ * τ = swap c₁ c₂ * (σ * τ) := by rw [mul_assoc]
  have hF1 := numOrbits_swap_mul_of_sameCycle (σ * τ) hne hface
  have hagree : ∀ z, ¬ P z → (swap c₁ c₂ * σ) z = σ z := by
    intro z hz
    have : ¬ P (σ z) := by rwa [hP]
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => this (by rw [h]; exact hP₁))
      (fun h => this (by rw [h]; exact hP₂))]
  have hc : numComp (swap c₁ c₂ * σ) τ ≤ numComp σ τ := by
    apply numComp_le_of_step
    intro z
    by_cases hz : P z
    · exact comp_freeze_le σ _ τ P hP hagree (hconn z (σ z) hz ((hP z).mpr hz))
    · rw [← hagree z hz]; exact comp_step_left _ τ z
  have := euler_le τ hτ hf (swap c₁ c₂ * σ)
  unfold eulerChar at this h0
  rw [hF, hF1, hV] at this
  push_cast at this
  omega


/-! ### A chord of a face separates its ends -/

/-- In a spherical map, let `c₁` (at a vertex `x`) and `c₂` (at a vertex `y`) be darts of one face,
and let `e` be a dart from `x` to `y` (so `τ e` is at `y`) such that neither `e` nor `τ e` is on
that face, and `e` is not a bridge. `P` is the set of darts at `x` or `y`. Then the frozen map
cannot keep all darts of `P` other than `e`, `τ e` connected: `{x, y}` separates. -/
theorem chord_contra (τ : Perm D) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) (σ : Perm D)
    (h0 : eulerChar σ τ = 2 * numComp σ τ) (P : D → Prop) [DecidablePred P]
    (hP : ∀ z, P (σ z) ↔ P z) {c₁ c₂ e : D}
    (hface : SameCycle (σ * τ) c₁ c₂) (hσc : ¬ SameCycle σ c₁ c₂)
    (he₁ : SameCycle σ c₁ e) (he₂ : SameCycle σ c₂ (τ e))
    (hef : ¬ SameCycle (σ * τ) c₁ e) (hef' : ¬ SameCycle (σ * τ) c₁ (τ e))
    (hbr : ¬ SameCycle (σ * τ) e (τ e)) (hde : σ e ≠ e) (hP₁ : P c₁) (hP₂ : P c₂)
    (hconn : ∀ z₁ z₂, P z₁ → P z₂ → z₁ ≠ e → z₁ ≠ τ e → z₂ ≠ e → z₂ ≠ τ e →
      compSetoid (freeze σ P hP) τ z₁ z₂) : False := by
  set φ := σ * τ with hφ
  have hPe : P e := pred_of_sameCycle hP hP₁ he₁
  have hPe' : P (τ e) := pred_of_sameCycle hP hP₂ he₂
  have hc12 : c₁ ≠ c₂ := fun h => hσc (h ▸ SameCycle.rfl)
  have he1 : e ≠ c₁ := fun h => hef (h ▸ SameCycle.rfl)
  have he2 : e ≠ c₂ := fun h => hef (h ▸ hface)
  have he1' : τ e ≠ c₁ := fun h => hef' (h ▸ SameCycle.rfl)
  have he2' : τ e ≠ c₂ := fun h => hef' (h ▸ hface)
  have hee : e ≠ τ e := fun h => hf e h.symm
  have hστ : ¬ SameCycle σ e (τ e) := fun h => hσc ((he₁.trans h).trans he₂.symm)
  -- step 1: identify x and y inside the face
  set σ₁ := swap c₁ c₂ * σ with hσ₁
  have hV1 : numOrbits σ₁ + 1 = numOrbits σ := numOrbits_swap_mul_of_not_sameCycle σ hσc
  have hφ1 : σ₁ * τ = swap c₁ c₂ * φ := by rw [hσ₁, mul_assoc]
  have hF1 : numOrbits (σ₁ * τ) = numOrbits φ + 1 := by
    rw [hφ1]; exact numOrbits_swap_mul_of_sameCycle φ hc12 hface
  -- step 2: split the new vertex at the chord
  have hs1 : SameCycle σ₁ e (τ e) :=
    (sameCycle_swap_mul_iff_of_not σ hσc e (τ e)).mpr (Or.inr ⟨Or.inl he₁, Or.inr he₂⟩)
  set σ₂ := swap e (τ e) * σ₁ with hσ₂
  have hV2 : numOrbits σ₂ = numOrbits σ₁ + 1 := numOrbits_swap_mul_of_sameCycle σ₁ hee hs1
  have hnot1 : ¬ SameCycle (σ₁ * τ) e (τ e) := by
    intro h
    have hn : ¬ SameCycle (swap c₁ c₂ * φ) c₁ c₂ := not_sameCycle_swap_mul_of φ hc12 hface
    rw [hφ1] at h
    have := (sameCycle_swap_mul_iff_of_not _ hn e (τ e)).mpr (Or.inl h)
    rw [swap_mul_self_mul] at this
    exact hbr this
  have hφ2 : σ₂ * τ = swap e (τ e) * (σ₁ * τ) := by rw [hσ₂, mul_assoc]
  have hF2 : numOrbits (σ₂ * τ) + 1 = numOrbits (σ₁ * τ) := by
    rw [hφ2]; exact numOrbits_swap_mul_of_not_sameCycle (σ₁ * τ) hnot1
  -- step 3: take `e` off its vertex; this splits a face
  have hσ1e : σ₁ e ≠ τ e := by
    intro h
    have : σ e = τ e := by
      have h' : swap c₁ c₂ (σ e) = τ e := h
      rw [swap_apply_eq_iff, swap_apply_of_ne_of_ne he1' he2'] at h'
      exact h'
    exact hστ ⟨1, by simp [this]⟩
  have hσ1e' : σ₁ e ≠ e := by
    intro h
    have h' : swap c₁ c₂ (σ e) = e := h
    rw [swap_apply_eq_iff, swap_apply_of_ne_of_ne he1 he2] at h'
    exact hde h'
  have hσ2e : σ₂ e ≠ e := by
    intro h
    have h' : swap e (τ e) (σ₁ e) = e := h
    rw [swap_apply_eq_iff, swap_apply_left] at h'
    exact hσ1e h'
  have hσ2e' : σ₂ e ≠ τ e := by
    intro h
    have h' : swap e (τ e) (σ₁ e) = τ e := h
    rw [swap_apply_eq_iff, swap_apply_right] at h'
    exact hσ1e' h'
  set σ₃ := swap e (σ₂ e) * σ₂ with hσ₃
  have hV3 : numOrbits σ₃ = numOrbits σ₂ + 1 :=
    numOrbits_swap_mul_of_sameCycle σ₂ (Ne.symm hσ2e) ⟨1, by simp⟩
  have hφ3 : σ₃ * τ = swap e (σ₂ e) * (σ₂ * τ) := by rw [hσ₃, mul_assoc]
  have hsame : SameCycle (σ₂ * τ) e (σ₂ e) := by
    have h1 : SameCycle (σ₂ * τ) e (τ e) := by
      rw [hφ2]; exact sameCycle_swap_mul_of_not _ hnot1
    have h2 : SameCycle (σ₂ * τ) (τ e) (σ₂ e) := ⟨1, by simp [hτ]⟩
    exact h1.trans h2
  have hF3 : numOrbits (σ₃ * τ) = numOrbits (σ₂ * τ) + 1 := by
    rw [hφ3]; exact numOrbits_swap_mul_of_sameCycle (σ₂ * τ) (Ne.symm hσ2e) hsame
  -- components do not increase
  have hagree : ∀ z, ¬ P z → σ₃ z = σ z := by
    intro z hz
    have hz' : ¬ P (σ z) := by rwa [hP]
    have hPσ2e : P (σ₂ e) := by
      have hPσe : P (σ e) := (hP e).mpr hPe
      have : P (σ₁ e) := by
        show P (swap c₁ c₂ (σ e))
        rw [swap_apply_def]; split_ifs <;> assumption
      show P (swap e (τ e) (σ₁ e))
      rw [swap_apply_def]; split_ifs <;> assumption
    have n1 : σ z ≠ c₁ := fun h => hz' (h ▸ hP₁)
    have n2 : σ z ≠ c₂ := fun h => hz' (h ▸ hP₂)
    have n3 : σ z ≠ e := fun h => hz' (h ▸ hPe)
    have n4 : σ z ≠ τ e := fun h => hz' (h ▸ hPe')
    have n5 : σ z ≠ σ₂ e := fun h => hz' (h ▸ hPσ2e)
    show swap e (σ₂ e) (swap e (τ e) (swap c₁ c₂ (σ z))) = σ z
    rw [swap_apply_of_ne_of_ne n1 n2, swap_apply_of_ne_of_ne n3 n4,
      swap_apply_of_ne_of_ne n3 n5]
  set z₀ := σ⁻¹ e with hz₀
  have hσz₀ : σ z₀ = e := by simp [hz₀]
  have hPz₀ : P z₀ := (hP z₀).mp (hσz₀ ▸ hPe)
  have hz₀e : z₀ ≠ e := fun h => hde (by rw [← h, hσz₀, h])
  have hz₀e' : z₀ ≠ τ e := fun h =>
    hστ (show SameCycle σ (τ e) e from ⟨1, by simp [← h, hσz₀]⟩).symm
  have hσ3z₀ : σ₃ z₀ = τ e := by
    show swap e (σ₂ e) (swap e (τ e) (swap c₁ c₂ (σ z₀))) = τ e
    rw [hσz₀, swap_apply_of_ne_of_ne he1 he2, swap_apply_left,
      swap_apply_of_ne_of_ne (Ne.symm hee) (Ne.symm hσ2e')]
  set s := compSetoid σ₃ τ
  have hanchor : ∀ w, P w → s w z₀ := by
    intro w hw
    have hτz : s (τ e) z₀ := s.iseqv.symm (hσ3z₀ ▸ comp_step_left σ₃ τ z₀)
    by_cases hw1 : w = e
    · subst hw1; exact s.iseqv.trans (comp_step_right σ₃ τ _) hτz
    by_cases hw2 : w = τ e
    · subst hw2; exact hτz
    exact comp_freeze_le σ σ₃ τ P hP hagree
      (hconn w z₀ hw hPz₀ hw1 hw2 hz₀e hz₀e')
  have hc : numComp σ₃ τ ≤ numComp σ τ := by
    apply numComp_le_of_step
    intro z
    by_cases hz : P z
    · exact s.iseqv.trans (hanchor z hz) (s.iseqv.symm (hanchor _ ((hP z).mpr hz)))
    · rw [← hagree z hz]; exact comp_step_left σ₃ τ z
  have := euler_le τ hτ hf σ₃
  unfold eulerChar at this h0
  rw [← hφ] at h0
  clear_value s z₀ σ₃ σ₂ σ₁ φ
  omega


/-! ### Removing a set of darts -/

lemma exists_ret (σ : Perm D) (R : Finset D) {z : D} (hz : z ∉ R) :
    ∃ k, 0 < k ∧ (σ ^ k) z ∉ R :=
  ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; exact hz⟩

/-- The first return of `z` outside `R` under `σ` (and `z` itself if `z ∈ R`): the rotation after
the darts of `R` are removed. -/
def firstRet (σ : Perm D) (R : Finset D) (z : D) : D :=
  if hz : z ∈ R then z else (σ ^ Nat.find (exists_ret σ R hz)) z

lemma firstRet_of_mem {σ : Perm D} {R : Finset D} {z : D} (h : z ∈ R) :
    firstRet σ R z = z := by
  simp [firstRet, h]

lemma firstRet_eq {σ : Perm D} {R : Finset D} {z : D} (hz : z ∉ R) {k : ℕ} (hk : 0 < k)
    (hkR : (σ ^ k) z ∉ R) (hmin : ∀ j, 0 < j → j < k → (σ ^ j) z ∈ R) :
    firstRet σ R z = (σ ^ k) z := by
  unfold firstRet
  rw [dif_neg hz]
  have : Nat.find (exists_ret σ R hz) = k := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨hk, hkR⟩
    · by_contra hlt
      push Not at hlt
      have := Nat.find_spec (exists_ret σ R hz)
      exact this.2 (hmin _ this.1 hlt)
  rw [this]

lemma firstRet_spec {σ : Perm D} {R : Finset D} {z : D} (hz : z ∉ R) :
    ∃ k, 0 < k ∧ (σ ^ k) z ∉ R ∧ (∀ j, 0 < j → j < k → (σ ^ j) z ∈ R) ∧
      firstRet σ R z = (σ ^ k) z := by
  have h := Nat.find_spec (exists_ret σ R hz)
  refine ⟨_, h.1, h.2, fun j hj hjk => ?_, by simp [firstRet, hz]⟩
  by_contra hj'
  exact Nat.find_min (exists_ret σ R hz) hjk ⟨hj, hj'⟩

/-- Removing a set of darts (one at a time) from a spherical map leaves a spherical map, whose
rotation is the first return outside the set. -/
theorem removeSet (τ : Perm D) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) (σ : Perm D)
    (h0 : eulerChar σ τ = 2 * numComp σ τ) (R : Finset D) :
    ∃ σ' : Perm D, (∀ z, σ' z = firstRet σ R z) ∧ eulerChar σ' τ = 2 * numComp σ' τ := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨σ, fun z => ?_, h0⟩
    rw [firstRet_eq (by simp) one_pos (by simp) (fun j hj hjk => by omega), pow_one]
  | insert d R₀ hd ih =>
    obtain ⟨σ₀, h1, h2⟩ := ih
    have hout : ∀ w, w ∉ R₀ → σ₀ w ∉ R₀ := by
      intro w hw
      obtain ⟨k, -, hkR, -, hfr⟩ := firstRet_spec (σ := σ) hw
      rw [h1, hfr]; exact hkR
    refine ⟨swap d (σ₀ d) * σ₀, fun z => ?_, ?_⟩
    · rw [Perm.mul_apply]
      by_cases hzd : z = d
      · subst hzd
        rw [swap_apply_right, firstRet_of_mem (Finset.mem_insert_self _ _)]
      by_cases hz0 : z ∈ R₀
      · have hσz : σ₀ z = z := by rw [h1, firstRet_of_mem hz0]
        rw [hσz, swap_apply_of_ne_of_ne hzd (fun h => hout d hd (by rw [← h]; exact hz0)),
          firstRet_of_mem (Finset.mem_insert_of_mem hz0)]
      have hzi : z ∉ insert d R₀ := by simp [hzd, hz0]
      obtain ⟨k, hk, hkR, hmin, hfr⟩ := firstRet_spec (σ := σ) hz0
      by_cases hkd : (σ ^ k) z = d
      · have hσz : σ₀ z = d := by rw [h1, hfr, hkd]
        rw [hσz, swap_apply_left]
        have hdd : σ₀ d ≠ d := fun h => hzd (σ₀.injective (by rw [hσz, h]))
        obtain ⟨k₁, hk₁, hk₁R, hmin₁, hfr₁⟩ := firstRet_spec (σ := σ) hd
        rw [h1, hfr₁] at hdd ⊢
        rw [firstRet_eq hzi (k := k₁ + k) (by omega) ?_ ?_, pow_add, Perm.mul_apply, hkd]
        · rw [pow_add, Perm.mul_apply, hkd]; simp [hdd, hk₁R]
        · intro j hj hjk
          rcases lt_trichotomy j k with hjk' | rfl | hjk'
          · exact Finset.mem_insert_of_mem (hmin j hj hjk')
          · rw [hkd]; exact Finset.mem_insert_self _ _
          · obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
            rw [pow_add, Perm.mul_apply, hkd]
            exact Finset.mem_insert_of_mem (hmin₁ i (by omega) (by omega))
      · have hσz : σ₀ z = (σ ^ k) z := by rw [h1, hfr]
        have hne : σ₀ z ≠ σ₀ d := fun h => hzd (σ₀.injective h)
        rw [swap_apply_of_ne_of_ne (hσz ▸ hkd) hne, hσz,
          firstRet_eq hzi hk (by simp [hkd, hkR])
            (fun j hj hjk => Finset.mem_insert_of_mem (hmin j hj hjk))]
    · by_cases hdd : σ₀ d = d
      · have : swap d (σ₀ d) * σ₀ = σ₀ := by rw [hdd, swap_self]; exact one_mul σ₀
        rw [this]; exact h2
      · exact (removal_sphere τ hτ hf σ₀ hdd h2).1


/-- Darts in the same cycle of a first-return rotation. -/
lemma sameCycle_firstRet {σ σ' : Perm D} {R : Finset D} (hσ' : ∀ z, σ' z = firstRet σ R z)
    {z z' : D} (hz : z ∉ R) (hz' : z' ∉ R) (h : SameCycle σ z z') : SameCycle σ' z z' := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  clear h
  induction k using Nat.strong_induction_on generalizing z with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hk; rw [← hk]
  obtain ⟨k₀, hk₀, hk₀R, hmin, hfr⟩ := firstRet_spec (σ := σ) hz
  have hle : k₀ ≤ k := by
    by_contra hlt; push Not at hlt
    exact hz' (hk ▸ hmin k hk0 hlt)
  have h1 : SameCycle σ' z (σ' z) := ⟨1, by simp⟩
  have hσz : σ' z = (σ ^ k₀) z := by rw [hσ', hfr]
  refine h1.trans (ih (k - k₀) (by omega) (hσz ▸ hk₀R) ?_)
  rw [hσz, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hk]

lemma firstRet_not_mem {σ σ' : Perm D} {R : Finset D} (hσ' : ∀ z, σ' z = firstRet σ R z)
    {z : D} (hz : z ∉ R) : σ' z ∉ R := by
  obtain ⟨k, -, hkR, -, hfr⟩ := firstRet_spec (σ := σ) hz
  rw [hσ', hfr]; exact hkR

lemma firstRet_mem {σ σ' : Perm D} {R : Finset D} (hσ' : ∀ z, σ' z = firstRet σ R z)
    {z : D} (hz : z ∈ R) : σ' z = z := by
  rw [hσ', firstRet_of_mem hz]

/-- In the frozen map, darts off `P` in one cycle of `σ` are connected. -/
lemma comp_freeze_of_sameCycle (σ τ : Perm D) (P : D → Prop) [DecidablePred P]
    (hP : ∀ z, P (σ z) ↔ P z) {z z' : D} (hz : ¬ P z) (h : SameCycle σ z z') :
    compSetoid (freeze σ P hP) τ z z' := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact (compSetoid _ τ).iseqv.refl z
  | succ k ih =>
    have hk : ¬ P ((σ ^ k) z) := by
      intro hk; apply hz
      exact pred_of_sameCycle (P := P) (σ := σ⁻¹) (fun w => by
        have := hP (σ⁻¹ w); simp at this; exact this.symm) hk ⟨k, by simp⟩
    rw [pow_succ', Perm.mul_apply]
    refine (compSetoid _ τ).iseqv.trans ih ?_
    rw [← freeze_apply_of_not σ P hP hk]
    exact comp_step_left _ τ _

end Maps

/-! ## The graph side -/

section Graph

open SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Reversal of darts, as a permutation. -/
def dartSymm : Perm G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩

lemma dartSymm_invol (d : G.Dart) : dartSymm G (dartSymm G d) = d := Dart.symm_symm d

lemma dartSymm_ne (d : G.Dart) : dartSymm G d ≠ d := Dart.symm_ne d

lemma facePerm_eq (σ : Perm G.Dart) : facePerm G σ = σ * dartSymm G := rfl

variable {G}

lemma fst_pow {σ : Perm G.Dart} (h : ∀ d, (σ d).fst = d.fst) (k : ℕ) (d : G.Dart) :
    ((σ ^ k) d).fst = d.fst := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih]

lemma fst_of_sameCycle {σ : Perm G.Dart} (h : ∀ d, (σ d).fst = d.fst) {d d' : G.Dart}
    (hs : SameCycle σ d d') : d'.fst = d.fst := by
  obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
  exact fst_pow h k d

/-- Vertices of the map are the vertices of the graph (when every vertex has a dart). -/
lemma numOrbits_rot {σ : Perm G.Dart} (hσ : IsRotation G σ)
    (hdeg : ∀ v, ∃ d : G.Dart, d.fst = v) : numOrbits σ = n := by
  unfold numOrbits
  let f : Quotient (SameCycle.setoid σ) → Fin n :=
    Quotient.lift (fun d : G.Dart => d.fst) (fun a b h => (fst_of_sameCycle hσ.1 h).symm)
  have hf : Bijective f := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨k, hk⟩ := hσ.2 d₁ d₂ h
      exact Quotient.sound ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
    · intro v
      obtain ⟨d, hd⟩ := hdeg v
      exact ⟨Quotient.mk _ d, hd⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Edges of the map are the edges of the graph. -/
lemma numOrbits_dartSymm : numOrbits (dartSymm G) = G.edgeSet.ncard := by
  unfold numOrbits
  have hinv : ∀ x y : G.Dart, SameCycle (dartSymm G) x y ↔ y = x ∨ y = dartSymm G x :=
    fun x y => sameCycle_involutive_iff (dartSymm_invol G)
  let f : Quotient (SameCycle.setoid (dartSymm G)) → G.edgeSet :=
    Quotient.lift (fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) (fun a b h => by
      rcases (hinv _ _).mp h with rfl | rfl
      · rfl
      · exact Subtype.ext (Dart.edge_symm a).symm)
  have hf : Bijective f := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
      have h' : d₁.edge = d₂.edge := congrArg Subtype.val h
      apply Quotient.sound
      show SameCycle (dartSymm G) d₁ d₂
      rcases (dart_edge_eq_iff d₁ d₂).mp h' with rfl | rfl
      · exact SameCycle.rfl
      · exact (hinv _ _).mpr (Or.inr (dartSymm_invol G d₂).symm)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b => exact ⟨Quotient.mk _ ⟨(a, b), he⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]

/-- Graph connectivity gives connectivity of the map. Here `ρ` is any permutation of the darts
for which darts of `A` at one vertex of `W` are connected, and every edge inside `W` is in `A`. -/
lemma comp_of_reachable (ρ : Perm G.Dart) (W : Set (Fin n)) (A : G.Dart → Prop)
    (hloc : ∀ d d' : G.Dart, A d → A d' → d.fst = d'.fst → d.fst ∈ W →
      compSetoid ρ (dartSymm G) d d')
    (hW : ∀ d : G.Dart, d.fst ∈ W → d.snd ∈ W → A d)
    {u w : W} (hr : (G.induce W).Reachable u w) {d d' : G.Dart} (hd : A d) (hd' : A d')
    (hdu : d.fst = u) (hdw : d'.fst = w) : compSetoid ρ (dartSymm G) d d' := by
  obtain ⟨p⟩ := hr
  induction p generalizing d with
  | nil => exact hloc d d' hd hd' (hdu.trans hdw.symm) (by rw [hdu]; exact Subtype.prop _)
  | @cons a b c hadj p ih =>
    let t : G.Dart := ⟨(a.1, b.1), hadj⟩
    have ht : A t := hW t a.2 b.2
    have ht' : A (dartSymm G t) := hW _ b.2 a.2
    have h1 := hloc d t hd ht hdu (by rw [hdu]; exact a.2)
    have h2 : compSetoid ρ (dartSymm G) t (dartSymm G t) := comp_step_right _ _ t
    exact (compSetoid ρ _).iseqv.trans h1 ((compSetoid ρ _).iseqv.trans h2 (ih ht' rfl hdw))


/-! ### The map of a 5-connected planar graph -/

lemma exists_dart_of_five (hG : IsFiveConnected G) (v : Fin n) : ∃ d : G.Dart, d.fst = v := by
  obtain ⟨hn, hc⟩ := hG
  have hconn := hc ∅ (by simp)
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
    by_cases h0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
  obtain ⟨p⟩ := hconn.preconnected ⟨v, by simp⟩ ⟨w, by simp⟩
  have hnil : ¬ p.Nil := fun h => hw (congrArg Subtype.val h.eq).symm
  exact ⟨⟨(v, p.snd.1), p.adj_snd hnil⟩, rfl⟩

/-- In the map of a connected graph without isolated vertices, all darts are connected. -/
lemma comp_all {σ : Perm G.Dart} (hσ : IsRotation G σ) (hc : (G.induce (∅ : Set (Fin n))ᶜ).Connected)
    (d d' : G.Dart) : compSetoid σ (dartSymm G) d d' := by
  have hloc : ∀ d d' : G.Dart, True → True → d.fst = d'.fst → d.fst ∈ (∅ : Set (Fin n))ᶜ →
      compSetoid σ (dartSymm G) d d' := by
    intro d d' _ _ h _
    obtain ⟨k, hk⟩ := hσ.2 d d' h
    exact setoid_of_sameCycle _ (comp_step_left σ (dartSymm G))
      ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
  exact comp_of_reachable σ _ (fun _ => True) hloc (fun _ _ _ => trivial)
    (hc.preconnected ⟨d.fst, by simp⟩ ⟨d'.fst, by simp⟩) trivial trivial rfl rfl

lemma numComp_eq_one {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G) :
    numComp σ (dartSymm G) = 1 := by
  have hc := hG.2 ∅ (by simp)
  obtain ⟨d₀, -⟩ := exists_dart_of_five hG ⟨0, by have := hG.1; omega⟩
  unfold numComp
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q₁ q₂ => ?_⟩, ⟨Quotient.mk _ d₀⟩⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound (comp_all hσ hc a b)

/-- The map of a 5-connected planar graph is a sphere. -/
lemma sphere_of_planar {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (hE : (n : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) = 2) :
    eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G) := by
  unfold eulerChar
  rw [numComp_eq_one hσ hG, numOrbits_rot hσ (exists_dart_of_five hG), numOrbits_dartSymm]
  have : numFaces G σ = numOrbits (σ * dartSymm G) := rfl
  rw [← this]; omega

end Graph

/-! ## Counting classes inside a saturated set -/

section Classes

variable {β : Type*} [Finite β]

/-- The number of classes of `s` inside `A`. -/
noncomputable def classesOn (s : Setoid β) (A : β → Prop) : ℕ :=
  Nat.card {q : Quotient s // ∃ z, Quotient.mk s z = q ∧ A z}

lemma classesOn_mk_iff (s : Setoid β) {A : β → Prop} (hA : ∀ x y, s x y → (A x ↔ A y))
    (q : Quotient s) : (∃ z, Quotient.mk s z = q ∧ A z) ↔ A q.out := by
  constructor
  · rintro ⟨z, rfl, hz⟩
    exact (hA _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk s z)))).mpr hz
  · intro h; exact ⟨q.out, Quotient.out_eq q, h⟩

lemma card_quotient_split (s : Setoid β) (A : β → Prop) (hA : ∀ x y, s x y → (A x ↔ A y)) :
    Nat.card (Quotient s) = classesOn s A + classesOn s (fun z => ¬ A z) := by
  classical
  unfold classesOn
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine (Equiv.sumCompl (fun q : Quotient s => ∃ z, Quotient.mk s z = q ∧ A z)).symm.trans ?_
  exact Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun q => by
    rw [classesOn_mk_iff s hA, classesOn_mk_iff s (fun x y h => not_congr (hA x y h))]))

lemma classesOn_congr (s t : Setoid β) {A : β → Prop} (hA : ∀ x y, s x y → (A x ↔ A y))
    (hAt : ∀ x y, t x y → (A x ↔ A y)) (hst : ∀ x y, A x → (s x y ↔ t x y)) :
    classesOn s A = classesOn t A := by
  unfold classesOn
  apply Nat.card_congr
  refine
    { toFun := fun q => ⟨Quotient.mk t q.1.out, q.1.out, rfl, (classesOn_mk_iff s hA q.1).mp q.2⟩
      invFun := fun q => ⟨Quotient.mk s q.1.out, q.1.out, rfl, (classesOn_mk_iff t hAt q.1).mp q.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨q, hq⟩
    apply Subtype.ext
    have hqA := (classesOn_mk_iff s hA q).mp hq
    have h1 : t (Quotient.mk t q.out).out q.out := Quotient.exact (Quotient.out_eq _)
    have hA1 : A (Quotient.mk t q.out).out := (hAt _ _ h1).mpr hqA
    show Quotient.mk s (Quotient.mk t q.out).out = q
    exact (Quotient.sound ((hst _ _ hA1).mpr h1)).trans (Quotient.out_eq q)
  · rintro ⟨q, hq⟩
    apply Subtype.ext
    have hqA := (classesOn_mk_iff t hAt q).mp hq
    have h1 : s (Quotient.mk s q.out).out q.out := Quotient.exact (Quotient.out_eq _)
    have hA1 : A (Quotient.mk s q.out).out := (hA _ _ h1).mpr hqA
    show Quotient.mk t (Quotient.mk s q.out).out = q
    exact (Quotient.sound ((hst _ _ hA1).mp h1)).trans (Quotient.out_eq q)

/-- Classes inside `A` counted by a surjection from a set of representatives. -/
lemma classesOn_eq_card_quotient (s : Setoid β) {A : β → Prop} (hA : ∀ x y, s x y → (A x ↔ A y))
    {γ : Type*} (f : γ → β) (hfA : ∀ c, A (f c)) (hsurj : ∀ z, A z → ∃ c, s (f c) z) :
    classesOn s A = Nat.card (Quotient (s.comap f)) := by
  unfold classesOn
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift (fun c => (⟨Quotient.mk s (f c), f c, rfl, hfA c⟩ :
    {q : Quotient s // ∃ z, Quotient.mk s z = q ∧ A z}))
    (fun a b h => Subtype.ext (Quotient.sound h))) ⟨?_, ?_⟩
  · intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    have h' : Quotient.mk s (f a) = Quotient.mk s (f b) := congrArg Subtype.val h
    exact Quotient.sound (show s (f a) (f b) from Quotient.exact h')
  · rintro ⟨q, z, rfl, hz⟩
    obtain ⟨c, hc⟩ := hsurj z hz
    exact ⟨Quotient.mk _ c, Subtype.ext (Quotient.sound hc)⟩


lemma classesOn_split (s : Setoid β) (A B : β → Prop) (hA : ∀ x y, s x y → (A x ↔ A y))
    (hB : ∀ x y, s x y → (B x ↔ B y)) :
    classesOn s A = classesOn s (fun z => A z ∧ B z) + classesOn s (fun z => A z ∧ ¬ B z) := by
  classical
  have hAB : ∀ x y, s x y → (A x ∧ B x ↔ A y ∧ B y) := fun x y h =>
    and_congr (hA x y h) (hB x y h)
  have hAnB : ∀ x y, s x y → (A x ∧ ¬ B x ↔ A y ∧ ¬ B y) := fun x y h =>
    and_congr (hA x y h) (not_congr (hB x y h))
  unfold classesOn
  rw [← Nat.card_sum]
  apply Nat.card_congr
  let pA := fun q : Quotient s => ∃ z, Quotient.mk s z = q ∧ A z
  let pB := fun q : {q // pA q} => B q.1.out
  refine (Equiv.sumCompl pB).symm.trans (Equiv.sumCongr ?_ ?_)
  · refine (Equiv.subtypeSubtypeEquivSubtypeInter pA (fun q => B q.out)).trans
      (Equiv.subtypeEquivRight (fun q => ?_))
    rw [classesOn_mk_iff s hAB]; exact and_congr_left' (classesOn_mk_iff s hA q)
  · refine (Equiv.subtypeSubtypeEquivSubtypeInter pA (fun q => ¬ B q.out)).trans
      (Equiv.subtypeEquivRight (fun q => ?_))
    rw [classesOn_mk_iff s hAnB]; exact and_congr_left' (classesOn_mk_iff s hA q)

lemma classesOn_true (s : Setoid β) : classesOn s (fun _ => True) = Nat.card (Quotient s) := by
  unfold classesOn
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun q => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q; exact ⟨z, rfl, trivial⟩))

/-- If `s` is equality on `A`, it has one class per element of `A`. -/
lemma classesOn_of_eq (s : Setoid β) {A : β → Prop} (hA : ∀ x y, s x y → (A x ↔ A y))
    (h : ∀ x y, A x → s x y → x = y) : classesOn s A = Nat.card {z // A z} := by
  rw [classesOn_eq_card_quotient s hA (Subtype.val : {z // A z} → β) (fun c => c.2)
    (fun z hz => ⟨⟨z, hz⟩, s.iseqv.refl z⟩)]
  exact Nat.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨fun a b hab =>
    Subtype.ext (h a.1 b.1 a.2 (@Quotient.exact _ (s.comap Subtype.val) a b hab)),
    Quotient.mk_surjective⟩).symm

/-- If all elements of `A` are related (and `A` is nonempty), there is one class. -/
lemma classesOn_of_all (s : Setoid β) {A : β → Prop} (hA : ∀ x y, s x y → (A x ↔ A y))
    (h : ∀ x y, A x → A y → s x y) {z₀ : β} (hz₀ : A z₀) : classesOn s A = 1 := by
  unfold classesOn
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q₁ q₂ => ?_⟩, ⟨⟨Quotient.mk s z₀, z₀, rfl, hz₀⟩⟩⟩
  obtain ⟨q₁, a, rfl, ha⟩ := q₁
  obtain ⟨q₂, b, rfl, hb⟩ := q₂
  exact Subtype.ext (Quotient.sound (h a b ha hb))

/-- If `s` relates each element of `A` exactly to itself and its image under a fixed-point-free
involution `τ` preserving `A`, then `A` has twice as many elements as classes. -/
lemma two_mul_classesOn (s : Setoid β) {A : β → Prop} (hA : ∀ x y, s x y → (A x ↔ A y))
    (τ : β → β) (hτ : ∀ z, τ (τ z) = z) (hf : ∀ z, τ z ≠ z)
    (h : ∀ x y, A x → (s x y ↔ y = x ∨ y = τ x)) :
    2 * classesOn s A = Nat.card {z // A z} := by
  classical
  have hτA : ∀ z, A z → A (τ z) := fun z hz => (hA _ _ ((h z (τ z) hz).mpr (Or.inr rfl))).mp hz
  let Q := {q : Quotient s // ∃ z, Quotient.mk s z = q ∧ A z}
  have hout : ∀ q : Q, A q.1.out := fun q => (classesOn_mk_iff s hA q.1).mp q.2
  have hrep : ∀ z, A z → (Quotient.mk s z).out = z ∨ (Quotient.mk s z).out = τ z := by
    intro z hz
    exact (h z _ hz).mp (s.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk s z))))
  let e : {z // A z} ≃ Q × Bool :=
    { toFun := fun z => (⟨Quotient.mk s z.1, z.1, rfl, z.2⟩,
        decide (z.1 = (Quotient.mk s z.1).out))
      invFun := fun p => if p.2 then ⟨p.1.1.out, hout p.1⟩ else ⟨τ p.1.1.out, hτA _ (hout p.1)⟩
      left_inv := by
        rintro ⟨z, hz⟩
        dsimp only
        by_cases hc : z = (Quotient.mk s z).out
        · rw [if_pos (decide_eq_true hc)]; exact Subtype.ext hc.symm
        · rw [if_neg (by simpa using hc)]
          rcases hrep z hz with h' | h'
          · exact absurd h'.symm hc
          · exact Subtype.ext (by simp only [h', hτ])
      right_inv := by
        rintro ⟨⟨q, hq⟩, b⟩
        have hqA : A q.out := (classesOn_mk_iff s hA q).mp hq
        cases b
        · have hq' : Quotient.mk s (τ q.out) = q :=
            (Quotient.sound (s.iseqv.symm ((h _ _ hqA).mpr (Or.inr rfl)))).trans
              (Quotient.out_eq q)
          simp only [Bool.false_eq_true, if_false, Prod.mk.injEq]
          refine ⟨Subtype.ext hq', ?_⟩
          simp [hq', hf]
        · simp [Quotient.out_eq] }
  unfold classesOn
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

end Classes

/-! ## Iterates of permutations that agree on an invariant set -/

lemma pow_apply_eq_of_agree {D : Type*} {π π' : Perm D} {A : D → Prop}
    (hA : ∀ z, A z → A (π z)) (hag : ∀ z, A z → π' z = π z) {x : D} (hx : A x) (k : ℕ) :
    (π' ^ k) x = (π ^ k) x ∧ A ((π ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1, hag _ ih.2]
    exact ⟨rfl, hA _ ih.2⟩

lemma sameCycle_iff_of_agree {D : Type*} [Finite D] {π π' : Perm D} {A : D → Prop}
    (hA : ∀ z, A z → A (π z)) (hag : ∀ z, A z → π' z = π z) {x y : D} (hx : A x) :
    SameCycle π' x y ↔ SameCycle π x y := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, (pow_apply_eq_of_agree hA hag hx k).1]⟩
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, (pow_apply_eq_of_agree hA hag hx k).1]⟩

/-! ## Deleting a set of vertices: counting the new faces -/

section Deletion

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Darts touching `X`. -/
def touchSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) :
    Finset G.Dart :=
  Finset.univ.filter (fun d => d.fst ∈ X ∨ d.snd ∈ X)

lemma mem_touchSet {X : Finset (Fin n)} {d : G.Dart} :
    d ∈ touchSet G X ↔ d.fst ∈ X ∨ d.snd ∈ X := by simp [touchSet]

lemma symm_mem_touchSet {X : Finset (Fin n)} {d : G.Dart} :
    dartSymm G d ∈ touchSet G X ↔ d ∈ touchSet G X := by
  simp only [mem_touchSet]
  show d.snd ∈ X ∨ d.fst ∈ X ↔ _
  exact or_comm

lemma card_quotient_of_eq {γ : Type*} (t : Setoid γ) (h : ∀ a b, t a b → a = b) :
    Nat.card (Quotient t) = Nat.card γ :=
  Nat.card_congr (Equiv.ofBijective (Quotient.mk t)
    ⟨fun a b hab => h a b (Quotient.exact hab), Quotient.mk_surjective⟩).symm

/-- Counting the faces created by deleting the vertices of `X` from a spherical map:
if `k` is the number of new faces (cycles of the new face permutation inside the faces that
touched `X`), `F_t` the number of faces that touched `X`, and `r` the number of deleted edges,
then `k + r = F_t + |X|` and `2 r = |R|`. -/
theorem deletion_count {σ σ' : Perm G.Dart} (hσ : IsRotation G σ)
    (h0 : eulerChar σ (dartSymm G) = 2) (X : Finset (Fin n))
    (hσ' : ∀ z, σ' z = firstRet σ (touchSet G X) z)
    (h0' : eulerChar σ' (dartSymm G) = 2 * numComp σ' (dartSymm G))
    (hconn : (G.induce (↑X : Set (Fin n))ᶜ).Connected)
    (hdeg : ∀ v, v ∉ X → ∃ d : G.Dart, d.fst = v ∧ d.snd ∉ X)
    (hV : numOrbits σ = n) :
    let R := touchSet G X
    let τ := dartSymm G
    let touch : G.Dart → Prop := fun d => ∃ r ∈ R, SameCycle (σ * τ) r d
    classesOn (SameCycle.setoid (σ' * τ)) (fun d => touch d ∧ d ∉ R) +
        classesOn (compSetoid σ' τ) (· ∈ R) =
      classesOn (SameCycle.setoid (σ * τ)) touch + X.card ∧
    2 * classesOn (compSetoid σ' τ) (· ∈ R) = R.card := by
  intro R τ touch
  have hτ : ∀ d, τ (τ d) = d := dartSymm_invol G
  have hτf : ∀ d, τ d ≠ d := dartSymm_ne G
  have hRτ : ∀ d, τ d ∈ R ↔ d ∈ R := fun d => symm_mem_touchSet
  -- basic facts on σ'
  have hRfix : ∀ z, z ∈ R → σ' z = z := fun z hz => firstRet_mem hσ' hz
  have hRinv : ∀ z, σ' z ∈ R ↔ z ∈ R := by
    intro z
    by_cases hz : z ∈ R
    · rw [hRfix z hz]
    · exact iff_of_false (firstRet_not_mem hσ' hz) hz
  have hfst : ∀ z, (σ' z).fst = z.fst := by
    intro z
    by_cases hz : z ∈ R
    · rw [hRfix z hz]
    · obtain ⟨k, -, -, -, hfr⟩ := firstRet_spec (σ := σ) hz
      rw [hσ', hfr, fst_pow hσ.1]
  have hsatR : ∀ x y, SameCycle σ' x y → (x ∈ R ↔ y ∈ R) := by
    intro x y h
    constructor
    · intro hx; exact pred_of_sameCycle (P := (· ∈ R)) hRinv hx h
    · intro hy; exact pred_of_sameCycle (P := (· ∈ R)) hRinv hy h.symm
  -- the face permutations
  set φ := σ * τ with hφ
  set φ' := σ' * τ with hφ'
  have step : ∀ y, SameCycle φ y (φ y) := fun y => sameCycle_apply_right.mpr SameCycle.rfl
  have hNT : ∀ x, ¬ touch x → x ∉ R ∧ φ' x = φ x ∧ ¬ touch (φ x) := by
    intro x hx
    have hxR : x ∉ R := fun h => hx ⟨x, h, SameCycle.rfl⟩
    have hφx : φ x ∉ R := fun h => hx ⟨φ x, h, (step x).symm⟩
    have hτx : τ x ∉ R := fun h => hxR ((hRτ x).mp h)
    refine ⟨hxR, ?_, ?_⟩
    · show σ' (τ x) = σ (τ x)
      rw [hσ', firstRet_eq hτx one_pos (by rw [pow_one]; exact hφx) (fun j hj hj1 => by omega),
        pow_one]
    · rintro ⟨r, hr, hrx⟩
      exact hx ⟨r, hr, hrx.trans (step x).symm⟩
  have hT : ∀ x, touch x → touch (φ' x) := by
    intro x hx
    by_cases hxR : x ∈ R
    · have : φ' x = τ x := hRfix _ ((hRτ x).mpr hxR)
      rw [this]
      refine ⟨τ x, (hRτ x).mpr hxR, SameCycle.rfl⟩
    have hτx : τ x ∉ R := fun h => hxR ((hRτ x).mp h)
    obtain ⟨k, hk, hkR, hmin, hfr⟩ := firstRet_spec (σ := σ) hτx
    have hφ'x : φ' x = (σ ^ k) (τ x) := by
      show σ' (τ x) = _; rw [hσ', hfr]
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · obtain rfl : k = 1 := by omega
      obtain ⟨r, hr, hrx⟩ := hx
      exact ⟨r, hr, hrx.trans ⟨1, by rw [hφ'x]; simp [hφ]⟩⟩
    · have hr := hmin (k - 1) (by omega) (by omega)
      refine ⟨τ ((σ ^ (k - 1)) (τ x)), (hRτ _).mpr hr, ⟨1, ?_⟩⟩
      rw [hφ'x, zpow_one, Perm.mul_apply, hτ, ← Perm.mul_apply σ, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have htouch_sat' : ∀ x y, SameCycle φ' x y → (touch x ↔ touch y) := by
    have hP : ∀ z, touch (φ' z) ↔ touch z := by
      intro z
      refine ⟨fun h => ?_, hT z⟩
      by_contra hz
      rw [(hNT z hz).2.1] at h
      exact (hNT z hz).2.2 h
    intro x y h
    exact ⟨fun hx => pred_of_sameCycle hP hx h, fun hy => pred_of_sameCycle hP hy h.symm⟩
  have htouch_sat : ∀ x y, SameCycle φ x y → (touch x ↔ touch y) := by
    intro x y h
    exact ⟨fun ⟨r, hr, hrx⟩ => ⟨r, hr, hrx.trans h⟩, fun ⟨r, hr, hry⟩ => ⟨r, hr, hry.trans h.symm⟩⟩
  have hsatR' : ∀ x y, SameCycle φ' x y → (x ∈ R ↔ y ∈ R) := by
    have hP : ∀ z, φ' z ∈ R ↔ z ∈ R := by
      intro z
      show σ' (τ z) ∈ R ↔ z ∈ R
      rw [hRinv, hRτ]
    intro x y h
    exact ⟨fun hx => pred_of_sameCycle (P := (· ∈ R)) hP hx h,
      fun hy => pred_of_sameCycle (P := (· ∈ R)) hP hy h.symm⟩
  -- components of the new map
  let S : Setoid G.Dart :=
    { r := fun x y => (x ∈ R ↔ y ∈ R) ∧ (x ∈ R → y = x ∨ y = τ x)
      iseqv := by
        refine ⟨fun x => ⟨Iff.rfl, fun _ => Or.inl rfl⟩, ?_, ?_⟩
        · rintro x y ⟨h1, h2⟩
          refine ⟨h1.symm, fun hy => ?_⟩
          rcases h2 (h1.mpr hy) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (hτ x).symm
        · rintro x y z ⟨h1, h2⟩ ⟨h1', h2'⟩
          refine ⟨h1.trans h1', fun hx => ?_⟩
          rcases h2 hx with rfl | rfl
          · exact h2' hx
          · rcases h2' (h1.mp hx) with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (hτ x) }
  have hcompR : ∀ x y, x ∈ R → (compSetoid σ' τ x y ↔ y = x ∨ y = τ x) := by
    intro x y hx
    constructor
    · intro h
      have : S x y := by
        refine eqvGen_le_setoid S ?_ h
        rintro a b (rfl | rfl)
        · exact ⟨(hRinv a).symm, fun ha => Or.inl (hRfix a ha)⟩
        · exact ⟨(hRτ a).symm, fun _ => Or.inr rfl⟩
      exact this.2 hx
    · rintro (rfl | rfl)
      · exact (compSetoid σ' τ).iseqv.refl _
      · exact comp_step_right σ' τ x
  have hsatC : ∀ x y, compSetoid σ' τ x y → (x ∈ R ↔ y ∈ R) := by
    intro x y h
    have : S x y := by
      refine eqvGen_le_setoid S ?_ h
      rintro a b (rfl | rfl)
      · exact ⟨(hRinv a).symm, fun ha => Or.inl (hRfix a ha)⟩
      · exact ⟨(hRτ a).symm, fun _ => Or.inr rfl⟩
    exact this.1
  have hφ'R : ∀ x y, x ∈ R → (SameCycle φ' x y ↔ y = x ∨ y = τ x) := by
    intro x y hx
    rw [sameCycle_iff_of_agree (π := τ) (A := (· ∈ R)) (fun z hz => (hRτ z).mpr hz)
      (fun z hz => hRfix _ ((hRτ z).mpr hz)) hx]
    exact sameCycle_involutive_iff hτ
  -- `r`: deleted edges
  set r := classesOn (compSetoid σ' τ) (· ∈ R) with hr
  have h2r : 2 * r = R.card := by
    rw [hr, two_mul_classesOn _ hsatC τ hτ hτf hcompR, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have hrF : classesOn (SameCycle.setoid φ') (· ∈ R) = r :=
    classesOn_congr _ _ hsatR' hsatC (fun x y hx => (hφ'R x y hx).trans (hcompR x y hx).symm)
  -- vertices of the new map
  have hfixed : ∀ x y, x ∈ R → SameCycle σ' x y → x = y := by
    intro x y hx h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, ← ih, hRfix x hx]
  have hXn : X.card ≤ n := by simpa using X.card_le_univ
  have hV' : numOrbits σ' = R.card + (n - X.card) := by
    unfold numOrbits
    rw [card_quotient_split (SameCycle.setoid σ') (· ∈ R) hsatR]
    congr 1
    · rw [classesOn_of_eq _ hsatR hfixed, Nat.card_eq_fintype_card, Fintype.card_coe]
    · let f : {v // v ∉ X} → G.Dart := fun v => Classical.choose (hdeg v.1 v.2)
      have hf1 : ∀ v, (f v).fst = v.1 := fun v => (Classical.choose_spec (hdeg v.1 v.2)).1
      have hf2 : ∀ v, (f v).snd ∉ X := fun v => (Classical.choose_spec (hdeg v.1 v.2)).2
      have hfR : ∀ v, f v ∉ R := by
        intro v h
        rcases mem_touchSet.mp h with h | h
        · exact v.2 (hf1 v ▸ h)
        · exact hf2 v h
      rw [classesOn_eq_card_quotient (SameCycle.setoid σ') (fun x y h => not_congr (hsatR x y h))
        f hfR ?_]
      · rw [card_quotient_of_eq _ ?_]
        · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_coe]
        · intro a b hab
          have : (f b).fst = (f a).fst := fst_of_sameCycle hfst hab
          exact Subtype.ext (by rw [← hf1 a, ← hf1 b, this])
      · intro z hz
        have hzX : z.fst ∉ X := fun h => hz (mem_touchSet.mpr (Or.inl h))
        refine ⟨⟨z.fst, hzX⟩, ?_⟩
        obtain ⟨k, hk⟩ := hσ.2 (f ⟨z.fst, hzX⟩) z (hf1 _)
        exact sameCycle_firstRet hσ' (hfR _) hz ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
  -- components of the new map
  have hc' : numComp σ' τ = r + 1 := by
    unfold numComp
    rw [card_quotient_split (compSetoid σ' τ) (· ∈ R) hsatC, ← hr]
    congr 1
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    obtain ⟨d₀, hd₀, hd₀'⟩ := hdeg v hv
    have hd₀R : d₀ ∉ R := by
      intro h; rcases mem_touchSet.mp h with h | h
      · exact hv (hd₀ ▸ h)
      · exact hd₀' h
    refine classesOn_of_all _ (fun x y h => not_congr (hsatC x y h)) (fun x y hx hy => ?_) hd₀R
    have hloc : ∀ d d' : G.Dart, d ∉ R → d' ∉ R → d.fst = d'.fst →
        d.fst ∈ (↑X : Set (Fin n))ᶜ → compSetoid σ' τ d d' := by
      intro d d' hd hd' h _
      obtain ⟨k, hk⟩ := hσ.2 d d' h
      exact setoid_of_sameCycle _ (comp_step_left σ' τ)
        (sameCycle_firstRet hσ' hd hd' ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩)
    have hxX : x.fst ∉ X := fun h => hx (mem_touchSet.mpr (Or.inl h))
    have hyX : y.fst ∉ X := fun h => hy (mem_touchSet.mpr (Or.inl h))
    exact comp_of_reachable σ' _ (fun d => d ∉ R) hloc
      (fun d h1 h2 h => by rcases mem_touchSet.mp h with h | h; exact h1 h; exact h2 h)
      (hconn.preconnected ⟨x.fst, hxX⟩ ⟨y.fst, hyX⟩) hx hy rfl rfl
  -- faces
  have hF' : numOrbits φ' = r + classesOn (SameCycle.setoid φ') (fun d => touch d ∧ d ∉ R) +
      classesOn (SameCycle.setoid φ) (fun d => ¬ touch d) := by
    unfold numOrbits
    rw [card_quotient_split (SameCycle.setoid φ') touch htouch_sat',
      classesOn_split (SameCycle.setoid φ') touch (· ∈ R) htouch_sat' hsatR']
    have e1 : (fun z => touch z ∧ z ∈ R) = (· ∈ R) :=
      funext fun z => propext ⟨And.right, fun h => ⟨⟨z, h, SameCycle.rfl⟩, h⟩⟩
    have e2 : classesOn (SameCycle.setoid φ') (fun d => ¬ touch d) =
        classesOn (SameCycle.setoid φ) (fun d => ¬ touch d) :=
      classesOn_congr _ _ (fun x y h => not_congr (htouch_sat' x y h))
        (fun x y h => not_congr (htouch_sat x y h))
        (fun x y hx => sameCycle_iff_of_agree (π := φ) (π' := φ') (A := fun d => ¬ touch d)
          (fun z hz => (hNT z hz).2.2) (fun z hz => (hNT z hz).2.1) hx)
    rw [e1, hrF, e2]
  have hF : numOrbits φ = classesOn (SameCycle.setoid φ) touch +
      classesOn (SameCycle.setoid φ) (fun d => ¬ touch d) := by
    unfold numOrbits
    exact card_quotient_split (SameCycle.setoid φ) touch htouch_sat
  have e0 : (numOrbits σ : ℤ) - numOrbits τ + numOrbits φ = 2 := h0
  have e0' : (numOrbits σ' : ℤ) - numOrbits τ + numOrbits φ' = 2 * numComp σ' τ := h0'
  refine ⟨?_, h2r⟩
  rw [hV] at e0
  rw [hV', hF', hc'] at e0'
  rw [hF] at e0
  push_cast at e0 e0'
  rw [Nat.cast_sub hXn] at e0'
  omega


/-! ### Connectivity hypotheses from graph connectivity -/

/-- Graph connectivity on `W` (outside `Y`) gives the connectivity needed by the Jordan lemmas. -/
lemma freeze_conn (σ' : Perm G.Dart) (A P : G.Dart → Prop) [DecidablePred P]
    (Y : Finset (Fin n)) (W : Set (Fin n)) (hPdef : ∀ d, P d ↔ A d ∧ d.fst ∈ Y)
    (hP : ∀ z, P (σ' z) ↔ P z) (hAτ : ∀ z, A (dartSymm G z) ↔ A z)
    (htrans : ∀ d d', A d → A d' → d.fst = d'.fst → SameCycle σ' d d')
    (hWY : ∀ w ∈ W, w ∉ Y) (hW : ∀ d : G.Dart, d.fst ∈ W → d.snd ∈ W → A d)
    (hconn : (G.induce W).Connected) {z₁ z₂ : G.Dart} (h₁ : A z₁) (h₂ : A z₂)
    (hs₁ : z₁.snd ∈ W) (hs₂ : z₂.snd ∈ W) :
    compSetoid (freeze σ' P hP) (dartSymm G) z₁ z₂ := by
  set s := compSetoid (freeze σ' P hP) (dartSymm G)
  have hloc : ∀ d d' : G.Dart, A d → A d' → d.fst = d'.fst → d.fst ∈ W → s d d' := by
    intro d d' hd hd' h hW'
    exact comp_freeze_of_sameCycle σ' _ P hP (fun hPd => hWY _ hW' ((hPdef d).mp hPd).2)
      (htrans d d' hd hd' h)
  have := comp_of_reachable (freeze σ' P hP) W A hloc hW
    (hconn.preconnected ⟨z₁.snd, hs₁⟩ ⟨z₂.snd, hs₂⟩) ((hAτ z₁).mpr h₁) ((hAτ z₂).mpr h₂) rfl rfl
  exact s.iseqv.trans (comp_step_right _ _ z₁)
    (s.iseqv.trans this (s.iseqv.symm (comp_step_right _ _ z₂)))

/-- A vertex of a connected induced subgraph with another vertex has a dart inside it. -/
lemma exists_dart_in (W : Set (Fin n)) (hconn : (G.induce W).Connected) {w w' : Fin n}
    (hw : w ∈ W) (hw' : w' ∈ W) (hne : w' ≠ w) : ∃ d : G.Dart, d.fst = w ∧ d.snd ∈ W := by
  obtain ⟨p⟩ := hconn.preconnected ⟨w, hw⟩ ⟨w', hw'⟩
  have hnil : ¬ p.Nil := fun h => hne (congrArg Subtype.val h.eq).symm
  exact ⟨⟨(w, p.snd.1), p.adj_snd hnil⟩, rfl, p.snd.2⟩

lemma sameCycle_of_rot {σ : Perm G.Dart} (hσ : IsRotation G σ) {d d' : G.Dart}
    (h : d.fst = d'.fst) : SameCycle σ d d' := by
  obtain ⟨k, hk⟩ := hσ.2 d d' h
  exact ⟨k, by rw [zpow_natCast]; exact hk⟩

/-- In the map of a planar graph that stays connected after deleting `v`, a face passes through
`v` at most once. -/
lemma face_once {σ : Perm G.Dart} (hσ : IsRotation G σ)
    (h0 : eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G)) (v : Fin n)
    (hconn : (G.induce ({v} : Set (Fin n))ᶜ).Connected) {a b : G.Dart}
    (ha : a.fst = v) (hb : b.fst = v) (hab : SameCycle (σ * dartSymm G) a b) : a = b := by
  classical
  by_contra hne
  let P : G.Dart → Prop := fun d => d.fst = v
  have hP : ∀ z, P (σ z) ↔ P z := fun z => by simp only [P, hσ.1 z]
  refine twice_contra (dartSymm G) (dartSymm_invol G) (dartSymm_ne G) σ h0 P hP hne
    (sameCycle_of_rot hσ (ha.trans hb.symm)) hab ha ?_
  intro z₁ z₂ h₁ h₂
  have hs : ∀ z : G.Dart, P z → z.snd ∈ ({v} : Set (Fin n))ᶜ := by
    intro z hz
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => z.fst_ne_snd (hz.trans h.symm)
  exact freeze_conn σ (fun _ => True) P {v} ({v} : Set (Fin n))ᶜ (fun d => by simp [P]) hP
    (fun _ => Iff.rfl) (fun d d' _ _ h => sameCycle_of_rot hσ h)
    (fun w hw => by simpa using hw) (fun _ _ _ => trivial) hconn trivial trivial
    (hs z₁ h₁) (hs z₂ h₂)

/-- The darts leaving `v`. -/
def dartsAt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Finset G.Dart :=
  Finset.univ.filter (fun d => d.fst = v)

lemma card_touchSet_singleton (v : Fin n) :
    (touchSet G {v}).card = 2 * (dartsAt G v).card := by
  have e : touchSet G {v} = dartsAt G v ∪ Finset.univ.filter (fun d : G.Dart => d.snd = v) := by
    ext d; simp [touchSet, dartsAt]
  have hdisj : Disjoint (dartsAt G v) (Finset.univ.filter (fun d : G.Dart => d.snd = v)) := by
    refine Finset.disjoint_left.mpr (fun d h1 h2 => ?_)
    simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact d.fst_ne_snd (h1.trans h2.symm)
  have hcard : (Finset.univ.filter (fun d : G.Dart => d.snd = v)).card = (dartsAt G v).card := by
    apply Finset.card_nbij' (dartSymm G) (dartSymm G)
    · intro d hd; simp only [dartsAt, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
        true_and] at hd ⊢; exact hd
    · intro d hd; simp only [dartsAt, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
        true_and] at hd ⊢; exact hd
    · intro d _; exact dartSymm_invol G d
    · intro d _; exact dartSymm_invol G d
  rw [e, Finset.card_union_of_disjoint hdisj, hcard]; ring

/-- Deleting one vertex `v` of a 5-connected planar graph merges the faces around `v` into a single
new face `C(v)`. -/
theorem one_face_vertex {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (h0 : eulerChar σ (dartSymm G) = 2) (v : Fin n) :
    ∃ σ' : Perm G.Dart, (∀ z, σ' z = firstRet σ (touchSet G {v}) z) ∧
      eulerChar σ' (dartSymm G) = 2 * numComp σ' (dartSymm G) ∧
      classesOn (SameCycle.setoid (σ' * dartSymm G))
        (fun d => (∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r d) ∧
          d ∉ touchSet G {v}) = 1 := by
  classical
  have hc1 : numComp σ (dartSymm G) = 1 := numComp_eq_one hσ hG
  have h0' : eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G) := by rw [hc1, h0]; norm_num
  obtain ⟨σ', hσ', hsph⟩ := removeSet (dartSymm G) (dartSymm_invol G) (dartSymm_ne G) σ h0'
    (touchSet G {v})
  refine ⟨σ', hσ', hsph, ?_⟩
  have hconn : (G.induce ({v} : Set (Fin n))ᶜ).Connected := hG.2 {v} (by simp)
  have hconn' : (G.induce (↑({v} : Finset (Fin n)) : Set (Fin n))ᶜ).Connected := by
    rw [Finset.coe_singleton]; exact hconn
  have hdeg : ∀ w, w ∉ ({v} : Finset (Fin n)) → ∃ d : G.Dart, d.fst = w ∧ d.snd ∉ ({v} : Finset (Fin n)) := by
    intro w hw
    have hw' : w ∈ ({v} : Set (Fin n))ᶜ := by simpa using hw
    obtain ⟨w', hw'1, hw'2⟩ : ∃ w' : Fin n, w' ≠ v ∧ w' ≠ w := by
      have hn := hG.1
      by_contra hcon; push Not at hcon
      have : (Finset.univ : Finset (Fin n)) ⊆ {v, w} := by
        intro x _; by_cases hx : x = v
        · simp [hx]
        · simp [hcon x hx]
      have := Finset.card_le_card this
      simp at this
      have := Finset.card_le_two (a := v) (b := w)
      omega
    obtain ⟨d, hd1, hd2⟩ := exists_dart_in _ hconn hw' (by simpa using hw'1) hw'2
    exact ⟨d, hd1, by simpa using hd2⟩
  obtain ⟨hk, h2r⟩ := deletion_count hσ h0 {v} hσ' hsph hconn' hdeg
    (numOrbits_rot hσ (exists_dart_of_five hG))
  -- the number of faces through `v`
  have hFt : classesOn (SameCycle.setoid (σ * dartSymm G))
      (fun d => ∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r d) = (dartsAt G v).card := by
    have hsat : ∀ x y, SameCycle (σ * dartSymm G) x y →
        ((∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r x) ↔
          (∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r y)) := fun x y h =>
      ⟨fun ⟨r, hr, hrx⟩ => ⟨r, hr, hrx.trans h⟩, fun ⟨r, hr, hry⟩ => ⟨r, hr, hry.trans h.symm⟩⟩
    rw [classesOn_eq_card_quotient (SameCycle.setoid (σ * dartSymm G)) hsat
      (fun d : (dartsAt G v) => d.1) ?_ ?_]
    · rw [card_quotient_of_eq _ ?_, Nat.card_eq_fintype_card, Fintype.card_coe]
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Subtype.ext (face_once hσ h0' v hconn ha hb hab)
    · rintro ⟨d, hd⟩
      simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact ⟨d, mem_touchSet.mpr (Or.inl (by simp [hd])), SameCycle.rfl⟩
    · rintro z ⟨r, hr, hrz⟩
      rcases mem_touchSet.mp hr with h | h
      · exact ⟨⟨r, by simpa [dartsAt] using h⟩, hrz⟩
      · refine ⟨⟨(σ * dartSymm G) r, ?_⟩, ?_⟩
        · simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Perm.mul_apply, hσ.1]; show r.snd = v; simpa using h
        · exact sameCycle_apply_left.mpr hrz
  dsimp only at hk h2r
  rw [hFt, Finset.card_singleton] at hk
  rw [card_touchSet_singleton] at h2r
  omega


/-! ### Faces are induced cycles -/

lemma pow_mod_period {D : Type*} (π : Perm D) (z : D) (k : ℕ) :
    (π ^ (k % minimalPeriod π z)) z = (π ^ k) z := by
  rw [coe_pow, coe_pow, iterate_mod_minimalPeriod_eq]

lemma pow_inj_period {D : Type*} (π : Perm D) (z : D) {i j : ℕ}
    (hi : i < minimalPeriod π z) (hj : j < minimalPeriod π z) (h : (π ^ i) z = (π ^ j) z) :
    i = j := by
  rw [coe_pow, coe_pow] at h
  exact iterate_injOn_Iio_minimalPeriod hi hj h

lemma eq_of_sameCycle_fixed {D : Type*} [Finite D] {π : Perm D} {x y : D} (hx : π x = x)
    (h : SameCycle π x y) : y = x := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hx]

/-! ### Odd holes -/

/-- `G` has an odd hole: an induced cycle of odd length at least 5. -/
def HasOddHole (G : SimpleGraph (Fin n)) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ Odd (m + 2) ∧ ∃ c : Fin (m + 2) ↪ Fin n,
    ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph (m + 2)).Adj i j

lemma fin_sub_eq_one {N : ℕ} {a b : Fin N} (h : (a - b).val = 1) :
    a.val = b.val + 1 ∨ (a.val + N = b.val + 1) := by
  rcases le_or_gt b a with hab | hab
  · left; have := Fin.coe_sub_iff_le.mpr hab; omega
  · right; have := Fin.coe_sub_iff_lt.mpr hab; omega

lemma fin_sub_of_mod {N : ℕ} (hN : 2 ≤ N) {a b : Fin N} (h : (b.val + 1) % N = a.val) :
    (a - b).val = 1 := by
  have hb := b.isLt
  rcases Nat.lt_or_ge (b.val + 1) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    have := Fin.coe_sub_iff_le.mpr (show b ≤ a by rw [Fin.le_def]; omega); omega
  · have hbN : b.val + 1 = N := by omega
    rw [hbN, Nat.mod_self] at h
    have := Fin.coe_sub_iff_lt.mpr (show a < b by rw [Fin.lt_def]; omega); omega


section FaceInduced

variable (σ' : Perm G.Dart) (A : G.Dart → Prop) [DecidablePred A] (X : Finset (Fin n))
  (hAdef : ∀ d : G.Dart, A d ↔ d.fst ∉ X ∧ d.snd ∉ X)
  (hsph : eulerChar σ' (dartSymm G) = 2 * numComp σ' (dartSymm G))
  (hfst : ∀ z, (σ' z).fst = z.fst) (hA : ∀ z, A (σ' z) ↔ A z)
  (htrans : ∀ d d', A d → A d' → d.fst = d'.fst → SameCycle σ' d d')
  (hconn : ∀ Y : Finset (Fin n), Y.card ≤ 2 → (G.induce (↑(X ∪ Y) : Set (Fin n))ᶜ).Connected)
include hAdef hsph hfst hA htrans hconn

lemma A_symm {z : G.Dart} : A (dartSymm G z) ↔ A z := by
  rw [hAdef, hAdef]; exact and_comm

lemma A_face_pow (z : G.Dart) (hz : A z) (k : ℕ) : A (((σ' * dartSymm G) ^ k) z) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply, hA]
    exact (A_symm σ' A X hAdef hsph hfst hA htrans hconn).mpr ih

lemma face_fst (w : G.Dart) : ((σ' * dartSymm G) w).fst = w.snd := by
  rw [Perm.mul_apply, hfst]; rfl

/-- Faces of the map visit each vertex at most once. -/
lemma face_inj (z₀ : G.Dart) (hz₀ : A z₀) {i j : ℕ}
    (hi : i < minimalPeriod (σ' * dartSymm G) z₀) (hj : j < minimalPeriod (σ' * dartSymm G) z₀)
    (h : (((σ' * dartSymm G) ^ i) z₀).fst = (((σ' * dartSymm G) ^ j) z₀).fst) : i = j := by
  classical
  by_contra hij
  set φ := σ' * dartSymm G
  set a := (φ ^ i) z₀
  set b := (φ ^ j) z₀
  have haA := A_face_pow σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ i
  have hbA := A_face_pow σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ j
  have hab : a ≠ b := fun e => hij (pow_inj_period φ z₀ hi hj e)
  have hface : SameCycle φ a b :=
    (show SameCycle φ z₀ a from ⟨i, by simp [a]⟩).symm.trans ⟨j, by simp [b]⟩
  let x := a.fst
  let P : G.Dart → Prop := fun d => A d ∧ d.fst ∈ ({x} : Finset (Fin n))
  have hP : ∀ z, P (σ' z) ↔ P z := fun z => by simp only [P, hA, hfst]
  refine twice_contra (dartSymm G) (dartSymm_invol G) (dartSymm_ne G) σ' hsph P hP hab
    (htrans a b haA hbA h) hface ⟨haA, by simp [x]⟩ ?_
  intro z₁ z₂ h₁ h₂
  have hs : ∀ z : G.Dart, P z → z.snd ∈ (↑(X ∪ {x}) : Set (Fin n))ᶜ := by
    intro z hz
    have h1 := ((hAdef z).mp hz.1).2
    have h2 : z.fst = x := by simpa using hz.2
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_union,
      Finset.mem_coe, Set.mem_singleton_iff, not_or]
    exact ⟨h1, fun e => z.fst_ne_snd (h2.trans e.symm)⟩
  exact freeze_conn σ' A P {x} _ (fun d => Iff.rfl) hP
    (fun z => A_symm σ' A X hAdef hsph hfst hA htrans hconn) htrans
    (fun w hw => by simp at hw; simpa using hw.1)
    (fun d h1 h2 => by
      rw [hAdef]; simp only [Finset.coe_union, Set.mem_compl_iff, Set.mem_union,
        Finset.mem_coe, not_or] at h1 h2; exact ⟨h1.1, h2.1⟩)
    (hconn {x} (by simp)) h₁.1 h₂.1 (hs z₁ h₁) (hs z₂ h₂)

/-- Faces of the map have no chords: adjacent vertices of a face are consecutive on it. -/
lemma face_chordless (z₀ : G.Dart) (hz₀ : A z₀) {i j : ℕ}
    (hi : i < minimalPeriod (σ' * dartSymm G) z₀) (hj : j < minimalPeriod (σ' * dartSymm G) z₀)
    (hadj : G.Adj (((σ' * dartSymm G) ^ i) z₀).fst (((σ' * dartSymm G) ^ j) z₀).fst) :
    (i + 1) % minimalPeriod (σ' * dartSymm G) z₀ = j ∨
      (j + 1) % minimalPeriod (σ' * dartSymm G) z₀ = i := by
  classical
  by_contra hnc
  push Not at hnc
  set φ := σ' * dartSymm G
  set τ := dartSymm G
  set L := minimalPeriod φ z₀
  have hL : 0 < L := minimalPeriod_pos' φ z₀
  have hinj : ∀ {p q : ℕ}, p < L → q < L → ((φ ^ p) z₀).fst = ((φ ^ q) z₀).fst → p = q :=
    fun hp hq h => face_inj σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ hp hq h
  have hAτ : ∀ z, A (τ z) ↔ A z := fun z => A_symm σ' A X hAdef hsph hfst hA htrans hconn
  set a := (φ ^ i) z₀
  set b := (φ ^ j) z₀
  have haA : A a := A_face_pow σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ i
  have hbA : A b := A_face_pow σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ j
  set x := a.fst
  set y := b.fst
  have hxy : x ≠ y := fun h => by
    have := hinj hi hj h; subst this; exact G.irrefl hadj
  let e : G.Dart := ⟨(x, y), hadj⟩
  have heA : A e := (hAdef e).mpr ⟨((hAdef a).mp haA).1, ((hAdef b).mp hbA).1⟩
  have hface : SameCycle φ a b :=
    (show SameCycle φ z₀ a from ⟨i, by simp [a]⟩).symm.trans ⟨j, by simp [b]⟩
  have hσc : ¬ SameCycle σ' a b := fun h => hxy (fst_of_sameCycle hfst h).symm
  have he₁ : SameCycle σ' a e := htrans a e haA heA rfl
  have he₂ : SameCycle σ' b (τ e) := htrans b (τ e) hbA ((hAτ e).mpr heA) rfl
  -- a dart of the face is `(φ ^ m) z₀` with `m < L`
  have hpos : ∀ w, SameCycle φ a w → ∃ m < L, (φ ^ m) z₀ = w := by
    intro w hw
    obtain ⟨m, hm⟩ := ((show SameCycle φ z₀ a from ⟨i, by simp [a]⟩).trans hw).exists_nat_pow_eq
    exact ⟨m % L, Nat.mod_lt _ hL, by rw [pow_mod_period, hm]⟩
  have hnext : ∀ m, ((φ ^ m) z₀).snd = ((φ ^ ((m + 1) % L)) z₀).fst := by
    intro m
    rw [pow_mod_period, pow_succ', Perm.mul_apply, face_fst σ' A X hAdef hsph hfst hA htrans hconn]
  have hef : ¬ SameCycle φ a e := by
    intro h
    obtain ⟨m, hm, hme⟩ := hpos e h
    have hmi : m = i := hinj hm hi (by rw [hme])
    subst hmi
    exact hnc.1 (hinj (Nat.mod_lt _ hL) hj (by rw [← hnext, hme]))
  have hef' : ¬ SameCycle φ a (τ e) := by
    intro h
    obtain ⟨m, hm, hme⟩ := hpos (τ e) h
    have hmj : m = j := hinj hm hj (by rw [hme]; rfl)
    subst hmj
    exact hnc.2 (hinj (Nat.mod_lt _ hL) hi (by rw [← hnext, hme]; rfl))
  have hde : σ' e ≠ e := by
    intro h
    have := eq_of_sameCycle_fixed h he₁.symm
    exact hef (this ▸ SameCycle.rfl)
  -- `e` is not a bridge
  have hbr : ¬ SameCycle φ e (τ e) := by
    intro h
    let P : G.Dart → Prop := fun d => A d ∧ d.fst ∈ ({x} : Finset (Fin n))
    have hP : ∀ z, P (σ' z) ↔ P z := fun z => by simp only [P, hA, hfst]
    have hPe : P e := ⟨heA, by simp [e]⟩
    have hPe' : P (σ' e) := (hP e).mpr hPe
    have hagree : ∀ z, ¬ P z → (swap e (σ' e) * σ') z = σ' z := by
      intro z hz
      have hz' : ¬ P (σ' z) := by rwa [hP]
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h' => hz' (by rw [h']; exact hPe))
        (fun h' => hz' (by rw [h']; exact hPe'))]
    have hs : ∀ z : G.Dart, P z → z.snd ∈ (↑(X ∪ {x}) : Set (Fin n))ᶜ := by
      intro z hz
      have h1 := ((hAdef z).mp hz.1).2
      have h2 : z.fst = x := by simpa using hz.2
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_union,
        Finset.mem_coe, Set.mem_singleton_iff, not_or]
      exact ⟨h1, fun e' => z.fst_ne_snd (h2.trans e'.symm)⟩
    have hcomp := comp_freeze_le σ' (swap e (σ' e) * σ') τ P hP hagree
      (freeze_conn σ' A P {x} _ (fun d => Iff.rfl) hP hAτ htrans
        (fun w hw => by simp at hw; simpa using hw.1)
        (fun d h1 h2 => by
          rw [hAdef]; simp only [Finset.coe_union, Set.mem_compl_iff, Set.mem_union,
            Finset.mem_coe, not_or] at h1 h2; exact ⟨h1.1, h2.1⟩)
        (hconn {x} (by simp)) heA hPe'.1 (hs e hPe) (hs _ hPe'))
    have hrem := (removal_sphere τ (dartSymm_invol G) (dartSymm_ne G) σ' hde hsph).2
    have : SameCycle φ e (σ' e) :=
      h.trans ⟨1, by simp [φ, τ, dartSymm_invol]⟩
    exact hrem.mp this hcomp
  -- the chord contradicts the Jordan lemma
  let P₂ : G.Dart → Prop := fun d => A d ∧ d.fst ∈ ({x, y} : Finset (Fin n))
  have hP₂ : ∀ z, P₂ (σ' z) ↔ P₂ z := fun z => by simp only [P₂, hA, hfst]
  refine chord_contra τ (dartSymm_invol G) (dartSymm_ne G) σ' hsph P₂ hP₂ hface hσc he₁ he₂
    hef hef' hbr hde ⟨haA, by simp [x]⟩ ⟨hbA, by simp [y]⟩ ?_
  intro z₁ z₂ h₁ h₂ n₁ n₁' n₂ n₂'
  have hs : ∀ z : G.Dart, P₂ z → z ≠ e → z ≠ τ e → z.snd ∈ (↑(X ∪ {x, y}) : Set (Fin n))ᶜ := by
    intro z hz hze hzτ
    have h1 := ((hAdef z).mp hz.1).2
    have h2 : z.fst = x ∨ z.fst = y := by simpa using hz.2
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_union, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨h1, fun h3 => ?_, fun h3 => ?_⟩
    · rcases h2 with h2 | h2
      · exact z.fst_ne_snd (h2.trans h3.symm)
      · exact hzτ (Dart.ext _ _ (Prod.ext (by rw [h2]; try rfl) (by rw [h3]; try rfl)))
    · rcases h2 with h2 | h2
      · exact hze (Dart.ext _ _ (Prod.ext (by rw [h2]; try rfl) (by rw [h3]; try rfl)))
      · exact z.fst_ne_snd (h2.trans h3.symm)
  have hcard : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  exact freeze_conn σ' A P₂ {x, y} _ (fun d => Iff.rfl) hP₂ hAτ htrans
    (fun w hw => by simp at hw; simp [hw.1, hw.2.1])
    (fun d h1 h2 => by
      rw [hAdef]; simp only [Finset.coe_union, Set.mem_compl_iff, Set.mem_union,
        Finset.mem_coe, not_or] at h1 h2; exact ⟨h1.1, h2.1⟩)
    (hconn {x, y} hcard) h₁.1 h₂.1 (hs z₁ h₁ n₁ n₁') (hs z₂ h₂ n₂ n₂')

/-- A face of odd length at least 5 is an odd hole. -/
theorem face_hole (z₀ : G.Dart) (hz₀ : A z₀) (hodd : Odd (minimalPeriod (σ' * dartSymm G) z₀))
    (h5 : 5 ≤ minimalPeriod (σ' * dartSymm G) z₀) : HasOddHole G := by
  set φ := σ' * dartSymm G
  set L := minimalPeriod φ z₀ with hLdef
  obtain ⟨m, hm⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hinj : ∀ {p q : ℕ}, p < L → q < L → ((φ ^ p) z₀).fst = ((φ ^ q) z₀).fst → p = q :=
    fun hp hq h => face_inj σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ hp hq h
  have hcons : ∀ k, G.Adj ((φ ^ k) z₀).fst ((φ ^ ((k + 1) % L)) z₀).fst := by
    intro k
    have : ((φ ^ k) z₀).snd = ((φ ^ ((k + 1) % L)) z₀).fst := by
      rw [pow_mod_period, pow_succ', Perm.mul_apply,
        face_fst σ' A X hAdef hsph hfst hA htrans hconn]
    rw [← this]; exact ((φ ^ k) z₀).adj
  refine ⟨m, by omega, hm ▸ hodd, ⟨fun i => ((φ ^ i.val) z₀).fst, fun i j h => ?_⟩, ?_⟩
  · exact Fin.ext (hinj (by have := i.isLt; omega) (by have := j.isLt; omega) h)
  · intro i j
    show G.Adj ((φ ^ i.val) z₀).fst ((φ ^ j.val) z₀).fst ↔ _
    rw [cycleGraph_adj']
    have hi : i.val < L := by have := i.isLt; omega
    have hj : j.val < L := by have := j.isLt; omega
    constructor
    · intro hadj
      rcases face_chordless σ' A X hAdef hsph hfst hA htrans hconn z₀ hz₀ hi hj hadj with h | h
      · right; exact fin_sub_of_mod (by omega) (by rw [← hLdef, hm] at h; exact h)
      · left; exact fin_sub_of_mod (by omega) (by rw [← hLdef, hm] at h; exact h)
    · rintro (h | h)
      · have hc := hcons j.val
        rcases fin_sub_eq_one h with h' | h'
        · rw [Nat.mod_eq_of_lt (by omega), ← h'] at hc; exact hc.symm
        · rw [show j.val + 1 = L by omega, Nat.mod_self] at hc
          rw [show i.val = 0 by omega]; exact hc.symm
      · have hc := hcons i.val
        rcases fin_sub_eq_one h with h' | h'
        · rw [Nat.mod_eq_of_lt (by omega), ← h'] at hc; exact hc
        · rw [show i.val + 1 = L by omega, Nat.mod_self] at hc
          rw [show j.val = 0 by omega]; exact hc

end FaceInduced


/-- The map with the vertices of `X` deleted satisfies the local hypotheses of `face_hole`. -/
lemma firstRet_hyps {σ σ' : Perm G.Dart} (hσ : IsRotation G σ) (X : Finset (Fin n))
    (hσ' : ∀ z, σ' z = firstRet σ (touchSet G X) z) :
    (∀ d : G.Dart, d ∉ touchSet G X ↔ d.fst ∉ X ∧ d.snd ∉ X) ∧
    (∀ z, (σ' z).fst = z.fst) ∧ (∀ z, σ' z ∉ touchSet G X ↔ z ∉ touchSet G X) ∧
    (∀ d d', d ∉ touchSet G X → d' ∉ touchSet G X → d.fst = d'.fst → SameCycle σ' d d') := by
  refine ⟨fun d => by rw [mem_touchSet, not_or], fun z => ?_, fun z => ?_,
    fun d d' hd hd' h => sameCycle_firstRet hσ' hd hd' (sameCycle_of_rot hσ h)⟩
  · by_cases hz : z ∈ touchSet G X
    · rw [firstRet_mem hσ' hz]
    · obtain ⟨k, -, -, -, hfr⟩ := firstRet_spec (σ := σ) hz
      rw [hσ', hfr, fst_pow hσ.1]
  · by_cases hz : z ∈ touchSet G X
    · rw [firstRet_mem hσ' hz]
    · exact iff_of_true (firstRet_not_mem hσ' hz) hz

/-- With nothing deleted, the first-return rotation is the rotation itself. -/
lemma firstRet_empty (σ : Perm G.Dart) (z : G.Dart) : firstRet σ (touchSet G ∅) z = σ z := by
  have h : touchSet G (∅ : Finset (Fin n)) = ∅ := by ext d; simp [touchSet]
  rw [h, firstRet_eq (by simp) one_pos (by simp) (fun j hj hj1 => by omega), pow_one]


/-- Connectivity after deleting at most four vertices. -/
lemma conn_of_five (hG : IsFiveConnected G) {X : Finset (Fin n)} (hX : X.card ≤ 2) :
    ∀ Y : Finset (Fin n), Y.card ≤ 2 → (G.induce (↑(X ∪ Y) : Set (Fin n))ᶜ).Connected := by
  intro Y hY
  apply hG.2
  rw [Set.ncard_coe_finset]
  have := Finset.card_union_le X Y
  omega


end Deletion

/-- The size of a cycle is the minimal period. -/
lemma card_sameCycle {D : Type*} [Finite D] (π : Perm D) (z : D) :
    Nat.card {w // SameCycle π z w} = minimalPeriod π z := by
  have hp : 0 < minimalPeriod π z := by
    classical
    have := Fintype.ofFinite D
    exact minimalPeriod_pos' π z
  let f : Fin (minimalPeriod π z) → {w // SameCycle π z w} :=
    fun i => ⟨(π ^ i.val) z, ⟨i.val, by simp⟩⟩
  have hf : Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (pow_inj_period π z i.2 j.2 (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      obtain ⟨k, rfl⟩ := hw.exists_nat_pow_eq
      exact ⟨⟨k % minimalPeriod π z, Nat.mod_lt _ hp⟩, Subtype.ext (pow_mod_period π z k)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

section Touch

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The darts of the faces through `v` are the disjoint union of the faces of the darts at `v`. -/
lemma card_touch {σ : Perm G.Dart} (hσ : IsRotation G σ) (v : Fin n)
    (hface : ∀ a b : G.Dart, a.fst = v → b.fst = v → SameCycle (σ * dartSymm G) a b → a = b) :
    Nat.card {w // ∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r w} =
      ∑ d ∈ dartsAt G v, minimalPeriod (σ * dartSymm G) d := by
  classical
  set φ := σ * dartSymm G
  have hat : ∀ d, d ∈ dartsAt G v ↔ d.fst = v := fun d => by simp [dartsAt]
  let g : (Σ d : dartsAt G v, {w // SameCycle φ d.1 w}) →
      {w // ∃ r ∈ touchSet G {v}, SameCycle φ r w} :=
    fun p => ⟨p.2.1, p.1.1, mem_touchSet.mpr (Or.inl (by simpa using (hat _).mp p.1.2)), p.2.2⟩
  have hg : Bijective g := by
    constructor
    · rintro ⟨⟨d, hd⟩, ⟨w, hw⟩⟩ ⟨⟨d', hd'⟩, ⟨w', hw'⟩⟩ h
      have hww : w = w' := congrArg Subtype.val h
      subst hww
      have : d = d' := hface d d' ((hat d).mp hd) ((hat d').mp hd') (hw.trans hw'.symm)
      subst this
      rfl
    · rintro ⟨w, r, hr, hrw⟩
      rcases mem_touchSet.mp hr with h | h
      · exact ⟨⟨⟨r, (hat r).mpr (by simpa using h)⟩, ⟨w, hrw⟩⟩, rfl⟩
      · refine ⟨⟨⟨φ r, (hat _).mpr ?_⟩, ⟨w, sameCycle_apply_left.mpr hrw⟩⟩, rfl⟩
        rw [Perm.mul_apply, hσ.1]; show r.snd = v; simpa using h
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma]
  rw [← Finset.sum_coe_sort (dartsAt G v)]
  exact Finset.sum_congr rfl (fun d _ => card_sameCycle φ d.1)

end Touch

/-- Inside a saturated set with one class, all elements are related. -/
lemma rel_of_classesOn_one {β : Type*} [Finite β] (s : Setoid β) {A : β → Prop}
    (h1 : classesOn s A = 1) {x y : β} (hx : A x) (hy : A y) : s x y := by
  unfold classesOn at h1
  have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
  have := hsub.elim ⟨Quotient.mk s x, x, rfl, hx⟩ ⟨Quotient.mk s y, y, rfl, hy⟩
  exact Quotient.exact (congrArg Subtype.val this)

/-- A saturated set with one class of `SameCycle π` is the cycle of any of its elements, so its
size is the period. -/
lemma period_of_classesOn_one {β : Type*} [Finite β] (π : Perm β) {A : β → Prop}
    (hA : ∀ x y, SameCycle π x y → (A x ↔ A y))
    (h1 : classesOn (SameCycle.setoid π) A = 1) {z₀ : β} (hz₀ : A z₀) :
    minimalPeriod π z₀ = Nat.card {w // A w} := by
  rw [← card_sameCycle]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun w =>
    ⟨fun h => (hA _ _ h).mp hz₀, fun h => rel_of_classesOn_one (SameCycle.setoid π) h1 hz₀ h⟩))

section CV

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The darts on faces touching the deleted set, minus the deleted darts, form a union of faces of
the new map. -/
lemma touch_sat_firstRet {σ σ' : Perm G.Dart} (hσ : IsRotation G σ) (X : Finset (Fin n))
    (hσ' : ∀ z, σ' z = firstRet σ (touchSet G X) z) (x y : G.Dart)
    (h : SameCycle (σ' * dartSymm G) x y) :
    ((∃ r ∈ touchSet G X, SameCycle (σ * dartSymm G) r x) ∧ x ∉ touchSet G X) ↔
    ((∃ r ∈ touchSet G X, SameCycle (σ * dartSymm G) r y) ∧ y ∉ touchSet G X) := by
  set R := touchSet G X
  set τ := dartSymm G
  set touch : G.Dart → Prop := fun d => ∃ r ∈ R, SameCycle (σ * τ) r d with htouch
  have hτ : ∀ d, τ (τ d) = d := dartSymm_invol G
  have hRτ : ∀ d, τ d ∈ R ↔ d ∈ R := fun d => symm_mem_touchSet
  have hRfix : ∀ z, z ∈ R → σ' z = z := fun z hz => firstRet_mem hσ' hz
  have hRinv : ∀ z, σ' z ∈ R ↔ z ∈ R := by
    intro z
    by_cases hz : z ∈ R
    · rw [hRfix z hz]
    · exact iff_of_false (firstRet_not_mem hσ' hz) hz
  set φ := σ * τ with hφ
  set φ' := σ' * τ with hφ'
  have step : ∀ y, SameCycle φ y (φ y) := fun y => sameCycle_apply_right.mpr SameCycle.rfl
  have hNT : ∀ x, ¬ touch x → x ∉ R ∧ φ' x = φ x ∧ ¬ touch (φ x) := by
    intro x hx
    have hxR : x ∉ R := fun h => hx ⟨x, h, SameCycle.rfl⟩
    have hφx : φ x ∉ R := fun h => hx ⟨φ x, h, (step x).symm⟩
    have hτx : τ x ∉ R := fun h => hxR ((hRτ x).mp h)
    refine ⟨hxR, ?_, ?_⟩
    · show σ' (τ x) = σ (τ x)
      rw [hσ', firstRet_eq hτx one_pos (by rw [pow_one]; exact hφx) (fun j hj hj1 => by omega),
        pow_one]
    · rintro ⟨r, hr, hrx⟩
      exact hx ⟨r, hr, hrx.trans (step x).symm⟩
  have hT : ∀ x, touch x → touch (φ' x) := by
    intro x hx
    by_cases hxR : x ∈ R
    · have : φ' x = τ x := hRfix _ ((hRτ x).mpr hxR)
      rw [this]
      exact ⟨τ x, (hRτ x).mpr hxR, SameCycle.rfl⟩
    have hτx : τ x ∉ R := fun h => hxR ((hRτ x).mp h)
    obtain ⟨k, hk, hkR, hmin, hfr⟩ := firstRet_spec (σ := σ) hτx
    have hφ'x : φ' x = (σ ^ k) (τ x) := by
      show σ' (τ x) = _; rw [hσ', hfr]
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · obtain rfl : k = 1 := by omega
      obtain ⟨r, hr, hrx⟩ := hx
      exact ⟨r, hr, hrx.trans ⟨1, by rw [hφ'x]; simp [hφ]⟩⟩
    · have hr := hmin (k - 1) (by omega) (by omega)
      refine ⟨τ ((σ ^ (k - 1)) (τ x)), (hRτ _).mpr hr, ⟨1, ?_⟩⟩
      rw [hφ'x, zpow_one, Perm.mul_apply, hτ, ← Perm.mul_apply σ, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hP : ∀ z, touch (φ' z) ↔ touch z := by
    intro z
    refine ⟨fun h => ?_, hT z⟩
    by_contra hz
    rw [(hNT z hz).2.1] at h
    exact (hNT z hz).2.2 h
  have hPR : ∀ z, φ' z ∈ R ↔ z ∈ R := by
    intro z
    show σ' (τ z) ∈ R ↔ z ∈ R
    rw [hRinv, hRτ]
  have hQ : ∀ z, (touch (φ' z) ∧ φ' z ∉ R) ↔ (touch z ∧ z ∉ R) := fun z =>
    and_congr (hP z) (not_congr (hPR z))
  exact ⟨fun hx => pred_of_sameCycle (P := fun z => touch z ∧ z ∉ R) hQ hx h,
    fun hy => pred_of_sameCycle (P := fun z => touch z ∧ z ∉ R) hQ hy h.symm⟩

/-- The length of the new face `C(v)`: the sum of the lengths of the faces at `v`, minus
`2 deg v`. -/
theorem cv_period {σ σ' : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (h0 : eulerChar σ (dartSymm G) = 2) (v : Fin n)
    (hσ' : ∀ z, σ' z = firstRet σ (touchSet G {v}) z)
    (h1 : classesOn (SameCycle.setoid (σ' * dartSymm G))
        (fun d => (∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r d) ∧
          d ∉ touchSet G {v}) = 1)
    {z₀ : G.Dart} (hz₀ : (∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r z₀) ∧
          z₀ ∉ touchSet G {v}) :
    minimalPeriod (σ' * dartSymm G) z₀ + 2 * (dartsAt G v).card =
      ∑ d ∈ dartsAt G v, minimalPeriod (σ * dartSymm G) d := by
  classical
  have hc1 : numComp σ (dartSymm G) = 1 := numComp_eq_one hσ hG
  have h0' : eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G) := by rw [hc1, h0]; norm_num
  have hconn : (G.induce ({v} : Set (Fin n))ᶜ).Connected := hG.2 {v} (by simp)
  rw [period_of_classesOn_one _ (touch_sat_firstRet hσ {v} hσ') h1 hz₀,
    ← card_touch hσ v (fun a b ha hb hab => face_once hσ h0' v hconn ha hb hab),
    ← card_touchSet_singleton]
  set R := touchSet G {v}
  set T : G.Dart → Prop := fun d => ∃ r ∈ R, SameCycle (σ * dartSymm G) r d
  have hRT : ∀ d, d ∈ R → T d := fun d hd => ⟨d, hd, SameCycle.rfl⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter T)
    (fun d => d ∉ R), Finset.filter_filter]
  congr 1
  rw [Finset.filter_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨fun h => ⟨hRT d h, h⟩, fun h => h.2⟩

end CV

section Lemma2

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- In a 5-connected graph every vertex has degree at least 5. -/
lemma five_le_deg (hG : IsFiveConnected G) (v : Fin n) : 5 ≤ (dartsAt G v).card := by
  classical
  by_contra hlt
  push Not at hlt
  set S : Finset (Fin n) := (dartsAt G v).image (fun d => d.snd)
  have hS : S.card ≤ 4 := (Finset.card_image_le).trans (by omega)
  have hconn := hG.2 (↑S) (by rw [Set.ncard_coe_finset]; omega)
  have hvS : v ∉ S := by
    simp only [S, Finset.mem_image, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨d, hd, hdv⟩
    exact d.fst_ne_snd (hd.trans hdv.symm)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert v S := by
    by_contra h; push Not at h
    have : (Finset.univ : Finset (Fin n)) ⊆ insert v S := fun x _ => h x
    have := Finset.card_le_card this
    have := Finset.card_insert_le v S
    simp at *
    have := hG.1
    omega
  rw [Finset.mem_insert, not_or] at hw
  obtain ⟨d, hd1, hd2⟩ := exists_dart_in _ hconn (show v ∈ (↑S : Set (Fin n))ᶜ by simpa using hvS)
    (show w ∈ (↑S : Set (Fin n))ᶜ by simpa using hw.2) hw.1
  apply hd2
  simp only [Finset.mem_coe, S, Finset.mem_image]
  exact ⟨d, by simp [dartsAt, hd1], rfl⟩

/-- A rotation at vertices of degree at least 2 has no fixed points. -/
lemma rot_ne_self {σ : Perm G.Dart} (hσ : IsRotation G σ) (hdeg : ∀ v, 2 ≤ (dartsAt G v).card)
    (x : G.Dart) : σ x ≠ x := by
  intro hx
  have hsub : dartsAt G x.fst ⊆ {x} := by
    intro y hy
    simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.mem_singleton]
    exact eq_of_sameCycle_fixed hx (sameCycle_of_rot hσ hy.symm)
  have := Finset.card_le_card hsub
  have := hdeg x.fst
  simp at *
  omega

/-- Faces have length at least 3. -/
lemma three_le_period {σ : Perm G.Dart} (hσ : IsRotation G σ)
    (hdeg : ∀ v, 2 ≤ (dartsAt G v).card) (d : G.Dart) :
    3 ≤ minimalPeriod (σ * dartSymm G) d := by
  set φ := σ * dartSymm G
  have hfφ : ∀ z, (φ z).fst = z.snd := fun z => by
    show (σ (dartSymm G z)).fst = z.snd
    rw [hσ.1]; rfl
  have hp := minimalPeriod_pos' φ d
  have hper : (φ ^ minimalPeriod φ d) d = d := by rw [coe_pow]; exact iterate_minimalPeriod
  by_contra hlt
  push Not at hlt
  rcases (show minimalPeriod φ d = 1 ∨ minimalPeriod φ d = 2 by omega) with h | h
  · rw [h, pow_one] at hper
    have := hfφ d
    rw [hper] at this
    exact d.fst_ne_snd this
  · rw [h, pow_two, Perm.mul_apply] at hper
    have h1 := hfφ d
    have h2 := hfφ (φ d)
    rw [hper] at h2
    have he : φ d = dartSymm G d := by
      apply Dart.ext
      apply Prod.ext
      · exact h1
      · exact h2.symm
    exact rot_ne_self hσ hdeg (dartSymm G d) he

/-- Lemma 2: with no odd hole, the lengths of the faces at a vertex add up to an even number
(so the number of triangles at each vertex is even). -/
theorem sum_even {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (h0 : eulerChar σ (dartSymm G) = 2) (hno : ¬ HasOddHole G) (v : Fin n) :
    Even (∑ d ∈ dartsAt G v, minimalPeriod (σ * dartSymm G) d) := by
  classical
  obtain ⟨σ', hσ', hsph, h1⟩ := one_face_vertex hσ hG h0 v
  have hne : 0 < classesOn (SameCycle.setoid (σ' * dartSymm G))
      (fun d => (∃ r ∈ touchSet G {v}, SameCycle (σ * dartSymm G) r d) ∧
        d ∉ touchSet G {v}) := by rw [h1]; exact one_pos
  unfold classesOn at hne
  obtain ⟨⟨q, z₀, -, hz₀⟩⟩ := (Nat.card_pos_iff.mp hne).1
  have hcv := cv_period hσ hG h0 v hσ' h1 hz₀
  have hdeg5 := five_le_deg hG v
  have h3 := three_le_period hσ (fun w => by have := five_le_deg hG w; omega)
  have hsum : (dartsAt G v).card • 3 ≤ ∑ d ∈ dartsAt G v, minimalPeriod (σ * dartSymm G) d :=
    Finset.card_nsmul_le_sum _ _ _ (fun d _ => h3 d)
  rw [smul_eq_mul] at hsum
  by_contra hodd
  rw [Nat.not_even_iff_odd, ← hcv] at hodd
  have hPodd := (Nat.odd_add.mp hodd).mpr (even_two_mul _)
  obtain ⟨hAdef, hfst, hA, htrans⟩ := firstRet_hyps hσ {v} hσ'
  exact hno (face_hole σ' (fun d => d ∉ touchSet G {v}) {v} hAdef hsph hfst hA htrans
    (conn_of_five hG (by simp)) z₀ hz₀.2 hPodd (by omega))

end Lemma2

section Lemma3

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The original map satisfies the hypotheses of `FaceInduced` (with nothing deleted). -/
lemma base_hyps {σ : Perm G.Dart} (hσ : IsRotation G σ) :
    (∀ d : G.Dart, d ∉ touchSet G ∅ ↔ d.fst ∉ (∅ : Finset (Fin n)) ∧ d.snd ∉ (∅ : Finset (Fin n))) ∧
    (∀ z, (σ z).fst = z.fst) ∧ (∀ z, σ z ∉ touchSet G ∅ ↔ z ∉ touchSet G ∅) ∧
    (∀ d d', d ∉ touchSet G ∅ → d' ∉ touchSet G ∅ → d.fst = d'.fst → SameCycle σ d d') :=
  firstRet_hyps hσ ∅ (fun z => (firstRet_empty σ z).symm)

lemma not_mem_touchSet_empty (d : G.Dart) : d ∉ touchSet G ∅ := by
  simp [touchSet]

/-- With no odd hole, a face of odd length is a triangle. -/
lemma odd_face_three {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (h0 : eulerChar σ (dartSymm G) = 2) (hno : ¬ HasOddHole G) (d : G.Dart)
    (hodd : Odd (minimalPeriod (σ * dartSymm G) d)) : minimalPeriod (σ * dartSymm G) d = 3 := by
  classical
  have hc1 : numComp σ (dartSymm G) = 1 := numComp_eq_one hσ hG
  have h0' : eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G) := by rw [hc1, h0]; norm_num
  have h3 := three_le_period hσ (fun w => by have := five_le_deg hG w; omega) d
  obtain ⟨hAdef, hfst, hA, htrans⟩ := base_hyps hσ
  by_contra hne
  have h5 : 5 ≤ minimalPeriod (σ * dartSymm G) d := by
    obtain ⟨k, hk⟩ := hodd; omega
  exact hno (face_hole σ (fun d => d ∉ touchSet G ∅) ∅ hAdef h0' hfst hA htrans
    (conn_of_five hG (by simp)) d (not_mem_touchSet_empty d) hodd h5)

/-- A face through both ends of an edge `d = (u, v)` is the face of `d` or of its reverse. -/
lemma both_ends {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (h0 : eulerChar σ (dartSymm G) = 2) (d a b : G.Dart) (ha : a.fst = d.fst) (hb : b.fst = d.snd)
    (hab : SameCycle (σ * dartSymm G) a b) : a = d ∨ b = dartSymm G d := by
  classical
  have hc1 : numComp σ (dartSymm G) = 1 := numComp_eq_one hσ hG
  have h0' : eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G) := by rw [hc1, h0]; norm_num
  obtain ⟨hAdef, hfst, hA, htrans⟩ := base_hyps hσ
  have hconn := conn_of_five hG (X := ∅) (by simp)
  set φ := σ * dartSymm G
  set L := minimalPeriod φ a
  have hL := minimalPeriod_pos' φ a
  obtain ⟨k, hk⟩ := hab.exists_nat_pow_eq
  have hj : k % L < L := Nat.mod_lt _ hL
  have hbj : (φ ^ (k % L)) a = b := by rw [pow_mod_period]; exact hk
  have hadj : G.Adj ((φ ^ 0) a).fst ((φ ^ (k % L)) a).fst := by
    rw [hbj, pow_zero, Perm.one_apply, ha, hb]; exact d.adj
  have hff : ∀ w, (φ w).fst = w.snd :=
    face_fst σ (fun d => d ∉ touchSet G ∅) ∅ hAdef h0' hfst hA htrans hconn
  rcases face_chordless σ (fun d => d ∉ touchSet G ∅) ∅ hAdef h0' hfst hA htrans hconn a
    (not_mem_touchSet_empty a) hL hj hadj with h | h
  · left
    have h1 : (φ ^ ((0 + 1) % L)) a = (φ ^ (0 + 1)) a := pow_mod_period φ a _
    rw [h, hbj, zero_add, pow_one] at h1
    have hs : a.snd = d.snd := by rw [← hff a, ← h1, hb]
    apply Dart.ext; apply Prod.ext
    · exact ha
    · exact hs
  · right
    have h1 : (φ ^ ((k % L + 1) % L)) a = (φ ^ (k % L + 1)) a := pow_mod_period φ a _
    rw [h, pow_zero, Perm.one_apply, pow_succ', Perm.mul_apply, hbj] at h1
    have hs : b.snd = d.fst := by rw [← hff b, ← h1, ha]
    apply Dart.ext; apply Prod.ext
    · exact hb
    · exact hs

/-- Faces counted by representatives: if no two representatives share a face, the union of their
faces has as many darts as the sum of the face lengths. -/
lemma card_touch_gen {D : Type*} [Fintype D] (φ : Perm D) {γ : Type*} [Fintype γ] (f : γ → D)
    (hinj : ∀ a b, SameCycle φ (f a) (f b) → a = b) :
    Nat.card {w // ∃ c, SameCycle φ (f c) w} = ∑ c, minimalPeriod φ (f c) := by
  classical
  let g : (Σ c : γ, {w // SameCycle φ (f c) w}) → {w // ∃ c, SameCycle φ (f c) w} :=
    fun p => ⟨p.2.1, p.1, p.2.2⟩
  have hg : Bijective g := by
    constructor
    · rintro ⟨c, ⟨w, hw⟩⟩ ⟨c', ⟨w', hw'⟩⟩ h
      have hww : w = w' := congrArg Subtype.val h
      subst hww
      have : c = c' := hinj c c' (hw.trans hw'.symm)
      subst this
      rfl
    · rintro ⟨w, c, hc⟩
      exact ⟨⟨c, ⟨w, hc⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun c _ => card_sameCycle φ (f c))

/-- ... and as many faces as representatives. -/
lemma classes_gen {D : Type*} [Finite D] (φ : Perm D) {γ : Type*} [Fintype γ] (f : γ → D)
    (hinj : ∀ a b, SameCycle φ (f a) (f b) → a = b) :
    classesOn (SameCycle.setoid φ) (fun w => ∃ c, SameCycle φ (f c) w) = Fintype.card γ := by
  have hsat : ∀ x y, SameCycle φ x y → ((∃ c, SameCycle φ (f c) x) ↔ (∃ c, SameCycle φ (f c) y)) :=
    fun x y h => ⟨fun ⟨c, hc⟩ => ⟨c, hc.trans h⟩, fun ⟨c, hc⟩ => ⟨c, hc.trans h.symm⟩⟩
  rw [classesOn_eq_card_quotient (SameCycle.setoid φ) hsat f (fun c => ⟨c, SameCycle.rfl⟩)
    (fun z ⟨c, hc⟩ => ⟨c, hc⟩), card_quotient_of_eq _ (fun a b h => hinj a b h),
    Nat.card_eq_fintype_card]

lemma period_apply {D : Type*} [Finite D] (π : Perm D) (z : D) :
    minimalPeriod π (π z) = minimalPeriod π z := by
  rw [← card_sameCycle, ← card_sameCycle]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => sameCycle_apply_left))

/-- The darts touching both ends of an edge. -/
lemma card_touchSet_pair (d : G.Dart) :
    (touchSet G {d.fst, d.snd}).card + 2 =
      2 * ((dartsAt G d.fst).card + (dartsAt G d.snd).card) := by
  classical
  set X : Finset (Fin n) := {d.fst, d.snd}
  set A1 := Finset.univ.filter (fun e : G.Dart => e.fst ∈ X)
  set A2 := Finset.univ.filter (fun e : G.Dart => e.snd ∈ X)
  have hU : touchSet G X = A1 ∪ A2 := by ext e; simp [touchSet, A1, A2]
  have hA1 : A1 = dartsAt G d.fst ∪ dartsAt G d.snd := by
    ext e; simp [A1, X, dartsAt]
  have hdisj : Disjoint (dartsAt G d.fst) (dartsAt G d.snd) := by
    refine Finset.disjoint_left.mpr (fun e h1 h2 => ?_)
    simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact d.fst_ne_snd (h1.symm.trans h2)
  have hA2 : A2.card = A1.card := by
    apply Finset.card_nbij' (dartSymm G) (dartSymm G)
    · intro e he; simp only [A1, A2, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
        true_and] at he ⊢; exact he
    · intro e he; simp only [A1, A2, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
        true_and] at he ⊢; exact he
    · intro e _; exact dartSymm_invol G e
    · intro e _; exact dartSymm_invol G e
  have hI : A1 ∩ A2 = {d, dartSymm G d} := by
    ext e
    simp only [A1, A2, X, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.trans h2.symm) e.fst_ne_snd
      · left; apply Dart.ext; apply Prod.ext
        · exact h1
        · exact h2
      · right; apply Dart.ext; apply Prod.ext
        · exact h1
        · exact h2
      · exact absurd (h1.trans h2.symm) e.fst_ne_snd
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hc2 : ({d, dartSymm G d} : Finset G.Dart).card = 2 :=
    Finset.card_pair (dartSymm_ne G d).symm
  have := Finset.card_union_add_card_inter A1 A2
  rw [← hU, hI, hc2, hA2, hA1, Finset.card_union_of_disjoint hdisj] at this
  omega

/-- Lemma 3: with no odd hole, if the face on one side of an edge is a triangle, so is the face on
the other side. -/
theorem tri_symm {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (h0 : eulerChar σ (dartSymm G) = 2) (hno : ¬ HasOddHole G) (d : G.Dart)
    (h3 : minimalPeriod (σ * dartSymm G) d = 3) :
    minimalPeriod (σ * dartSymm G) (dartSymm G d) = 3 := by
  classical
  have huv : d.fst ≠ d.snd := d.fst_ne_snd
  have hc1 : numComp σ (dartSymm G) = 1 := numComp_eq_one hσ hG
  have h0' : eulerChar σ (dartSymm G) = 2 * numComp σ (dartSymm G) := by rw [hc1, h0]; norm_num
  have hdeg2 : ∀ w, 2 ≤ (dartsAt G w).card := fun w => by have := five_le_deg hG w; omega
  have hface : ∀ w (a b : G.Dart), a.fst = w → b.fst = w →
      SameCycle (σ * dartSymm G) a b → a = b := fun w a b ha hb hab =>
    face_once hσ h0' w (hG.2 {w} (by simp)) ha hb hab
  have hff : ∀ w, ((σ * dartSymm G) w).fst = w.snd := fun w => by
    show (σ (dartSymm G w)).fst = w.snd; rw [hσ.1]; rfl
  have hσd : (σ * dartSymm G) (dartSymm G d) = σ d := by
    show σ (dartSymm G (dartSymm G d)) = σ d; rw [dartSymm_invol]
  have hσdu : (σ d).fst = d.fst := hσ.1 d
  have hne1 : (σ * dartSymm G) d ≠ dartSymm G d := fun h => rot_ne_self hσ hdeg2 (dartSymm G d) h
  have hstep : ∀ y, SameCycle (σ * dartSymm G) y ((σ * dartSymm G) y) := fun y =>
    sameCycle_apply_right.mpr SameCycle.rfl
  set V := ((dartsAt G d.snd).erase ((σ * dartSymm G) d)).erase (dartSymm G d) with hVdef
  have hmemV : ∀ b, b ∈ V ↔ b ≠ dartSymm G d ∧ b ≠ (σ * dartSymm G) d ∧ b.fst = d.snd := by
    intro b; simp [V, dartsAt]
  have hmemU : ∀ a, a ∈ dartsAt G d.fst ↔ a.fst = d.fst := fun a => by simp [dartsAt]
  let f : (dartsAt G d.fst) ⊕ V → G.Dart := Sum.elim Subtype.val Subtype.val
  have hcross : ∀ a b : G.Dart, a.fst = d.fst → b ∈ V → ¬ SameCycle (σ * dartSymm G) a b := by
    intro a b ha hb hab
    obtain ⟨hb1, hb2, hb3⟩ := (hmemV b).mp hb
    rcases both_ends hσ hG h0 d a b ha hb3 hab with h | h
    · rw [h] at hab
      exact hb2 (hface d.snd _ _ (hff d) hb3 ((hstep d).symm.trans hab)).symm
    · exact hb1 h
  have hinj : ∀ a b, SameCycle (σ * dartSymm G) (f a) (f b) → a = b := by
    rintro (⟨a, ha⟩ | ⟨b, hb⟩) (⟨a', ha'⟩ | ⟨b', hb'⟩) h
    · exact congrArg Sum.inl (Subtype.ext (hface d.fst a a' ((hmemU a).mp ha) ((hmemU a').mp ha') h))
    · exact absurd h (hcross a b' ((hmemU a).mp ha) hb')
    · exact absurd h.symm (hcross a' b ((hmemU a').mp ha') hb)
    · exact congrArg Sum.inr (Subtype.ext (hface d.snd b b' ((hmemV b).mp hb).2.2
        ((hmemV b').mp hb').2.2 h))
  have htouch : ∀ w, (∃ r ∈ touchSet G {d.fst, d.snd}, SameCycle (σ * dartSymm G) r w) ↔
      ∃ c, SameCycle (σ * dartSymm G) (f c) w := by
    intro w
    constructor
    · rintro ⟨r, hr, hrw⟩
      obtain ⟨w₀, hw₀X, hw₀⟩ : ∃ w₀ : G.Dart, (w₀.fst = d.fst ∨ w₀.fst = d.snd) ∧
          SameCycle (σ * dartSymm G) w₀ w := by
        rcases mem_touchSet.mp hr with h | h
        · exact ⟨r, by simpa using h, hrw⟩
        · exact ⟨(σ * dartSymm G) r, by rw [hff]; simpa using h, sameCycle_apply_left.mpr hrw⟩
      rcases hw₀X with h | h
      · exact ⟨Sum.inl ⟨w₀, (hmemU w₀).mpr h⟩, hw₀⟩
      · by_cases e1 : w₀ = dartSymm G d
        · refine ⟨Sum.inl ⟨σ d, (hmemU _).mpr hσdu⟩, ?_⟩
          show SameCycle (σ * dartSymm G) (σ d) w
          rw [← hσd]; rw [e1] at hw₀; exact sameCycle_apply_left.mpr hw₀
        · by_cases e2 : w₀ = (σ * dartSymm G) d
          · refine ⟨Sum.inl ⟨d, (hmemU d).mpr rfl⟩, ?_⟩
            show SameCycle (σ * dartSymm G) d w
            rw [e2] at hw₀; exact sameCycle_apply_left.mp hw₀
          · exact ⟨Sum.inr ⟨w₀, (hmemV w₀).mpr ⟨e1, e2, h⟩⟩, hw₀⟩
    · rintro ⟨c, hc⟩
      refine ⟨f c, mem_touchSet.mpr (Or.inl ?_), hc⟩
      rcases c with ⟨a, ha⟩ | ⟨b, hb⟩
      · show a.fst ∈ _; rw [(hmemU a).mp ha]; simp
      · show b.fst ∈ _; rw [((hmemV b).mp hb).2.2]; simp
  have hTeq : (fun w => ∃ r ∈ touchSet G {d.fst, d.snd}, SameCycle (σ * dartSymm G) r w) =
      (fun w => ∃ c, SameCycle (σ * dartSymm G) (f c) w) := funext fun w => propext (htouch w)
  have hFt : classesOn (SameCycle.setoid (σ * dartSymm G))
      (fun w => ∃ r ∈ touchSet G {d.fst, d.snd}, SameCycle (σ * dartSymm G) r w) =
      (dartsAt G d.fst).card + V.card := by
    rw [hTeq, classes_gen _ f hinj, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hφdv : (σ * dartSymm G) d ∈ dartsAt G d.snd :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hff d⟩
  have hτdv : dartSymm G d ∈ (dartsAt G d.snd).erase ((σ * dartSymm G) d) := by
    rw [Finset.mem_erase]; exact ⟨hne1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hVcard : V.card + 2 = (dartsAt G d.snd).card := by
    have e1 := Finset.card_erase_add_one hτdv
    have e2 := Finset.card_erase_add_one hφdv
    rw [← hVdef] at e1
    omega
  -- delete both ends of the edge
  obtain ⟨σ', hσ', hsph⟩ := removeSet (dartSymm G) (dartSymm_invol G) (dartSymm_ne G) σ h0'
    (touchSet G {d.fst, d.snd})
  have hXc : ({d.fst, d.snd} : Finset (Fin n)).card = 2 := Finset.card_pair huv
  have hconnX : (G.induce (↑({d.fst, d.snd} : Finset (Fin n)) : Set (Fin n))ᶜ).Connected :=
    hG.2 _ (by rw [Set.ncard_coe_finset, hXc]; omega)
  have hdegX : ∀ w, w ∉ ({d.fst, d.snd} : Finset (Fin n)) →
      ∃ e : G.Dart, e.fst = w ∧ e.snd ∉ ({d.fst, d.snd} : Finset (Fin n)) := by
    intro w hw
    obtain ⟨w', hw'1, hw'2⟩ : ∃ w' : Fin n, w' ∉ ({d.fst, d.snd} : Finset (Fin n)) ∧ w' ≠ w := by
      by_contra hcon; push Not at hcon
      have : (Finset.univ : Finset (Fin n)) ⊆ insert w {d.fst, d.snd} := by
        intro x _; by_cases hx : x ∈ ({d.fst, d.snd} : Finset (Fin n))
        · exact Finset.mem_insert_of_mem hx
        · rw [hcon x hx]; exact Finset.mem_insert_self _ _
      have h1 := Finset.card_le_card this
      have h2 := Finset.card_insert_le w ({d.fst, d.snd} : Finset (Fin n))
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have := hG.1
      omega
    obtain ⟨e, he1, he2⟩ := exists_dart_in _ hconnX (by simpa using hw) (by simpa using hw'1) hw'2
    exact ⟨e, he1, by simpa using he2⟩
  obtain ⟨hk, h2r⟩ := deletion_count hσ h0 {d.fst, d.snd} hσ' hsph hconnX hdegX
    (numOrbits_rot hσ (exists_dart_of_five hG))
  dsimp only at hk h2r
  rw [hFt, hXc] at hk
  have hR := card_touchSet_pair d
  have h1 : classesOn (SameCycle.setoid (σ' * dartSymm G))
      (fun w => (∃ r ∈ touchSet G {d.fst, d.snd}, SameCycle (σ * dartSymm G) r w) ∧
        w ∉ touchSet G {d.fst, d.snd}) = 1 := by omega
  -- the new face `C(uv)`
  have hne : 0 < classesOn (SameCycle.setoid (σ' * dartSymm G))
      (fun w => (∃ r ∈ touchSet G {d.fst, d.snd}, SameCycle (σ * dartSymm G) r w) ∧
        w ∉ touchSet G {d.fst, d.snd}) := by rw [h1]; exact one_pos
  unfold classesOn at hne
  obtain ⟨⟨q, z₀, -, hz₀⟩⟩ := (Nat.card_pos_iff.mp hne).1
  -- size of the union of the faces touching the edge
  set R := touchSet G {d.fst, d.snd}
  set T : G.Dart → Prop := fun w => ∃ r ∈ R, SameCycle (σ * dartSymm G) r w with hTdef
  have hsplit : Nat.card {w // T w ∧ w ∉ R} + R.card = Nat.card {w // T w} := by
    have hRT : ∀ w, w ∈ R → T w := fun w hw => ⟨w, hw, SameCycle.rfl⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter T) (fun w => w ∉ R),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact ⟨fun h => ⟨hRT w h, h⟩, fun h => h.2⟩
  have hP : minimalPeriod (σ' * dartSymm G) z₀ = Nat.card {w // T w ∧ w ∉ R} :=
    period_of_classesOn_one _ (touch_sat_firstRet hσ {d.fst, d.snd} hσ') h1 hz₀
  have hTsum : Nat.card {w // T w} = ∑ a ∈ dartsAt G d.fst, minimalPeriod (σ * dartSymm G) a +
      ∑ b ∈ V, minimalPeriod (σ * dartSymm G) b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight htouch), card_touch_gen _ f hinj,
      Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort (dartsAt G d.fst) (fun a => minimalPeriod (σ * dartSymm G) a),
      Finset.sum_coe_sort V (fun b => minimalPeriod (σ * dartSymm G) b)]
  have hSv : ∑ b ∈ dartsAt G d.snd, minimalPeriod (σ * dartSymm G) b =
      ∑ b ∈ V, minimalPeriod (σ * dartSymm G) b + 3 +
        minimalPeriod (σ * dartSymm G) (dartSymm G d) := by
    rw [← Finset.add_sum_erase _ _ hφdv, ← Finset.add_sum_erase _ _ hτdv, ← hVdef,
      period_apply, h3]
    ring
  have hEu := sum_even hσ hG h0 hno d.fst
  have hEv := sum_even hσ hG h0 hno d.snd
  have h3le := three_le_period hσ hdeg2
  have hSu3 : (dartsAt G d.fst).card • 3 ≤ ∑ a ∈ dartsAt G d.fst, minimalPeriod (σ * dartSymm G) a :=
    Finset.card_nsmul_le_sum _ _ _ (fun a _ => h3le a)
  have hSV3 : V.card • 3 ≤ ∑ b ∈ V, minimalPeriod (σ * dartSymm G) b :=
    Finset.card_nsmul_le_sum _ _ _ (fun b _ => h3le b)
  rw [smul_eq_mul] at hSu3 hSV3
  have hdu := five_le_deg hG d.fst
  have hdv := five_le_deg hG d.snd
  by_contra hτ3
  have hτeven : Even (minimalPeriod (σ * dartSymm G) (dartSymm G d)) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    exact hτ3 (odd_face_three hσ hG h0 hno _ hodd)
  obtain ⟨eu, heu⟩ := hEu
  obtain ⟨ev, hev⟩ := hEv
  obtain ⟨et, het⟩ := hτeven
  have hPodd : Odd (minimalPeriod (σ' * dartSymm G) z₀) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨m, hm⟩
    omega
  obtain ⟨hAdef, hfst, hA, htrans⟩ := firstRet_hyps hσ {d.fst, d.snd} hσ'
  exact hno (face_hole σ' (fun w => w ∉ touchSet G {d.fst, d.snd}) {d.fst, d.snd} hAdef hsph hfst
    hA htrans (conn_of_five hG (by rw [hXc])) z₀ hz₀.2 hPodd (by omega))

end Lemma3

/-! ## Odd holes are not perfect (M0) -/

section M0

open SimpleGraph

variable {n : ℕ}

/-- Three vertices of a cycle of length at least 4 are not pairwise adjacent. -/
lemma cycleGraph_no_triangle {N : ℕ} (hN : 4 ≤ N) {i j k : Fin N}
    (hij : (cycleGraph N).Adj i j) (hjk : (cycleGraph N).Adj j k)
    (hik : (cycleGraph N).Adj i k) : False := by
  rw [cycleGraph_adj'] at hij hjk hik
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  rcases hij with h1 | h1 <;> rcases hjk with h2 | h2 <;> rcases hik with h3 | h3 <;>
  · rcases fin_sub_eq_one h1 with e1 | e1 <;> rcases fin_sub_eq_one h2 with e2 | e2 <;>
      rcases fin_sub_eq_one h3 with e3 | e3 <;> omega

/-- The induced subgraph on the image of an odd hole is a cycle graph. -/
noncomputable def holeIso (G : SimpleGraph (Fin n)) {N : ℕ} (c : Fin N ↪ Fin n)
    (hc : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph N).Adj i j) :
    cycleGraph N ≃g G.induce (Set.range c) where
  toEquiv := Equiv.ofInjective c c.injective
  map_rel_iff' := by
    intro i j
    simp [Equiv.ofInjective, hc]

theorem not_perfect_of_oddHole (G : SimpleGraph (Fin n)) (h : HasOddHole G) :
    ¬ S_mo_475406.IsPerfect G := by
  obtain ⟨m, hm, hodd, c, hc⟩ := h
  intro hp
  set e := holeIso G c hc
  have hχ : (G.induce (Set.range c)).chromaticNumber = 3 := by
    rw [← chromaticNumber_congr e]
    exact chromaticNumber_cycleGraph_of_odd (m + 2) (by omega) hodd
  have hω : (G.induce (Set.range c)).cliqueNum ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := (G.induce (Set.range c)).exists_isNClique_cliqueNum
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by
      rw [hs.card_eq]; omega)
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp htc
    have hcl := hs.isClique.subset hts
    have h1 := hcl (by simp) (by simp) hab
    have h2 := hcl (by simp) (by simp) hbd
    have h3 := hcl (by simp) (by simp) had
    exact cycleGraph_no_triangle (by omega) (e.symm.map_adj_iff.mpr h1)
      (e.symm.map_adj_iff.mpr h2) (e.symm.map_adj_iff.mpr h3)
  have := hp (Set.range c)
  rw [hχ] at this
  have h3 : ((G.induce (Set.range c)).cliqueNum : ℕ∞) ≤ 2 := by exact_mod_cast hω
  rw [← this] at h3
  exact absurd h3 (by decide)

end M0

/-! ## The final count (M4) -/

/-- Counting darts by cycles. -/
lemma numOrbits_bounds {D : Type*} [Fintype D] (π : Perm D) (k : ℕ) :
    ((∀ x, k ≤ minimalPeriod π x) → k * numOrbits π ≤ Fintype.card D) ∧
    ((∀ x, minimalPeriod π x = k) → k * numOrbits π = Fintype.card D) := by
  classical
  have hcard : Fintype.card D = ∑ q : Quotient (SameCycle.setoid π), minimalPeriod π q.out := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (SameCycle.setoid π))), Nat.card_sigma]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← card_sameCycle]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun x => ⟨fun h => ?_, fun h => ?_⟩))
    · have : Quotient.mk (SameCycle.setoid π) q.out = Quotient.mk (SameCycle.setoid π) x := by
        rw [Quotient.out_eq, h]
      exact Quotient.exact this
    · exact (Quotient.sound h).symm.trans (Quotient.out_eq q)
  have hnum : numOrbits π = (Finset.univ : Finset (Quotient (SameCycle.setoid π))).card := by
    unfold numOrbits; rw [Nat.card_eq_fintype_card, Finset.card_univ]
  constructor
  · intro h
    rw [hcard, hnum, mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun q _ => h q.out)
  · intro h
    rw [hcard, hnum, Finset.sum_congr rfl (fun q _ => h q.out), Finset.sum_const, smul_eq_mul,
      mul_comm]

section Final

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem false_of_no_oddHole {σ : Perm G.Dart} (hσ : IsRotation G σ) (hG : IsFiveConnected G)
    (hE : (n : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) = 2) (hno : ¬ HasOddHole G) :
    False := by
  classical
  have h0' := sphere_of_planar hσ hG hE
  have hc1 := numComp_eq_one hσ hG
  have h0 : eulerChar σ (dartSymm G) = 2 := by rw [h0', hc1]; norm_num
  have hV : numOrbits σ = n := numOrbits_rot hσ (exists_dart_of_five hG)
  have hEu : (n : ℤ) - (numOrbits (dartSymm G) : ℤ) + (numOrbits (σ * dartSymm G) : ℤ) = 2 := by
    rw [← h0]; unfold eulerChar; rw [hV]
  have h2E : 2 * numOrbits (dartSymm G) = Fintype.card G.Dart :=
    two_mul_numOrbits _ (dartSymm_invol G) (dartSymm_ne G)
  have hD : Fintype.card G.Dart = ∑ v, (dartsAt G v).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hdeg2 : ∀ w, 2 ≤ (dartsAt G w).card := fun w => by have := five_le_deg hG w; omega
  have hsum_le : ∀ k, (∀ v, k ≤ (dartsAt G v).card) → k * n ≤ Fintype.card G.Dart := by
    intro k hk
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) (fun v => (dartsAt G v).card)
      k (fun v _ => hk v)
    rw [smul_eq_mul, Finset.card_univ, Fintype.card_fin] at this
    rw [hD]; linarith
  have h5n := hsum_le 5 (five_le_deg hG)
  -- being a triangle is constant along the map
  let P : G.Dart → Prop := fun d => minimalPeriod (σ * dartSymm G) d = 3
  have hτP : ∀ d, P (dartSymm G d) ↔ P d := fun d =>
    ⟨fun h => by
      have := tri_symm hσ hG h0 hno (dartSymm G d) h
      rwa [dartSymm_invol] at this,
     tri_symm hσ hG h0 hno d⟩
  have hφP : ∀ d, P ((σ * dartSymm G) d) ↔ P d := fun d => by
    show minimalPeriod _ _ = 3 ↔ minimalPeriod _ _ = 3
    rw [period_apply]
  have hσP : ∀ d, P (σ d) ↔ P d := fun d => by
    have e : (σ * dartSymm G) (dartSymm G d) = σ d := by
      show σ (dartSymm G (dartSymm G d)) = σ d; rw [dartSymm_invol]
    rw [← e, hφP, hτP]
  have hconst : ∀ x y, compSetoid σ (dartSymm G) x y → (P x ↔ P y) := by
    intro x y h
    have h' : Relation.EqvGen (Step σ (dartSymm G)) x y := h
    clear h
    induction h' with
    | rel x y hs =>
      rcases hs with rfl | rfl
      · exact (hσP x).symm
      · exact (hτP x).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hall := comp_all hσ (hG.2 ∅ (by simp))
  obtain ⟨d₀, -⟩ := exists_dart_of_five hG ⟨0, by have := hG.1; omega⟩
  by_cases hp : P d₀
  · -- all faces are triangles
    have hallP : ∀ d, minimalPeriod (σ * dartSymm G) d = 3 := fun d =>
      (hconst d₀ d (hall d₀ d)).mp hp
    have hF := (numOrbits_bounds (σ * dartSymm G) 3).2 hallP
    have h6 : ∀ v, 6 ≤ (dartsAt G v).card := by
      intro v
      have he := sum_even hσ hG h0 hno v
      rw [Finset.sum_congr rfl (fun d _ => hallP d), Finset.sum_const, smul_eq_mul] at he
      obtain ⟨r, hr⟩ := he
      have := five_le_deg hG v
      omega
    have h6n := hsum_le 6 h6
    omega
  · -- no face is a triangle
    have h4 : ∀ d, 4 ≤ minimalPeriod (σ * dartSymm G) d := by
      intro d
      have hd : ¬ P d := fun h => hp ((hconst d₀ d (hall d₀ d)).mpr h)
      have := three_le_period hσ hdeg2 d
      simp only [P] at hd
      omega
    have hF := (numOrbits_bounds (σ * dartSymm G) 4).1 h4
    omega

end Final

/-- The combinatorial core: no 5-connected, combinatorially planar graph is perfect. -/
theorem core_proof : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    CombPlanar G → IsFiveConnected G → ¬ S_mo_475406.IsPerfect G := by
  intro n G hP hG hperf
  classical
  obtain ⟨σ, hσ, hE⟩ := hP
  exact false_of_no_oddHole hσ hG hE (fun h => not_perfect_of_oddHole G h hperf)

end OMA.M475406

namespace OMA.M475406
open SimpleGraph
lemma five_of_five {n : ℕ} {G : SimpleGraph (Fin n)} (h : S_mo_475406.FiveConnected G) :
    IsFiveConnected G := by
  refine ⟨h.1, fun S hS => ?_⟩
  have hf := S.toFinite
  have := h.2 hf.toFinset (by rwa [Set.ncard_eq_toFinset_card S hf] at hS)
  have e : Sᶜ = {v | v ∉ hf.toFinset} := by ext v; simp
  rw [e]; exact this

lemma reach_of_five {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsFiveConnected G) (u v : Fin n) :
    G.Reachable u v := by
  have hc := h.2 ∅ (by simp)
  have hu : u ∈ (∅ : Set (Fin n))ᶜ := by simp
  have hv : v ∈ (∅ : Set (Fin n))ᶜ := by simp
  exact (hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩).map (Embedding.induce _).toHom

end OMA.M475406

/-! Winding function of a closed polygon. -/

namespace OMA.M475406.Wind

open Complex Filter Topology Real

noncomputable section

/-- The angle subtended at `q` by the directed segment `a → b`. -/
def term (a b q : ℂ) : ℝ := arg ((b - q) / (a - q))

lemma slit_of_not_mem {a b q : ℂ} (hq : q ∉ segment ℝ a b) : (b - q) / (a - q) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  have haq : a - q ≠ 0 := by
    intro h0; exact hq (by rw [show q = a by linear_combination -h0]; exact left_mem_segment ℝ a b)
  set r := ((b - q) / (a - q)).re with hr
  have hrat : (b - q) / (a - q) = (r : ℂ) := by
    apply Complex.ext <;> simp [hr, him]
  have hb : b - q = r * (a - q) := by rw [← hrat]; field_simp
  apply hq
  have h1r : (1 - r : ℝ) ≠ 0 := by linarith
  have h1r' : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1r
  refine ⟨-r / (1 - r), 1 / (1 - r), by
    apply div_nonneg <;> linarith, by apply div_nonneg <;> linarith, by
    field_simp; ring, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination hb

lemma continuousAt_term {a b q : ℂ} (hq : q ∉ segment ℝ a b) :
    ContinuousAt (term a b) q := by
  have haq : a - q ≠ 0 := by
    intro h0; exact hq (by rw [show q = a by linear_combination -h0]; exact left_mem_segment ℝ a b)
  unfold term
  refine ContinuousAt.comp (f := fun q => (b - q) / (a - q)) (continuousAt_arg
    (slit_of_not_mem hq)) ?_
  exact ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) haq)

/-- Sum of arguments is the argument of the product, as angles. -/
lemma sum_arg_coe {ι : Type*} (s : Finset ι) (x : ι → ℂ) (hx : ∀ i ∈ s, x i ≠ 0) :
    ((∑ i ∈ s, arg (x i) : ℝ) : Real.Angle) = arg (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, Real.Angle.coe_add,
      ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      arg_mul_coe_angle (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr (fun i hi => hx i (Finset.mem_insert_of_mem hi)))]

variable {m : ℕ}

/-- The winding function of the closed polygon `w 0, w 1, …, w (m-1)`. -/
def W (w : Fin m → ℂ) (q : ℂ) : ℝ := ∑ i, term (w i) (w (finRotate m i)) q

/-- The polygon as a set. -/
def poly (w : Fin m → ℂ) : Set ℂ := ⋃ i, segment ℝ (w i) (w (finRotate m i))

lemma W_int (w : Fin m → ℂ) {q : ℂ} (hq : q ∉ poly w) : ∃ k : ℤ, W w q = k * (2 * π) := by
  have hne : ∀ i, w i - q ≠ 0 := by
    intro i h0
    apply hq
    exact Set.mem_iUnion.2 ⟨i, by
      rw [show q = w i by linear_combination -h0]; exact left_mem_segment ℝ _ _⟩
  have hprod : ∏ i, (w (finRotate m i) - q) / (w i - q) = 1 := by
    rw [Finset.prod_div_distrib,
      Equiv.prod_comp (finRotate m) (fun i => w i - q)]
    exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => hne i))
  have h := sum_arg_coe Finset.univ (fun i => (w (finRotate m i) - q) / (w i - q))
    (fun i _ => div_ne_zero (hne _) (hne i))
  rw [hprod, arg_one, Real.Angle.coe_zero, Real.Angle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simp only [W, term]; rw [← hk, zsmul_eq_mul]⟩

lemma W_continuousAt (w : Fin m → ℂ) {q : ℂ} (hq : q ∉ poly w) : ContinuousAt (W w) q := by
  have : ∀ i, ContinuousAt (term (w i) (w (finRotate m i))) q := fun i =>
    continuousAt_term (fun h => hq (Set.mem_iUnion.2 ⟨i, h⟩))
  unfold W
  exact tendsto_finsetSum _ (fun i _ => this i)

/-- On a preconnected set avoiding the polygon, the winding function is constant. -/
lemma W_const (w : Fin m → ℂ) {A : Set ℂ} (hA : IsPreconnected A) (hAC : Disjoint A (poly w))
    {q₁ q₂ : ℂ} (h₁ : q₁ ∈ A) (h₂ : q₂ ∈ A) : W w q₁ = W w q₂ := by
  have hcont : ContinuousOn (W w) A := fun q hq =>
    (W_continuousAt w (Set.disjoint_left.1 hAC hq)).continuousWithinAt
  have himg : IsPreconnected (W w '' A) := hA.image _ hcont
  have hoc := himg.ordConnected
  have key : ∀ x y, x ∈ A → y ∈ A → W w x ≤ W w y → W w x = W w y := by
    intro x y hx hy hle
    by_contra hne
    have hlt : W w x < W w y := lt_of_le_of_ne hle hne
    obtain ⟨k₁, hk₁⟩ := W_int w (Set.disjoint_left.1 hAC hx)
    obtain ⟨k₂, hk₂⟩ := W_int w (Set.disjoint_left.1 hAC hy)
    have hk : k₁ < k₂ := by
      have hpi := Real.pi_pos
      rw [hk₁, hk₂] at hlt
      have : (k₁ : ℝ) < k₂ := by nlinarith
      exact_mod_cast this
    have hmem : W w x + π ∈ W w '' A := by
      apply hoc.out (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
      constructor
      · linarith [Real.pi_pos]
      · rw [hk₁, hk₂]
        have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hk
        nlinarith [Real.pi_pos]
    obtain ⟨z, hz, hzv⟩ := hmem
    obtain ⟨k₃, hk₃⟩ := W_int w (Set.disjoint_left.1 hAC hz)
    rw [hk₃, hk₁] at hzv
    have h2 : ((2 * (k₃ - k₁) : ℤ) : ℝ) = 1 := by
      push_cast
      have hpi := Real.pi_pos
      field_simp at hzv
      nlinarith
    have : 2 * (k₃ - k₁) = 1 := by exact_mod_cast h2
    omega
  rcases le_total (W w q₁) (W w q₂) with h | h
  · exact key _ _ h₁ h₂ h
  · exact (key _ _ h₂ h₁ h).symm

/-- The transversal through the midpoint of `a → b`. -/
def tr (a b : ℂ) (x : ℝ) : ℂ := a + (b - a) / 2 + x * I * (b - a)

lemma tr_continuous (a b : ℂ) : Continuous (tr a b) := by unfold tr; fun_prop

/-- The ratio seen from the transversal does not depend on the segment. -/
lemma ratio_tr {a b : ℂ} (hab : a ≠ b) (x : ℝ) :
    (b - tr a b x) / (a - tr a b x) = -(1 - 2 * x * I) / (1 + 2 * x * I) := by
  have hD : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h1 : (1 + 2 * x * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  unfold tr
  rw [div_eq_div_iff]
  · ring
  · intro h
    have : (b - a) * (-(1 + 2 * x * I) / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact hD h'
    · apply h1; linear_combination -2 * h'
  · exact h1

lemma tendsto_jump_pos :
    Tendsto (fun x : ℝ => arg (-(1 - 2 * x * I) / (1 + 2 * x * I))) (𝓝[>] 0) (𝓝 π) := by
  have hc : ContinuousWithinAt arg {z : ℂ | 0 ≤ z.im} (-1) :=
    continuousWithinAt_arg_of_re_neg_of_im_zero (by simp) (by simp)
  have hct := hc.tendsto
  rw [arg_neg_one] at hct
  apply hct.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Continuous (fun x : ℝ => -(1 - 2 * x * I) / (1 + 2 * x * I)) := by
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro x h; have := congrArg Complex.re h; simp at this
    have h0 := this.tendsto 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, add_zero, div_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    try simp only [Set.mem_setOf_eq]
    have hx : (0 : ℝ) < x := hx
    have hden : (1 + 2 * (x : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Complex.normSq_apply]
    simp
    have : 0 < 1 + 2 * x * (2 * x) := by nlinarith
    apply le_of_lt
    field_simp
    nlinarith

lemma tendsto_jump_neg :
    Tendsto (fun x : ℝ => arg (-(1 - 2 * x * I) / (1 + 2 * x * I))) (𝓝[<] 0) (𝓝 (-π)) := by
  have hc := tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)
  apply hc.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Continuous (fun x : ℝ => -(1 - 2 * x * I) / (1 + 2 * x * I)) := by
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro x h; have := congrArg Complex.re h; simp at this
    have h0 := this.tendsto 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, add_zero, div_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    try simp only [Set.mem_setOf_eq]
    have hx : x < 0 := hx
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Complex.normSq_apply]
    simp
    have : 0 < 1 + 2 * x * (2 * x) := by nlinarith
    field_simp
    nlinarith

lemma tr_swap (a b : ℂ) (x : ℝ) : tr b a (-x) = tr a b x := by unfold tr; push_cast; ring

lemma W_split (w : Fin m → ℂ) (i0 : Fin m) (q : ℂ) :
    W w q = term (w i0) (w (finRotate m i0)) q +
      ∑ i ∈ Finset.univ.erase i0, term (w i) (w (finRotate m i)) q := by
  unfold W; exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm

/-- Crossing an edge of the polygon changes the winding function. -/
theorem jump (w : Fin m → ℂ) (i0 : Fin m) {a b : ℂ} (hab : a ≠ b) (ha : w i0 = a)
    (hb : w (finRotate m i0) = b)
    (hmid : ∀ i ≠ i0, tr a b 0 ∉ segment ℝ (w i) (w (finRotate m i))) {ε c1 c2 : ℝ}
    (hε : 0 < ε) (h1 : ∀ x ∈ Set.Ioo 0 ε, W w (tr a b x) = c1)
    (h2 : ∀ x ∈ Set.Ioo 0 ε, W w (tr a b (-x)) = c2) : c1 ≠ c2 := by
  set Rf : ℂ → ℝ := fun q => ∑ i ∈ Finset.univ.erase i0, term (w i) (w (finRotate m i)) q
  have hRc : ContinuousAt Rf (tr a b 0) :=
    tendsto_finsetSum _ (fun i hi => continuousAt_term (hmid i (Finset.ne_of_mem_erase hi)))
  have hRt : Tendsto (fun x : ℝ => Rf (tr a b x)) (𝓝 0) (𝓝 (Rf (tr a b 0))) :=
    hRc.tendsto.comp ((tr_continuous a b).tendsto 0)
  have hsplit : ∀ x : ℝ, W w (tr a b x) =
      arg (-(1 - 2 * x * I) / (1 + 2 * x * I)) + Rf (tr a b x) := by
    intro x; rw [W_split w i0, ha, hb]; simp only [term]; rw [ratio_tr hab]; rfl
  have hpos : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝[>] 0) (𝓝 (π + Rf (tr a b 0))) := by
    simp_rw [hsplit]; exact tendsto_jump_pos.add (hRt.mono_left nhdsWithin_le_nhds)
  have hneg : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝[<] 0) (𝓝 (-π + Rf (tr a b 0))) := by
    simp_rw [hsplit]; exact tendsto_jump_neg.add (hRt.mono_left nhdsWithin_le_nhds)
  have hc1 : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝[>] 0) (𝓝 c1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hε] with x hx
    exact (h1 x hx).symm
  have hc2 : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝[<] 0) (𝓝 c2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with x hx
    have := h2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [neg_neg] at this; exact this.symm
  have e1 := tendsto_nhds_unique hc1 hpos
  have e2 := tendsto_nhds_unique hc2 hneg
  intro h; rw [h] at e1; rw [e1] at e2; linarith [Real.pi_pos]

/-- Crossing a segment away from the polygon does not change the winding function. -/
theorem nojump (w : Fin m → ℂ) {a b : ℂ} (hmid : tr a b 0 ∉ poly w) {ε c1 c2 : ℝ}
    (hε : 0 < ε) (h1 : ∀ x ∈ Set.Ioo 0 ε, W w (tr a b x) = c1)
    (h2 : ∀ x ∈ Set.Ioo 0 ε, W w (tr a b (-x)) = c2) : c1 = c2 := by
  have hc : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝 0) (𝓝 (W w (tr a b 0))) :=
    (W_continuousAt w hmid).tendsto.comp ((tr_continuous a b).tendsto 0)
  have hc1 : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝[>] 0) (𝓝 c1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hε] with x hx
    exact (h1 x hx).symm
  have hc2 : Tendsto (fun x : ℝ => W w (tr a b x)) (𝓝[<] 0) (𝓝 c2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with x hx
    have := h2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [neg_neg] at this; exact this.symm
  have e1 := tendsto_nhds_unique hc1 (hc.mono_left nhdsWithin_le_nhds)
  have e2 := tendsto_nhds_unique hc2 (hc.mono_left nhdsWithin_le_nhds)
  rw [e1, e2]

end

end OMA.M475406.Wind

/-! Angular rotation system of a straight-line drawing. -/

namespace OMA.M475406.Geo

open Complex Real SimpleGraph Function Equiv

noncomputable section

/-- Sort a finite type along an injective real function. -/
lemma exists_sort {α : Type*} [Fintype α] (f : α → ℝ) (hf : Injective f) :
    ∃ e : Fin (Fintype.card α) ≃ α, StrictMono (f ∘ e) := by
  classical
  set s := Finset.univ.image f with hs
  have hcard : s.card = Fintype.card α := by
    rw [hs, Finset.card_image_of_injective _ hf, Finset.card_univ]
  let iso := s.orderIsoOfFin hcard
  let g : α → s := fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  have hg : Bijective g := by
    constructor
    · intro a b h; exact hf (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨a, rfl⟩
  refine ⟨iso.toEquiv.trans (Equiv.ofBijective g hg).symm, ?_⟩
  have key : ∀ i, f ((iso.toEquiv.trans (Equiv.ofBijective g hg).symm) i) = (iso i : ℝ) := by
    intro i
    have := (Equiv.ofBijective g hg).apply_symm_apply (iso i)
    exact congrArg Subtype.val this
  intro i j hij
  simp only [Function.comp, key]
  exact iso.strictMono hij

lemma finRotate_pow_exists : ∀ (N : ℕ) (i j : Fin N), ∃ k : ℕ, (finRotate N ^ k) i = j
  | 0, i, _ => i.elim0
  | 1, i, j => ⟨0, Subsingleton.elim _ _⟩
  | m + 2, i, j => by
    have hc := isCycle_finRotate (n := m)
    have hmv : ∀ x, finRotate (m + 2) x ≠ x := fun x => by
      have : x ∈ (finRotate (m + 2)).support := by rw [support_finRotate]; exact Finset.mem_univ x
      exact Perm.mem_support.1 this
    exact hc.exists_pow_eq (hmv i) (hmv j)

/-- The wedge lemma for a sorted cyclic list of angles in `(-π, π]`. -/
lemma wedge_gen {N : ℕ} (f : Fin N → ℝ) (hf : StrictMono f) (hb : ∀ i, -π < f i ∧ f i ≤ π)
    (i j : Fin N) (ψ : ℝ) (h1 : f i < ψ)
    (h2 : ψ < toIocMod two_pi_pos (f i) (f (finRotate N i))) (k : ℤ) :
    ψ ≠ f j + k * (2 * π) := by
  intro hψ
  have hpi := Real.pi_pos
  cases N with
  | zero => exact i.elim0
  | succ m =>
    by_cases hi : i = Fin.last m
    · subst hi
      rw [finRotate_last] at h2
      have h0 : f 0 ≤ f (Fin.last m) := hf.monotone (Fin.zero_le _)
      have hval : toIocMod two_pi_pos (f (Fin.last m)) (f 0) = f 0 + 2 * π := by
        rw [toIocMod_eq_iff]
        refine ⟨⟨by linarith [(hb 0).1, (hb (Fin.last m)).2], by linarith⟩, -1, by simp⟩
      rw [hval] at h2
      have hj0 : f 0 ≤ f j := hf.monotone (Fin.zero_le _)
      have hjl : f j ≤ f (Fin.last m) := hf.monotone (Fin.le_last _)
      rcases le_or_gt k 0 with hk | hk
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    · have hrot : finRotate (m + 1) i = i + 1 := finRotate_succ_apply i
      have hlt : i < i + 1 := Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hi)
      have hfi : f i < f (i + 1) := hf hlt
      have hval : toIocMod two_pi_pos (f i) (f (i + 1)) = f (i + 1) := by
        rw [toIocMod_eq_self]
        exact ⟨hfi, by linarith [(hb i).1, (hb (i + 1)).2]⟩
      rw [hrot, hval] at h2
      have hk0 : k = 0 := by
        have hb1 := hb j
        have hb2 := hb i
        have hb3 := hb (i + 1)
        have hlo : (-1 : ℝ) < k := by nlinarith
        have hhi : (k : ℝ) < 1 := by nlinarith
        have h1' : (-1 : ℤ) < k := by exact_mod_cast hlo
        have h2' : k < 1 := by exact_mod_cast hhi
        omega
      subst hk0
      simp only [Int.cast_zero, zero_mul, add_zero] at hψ
      subst hψ
      have hij : i < j := hf.lt_iff_lt.1 h1
      have hji : j < i + 1 := hf.lt_iff_lt.1 h2
      have hv : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)
      have := Fin.lt_def.1 hij
      have := Fin.lt_def.1 hji
      omega

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- A straight-line drawing in the complex plane. -/
structure Drawing where
  z : Fin n → ℂ
  inj : Injective z
  hv : ∀ a b v, G.Adj a b → v ≠ a → v ≠ b → z v ∉ segment ℝ (z a) (z b)
  ho : ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    Disjoint (openSegment ℝ (z a) (z b)) (openSegment ℝ (z c) (z d))

variable {G} (P : Drawing G)

def dir (d : G.Dart) : ℂ := P.z d.snd - P.z d.fst

def ang (d : G.Dart) : ℝ := arg (dir P d)

lemma dir_ne (d : G.Dart) : dir P d ≠ 0 :=
  sub_ne_zero.2 (fun h => d.adj.ne (P.inj h).symm)

lemma ang_bounds (d : G.Dart) : -π < ang P d ∧ ang P d ≤ π := ⟨neg_pi_lt_arg _, arg_le_pi _⟩

lemma mem_seg_of {x y : ℂ} (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) : x + l * (y - x) ∈ segment ℝ x y :=
  ⟨1 - l, l, by linarith, h0, by ring, by simp only [Complex.real_smul]; push_cast; ring⟩

lemma ang_inj {d d' : G.Dart} (h : d.fst = d'.fst) (ha : ang P d = ang P d') : d = d' := by
  rw [ang, ang, arg_eq_arg_iff (dir_ne P d) (dir_ne P d')] at ha
  by_contra hne
  have hsnd : d.snd ≠ d'.snd := fun h2 => hne ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h h2))
  set l : ℝ := ‖dir P d'‖ / ‖dir P d‖ with hl
  have hlpos : 0 < l := div_pos (norm_pos_iff.2 (dir_ne P d')) (norm_pos_iff.2 (dir_ne P d))
  have ha' : (l : ℂ) * (P.z d.snd - P.z d.fst) = P.z d'.snd - P.z d.fst := by
    have hfst : P.z d.fst = P.z d'.fst := by rw [h]
    simp only [dir] at ha
    rw [hl]; push_cast; simp only [dir]
    rw [hfst] at ha ⊢; exact ha
  rcases lt_trichotomy l 1 with hl1 | hl1 | hl1
  · apply P.hv d.fst d.snd d'.snd d.adj (by rw [h]; exact d'.adj.ne.symm) hsnd.symm
    have := mem_seg_of (x := P.z d.fst) (y := P.z d.snd) l hlpos.le hl1.le
    convert this using 1
    linear_combination -ha'
  · apply hsnd
    apply P.inj
    rw [hl1, Complex.ofReal_one, one_mul] at ha'
    linear_combination ha'
  · apply P.hv d'.fst d'.snd d.snd d'.adj (by rw [← h]; exact d.adj.ne.symm) hsnd
    have hl' : 0 ≤ l⁻¹ := inv_nonneg.2 hlpos.le
    have := mem_seg_of (x := P.z d'.fst) (y := P.z d'.snd) l⁻¹ hl' (inv_le_one_of_one_le₀ hl1.le)
    convert this using 1
    rw [← h]
    have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hlpos.ne'
    push_cast
    field_simp
    linear_combination ha'

/-- Darts leaving `v`. -/
abbrev Dv (v : Fin n) := {d : G.Dart // d.fst = v}

lemma angv_inj (v : Fin n) : Injective (fun d : Dv (G := G) v => ang P d.1) := by
  intro a b h
  exact Subtype.ext (ang_inj P (a.2.trans b.2.symm) h)

/-- The darts at `v` sorted by angle. -/
def sortE (v : Fin n) : Fin (Fintype.card (Dv (G := G) v)) ≃ Dv (G := G) v :=
  (exists_sort _ (angv_inj P v)).choose

lemma sortE_mono (v : Fin n) : StrictMono (fun i => ang P (sortE P v i).1) :=
  (exists_sort _ (angv_inj P v)).choose_spec

/-- Local rotation at `v`: the next dart counterclockwise. -/
def sig (v : Fin n) : Perm (Dv (G := G) v) :=
  (sortE P v).symm.trans ((finRotate _).trans (sortE P v))

/-- The angular rotation system. -/
def rot : Perm G.Dart :=
  (Equiv.sigmaFiberEquiv (fun d : G.Dart => d.fst)).permCongr (Equiv.Perm.sigmaCongrRight (sig P))

lemma rot_apply' (d : G.Dart) (v : Fin n) (h : d.fst = v) : rot P d = (sig P v ⟨d, h⟩).1 := by
  subst h; rfl

lemma rot_fst (d : G.Dart) : (rot P d).fst = d.fst := by
  rw [rot_apply' P d _ rfl]; exact (sig P _ _).2

lemma rot_pow (v : Fin n) (k : ℕ) (x : Dv (G := G) v) : (rot P ^ k) x.1 = ((sig P v ^ k) x).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, rot_apply' P _ v ((sig P v ^ k) x).2, pow_succ',
      Perm.mul_apply]

lemma sig_pow (v : Fin n) (k : ℕ) (x : Dv (G := G) v) :
    (sig P v ^ k) x = sortE P v ((finRotate _ ^ k) ((sortE P v).symm x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    simp [sig]

lemma rot_transitive (d d' : G.Dart) (h : d.fst = d'.fst) : ∃ k : ℕ, (rot P ^ k) d = d' := by
  obtain ⟨k, hk⟩ := finRotate_pow_exists _ ((sortE P d.fst).symm ⟨d, rfl⟩)
    ((sortE P d.fst).symm ⟨d', h.symm⟩)
  refine ⟨k, ?_⟩
  have := rot_pow P d.fst k ⟨d, rfl⟩
  rw [this, sig_pow, hk, Equiv.apply_symm_apply]

/-- The ccw angular gap from `a` to `rot a`, in `(0, 2π]`. -/
def gap (a : G.Dart) : ℝ := toIocMod two_pi_pos (ang P a) (ang P (rot P a)) - ang P a

lemma gap_pos (a : G.Dart) : 0 < gap P a := by
  have := (toIocMod_mem_Ioc two_pi_pos (ang P a) (ang P (rot P a))).1
  unfold gap; linarith

lemma gap_le (a : G.Dart) : gap P a ≤ 2 * π := by
  have := (toIocMod_mem_Ioc two_pi_pos (ang P a) (ang P (rot P a))).2
  unfold gap; linarith

/-- No dart at `a.fst` points strictly inside the wedge from `a` to `rot a`. -/
lemma wedge (a c : G.Dart) (hc : c.fst = a.fst) (ψ : ℝ) (h1 : ang P a < ψ)
    (h2 : ψ < ang P a + gap P a) (k : ℤ) : ψ ≠ ang P c + k * (2 * π) := by
  set v := a.fst
  set e := sortE P v
  set f : Fin _ → ℝ := fun i => ang P (e i).1 with hfdef
  have hf : StrictMono f := sortE_mono P v
  have hb : ∀ i, -π < f i ∧ f i ≤ π := fun i => ang_bounds P _
  set i := e.symm ⟨a, rfl⟩
  set j := e.symm ⟨c, hc⟩
  have hai : ang P a = f i := by simp [hfdef, i]
  have hcj : ang P c = f j := by simp [hfdef, j]
  have hrot : ang P (rot P a) = f (finRotate _ i) := by
    rw [rot_apply' P a v rfl]; simp [sig, hfdef, i, e]
  have h2' : ψ < toIocMod two_pi_pos (f i) (f (finRotate _ i)) := by
    rw [← hai, ← hrot]; unfold gap at h2; linarith
  rw [hcj]
  exact wedge_gen f hf hb i j ψ (by rwa [← hai]) h2' k

end

end OMA.M475406.Geo

/-! ## Sectors at corners and strips along edges -/

namespace OMA.M475406.Geo

open Complex Real SimpleGraph Function Equiv Metric

noncomputable section

/-- Positive lower bound of finitely many positive numbers. -/
lemma exists_pos_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- Equal angles give equal points on the unit circle. -/
lemma exp_eq_of_angle {ψ φ : ℝ} (h : (ψ : Real.Angle) = φ) : exp (ψ * I) = exp (φ * I) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show (ψ : ℂ) = φ + k * (2 * π) by
    have : ψ = φ + 2 * π * k := by linarith
    rw [this]; push_cast; ring]
  rw [add_mul, Complex.exp_add, show (k : ℂ) * (2 * π) * I = k * (2 * π * I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one]

lemma angle_arg_polar {ρ ψ : ℝ} (hρ : 0 < ρ) : (arg (ρ * exp (ψ * I)) : Real.Angle) = ψ := by
  rw [arg_real_mul _ hρ, arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, Real.Angle.coe_sub,
    Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero, sub_zero]

/-- A point on an open ray from the origin determines its angle mod `2π`. -/
lemma ray_angle {ρ ψ τ : ℝ} {w : ℂ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (h : (ρ : ℂ) * exp (ψ * I) = τ * w) : ∃ k : ℤ, ψ = arg w + k * (2 * π) := by
  have h1 := angle_arg_polar (ψ := ψ) hρ
  rw [h, arg_real_mul _ hτ] at h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1.symm
  exact ⟨k, by linarith⟩

lemma seg_compact (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (P : Drawing G)

/-- The drawing as a subset of the plane. -/
def gset : Set ℂ := ⋃ (x : Fin n) (y : Fin n) (_ : G.Adj x y), segment ℝ (P.z x) (P.z y)

lemma mem_gset {q : ℂ} : q ∈ gset P ↔ ∃ x y, G.Adj x y ∧ q ∈ segment ℝ (P.z x) (P.z y) := by
  simp [gset]

/-- An open polar sector at `v`. -/
def sector (v : Fin n) (θ g r : ℝ) : Set ℂ :=
  (fun pr : ℝ × ℝ => P.z v + pr.1 * exp (pr.2 * I)) '' (Set.Ioo 0 r ×ˢ Set.Ioo θ (θ + g))

lemma sector_preconnected (v : Fin n) (θ g r : ℝ) : IsPreconnected (sector P v θ g r) :=
  ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ (by fun_prop)

lemma sector_nonempty (v : Fin n) {θ g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    (sector P v θ g r).Nonempty :=
  ⟨_, ⟨(r / 2, θ + g / 2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩

/-- Points of a segment from `v` are on the ray of the corresponding dart. -/
lemma seg_from (x y : Fin n) {q : ℂ} (hq : q ∈ segment ℝ (P.z x) (P.z y)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ q = P.z x + τ * (P.z y - P.z x) := by
  rw [segment_eq_image'] at hq
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hq
  exact ⟨τ, h0, h1, by simp [Complex.real_smul]⟩

/-- The radius condition for sectors. -/
def RadiusOK (r : ℝ) : Prop :=
  ∀ v x y, G.Adj x y → v ≠ x → v ≠ y → ∀ p ∈ segment ℝ (P.z x) (P.z y), r ≤ ‖p - P.z v‖

lemma exists_radius : ∃ r > 0, RadiusOK P r := by
  classical
  let f : Fin n × Fin n × Fin n → ℝ := fun t =>
    if G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 then
      infDist (P.z t.1) (segment ℝ (P.z t.2.1) (P.z t.2.2)) else 1
  have hf : ∀ t, 0 < f t := by
    rintro ⟨v, x, y⟩
    simp only [f]
    split_ifs with h
    · exact ((seg_compact _ _).isClosed.notMem_iff_infDist_pos
        ⟨_, left_mem_segment ℝ _ _⟩).1 (P.hv x y v h.1 h.2.1 h.2.2)
    · exact one_pos
  obtain ⟨c, hc, hcf⟩ := exists_pos_lower f hf
  refine ⟨c, hc, fun v x y hxy hvx hvy p hp => ?_⟩
  have := hcf (v, x, y)
  simp only [f, hxy, hvx, hvy, ne_eq, not_false_eq_true, and_self, if_true] at this
  calc c ≤ _ := this
    _ ≤ dist (P.z v) p := infDist_le_dist_of_mem hp
    _ = ‖p - P.z v‖ := by rw [_root_.dist_comm, dist_eq_norm]

/-- Sectors inside a wedge avoid the drawing. -/
lemma sector_disjoint (a : G.Dart) {r : ℝ} (hr : RadiusOK P r) :
    Disjoint (sector P a.fst (ang P a) (gap P a) r) (gset P) := by
  rw [Set.disjoint_left]
  rintro q ⟨⟨ρ, ψ⟩, ⟨⟨hρ0, hρr⟩, ⟨hψ1, hψ2⟩⟩, rfl⟩ hq
  obtain ⟨x, y, hxy, hseg⟩ := (mem_gset P).1 hq
  simp only at hρ0 hρr hψ1 hψ2 hseg
  -- a point on the ray of a dart `c` at `a.fst`
  have ray : ∀ (c : G.Dart), c.fst = a.fst →
      (P.z a.fst + ρ * exp (ψ * I)) ∈ segment ℝ (P.z c.fst) (P.z c.snd) → False := by
    intro c hc hmem
    obtain ⟨τ, h0, -, hτ⟩ := seg_from P c.fst c.snd hmem
    rw [hc] at hτ
    have hne : (ρ : ℂ) * exp (ψ * I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ0.ne') (Complex.exp_ne_zero _)
    have hτpos : 0 < τ := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · exfalso; apply hne; rw [← h] at hτ
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at hτ; linear_combination hτ
    have heq : (ρ : ℂ) * exp (ψ * I) = τ * dir P c := by
      simp only [dir]; rw [hc]; linear_combination hτ
    obtain ⟨k, hk⟩ := ray_angle hρ0 hτpos heq
    exact wedge P a c hc ψ hψ1 hψ2 k hk
  by_cases hx : a.fst = x
  · exact ray ⟨(x, y), hxy⟩ hx.symm (by simpa [hx] using hseg)
  · by_cases hy : a.fst = y
    · exact ray ⟨(y, x), hxy.symm⟩ hy.symm (by rw [segment_symm]; simpa [hy] using hseg)
    · have := hr a.fst x y hxy hx hy _ hseg
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0, Complex.norm_exp_ofReal_mul_I, mul_one] at this
      linarith

end

end OMA.M475406.Geo

/-! ## Strips along edges and the face regions -/

namespace OMA.M475406.Geo

open Complex Real SimpleGraph Function Equiv Metric

noncomputable section

lemma exists_pos_forall {ι : Type*} [Finite ι] (Q : ι → ℝ → Prop)
    (hmono : ∀ i c c', 0 < c' → c' ≤ c → Q i c → Q i c') (h : ∀ i, ∃ c > 0, Q i c) :
    ∃ c > 0, ∀ i, Q i c := by
  choose f hf hQ using h
  obtain ⟨c, hc, hle⟩ := exists_pos_lower f hf
  exact ⟨c, hc, fun i => hmono i _ _ hc (hle i) (hQ i)⟩

lemma exists_sep_compact {S T : Set ℂ} (hS : IsCompact S) (hSn : S.Nonempty) (hT : IsCompact T)
    (hTn : T.Nonempty) (hd : Disjoint S T) : ∃ δ > 0, ∀ p ∈ S, ∀ q ∈ T, δ ≤ ‖p - q‖ := by
  obtain ⟨p0, hp0, hmin⟩ := hS.exists_isMinOn hSn (continuous_infDist_pt T).continuousOn
  have hpos : 0 < infDist p0 T :=
    (hT.isClosed.notMem_iff_infDist_pos hTn).1 (Set.disjoint_left.1 hd hp0)
  refine ⟨infDist p0 T, hpos, fun p hp q hq => ?_⟩
  calc infDist p0 T ≤ infDist p T := hmin hp
    _ ≤ dist p q := infDist_le_dist_of_mem hq
    _ = ‖p - q‖ := dist_eq_norm _ _

lemma exists_eps {g : ℝ} (hg : 0 < g) : ∃ ε > 0, ∀ y : ℝ, |y| < ε → |arg (1 + y * I)| < g := by
  have hc : ContinuousAt (fun y : ℝ => arg (1 + y * I)) 0 := by
    show ContinuousAt (arg ∘ fun y : ℝ => 1 + (y : ℂ) * I) 0
    apply ContinuousAt.comp
    · simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact continuousAt_arg (by simp [mem_slitPlane_iff])
    · fun_prop
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 hc g hg
  refine ⟨ε, hε, fun y hy => ?_⟩
  have := h (x := y) (by simpa [Real.dist_eq] using hy)
  simpa [Real.dist_eq] using this

lemma arg_small {g ε t x : ℝ} (hε : ∀ y : ℝ, |y| < ε → |arg (1 + y * I)| < g) (ht : 0 < t)
    (hx : |x| < ε * t) : |arg (t + x * I)| < g := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (t : ℂ) + x * I = (t : ℂ) * (1 + ((x / t : ℝ) : ℂ) * I) := by
    push_cast; field_simp
  rw [e, arg_real_mul _ ht]
  apply hε
  rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht]; exact hx

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (P : Drawing G)

lemma seg_disjoint {u w x y : Fin n} (huw : G.Adj u w) (hxy : G.Adj x y) (h1 : u ≠ x)
    (h2 : u ≠ y) (h3 : w ≠ x) (h4 : w ≠ y) :
    Disjoint (segment ℝ (P.z u) (P.z w)) (segment ℝ (P.z x) (P.z y)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  by_cases hpu : p = P.z u
  · exact P.hv x y u hxy h1 h2 (hpu ▸ hq)
  by_cases hpw : p = P.z w
  · exact P.hv x y w hxy h3 h4 (hpw ▸ hq)
  by_cases hpx : p = P.z x
  · exact P.hv u w x huw h1.symm h3.symm (hpx ▸ hp)
  by_cases hpy : p = P.z y
  · exact P.hv u w y huw h2.symm h4.symm (hpy ▸ hp)
  have hp' := mem_openSegment_of_ne_left_right (Ne.symm hpu) (Ne.symm hpw) hp
  have hq' := mem_openSegment_of_ne_left_right (Ne.symm hpx) (Ne.symm hpy) hq
  have hne : s(u, w) ≠ s(x, y) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact h1 h5
    · exact h2 h5
  exact Set.disjoint_left.1 (P.ho u w x y huw hxy hne) hp' hq'

/-- The separation condition for disjoint edges. -/
def SepOK (δ : ℝ) : Prop :=
  ∀ u w x y, G.Adj u w → G.Adj x y → u ≠ x → u ≠ y → w ≠ x → w ≠ y →
    ∀ p ∈ segment ℝ (P.z u) (P.z w), ∀ q ∈ segment ℝ (P.z x) (P.z y), δ ≤ ‖p - q‖

lemma exists_sep : ∃ δ > 0, SepOK P δ := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall
    (fun (t : Fin n × Fin n × Fin n × Fin n) (c : ℝ) =>
      G.Adj t.1 t.2.1 → G.Adj t.2.2.1 t.2.2.2 → t.1 ≠ t.2.2.1 → t.1 ≠ t.2.2.2 →
        t.2.1 ≠ t.2.2.1 → t.2.1 ≠ t.2.2.2 →
        ∀ p ∈ segment ℝ (P.z t.1) (P.z t.2.1), ∀ q ∈ segment ℝ (P.z t.2.2.1) (P.z t.2.2.2),
          c ≤ ‖p - q‖)
    (fun i c c' _ hle hQ a1 a2 a3 a4 a5 a6 p hp q hq => le_trans hle (hQ a1 a2 a3 a4 a5 a6 p hp q hq))
    (by
      rintro ⟨u, w, x, y⟩
      by_cases hc : G.Adj u w ∧ G.Adj x y ∧ u ≠ x ∧ u ≠ y ∧ w ≠ x ∧ w ≠ y
      · obtain ⟨huw, hxy, h1, h2, h3, h4⟩ := hc
        obtain ⟨δ, hδ, hsep⟩ := exists_sep_compact (seg_compact _ _) ⟨_, left_mem_segment ℝ _ _⟩
          (seg_compact _ _) ⟨_, left_mem_segment ℝ _ _⟩ (seg_disjoint P huw hxy h1 h2 h3 h4)
        exact ⟨δ, hδ, fun _ _ _ _ _ _ => hsep⟩
      · refine ⟨1, one_pos, fun a1 a2 a3 a4 a5 a6 => absurd ⟨a1, a2, a3, a4, a5, a6⟩ hc⟩)
  exact ⟨δ, hδ, fun u w x y => h (u, w, x, y)⟩

/-- The strip on the right of a dart. -/
def strip (d : G.Dart) (t0 s : ℝ) : Set ℂ :=
  (fun pr : ℝ × ℝ => P.z d.fst + dir P d * (pr.1 - pr.2 * I)) ''
    (Set.Icc t0 (1 - t0) ×ˢ Set.Ioc 0 s)

lemma strip_preconnected (d : G.Dart) (t0 s : ℝ) : IsPreconnected (strip P d t0 s) :=
  ((convex_Icc _ _).prod (convex_Ioc _ _)).isPreconnected.image _ (by fun_prop)

/-- Angle bookkeeping: the end of the wedge before `d` is the direction of `d`. -/
lemma angle_end (d : G.Dart) :
    ((ang P ((rot P).symm d) + gap P ((rot P).symm d) : ℝ) : Real.Angle) = ang P d := by
  unfold gap
  rw [add_sub_cancel, Real.Angle.coe_toIocMod, Equiv.apply_symm_apply]

lemma angle_mul (d : G.Dart) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ((ang P d + arg ζ : ℝ) : Real.Angle) = arg (dir P d * ζ) := by
  rw [Real.Angle.coe_add, ang, arg_mul_coe_angle (dir_ne P d) hζ]

lemma symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl
lemma symm_snd (d : G.Dart) : d.symm.snd = d.fst := rfl
lemma dir_symm (d : G.Dart) : dir P d.symm = -dir P d := by simp [dir]

lemma rot_symm_fst (d : G.Dart) : ((rot P).symm d).fst = d.fst := by
  have := rot_fst P ((rot P).symm d)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- A point of a segment at a dart's tail, other than the tail, lies on the dart's ray. -/
lemma on_ray (c : G.Dart) {q : ℂ} (hq : q ∈ segment ℝ (P.z c.fst) (P.z c.snd))
    (hne : q - P.z c.fst ≠ 0) : ∃ τ : ℝ, 0 < τ ∧ q - P.z c.fst = τ * dir P c := by
  obtain ⟨τ, h0, -, hτ⟩ := seg_from P c.fst c.snd hq
  have hτ' : q - P.z c.fst = τ * dir P c := by simp only [dir]; rw [hτ]; ring
  refine ⟨τ, ?_, hτ'⟩
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply hne; rw [hτ', ← h]; simp

/-- The strip avoids the drawing. -/
lemma strip_disjoint (d : G.Dart) {t0 s δ g ε : ℝ} (ht0 : 0 < t0) (hs : 0 < s)
    (hsep : SepOK P δ) (hsδ : s * ‖dir P d‖ < δ) (hg : ∀ a, g ≤ gap P a)
    (hε : ∀ y : ℝ, |y| < ε → |arg (1 + y * I)| < g) (hsε : s < ε * t0) :
    Disjoint (strip P d t0 s) (gset P) := by
  rw [Set.disjoint_left]
  rintro q ⟨⟨t, x⟩, ⟨⟨ht1, ht2⟩, ⟨hx0, hxs⟩⟩, rfl⟩ hq
  simp only at ht1 ht2 hx0 hxs
  obtain ⟨x', y', hadj, hseg⟩ := (mem_gset P).1 hq
  set u := d.fst
  set w := d.snd
  set D := dir P d with hD
  have hDne : D ≠ 0 := dir_ne P d
  have hlt : 0 < t := by linarith
  have hlt' : 0 < 1 - t := by linarith
  have hxsmall : |(-x)| < ε * t := by
    rw [abs_neg, abs_of_pos hx0]; nlinarith
  have hxsmall' : |x| < ε * (1 - t) := by
    rw [abs_of_pos hx0]; nlinarith
  have hζ1 : ((t : ℂ) - x * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hζ2 : (((1 - t : ℝ) : ℂ) + x * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hA1 : |arg ((t : ℂ) - x * I)| < g := by
    have := arg_small hε hlt hxsmall
    simpa [sub_eq_add_neg] using this
  have hA1neg : arg ((t : ℂ) - x * I) < 0 := arg_neg_iff.2 (by simp; linarith)
  have hA2 : |arg (((1 - t : ℝ) : ℂ) + x * I)| < g := arg_small hε hlt' hxsmall'
  have hA2pos : 0 < arg (((1 - t : ℝ) : ℂ) + x * I) := by
    rcases (arg_nonneg_iff (z := ((1 - t : ℝ) : ℂ) + x * I)).2 (by simp; linarith) |>.lt_or_eq
      with h | h
    · exact h
    · exfalso
      have := (arg_eq_zero_iff (z := ((1 - t : ℝ) : ℂ) + x * I)).1 h.symm
      simp at this; linarith
  -- the edge itself
  have hedge : P.z u + D * (t - x * I) ∈ segment ℝ (P.z u) (P.z w) → False := by
    intro hm
    obtain ⟨τ, -, -, hτ⟩ := seg_from P u w hm
    have : D * ((t - τ : ℝ) - x * I) = 0 := by
      push_cast; simp only [hD, dir] at hτ ⊢; linear_combination hτ
    rcases mul_eq_zero.1 this with h | h
    · exact hDne h
    · have := congrArg Complex.im h; simp at this; linarith
  -- a dart at `u` other than `d`
  have hatu : ∀ c : G.Dart, c.fst = u →
      P.z u + D * (t - x * I) ∈ segment ℝ (P.z c.fst) (P.z c.snd) → False := by
    intro c hc hm
    have hne : P.z u + D * (t - x * I) - P.z c.fst ≠ 0 := by
      rw [hc, add_sub_cancel_left]; exact mul_ne_zero hDne hζ1
    obtain ⟨τ, hτ, heq⟩ := on_ray P c hm hne
    rw [hc, add_sub_cancel_left] at heq
    set b := (rot P).symm d
    have hbfst : b.fst = u := rot_symm_fst P d
    have hψ : ((ang P b + gap P b + arg ((t : ℂ) - x * I) : ℝ) : Real.Angle) = ang P c := by
      rw [Real.Angle.coe_add, angle_end, ← Real.Angle.coe_add, angle_mul P d hζ1, heq, ang,
        arg_real_mul _ hτ]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hψ
    have hgb := hg b
    have habs := abs_lt.1 hA1
    exact wedge P b c (hc.trans hbfst.symm) (ang P b + gap P b + arg ((t : ℂ) - x * I))
      (by linarith) (by linarith) k (by linarith)
  -- a dart at `w` other than the reverse of `d`
  have hatw : ∀ c : G.Dart, c.fst = w →
      P.z u + D * (t - x * I) ∈ segment ℝ (P.z c.fst) (P.z c.snd) → False := by
    intro c hc hm
    have hrel : P.z u + D * (t - x * I) - P.z c.fst =
        dir P d.symm * (((1 - t : ℝ) : ℂ) + x * I) := by
      rw [hc, dir_symm]; simp only [hD, dir]; push_cast; ring
    have hne : P.z u + D * (t - x * I) - P.z c.fst ≠ 0 := by
      rw [hrel]; exact mul_ne_zero (dir_ne P _) hζ2
    obtain ⟨τ, hτ, heq⟩ := on_ray P c hm hne
    rw [hrel] at heq
    have hψ : ((ang P d.symm + arg (((1 - t : ℝ) : ℂ) + x * I) : ℝ) : Real.Angle) = ang P c := by
      rw [angle_mul P d.symm hζ2, heq, ang, arg_real_mul _ hτ]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hψ
    have hgb := hg d.symm
    have habs := abs_lt.1 hA2
    exact wedge P d.symm c hc (ang P d.symm + arg (((1 - t : ℝ) : ℂ) + x * I))
      (by linarith) (by linarith) k (by linarith)
  -- an edge at `u` or `w`
  have hend : ∀ a b : Fin n, G.Adj a b → (a = u ∨ a = w) →
      P.z u + D * (t - x * I) ∈ segment ℝ (P.z a) (P.z b) → False := by
    intro a b hab ha hm
    rcases ha with rfl | rfl
    · by_cases hb : b = w
      · subst hb; exact hedge hm
      · exact hatu ⟨(u, b), hab⟩ rfl hm
    · by_cases hb : b = u
      · subst hb; rw [segment_symm] at hm; exact hedge hm
      · exact hatw ⟨(w, b), hab⟩ rfl hm
  by_cases h1 : x' = u ∨ x' = w
  · exact hend x' y' hadj h1 hseg
  by_cases h2 : y' = u ∨ y' = w
  · rw [segment_symm] at hseg; exact hend y' x' hadj.symm h2 hseg
  push Not at h1 h2
  have hp : P.z u + (t : ℂ) * D ∈ segment ℝ (P.z u) (P.z w) := by
    have := mem_seg_of (x := P.z u) (y := P.z w) t (by linarith) (by linarith)
    simpa [hD, dir] using this
  have := hsep u w x' y' d.adj hadj (Ne.symm h1.1) (Ne.symm h2.1) (Ne.symm h1.2) (Ne.symm h2.2) _
    hp _ hseg
  have hnorm : ‖P.z u + (t : ℂ) * D - (P.z u + D * (t - x * I))‖ = x * ‖D‖ := by
    rw [show P.z u + (t : ℂ) * D - (P.z u + D * (t - x * I)) = (x * I) * D by ring, norm_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  rw [hnorm] at this
  have : x * ‖D‖ ≤ s * ‖D‖ := mul_le_mul_of_nonneg_right hxs (norm_nonneg _)
  linarith

end

end OMA.M475406.Geo

/-! ## Face regions -/

namespace OMA.M475406.Geo

open Complex Real SimpleGraph Function Equiv Metric

noncomputable section

lemma exists_params {L r δ ε : ℝ} (hL : 0 < L) (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t0 s : ℝ, 0 < t0 ∧ t0 ≤ 1 / 2 ∧ 0 < s ∧ s * L < δ ∧ s < ε * t0 ∧ L * (t0 + s) < r := by
  set t0 := min (1 / 2 : ℝ) (r / (4 * L))
  have ht0 : 0 < t0 := lt_min (by norm_num) (by positivity)
  have ht0a : t0 ≤ 1 / 2 := min_le_left _ _
  have ht0b : t0 ≤ r / (4 * L) := min_le_right _ _
  set s := min (δ / (2 * L)) (min (ε * t0 / 2) (r / (4 * L)))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ δ / (2 * L) := min_le_left _ _
  have hs2 : s ≤ ε * t0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ r / (4 * L) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t0, s, ht0, ht0a, hs, ?_, ?_, ?_⟩
  · have : s * L ≤ δ / (2 * L) * L := mul_le_mul_of_nonneg_right hs1 hL.le
    have e : δ / (2 * L) * L = δ / 2 := by field_simp
    linarith
  · nlinarith [mul_pos hε ht0]
  · have : L * (t0 + s) ≤ L * (r / (4 * L) + r / (4 * L)) := by gcongr
    have e : L * (r / (4 * L) + r / (4 * L)) = r / 2 := by field_simp; ring
    linarith

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (P : Drawing G)

/-- The region on the right of a dart: tail corner, strip, head corner. -/
def region (d : G.Dart) (t0 s r : ℝ) : Set ℂ :=
  sector P ((rot P).symm d).fst (ang P ((rot P).symm d)) (gap P ((rot P).symm d)) r ∪
    strip P d t0 s ∪ sector P d.symm.fst (ang P d.symm) (gap P d.symm) r

lemma norm_cplx_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖(a : ℂ) + b * I‖ ≤ a + b := by
  calc ‖(a : ℂ) + b * I‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * I‖ := norm_add_le _ _
    _ = a + b := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

lemma region_props (d : G.Dart) {t0 s r δ g ε : ℝ} (hr : RadiusOK P r) (hr0 : 0 < r)
    (ht0 : 0 < t0) (ht0h : t0 ≤ 1 / 2) (hs : 0 < s)
    (hsep : SepOK P δ) (hsδ : s * ‖dir P d‖ < δ) (hg : ∀ a, g ≤ gap P a)
    (hε : ∀ y : ℝ, |y| < ε → |arg (1 + y * I)| < g) (hsε : s < ε * t0)
    (hLr : ‖dir P d‖ * (t0 + s) < r) :
    IsPreconnected (region P d t0 s r) ∧ Disjoint (region P d t0 s r) (gset P) ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) s,
      P.z d.fst + (P.z d.snd - P.z d.fst) / 2 + ((-x : ℝ) : ℂ) * I * (P.z d.snd - P.z d.fst) ∈
        region P d t0 s r := by
  set b := (rot P).symm d
  have hbfst : b.fst = d.fst := rot_symm_fst P d
  set D := dir P d with hD
  have hDne : D ≠ 0 := dir_ne P d
  -- first junction point
  have hζ1 : ((t0 : ℂ) - s * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hP1s : P.z d.fst + D * (t0 - s * I) ∈ strip P d t0 s :=
    ⟨(t0, s), ⟨⟨le_rfl, by linarith⟩, ⟨hs, le_rfl⟩⟩, rfl⟩
  have hP1a : P.z d.fst + D * (t0 - s * I) ∈
      sector P b.fst (ang P b) (gap P b) r := by
    have hA := arg_small hε ht0 (x := -s) (by rw [abs_neg, abs_of_pos hs]; exact hsε)
    have hA' : |arg ((t0 : ℂ) - s * I)| < g := by simpa [sub_eq_add_neg] using hA
    have hneg : arg ((t0 : ℂ) - s * I) < 0 := arg_neg_iff.2 (by simp; linarith)
    have hgb := hg b
    have habs := abs_lt.1 hA'
    refine ⟨(‖D * (t0 - s * I)‖, ang P b + gap P b + arg ((t0 : ℂ) - s * I)),
      ⟨⟨norm_pos_iff.2 (mul_ne_zero hDne hζ1), ?_⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    · rw [norm_mul]
      have h2 : ‖(t0 : ℂ) - s * I‖ ≤ t0 + s := by
        have e : (t0 : ℂ) - s * I = (t0 : ℂ) + ((-s : ℝ) : ℂ) * I := by push_cast; ring
        rw [e]
        calc ‖(t0 : ℂ) + ((-s : ℝ) : ℂ) * I‖ ≤ ‖(t0 : ℂ)‖ + ‖((-s : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = t0 + s := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_neg, abs_of_pos hs]
      calc ‖D‖ * ‖(t0 : ℂ) - s * I‖ ≤ ‖D‖ * (t0 + s) := by gcongr
        _ < r := hLr
    · simp only
      have hang : ((ang P b + gap P b + arg ((t0 : ℂ) - s * I) : ℝ) : Real.Angle) =
          arg (D * (t0 - s * I)) := by
        rw [Real.Angle.coe_add, angle_end, ← Real.Angle.coe_add, angle_mul P d hζ1]
      rw [exp_eq_of_angle hang, norm_mul_exp_arg_mul_I, hbfst]
  -- second junction point
  have hζ2 : ((t0 : ℂ) + s * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hP2s : P.z d.fst + D * ((1 - t0 : ℝ) - s * I) ∈ strip P d t0 s :=
    ⟨(1 - t0, s), ⟨⟨by linarith, le_rfl⟩, ⟨hs, le_rfl⟩⟩, rfl⟩
  have hP2b : P.z d.fst + D * ((1 - t0 : ℝ) - s * I) ∈
      sector P d.symm.fst (ang P d.symm) (gap P d.symm) r := by
    have hA := arg_small hε ht0 (x := s) (by rw [abs_of_pos hs]; exact hsε)
    have hpos : 0 < arg ((t0 : ℂ) + s * I) := by
      rcases (arg_nonneg_iff (z := (t0 : ℂ) + s * I)).2 (by simp; linarith) |>.lt_or_eq with h | h
      · exact h
      · exfalso
        have := (arg_eq_zero_iff (z := (t0 : ℂ) + s * I)).1 h.symm
        simp at this; linarith
    have hgb := hg d.symm
    have habs := abs_lt.1 hA
    refine ⟨(‖dir P d.symm * (t0 + s * I)‖, ang P d.symm + arg ((t0 : ℂ) + s * I)),
      ⟨⟨norm_pos_iff.2 (mul_ne_zero (dir_ne P _) hζ2), ?_⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    · rw [norm_mul, dir_symm, norm_neg]
      calc ‖D‖ * ‖(t0 : ℂ) + s * I‖ ≤ ‖D‖ * (t0 + s) := by
            gcongr; exact norm_cplx_le t0 s ht0.le hs.le
        _ < r := hLr
    · simp only
      rw [exp_eq_of_angle (angle_mul P d.symm hζ2), norm_mul_exp_arg_mul_I, dir_symm, symm_fst]
      simp only [hD, dir]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · refine IsPreconnected.union (P.z d.fst + D * ((1 - t0 : ℝ) - s * I))
      (Or.inr hP2s) hP2b ?_ (sector_preconnected P _ _ _ _)
    exact IsPreconnected.union (P.z d.fst + D * (t0 - s * I)) hP1a hP1s
      (sector_preconnected P _ _ _ _) (strip_preconnected P d t0 s)
  · refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact sector_disjoint P b hr
    · exact strip_disjoint P d ht0 hs hsep hsδ hg hε hsε
    · exact sector_disjoint P d.symm hr
  · intro x ⟨hx0, hxs⟩
    refine Or.inl (Or.inr ⟨(1 / 2, x), ⟨⟨by linarith, by linarith⟩, ⟨hx0, hxs⟩⟩, ?_⟩)
    simp only [hD, dir]; push_cast; ring

/-- The face regions. -/
theorem exists_regions : ∃ R : G.Dart → Set ℂ, (∀ d, IsPreconnected (R d)) ∧
    (∀ d, Disjoint (R d) (gset P)) ∧ (∀ d, (R d ∩ R (rot P d.symm)).Nonempty) ∧
    (∀ d, ∃ s > 0, ∀ x ∈ Set.Ioc (0 : ℝ) s,
      P.z d.fst + (P.z d.snd - P.z d.fst) / 2 + ((-x : ℝ) : ℂ) * I * (P.z d.snd - P.z d.fst) ∈
        R d) := by
  obtain ⟨r, hr0, hr⟩ := exists_radius P
  obtain ⟨δ, hδ, hsep⟩ := exists_sep P
  obtain ⟨g, hg0, hg⟩ := exists_pos_lower (gap P) (gap_pos P)
  obtain ⟨ε, hε0, hε⟩ := exists_eps hg0
  have hpar : ∀ d : G.Dart, ∃ t0 s : ℝ, 0 < t0 ∧ t0 ≤ 1 / 2 ∧ 0 < s ∧ s * ‖dir P d‖ < δ ∧
      s < ε * t0 ∧ ‖dir P d‖ * (t0 + s) < r := fun d =>
    exists_params (norm_pos_iff.2 (dir_ne P d)) hr0 hδ hε0
  choose t0 s ht0 ht0h hs hsδ hsε hLr using hpar
  have hprops := fun d => region_props P d hr hr0 (ht0 d) (ht0h d) (hs d) hsep (hsδ d) hg hε
    (hsε d) (hLr d)
  refine ⟨fun d => region P d (t0 d) (s d) r, fun d => (hprops d).1, fun d => (hprops d).2.1,
    fun d => ?_, fun d => ⟨s d, hs d, (hprops d).2.2⟩⟩
  obtain ⟨q, hq⟩ := sector_nonempty P d.symm.fst (gap_pos P d.symm) hr0 (θ := ang P d.symm)
  refine ⟨q, Or.inr hq, Or.inl (Or.inl ?_)⟩
  simp only [Equiv.symm_apply_apply]
  exact hq

end

end OMA.M475406.Geo

/-! ## The bridge: a straight-line drawing gives a genus-0 rotation system -/

namespace OMA.M475406

open Equiv Equiv.Perm SimpleGraph Complex Function

/-- Values separating along every coordinate force at least `M + 1` classes. -/
lemma card_ge_of_separating {Q : Type*} [Finite Q] [Nonempty Q] {M : ℕ} (F : Q → (Fin M → ℝ))
    (h : ∀ k : Fin M, ∃ q q' : Q, F q k ≠ F q' k ∧ ∀ j ≠ k, F q j = F q' j) :
    M + 1 ≤ Nat.card Q := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨q0⟩ := ‹Nonempty Q›
  let f : {q // q ≠ q0} → (Fin M → ℝ) := fun q => F q.1 - F q0
  set S := Submodule.span ℝ (Set.range f)
  have hmem : ∀ q, F q - F q0 ∈ S := by
    intro q
    by_cases hq : q = q0
    · subst hq; simp
    · exact Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin M)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨q, q', hne, heq⟩ := h k
    have hdiff : F q - F q' = (F q k - F q' k) • (Pi.basisFun ℝ (Fin M)) k := by
      ext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, heq j hj]
    have h1 : F q - F q' ∈ S := by
      have := S.sub_mem (hmem q) (hmem q')
      simpa using this
    rw [hdiff] at h1
    have hc : (F q k - F q' k) ≠ 0 := sub_ne_zero.2 hne
    have h2 := S.smul_mem (F q k - F q' k)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have h1 : Module.finrank ℝ S ≤ Fintype.card {q // q ≠ q0} := finrank_range_le_card (R := ℝ) f
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  have h2 : Fintype.card {q // q ≠ q0} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne' Finset.univ q0,
      Finset.card_erase_of_mem (Finset.mem_univ q0), Finset.card_univ]
  have h3 : 0 < Fintype.card Q := Fintype.card_pos
  rw [Nat.card_eq_fintype_card]
  omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

lemma midpoint_not_mem (P : Geo.Drawing G) {x y a b : Fin n} (hxy : G.Adj x y) (hab : G.Adj a b)
    (hne : s(x, y) ≠ s(a, b)) : Wind.tr (P.z x) (P.z y) 0 ∉ segment ℝ (P.z a) (P.z b) := by
  set m := Wind.tr (P.z x) (P.z y) 0 with hm
  have hm' : m = P.z x + ((1 / 2 : ℝ) : ℂ) * (P.z y - P.z x) := by
    simp only [hm, Wind.tr]; push_cast; ring
  have hzxy : P.z x ≠ P.z y := fun h => hxy.ne (P.inj h)
  have hmx : m ≠ P.z x := by
    rw [hm']; intro h; push_cast at h
    apply hzxy; linear_combination (-2 : ℂ) * h
  have hmy : m ≠ P.z y := by
    rw [hm']; intro h; push_cast at h
    apply hzxy; linear_combination (2 : ℂ) * h
  have hmseg : m ∈ segment ℝ (P.z x) (P.z y) := by
    rw [hm']; exact Geo.mem_seg_of _ (by norm_num) (by norm_num)
  intro hmab
  by_cases hma : m = P.z a
  · have hax : a ≠ x := fun h => hmx (by rw [hma, h])
    have hay : a ≠ y := fun h => hmy (by rw [hma, h])
    exact P.hv x y a hxy hax hay (hma ▸ hmseg)
  by_cases hmb : m = P.z b
  · have hbx : b ≠ x := fun h => hmx (by rw [hmb, h])
    have hby : b ≠ y := fun h => hmy (by rw [hmb, h])
    exact P.hv x y b hxy hbx hby (hmb ▸ hmseg)
  have h1 := mem_openSegment_of_ne_left_right (Ne.symm hmx) (Ne.symm hmy) hmseg
  have h2 := mem_openSegment_of_ne_left_right (Ne.symm hma) (Ne.symm hmb) hmab
  exact Set.disjoint_left.1 (P.ho x y a b hxy hab hne) h1 h2

/-- A closed polygon through a non-tree edge whose other edges are tree edges. -/
lemma exists_polygon {T : SimpleGraph (Fin n)} (hT : T.Connected) {x y : Fin n} :
    ∃ (m : ℕ) (c : Fin (m + 1) → Fin n), c (Fin.last m) = x ∧ c 0 = y ∧
      ∀ i : Fin (m + 1), i ≠ Fin.last m → T.Adj (c i) (c (finRotate _ i)) := by
  obtain ⟨p⟩ := hT.preconnected y x
  refine ⟨p.length, fun i => p.getVert i, by simp, by simp, fun i hi => ?_⟩
  have hlt : i.val < p.length := by
    have := Fin.lt_last_iff_ne_last.2 hi
    exact this
  show T.Adj (p.getVert i.val) (p.getVert (finRotate _ i).val)
  rw [finRotate_succ_apply, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)]
  exact p.adj_getVert_succ hlt

/-- The bridge from straight-line planarity to combinatorial planarity. -/
theorem bridge (P : Geo.Drawing G) (hG : IsFiveConnected G) : CombPlanar G := by
  classical
  set σ := Geo.rot P
  have hσ : IsRotation G σ := ⟨Geo.rot_fst P, Geo.rot_transitive P⟩
  refine ⟨σ, hσ, ?_⟩
  have hF : numFaces G σ = numOrbits (σ * dartSymm G) := rfl
  -- upper bound (Euler's inequality)
  have hup : (n : ℤ) - G.edgeSet.ncard + numFaces G σ ≤ 2 := by
    have h := euler_le (dartSymm G) (dartSymm_invol G) (dartSymm_ne G) σ
    rw [numComp_eq_one hσ hG] at h
    unfold eulerChar at h
    rw [numOrbits_rot hσ (exists_dart_of_five hG), numOrbits_dartSymm] at h
    push_cast at h; rw [hF]; linarith
  -- lower bound from the winding functions of fundamental cycles
  obtain ⟨R, hRpre, hRdisj, hRface, hRtr⟩ := Geo.exists_regions P
  choose sR hsR hsRtr using hRtr
  have hconn : G.Connected := by
    rw [connected_iff]
    exact ⟨fun u v => reach_of_five hG u v, ⟨⟨0, by have := hG.1; omega⟩⟩⟩
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  set N := G.edgeFinset \ T.edgeFinset with hN
  set M := N.card
  let eN : Fin M ≃ N := N.equivFin.symm
  have hrep : ∀ k : Fin M, ∃ x y : Fin n, s(x, y) = (eN k).1 ∧ G.Adj x y ∧ ¬ T.Adj x y := by
    intro k
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (eN k).1
    have hk : s(x, y) ∈ G.edgeFinset \ T.edgeFinset := by
      have h0 := (eN k).2
      rw [← hxy] at h0
      exact h0
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at hk
    exact ⟨x, y, hxy, hk.1, hk.2⟩
  choose xk yk hek hGk hTk using hrep
  have hpoly : ∀ k : Fin M, ∃ (m : ℕ) (c : Fin (m + 1) → Fin n), c (Fin.last m) = xk k ∧
      c 0 = yk k ∧ ∀ i : Fin (m + 1), i ≠ Fin.last m → T.Adj (c i) (c (finRotate _ i)) :=
    fun k => exists_polygon hT.connected
  choose mk ck hcl hc0 hcT using hpoly
  let w : (k : Fin M) → Fin (mk k + 1) → ℂ := fun k i => P.z (ck k i)
  -- every polygon edge is a graph edge
  have hedge : ∀ k (i : Fin (mk k + 1)), G.Adj (ck k i) (ck k (finRotate _ i)) := by
    intro k i
    by_cases hi : i = Fin.last (mk k)
    · subst hi; rw [finRotate_last, hcl, hc0]; exact hGk k
    · exact hTG (hcT k i hi)
  have hpolyG : ∀ k, Wind.poly (w k) ⊆ Geo.gset P := by
    intro k q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
    exact (Geo.mem_gset P).2 ⟨_, _, hedge k i, hi⟩
  have hdisj : ∀ k d, Disjoint (R d) (Wind.poly (w k)) := fun k d =>
    (hRdisj d).mono_right (hpolyG k)
  -- the point used to read off values
  let pt : G.Dart → ℂ := fun d =>
    P.z d.fst + (P.z d.snd - P.z d.fst) / 2 + ((-sR d : ℝ) : ℂ) * I * (P.z d.snd - P.z d.fst)
  have hpt : ∀ d, pt d ∈ R d := fun d => hsRtr d (sR d) ⟨hsR d, le_rfl⟩
  let val : Fin M → G.Dart → ℝ := fun k d => Wind.W (w k) (pt d)
  have hconst : ∀ k d q, q ∈ R d → Wind.W (w k) q = val k d := fun k d q hq =>
    Wind.W_const (w k) (hRpre d) (hdisj k d) hq (hpt d)
  have hface : ∀ k d, val k ((σ * dartSymm G) d) = val k d := by
    intro k d
    show val k (Geo.rot P d.symm) = val k d
    obtain ⟨q, hq1, hq2⟩ := hRface d
    rw [← hconst k _ q hq2, hconst k d q hq1]
  let F : G.Dart → (Fin M → ℝ) := fun d k => val k d
  have hFcyc : ∀ a b, SameCycle (σ * dartSymm G) a b → F a = F b := by
    intro a b hab
    have := pred_of_sameCycle (σ := σ * dartSymm G) (P := fun z => F z = F a)
      (fun z => by
        show F ((σ * dartSymm G) z) = F a ↔ F z = F a
        have : F ((σ * dartSymm G) z) = F z := funext fun k => hface k z
        rw [this]) rfl hab
    exact this.symm
  let Q := Quotient (SameCycle.setoid (σ * dartSymm G))
  let Fq : Q → (Fin M → ℝ) := Quotient.lift F hFcyc
  have hne : Nonempty Q := by
    obtain ⟨d, -⟩ := exists_dart_of_five hG ⟨0, by have := hG.1; omega⟩
    exact ⟨Quotient.mk _ d⟩
  -- values along the transversal of a non-tree edge
  have hsep : ∀ k : Fin M, ∃ q q' : Q, Fq q k ≠ Fq q' k ∧ ∀ j ≠ k, Fq q j = Fq q' j := by
    intro k
    let dk : G.Dart := ⟨(xk k, yk k), hGk k⟩
    set A := P.z (xk k)
    set B := P.z (yk k)
    have hAB : A ≠ B := fun h => (hGk k).ne (P.inj h)
    set ε := min (sR dk) (sR dk.symm)
    have hε : 0 < ε := lt_min (hsR dk) (hsR dk.symm)
    have hplus : ∀ j, ∀ x ∈ Set.Ioo 0 ε, Wind.W (w j) (Wind.tr A B x) = val j dk.symm := by
      intro j x hx
      apply hconst j dk.symm
      rw [← Wind.tr_swap]
      exact hsRtr dk.symm x ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩
    have hminus : ∀ j, ∀ x ∈ Set.Ioo 0 ε, Wind.W (w j) (Wind.tr A B (-x)) = val j dk := by
      intro j x hx
      exact hconst j dk _ (hsRtr dk x ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩)
    refine ⟨Quotient.mk _ dk.symm, Quotient.mk _ dk, ?_, ?_⟩
    · show val k dk.symm ≠ val k dk
      refine Wind.jump (w k) (Fin.last (mk k)) hAB (by show P.z (ck k (Fin.last (mk k))) = P.z (xk k); rw [hcl]) ?_ ?_ hε
        (hplus k) (hminus k)
      · show P.z (ck k (finRotate _ (Fin.last (mk k)))) = P.z (yk k)
        rw [finRotate_last, hc0]
      · intro i hi
        apply midpoint_not_mem P (hGk k) (hTG (hcT k i hi))
        intro h
        apply hTk k
        rw [← SimpleGraph.mem_edgeSet, h]; exact hcT k i hi
    · intro j hjk
      show val j dk.symm = val j dk
      refine Wind.nojump (w j) ?_ hε (hplus j) (hminus j)
      intro hmem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
      apply midpoint_not_mem P (hGk k) (hedge j i) _ hi
      intro h
      by_cases hil : i = Fin.last (mk j)
      · subst hil
        rw [finRotate_last, hcl, hc0, hek, hek] at h
        exact hjk (eN.injective (Subtype.ext h)).symm
      · apply hTk k
        rw [← SimpleGraph.mem_edgeSet, h]; exact hcT j i hil
  have hcard := card_ge_of_separating Fq hsep
  have hQ : Nat.card Q = numFaces G σ := rfl
  rw [hQ] at hcard
  -- count the non-tree edges
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_subset_edgeFinset.2 hTG
  have hMcard : M + T.edgeFinset.card = G.edgeFinset.card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    exact this
  have htree := hT.card_edgeFinset
  rw [Fintype.card_fin] at htree
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [hE]
  have : (2 : ℤ) ≤ n - G.edgeFinset.card + numFaces G σ := by omega
  linarith [hup, hE]

/-- A straight-line drawing in `ℝ × ℝ` gives one in `ℂ`. -/
lemma drawing_of_planar (hP : S_mo_475406.IsPlanar G) : Nonempty (Geo.Drawing G) := by
  obtain ⟨p, hinj, hv, ho⟩ := hP
  let L : (ℝ × ℝ) ≃ₗ[ℝ] ℂ := Complex.equivRealProdLm.symm
  have eS : ∀ x y, segment ℝ (L x) (L y) = L '' segment ℝ x y := fun x y =>
    (image_segment (𝕜 := ℝ) L.toLinearMap.toAffineMap x y).symm
  have eO : ∀ x y, openSegment ℝ (L x) (L y) = L '' openSegment ℝ x y := fun x y =>
    (image_openSegment (𝕜 := ℝ) L.toLinearMap.toAffineMap x y).symm
  refine ⟨⟨fun v => L (p v), L.injective.comp hinj, ?_, ?_⟩⟩
  · intro a b v hab hva hvb hmem
    rw [eS] at hmem
    obtain ⟨y, hy, hyv⟩ := hmem
    have : y = p v := L.injective hyv
    exact hv a b v hab hva hvb (this ▸ hy)
  · intro a b c d hab hcd hne
    have h := ho a b c d hab hcd hne
    rw [eO, eO]
    exact (Set.disjoint_image_iff L.injective).2 h

end OMA.M475406

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475406.main) := by
  rintro ⟨n, G, h5, hP, hperf⟩
  classical
  have h5' := OMA.M475406.five_of_five h5
  obtain ⟨D⟩ := OMA.M475406.drawing_of_planar hP
  exact OMA.M475406.core_proof n G (OMA.M475406.bridge D h5') h5' hperf
