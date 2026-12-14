import OMAStatements.S_mo_156072
import Mathlib.Computability.Halting

/-
Crux: For every nonempty finite linearly ordered type X and every E : X → X → Prop,
there exist a finite type Y with two linear orders R and S, a point c : Y, and an
embedding a : X → Y with the following properties. For every y : Y, y is in the
image of a iff c <ₛ y and there exists d <ₛ c immediately preceding y in R.
For every x z : X, x ≤ z iff a x ≤ᵣ a z, and E x z iff there exists y : Y
with c <ₛ y outside the image of a such that a x is the greatest image point
below y in R and a z is the greatest image point below y in S.
-/

namespace OMA.TwoOrders

open OMA.S_mo_156072

private def negF (p : Formula n) : Formula n := .imp p .falsum
private def andF (p q : Formula n) : Formula n := negF (.imp p (negF q))
private def exF (p : Formula (n + 1)) : Formula n := negF (.all (negF p))

@[simp] private theorem realize_neg (p : Formula n) (R S : X → X → Prop) (v) :
    (negF p).Realize R S v ↔ ¬ p.Realize R S v := Iff.rfl

@[simp] private theorem realize_and (p q : Formula n) (R S : X → X → Prop) (v) :
    (andF p q).Realize R S v ↔ p.Realize R S v ∧ q.Realize R S v := by
  classical
  change (¬ (p.Realize R S v → ¬ q.Realize R S v)) ↔ _
  tauto

@[simp] private theorem realize_ex (p : Formula (n + 1)) (R S : X → X → Prop) (v) :
    (exF p).Realize R S v ↔ ∃ x, p.Realize R S (Fin.cons x v) := by
  classical
  exact not_forall_not

private def atom (s : Bool) (i j : Fin n) : Formula n :=
  if s then .relS i j else .relR i j

private def strictF (s : Bool) (i j : Fin n) : Formula n :=
  andF (atom s i j) (negF (.equal i j))

private def immediateF (i j : Fin n) : Formula n :=
  andF (strictF false i j)
    (.all (negF (andF (strictF false i.succ 0) (strictF false 0 j.succ))))

private def anchorF (c y : Fin n) : Formula n :=
  andF (strictF true c y)
    (exF (andF (strictF true 0 c.succ) (immediateF 0 y.succ)))

private def lastF (s : Bool) (c x y : Fin n) : Formula n :=
  andF (strictF s x y)
    (.all (negF (andF (anchorF c.succ 0)
      (andF (strictF s x.succ 0) (strictF s 0 y.succ)))))

private def edgeF (c x z : Fin n) : Formula n :=
  exF (andF (strictF true c.succ 0)
    (andF (negF (anchorF c.succ 0))
      (andF (lastF false c.succ x.succ 0) (lastF true c.succ z.succ 0))))

private def ltOf (R : X → X → Prop) (x y : X) : Prop := R x y ∧ x ≠ y

private def Anchor (R S : X → X → Prop) (c y : X) : Prop :=
  ltOf S c y ∧ ∃ d, ltOf S d c ∧ ltOf R d y ∧
    ∀ u, ¬ (ltOf R d u ∧ ltOf R u y)

private def Last (A : X → Prop) (R : X → X → Prop) (x y : X) : Prop :=
  ltOf R x y ∧ ∀ u, ¬ (A u ∧ ltOf R x u ∧ ltOf R u y)

private def Edge (R S : X → X → Prop) (c x z : X) : Prop :=
  ∃ y, ltOf S c y ∧ ¬ Anchor R S c y ∧
    Last (Anchor R S c) R x y ∧ Last (Anchor R S c) S z y

@[simp] private theorem realize_strict (R S : X → X → Prop) (s : Bool)
    (i j : Fin n) (v : Fin n → X) :
    (strictF s i j).Realize R S v ↔ ltOf (if s then S else R) (v i) (v j) := by
  cases s <;> simp [strictF, atom, ltOf, Formula.Realize]

@[simp] private theorem realize_immediate (R S : X → X → Prop) (i j : Fin n)
    (v : Fin n → X) :
    (immediateF i j).Realize R S v ↔
      ltOf R (v i) (v j) ∧ ∀ u, ¬ (ltOf R (v i) u ∧ ltOf R u (v j)) := by
  simp [immediateF, Formula.Realize.eq_6]

@[simp] private theorem realize_anchor (R S : X → X → Prop) (c y : Fin n)
    (v : Fin n → X) :
    (anchorF c y).Realize R S v ↔ Anchor R S (v c) (v y) := by
  simp [anchorF, Anchor, and_assoc]

@[simp] private theorem realize_last (R S : X → X → Prop) (s : Bool)
    (c x y : Fin n) (v : Fin n → X) :
    (lastF s c x y).Realize R S v ↔
      Last (Anchor R S (v c)) (if s then S else R) (v x) (v y) := by
  simp [lastF, Last, Formula.Realize.eq_6]

@[simp] private theorem realize_edge (R S : X → X → Prop) (c x z : Fin n)
    (v : Fin n → X) :
    (edgeF c x z).Realize R S v ↔ Edge R S (v c) (v x) (v z) := by
  simp [edgeF, Edge]

private def translate : {n m : ℕ} → Formula n → Fin m → (Fin n → Fin m) → Formula m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, _, f => .equal (f i) (f j)
  | _, _, .relR i j, _, f => .relR (f i) (f j)
  | _, _, .relS i j, c, f => edgeF c (f i) (f j)
  | _, _, .imp p q, c, f => .imp (translate p c f) (translate q c f)
  | _, _, .all p, c, f =>
    .all (.imp (anchorF c.succ 0) (translate p c.succ (Fin.cons 0 (Fin.succ ∘ f))))

private theorem realize_translate (R S : X → X → Prop) (p : Formula n)
    (c : Fin m) (f : Fin n → Fin m) (v : Fin m → X)
    (w : Fin n → {x // Anchor R S (v c) x}) (hw : ∀ i, (w i).val = v (f i)) :
    (translate p c f).Realize R S v ↔
      p.Realize (fun x y => R x.val y.val) (fun x y => Edge R S (v c) x.val y.val) w := by
  induction p generalizing m with
  | falsum => rfl
  | equal i j => simp [translate, Formula.Realize, ← hw, Subtype.ext_iff]
  | relR i j => simp [translate, Formula.Realize, hw]
  | relS i j => simp [translate, Formula.Realize, hw, realize_edge]
  | imp p q hp hq =>
    exact imp_congr (hp c f v w hw) (hq c f v w hw)
  | all p hp =>
    change (∀ x, (anchorF c.succ 0).Realize R S (Fin.cons x v) →
      (translate p c.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize R S (Fin.cons x v)) ↔ _
    simp only [realize_anchor, Fin.cons_succ, Fin.cons_zero, Formula.Realize.eq_6]
    have aux (x : X) (hx : Anchor R S (v c) x) :
        (translate p c.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize R S (Fin.cons x v) ↔
        p.Realize (fun x y => R x.val y.val) (fun x y => Edge R S (v c) x.val y.val)
          (Fin.cons ⟨x, hx⟩ w) := by
      apply hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hw j
    exact ⟨fun h x => (aux x.val x.property).mp (h x.val x.property),
      fun h x hx => (aux x hx).mpr (h ⟨x, hx⟩)⟩

private inductive Point {X : Type} (E : X → X → Prop)
  | cut
  | mark (x : X)
  | node (x : X)
  | edge (x y : X) (h : E x y)

private def rKey {X : Type} {E : X → X → Prop} :
    Point E → (WithBot X ×ₗ (Fin 3 ×ₗ WithBot X))
  | .cut => toLex (⊥, toLex (0, ⊥))
  | .mark x => toLex (x, toLex (0, ⊥))
  | .node x => toLex (x, toLex (1, ⊥))
  | .edge x y _ => toLex (x, toLex (2, y))

private def sKey {X : Type} {E : X → X → Prop} :
    Point E → (Fin 3 ×ₗ (WithBot X ×ₗ (Fin 2 ×ₗ WithBot X)))
  | .cut => toLex (1, toLex (⊥, toLex (0, ⊥)))
  | .mark x => toLex (0, toLex (x, toLex (0, ⊥)))
  | .node x => toLex (2, toLex (x, toLex (0, ⊥)))
  | .edge x y _ => toLex (2, toLex (y, toLex (1, x)))

private theorem rKey_injective {E : X → X → Prop} : Function.Injective (@rKey X E) := by
  intro a b h
  cases a <;> cases b <;> simpa [rKey] using h

private theorem sKey_injective {E : X → X → Prop} : Function.Injective (@sKey X E) := by
  intro a b h
  cases a <;> cases b <;> simp_all [sKey, and_comm]

private def modelR [LinearOrder X] {E : X → X → Prop} (a b : Point E) : Prop :=
  rKey a ≤ rKey b

private def modelS [LinearOrder X] {E : X → X → Prop} (a b : Point E) : Prop :=
  sKey a ≤ sKey b

private theorem orderOf [LinearOrder Y] {f : X → Y} (hf : Function.Injective f) :
    IsOrder (fun x y => f x ≤ f y) :=
  ⟨fun _ _ => le_total _ _, fun _ _ h₁ h₂ => hf (le_antisymm h₁ h₂),
    fun _ _ _ => le_trans⟩

private theorem ltOf_key [LinearOrder Y] {f : X → Y} (hf : Function.Injective f)
    (x y : X) : ltOf (fun u v => f u ≤ f v) x y ↔ f x < f y := by
  rw [lt_iff_le_and_ne]
  exact and_congr_right' hf.ne_iff.symm

@[simp] private theorem ltOf_modelR [LinearOrder X] {E : X → X → Prop} (a b : Point E) :
    ltOf modelR a b ↔ rKey a < rKey b :=
  ltOf_key rKey_injective a b

@[simp] private theorem ltOf_modelS [LinearOrder X] {E : X → X → Prop} (a b : Point E) :
    ltOf modelS a b ↔ sKey a < sKey b :=
  ltOf_key sKey_injective a b

private theorem anchor_model [LinearOrder X] {E : X → X → Prop} (a : Point E) :
    Anchor modelR modelS .cut a ↔ ∃ x, a = .node x := by
  cases a with
  | cut => simp [Anchor]
  | mark x => simp [Anchor, sKey, Prod.Lex.lt_iff]
  | node x =>
    simp only [Point.node.injEq, exists_eq', iff_true]
    refine ⟨?_, .mark x, ?_, ?_, ?_⟩
    · simp [sKey, Prod.Lex.lt_iff]
    · simp [sKey, Prod.Lex.lt_iff]
    · simp [rKey, Prod.Lex.lt_iff]
    · intro u h
      cases u <;> simp [rKey, Prod.Lex.lt_iff] at h
      all_goals grind
  | edge x y h =>
    have hn (z : X) : (Point.edge x y h : Point E) ≠ .node z := by
      intro he
      cases he
    simp only [hn, exists_false, iff_false]
    rintro ⟨_, d, hd, hdr, hi⟩
    cases d with
    | cut => simpa using hd
    | mark z =>
      have hzx : z ≤ x := by
        simpa [rKey, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hdr
      apply hi (.node x)
      constructor
      · simpa [rKey, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hzx
      · simp [rKey, Prod.Lex.lt_iff]
    | node z => simpa [sKey, Prod.Lex.lt_iff] using hd
    | edge u v hv => simpa [sKey, Prod.Lex.lt_iff] using hd

private theorem edge_model [LinearOrder X] {E : X → X → Prop} (x y : X) :
    Edge modelR modelS (Point.cut : Point E) (.node x) (.node y) ↔ E x y := by
  have lastR (u v : X) (h : E u v) :
      Last (Anchor modelR modelS Point.cut) modelR (.node x) (.edge u v h) ↔ x = u := by
    simp only [Last, anchor_model, ltOf_modelR]
    constructor
    · rintro ⟨hu, hn⟩
      have hxu : x ≤ u := by simpa [rKey, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hu
      by_contra hne
      apply hn (.node u)
      exact ⟨⟨u, rfl⟩, by simpa [rKey, Prod.Lex.lt_iff] using lt_of_le_of_ne hxu hne,
        by simp [rKey, Prod.Lex.lt_iff]⟩
    · rintro rfl
      refine ⟨by simp [rKey, Prod.Lex.lt_iff], ?_⟩
      rintro _ ⟨⟨z, rfl⟩, hz, hz'⟩
      simp [rKey, Prod.Lex.lt_iff] at hz hz'
      grind
  have lastS (u v : X) (h : E u v) :
      Last (Anchor modelR modelS Point.cut) modelS (.node y) (.edge u v h) ↔ y = v := by
    simp only [Last, anchor_model, ltOf_modelS]
    constructor
    · rintro ⟨hv, hn⟩
      have hyv : y ≤ v := by simpa [sKey, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hv
      by_contra hne
      apply hn (.node v)
      exact ⟨⟨v, rfl⟩, by simpa [sKey, Prod.Lex.lt_iff] using lt_of_le_of_ne hyv hne,
        by simp [sKey, Prod.Lex.lt_iff]⟩
    · rintro rfl
      refine ⟨by simp [sKey, Prod.Lex.lt_iff], ?_⟩
      rintro _ ⟨⟨z, rfl⟩, hz, hz'⟩
      simp [sKey, Prod.Lex.lt_iff] at hz hz'
      grind
  constructor
  · rintro ⟨p, hp, hnp, hR, hS⟩
    cases p with
    | cut => simpa using hp
    | mark z => simpa [sKey, Prod.Lex.lt_iff] using hp
    | node z => exact (hnp ((anchor_model _).mpr ⟨z, rfl⟩)).elim
    | edge u v h =>
      rw [lastR u v h] at hR
      rw [lastS u v h] at hS
      rwa [hR, hS]
  · intro h
    exact ⟨.edge x y h, by simp [sKey, Prod.Lex.lt_iff],
      by simp [anchor_model], (lastR x y h).mpr rfl, (lastS x y h).mpr rfl⟩

private theorem nodeR [LinearOrder X] {E : X → X → Prop} (x y : X) :
    modelR (Point.node x : Point E) (.node y) ↔ x ≤ y := by
  simp [modelR, le_iff_lt_or_eq, rKey, Prod.Lex.lt_iff]

private theorem realize_map (p : Formula n) (R S : X → X → Prop) (R' S' : Y → Y → Prop)
    (f : X → Y) (hi : Function.Injective f) (hs : Function.Surjective f)
    (hR : ∀ x y, R' (f x) (f y) ↔ R x y) (hS : ∀ x y, S' (f x) (f y) ↔ S x y)
    (v : Fin n → X) : p.Realize R' S' (f ∘ v) ↔ p.Realize R S v := by
  induction p with
  | falsum => rfl
  | equal i j => exact hi.eq_iff
  | relR i j => exact hR _ _
  | relS i j => exact hS _ _
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | all p hp =>
    change (∀ y, p.Realize R' S' (Fin.cons y (f ∘ v))) ↔
      (∀ x, p.Realize R S (Fin.cons x v))
    have he (x : X) : Fin.cons (f x) (f ∘ v) = f ∘ Fin.cons x v := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro h x
      apply (hp _).mp
      rw [← he]
      exact h _
    · intro h y
      obtain ⟨x, rfl⟩ := hs y
      rw [he]
      exact (hp _).mpr (h x)

private def gSat (p : Formula 0) : Prop :=
  ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (R S : X → X → Prop),
    IsOrder R ∧ p.Realize R S Fin.elim0

private def asOrders (p : Formula 0) : Formula 0 :=
  exF (andF (exF (anchorF (1 : Fin 2) 0)) (translate p 0 Fin.elim0))

private theorem asOrders_sat (p : Formula 0) :
    ¬ Valid (negF (asOrders p)) ↔ gSat p := by
  classical
  constructor
  · intro h
    unfold Valid at h
    push_neg at h
    obtain ⟨X, hfin, hnon, R, S, hR, _, v, hv⟩ := h
    have hp : (asOrders p).Realize R S v := by simpa using hv
    obtain ⟨c, hc, ht⟩ := (realize_ex _ _ _ _).mp hp
      |>.imp fun _ h => (realize_and _ _ _ _ _).mp h
    simp only [realize_ex, realize_anchor, Fin.cons_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ] at hc
    let Y := {x // Anchor R S c x}
    haveI : Nonempty Y := ⟨⟨hc.choose, hc.choose_spec⟩⟩
    refine ⟨Y, inferInstance, inferInstance, fun x y => R x.val y.val,
      fun x y => Edge R S c x.val y.val, ?_, ?_⟩
    · exact ⟨fun x y => hR.1 x.val y.val,
        fun x y h₁ h₂ => Subtype.ext (hR.2.1 x.val y.val h₁ h₂),
        fun x y z => hR.2.2 x.val y.val z.val⟩
    · exact (realize_translate R S p 0 Fin.elim0 (Fin.cons c v) Fin.elim0
        (fun i => i.elim0)).mp ht
  · rintro ⟨X, hfin, hnon, R, E, hR, hp⟩ h
    letI : LinearOrder X :=
      { le := R
        le_refl := fun x => (hR.1 x x).elim id id
        le_trans := fun _ _ _ => hR.2.2 _ _ _
        le_antisymm := fun _ _ => hR.2.1 _ _
        le_total := hR.1
        toDecidableLE := Classical.decRel _ }
    haveI : Finite (WithBot X ×ₗ (Fin 3 ×ₗ WithBot X)) := by
      change Finite (Option X × (Fin 3 × Option X))
      infer_instance
    haveI : Finite (Point E) := Finite.of_injective rKey rKey_injective
    haveI : Nonempty (Point E) := ⟨.cut⟩
    have hreal := h (Point E) modelR modelS (orderOf rKey_injective)
      (orderOf sKey_injective) Fin.elim0
    apply (realize_neg _ _ _ _).mp hreal
    apply (realize_ex _ _ _ _).mpr
    refine ⟨.cut, (realize_and _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · obtain ⟨x⟩ := hnon
      exact (realize_ex _ _ _ _).mpr
        ⟨.node x, (realize_anchor _ _ _ _ _).mpr ((anchor_model _).mpr ⟨x, rfl⟩)⟩
    · apply (realize_translate modelR modelS p 0 Fin.elim0
        (Fin.cons (Point.cut : Point E) Fin.elim0) Fin.elim0 (fun i => i.elim0)).mpr
      let f (x : X) : {a : Point E // Anchor modelR modelS .cut a} :=
        ⟨.node x, (anchor_model _).mpr ⟨x, rfl⟩⟩
      have hi : Function.Injective f := fun _ _ he => Point.node.inj (congrArg Subtype.val he)
      have hs : Function.Surjective f := by
        intro a
        obtain ⟨x, hx⟩ := (anchor_model a.val).mp a.property
        exact ⟨x, Subtype.ext hx.symm⟩
      have H := (realize_map p R E (fun x y => modelR x.val y.val)
        (fun x y => Edge modelR modelS (Point.cut : Point E) x.val y.val)
        f hi hs (nodeR (E := E)) (edge_model (E := E)) Fin.elim0).mpr hp
      have hv : f ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → {a : Point E //
          Anchor modelR modelS .cut a}) := funext fun i => i.elim0
      rwa [hv] at H

private theorem code_inj (p q : Formula n) (h : p.code = q.code) : p = q := by
  induction p with
  | falsum =>
    cases q <;> simp_all [Formula.code]
  | equal i j =>
    cases q <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | relR i j =>
    cases q <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | relS i j =>
    cases q <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | imp p r hp hr =>
    cases q <;> simp only [Formula.code, Nat.succ.injEq, Nat.pair_eq_pair,
      Formula.imp.injEq] at h ⊢ <;> aesop
  | all p hp =>
    cases q <;> simp only [Formula.code, Nat.succ.injEq, Nat.pair_eq_pair,
      Formula.all.injEq] at h ⊢ <;> aesop

private theorem theory_code (p : Formula n) : theory (Nat.pair n p.code) ↔ Valid p := by
  constructor
  · rintro ⟨m, q, h, hq⟩
    obtain ⟨rfl, he⟩ := Nat.pair_eq_pair.mp h
    rwa [code_inj p q he] at *
  · intro h
    exact ⟨n, p, rfl, h⟩

private def leastF (i : Fin n) : Formula n :=
  .all (.relR i.succ 0)

private def anchor0F (i : Fin n) : Formula n :=
  exF (andF (leastF 0) (anchorF 0 i.succ))

private def rankZeroF (m : ℕ) : Formula (m + 1) :=
  .all (negF (andF (anchor0F 0) (strictF false 0 (0 : Fin (m + 1)).succ)))

private def rankStepF (m : ℕ) : Formula (m + 2) :=
  andF (anchor0F 0) (andF (strictF false 0 (0 : Fin (m + 1)).succ)
    (.all (negF (andF (anchor0F 0)
      (andF (strictF false (0 : Fin (m + 2)).succ 0)
        (strictF false 0 (0 : Fin (m + 1)).succ.succ))))))

private def rankF : ℕ → (m : ℕ) → Formula (m + 1)
  | 0, m => rankZeroF m
  | k + 1, m => exF (andF (rankStepF m) (rankF k (m + 1)))

private def tests (p : Formula 1) : Formula 1 :=
  exF (andF (leastF 0)
    (andF (anchorF 0 (1 : Fin 2)) (translate p 0 (fun _ => 1))))

private def query (p : Formula 1) (k : ℕ) : Formula 0 :=
  negF (exF (andF (rankF k 0) (tests p)))

private def impCode (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b) + 1
private def negCode (a : ℕ) : ℕ := impCode a 0
private def andCode (a b : ℕ) : ℕ := negCode (impCode a (negCode b))
private def allCode (a : ℕ) : ℕ := Nat.pair 4 a + 1
private def exCode (a : ℕ) : ℕ := negCode (allCode (negCode a))

private theorem primImp : Primrec₂ impCode :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 3) Primrec₂.natPair)

private theorem primNeg : Primrec negCode :=
  primImp.comp Primrec.id (Primrec.const 0)

private theorem primAll : Primrec allCode :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 4) Primrec.id)

private theorem primAnd : Primrec₂ andCode :=
  primNeg.comp (primImp.comp Primrec.fst (primNeg.comp Primrec.snd))

private theorem primEx : Primrec exCode := primNeg.comp (primAll.comp primNeg)

@[simp] private theorem code_neg (p : Formula n) : (negF p).code = negCode p.code := rfl
@[simp] private theorem code_and (p q : Formula n) :
    (andF p q).code = andCode p.code q.code := rfl
@[simp] private theorem code_ex (p : Formula (n + 1)) : (exF p).code = exCode p.code := rfl

private def rankCode (k : ℕ) : ℕ :=
  Nat.rec (rankZeroF 0).code (fun _ h => exCode (andCode (rankStepF 0).code h)) k

private theorem code_rank (k m : ℕ) : (rankF k m).code = rankCode k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [rankF, rankCode, code_ex, code_and, ih]
    rfl

private theorem computable_query (p : Formula 1) :
    Computable (fun k => Nat.pair 0 (query p k).code) := by
  have hc : Computable rankCode := by
    refine Computable.nat_rec (f := id) (g := fun _ => (rankZeroF 0).code)
      (h := fun _ b => exCode (andCode (rankStepF 0).code b.2))
      Computable.id (Computable.const _) ?_
    exact (primEx.comp (primAnd.comp (Primrec.const _) (Primrec.snd.comp Primrec.snd))).to_comp
  have hq := (Primrec₂.natPair.comp (Primrec.const 0)
    (primNeg.comp (primEx.comp (primAnd.comp Primrec.id (Primrec.const (tests p).code))))).to_comp
  exact (hq.comp hc).of_eq (fun k => by simp [query, code_rank])

private def Rank (R : X → X → Prop) : ℕ → X → Prop
  | 0, x => ∀ y, ¬ ltOf R y x
  | k + 1, x => ∃ y, Last (fun _ => True) R y x ∧ Rank R k y

@[simp] private theorem realize_least (R S : X → X → Prop) (i : Fin n) (v : Fin n → X) :
    (leastF i).Realize R S v ↔ ∀ x, R (v i) x := by
  simp [leastF, Formula.Realize.eq_6, Formula.Realize.eq_3]

private theorem realize_anchor0 (R S : X → X → Prop) (hR : IsOrder R)
    (c : X) (hc : ∀ x, R c x) (i : Fin n) (v : Fin n → X) :
    (anchor0F i).Realize R S v ↔ Anchor R S c (v i) := by
  simp only [anchor0F, realize_ex, realize_and, realize_least, realize_anchor,
    Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨d, hd, ha⟩
    have he := hR.2.1 _ _ (hd c) (hc d)
    rwa [he] at ha
  · exact fun ha => ⟨c, hc, ha⟩

private theorem realize_rank (R S : X → X → Prop) (hR : IsOrder R)
    (c : X) (hc : ∀ x, R c x) (k m : ℕ) (v : Fin (m + 1) → X)
    (hx : Anchor R S c (v 0)) :
    (rankF k m).Realize R S v ↔
      Rank (fun x y : {x // Anchor R S c x} => R x.val y.val) k ⟨v 0, hx⟩ := by
  have he (x y : {x // Anchor R S c x}) : ltOf (fun u w => R u.val w.val) x y ↔
      ltOf R x.val y.val := and_congr_right' (not_congr Subtype.ext_iff)
  induction k generalizing m with
  | zero =>
    simp only [rankF, rankZeroF, Formula.Realize.eq_6, realize_neg,
      realize_and, realize_anchor0 R S hR c hc, realize_strict, Bool.false_eq_true,
      if_false, Fin.cons_zero, Fin.cons_succ, Rank, he, Subtype.forall]
    tauto
  | succ k ih =>
    simp only [rankF, realize_ex, realize_and, rankStepF, realize_anchor0 R S hR c hc,
      realize_strict, Formula.Realize.eq_6, realize_neg, Bool.false_eq_true,
      if_false, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨y, ⟨hy, hyx, hlast⟩, hr⟩
      refine ⟨⟨y, hy⟩, ⟨(he _ _).mpr hyx, ?_⟩, (ih _ _ hy).mp hr⟩
      rintro z ⟨_, h₁, h₂⟩
      exact hlast z.val ⟨z.property, (he _ _).mp h₁, (he _ _).mp h₂⟩
    · rintro ⟨y, ⟨hyx, hlast⟩, hr⟩
      refine ⟨y.val, ⟨y.property, (he _ _).mp hyx, ?_⟩, (ih _ _ y.property).mpr hr⟩
      rintro z ⟨hz, h₁, h₂⟩
      exact hlast ⟨z, hz⟩ ⟨trivial, (he _ _).mpr h₁, (he _ _).mpr h₂⟩

private theorem rank_map (R : X → X → Prop) (R' : Y → Y → Prop) (f : X → Y)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hR : ∀ x y, R' (f x) (f y) ↔ R x y) (k : ℕ) (x : X) :
    Rank R' k (f x) ↔ Rank R k x := by
  have hlt (u v) : ltOf R' (f u) (f v) ↔ ltOf R u v :=
    and_congr (hR _ _) (not_congr hi.eq_iff)
  have hlast (u v) : Last (fun _ => True) R' (f u) (f v) ↔
      Last (fun _ => True) R u v := by
    simp only [Last, hlt, true_and]
    constructor
    · exact fun ⟨h, hh⟩ => ⟨h, fun z hz => hh (f z) ⟨(hlt _ _).mpr hz.1, (hlt _ _).mpr hz.2⟩⟩
    · rintro ⟨h, hh⟩
      refine ⟨h, ?_⟩
      intro z
      obtain ⟨u, rfl⟩ := hs z
      simpa only [hlt] using hh u
  induction k generalizing x with
  | zero =>
    constructor
    · exact fun h y hy => h (f y) ((hlt _ _).mpr hy)
    · intro h y
      obtain ⟨z, rfl⟩ := hs y
      simpa only [hlt] using h z
  | succ k ih =>
    constructor
    · rintro ⟨y, hy, hh⟩
      obtain ⟨z, rfl⟩ := hs y
      exact ⟨z, (hlast _ _).mp hy, (ih _).mp hh⟩
    · rintro ⟨y, hy, hh⟩
      exact ⟨f y, (hlast _ _).mpr hy, (ih _).mpr hh⟩

private theorem rank_fin (x : Fin N) (k : ℕ) :
    Rank (fun a b : Fin N => a ≤ b) k x ↔ x.val = k := by
  have hlt (a b : Fin N) : ltOf (fun a b : Fin N => a ≤ b) a b ↔ a.val < b.val := by
    rw [← Fin.lt_def, lt_iff_le_and_ne]
    rfl
  induction k generalizing x with
  | zero =>
    simp only [Rank, hlt]
    constructor
    · intro h
      by_contra hn
      have hz : 0 < x.val := by omega
      exact h ⟨0, by omega⟩ hz
    · intro h y
      omega
  | succ k ih =>
    simp only [Rank, Last, hlt, true_and, ih]
    constructor
    · rintro ⟨y, ⟨hy, hlast⟩, hk⟩
      by_contra hn
      exact hlast ⟨y.val + 1, by omega⟩ (by simp; omega)
    · intro hx
      exact ⟨⟨k, by omega⟩, ⟨by simp; omega, fun y h => by simp at h; omega⟩, rfl⟩

private def graphSatAt (p : Formula 1) (k : ℕ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (R E : X → X → Prop) (x : X),
    IsOrder R ∧ Rank R k x ∧ p.Realize R E (Fin.cons x Fin.elim0)

private theorem query_sat (p : Formula 1) (k : ℕ) :
    ¬Valid (query p k) ↔ graphSatAt p k := by
  classical
  constructor
  · intro h
    unfold Valid at h
    push_neg at h
    obtain ⟨X, hfin, _, R, S, hR, _, v, hv⟩ := h
    have hp : (exF (andF (rankF k 0) (tests p))).Realize R S v := by
      simpa [query] using hv
    simp only [realize_ex, realize_and, tests, realize_least, realize_anchor,
      Fin.cons_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ] at hp
    obtain ⟨x, hr, c, hc, hx, ht⟩ := hp
    let Y := {y // Anchor R S c y}
    let f : Fin 1 → Fin 2 := fun _ => 1
    let w : Fin 1 → Y := Fin.cons ⟨x, hx⟩ Fin.elim0
    refine ⟨Y, inferInstance, fun x y => R x.val y.val, fun x y => Edge R S c x.val y.val,
      ⟨x, hx⟩, ?_, (realize_rank R S hR c hc _ _ _ hx).mp hr, ?_⟩
    · exact ⟨fun x y => hR.1 x.val y.val,
        fun x y h₁ h₂ => Subtype.ext (hR.2.1 x.val y.val h₁ h₂),
        fun x y z => hR.2.2 x.val y.val z.val⟩
    · exact (realize_translate R S p 0 f (Fin.cons c (Fin.cons x v)) w
        (fun i => Fin.cases rfl (fun j => j.elim0) i)).mp ht
  · rintro ⟨X, hfin, R, E, x, hR, hr, hp⟩ h
    letI : LinearOrder X :=
      { le := R
        le_refl := fun a => (hR.1 a a).elim id id
        le_trans := fun _ _ _ => hR.2.2 _ _ _
        le_antisymm := fun _ _ => hR.2.1 _ _
        le_total := hR.1
        toDecidableLE := Classical.decRel _ }
    haveI : Finite (WithBot X ×ₗ (Fin 3 ×ₗ WithBot X)) := by
      change Finite (Option X × (Fin 3 × Option X))
      infer_instance
    haveI : Finite (Point E) := Finite.of_injective rKey rKey_injective
    haveI : Nonempty (Point E) := ⟨.cut⟩
    have horderR : IsOrder (@modelR X _ E) := orderOf rKey_injective
    have hcut (a : Point E) : modelR .cut a := by
      cases a <;> simp [modelR, rKey, le_iff_lt_or_eq, Prod.Lex.lt_iff]
    let Y := {a : Point E // Anchor modelR modelS .cut a}
    let f (a : X) : Y := ⟨.node a, (anchor_model _).mpr ⟨a, rfl⟩⟩
    have hi : Function.Injective f := fun _ _ he => Point.node.inj (congrArg Subtype.val he)
    have hs : Function.Surjective f := by
      intro a
      obtain ⟨z, hz⟩ := (anchor_model a.val).mp a.property
      exact ⟨z, Subtype.ext hz.symm⟩
    have hx := (f x).property
    have hh := h (Point E) modelR modelS horderR (orderOf sKey_injective) Fin.elim0
    have hn := (realize_neg _ _ _ _).mp hh
    apply hn
    simp only [realize_ex, realize_and, tests, realize_least, realize_anchor, Fin.cons_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ]
    refine ⟨.node x, ?_, .cut, hcut, hx, ?_⟩
    · exact (realize_rank _ _ horderR _ hcut _ _ _ hx).mpr
        ((rank_map R _ f hi hs (nodeR (E := E)) k x).mpr hr)
    · apply (realize_translate modelR modelS p 0 (fun _ => 1)
        (Fin.cons (Point.cut : Point E) (Fin.cons (.node x) Fin.elim0))
        (f ∘ Fin.cons x Fin.elim0) (fun i => Fin.cases rfl (fun j => j.elim0) i)).mpr
      exact (realize_map p R E (fun x y : Y => modelR x.val y.val)
        (fun x y : Y => Edge modelR modelS .cut x.val y.val)
        f hi hs (nodeR (E := E)) (edge_model (E := E)) _).mpr hp

private theorem computable_preimage {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨d, hd⟩ := hp
  letI := d
  exact ⟨fun a => d (f a), hd.comp hf⟩

open Filter

private inductive Arith : ℕ → Type
  | eq (x y : Fin n) : Arith n
  | lt (x y : Fin n) : Arith n
  | zero (x : Fin n) : Arith n
  | succ (x y : Fin n) : Arith n
  | op (tag : Fin 4) (x y z : Fin n) : Arith n
  | conj (p q : Arith n) : Arith n
  | disj (p q : Arith n) : Arith n
  | impl (p q : Arith n) : Arith n
  | ex (p : Arith (n + 1)) : Arith n
  | all (p : Arith (n + 1)) : Arith n

private abbrev Ops := Fin 4 → ℕ → ℕ → ℕ → Prop

private def Arith.holds (N : ℕ) (A : Ops) : {n : ℕ} → Arith n → (Fin n → ℕ) → Prop
  | _, .eq x y, v => v x = v y
  | _, .lt x y, v => v x < v y
  | _, .zero x, v => v x = 0
  | _, .succ x y, v => v x + 1 = v y
  | _, .op tag x y z, v => A tag (v x) (v y) (v z)
  | _, .conj p q, v => p.holds N A v ∧ q.holds N A v
  | _, .disj p q, v => p.holds N A v ∨ q.holds N A v
  | _, .impl p q, v => p.holds N A v → q.holds N A v
  | _, .ex p, v => ∃ a < N, p.holds N A (Fin.cons a v)
  | _, .all p, v => ∀ a < N, p.holds N A (Fin.cons a v)

private def lookup (c : ℕ) : ℕ → ℕ
  | 0 => c.unpair.1
  | i + 1 => lookup c.unpair.2 i

private def exactOps : Ops :=
  ![fun x y z => x + y = z, fun x y z => x * y = z,
    fun x y z => Nat.pair x y = z, fun x y z => lookup x y = z]

private abbrev Builder := ∀ {n : ℕ}, Fin n → Fin n → Arith n

private def Sound (A : Ops) : Prop := ∀ o x y z, A o x y z → exactOps o x y z

private def Represents (p : Builder) (f : ℕ → ℕ) : Prop :=
  (∀ {N n} (A : Ops) (hA : Sound A) (v : Fin n → ℕ) (i j : Fin n),
    (p i j).holds N A v → f (v i) = v j) ∧
  (∀ {n} (v : Fin n → ℕ) (i j : Fin n), f (v i) = v j →
    ∀ᶠ N in atTop, (p i j).holds N exactOps v)

private def leftA : Builder := fun i j => .ex (.op 2 j.succ 0 i.succ)
private def rightA : Builder := fun i j => .ex (.op 2 0 j.succ i.succ)

private def compA (p q : Builder) : Builder :=
  fun i j => .ex (.conj (q i.succ 0) (p 0 j.succ))

private def pairA (p q : Builder) : Builder :=
  fun i j => .ex (.conj (p i.succ 0) (.ex (.conj (q i.succ.succ 0)
    (.op 2 (0 : Fin (_ + 1)).succ 0 j.succ.succ))))

private def baseA (p : Builder) (z t : Fin n) : Arith n :=
  .ex (.conj (p z.succ 0) (.ex (.conj (.zero 0)
    (.op 3 t.succ.succ 0 (0 : Fin (_ + 1)).succ))))

private def stepA (q : Builder) (z t i : Fin n) : Arith n :=
  .ex (.conj (.succ i.succ 0)
    (.ex (.conj (.op 3 t.succ.succ i.succ.succ 0)
      (.ex (.conj (.op 3 t.succ.succ.succ (0 : Fin (_ + 1)).succ.succ 0)
        (.ex (.conj (.op 2 i.succ.succ.succ.succ (0 : Fin (_ + 1)).succ.succ 0)
          (.ex (.conj (.op 2 z.succ.succ.succ.succ.succ (0 : Fin (_ + 1)).succ 0)
            (q 0 (0 : Fin (_ + 1)).succ.succ))))))))))

private def precA (p q : Builder) : Builder :=
  fun i j => .ex (.ex (.conj (.op 2 (0 : Fin (_ + 1)).succ 0 i.succ.succ)
    (.ex (.conj (baseA p (0 : Fin (_ + 1)).succ.succ 0)
      (.conj (.op 3 0 (0 : Fin (_ + 1)).succ j.succ.succ.succ)
        (.all (.impl (.lt 0 (0 : Fin (_ + 1)).succ.succ)
          (stepA q (0 : Fin (_ + 1)).succ.succ.succ (0 : Fin (_ + 1)).succ 0))))))))

private theorem holds_prec (p q : Builder) (N : ℕ) (A : Ops) (v : Fin m → ℕ)
    (i j : Fin m) :
    (precA p q i j).holds N A v ↔
      ∃ z < N, ∃ n < N, A 2 z n (v i) ∧ ∃ t < N,
        (∃ b < N, (p (0 : Fin (m + 1)).succ.succ.succ 0).holds N A
          (Fin.cons b (Fin.cons t (Fin.cons n (Fin.cons z v)))) ∧
          ∃ a < N, a = 0 ∧ A 3 t a b) ∧
        A 3 t n (v j) ∧
        ∀ k < N, k < n → ∃ l < N, k + 1 = l ∧ ∃ a < N, A 3 t k a ∧
          ∃ b < N, A 3 t l b ∧ ∃ c < N, A 2 k a c ∧ ∃ d < N, A 2 z c d ∧
            (q 0 (0 : Fin (m + 7)).succ.succ).holds N A
              (Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a
                (Fin.cons l (Fin.cons k (Fin.cons t (Fin.cons n (Fin.cons z v))))))))) := by
  simp only [precA, baseA, stepA, Arith.holds, Fin.cons_succ, Fin.cons_zero]

private def recVal (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ :=
  Nat.rec (f z) (fun k a => g (Nat.pair z (Nat.pair k a)))

private def traceCode (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.pair (a 0) (traceCode (fun i => a (i + 1)) n)

private theorem lookup_trace (a : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    lookup (traceCode a n) i = a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [traceCode, lookup, Nat.unpair_pair]
    | succ i =>
      simp only [traceCode, lookup, Nat.unpair_pair]
      exact ih (fun j => a (j + 1)) i (by omega)

private theorem represents_prec {p q : Builder} {f g : ℕ → ℕ}
    (hp : Represents p f) (hq : Represents q g) :
    Represents (precA p q) (Nat.unpaired (recVal f g)) := by
  constructor
  · intro N m A hA v i j h
    obtain ⟨z, hz, n, hn, hzn, t, ht, ⟨b, hb, hpb, a, ha, rfl, htb⟩, htj, hs⟩ :=
      (holds_prec p q N A v i j).mp h
    have hzn' : Nat.pair z n = v i := hA _ _ _ _ hzn
    have hbase : lookup t 0 = f z :=
      (hA _ _ _ _ htb).trans (hp.1 A hA _ _ _ hpb).symm
    have hrec (k : ℕ) (hk : k ≤ n) : lookup t k = recVal f g z k := by
      induction k with
      | zero => exact hbase
      | succ k ih =>
        obtain ⟨l, hl, rfl, a, ha, hta, b, hb, htb, c, hc, hpc, d, hd, hpd, hqb⟩ :=
          hs k (by omega) (by omega)
        have ha' : lookup t k = a := hA _ _ _ _ hta
        have hb' : lookup t (k + 1) = b := hA _ _ _ _ htb
        have hc' : Nat.pair k a = c := hA _ _ _ _ hpc
        have hd' : Nat.pair z c = d := hA _ _ _ _ hpd
        have hg' : g d = b := hq.1 A hA _ _ _ hqb
        rw [hb', ← hg', ← hd', ← hc', ← ha', ih (by omega)]
        rfl
    have he : lookup t n = v j := hA _ _ _ _ htj
    rw [← hzn', Nat.unpaired, Nat.unpair_pair]
    exact (hrec n le_rfl).symm.trans he
  · intro m v i j he
    let z := (v i).unpair.1
    let n := (v i).unpair.2
    let a := recVal f g z
    let t := traceCode a (n + 1)
    have hread (k : ℕ) (hk : k ≤ n) : lookup t k = a k :=
      lookup_trace a (n + 1) k (by omega)
    have hbase := hp.2 (Fin.cons (a 0) (Fin.cons t (Fin.cons n (Fin.cons z v))))
      (0 : Fin (m + 1)).succ.succ.succ 0 rfl
    have hstep (k : Fin n) :
        ∀ᶠ N in atTop, ∃ l < N, (k : ℕ) + 1 = l ∧ ∃ u < N, lookup t k = u ∧
          ∃ w < N, lookup t l = w ∧ ∃ c < N, Nat.pair k u = c ∧ ∃ d < N, Nat.pair z c = d ∧
            (q 0 (0 : Fin (m + 7)).succ.succ).holds N exactOps
              (Fin.cons d (Fin.cons c (Fin.cons w (Fin.cons u
                (Fin.cons l (Fin.cons k.val (Fin.cons t (Fin.cons n (Fin.cons z v))))))))) := by
      let l := k.val + 1
      let u := a k
      let w := a l
      let c := Nat.pair k u
      let d := Nat.pair z c
      have hq' := hq.2 (Fin.cons d (Fin.cons c (Fin.cons w (Fin.cons u
          (Fin.cons l (Fin.cons k.val (Fin.cons t (Fin.cons n (Fin.cons z v)))))))))
        0 (0 : Fin (m + 7)).succ.succ rfl
      filter_upwards [hq', eventually_gt_atTop (l + u + w + c + d)] with N hqN hN
      exact ⟨l, by omega, rfl, u, by omega, hread _ (by omega), w, by omega,
        hread _ (by have := k.isLt; omega), c, by omega, rfl, d, by omega, rfl, hqN⟩
    have hsteps := (eventually_all (ι := Fin n)).mpr hstep
    filter_upwards [hbase, hsteps, eventually_gt_atTop (z + n + t + a 0)] with N hpN hsN hN
    apply (holds_prec p q N exactOps v i j).mpr
    refine ⟨z, by omega, n, by omega, Nat.pair_unpair _, t, by omega,
      ⟨a 0, by omega, hpN, 0, by omega, rfl, hread 0 (Nat.zero_le _)⟩,
      (hread _ le_rfl).trans he, ?_⟩
    exact fun k _ hk => hsN ⟨k, hk⟩

private theorem represents_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ p : Builder, Represents p f := by
  induction hf with
  | zero =>
    exact ⟨fun _ j => .zero j, fun _ _ _ _ _ h => (show _ = 0 from h).symm,
      fun _ _ _ h => Filter.Eventually.of_forall fun _ => h.symm⟩
  | succ =>
    exact ⟨Arith.succ, fun _ _ _ _ _ h => h,
      fun _ _ _ h => Filter.Eventually.of_forall fun _ => h⟩
  | left =>
    refine ⟨leftA, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨y, _, h⟩ := h
      have hh : Nat.pair (v j) y = v i := hA _ _ _ _ h
      change (v i).unpair.1 = v j
      rw [← hh, Nat.unpair_pair]
    · intro m v i j h
      filter_upwards [eventually_gt_atTop (v i).unpair.2] with N hN
      refine ⟨(v i).unpair.2, hN, ?_⟩
      change Nat.pair (v j) (v i).unpair.2 = v i
      rw [← h]
      exact Nat.pair_unpair _
  | right =>
    refine ⟨rightA, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨y, _, h⟩ := h
      have hh : Nat.pair y (v j) = v i := hA _ _ _ _ h
      change (v i).unpair.2 = v j
      rw [← hh, Nat.unpair_pair]
    · intro m v i j h
      filter_upwards [eventually_gt_atTop (v i).unpair.1] with N hN
      refine ⟨(v i).unpair.1, hN, ?_⟩
      change Nat.pair (v i).unpair.1 (v j) = v i
      rw [← h]
      exact Nat.pair_unpair _
  | @pair f g _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨pairA p q, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨a, _, hpa, b, _, hqb, hab⟩ := h
      have hf : f (v i) = a := hp.1 A hA _ _ _ hpa
      have hg : g (v i) = b := hq.1 A hA _ _ _ hqb
      change Nat.pair (f (v i)) (g (v i)) = v j
      rw [hf, hg]
      exact hA _ _ _ _ hab
    · intro m v i j h
      have h₁ := hp.2 (Fin.cons (f (v i)) v) i.succ 0 rfl
      have h₂ := hq.2 (Fin.cons (g (v i)) (Fin.cons (f (v i)) v)) i.succ.succ 0 rfl
      filter_upwards [h₁, h₂, eventually_gt_atTop (f (v i) + g (v i))] with N h₁ h₂ hN
      exact ⟨f (v i), by omega, h₁, g (v i), by omega, h₂, h⟩
  | @comp f g _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨compA p q, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨a, _, hqa, hpa⟩ := h
      have hg : g (v i) = a := hq.1 A hA _ _ _ hqa
      change f (g (v i)) = v j
      rw [hg]
      exact hp.1 A hA _ _ _ hpa
    · intro m v i j h
      have h₁ := hq.2 (Fin.cons (g (v i)) v) i.succ 0 rfl
      have h₂ := hp.2 (Fin.cons (g (v i)) v) 0 j.succ h
      filter_upwards [h₁, h₂, eventually_gt_atTop (g (v i))] with N h₁ h₂ hN
      exact ⟨g (v i), hN, h₁, h₂⟩
  | prec _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    exact ⟨precA p q, represents_prec hp hq⟩

private def hitA (p : Builder) : Arith 1 :=
  .ex (.ex (.ex (.ex (.conj (.zero 0) (.conj (.succ 0 1)
    (.conj (.op 2 3 4 2) (p 2 1)))))))

private theorem hitA_sound (p : Builder) {f : ℕ → ℕ} (hp : Represents p f)
    (N : ℕ) (A : Ops) (hA : Sound A) (k : ℕ)
    (h : (hitA p).holds N A (Fin.cons k Fin.elim0)) :
    ∃ t, f (Nat.pair t k) = 1 := by
  obtain ⟨t, _, x, _, y, _, z, _, hz, hzy, htx, hp'⟩ := h
  have he : Nat.pair t k = x := hA _ _ _ _ htx
  have hf : f x = y := hp.1 A hA _ _ _ hp'
  change z = 0 at hz
  change z + 1 = y at hzy
  rw [hz, zero_add] at hzy
  exact ⟨t, by rw [he, hf, ← hzy]⟩

private theorem hitA_complete (p : Builder) {f : ℕ → ℕ} (hp : Represents p f)
    (k t : ℕ) (ht : f (Nat.pair t k) = 1) :
    ∀ᶠ N in atTop, (hitA p).holds N exactOps (Fin.cons k Fin.elim0) := by
  let x := Nat.pair t k
  have hh := hp.2 (Fin.cons 0 (Fin.cons 1 (Fin.cons x (Fin.cons t (Fin.cons k Fin.elim0)))))
    (2 : Fin 5) 1 ht
  filter_upwards [hh, eventually_gt_atTop (t + x + 1)] with N hh hN
  exact ⟨t, by omega, x, by omega, 1, by omega, 0, by omega, rfl, rfl, rfl, hh⟩

private def haltsWithin (x : ℕ) : ℕ :=
  bif (Nat.Partrec.Code.evaln x.unpair.1 (Denumerable.ofNat Nat.Partrec.Code x.unpair.2) 0).isSome
  then 1 else 0

private theorem prim_haltsWithin : Nat.Primrec haltsWithin := by
  have h₁ := Primrec.nat_iff.mpr Nat.Primrec.left
  have h₂ := (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.nat_iff.mpr Nat.Primrec.right)
  exact Primrec.nat_iff.mp
    (Primrec.cond (Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp ((h₁.pair h₂).pair (Primrec.const 0))))
      (Primrec.const 1) (Primrec.const 0))

private theorem haltsWithin_iff (c : Nat.Partrec.Code) :
    (∃ t, haltsWithin (Nat.pair t (Encodable.encode c)) = 1) ↔ (c.eval 0).Dom := by
  have hf (t : ℕ) : haltsWithin (Nat.pair t (Encodable.encode c)) = 1 ↔
      ∃ y, y ∈ Nat.Partrec.Code.evaln t c 0 := by
    simp only [haltsWithin, Nat.unpair_pair, Denumerable.ofNat_encode]
    cases Nat.Partrec.Code.evaln t c 0 <;> simp
  simp only [hf, Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete]
  exact exists_comm

private def ruleA (o : Fin 4) (p : ∀ {n}, Fin n → Fin n → Fin n → Arith n) : Arith m :=
  .all (.all (.all (.impl (.op o (0 : Fin (m + 1)).succ.succ
    (0 : Fin (m + 2)).succ 0) (p (0 : Fin (m + 1)).succ.succ (0 : Fin (m + 2)).succ 0))))

private def goodA : Arith m :=
  .conj
    (ruleA 0 fun x y z => .disj (.conj (.zero y) (.eq x z))
      (.ex (.conj (.succ 0 y.succ) (.ex (.conj (.succ 0 z.succ.succ)
        (.op 0 x.succ.succ (0 : Fin (_ + 1)).succ 0))))))
    (.conj
      (ruleA 1 fun x y z => .disj (.conj (.zero y) (.zero z))
        (.ex (.conj (.succ 0 y.succ) (.ex (.conj
          (.op 1 x.succ.succ (0 : Fin (_ + 1)).succ 0)
          (.op 0 x.succ.succ 0 z.succ.succ))))))
      (.conj
        (ruleA 2 fun x y z => .disj
          (.conj (.lt x y) (.ex (.conj (.op 1 y.succ y.succ 0) (.op 0 0 x.succ z.succ))))
          (.conj (.disj (.lt y x) (.eq x y))
            (.ex (.conj (.op 1 x.succ x.succ 0) (.ex (.conj
              (.op 0 (0 : Fin (_ + 1)).succ x.succ.succ 0)
              (.op 0 0 y.succ.succ z.succ.succ)))))))
        (ruleA 3 fun x y z => .disj (.conj (.zero y) (.ex (.op 2 z.succ 0 x.succ)))
          (.ex (.conj (.succ 0 y.succ) (.ex (.ex (.conj
            (.op 2 (0 : Fin (_ + 1)).succ 0 x.succ.succ.succ)
            (.op 3 0 (0 : Fin (_ + 1)).succ.succ z.succ.succ.succ)))))))))

private def Good (N : ℕ) (A : Ops) : Prop :=
  (∀ x < N, ∀ y < N, ∀ z < N, A 0 x y z →
    (y = 0 ∧ x = z) ∨ ∃ u < N, u + 1 = y ∧ ∃ v < N, v + 1 = z ∧ A 0 x u v) ∧
  (∀ x < N, ∀ y < N, ∀ z < N, A 1 x y z →
    (y = 0 ∧ z = 0) ∨ ∃ u < N, u + 1 = y ∧ ∃ v < N, A 1 x u v ∧ A 0 x v z) ∧
  (∀ x < N, ∀ y < N, ∀ z < N, A 2 x y z →
    (x < y ∧ ∃ u < N, A 1 y y u ∧ A 0 u x z) ∨
    ((y < x ∨ x = y) ∧ ∃ u < N, A 1 x x u ∧ ∃ v < N, A 0 u x v ∧ A 0 v y z)) ∧
  (∀ x < N, ∀ y < N, ∀ z < N, A 3 x y z →
    (y = 0 ∧ ∃ u < N, A 2 z u x) ∨
      ∃ u < N, u + 1 = y ∧ ∃ v < N, ∃ w < N, A 2 v w x ∧ A 3 w u z)

private theorem holds_good (N : ℕ) (A : Ops) (v : Fin m → ℕ) :
    (goodA : Arith m).holds N A v ↔ Good N A := by
  simp only [goodA, ruleA, Good, Arith.holds, Fin.cons_zero, Fin.cons_succ]

private theorem sound_good (N : ℕ) (A : Ops) (h : Good N A)
    (hb : ∀ o x y z, A o x y z → x < N ∧ y < N ∧ z < N) : Sound A := by
  obtain ⟨hadd, hmul, hpair, hlook⟩ := h
  have ha (x y z : ℕ) (h : A 0 x y z) : x + y = z := by
    induction y generalizing z with
    | zero =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hadd _ hx _ hy _ hz h with ⟨_, he⟩ | ⟨u, _, hu, _⟩ <;> omega
    | succ y ih =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hadd _ hx _ hy _ hz h with ⟨hn, _⟩ | ⟨u, _, hu, v, _, hv, hxy⟩
      · omega
      · have he : u = y := by omega
        subst u
        have := ih v hxy
        omega
  have hm (x y z : ℕ) (h : A 1 x y z) : x * y = z := by
    induction y generalizing z with
    | zero =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hmul _ hx _ hy _ hz h with ⟨_, he⟩ | ⟨u, _, hu, _⟩
      · simp [he]
      · omega
    | succ y ih =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hmul _ hx _ hy _ hz h with ⟨hn, _⟩ | ⟨u, _, hu, v, _, hxy, hxv⟩
      · omega
      · have he : u = y := by omega
        subst u
        rw [Nat.mul_succ, ih v hxy, Nat.add_comm]
        exact ha _ _ _ hxv
  have hp (x y z : ℕ) (h : A 2 x y z) : Nat.pair x y = z := by
    obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
    rcases hpair _ hx _ hy _ hz h with ⟨hxy, u, _, hu, hz⟩ | ⟨hyx, u, _, hu, v, _, hv, hz⟩
    · simpa [Nat.pair, hxy, hm _ _ _ hu] using ha _ _ _ hz
    · have hn : ¬ x < y := by omega
      simpa [Nat.pair, hn, hm _ _ _ hu, ha _ _ _ hv] using ha _ _ _ hz
  have hl (x y z : ℕ) (h : A 3 x y z) : lookup x y = z := by
    induction y generalizing x with
    | zero =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hlook _ hx _ hy _ hz h with ⟨_, u, _, hu⟩ | ⟨u, _, hu, _⟩
      · rw [← hp _ _ _ hu, lookup, Nat.unpair_pair]
      · omega
    | succ y ih =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hlook _ hx _ hy _ hz h with ⟨he, _⟩ | ⟨u, _, hu, v, _, w, _, hp', hw⟩
      · omega
      · have he : u = y := by omega
        subst u
        rw [← hp _ _ _ hp', lookup, Nat.unpair_pair]
        exact ih w hw
  intro o
  refine Fin.cases ha (Fin.cases hm (Fin.cases hp (Fin.cases hl (fun i => i.elim0)))) o

private theorem good_exact (N : ℕ) : Good N exactOps := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz h
    change x + y = z at h
    cases y with
    | zero => exact Or.inl ⟨rfl, by omega⟩
    | succ y => exact Or.inr ⟨y, by omega, rfl, x + y, by omega, by omega, rfl⟩
  · intro x hx y hy z hz h
    change x * y = z at h
    cases y with
    | zero => exact Or.inl ⟨rfl, by omega⟩
    | succ y =>
      rw [Nat.mul_succ] at h
      exact Or.inr ⟨y, by omega, rfl, x * y, by omega, rfl, by change x + x * y = z; omega⟩
  · intro x hx y hy z hz h
    change Nat.pair x y = z at h
    by_cases he : x < y
    · rw [Nat.pair, if_pos he] at h
      exact Or.inl ⟨he, y * y, by omega, rfl, h⟩
    · rw [Nat.pair, if_neg he] at h
      exact Or.inr ⟨by omega, x * x, by omega, rfl, x * x + x, by omega, rfl, h⟩
  · intro x hx y hy z hz h
    have h₁ : x.unpair.1 < N := (Nat.left_le_pair ..).trans_lt (Nat.pair_unpair x ▸ hx)
    have h₂ : x.unpair.2 < N := (Nat.right_le_pair ..).trans_lt (Nat.pair_unpair x ▸ hx)
    cases y with
    | zero =>
      change x.unpair.1 = z at h
      exact Or.inl ⟨rfl, x.unpair.2, h₂, h ▸ Nat.pair_unpair x⟩
    | succ y => exact Or.inr ⟨y, by omega, rfl, x.unpair.1, h₁, x.unpair.2, h₂,
        Nat.pair_unpair _, h⟩

private def orF (p q : Formula n) : Formula n := .imp (negF p) q

@[simp] private theorem realize_or (p q : Formula n) (R S : X → X → Prop) (v) :
    (orF p q).Realize R S v ↔ p.Realize R S v ∨ q.Realize R S v := by
  classical
  change (¬ p.Realize R S v → q.Realize R S v) ↔ _
  tauto

private theorem fin_ltOf (x y : Fin K) : ltOf (fun a b : Fin K => a ≤ b) x y ↔ x.val < y.val := by
  rw [← Fin.lt_def, lt_iff_le_and_ne]
  rfl

private theorem realize_fin_least (i : Fin n) (v : Fin n → Fin K) (E : Fin K → Fin K → Prop) :
    (leastF i).Realize (· ≤ ·) E v ↔ (v i).val = 0 := by
  rw [realize_least]
  constructor
  · intro h
    have hh := h ⟨0, Nat.zero_lt_of_lt (v i).isLt⟩
    exact Nat.eq_zero_of_le_zero hh
  · intro h y
    change (v i).val ≤ y.val
    omega

private theorem realize_fin_immediate (i j : Fin n) (v : Fin n → Fin K)
    (E : Fin K → Fin K → Prop) :
    (immediateF i j).Realize (· ≤ ·) E v ↔ (v i).val + 1 = (v j).val := by
  simp only [realize_immediate, fin_ltOf]
  constructor
  · rintro ⟨h, hh⟩
    by_contra hn
    exact hh ⟨(v i).val + 1, by have := (v j).isLt; omega⟩ (by simp; omega)
  · intro h
    exact ⟨by omega, fun y hy => by omega⟩

private def offsetF : ℕ → (q x : Fin n) → Formula n
  | 0, q, x => immediateF q x
  | k + 1, q, x =>
    exF (andF (offsetF k q.succ 0) (immediateF 0 x.succ))

private theorem realize_offset (j : ℕ) (q x : Fin n) (v : Fin n → Fin K)
    (E : Fin K → Fin K → Prop) :
    (offsetF j q x).Realize (· ≤ ·) E v ↔ (v x).val = (v q).val + 1 + j := by
  induction j generalizing n with
  | zero => simp only [offsetF, realize_fin_immediate]; omega
  | succ j ih =>
    simp only [offsetF, realize_ex, realize_and, ih, realize_fin_immediate,
      Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨u, h₁, h₂⟩
      omega
    · intro h
      exact ⟨⟨(v q).val + 1 + j, by have := (v x).isLt; omega⟩, rfl, by simp; omega⟩

private def portF (q t : Fin n) (j : Fin 3) (x : Fin n) : Formula n :=
  exF (andF (.relS t.succ 0) (andF (.relS 0 x.succ)
    (exF (andF (.relS (0 : Fin (_ + 1)).succ 0) (offsetF (4 + j.val) q.succ.succ 0)))))

private def opF (q : Fin n) (o : Fin 4) (x y z : Fin n) : Formula n :=
  exF (andF (exF (andF (.relS (0 : Fin (_ + 1)).succ 0) (offsetF o.val q.succ.succ 0)))
    (andF (portF q.succ 0 0 x.succ)
      (andF (portF q.succ 0 1 y.succ) (portF q.succ 0 2 z.succ))))

private def Port (E : Fin K → Fin K → Prop) (q t : Fin K) (j : Fin 3) (x : Fin K) : Prop :=
  ∃ s, E t s ∧ E s x ∧ ∃ b, E s b ∧ b.val = q.val + 1 + (4 + j.val)

private def Op (E : Fin K → Fin K → Prop) (q : Fin K) (o : Fin 4) (x y z : Fin K) : Prop :=
  ∃ t, (∃ b, E t b ∧ b.val = q.val + 1 + o.val) ∧
    Port E q t 0 x ∧ Port E q t 1 y ∧ Port E q t 2 z

private theorem realize_op (E : Fin K → Fin K → Prop) (q : Fin n) (o : Fin 4)
    (x y z : Fin n) (v : Fin n → Fin K) :
    (opF q o x y z).Realize (· ≤ ·) E v ↔ Op E (v q) o (v x) (v y) (v z) := by
  simp only [Op, Port, opF, portF, realize_ex, realize_and, realize_offset,
    Formula.Realize.eq_4, Fin.cons_succ, Fin.cons_zero]

private def opsOf (E : Fin K → Fin K → Prop) (q : Fin K) : Ops :=
  fun o x y z => ∃ (hx : x < q.val + 1) (hy : y < q.val + 1) (hz : z < q.val + 1),
    Op E q o ⟨x, hx.trans_le q.isLt⟩ ⟨y, hy.trans_le q.isLt⟩ ⟨z, hz.trans_le q.isLt⟩

private def arithToGraph : {n m : ℕ} → Arith n → Fin m → (Fin n → Fin m) → Formula m
  | _, _, .eq x y, _, f => .equal (f x) (f y)
  | _, _, .lt x y, _, f => strictF false (f x) (f y)
  | _, _, .zero x, _, f => leastF (f x)
  | _, _, .succ x y, _, f => immediateF (f x) (f y)
  | _, _, .op o x y z, q, f => opF q o (f x) (f y) (f z)
  | _, _, .conj p s, q, f => andF (arithToGraph p q f) (arithToGraph s q f)
  | _, _, .disj p s, q, f => orF (arithToGraph p q f) (arithToGraph s q f)
  | _, _, .impl p s, q, f => .imp (arithToGraph p q f) (arithToGraph s q f)
  | _, _, .ex p, q, f => exF (andF (.relR 0 q.succ)
      (arithToGraph p q.succ (Fin.cons 0 (Fin.succ ∘ f))))
  | _, _, .all p, q, f => .all (.imp (.relR 0 q.succ)
      (arithToGraph p q.succ (Fin.cons 0 (Fin.succ ∘ f))))

private theorem realize_arithGraph (E : Fin K → Fin K → Prop) (p : Arith n)
    (q : Fin m) (f : Fin n → Fin m) (v : Fin m → Fin K)
    (hv : ∀ i, (v (f i)).val < (v q).val + 1) :
    (arithToGraph p q f).Realize (· ≤ ·) E v ↔
      p.holds ((v q).val + 1) (opsOf E (v q)) (fun i => (v (f i)).val) := by
  induction p generalizing m with
  | eq x y => exact Fin.ext_iff
  | lt x y => exact (realize_strict _ _ _ _ _ _).trans (fin_ltOf _ _)
  | zero x => exact realize_fin_least _ _ _
  | succ x y => exact realize_fin_immediate _ _ _ _
  | op o x y z =>
    rw [arithToGraph, realize_op]
    exact ⟨fun h => ⟨hv x, hv y, hv z, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  | conj p s hp hs => exact (realize_and _ _ _ _ _).trans (and_congr (hp q f v hv) (hs q f v hv))
  | disj p s hp hs => exact (realize_or _ _ _ _ _).trans (or_congr (hp q f v hv) (hs q f v hv))
  | impl p s hp hs => exact imp_congr (hp q f v hv) (hs q f v hv)
  | ex p hp =>
    have hh (x : Fin K) (hx : x.val < (v q).val + 1) :
        (arithToGraph p q.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize (· ≤ ·) E
          (Fin.cons x v) ↔ p.holds ((v q).val + 1) (opsOf E (v q))
            (Fin.cons x.val (fun i => (v (f i)).val)) := by
      have hh := hp q.succ (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons x v)
        (fun i => Fin.cases hx hv i)
      convert hh using 2 <;> first | rfl | (funext i; exact Fin.cases rfl (fun _ => rfl) i)
    simp only [arithToGraph, realize_ex, realize_and, Formula.Realize.eq_3,
      Fin.cons_zero, Fin.cons_succ, Arith.holds]
    constructor
    · rintro ⟨x, hx, h⟩
      have hx' : x.val < (v q).val + 1 := Nat.lt_succ_of_le hx
      exact ⟨x.val, hx', (hh x hx').mp h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hx.trans_le (v q).isLt⟩, Nat.le_of_lt_succ hx, (hh _ hx).mpr h⟩
  | all p hp =>
    have hh (x : Fin K) (hx : x.val < (v q).val + 1) :
        (arithToGraph p q.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize (· ≤ ·) E
          (Fin.cons x v) ↔ p.holds ((v q).val + 1) (opsOf E (v q))
            (Fin.cons x.val (fun i => (v (f i)).val)) := by
      have hh := hp q.succ (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons x v)
        (fun i => Fin.cases hx hv i)
      convert hh using 2 <;> first | rfl | (funext i; exact Fin.cases rfl (fun _ => rfl) i)
    simp only [arithToGraph, Formula.Realize.eq_6, Formula.Realize.eq_5,
      Formula.Realize.eq_3, Fin.cons_zero, Fin.cons_succ, Arith.holds]
    constructor
    · intro h x hx
      exact (hh ⟨x, hx.trans_le (v q).isLt⟩ hx).mp (h _ (Nat.le_of_lt_succ hx))
    · intro h x hx
      have hx' : x.val < (v q).val + 1 := Nat.lt_succ_of_le hx
      exact (hh x hx').mpr (h x.val hx')

private inductive Vertex (N : ℕ)
  | num (x : Fin N)
  | color (j : Fin 7)
  | fact (o : Fin 4) (a : Fin 3 → Fin N)
  | socket (o : Fin 4) (a : Fin 3 → Fin N) (j : Fin 3)

private def wire : Vertex N → Vertex N → Prop
  | .fact o a, .color j => j.val = o.val ∧ exactOps o (a 0).val (a 1).val (a 2).val
  | .fact o a, .socket p b _ => o = p ∧ a = b
  | .socket _ a j, .num x => a j = x
  | .socket _ _ j, .color k => k.val = 4 + j.val
  | _, _ => False

private theorem finite_op_model (N : ℕ) (hN : 0 < N) :
    ∃ (K : ℕ) (q : Fin K) (E : Fin K → Fin K → Prop), q.val + 1 = N ∧
      ∀ o x y z, x < N → y < N → z < N →
        (opsOf E q o x y z ↔ exactOps o x y z) := by
  classical
  let U := Fin 4 × (Fin 3 → Fin N)
  let V := U ⊕ (U × Fin 3)
  let M := Fintype.card V
  let K := N + 7 + M
  let e : V ≃ Fin M := Fintype.equivFin V
  let key : Vertex N → Fin K
    | .num x => (x.castAdd 7).castAdd M
    | .color j => (j.natAdd N).castAdd M
    | .fact o a => (e (.inl (o, a))).natAdd (N + 7)
    | .socket o a j => (e (.inr ((o, a), j))).natAdd (N + 7)
  have kn (x : Fin N) : (key (.num x)).val = x.val := rfl
  have kc (j : Fin 7) : (key (.color j)).val = N + j.val := rfl
  have kf (o : Fin 4) (a : Fin 3 → Fin N) :
      (key (.fact o a)).val = N + 7 + (e (.inl (o, a))).val := rfl
  have ks (o : Fin 4) (a : Fin 3 → Fin N) (j : Fin 3) :
      (key (.socket o a j)).val = N + 7 + (e (.inr ((o, a), j))).val := rfl
  have ki : Function.Injective key := by
    intro x y h
    have hh := congrArg Fin.val h
    cases x <;> cases y <;> simp only [kn, kc, kf, ks] at hh
    all_goals first
      | solve | omega
      | solve | congr 1 <;> apply Fin.ext <;> omega
      | have he : _ = _ := e.injective (Fin.ext (Nat.add_left_cancel hh))
        first
        | solve | cases he
        | have h := Sum.inl.inj he
          have ho := congrArg Prod.fst h
          have ha := congrArg Prod.snd h
          cases ho
          cases ha
          rfl
        | have h := Sum.inr.inj he
          have ho := congrArg (fun a : U × Fin 3 => a.1.1) h
          have ha := congrArg (fun a : U × Fin 3 => a.1.2) h
          have hj := congrArg Prod.snd h
          cases ho
          cases ha
          cases hj
          rfl
  let E (x y : Fin K) : Prop := ∃ u v, key u = x ∧ key v = y ∧ wire u v
  have EW (u v : Vertex N) : E (key u) (key v) ↔ wire u v := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      rwa [ki ha, ki hb] at h
    · exact fun h => ⟨u, v, rfl, rfl, h⟩
  have col (u : Vertex N) (j : Fin 7) (h : (key u).val = N + j.val) :
      u = .color j := ki (Fin.ext (h.trans (kc j).symm))
  let q := key (.num ⟨N - 1, by omega⟩)
  have hq : q.val + 1 = N := by
    change (key (.num ⟨N - 1, by omega⟩)).val + 1 = N
    rw [kn]
    change N - 1 + 1 = N
    omega
  have port (o : Fin 4) (a : Fin 3 → Fin N) (j : Fin 3) (x : Fin N) :
      Port E q (key (.fact o a)) j (key (.num x)) ↔ a j = x := by
    constructor
    · rintro ⟨s, hfs, hsx, b, hsb, hb⟩
      obtain ⟨u, v, hu, rfl, huv⟩ := hfs
      have he : u = .fact o a := @ki u (.fact o a) hu
      subst u
      obtain ⟨u', b', hu', rfl, hrole⟩ := hsb
      have he' : u' = v := @ki u' v hu'
      subst u'
      have hcolor : b' = .color ⟨4 + j.val, by have := j.isLt; omega⟩ :=
        col _ _ (by simpa only [hq] using hb)
      rw [hcolor] at hrole
      have hvx := (EW v (.num x)).mp hsx
      cases v with
      | num _ => cases huv
      | color _ => cases hvx
      | fact _ _ => cases huv
      | socket p b k =>
        change o = p ∧ a = b at huv
        change b k = x at hvx
        change 4 + j.val = 4 + k.val at hrole
        have hkj : k = j := Fin.ext (by omega)
        rw [huv.2, ← hkj]
        exact hvx
    · intro h
      let c : Fin 7 := ⟨4 + j.val, by have := j.isLt; omega⟩
      refine ⟨key (.socket o a j), (EW (.fact o a) (.socket o a j)).mpr ⟨rfl, rfl⟩,
        (EW (.socket o a j) (.num x)).mpr h,
        key (.color c), (EW (.socket o a j) (.color c)).mpr rfl, ?_⟩
      rw [kc, hq]
  have modelOp (o : Fin 4) (x y z : Fin N) :
      Op E q o (key (.num x)) (key (.num y)) (key (.num z)) ↔
      exactOps o x.val y.val z.val := by
    constructor
    · rintro ⟨t, ⟨b, htb, hb⟩, hx, hy, hz⟩
      obtain ⟨u, v, rfl, rfl, h⟩ := htb
      have hcol : v = .color (o.castAdd 3) := col v (o.castAdd 3) (by
        change (key v).val = N + o.val
        simpa only [hq] using hb)
      subst v
      cases u with
      | num _ => cases h
      | color _ => cases h
      | socket _ _ j =>
        change o.val = 4 + j.val at h
        have := o.isLt
        omega
      | fact p a =>
        change o.val = p.val ∧ exactOps p (a 0).val (a 1).val (a 2).val at h
        have he : o = p := Fin.ext h.1
        have h₀ := (port p a 0 x).mp hx
        have h₁ := (port p a 1 y).mp hy
        have h₂ := (port p a 2 z).mp hz
        simpa [he, h₀, h₁, h₂] using h.2
    · intro h
      let a : Fin 3 → Fin N := ![x, y, z]
      exact ⟨key (.fact o a),
        ⟨key (.color (o.castAdd 3)), (EW (.fact o a) (.color (o.castAdd 3))).mpr ⟨rfl, h⟩,
          by rw [kc, hq]; rfl⟩,
        (port o a 0 x).mpr rfl, (port o a 1 y).mpr rfl, (port o a 2 z).mpr rfl⟩
  refine ⟨K, q, E, hq, ?_⟩
  intro o x y z hx hy hz
  have hx' : x < q.val + 1 := hq ▸ hx
  have hy' : y < q.val + 1 := hq ▸ hy
  have hz' : z < q.val + 1 := hq ▸ hz
  constructor
  · rintro ⟨_, _, _, h⟩
    exact (modelOp o ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).mp h
  · intro h
    exact ⟨hx', hy', hz', (modelOp o ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).mpr h⟩

private theorem holds_congr (p : Arith n) (N : ℕ) (A B : Ops)
    (h : ∀ o x y z, x < N → y < N → z < N → (A o x y z ↔ B o x y z))
    (v : Fin n → ℕ) (hv : ∀ i, v i < N) :
    p.holds N A v ↔ p.holds N B v := by
  induction p with
  | eq | lt | zero | succ => rfl
  | op o x y z => exact h o _ _ _ (hv x) (hv y) (hv z)
  | conj p q hp hq => exact and_congr (hp v hv) (hq v hv)
  | disj p q hp hq => exact or_congr (hp v hv) (hq v hv)
  | impl p q hp hq => exact imp_congr (hp v hv) (hq v hv)
  | ex p hp =>
    exact exists_congr (fun x => and_congr_right (fun hx => hp _ (fun i => Fin.cases hx hv i)))
  | all p hp =>
    exact forall_congr' (fun x => forall_congr' (fun hx => hp _ (fun i => Fin.cases hx hv i)))

private def graphA (p : Arith 1) : Formula 1 :=
  exF (andF (.relR 1 0)
    (andF (arithToGraph goodA 0 (fun _ : Fin 1 => 1))
      (arithToGraph p 0 (fun _ => 1))))

private theorem graphA_fin (p : Arith 1) (E : Fin K → Fin K → Prop) (x : Fin K) :
    (graphA p).Realize (· ≤ ·) E (Fin.cons x Fin.elim0) ↔
      ∃ q : Fin K, x ≤ q ∧ Good (q.val + 1) (opsOf E q) ∧
        p.holds (q.val + 1) (opsOf E q) (Fin.cons x.val Fin.elim0) := by
  simp only [graphA, realize_ex, realize_and, Formula.Realize.eq_3,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_zero, Fin.cons_succ]
  apply exists_congr
  intro q
  apply and_congr_right
  intro h
  have hv (i : Fin 1) : x.val < q.val + 1 := Nat.lt_succ_of_le h
  have hg := realize_arithGraph E (goodA : Arith 1) 0 (fun _ => 1)
    (Fin.cons q (Fin.cons x Fin.elim0)) hv
  have hp := realize_arithGraph E p 0 (fun _ => 1)
    (Fin.cons q (Fin.cons x Fin.elim0)) hv
  have he : (fun _ : Fin 1 => x.val) = Fin.cons x.val Fin.elim0 :=
    funext fun i => Fin.cases rfl (fun j => j.elim0) i
  exact and_congr (hg.trans (holds_good _ _ _)) (he ▸ hp)

private theorem graph_hit (p : Builder) {f : ℕ → ℕ} (hp : Represents p f) (k : ℕ) :
    graphSatAt (graphA (hitA p)) k ↔ ∃ t, f (Nat.pair t k) = 1 := by
  classical
  constructor
  · rintro ⟨X, hfin, R, E, x, hR, hr, hx⟩
    letI : LinearOrder X :=
      { le := R
        le_refl := fun a => (hR.1 a a).elim id id
        le_trans := fun _ _ _ => hR.2.2 _ _ _
        le_antisymm := fun _ _ => hR.2.1 _ _
        le_total := hR.1
        toDecidableLE := Classical.decRel _ }
    letI := Fintype.ofFinite X
    let K := Fintype.card X
    let e : Fin K ≃o X := Fintype.orderIsoFinOfCardEq X rfl
    let x' : Fin K := e.symm x
    let E' (a b : Fin K) : Prop := E (e a) (e b)
    have he (a b : Fin K) : R (e a) (e b) ↔ a ≤ b := e.le_iff_le
    have he' : e x' = x := e.apply_symm_apply x
    have hval : x'.val = k := (rank_fin _ _).mp
      ((rank_map (fun a b : Fin K => a ≤ b) R e e.injective e.surjective he k x').mp
        (he'.symm ▸ hr))
    have henv : e ∘ Fin.cons x' Fin.elim0 = Fin.cons x Fin.elim0 :=
      funext fun i => Fin.cases he' (fun j => j.elim0) i
    have h' := (realize_map (graphA (hitA p)) (fun a b : Fin K => a ≤ b) E'
      R E e e.injective e.surjective he (fun _ _ => Iff.rfl) (Fin.cons x' Fin.elim0)).mp
      (henv.symm ▸ hx)
    obtain ⟨q, _, hg, hh⟩ := (graphA_fin _ E' x').mp h'
    have hs := sound_good _ _ hg (fun _ _ _ _ ⟨hx, hy, hz, _⟩ => ⟨hx, hy, hz⟩)
    rw [hval] at hh
    exact hitA_sound p hp _ _ hs k hh
  · rintro ⟨t, ht⟩
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hitA_complete p hp k t ht)
    let N := max B (k + 1)
    have hk : k < N := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
    have hN : 0 < N := Nat.zero_lt_of_lt hk
    obtain ⟨K, q, E, hq, he⟩ := finite_op_model N hN
    let v : Fin 1 → ℕ := Fin.cons k Fin.elim0
    have hv : ∀ i, v i < N := fun i => Fin.cases hk (fun j => j.elim0) i
    have hh := (holds_congr (hitA p) N (opsOf E q) exactOps he v hv).mpr
      (hB N (le_max_left _ _))
    have hg := (holds_congr (goodA : Arith 1) N (opsOf E q) exactOps he v hv).mpr
      ((holds_good N exactOps v).mpr (good_exact N))
    let x : Fin K := ⟨k, hk.trans_le (hq ▸ q.isLt)⟩
    have hle : x ≤ q := by
      change k ≤ q.val
      omega
    refine ⟨Fin K, inferInstance, (· ≤ ·), E, x, orderOf (fun _ _ h => h),
      (rank_fin _ _).mpr rfl, (graphA_fin _ _ _).mpr ⟨q, hle, ?_, ?_⟩⟩
    · rw [hq]
      exact (holds_good _ _ _).mp hg
    · rw [hq]
      exact hh

private theorem undecidable : ¬ ComputablePred theory := by
  intro h
  obtain ⟨p, hp⟩ := represents_primrec prim_haltsWithin
  let s := graphA (hitA p)
  have h₁ := computable_preimage h (computable_query s)
  have h₂ := computable_preimage h₁.not (Primrec.encode (α := Nat.Partrec.Code)).to_comp
  apply ComputablePred.halting_problem 0
  refine h₂.of_eq (fun c => ?_)
  exact (not_congr (theory_code (query s (Encodable.encode c)))).trans
    ((query_sat s _).trans ((graph_hit p hp _).trans (haltsWithin_iff c)))

end OMA.TwoOrders

theorem OMA.solution : type_of% @OMA.S_mo_156072.main := by
  exact OMA.TwoOrders.undecidable
