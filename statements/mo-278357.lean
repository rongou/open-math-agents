import Mathlib.Logic.Basic

namespace OMA.S_mo_278357

/-!
# Generalized (Co)-Presheaves for Generalized Multicategories (MO 278357)

Formalization of MathOverflow question 278357:
"A $T$-multicategory in the sense of Cruttwell-Shulman, where $T$ is a monad on a virtual
double category $C$, is a monoid in the horizontal Kleisli category. Is there a good way
to define a co-presheaf on such a generalized multicategory?
A $T$-presheaf $P : 1 \to T O$ works well (e.g. products), whereas the naive dual
$Q : O \to T 1$ (giving maps $Q^n \to A$) fails to force distributive coproducts
$(A+B), C \to D \simeq (A, C \to D) \times (B, C \to D)$, suggesting instead a
context-based copresheaf giving maps $A_1, \dots, Q, \dots, A_n \to B$."

We formalize the complete answer for $T = \mathrm{List}$ (ordinary multicategories) in four parts:
1. **Multicategorical $T$-Presheaves ($P : 1 \to T O$)**:
   Define `Multicategory`, `MulPsh M`, `repPsh M X`, and `prodPsh M A B`; prove the
   multicategorical presheaf Yoneda lemma `PshHom (repPsh M X) P ≃ P.obj [X]` and
   that representing `prodPsh M A B` yields `M.Hom Γ P ≃ M.Hom Γ A × M.Hom Γ B`.
2. **Failure of Naive Dual Copresheaves ($Q : O \to T 1$)**:
   Define `NaiveCopsh M`, `repNaiveCopsh M X`, and `naiveCoprodCopsh M A B` with
   `obj n C := ∀ m l, m + l = n → M.Hom (replicate m A ++ replicate l B) C`.
   In the 5-element diamond lattice multicategory `diamondMul` ($M_3$), prove that
   `top` represents `naiveCoprodCopsh diamondMul a b` for all `n` and `C`, yet
   `(top, c → bot) ≃ (a, c → bot) × (b, c → bot)` is uninhabited.
3. **Context-Based Copresheaves ($A_1, \dots, Q, \dots, A_n \to B$, i.e. $T'$-modules)**:
   Define `CtxCopsh M` (one-hole-context copresheaves with `post`, `preL`, `preR`),
   `repCtxCopsh M X`, and `coprodCtxCopsh M A B`. Prove the context-copresheaf Yoneda
   lemma `CtxCopshHom (repCtxCopsh M X) Q ≃ Q.obj [] [] X`, and prove that any object
   `S` representing `coprodCtxCopsh M A B` is forced to satisfy the full distributive
   coproduct law `M.Hom (ΓL ++ S :: ΓR) D ≃ M.Hom (ΓL ++ A :: ΓR) D × M.Hom (ΓL ++ B :: ΓR) D`
   (and in particular `(S, C → D) ≃ (A, C → D) × (B, C → D)`).
4. **Positive Existence and Strict Separation**:
   In the distributive Boolean lattice multicategory `boolMul`, `true` represents
   `coprodCtxCopsh boolMul false true`, whereas in `diamondMul` no object represents
   `coprodCtxCopsh diamondMul a b`.
-/

/-! ## Section 1: Constructive Bijections and Multicategories -/

/-- Constructive bijection (type isomorphism) between `α` and `β`. -/
structure TypeIso (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

/-- A small multicategory (a `List`-multicategory in the sense of Cruttwell-Shulman),
    presented via identity and single-slot substitution `subst`. -/
structure Multicategory where
  Obj : Type
  Hom : List Obj → Obj → Type
  id : ∀ a : Obj, Hom [a] a
  subst : ∀ {ΓL ΓR Δ : List Obj} {a b : Obj},
    Hom (ΓL ++ (a :: ΓR)) b → Hom Δ a → Hom (ΓL ++ (Δ ++ ΓR)) b
  subst_id_left : ∀ {Δ : List Obj} {a : Obj} (f : Hom Δ a),
    HEq (subst (ΓL := []) (ΓR := []) (id a) f) f
  subst_id_right : ∀ {ΓL ΓR : List Obj} {a b : Obj} (f : Hom (ΓL ++ (a :: ΓR)) b),
    subst f (id a) = f
  subst_assoc_seq : ∀ {ΔL ΔR ΓL ΓR Θ : List Obj} {a b c : Obj}
    (h : Hom (ΔL ++ (b :: ΔR)) c) (g : Hom (ΓL ++ (a :: ΓR)) b) (f : Hom Θ a),
    HEq (subst (ΓL := ΔL ++ ΓL) (ΓR := ΓR ++ ΔR)
          ((by simp [List.append_assoc] :
            ΔL ++ ((ΓL ++ (a :: ΓR)) ++ ΔR) = (ΔL ++ ΓL) ++ (a :: (ΓR ++ ΔR))) ▸
            subst h g) f)
        (subst h (subst g f))
  subst_assoc_par : ∀ {ΓL ΓM ΓR Δ1 Δ2 : List Obj} {a b c : Obj}
    (h : Hom (ΓL ++ (a :: (ΓM ++ (b :: ΓR)))) c) (f1 : Hom Δ1 a) (f2 : Hom Δ2 b),
    HEq (subst (ΓL := ΓL ++ (Δ1 ++ ΓM)) (ΓR := ΓR)
          ((by simp [List.append_assoc] :
            ΓL ++ (Δ1 ++ (ΓM ++ (b :: ΓR))) = (ΓL ++ (Δ1 ++ ΓM)) ++ (b :: ΓR)) ▸
            subst (ΓL := ΓL) (ΓR := ΓM ++ (b :: ΓR)) h f1) f2)
        (subst (ΓL := ΓL) (ΓR := ΓM ++ (Δ2 ++ ΓR))
          ((by simp [List.append_assoc] :
            (ΓL ++ (a :: ΓM)) ++ (Δ2 ++ ΓR) = ΓL ++ (a :: (ΓM ++ (Δ2 ++ ΓR)))) ▸
            subst (ΓL := ΓL ++ (a :: ΓM)) (ΓR := ΓR)
              ((by simp [List.append_assoc] :
                ΓL ++ (a :: (ΓM ++ (b :: ΓR))) = (ΓL ++ (a :: ΓM)) ++ (b :: ΓR)) ▸ h) f2) f1)

/-! ## Section 2: Multicategorical `T`-Presheaves (`P : 1 → T O`) -/

/-- A `T`-presheaf on a multicategory `M` (bimodule `P : 1 → List(O)`):
    assigns a type `obj Γ` of abstract maps `Γ → P` with contravariant substitution action. -/
structure MulPsh (M : Multicategory) where
  obj : List M.Obj → Type
  act : ∀ {ΓL ΓR Δ : List M.Obj} {a : M.Obj},
    obj (ΓL ++ (a :: ΓR)) → M.Hom Δ a → obj (ΓL ++ (Δ ++ ΓR))
  act_id : ∀ {ΓL ΓR : List M.Obj} {a : M.Obj} (p : obj (ΓL ++ (a :: ΓR))),
    act p (M.id a) = p
  act_subst_seq : ∀ {ΔL ΔR ΓL ΓR Θ : List M.Obj} {a b : M.Obj}
    (p : obj (ΔL ++ (b :: ΔR))) (g : M.Hom (ΓL ++ (a :: ΓR)) b) (f : M.Hom Θ a),
    HEq (act (ΓL := ΔL ++ ΓL) (ΓR := ΓR ++ ΔR)
          ((by simp [List.append_assoc] :
            ΔL ++ ((ΓL ++ (a :: ΓR)) ++ ΔR) = (ΔL ++ ΓL) ++ (a :: (ΓR ++ ΔR))) ▸
            act p g) f)
        (act p (M.subst g f))

/-- A morphism of multicategorical presheaves `P → Q`. -/
structure MulPshHom {M : Multicategory} (P Q : MulPsh M) where
  app : ∀ Γ : List M.Obj, P.obj Γ → Q.obj Γ
  nat : ∀ {ΓL ΓR Δ : List M.Obj} {a : M.Obj} (p : P.obj (ΓL ++ (a :: ΓR))) (f : M.Hom Δ a),
    app (ΓL ++ (Δ ++ ΓR)) (P.act p f) = Q.act (app (ΓL ++ (a :: ΓR)) p) f

/-- An isomorphism of multicategorical presheaves `P ≅ Q`. -/
structure MulPshIso {M : Multicategory} (P Q : MulPsh M) where
  toHom : MulPshHom P Q
  invHom : MulPshHom Q P
  left_inv : ∀ (Γ : List M.Obj) (p : P.obj Γ), invHom.app Γ (toHom.app Γ p) = p
  right_inv : ∀ (Γ : List M.Obj) (q : Q.obj Γ), toHom.app Γ (invHom.app Γ q) = q

/-- The representable presheaf `y(X)(Γ) = M.Hom Γ X`. -/
def repPsh (M : Multicategory) (X : M.Obj) : MulPsh M where
  obj := fun Γ => M.Hom Γ X
  act := fun f g => M.subst f g
  act_id := fun f => M.subst_id_right f
  act_subst_seq := fun p g f => M.subst_assoc_seq p g f

/-- The binary product presheaf `(A × B)(Γ) = M.Hom Γ A × M.Hom Γ B`. -/
def prodPsh (M : Multicategory) (A B : M.Obj) : MulPsh M where
  obj := fun Γ => M.Hom Γ A × M.Hom Γ B
  act := fun p f => (M.subst p.1 f, M.subst p.2 f)
  act_id := fun p => by
    cases p
    dsimp only
    rw [M.subst_id_right, M.subst_id_right]
  act_subst_seq := fun p g f => by
    have h1 := M.subst_assoc_seq p.1 g f
    have h2 := M.subst_assoc_seq p.2 g f
    have heq : ∀ {L1 L2 : List M.Obj} (hL : L1 = L2)
        (x1 : M.Hom L1 A) (y1 : M.Hom L1 B) (x2 : M.Hom L2 A) (y2 : M.Hom L2 B),
        HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro L1 L2 hL x1 y1 x2 y2 hx hy
      cases hL; cases hx; cases hy; rfl
    have hc : ∀ {L1 L2 : List M.Obj} (hL : L1 = L2) (q : M.Hom L1 A × M.Hom L1 B),
        (hL ▸ q : M.Hom L2 A × M.Hom L2 B) = (hL ▸ q.1, hL ▸ q.2) := by
      intro L1 L2 hL q; cases hL; rfl
    rw [hc]
    exact heq (by simp [List.append_assoc]) _ _ _ _ h1 h2

/-! ## Section 3: Naive Dual Copresheaves (`Q : O → T 1`) and the Diamond Lattice Counterexample -/

/-- A naive dual copresheaf `Q : O → T 1` on a multicategory `M`, giving for each
    arity `n : Nat` and codomain `C : M.Obj` a type `obj n C` of abstract maps `Q^n → C`. -/
structure NaiveCopsh (M : Multicategory) where
  obj : Nat → M.Obj → Type

/-- An isomorphism of naive dual copresheaves (family of bijections at all arities and codomains). -/
structure NaiveCopshIso {M : Multicategory} (Q1 Q2 : NaiveCopsh M) where
  isoAt : ∀ (n : Nat) (C : M.Obj), TypeIso (Q1.obj n C) (Q2.obj n C)

/-- The representable naive copresheaf `X^n → C = M.Hom (replicate n X) C`. -/
def repNaiveCopsh (M : Multicategory) (X : M.Obj) : NaiveCopsh M where
  obj := fun n C => M.Hom (List.replicate n X) C

/-- The naive coproduct copresheaf from MO 278357:
    `(A + B)^n → C = Π_{m + l = n} (A^m, B^l → C)`. -/
def naiveCoprodCopsh (M : Multicategory) (A B : M.Obj) : NaiveCopsh M where
  obj := fun n C => ∀ (m l : Nat), m + l = n →
    M.Hom (List.replicate m A ++ List.replicate l B) C

/-- Elements of the 5-element diamond lattice `M_3 = {bot, a, b, c, top}`. -/
inductive Diamond where
  | bot
  | a
  | b
  | c
  | top

/-- Meet operation on the diamond lattice `M_3`. -/
def Diamond.meet : Diamond → Diamond → Diamond
  | .top, x => x
  | x, .top => x
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

/-- Partial order `x ≤ y` on the diamond lattice `M_3`. -/
def Diamond.le (x y : Diamond) : Prop :=
  Diamond.meet x y = x

/-- Iterated meet of a list of elements in `M_3` (empty meet is `top`). -/
def Diamond.meetList : List Diamond → Diamond
  | [] => .top
  | x :: xs => Diamond.meet x (Diamond.meetList xs)

/-- The meet-semilattice multicategory `diamondMul` associated to `M_3`:
    `Hom Γ y := PLift (Diamond.le (Diamond.meetList Γ) y)`. -/
def diamondMul : Multicategory where
  Obj := Diamond
  Hom := fun Γ y => PLift (Diamond.le (Diamond.meetList Γ) y)
  id := fun x => ⟨by
    show Diamond.meet (Diamond.meet x .top) x = Diamond.meet x .top
    cases x <;> rfl⟩
  subst := fun {ΓL ΓR Δ u v} h g => ⟨by
    have hm : ∀ (L1 L2 : List Diamond),
        Diamond.meetList (L1 ++ L2) = Diamond.meet (Diamond.meetList L1) (Diamond.meetList L2) := by
      intro L1 L2
      induction L1 with
      | nil =>
        show Diamond.meetList L2 = Diamond.meet .top (Diamond.meetList L2)
        cases Diamond.meetList L2 <;> rfl
      | cons x xs ih =>
        show Diamond.meet x (Diamond.meetList (xs ++ L2)) =
          Diamond.meet (Diamond.meet x (Diamond.meetList xs)) (Diamond.meetList L2)
        rw [ih]
        cases x <;> cases Diamond.meetList xs <;> cases Diamond.meetList L2 <;> rfl
    have hassoc : ∀ x y z : Diamond,
        Diamond.meet (Diamond.meet x y) z = Diamond.meet x (Diamond.meet y z) := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    have hcomm : ∀ x y : Diamond, Diamond.meet x y = Diamond.meet y x := by
      intro x y; cases x <;> cases y <;> rfl
    have hh := h.down
    have hg := g.down
    unfold Diamond.le at hh hg ⊢
    rw [hm] at hh
    rw [hm, hm]
    change Diamond.meet (Diamond.meet (Diamond.meetList ΓL) (Diamond.meet u (Diamond.meetList ΓR))) v =
      Diamond.meet (Diamond.meetList ΓL) (Diamond.meet u (Diamond.meetList ΓR)) at hh
    generalize Diamond.meetList ΓL = xL at hh ⊢
    generalize Diamond.meetList Δ = xD at hg ⊢
    generalize Diamond.meetList ΓR = xR at hh ⊢
    calc
      Diamond.meet (Diamond.meet xL (Diamond.meet xD xR)) v
          = Diamond.meet (Diamond.meet xL (Diamond.meet (Diamond.meet xD u) xR)) v := by rw [hg]
      _ = Diamond.meet xD (Diamond.meet (Diamond.meet xL (Diamond.meet u xR)) v) := by
            rw [hassoc xD u xR, ← hassoc xL xD, hcomm xL xD, hassoc xD xL, hassoc xD]
      _ = Diamond.meet xD (Diamond.meet xL (Diamond.meet u xR)) := by rw [hh]
      _ = Diamond.meet xL (Diamond.meet (Diamond.meet xD u) xR) := by
            rw [← hassoc xD xL, hcomm xD xL, hassoc xL xD, ← hassoc xD u xR]
      _ = Diamond.meet xL (Diamond.meet xD xR) := by rw [hg]⟩
  subst_id_left := fun {Δ u} f => by
    have hL : ([] : List Diamond) ++ (Δ ++ []) = Δ := by simp
    cases f with
    | up pf =>
      have h : ∀ (L1 L2 : List Diamond) (hL : L1 = L2) (p1 : Diamond.le (Diamond.meetList L1) u)
          (p2 : Diamond.le (Diamond.meetList L2) u),
          HEq (PLift.up p1) (PLift.up p2) := by
        intro L1 L2 hL p1 p2; cases hL; rfl
      exact h _ _ hL _ _
  subst_id_right := fun _ => rfl
  subst_assoc_seq := fun {ΔL ΔR ΓL ΓR Θ _ _ w} _ _ _ => by
    have hL : (ΔL ++ ΓL) ++ (Θ ++ (ΓR ++ ΔR)) = ΔL ++ ((ΓL ++ (Θ ++ ΓR)) ++ ΔR) := by
      simp [List.append_assoc]
    have h : ∀ (L1 L2 : List Diamond) (hL : L1 = L2) (p1 : Diamond.le (Diamond.meetList L1) w)
        (p2 : Diamond.le (Diamond.meetList L2) w),
        HEq (PLift.up p1) (PLift.up p2) := by
      intro L1 L2 hL p1 p2; cases hL; rfl
    exact h _ _ hL _ _
  subst_assoc_par := fun {ΓL ΓM ΓR Δ1 Δ2 _ _ w} _ _ _ => by
    have hL : (ΓL ++ (Δ1 ++ ΓM)) ++ (Δ2 ++ ΓR) = ΓL ++ (Δ1 ++ (ΓM ++ (Δ2 ++ ΓR))) := by
      simp [List.append_assoc]
    have h : ∀ (L1 L2 : List Diamond) (hL : L1 = L2) (p1 : Diamond.le (Diamond.meetList L1) w)
        (p2 : Diamond.le (Diamond.meetList L2) w),
        HEq (PLift.up p1) (PLift.up p2) := by
      intro L1 L2 hL p1 p2; cases hL; rfl
    exact h _ _ hL _ _

/-! ## Section 4: Context-Based Copresheaves (`A_1, ..., Q, ..., A_n → B`) and Distributive Coproducts -/

/-- A context-based copresheaf (one-hole-context module / `T'`-copresheaf) on a multicategory `M`:
    assigns to each one-hole context `(ΓL, [-], ΓR)` and codomain `b` a type `obj ΓL ΓR b`
    representing abstract multimorphisms `ΓL, Q, ΓR → b`, with covariant post-composition `post`
    and contravariant context-slot pre-compositions `preL`, `preR`. -/
structure CtxCopsh (M : Multicategory) where
  obj : List M.Obj → List M.Obj → M.Obj → Type
  post : ∀ {ΔL ΔR ΓL ΓR : List M.Obj} {b c : M.Obj},
    M.Hom (ΔL ++ (b :: ΔR)) c → obj ΓL ΓR b → obj (ΔL ++ ΓL) (ΓR ++ ΔR) c
  preL : ∀ {ΓL1 ΓL2 ΓR Δ : List M.Obj} {a b : M.Obj},
    obj (ΓL1 ++ (a :: ΓL2)) ΓR b → M.Hom Δ a → obj (ΓL1 ++ (Δ ++ ΓL2)) ΓR b
  preR : ∀ {ΓL ΓR1 ΓR2 Δ : List M.Obj} {a b : M.Obj},
    obj ΓL (ΓR1 ++ (a :: ΓR2)) b → M.Hom Δ a → obj ΓL (ΓR1 ++ (Δ ++ ΓR2)) b
  post_id : ∀ {ΓL ΓR : List M.Obj} {b : M.Obj} (q : obj ΓL ΓR b),
    HEq (post (ΔL := []) (ΔR := []) (M.id b) q) q
  post_post : ∀ {ΘL ΘR ΔL ΔR ΓL ΓR : List M.Obj} {b c d : M.Obj}
    (h : M.Hom (ΘL ++ (c :: ΘR)) d) (g : M.Hom (ΔL ++ (b :: ΔR)) c) (q : obj ΓL ΓR b),
    HEq (post h (post g q))
        (post (ΔL := ΘL ++ ΔL) (ΔR := ΔR ++ ΘR)
          ((by simp [List.append_assoc] :
            ΘL ++ ((ΔL ++ (b :: ΔR)) ++ ΘR) = (ΘL ++ ΔL) ++ (b :: (ΔR ++ ΘR))) ▸
            M.subst h g) q)
  preL_post : ∀ {ΔL1 ΔL2 ΔR ΓL ΓR Θ : List M.Obj} {a b c : M.Obj}
    (g : M.Hom ((ΔL1 ++ (a :: ΔL2)) ++ (b :: ΔR)) c) (q : obj ΓL ΓR b) (f : M.Hom Θ a),
    HEq (preL (ΓL1 := ΔL1) (ΓL2 := ΔL2 ++ ΓL)
          ((by simp [List.append_assoc] :
            (ΔL1 ++ (a :: ΔL2)) ++ ΓL = ΔL1 ++ (a :: (ΔL2 ++ ΓL))) ▸ post g q) f)
        (post (ΔL := ΔL1 ++ (Θ ++ ΔL2)) (ΔR := ΔR)
          ((by simp [List.append_assoc] :
            ΔL1 ++ (Θ ++ (ΔL2 ++ (b :: ΔR))) = (ΔL1 ++ (Θ ++ ΔL2)) ++ (b :: ΔR)) ▸
            M.subst (ΓL := ΔL1) (ΓR := ΔL2 ++ (b :: ΔR))
              ((by simp [List.append_assoc] :
                (ΔL1 ++ (a :: ΔL2)) ++ (b :: ΔR) = ΔL1 ++ (a :: (ΔL2 ++ (b :: ΔR)))) ▸ g) f) q)
  preR_post : ∀ {ΔL ΔR1 ΔR2 ΓL ΓR Θ : List M.Obj} {a b c : M.Obj}
    (g : M.Hom (ΔL ++ (b :: (ΔR1 ++ (a :: ΔR2)))) c) (q : obj ΓL ΓR b) (f : M.Hom Θ a),
    HEq (preR (ΓR1 := ΓR ++ ΔR1) (ΓR2 := ΔR2)
          ((by simp [List.append_assoc] :
            ΓR ++ (ΔR1 ++ (a :: ΔR2)) = (ΓR ++ ΔR1) ++ (a :: ΔR2)) ▸ post g q) f)
        (post (ΔL := ΔL) (ΔR := ΔR1 ++ (Θ ++ ΔR2))
          ((by simp [List.append_assoc] :
            (ΔL ++ (b :: ΔR1)) ++ (Θ ++ ΔR2) = ΔL ++ (b :: (ΔR1 ++ (Θ ++ ΔR2)))) ▸
            M.subst (ΓL := ΔL ++ (b :: ΔR1)) (ΓR := ΔR2)
              ((by simp [List.append_assoc] :
                ΔL ++ (b :: (ΔR1 ++ (a :: ΔR2))) = (ΔL ++ (b :: ΔR1)) ++ (a :: ΔR2)) ▸ g) f) q)

/-- A morphism of context-based copresheaves `Q1 → Q2`. -/
structure CtxCopshHom {M : Multicategory} (Q1 Q2 : CtxCopsh M) where
  app : ∀ (ΓL ΓR : List M.Obj) (b : M.Obj), Q1.obj ΓL ΓR b → Q2.obj ΓL ΓR b
  nat_post : ∀ {ΔL ΔR ΓL ΓR : List M.Obj} {b c : M.Obj}
    (g : M.Hom (ΔL ++ (b :: ΔR)) c) (q : Q1.obj ΓL ΓR b),
    app (ΔL ++ ΓL) (ΓR ++ ΔR) c (Q1.post g q) = Q2.post g (app ΓL ΓR b q)
  nat_preL : ∀ {ΓL1 ΓL2 ΓR Δ : List M.Obj} {a b : M.Obj}
    (q : Q1.obj (ΓL1 ++ (a :: ΓL2)) ΓR b) (f : M.Hom Δ a),
    app (ΓL1 ++ (Δ ++ ΓL2)) ΓR b (Q1.preL q f) = Q2.preL (app (ΓL1 ++ (a :: ΓL2)) ΓR b q) f
  nat_preR : ∀ {ΓL ΓR1 ΓR2 Δ : List M.Obj} {a b : M.Obj}
    (q : Q1.obj ΓL (ΓR1 ++ (a :: ΓR2)) b) (f : M.Hom Δ a),
    app ΓL (ΓR1 ++ (Δ ++ ΓR2)) b (Q1.preR q f) = Q2.preR (app ΓL (ΓR1 ++ (a :: ΓR2)) b q) f

/-- An isomorphism of context-based copresheaves `Q1 ≅ Q2`. -/
structure CtxCopshIso {M : Multicategory} (Q1 Q2 : CtxCopsh M) where
  toHom : CtxCopshHom Q1 Q2
  invHom : CtxCopshHom Q2 Q1
  left_inv : ∀ (ΓL ΓR : List M.Obj) (b : M.Obj) (q : Q1.obj ΓL ΓR b),
    invHom.app ΓL ΓR b (toHom.app ΓL ΓR b q) = q
  right_inv : ∀ (ΓL ΓR : List M.Obj) (b : M.Obj) (q : Q2.obj ΓL ΓR b),
    toHom.app ΓL ΓR b (invHom.app ΓL ΓR b q) = q

/-- The representable context-based copresheaf `y^{co}(X)(ΓL, ΓR; b) = M.Hom (ΓL ++ X :: ΓR) b`. -/
def repCtxCopsh (M : Multicategory) (X : M.Obj) : CtxCopsh M where
  obj := fun ΓL ΓR b => M.Hom (ΓL ++ (X :: ΓR)) b
  post := fun {ΔL ΔR ΓL ΓR _ _} g q =>
    (by simp [List.append_assoc] :
      ΔL ++ ((ΓL ++ (X :: ΓR)) ++ ΔR) = (ΔL ++ ΓL) ++ (X :: (ΓR ++ ΔR))) ▸ M.subst g q
  preL := fun {ΓL1 ΓL2 ΓR Δ a _} q f =>
    (by simp [List.append_assoc] :
      ΓL1 ++ (Δ ++ (ΓL2 ++ (X :: ΓR))) = (ΓL1 ++ (Δ ++ ΓL2)) ++ (X :: ΓR)) ▸
      M.subst (ΓL := ΓL1) (ΓR := ΓL2 ++ (X :: ΓR))
        ((by simp [List.append_assoc] :
          (ΓL1 ++ (a :: ΓL2)) ++ (X :: ΓR) = ΓL1 ++ (a :: (ΓL2 ++ (X :: ΓR)))) ▸ q) f
  preR := fun {ΓL ΓR1 ΓR2 Δ a _} q f =>
    (by simp [List.append_assoc] :
      (ΓL ++ (X :: ΓR1)) ++ (Δ ++ ΓR2) = ΓL ++ (X :: (ΓR1 ++ (Δ ++ ΓR2)))) ▸
      M.subst (ΓL := ΓL ++ (X :: ΓR1)) (ΓR := ΓR2)
        ((by simp [List.append_assoc] :
          ΓL ++ (X :: (ΓR1 ++ (a :: ΓR2))) = (ΓL ++ (X :: ΓR1)) ++ (a :: ΓR2)) ▸ q) f
  post_id := fun {ΓL ΓR b} q => by
    simp only [eqRec_heq_iff]
    exact M.subst_id_left q
  post_post := fun {ΘL ΘR ΔL ΔR ΓL ΓR b c d} h g q => by
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    have hgen : ∀ {A1 A2 : List M.Obj} (he : A1 = A2) (u : M.Hom A1 c),
        HEq (M.subst (ΓL := ΘL) (ΓR := ΘR) h (he ▸ u)) (M.subst h u) := by
      intro A1 A2 he u; cases he; rfl
    exact (hgen _ _).trans (M.subst_assoc_seq h g q).symm
  preL_post := fun {ΔL1 ΔL2 ΔR ΓL ΓR Θ a b c} g q f => by
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    have hpar := M.subst_assoc_par (ΓL := ΔL1) (ΓM := ΔL2) (ΓR := ΔR) (a := a) (b := b)
      ((by simp [List.append_assoc] :
        (ΔL1 ++ (a :: ΔL2)) ++ (b :: ΔR) = ΔL1 ++ (a :: (ΔL2 ++ (b :: ΔR)))) ▸ g) f q
    have hcongrR : ∀ {R1 R2 : List M.Obj} (hR : R1 = R2)
        (u1 : M.Hom (ΔL1 ++ (a :: R1)) c) (u2 : M.Hom (ΔL1 ++ (a :: R2)) c),
        HEq u1 u2 → HEq (M.subst (ΓL := ΔL1) (ΓR := R1) u1 f) (M.subst (ΓL := ΔL1) (ΓR := R2) u2 f) := by
      intro R1 R2 hR u1 u2 hu; cases hR; cases hu; rfl
    have hgg : ((by simp [List.append_assoc] :
        ΔL1 ++ (a :: (ΔL2 ++ (b :: ΔR))) = (ΔL1 ++ (a :: ΔL2)) ++ (b :: ΔR)) ▸
        ((by simp [List.append_assoc] :
          (ΔL1 ++ (a :: ΔL2)) ++ (b :: ΔR) = ΔL1 ++ (a :: (ΔL2 ++ (b :: ΔR)))) ▸ g)) = g := by
      apply eq_of_heq
      simp only [eqRec_heq_iff]
      exact HEq.rfl
    refine HEq.trans ?_ hpar.symm
    refine hcongrR (by simp [List.append_assoc]) _ _ ?_
    rw [hgg]
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    exact HEq.rfl
  preR_post := fun {ΔL ΔR1 ΔR2 ΓL ΓR Θ a b c} g q f => by
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    have hpar := M.subst_assoc_par (ΓL := ΔL) (ΓM := ΔR1) (ΓR := ΔR2) (a := b) (b := a) g q f
    have hcongrL : ∀ {L1 L2 : List M.Obj} (hL : L1 = L2)
        (u1 : M.Hom (L1 ++ (a :: ΔR2)) c) (u2 : M.Hom (L2 ++ (a :: ΔR2)) c),
        HEq u1 u2 → HEq (M.subst (ΓL := L1) (ΓR := ΔR2) u1 f) (M.subst (ΓL := L2) (ΓR := ΔR2) u2 f) := by
      intro L1 L2 hL u1 u2 hu; cases hL; cases hu; rfl
    refine HEq.trans ?_ hpar
    refine hcongrL (by simp [List.append_assoc]) _ _ ?_
    simp only [eqRec_heq_iff, heq_eqRec_iff]
    exact HEq.rfl

/-- The coproduct context-based copresheaf `(A + B)(ΓL, ΓR; D) = (ΓL, A, ΓR → D) × (ΓL, B, ΓR → D)`. -/
def coprodCtxCopsh (M : Multicategory) (A B : M.Obj) : CtxCopsh M where
  obj := fun ΓL ΓR D => M.Hom (ΓL ++ (A :: ΓR)) D × M.Hom (ΓL ++ (B :: ΓR)) D
  post := fun g q => ((repCtxCopsh M A).post g q.1, (repCtxCopsh M B).post g q.2)
  preL := fun q f => ((repCtxCopsh M A).preL q.1 f, (repCtxCopsh M B).preL q.2 f)
  preR := fun q f => ((repCtxCopsh M A).preR q.1 f, (repCtxCopsh M B).preR q.2 f)
  post_id := fun {ΓL ΓR b} q => by
    have h1 := (repCtxCopsh M A).post_id q.1
    have h2 := (repCtxCopsh M B).post_id q.2
    have hpair : ∀ {L1 L2 R1 R2 : List M.Obj} (hL : L1 = L2) (hR : R1 = R2)
        (x1 : M.Hom (L1 ++ (A :: R1)) b) (y1 : M.Hom (L1 ++ (B :: R1)) b)
        (x2 : M.Hom (L2 ++ (A :: R2)) b) (y2 : M.Hom (L2 ++ (B :: R2)) b),
        HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro L1 L2 R1 R2 hL hR x1 y1 x2 y2 hx hy; cases hL; cases hR; cases hx; cases hy; rfl
    exact hpair rfl (List.append_nil ΓR) _ _ _ _ h1 h2
  post_post := fun {ΘL ΘR ΔL ΔR ΓL ΓR b c d} h g q => by
    have h1 := (repCtxCopsh M A).post_post h g q.1
    have h2 := (repCtxCopsh M B).post_post h g q.2
    have hpair : ∀ {L1 L2 R1 R2 : List M.Obj} (hL : L1 = L2) (hR : R1 = R2)
        (x1 : M.Hom (L1 ++ (A :: R1)) d) (y1 : M.Hom (L1 ++ (B :: R1)) d)
        (x2 : M.Hom (L2 ++ (A :: R2)) d) (y2 : M.Hom (L2 ++ (B :: R2)) d),
        HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro L1 L2 R1 R2 hL hR x1 y1 x2 y2 hx hy; cases hL; cases hR; cases hx; cases hy; rfl
    exact hpair (List.append_assoc ΘL ΔL ΓL).symm (List.append_assoc ΓR ΔR ΘR) _ _ _ _ h1 h2
  preL_post := fun {ΔL1 ΔL2 ΔR ΓL ΓR Θ a b c} g q f => by
    have h1 := (repCtxCopsh M A).preL_post g q.1 f
    have h2 := (repCtxCopsh M B).preL_post g q.2 f
    have hcastP : ∀ {L1 L2 : List M.Obj} (hL : L1 = L2)
        (p : M.Hom (L1 ++ (A :: (ΓR ++ ΔR))) c × M.Hom (L1 ++ (B :: (ΓR ++ ΔR))) c),
        (hL ▸ p : M.Hom (L2 ++ (A :: (ΓR ++ ΔR))) c × M.Hom (L2 ++ (B :: (ΓR ++ ΔR))) c) =
          (hL ▸ p.1, hL ▸ p.2) := by
      intro L1 L2 hL p; cases hL; rfl
    rw [hcastP]
    have hpair : ∀ {L1 L2 : List M.Obj} (hL : L1 = L2)
        (x1 : M.Hom (L1 ++ (A :: (ΓR ++ ΔR))) c) (y1 : M.Hom (L1 ++ (B :: (ΓR ++ ΔR))) c)
        (x2 : M.Hom (L2 ++ (A :: (ΓR ++ ΔR))) c) (y2 : M.Hom (L2 ++ (B :: (ΓR ++ ΔR))) c),
        HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro L1 L2 hL x1 y1 x2 y2 hx hy; cases hL; cases hx; cases hy; rfl
    exact hpair (by simp [List.append_assoc]) _ _ _ _ h1 h2
  preR_post := fun {ΔL ΔR1 ΔR2 ΓL ΓR Θ a b c} g q f => by
    have h1 := (repCtxCopsh M A).preR_post g q.1 f
    have h2 := (repCtxCopsh M B).preR_post g q.2 f
    have hcastP : ∀ {R1 R2 : List M.Obj} (hR : R1 = R2)
        (p : M.Hom ((ΔL ++ ΓL) ++ (A :: R1)) c × M.Hom ((ΔL ++ ΓL) ++ (B :: R1)) c),
        (hR ▸ p : M.Hom ((ΔL ++ ΓL) ++ (A :: R2)) c × M.Hom ((ΔL ++ ΓL) ++ (B :: R2)) c) =
          (hR ▸ p.1, hR ▸ p.2) := by
      intro R1 R2 hR p; cases hR; rfl
    rw [hcastP]
    have hpair : ∀ {R1 R2 : List M.Obj} (hR : R1 = R2)
        (x1 : M.Hom ((ΔL ++ ΓL) ++ (A :: R1)) c) (y1 : M.Hom ((ΔL ++ ΓL) ++ (B :: R1)) c)
        (x2 : M.Hom ((ΔL ++ ΓL) ++ (A :: R2)) c) (y2 : M.Hom ((ΔL ++ ΓL) ++ (B :: R2)) c),
        HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro R1 R2 hR x1 y1 x2 y2 hx hy; cases hR; cases hx; cases hy; rfl
    exact hpair (by simp [List.append_assoc]) _ _ _ _ h1 h2

/-! ## Section 5: Distributive Boolean Lattice Multicategory Witness (`boolMul`) -/

/-- Iterated conjunction of a list of booleans (empty meet is `true`). -/
def boolMeetList : List Bool → Bool
  | [] => true
  | x :: xs => x && boolMeetList xs

/-- The 2-element Boolean lattice multicategory `boolMul`:
    `Hom Γ y := PLift (boolMeetList Γ = false ∨ y = true)`. -/
def boolMul : Multicategory where
  Obj := Bool
  Hom := fun Γ y => PLift (boolMeetList Γ = false ∨ y = true)
  id := fun x => ⟨by cases x <;> simp [boolMeetList]⟩
  subst := fun {ΓL ΓR Δ a b} h g => ⟨by
    have hm : ∀ (L1 L2 : List Bool),
        boolMeetList (L1 ++ L2) = (boolMeetList L1 && boolMeetList L2) := by
      intro L1 L2
      induction L1 with
      | nil => simp [boolMeetList]
      | cons x xs ih =>
        show (x && boolMeetList (xs ++ L2)) = ((x && boolMeetList xs) && boolMeetList L2)
        rw [ih]
        cases x <;> cases boolMeetList xs <;> cases boolMeetList L2 <;> rfl
    have hh := h.down
    have hg := g.down
    rw [hm] at hh
    rw [hm, hm]
    change ((boolMeetList ΓL && (a && boolMeetList ΓR)) = false ∨ b = true) at hh
    generalize boolMeetList ΓL = xL at hh ⊢
    generalize boolMeetList Δ = xD at hg ⊢
    generalize boolMeetList ΓR = xR at hh ⊢
    cases xL <;> cases xD <;> cases xR <;> cases a <;> cases b <;> simp at hh hg ⊢⟩
  subst_id_left := fun {Δ a} f => by
    have hL : ([] : List Bool) ++ (Δ ++ []) = Δ := by simp
    cases f with
    | up pf =>
      have h : ∀ (L1 L2 : List Bool) (hL : L1 = L2)
          (p1 : boolMeetList L1 = false ∨ a = true)
          (p2 : boolMeetList L2 = false ∨ a = true),
          HEq (PLift.up p1) (PLift.up p2) := by
        intro L1 L2 hL p1 p2; cases hL; rfl
      exact h _ _ hL _ _
  subst_id_right := fun _ => rfl
  subst_assoc_seq := fun {ΔL ΔR ΓL ΓR Θ a b c} _ _ _ => by
    have hL : (ΔL ++ ΓL) ++ (Θ ++ (ΓR ++ ΔR)) = ΔL ++ ((ΓL ++ (Θ ++ ΓR)) ++ ΔR) := by
      simp [List.append_assoc]
    have h : ∀ (L1 L2 : List Bool) (hL : L1 = L2)
        (p1 : boolMeetList L1 = false ∨ c = true)
        (p2 : boolMeetList L2 = false ∨ c = true),
        HEq (PLift.up p1) (PLift.up p2) := by
      intro L1 L2 hL p1 p2; cases hL; rfl
    exact h _ _ hL _ _
  subst_assoc_par := fun {ΓL ΓM ΓR Δ1 Δ2 a b c} _ _ _ => by
    have hL : (ΓL ++ (Δ1 ++ ΓM)) ++ (Δ2 ++ ΓR) = ΓL ++ (Δ1 ++ (ΓM ++ (Δ2 ++ ΓR))) := by
      simp [List.append_assoc]
    have h : ∀ (L1 L2 : List Bool) (hL : L1 = L2)
        (p1 : boolMeetList L1 = false ∨ c = true)
        (p2 : boolMeetList L2 = false ∨ c = true),
        HEq (PLift.up p1) (PLift.up p2) := by
      intro L1 L2 hL p1 p2; cases hL; rfl
    exact h _ _ hL _ _

/-! ## Main Theorem (MO 278357) -/

/--
**Main Theorem (MO 278357 — Generalized (Co)-Presheaves for Generalized Multicategories)**:

1. **Multicategorical `T`-Presheaves (`P : 1 → T O`)**:
   - Yoneda lemma: for every multicategory `M`, object `X`, and presheaf `P : MulPsh M`,
     `MulPshHom (repPsh M X) P ≃ P.obj [X]`.
   - Binary product representability: if `P` represents `prodPsh M A B`, then
     `M.Hom Γ P ≃ M.Hom Γ A × M.Hom Γ B` for every domain list `Γ`.

2. **Failure of Naive Dual Copresheaves (`Q : O → T 1`)**:
   In the diamond lattice multicategory `diamondMul` (`M_3`):
   - `Diamond.top` represents the naive coproduct copresheaf `naiveCoprodCopsh diamondMul .a .b`
     (`Mul(top^n; C) ≃ Π_{m + l = n} Mul(a^m, b^l; C)` for all `n : Nat` and `C : Diamond`),
   - Yet the distributive coproduct law fails: there is no bijection
     `diamondMul.Hom [.top, .c] .bot ≃ diamondMul.Hom [.a, .c] .bot × diamondMul.Hom [.b, .c] .bot`.

3. **Context-Based Copresheaves (`A_1, ..., Q, ..., A_n → B`)**:
   - Context-copresheaf Yoneda lemma: for every multicategory `M`, object `X`, and
     context-based copresheaf `Q : CtxCopsh M`, `CtxCopshHom (repCtxCopsh M X) Q ≃ Q.obj [] [] X`.
   - Forced distributivity: if `S` represents `coprodCtxCopsh M A B`, then for every
     context `(ΓL, ΓR)` and codomain `D`,
     `M.Hom (ΓL ++ (S :: ΓR)) D ≃ M.Hom (ΓL ++ (A :: ΓR)) D × M.Hom (ΓL ++ (B :: ΓR)) D`,
     and in particular for all `C, D : M.Obj`,
     `M.Hom [S, C] D ≃ M.Hom [A, C] D × M.Hom [B, C] D`.

4. **Positive Existence and Strict Separation**:
   - In the distributive Boolean lattice multicategory `boolMul`, `true` represents
     `coprodCtxCopsh boolMul false true`.
   - In `diamondMul`, no object `S` represents `coprodCtxCopsh diamondMul .a .b`.
-/
theorem main :
    -- (1) Multicategorical T-presheaves: Yoneda lemma and product representability
    (∀ (M : Multicategory) (X : M.Obj) (P : MulPsh M),
      Nonempty (TypeIso (MulPshHom (repPsh M X) P) (P.obj [X]))) ∧
    (∀ (M : Multicategory) (A B P : M.Obj),
      Nonempty (MulPshIso (repPsh M P) (prodPsh M A B)) →
        ∀ Γ : List M.Obj, Nonempty (TypeIso (M.Hom Γ P) (M.Hom Γ A × M.Hom Γ B))) ∧
    -- (2) Failure of naive dual copresheaves Q : O → T 1 in diamondMul
    (Nonempty (NaiveCopshIso (repNaiveCopsh diamondMul .top)
        (naiveCoprodCopsh diamondMul .a .b)) ∧
      ¬ Nonempty (TypeIso (diamondMul.Hom [.top, .c] .bot)
        (diamondMul.Hom [.a, .c] .bot × diamondMul.Hom [.b, .c] .bot))) ∧
    -- (3) Context-based copresheaves: Yoneda lemma and forced distributive coproducts
    (∀ (M : Multicategory) (X : M.Obj) (Q : CtxCopsh M),
      Nonempty (TypeIso (CtxCopshHom (repCtxCopsh M X) Q) (Q.obj [] [] X))) ∧
    (∀ (M : Multicategory) (A B S : M.Obj),
      Nonempty (CtxCopshIso (repCtxCopsh M S) (coprodCtxCopsh M A B)) →
        (∀ (ΓL ΓR : List M.Obj) (D : M.Obj),
          Nonempty (TypeIso (M.Hom (ΓL ++ (S :: ΓR)) D)
            (M.Hom (ΓL ++ (A :: ΓR)) D × M.Hom (ΓL ++ (B :: ΓR)) D))) ∧
        (∀ (C D : M.Obj),
          Nonempty (TypeIso (M.Hom [S, C] D) (M.Hom [A, C] D × M.Hom [B, C] D)))) ∧
    -- (4) Positive witness (boolMul) and strict separation (diamondMul)
    (Nonempty (CtxCopshIso (repCtxCopsh boolMul true) (coprodCtxCopsh boolMul false true)) ∧
      ∀ S : Diamond, ¬ Nonempty (CtxCopshIso (repCtxCopsh diamondMul S)
        (coprodCtxCopsh diamondMul .a .b))) := by
  sorry

end OMA.S_mo_278357
