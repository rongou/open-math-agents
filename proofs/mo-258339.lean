import OMAStatements.S_mo_258339

namespace OMA.S_mo_258339.Proof

open OMA.S_mo_258339

/-! ## Section 1: Basic Ring, DGA, DGCategory, and Finite Sum Lemmas -/

private theorem ring_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem dga_add_zero {R : CRing} (A : DGA R) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem dga_neg_add {R : CRing} (A : DGA R) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem dga_add_left_cancel {R : CRing} (A : DGA R) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, dga_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem dga_add_self_zero {R : CRing} (A : DGA R) {x : A.Carrier}
    (h : A.add x x = x) : x = A.zero :=
  dga_add_left_cancel A (by rw [h, dga_add_zero])

private theorem dga_neg_zero {R : CRing} (A : DGA R) : A.neg A.zero = A.zero := by
  have h : A.add A.zero (A.neg A.zero) = A.add A.zero A.zero := by
    rw [A.add_neg, A.zero_add]
  exact dga_add_left_cancel A h

private theorem dga_neg_neg {R : CRing} (A : DGA R) (x : A.Carrier) : A.neg (A.neg x) = x := by
  apply dga_add_left_cancel A (x := A.neg x)
  rw [A.add_neg, dga_neg_add]

private theorem dga_neg_add_distrib {R : CRing} (A : DGA R) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply dga_add_left_cancel A (x := A.add x y)
  rw [A.add_neg, A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x),
      A.add_assoc (A.neg x), A.add_neg, dga_add_zero, A.add_neg]

private theorem dga_smul_zero {R : CRing} (A : DGA R) (r : R.Carrier) :
    A.smul r A.zero = A.zero := by
  apply dga_add_self_zero A
  rw [← A.smul_add, A.zero_add]

private theorem dga_zero_smul {R : CRing} (A : DGA R) (x : A.Carrier) :
    A.smul R.zero x = A.zero := by
  apply dga_add_self_zero A
  rw [← A.add_smul, R.zero_add]

private theorem dga_smul_neg {R : CRing} (A : DGA R) (r : R.Carrier) (x : A.Carrier) :
    A.smul r (A.neg x) = A.neg (A.smul r x) := by
  apply dga_add_left_cancel A (x := A.smul r x)
  rw [← A.smul_add, A.add_neg, dga_smul_zero, A.add_neg]

private theorem dga_zero_mul {R : CRing} (A : DGA R) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  apply dga_add_self_zero A
  rw [← A.add_mul, A.zero_add]

private theorem dga_mul_zero {R : CRing} (A : DGA R) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  apply dga_add_self_zero A
  rw [← A.mul_add, A.zero_add]

private theorem dga_neg_mul {R : CRing} (A : DGA R) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply dga_add_left_cancel A (x := A.mul x y)
  rw [← A.add_mul, A.add_neg, dga_zero_mul, A.add_neg]

private theorem dga_mul_neg {R : CRing} (A : DGA R) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply dga_add_left_cancel A (x := A.mul x y)
  rw [← A.mul_add, A.add_neg, dga_mul_zero, A.add_neg]

private theorem dga_d_zero {R : CRing} (A : DGA R) : A.d A.zero = A.zero := by
  apply dga_add_self_zero A
  rw [← A.d_add, A.zero_add]

private theorem dga_d_neg {R : CRing} (A : DGA R) (x : A.Carrier) :
    A.d (A.neg x) = A.neg (A.d x) := by
  apply dga_add_left_cancel A (x := A.d x)
  rw [← A.d_add, A.add_neg, dga_d_zero, A.add_neg]

private theorem dga_parity_zero {R : CRing} (A : DGA R) : A.parity A.zero = A.zero := by
  apply dga_add_self_zero A
  rw [← A.parity_add, A.zero_add]

private theorem dga_parity_neg {R : CRing} (A : DGA R) (x : A.Carrier) :
    A.parity (A.neg x) = A.neg (A.parity x) := by
  apply dga_add_left_cancel A (x := A.parity x)
  rw [← A.parity_add, A.add_neg, dga_parity_zero, A.add_neg]

private theorem dgc_add_zero {R : CRing} (C : DGCategory R) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]

private theorem dgc_neg_add {R : CRing} (C : DGCategory R) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero := by
  rw [C.add_comm, C.add_neg]

private theorem dgc_add_left_cancel {R : CRing} (C : DGCategory R) {X Y : C.Obj}
    {f g h : C.Hom X Y} (heq : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) heq
  rw [← C.add_assoc, ← C.add_assoc, dgc_neg_add, C.zero_add, C.zero_add] at h1
  exact h1

private theorem dgc_add_self_zero {R : CRing} (C : DGCategory R) {X Y : C.Obj}
    {f : C.Hom X Y} (h : C.add f f = f) : f = C.zero :=
  dgc_add_left_cancel C (by rw [h, dgc_add_zero])

private theorem dgc_comp_zero {R : CRing} (C : DGCategory R) {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.zero (X := X) (Y := Y)) = C.zero := by
  apply dgc_add_self_zero C
  rw [← C.comp_add, C.zero_add]

private theorem dgc_zero_comp {R : CRing} (C : DGCategory R) {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zero (X := Y) (Y := Z)) f = C.zero := by
  apply dgc_add_self_zero C
  rw [← C.add_comp, C.zero_add]

private theorem dgc_d_zero {R : CRing} (C : DGCategory R) {X Y : C.Obj} :
    C.d (C.zero (X := X) (Y := Y)) = C.zero := by
  apply dgc_add_self_zero C
  rw [← C.d_add, C.zero_add]

private theorem dgc_parity_zero {R : CRing} (C : DGCategory R) {X Y : C.Obj} :
    C.parity (C.zero (X := X) (Y := Y)) = C.zero := by
  apply dgc_add_self_zero C
  rw [← C.parity_add, C.zero_add]

private theorem dgq_add_zero {R : CRing} {n : Nat} (Q : DGQuiver R n) {i j : Fin n}
    (a : Q.Arr i j) : Q.add a Q.zero = a := by
  rw [Q.add_comm, Q.zero_add]

private theorem dgq_add_left_cancel {R : CRing} {n : Nat} (Q : DGQuiver R n) {i j : Fin n}
    {a b c : Q.Arr i j} (h : Q.add a b = Q.add a c) : b = c := by
  have h1 := congrArg (Q.add (Q.neg a)) h
  rw [← Q.add_assoc, ← Q.add_assoc, Q.add_comm (Q.neg a) a, Q.add_neg, Q.zero_add, Q.zero_add] at h1
  exact h1

private theorem dgq_add_self_zero {R : CRing} {n : Nat} (Q : DGQuiver R n) {i j : Fin n}
    {a : Q.Arr i j} (h : Q.add a a = a) : a = Q.zero :=
  dgq_add_left_cancel Q (by rw [h, dgq_add_zero])

private theorem dgq_d_zero {R : CRing} {n : Nat} (Q : DGQuiver R n) {i j : Fin n} :
    Q.d (Q.zero (i := i) (j := j)) = Q.zero := by
  apply dgq_add_self_zero Q
  rw [← Q.d_add, Q.zero_add]

private theorem dgq_parity_zero {R : CRing} {n : Nat} (Q : DGQuiver R n) {i j : Fin n} :
    Q.parity (Q.zero (i := i) (j := j)) = Q.zero := by
  apply dgq_add_self_zero Q
  rw [← Q.parity_add, Q.zero_add]

private theorem dgq_neg_eq {R : CRing} {n : Nat} (Q : DGQuiver R n) {i j : Fin n}
    {a b : Q.Arr i j} (h : Q.add a b = Q.zero) : b = Q.neg a := by
  apply dgq_add_left_cancel Q (a := a)
  rw [h, Q.add_neg]

/-! ### Finite sum lemmas -/

private theorem finSum_congr {α : Type} (z : α) (add : α → α → α) :
    ∀ {n : Nat} {f g : Fin n → α}, (∀ i, f i = g i) →
      finSum z add f = finSum z add g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp [finSum]
    rw [finSum_congr z add (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero {α : Type} (z : α) (add : α → α → α) (hz : add z z = z) :
    ∀ {n : Nat}, finSum z add (fun _ : Fin n => z) = z
  | 0 => rfl
  | n + 1 => by
    dsimp [finSum]
    rw [finSum_zero z add hz, hz]

private theorem finSum_add {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ {n : Nat} (f g : Fin n → α),
      finSum z add (fun i => add (f i) (g i)) = add (finSum z add f) (finSum z add g)
  | 0, _, _ => (hz z).symm
  | n + 1, f, g => by
    dsimp [finSum]
    rw [finSum_add z add hassoc hcomm hz]
    rw [hassoc, ← hassoc (finSum z add (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)),
        hcomm (finSum z add (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩),
        hassoc, ← hassoc]

private theorem finSum_map {α β : Type} (za : α) (adda : α → α → α)
    (zb : β) (addb : β → β → β) (h : α → β)
    (h0 : h za = zb) (hadd : ∀ x y, h (adda x y) = addb (h x) (h y)) :
    ∀ {n : Nat} (f : Fin n → α),
      h (finSum za adda f) = finSum zb addb (fun i => h (f i))
  | 0, _ => h0
  | n + 1, f => by
    dsimp [finSum]
    rw [hadd, finSum_map za adda zb addb h h0 hadd]

private theorem finSum_swap {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ {m n : Nat} (f : Fin m → Fin n → α),
      finSum z add (fun i => finSum z add (fun j => f i j)) =
      finSum z add (fun j => finSum z add (fun i => f i j))
  | 0, _, _ => (finSum_zero z add (hz z)).symm
  | m + 1, n, f => by
    dsimp [finSum]
    rw [finSum_swap z add hassoc hcomm hz, ← finSum_add z add hassoc hcomm hz]

private theorem finSum_single {α : Type} (z : α) (add : α → α → α)
    (hzL : ∀ a, add z a = a) (hzR : ∀ a, add a z = a) :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → α),
      (∀ i, i ≠ k → f i = z) → finSum z add f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    dsimp [finSum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.2) with hlt | heq
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := fun he =>
        Nat.ne_of_lt hlt (congrArg Fin.val he).symm
      rw [h ⟨n, Nat.lt_succ_self n⟩ hne, hzR]
      let k' : Fin n := ⟨k.1, hlt⟩
      have h' : ∀ i : Fin n, i ≠ k' → f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = z := by
        intro i hi
        apply h
        intro he
        apply hi
        have hv : i.1 = k.1 := congrArg Fin.val he
        exact Fin.ext hv
      exact finSum_single z add hzL hzR k' (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) h'
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      have h0 : finSum z add (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = z := by
        rw [finSum_congr z add (g := fun _ => z)]
        · exact finSum_zero z add (hzL z)
        · intro i
          apply h
          intro he
          have : i.1 = n := (congrArg Fin.val he).trans heq
          exact Nat.ne_of_lt i.2 this
      rw [h0, hzL, hk]

private theorem finSum_inDeg {R : CRing} (A : DGA R) (k : Int) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      (∀ i, A.InDeg k (f i)) → A.InDeg k (finSum A.zero A.add f)
  | 0, _, _ => A.inDeg_zero k
  | n + 1, _, hf =>
    A.inDeg_add (finSum_inDeg A k _ (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (hf ⟨n, Nat.lt_succ_self n⟩)

private theorem finSum_dgc_inDeg {R : CRing} (C : DGCategory R) {X Y : C.Obj} (k : Int) :
    ∀ {n : Nat} (f : Fin n → C.Hom X Y),
      (∀ i, C.InDeg k (f i)) → C.InDeg k (finSum C.zero C.add f)
  | 0, _, _ => C.inDeg_zero k
  | n + 1, _, hf =>
    C.inDeg_add (finSum_dgc_inDeg C k _ (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (hf ⟨n, Nat.lt_succ_self n⟩)

/-! ## Section 2: Clause 1 — Free Path DGA `PathDGA R Q` -/

private inductive PathExpr (R : CRing) {n : Nat} (Q : DGQuiver R n) : Type
  | zero : PathExpr R Q
  | one : PathExpr R Q
  | vertex : Fin n → PathExpr R Q
  | arr : ∀ {i j : Fin n}, Q.Arr i j → PathExpr R Q
  | add : PathExpr R Q → PathExpr R Q → PathExpr R Q
  | neg : PathExpr R Q → PathExpr R Q
  | smul : R.Carrier → PathExpr R Q → PathExpr R Q
  | mul : PathExpr R Q → PathExpr R Q → PathExpr R Q

private def pathParityExpr {R : CRing} {n : Nat} {Q : DGQuiver R n} :
    PathExpr R Q → PathExpr R Q
  | .zero => .zero
  | .one => .one
  | .vertex i => .vertex i
  | .arr a => .arr (Q.parity a)
  | .add x y => .add (pathParityExpr x) (pathParityExpr y)
  | .neg x => .neg (pathParityExpr x)
  | .smul r x => .smul r (pathParityExpr x)
  | .mul x y => .mul (pathParityExpr x) (pathParityExpr y)

private def pathDExpr {R : CRing} {n : Nat} {Q : DGQuiver R n} :
    PathExpr R Q → PathExpr R Q
  | .zero => .zero
  | .one => .zero
  | .vertex _ => .zero
  | .arr a => .arr (Q.d a)
  | .add x y => .add (pathDExpr x) (pathDExpr y)
  | .neg x => .neg (pathDExpr x)
  | .smul r x => .smul r (pathDExpr x)
  | .mul x y => .add (.mul (pathDExpr x) y) (.mul (pathParityExpr x) (pathDExpr y))

private inductive PathRel {R : CRing} {n : Nat} (Q : DGQuiver R n) :
    PathExpr R Q → PathExpr R Q → Prop
  | refl (x) : PathRel Q x x
  | symm {x y} : PathRel Q x y → PathRel Q y x
  | trans {x y z} : PathRel Q x y → PathRel Q y z → PathRel Q x z
  | add_cong {x₁ x₂ y₁ y₂} : PathRel Q x₁ x₂ → PathRel Q y₁ y₂ →
      PathRel Q (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x₁ x₂} : PathRel Q x₁ x₂ → PathRel Q (.neg x₁) (.neg x₂)
  | smul_cong (r) {x₁ x₂} : PathRel Q x₁ x₂ → PathRel Q (.smul r x₁) (.smul r x₂)
  | mul_cong {x₁ x₂ y₁ y₂} : PathRel Q x₁ x₂ → PathRel Q y₁ y₂ →
      PathRel Q (.mul x₁ y₁) (.mul x₂ y₂)
  | add_assoc (x y z) : PathRel Q (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : PathRel Q (.add x y) (.add y x)
  | zero_add (x) : PathRel Q (.add .zero x) x
  | add_neg (x) : PathRel Q (.add x (.neg x)) .zero
  | smul_add (r x y) : PathRel Q (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | add_smul (r s x) : PathRel Q (.smul (R.add r s) x) (.add (.smul r x) (.smul s x))
  | mul_smul (r s x) : PathRel Q (.smul (R.mul r s) x) (.smul r (.smul s x))
  | one_smul (x) : PathRel Q (.smul R.one x) x
  | mul_assoc (x y z) : PathRel Q (.mul (.mul x y) z) (.mul x (.mul y z))
  | one_mul (x) : PathRel Q (.mul .one x) x
  | mul_one (x) : PathRel Q (.mul x .one) x
  | mul_add (x y z) : PathRel Q (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  | add_mul (x y z) : PathRel Q (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  | mul_smul_right (r x y) : PathRel Q (.mul x (.smul r y)) (.smul r (.mul x y))
  | smul_mul_left (r x y) : PathRel Q (.mul (.smul r x) y) (.smul r (.mul x y))
  | vertex_idem (i) : PathRel Q (.mul (.vertex i) (.vertex i)) (.vertex i)
  | vertex_orth {i j} : i ≠ j → PathRel Q (.mul (.vertex i) (.vertex j)) .zero
  | vertex_sum : PathRel Q (finSum .zero .add PathExpr.vertex) .one
  | arr_zero {i j} : PathRel Q (.arr (Q.zero (i := i) (j := j))) .zero
  | arr_add {i j} (a b : Q.Arr i j) : PathRel Q (.arr (Q.add a b)) (.add (.arr a) (.arr b))
  | arr_smul {i j} (r) (a : Q.Arr i j) : PathRel Q (.arr (Q.smul r a)) (.smul r (.arr a))
  | left_vertex {i j} (a : Q.Arr i j) : PathRel Q (.mul (.vertex j) (.arr a)) (.arr a)
  | right_vertex {i j} (a : Q.Arr i j) : PathRel Q (.mul (.arr a) (.vertex i)) (.arr a)

private abbrev PathQuot {R : CRing} {n : Nat} (Q : DGQuiver R n) : Type :=
  Quot (PathRel Q)

private abbrev pqMk {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathExpr R Q) : PathQuot Q :=
  Quot.mk (PathRel Q) x

private theorem pq_eq {R : CRing} {n : Nat} {Q : DGQuiver R n} {x y : PathExpr R Q}
    (h : PathRel Q x y) : pqMk x = pqMk y :=
  Quot.sound h

private def pqAdd {R : CRing} {n : Nat} {Q : DGQuiver R n} :
    PathQuot Q → PathQuot Q → PathQuot Q :=
  Quot.lift₂ (fun x y => pqMk (.add x y))
    (fun _ _ _ h => pq_eq (.add_cong (.refl _) h))
    (fun _ _ _ h => pq_eq (.add_cong h (.refl _)))

private def pqNeg {R : CRing} {n : Nat} {Q : DGQuiver R n} : PathQuot Q → PathQuot Q :=
  Quot.lift (fun x => pqMk (.neg x)) (fun _ _ h => pq_eq (.neg_cong h))

private def pqSmul {R : CRing} {n : Nat} {Q : DGQuiver R n} (r : R.Carrier) :
    PathQuot Q → PathQuot Q :=
  Quot.lift (fun x => pqMk (.smul r x)) (fun _ _ h => pq_eq (.smul_cong r h))

private def pqMul {R : CRing} {n : Nat} {Q : DGQuiver R n} :
    PathQuot Q → PathQuot Q → PathQuot Q :=
  Quot.lift₂ (fun x y => pqMk (.mul x y))
    (fun _ _ _ h => pq_eq (.mul_cong (.refl _) h))
    (fun _ _ _ h => pq_eq (.mul_cong h (.refl _)))

private theorem pq_zero_add {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqAdd (pqMk .zero) x = x :=
  by induction x using Quot.ind with | _ a => exact pq_eq (.zero_add a)

private theorem pq_add_comm {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqAdd x y = pqAdd y x :=
  by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact pq_eq (.add_comm a b)

private theorem pq_add_assoc {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y z : PathQuot Q) :
    pqAdd (pqAdd x y) z = pqAdd x (pqAdd y z) :=
  by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact pq_eq (.add_assoc a b c)

private theorem pq_add_neg {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqAdd x (pqNeg x) = pqMk .zero :=
  by induction x using Quot.ind with | _ a => exact pq_eq (.add_neg a)

private theorem pq_add_zero {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqAdd x (pqMk .zero) = x := by
  rw [pq_add_comm, pq_zero_add]

private theorem pq_add_left_cancel {R : CRing} {n : Nat} {Q : DGQuiver R n}
    {x y z : PathQuot Q} (h : pqAdd x y = pqAdd x z) : y = z := by
  have h1 := congrArg (pqAdd (pqNeg x)) h
  rw [← pq_add_assoc, ← pq_add_assoc, pq_add_comm (pqNeg x) x, pq_add_neg,
      pq_zero_add, pq_zero_add] at h1
  exact h1

private theorem pq_add_self_zero {R : CRing} {n : Nat} {Q : DGQuiver R n}
    {x : PathQuot Q} (h : pqAdd x x = x) : x = pqMk .zero :=
  pq_add_left_cancel (by rw [h, pq_add_zero])

private theorem pq_mul_add {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y z : PathQuot Q) :
    pqMul x (pqAdd y z) = pqAdd (pqMul x y) (pqMul x z) :=
  by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact pq_eq (.mul_add a b c)

private theorem pq_add_mul {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y z : PathQuot Q) :
    pqMul (pqAdd x y) z = pqAdd (pqMul x z) (pqMul y z) :=
  by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact pq_eq (.add_mul a b c)

private theorem pq_mul_assoc {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y z : PathQuot Q) :
    pqMul (pqMul x y) z = pqMul x (pqMul y z) :=
  by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact pq_eq (.mul_assoc a b c)

private theorem pq_one_mul {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqMul (pqMk .one) x = x :=
  by induction x using Quot.ind with | _ a => exact pq_eq (.one_mul a)

private theorem pq_mul_one {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqMul x (pqMk .one) = x :=
  by induction x using Quot.ind with | _ a => exact pq_eq (.mul_one a)

private theorem pq_zero_mul {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqMul (pqMk .zero) x = pqMk .zero := by
  apply pq_add_self_zero
  rw [← pq_add_mul, pq_zero_add]

private theorem pq_mul_zero {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqMul x (pqMk .zero) = pqMk .zero := by
  apply pq_add_self_zero
  rw [← pq_mul_add, pq_zero_add]

private theorem pq_smul_add {R : CRing} {n : Nat} {Q : DGQuiver R n}
    (r : R.Carrier) (x y : PathQuot Q) :
    pqSmul r (pqAdd x y) = pqAdd (pqSmul r x) (pqSmul r y) :=
  by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact pq_eq (.smul_add r a b)

private theorem pq_smul_zero {R : CRing} {n : Nat} {Q : DGQuiver R n} (r : R.Carrier) :
    pqSmul r (pqMk (.zero : PathExpr R Q)) = pqMk .zero := by
  apply pq_add_self_zero
  rw [← pq_smul_add, pq_zero_add]

private theorem pq_neg_mul {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqMul (pqNeg x) y = pqNeg (pqMul x y) := by
  apply pq_add_left_cancel (x := pqMul x y)
  rw [← pq_add_mul, pq_add_neg, pq_zero_mul, pq_add_neg]

private theorem pq_mul_neg {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqMul x (pqNeg y) = pqNeg (pqMul x y) := by
  apply pq_add_left_cancel (x := pqMul x y)
  rw [← pq_mul_add, pq_add_neg, pq_mul_zero, pq_add_neg]

private theorem pq_neg_zero {R : CRing} {n : Nat} {Q : DGQuiver R n} :
    pqNeg (pqMk (.zero : PathExpr R Q)) = pqMk .zero := by
  apply pq_add_left_cancel (x := pqMk .zero)
  rw [pq_add_neg, pq_zero_add]

private theorem pq_arr_neg {R : CRing} {n : Nat} {Q : DGQuiver R n} {i j : Fin n}
    (a : Q.Arr i j) : pqMk (.arr (Q.neg a)) = pqNeg (pqMk (.arr a)) := by
  apply pq_add_left_cancel (x := pqMk (.arr a))
  have h1 : pqAdd (pqMk (.arr a)) (pqMk (.arr (Q.neg a))) = pqMk (.arr (Q.add a (Q.neg a))) :=
    (pq_eq (.arr_add a (Q.neg a))).symm
  rw [h1, Q.add_neg, pq_eq .arr_zero, pq_add_neg]

private theorem pq_parity_respects {R : CRing} {n : Nat} {Q : DGQuiver R n}
    {x y : PathExpr R Q} (h : PathRel Q x y) :
    pqMk (pathParityExpr x) = pqMk (pathParityExpr y) := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 =>
    change pqAdd (pqMk (pathParityExpr _)) (pqMk (pathParityExpr _)) =
           pqAdd (pqMk (pathParityExpr _)) (pqMk (pathParityExpr _))
    rw [ih1, ih2]
  | neg_cong _ ih =>
    change pqNeg (pqMk (pathParityExpr _)) = pqNeg (pqMk (pathParityExpr _))
    rw [ih]
  | smul_cong r _ ih =>
    change pqSmul r (pqMk (pathParityExpr _)) = pqSmul r (pqMk (pathParityExpr _))
    rw [ih]
  | mul_cong _ _ ih1 ih2 =>
    change pqMul (pqMk (pathParityExpr _)) (pqMk (pathParityExpr _)) =
           pqMul (pqMk (pathParityExpr _)) (pqMk (pathParityExpr _))
    rw [ih1, ih2]
  | add_assoc a b c => exact pq_eq (.add_assoc _ _ _)
  | add_comm a b => exact pq_eq (.add_comm _ _)
  | zero_add a => exact pq_eq (.zero_add _)
  | add_neg a => exact pq_eq (.add_neg _)
  | smul_add r a b => exact pq_eq (.smul_add r _ _)
  | add_smul r s a => exact pq_eq (.add_smul r s _)
  | mul_smul r s a => exact pq_eq (.mul_smul r s _)
  | one_smul a => exact pq_eq (.one_smul _)
  | mul_assoc a b c => exact pq_eq (.mul_assoc _ _ _)
  | one_mul a => exact pq_eq (.one_mul _)
  | mul_one a => exact pq_eq (.mul_one _)
  | mul_add a b c => exact pq_eq (.mul_add _ _ _)
  | add_mul a b c => exact pq_eq (.add_mul _ _ _)
  | mul_smul_right r a b => exact pq_eq (.mul_smul_right r _ _)
  | smul_mul_left r a b => exact pq_eq (.smul_mul_left r _ _)
  | vertex_idem i => exact pq_eq (.vertex_idem i)
  | vertex_orth hne => exact pq_eq (.vertex_orth hne)
  | vertex_sum =>
    have hsum : ∀ {m : Nat} (f : Fin m → Fin n),
        pathParityExpr (finSum (.zero : PathExpr R Q) .add (fun i => .vertex (f i))) =
        finSum .zero .add (fun i => .vertex (f i)) := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp [finSum, pathParityExpr]
        rw [ih]
    rw [hsum]
    exact pq_eq .vertex_sum
  | arr_zero =>
    dsimp [pathParityExpr]
    rw [dgq_parity_zero]
    exact pq_eq .arr_zero
  | arr_add a b =>
    dsimp [pathParityExpr]
    rw [Q.parity_add]
    exact pq_eq (.arr_add _ _)
  | arr_smul r a =>
    dsimp [pathParityExpr]
    rw [Q.parity_smul]
    exact pq_eq (.arr_smul r _)
  | left_vertex a => exact pq_eq (.left_vertex _)
  | right_vertex a => exact pq_eq (.right_vertex _)

private def pqParity {R : CRing} {n : Nat} {Q : DGQuiver R n} : PathQuot Q → PathQuot Q :=
  Quot.lift (fun x => pqMk (pathParityExpr x)) (fun _ _ h => pq_parity_respects h)

private theorem pq_d_respects {R : CRing} {n : Nat} {Q : DGQuiver R n}
    {x y : PathExpr R Q} (h : PathRel Q x y) :
    pqMk (pathDExpr x) = pqMk (pathDExpr y) := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 =>
    change pqAdd (pqMk (pathDExpr _)) (pqMk (pathDExpr _)) =
           pqAdd (pqMk (pathDExpr _)) (pqMk (pathDExpr _))
    rw [ih1, ih2]
  | neg_cong _ ih =>
    change pqNeg (pqMk (pathDExpr _)) = pqNeg (pqMk (pathDExpr _))
    rw [ih]
  | smul_cong r _ ih =>
    change pqSmul r (pqMk (pathDExpr _)) = pqSmul r (pqMk (pathDExpr _))
    rw [ih]
  | mul_cong h1 h2 ih1 ih2 =>
    change pqAdd (pqMul (pqMk (pathDExpr _)) (pqMk _))
                 (pqMul (pqMk (pathParityExpr _)) (pqMk (pathDExpr _))) =
           pqAdd (pqMul (pqMk (pathDExpr _)) (pqMk _))
                 (pqMul (pqMk (pathParityExpr _)) (pqMk (pathDExpr _)))
    rw [ih1, ih2, pq_eq h2, pq_parity_respects h1]
  | add_assoc a b c => exact pq_eq (.add_assoc _ _ _)
  | add_comm a b => exact pq_eq (.add_comm _ _)
  | zero_add a => exact pq_eq (.zero_add _)
  | add_neg a => exact pq_eq (.add_neg _)
  | smul_add r a b => exact pq_eq (.smul_add r _ _)
  | add_smul r s a => exact pq_eq (.add_smul r s _)
  | mul_smul r s a => exact pq_eq (.mul_smul r s _)
  | one_smul a => exact pq_eq (.one_smul _)
  | mul_assoc a b c =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk b))
                               (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr b)))) (pqMk c))
                 (pqMul (pqMul (pqMk (pathParityExpr a)) (pqMk (pathParityExpr b))) (pqMk (pathDExpr c))) =
           pqAdd (pqMul (pqMk (pathDExpr a)) (pqMul (pqMk b) (pqMk c)))
                 (pqMul (pqMk (pathParityExpr a))
                        (pqAdd (pqMul (pqMk (pathDExpr b)) (pqMk c))
                               (pqMul (pqMk (pathParityExpr b)) (pqMk (pathDExpr c)))))
    rw [pq_add_mul, pq_mul_add, pq_mul_assoc, pq_mul_assoc, pq_mul_assoc, pq_add_assoc]
  | one_mul a =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqMk .zero) (pqMk a)) (pqMul (pqMk .one) (pqMk (pathDExpr a))) =
           pqMk (pathDExpr a)
    rw [pq_zero_mul, pq_one_mul, pq_zero_add]
  | mul_one a =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk .one)) (pqMul (pqMk (pathParityExpr a)) (pqMk .zero)) =
           pqMk (pathDExpr a)
    rw [pq_mul_one, pq_mul_zero, pq_add_zero]
  | mul_add a b c =>
    dsimp [pathDExpr]
    change pqAdd (pqMul (pqMk (pathDExpr a)) (pqAdd (pqMk b) (pqMk c)))
                 (pqMul (pqMk (pathParityExpr a)) (pqAdd (pqMk (pathDExpr b)) (pqMk (pathDExpr c)))) =
           pqAdd (pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk b)) (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr b))))
                 (pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk c)) (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr c))))
    rw [pq_mul_add, pq_mul_add, pq_add_assoc, pq_add_assoc]
    congr 1
    rw [← pq_add_assoc (pqMul (pqMk (pathDExpr a)) (pqMk c)),
        pq_add_comm (pqMul (pqMk (pathDExpr a)) (pqMk c)),
        pq_add_assoc]
  | add_mul a b c =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqAdd (pqMk (pathDExpr a)) (pqMk (pathDExpr b))) (pqMk c))
                 (pqMul (pqAdd (pqMk (pathParityExpr a)) (pqMk (pathParityExpr b))) (pqMk (pathDExpr c))) =
           pqAdd (pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk c)) (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr c))))
                 (pqAdd (pqMul (pqMk (pathDExpr b)) (pqMk c)) (pqMul (pqMk (pathParityExpr b)) (pqMk (pathDExpr c))))
    rw [pq_add_mul, pq_add_mul, pq_add_assoc, pq_add_assoc]
    congr 1
    rw [← pq_add_assoc (pqMul (pqMk (pathDExpr b)) (pqMk c)),
        pq_add_comm (pqMul (pqMk (pathDExpr b)) (pqMk c)),
        pq_add_assoc]
  | mul_smul_right r a b =>
    dsimp [pathDExpr]
    change pqAdd (pqMul (pqMk (pathDExpr a)) (pqSmul r (pqMk b)))
                 (pqMul (pqMk (pathParityExpr a)) (pqSmul r (pqMk (pathDExpr b)))) =
           pqSmul r (pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk b))
                           (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr b))))
    have h1 : pqMul (pqMk (pathDExpr a)) (pqSmul r (pqMk b)) = pqSmul r (pqMul (pqMk (pathDExpr a)) (pqMk b)) :=
      pq_eq (.mul_smul_right r _ _)
    have h2 : pqMul (pqMk (pathParityExpr a)) (pqSmul r (pqMk (pathDExpr b))) =
        pqSmul r (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr b))) :=
      pq_eq (.mul_smul_right r _ _)
    rw [h1, h2, pq_smul_add]
  | smul_mul_left r a b =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqSmul r (pqMk (pathDExpr a))) (pqMk b))
                 (pqMul (pqSmul r (pqMk (pathParityExpr a))) (pqMk (pathDExpr b))) =
           pqSmul r (pqAdd (pqMul (pqMk (pathDExpr a)) (pqMk b))
                           (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr b))))
    have h1 : pqMul (pqSmul r (pqMk (pathDExpr a))) (pqMk b) = pqSmul r (pqMul (pqMk (pathDExpr a)) (pqMk b)) :=
      pq_eq (.smul_mul_left r _ _)
    have h2 : pqMul (pqSmul r (pqMk (pathParityExpr a))) (pqMk (pathDExpr b)) =
        pqSmul r (pqMul (pqMk (pathParityExpr a)) (pqMk (pathDExpr b))) :=
      pq_eq (.smul_mul_left r _ _)
    rw [h1, h2, pq_smul_add]
  | vertex_idem i =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqMk .zero) (pqMk (.vertex i))) (pqMul (pqMk (.vertex i)) (pqMk .zero)) =
           pqMk .zero
    rw [pq_zero_mul, pq_mul_zero, pq_zero_add]
  | vertex_orth hne =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqMk .zero) (pqMk (.vertex _))) (pqMul (pqMk (.vertex _)) (pqMk .zero)) =
           pqMk .zero
    rw [pq_zero_mul, pq_mul_zero, pq_zero_add]
  | vertex_sum =>
    have hsum : ∀ {m : Nat} (f : Fin m → Fin n),
        pqMk (pathDExpr (finSum (.zero : PathExpr R Q) .add (fun i => .vertex (f i)))) =
        pqMk .zero := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp [finSum, pathDExpr]
        change pqAdd (pqMk (pathDExpr _)) (pqMk .zero) = pqMk .zero
        rw [ih, pq_zero_add]
    exact hsum id
  | arr_zero =>
    dsimp [pathDExpr]
    rw [dgq_d_zero]
    exact pq_eq .arr_zero
  | arr_add a b =>
    dsimp [pathDExpr]
    rw [Q.d_add]
    exact pq_eq (.arr_add _ _)
  | arr_smul r a =>
    dsimp [pathDExpr]
    rw [Q.d_smul]
    exact pq_eq (.arr_smul r _)
  | left_vertex a =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqMk .zero) (pqMk (.arr a)))
                 (pqMul (pqMk (.vertex _)) (pqMk (.arr (Q.d a)))) =
           pqMk (.arr (Q.d a))
    rw [pq_zero_mul, pq_zero_add]; exact pq_eq (.left_vertex (Q.d a))
  | right_vertex a =>
    dsimp [pathDExpr, pathParityExpr]
    change pqAdd (pqMul (pqMk (.arr (Q.d a))) (pqMk (.vertex _)))
                 (pqMul (pqMk (.arr (Q.parity a))) (pqMk .zero)) =
           pqMk (.arr (Q.d a))
    rw [pq_mul_zero, pq_add_zero]; exact pq_eq (.right_vertex (Q.d a))

private def pqD {R : CRing} {n : Nat} {Q : DGQuiver R n} : PathQuot Q → PathQuot Q :=
  Quot.lift (fun x => pqMk (pathDExpr x)) (fun _ _ h => pq_d_respects h)

private theorem pq_parity_parity {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqParity (pqParity x) = x := by
  induction x using Quot.ind with | _ a =>
  induction a with
  | zero => rfl
  | one => rfl
  | vertex i => rfl
  | arr a =>
    change pqMk (.arr (Q.parity (Q.parity a))) = pqMk (.arr a)
    rw [Q.parity_parity]
  | add x y ihx ihy =>
    change pqAdd (pqParity (pqParity (pqMk x))) (pqParity (pqParity (pqMk y))) =
           pqAdd (pqMk x) (pqMk y)
    rw [ihx, ihy]
  | neg x ih =>
    change pqNeg (pqParity (pqParity (pqMk x))) = pqNeg (pqMk x)
    rw [ih]
  | smul r x ih =>
    change pqSmul r (pqParity (pqParity (pqMk x))) = pqSmul r (pqMk x)
    rw [ih]
  | mul x y ihx ihy =>
    change pqMul (pqParity (pqParity (pqMk x))) (pqParity (pqParity (pqMk y))) =
           pqMul (pqMk x) (pqMk y)
    rw [ihx, ihy]

private theorem pq_d_parity {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqD (pqParity x) = pqNeg (pqParity (pqD x)) := by
  induction x using Quot.ind with | _ a =>
  induction a with
  | zero => exact pq_neg_zero.symm
  | one => exact pq_neg_zero.symm
  | vertex i => exact pq_neg_zero.symm
  | arr a =>
    change pqMk (.arr (Q.d (Q.parity a))) = pqNeg (pqMk (.arr (Q.parity (Q.d a))))
    rw [Q.d_parity, pq_arr_neg]
  | add x y ihx ihy =>
    change pqAdd (pqD (pqParity (pqMk x))) (pqD (pqParity (pqMk y))) =
           pqNeg (pqAdd (pqParity (pqD (pqMk x))) (pqParity (pqD (pqMk y))))
    rw [ihx, ihy]
    apply pq_add_left_cancel (x := pqAdd (pqParity (pqD (pqMk x))) (pqParity (pqD (pqMk y))))
    rw [pq_add_neg, pq_add_assoc, ← pq_add_assoc (pqParity (pqD (pqMk y))),
        pq_add_comm (pqParity (pqD (pqMk y))) (pqNeg (pqParity (pqD (pqMk x)))),
        pq_add_assoc (pqNeg (pqParity (pqD (pqMk x)))), pq_add_neg, pq_add_zero, pq_add_neg]
  | neg x ih =>
    change pqNeg (pqD (pqParity (pqMk x))) = pqNeg (pqNeg (pqParity (pqD (pqMk x))))
    rw [ih]
  | smul r x ih =>
    change pqSmul r (pqD (pqParity (pqMk x))) = pqNeg (pqSmul r (pqParity (pqD (pqMk x))))
    rw [ih]
    apply pq_add_left_cancel (x := pqSmul r (pqParity (pqD (pqMk x))))
    rw [← pq_smul_add, pq_add_neg, pq_smul_zero, pq_add_neg]
  | mul x y ihx ihy =>
    change pqAdd (pqMul (pqD (pqParity (pqMk x))) (pqParity (pqMk y)))
                 (pqMul (pqParity (pqParity (pqMk x))) (pqD (pqParity (pqMk y)))) =
           pqNeg (pqAdd (pqMul (pqParity (pqD (pqMk x))) (pqParity (pqMk y)))
                        (pqMul (pqParity (pqParity (pqMk x))) (pqParity (pqD (pqMk y)))))
    rw [ihx, ihy, pq_neg_mul, pq_mul_neg]
    apply pq_add_left_cancel
      (x := pqAdd (pqMul (pqParity (pqD (pqMk x))) (pqParity (pqMk y)))
                  (pqMul (pqParity (pqParity (pqMk x))) (pqParity (pqD (pqMk y)))))
    rw [pq_add_neg, pq_add_assoc,
        ← pq_add_assoc (pqMul (pqParity (pqParity (pqMk x))) (pqParity (pqD (pqMk y)))),
        pq_add_comm (pqMul (pqParity (pqParity (pqMk x))) (pqParity (pqD (pqMk y))))
                    (pqNeg (pqMul (pqParity (pqD (pqMk x))) (pqParity (pqMk y)))),
        pq_add_assoc (pqNeg (pqMul (pqParity (pqD (pqMk x))) (pqParity (pqMk y)))),
        pq_add_neg, pq_add_zero, pq_add_neg]

private theorem pq_d_d {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqD (pqD x) = pqMk .zero := by
  induction x using Quot.ind with | _ a =>
  induction a with
  | zero => rfl
  | one => rfl
  | vertex i => rfl
  | arr a =>
    change pqMk (.arr (Q.d (Q.d a))) = pqMk .zero
    rw [Q.d_d]
    exact pq_eq .arr_zero
  | add x y ihx ihy =>
    change pqAdd (pqD (pqD (pqMk x))) (pqD (pqD (pqMk y))) = pqMk .zero
    rw [ihx, ihy, pq_zero_add]
  | neg x ih =>
    change pqNeg (pqD (pqD (pqMk x))) = pqMk .zero
    rw [ih, pq_neg_zero]
  | smul r x ih =>
    change pqSmul r (pqD (pqD (pqMk x))) = pqMk .zero
    rw [ih, pq_smul_zero]
  | mul x y ihx ihy =>
    change pqAdd
      (pqAdd (pqMul (pqD (pqD (pqMk x))) (pqMk y))
             (pqMul (pqParity (pqD (pqMk x))) (pqD (pqMk y))))
      (pqAdd (pqMul (pqD (pqParity (pqMk x))) (pqD (pqMk y)))
             (pqMul (pqParity (pqParity (pqMk x))) (pqD (pqD (pqMk y))))) = pqMk .zero
    rw [ihx, ihy, pq_zero_mul, pq_mul_zero, pq_zero_add, pq_add_zero,
        pq_d_parity, pq_neg_mul, pq_add_neg]

private inductive PathInDeg {R : CRing} {n : Nat} (Q : DGQuiver R n) :
    Int → PathQuot Q → Prop
  | zero (k) : PathInDeg Q k (pqMk .zero)
  | one : PathInDeg Q 0 (pqMk .one)
  | vertex (i) : PathInDeg Q 0 (pqMk (.vertex i))
  | arr {i j k} {a : Q.Arr i j} : Q.InDeg k a → PathInDeg Q k (pqMk (.arr a))
  | add {k x y} : PathInDeg Q k x → PathInDeg Q k y → PathInDeg Q k (pqAdd x y)
  | neg {k x} : PathInDeg Q k x → PathInDeg Q k (pqNeg x)
  | smul {k} (r) {x} : PathInDeg Q k x → PathInDeg Q k (pqSmul r x)
  | mul {k l x y} : PathInDeg Q k x → PathInDeg Q l y → PathInDeg Q (k + l) (pqMul x y)

private theorem signPow_zero (R : CRing) : signPow R 0 = R.one := rfl

private theorem pq_parity_add {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqParity (pqAdd x y) = pqAdd (pqParity x) (pqParity y) := by
  induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => rfl

private theorem pq_parity_neg {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqParity (pqNeg x) = pqNeg (pqParity x) := by
  induction x using Quot.ind with | _ a => rfl

private theorem pq_parity_smul {R : CRing} {n : Nat} {Q : DGQuiver R n} (r : R.Carrier) (x : PathQuot Q) :
    pqParity (pqSmul r x) = pqSmul r (pqParity x) := by
  induction x using Quot.ind with | _ a => rfl

private theorem pq_parity_mul {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqParity (pqMul x y) = pqMul (pqParity x) (pqParity y) := by
  induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => rfl

private theorem pq_d_add {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqD (pqAdd x y) = pqAdd (pqD x) (pqD y) := by
  induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => rfl

private theorem pq_d_neg {R : CRing} {n : Nat} {Q : DGQuiver R n} (x : PathQuot Q) :
    pqD (pqNeg x) = pqNeg (pqD x) := by
  induction x using Quot.ind with | _ a => rfl

private theorem pq_d_smul {R : CRing} {n : Nat} {Q : DGQuiver R n} (r : R.Carrier) (x : PathQuot Q) :
    pqD (pqSmul r x) = pqSmul r (pqD x) := by
  induction x using Quot.ind with | _ a => rfl

private theorem pq_d_mul {R : CRing} {n : Nat} {Q : DGQuiver R n} (x y : PathQuot Q) :
    pqD (pqMul x y) = pqAdd (pqMul (pqD x) y) (pqMul (pqParity x) (pqD y)) := by
  induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => rfl

private theorem pq_parity_inDeg {R : CRing} {n : Nat} {Q : DGQuiver R n}
    {k : Int} {x : PathQuot Q} (hx : PathInDeg Q k x) :
    pqParity x = pqSmul (signPow R k) x := by
  induction hx with
  | zero k => exact (pq_smul_zero (signPow R k)).symm
  | one =>
    rw [signPow_zero]
    exact (pq_eq (.one_smul .one)).symm
  | vertex i =>
    rw [signPow_zero]
    exact (pq_eq (.one_smul (.vertex i))).symm
  | arr ha =>
    change pqMk (.arr (Q.parity _)) = pqSmul (signPow R _) (pqMk (.arr _))
    rw [Q.parity_inDeg ha]
    exact pq_eq (.arr_smul _ _)
  | add _ _ ihx ihy =>
    rw [pq_parity_add, ihx, ihy, pq_smul_add]
  | neg _ ih =>
    rw [pq_parity_neg, ih]
    apply pq_add_left_cancel (x := pqSmul _ _)
    rw [pq_add_neg, ← pq_smul_add, pq_add_neg, pq_smul_zero]
  | @smul k r x _ ih =>
    rw [pq_parity_smul, ih]
    induction x using Quot.ind with | _ a =>
    have h1 := pq_eq (.mul_smul r (signPow R k) a)
    have h2 := pq_eq (.mul_smul (signPow R k) r a)
    rw [R.mul_comm] at h1
    exact h1.symm.trans h2
  | @mul k l x y _ _ ihx ihy =>
    rw [pq_parity_mul, ihx, ihy]
    have hsign : R.mul (signPow R k) (signPow R l) = signPow R (k + l) := by
      have hmod : ∀ z : Int, intParity z = true ↔ z % 2 = 0 := by
        intro z
        cases z with
        | ofNat m =>
          dsimp [intParity]
          have hm : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
          rcases hm with h0 | h1
          · rw [h0]; exact ⟨fun _ => by omega, fun _ => rfl⟩
          · rw [h1]; exact ⟨fun h => (by cases h), fun h => by omega⟩
        | negSucc m =>
          dsimp [intParity]
          have hm : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
          rcases hm with h0 | h1
          · rw [h0]; exact ⟨fun h => (by cases h), fun h => by omega⟩
          · rw [h1]; exact ⟨fun _ => by omega, fun _ => rfl⟩
      have hpar : ∀ a b : Int, intParity (a + b) = !(intParity a ^^ intParity b) := by
        intro a b
        have ha := hmod a
        have hb := hmod b
        have hab := hmod (a + b)
        cases hpa : intParity a <;> cases hpb : intParity b <;> cases hpab : intParity (a + b) <;>
          simp only [hpa, hpb, hpab, Bool.false_eq_true, true_iff, false_iff] at ha hb hab
        · omega
        · rfl
        · rfl
        · omega
        · rfl
        · omega
        · omega
        · rfl
      dsimp [signPow]
      rw [hpar]
      cases intParity k <;> cases intParity l
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self, Bool.not_false]
        have hneg1 : ∀ u : R.Carrier, R.mul (R.neg R.one) u = R.neg u := fun u => by
          have h0 : R.add (R.mul R.one u) (R.mul (R.neg R.one) u) = R.zero := by
            rw [R.mul_comm R.one u, R.mul_comm (R.neg R.one) u, ← R.left_distrib,
                R.add_neg]
            have hz : R.mul u R.zero = R.zero := by
              have h := R.left_distrib u R.zero R.zero
              rw [R.zero_add] at h
              have h2 := congrArg (R.add (R.neg (R.mul u R.zero))) h
              rw [R.add_comm (R.neg _) (R.mul u R.zero), R.add_neg,
                  ← R.add_assoc, R.add_comm (R.neg _) (R.mul u R.zero),
                  R.add_neg, R.zero_add] at h2
              exact h2.symm
            exact hz
          rw [R.one_mul] at h0
          have h2 := congrArg (R.add (R.neg u)) h0
          rw [← R.add_assoc, R.add_comm (R.neg u) u, R.add_neg, R.zero_add,
              ring_add_zero] at h2
          exact h2
        rw [hneg1]
        have hnn : R.neg (R.neg R.one) = R.one := by
          have h0 : R.add (R.neg R.one) (R.neg (R.neg R.one)) = R.add (R.neg R.one) R.one := by
            rw [R.add_neg, R.add_comm, R.add_neg]
          have h2 := congrArg (R.add R.one) h0
          rw [← R.add_assoc, ← R.add_assoc, R.add_neg, R.zero_add, R.zero_add] at h2
          exact h2
        exact hnn
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.not_true]
        rw [R.mul_comm, R.one_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.not_true]
        rw [R.one_mul]
      · simp only [↓reduceIte, Bool.xor_self, Bool.not_false]
        rw [R.one_mul]
    rw [← hsign]
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    calc pqMul (pqSmul (signPow R k) (pqMk a)) (pqSmul (signPow R l) (pqMk b))
        = pqSmul (signPow R k) (pqMul (pqMk a) (pqSmul (signPow R l) (pqMk b))) :=
          pq_eq (.smul_mul_left _ _ _)
      _ = pqSmul (signPow R k) (pqSmul (signPow R l) (pqMul (pqMk a) (pqMk b))) :=
          congrArg (pqSmul (signPow R k)) (pq_eq (.mul_smul_right (signPow R l) a b))
      _ = pqSmul (R.mul (signPow R k) (signPow R l)) (pqMul (pqMk a) (pqMk b)) :=
          (pq_eq (.mul_smul _ _ _)).symm

private theorem pq_d_inDeg {R : CRing} {n : Nat} {Q : DGQuiver R n}
    {k : Int} {x : PathQuot Q} (hx : PathInDeg Q k x) :
    PathInDeg Q (k + 1) (pqD x) := by
  induction hx with
  | zero k => exact .zero (k + 1)
  | one => exact .zero (0 + 1)
  | vertex i => exact .zero (0 + 1)
  | arr ha => exact .arr (Q.d_inDeg ha)
  | add _ _ ihx ihy => rw [pq_d_add]; exact .add ihx ihy
  | neg _ ih => rw [pq_d_neg]; exact .neg ih
  | smul r _ ih => rw [pq_d_smul]; exact .smul r ih
  | @mul k l x y hx hy ihx ihy =>
    rw [pq_d_mul]
    have h1 : k + 1 + l = k + l + 1 := by omega
    have h2 : k + (l + 1) = k + l + 1 := by omega
    apply PathInDeg.add
    · rw [← h1]; exact .mul ihx hy
    · rw [pq_parity_inDeg hx, ← h2]
      exact .mul (.smul _ hx) ihy

private def PathDGA (R : CRing) {n : Nat} (Q : DGQuiver R n) : DGA R where
  Carrier := PathQuot Q
  zero := pqMk .zero
  one := pqMk .one
  add := pqAdd
  neg := pqNeg
  smul := pqSmul
  mul := pqMul
  add_assoc := pq_add_assoc
  add_comm := pq_add_comm
  zero_add := pq_zero_add
  add_neg := pq_add_neg
  smul_add := pq_smul_add
  add_smul r s x := by induction x using Quot.ind with | _ a => exact pq_eq (.add_smul r s a)
  mul_smul r s x := by induction x using Quot.ind with | _ a => exact pq_eq (.mul_smul r s a)
  one_smul x := by induction x using Quot.ind with | _ a => exact pq_eq (.one_smul a)
  mul_assoc := pq_mul_assoc
  one_mul := pq_one_mul
  mul_one := pq_mul_one
  mul_add := pq_mul_add
  add_mul := pq_add_mul
  mul_smul_right r x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact pq_eq (.mul_smul_right r a b)
  smul_mul_left r x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact pq_eq (.smul_mul_left r a b)
  InDeg := PathInDeg Q
  inDeg_zero := PathInDeg.zero
  inDeg_add := PathInDeg.add
  inDeg_neg := PathInDeg.neg
  inDeg_smul := PathInDeg.smul
  inDeg_one := PathInDeg.one
  inDeg_mul := PathInDeg.mul
  parity := pqParity
  parity_add x y := by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => exact rfl
  parity_smul r x := by induction x using Quot.ind with | _ _ => exact rfl
  parity_parity := pq_parity_parity
  parity_one := rfl
  parity_mul x y := by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => exact rfl
  parity_inDeg := pq_parity_inDeg
  d := pqD
  d_add x y := by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => exact rfl
  d_smul r x := by induction x using Quot.ind with | _ _ => exact rfl
  d_d := pq_d_d
  d_one := rfl
  d_inDeg := pq_d_inDeg
  d_parity := pq_d_parity
  d_mul x y := by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => exact rfl

private def pathIdems (R : CRing) {n : Nat} (Q : DGQuiver R n) :
    OrthDGIdempotents (PathDGA R Q) n where
  e i := pqMk (.vertex i)
  inDeg i := .vertex i
  d_e _ := rfl
  idem i := pq_eq (.vertex_idem i)
  orth _ _ hne := pq_eq (.vertex_orth hne)
  sum_one := by
    have hsum : finSum (pqMk (.zero : PathExpr R Q)) pqAdd (fun i => pqMk (.vertex i)) =
        pqMk (finSum .zero .add PathExpr.vertex) :=
      (finSum_map .zero .add (pqMk .zero) pqAdd pqMk rfl (fun _ _ => rfl) PathExpr.vertex).symm
    dsimp [PathDGA]
    rw [hsum]
    exact pq_eq .vertex_sum

private def pathIncl (R : CRing) {n : Nat} (Q : DGQuiver R n) :
    DGQuiverRep Q (PathDGA R Q) (pathIdems R Q) where
  mapArr a := pqMk (.arr a)
  map_zero := pq_eq .arr_zero
  map_add a b := pq_eq (.arr_add a b)
  map_smul r a := pq_eq (.arr_smul r a)
  map_inDeg ha := .arr ha
  map_parity _ := rfl
  map_d _ := rfl
  left_idem a := pq_eq (.left_vertex a)
  right_idem a := pq_eq (.right_vertex a)

private def evalPathExpr {R : CRing} {n : Nat} {Q : DGQuiver R n}
    (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E) :
    PathExpr R Q → A.Carrier
  | .zero => A.zero
  | .one => A.one
  | .vertex i => E.e i
  | .arr a => ρ.mapArr a
  | .add x y => A.add (evalPathExpr A E ρ x) (evalPathExpr A E ρ y)
  | .neg x => A.neg (evalPathExpr A E ρ x)
  | .smul r x => A.smul r (evalPathExpr A E ρ x)
  | .mul x y => A.mul (evalPathExpr A E ρ x) (evalPathExpr A E ρ y)

private theorem evalPathExpr_respects {R : CRing} {n : Nat} {Q : DGQuiver R n}
    (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E)
    {x y : PathExpr R Q} (h : PathRel Q x y) :
    evalPathExpr A E ρ x = evalPathExpr A E ρ y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 => dsimp [evalPathExpr]; rw [ih1, ih2]
  | neg_cong _ ih => dsimp [evalPathExpr]; rw [ih]
  | smul_cong _ _ ih => dsimp [evalPathExpr]; rw [ih]
  | mul_cong _ _ ih1 ih2 => dsimp [evalPathExpr]; rw [ih1, ih2]
  | add_assoc _ _ _ => exact A.add_assoc _ _ _
  | add_comm _ _ => exact A.add_comm _ _
  | zero_add _ => exact A.zero_add _
  | add_neg _ => exact A.add_neg _
  | smul_add _ _ _ => exact A.smul_add _ _ _
  | add_smul _ _ _ => exact A.add_smul _ _ _
  | mul_smul _ _ _ => exact A.mul_smul _ _ _
  | one_smul _ => exact A.one_smul _
  | mul_assoc _ _ _ => exact A.mul_assoc _ _ _
  | one_mul _ => exact A.one_mul _
  | mul_one _ => exact A.mul_one _
  | mul_add _ _ _ => exact A.mul_add _ _ _
  | add_mul _ _ _ => exact A.add_mul _ _ _
  | mul_smul_right _ _ _ => exact A.mul_smul_right _ _ _
  | smul_mul_left _ _ _ => exact A.smul_mul_left _ _ _
  | vertex_idem i => exact E.idem i
  | vertex_orth hne => exact E.orth _ _ hne
  | vertex_sum =>
    rw [finSum_map .zero .add A.zero A.add (evalPathExpr A E ρ) rfl (fun _ _ => rfl)]
    exact E.sum_one
  | arr_zero => exact ρ.map_zero
  | arr_add a b => exact ρ.map_add a b
  | arr_smul r a => exact ρ.map_smul r a
  | left_vertex a => exact ρ.left_idem a
  | right_vertex a => exact ρ.right_idem a

private theorem evalPathExpr_parity {R : CRing} {n : Nat} {Q : DGQuiver R n}
    (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E) :
    ∀ a : PathExpr R Q, evalPathExpr A E ρ (pathParityExpr a) = A.parity (evalPathExpr A E ρ a)
  | .zero => (dga_parity_zero A).symm
  | .one => A.parity_one.symm
  | .vertex i => by
    dsimp [pathParityExpr, evalPathExpr]
    rw [A.parity_inDeg (E.inDeg i), signPow_zero, A.one_smul]
  | .arr a => ρ.map_parity a
  | .add x y => by
    dsimp [pathParityExpr, evalPathExpr]
    rw [A.parity_add, evalPathExpr_parity A E ρ x, evalPathExpr_parity A E ρ y]
  | .neg x => by
    dsimp [pathParityExpr, evalPathExpr]
    rw [dga_parity_neg, evalPathExpr_parity A E ρ x]
  | .smul r x => by
    dsimp [pathParityExpr, evalPathExpr]
    rw [A.parity_smul, evalPathExpr_parity A E ρ x]
  | .mul x y => by
    dsimp [pathParityExpr, evalPathExpr]
    rw [A.parity_mul, evalPathExpr_parity A E ρ x, evalPathExpr_parity A E ρ y]

private theorem evalPathExpr_d {R : CRing} {n : Nat} {Q : DGQuiver R n}
    (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E) :
    ∀ a : PathExpr R Q, evalPathExpr A E ρ (pathDExpr a) = A.d (evalPathExpr A E ρ a)
  | .zero => (dga_d_zero A).symm
  | .one => A.d_one.symm
  | .vertex i => (E.d_e i).symm
  | .arr a => ρ.map_d a
  | .add x y => by
    dsimp [pathDExpr, evalPathExpr]
    rw [A.d_add, evalPathExpr_d A E ρ x, evalPathExpr_d A E ρ y]
  | .neg x => by
    dsimp [pathDExpr, evalPathExpr]
    rw [dga_d_neg, evalPathExpr_d A E ρ x]
  | .smul r x => by
    dsimp [pathDExpr, evalPathExpr]
    rw [A.d_smul, evalPathExpr_d A E ρ x]
  | .mul x y => by
    dsimp [pathDExpr, evalPathExpr]
    rw [A.d_mul, evalPathExpr_d A E ρ x, evalPathExpr_d A E ρ y, evalPathExpr_parity A E ρ x]

private def evalPathDGA {R : CRing} {n : Nat} {Q : DGQuiver R n}
    (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E) :
    DGAlgHom (PathDGA R Q) A where
  toFun := Quot.lift (evalPathExpr A E ρ) (fun _ _ h => evalPathExpr_respects A E ρ h)
  map_zero := rfl
  map_one := rfl
  map_add x y := by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
  map_neg x := by induction x using Quot.ind with | _ _ => rfl
  map_smul r x := by induction x using Quot.ind with | _ _ => rfl
  map_mul x y := by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
  map_inDeg hx := by
    let f := Quot.lift (evalPathExpr A E ρ) (fun _ _ h => evalPathExpr_respects A E ρ h)
    have hadd : ∀ x y, f (pqAdd x y) = A.add (f x) (f y) := fun x y => by
      induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
    have hneg : ∀ x, f (pqNeg x) = A.neg (f x) := fun x => by
      induction x using Quot.ind with | _ _ => rfl
    have hsmul : ∀ r x, f (pqSmul r x) = A.smul r (f x) := fun r x => by
      induction x using Quot.ind with | _ _ => rfl
    have hmul : ∀ x y, f (pqMul x y) = A.mul (f x) (f y) := fun x y => by
      induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
    induction hx with
    | zero k => exact A.inDeg_zero k
    | one => exact A.inDeg_one
    | vertex i => exact E.inDeg i
    | arr ha => exact ρ.map_inDeg ha
    | add _ _ ihx ihy => change A.InDeg _ (f (pqAdd _ _)); rw [hadd]; exact A.inDeg_add ihx ihy
    | neg _ ih => change A.InDeg _ (f (pqNeg _)); rw [hneg]; exact A.inDeg_neg ih
    | smul r _ ih => change A.InDeg _ (f (pqSmul r _)); rw [hsmul]; exact A.inDeg_smul r ih
    | mul _ _ ihx ihy => change A.InDeg _ (f (pqMul _ _)); rw [hmul]; exact A.inDeg_mul ihx ihy
  map_parity x := by induction x using Quot.ind with | _ a => exact evalPathExpr_parity A E ρ a
  map_d x := by induction x using Quot.ind with | _ a => exact evalPathExpr_d A E ρ a

private def pathDGA_isFree (R : CRing) {n : Nat} (Q : DGQuiver R n) :
    IsFreePathDGA Q (PathDGA R Q) where
  idems := pathIdems R Q
  incl := pathIncl R Q
  extend := evalPathDGA
  extend_idem _ _ _ _ := rfl
  extend_arr _ _ _ {_ _} _ := rfl
  extend_unique A E ρ Φ hidem harr x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => exact Φ.map_zero
    | one => exact Φ.map_one
    | vertex i => exact hidem i
    | arr a => exact harr a
    | add x y ihx ihy =>
      exact (Φ.map_add (pqMk x) (pqMk y)).trans (by rw [ihx, ihy]; rfl)
    | neg x ih =>
      exact (Φ.map_neg (pqMk x)).trans (by rw [ih]; rfl)
    | smul r x ih =>
      exact (Φ.map_smul r (pqMk x)).trans (by rw [ih]; rfl)
    | mul x y ihx ihy =>
      exact (Φ.map_mul (pqMk x) (pqMk y)).trans (by rw [ihx, ihy]; rfl)

private theorem clause1_free_path_dga (R : CRing) (n : Nat) (Q : DGQuiver R n) :
    ∃ (P : DGA R), Nonempty (IsFreePathDGA Q P) :=
  ⟨PathDGA R Q, ⟨pathDGA_isFree R Q⟩⟩

/-! ## Section 3: Clause 2 — Endomorphism DGA, Bound DG-Quiver Quotient, and `H^0` Recovery -/

private def EndMat {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) : Type :=
  ∀ i j : Fin n, C.Hom (L i) (L j)

private def endZero {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) :
    EndMat C L :=
  fun _ _ => C.zero

private def endAdd {R : CRing} (C : DGCategory R) {n : Nat} {L : Fin n → C.Obj}
    (M N : EndMat C L) : EndMat C L :=
  fun i j => C.add (M i j) (N i j)

private def endNeg {R : CRing} (C : DGCategory R) {n : Nat} {L : Fin n → C.Obj}
    (M : EndMat C L) : EndMat C L :=
  fun i j => C.neg (M i j)

private def endSmul {R : CRing} (C : DGCategory R) {n : Nat} {L : Fin n → C.Obj}
    (r : R.Carrier) (M : EndMat C L) : EndMat C L :=
  fun i j => C.smul r (M i j)

private def endEmbed {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (i j : Fin n) (f : C.Hom (L i) (L j)) : EndMat C L :=
  fun p q =>
    if hp : i = p then
      if hq : j = q then hq ▸ hp ▸ f else C.zero
    else C.zero

private def endIdem {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (i : Fin n) : EndMat C L :=
  endEmbed C L i i (C.id (L i))

private def endOne {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) :
    EndMat C L :=
  fun i j => if h : i = j then h ▸ C.id (L i) else C.zero

private def endMul {R : CRing} (C : DGCategory R) {n : Nat} {L : Fin n → C.Obj}
    (M N : EndMat C L) : EndMat C L :=
  fun i k => finSum C.zero C.add (fun j => C.comp (M j k) (N i j))

private def endParity {R : CRing} (C : DGCategory R) {n : Nat} {L : Fin n → C.Obj}
    (M : EndMat C L) : EndMat C L :=
  fun i j => C.parity (M i j)

private def endD {R : CRing} (C : DGCategory R) {n : Nat} {L : Fin n → C.Obj}
    (M : EndMat C L) : EndMat C L :=
  fun i j => C.d (M i j)

private def EndDGA {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) : DGA R where
  Carrier := EndMat C L
  zero := endZero C L
  one := endOne C L
  add := endAdd C
  neg := endNeg C
  smul := endSmul C
  mul := endMul C
  add_assoc M N P := funext fun i => funext fun j => C.add_assoc (M i j) (N i j) (P i j)
  add_comm M N := funext fun i => funext fun j => C.add_comm (M i j) (N i j)
  zero_add M := funext fun i => funext fun j => C.zero_add (M i j)
  add_neg M := funext fun i => funext fun j => C.add_neg (M i j)
  smul_add r M N := funext fun i => funext fun j => C.smul_add r (M i j) (N i j)
  add_smul r s M := funext fun i => funext fun j => C.add_smul r s (M i j)
  mul_smul r s M := funext fun i => funext fun j => C.mul_smul r s (M i j)
  one_smul M := funext fun i => funext fun j => C.one_smul (M i j)
  mul_assoc M N P := by
    funext i k
    dsimp [endMul]
    have hL : ∀ j, C.comp (finSum C.zero C.add (fun r => C.comp (M r k) (N j r))) (P i j) =
        finSum C.zero C.add (fun r => C.comp (C.comp (M r k) (N j r)) (P i j)) := fun j =>
      finSum_map C.zero C.add C.zero C.add (fun g => C.comp g (P i j))
        (dgc_zero_comp C _) (fun g₁ g₂ => C.add_comp g₁ g₂ _) _
    have hR : ∀ r, C.comp (M r k) (finSum C.zero C.add (fun j => C.comp (N j r) (P i j))) =
        finSum C.zero C.add (fun j => C.comp (M r k) (C.comp (N j r) (P i j))) := fun r =>
      finSum_map C.zero C.add C.zero C.add (fun f => C.comp (M r k) f)
        (dgc_comp_zero C _) (fun f₁ f₂ => C.comp_add _ f₁ f₂) _
    rw [finSum_congr C.zero C.add hL, finSum_congr C.zero C.add hR,
        finSum_swap C.zero C.add C.add_assoc C.add_comm C.zero_add]
    exact finSum_congr C.zero C.add fun r =>
      finSum_congr C.zero C.add fun j => C.comp_assoc (M r k) (N j r) (P i j)
  one_mul M := by
    funext i k
    dsimp [endMul, endOne]
    rw [finSum_single C.zero C.add C.zero_add (dgc_add_zero C) k]
    · rw [dif_pos rfl, C.id_comp]
    · intro j hne
      rw [dif_neg hne, dgc_zero_comp]
  mul_one M := by
    funext i k
    dsimp [endMul, endOne]
    rw [finSum_single C.zero C.add C.zero_add (dgc_add_zero C) i]
    · rw [dif_pos rfl, C.comp_id]
    · intro j hne
      rw [dif_neg (fun h => hne h.symm), dgc_comp_zero]
  mul_add M N P := by
    funext i k
    dsimp [endMul, endAdd]
    rw [← finSum_add C.zero C.add C.add_assoc C.add_comm C.zero_add]
    exact finSum_congr C.zero C.add fun j => C.comp_add (M j k) (N i j) (P i j)
  add_mul M N P := by
    funext i k
    dsimp [endMul, endAdd]
    rw [← finSum_add C.zero C.add C.add_assoc C.add_comm C.zero_add]
    exact finSum_congr C.zero C.add fun j => C.add_comp (M j k) (N j k) (P i j)
  mul_smul_right r M N := by
    funext i k
    dsimp [endMul, endSmul]
    rw [finSum_map C.zero C.add C.zero C.add (C.smul r)
          (by apply dgc_add_self_zero C; rw [← C.smul_add, C.zero_add])
          (fun a b => C.smul_add r a b)]
    exact finSum_congr C.zero C.add fun j => C.comp_smul r (M j k) (N i j)
  smul_mul_left r M N := by
    funext i k
    dsimp [endMul, endSmul]
    rw [finSum_map C.zero C.add C.zero C.add (C.smul r)
          (by apply dgc_add_self_zero C; rw [← C.smul_add, C.zero_add])
          (fun a b => C.smul_add r a b)]
    exact finSum_congr C.zero C.add fun j => C.smul_comp r (M j k) (N i j)
  InDeg k M := ∀ i j, C.InDeg k (M i j)
  inDeg_zero k _ _ := C.inDeg_zero k
  inDeg_add hM hN i j := C.inDeg_add (hM i j) (hN i j)
  inDeg_neg hM i j := C.inDeg_neg (hM i j)
  inDeg_smul {_} r {_} hM i j := C.inDeg_smul r (hM i j)
  inDeg_one i j := by
    dsimp [endOne]
    rcases Decidable.em (i = j) with h | h
    · subst h; rw [dif_pos rfl]; exact C.inDeg_id (L i)
    · rw [dif_neg h]; exact C.inDeg_zero 0
  inDeg_mul hM hN i k :=
    finSum_dgc_inDeg C _ _ fun j => C.inDeg_comp (hM j k) (hN i j)
  parity := endParity C
  parity_add M N := funext fun i => funext fun j => C.parity_add (M i j) (N i j)
  parity_smul r M := funext fun i => funext fun j => C.parity_smul r (M i j)
  parity_parity M := funext fun i => funext fun j => C.parity_parity (M i j)
  parity_one := by
    funext i j
    dsimp [endParity, endOne]
    rcases Decidable.em (i = j) with h | h
    · subst h; rw [dif_pos rfl]; exact C.parity_id (L i)
    · rw [dif_neg h]; exact dgc_parity_zero C
  parity_mul M N := by
    funext i k
    dsimp [endParity, endMul]
    rw [finSum_map C.zero C.add C.zero C.add C.parity (dgc_parity_zero C) C.parity_add]
    exact finSum_congr C.zero C.add fun j => C.parity_comp (M j k) (N i j)
  parity_inDeg hM := funext fun i => funext fun j => C.parity_inDeg (hM i j)
  d := endD C
  d_add M N := funext fun i => funext fun j => C.d_add (M i j) (N i j)
  d_smul r M := funext fun i => funext fun j => C.d_smul r (M i j)
  d_d M := funext fun i => funext fun j => C.d_d (M i j)
  d_one := by
    funext i j
    dsimp [endD, endOne]
    rcases Decidable.em (i = j) with h | h
    · subst h; rw [dif_pos rfl]; exact C.d_id (L i)
    · rw [dif_neg h]; exact dgc_d_zero C
  d_inDeg hM i j := C.d_inDeg (hM i j)
  d_parity M := funext fun i => funext fun j => C.d_parity (M i j)
  d_mul M N := by
    funext i k
    dsimp [endD, endMul, endAdd, endParity]
    rw [finSum_map C.zero C.add C.zero C.add C.d (dgc_d_zero C) C.d_add,
        ← finSum_add C.zero C.add C.add_assoc C.add_comm C.zero_add]
    exact finSum_congr C.zero C.add fun j => C.d_comp (M j k) (N i j)

private theorem endEmbed_same {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (i j : Fin n) (f : C.Hom (L i) (L j)) : endEmbed C L i j f i j = f := by
  dsimp [endEmbed]
  rw [if_pos rfl, if_pos rfl]

private theorem endEmbed_diff {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (i j p q : Fin n) (f : C.Hom (L i) (L j)) (h : i ≠ p ∨ j ≠ q) :
    endEmbed C L i j f p q = C.zero := by
  dsimp [endEmbed]
  rcases h with hp | hq
  · rw [dif_neg hp]
  · rcases Decidable.em (i = p) with hip | hip
    · rw [dif_pos hip, dif_neg hq]
    · rw [dif_neg hip]

private theorem endEmbed_mul {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (i j k : Fin n) (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j)) :
    endMul C (endEmbed C L j k g) (endEmbed C L i j f) = endEmbed C L i k (C.comp g f) := by
  funext p q
  dsimp [endMul]
  rcases Decidable.em (i = p) with rfl | hip
  · rcases Decidable.em (k = q) with rfl | hkq
    · rw [endEmbed_same]
      rw [finSum_single C.zero C.add C.zero_add (dgc_add_zero C) j]
      · rw [endEmbed_same, endEmbed_same]
      · intro r hne
        rw [endEmbed_diff C L j k r k g (Or.inl (fun h => hne h.symm)), dgc_zero_comp]
    · rw [endEmbed_diff C L i k i q _ (Or.inr hkq)]
      rw [finSum_congr C.zero C.add (g := fun _ => C.zero)]
      · exact finSum_zero C.zero C.add (C.zero_add C.zero)
      · intro r
        rw [endEmbed_diff C L j k r q g (Or.inr hkq), dgc_zero_comp]
  · rw [endEmbed_diff C L i k p q _ (Or.inl hip)]
    rw [finSum_congr C.zero C.add (g := fun _ => C.zero)]
    · exact finSum_zero C.zero C.add (C.zero_add C.zero)
    · intro r
      rw [endEmbed_diff C L i j p r f (Or.inl hip), dgc_comp_zero]

private theorem endEmbed_mul_diff {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (i j j' k : Fin n) (hjj' : j ≠ j') (g : C.Hom (L j') (L k)) (f : C.Hom (L i) (L j)) :
    endMul C (endEmbed C L j' k g) (endEmbed C L i j f) = endZero C L := by
  funext p q
  dsimp [endMul, endZero]
  rw [finSum_congr C.zero C.add (g := fun _ => C.zero)]
  · exact finSum_zero C.zero C.add (C.zero_add C.zero)
  · intro r
    rcases Decidable.em (j' = r) with rfl | hjr
    · rw [endEmbed_diff C L i j p j' f (Or.inr hjj'), dgc_comp_zero]
    · rw [endEmbed_diff C L j' k r q g (Or.inl hjr), dgc_zero_comp]

private def endIdems {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) :
    OrthDGIdempotents (EndDGA C L) n where
  e := endIdem C L
  inDeg i p q := by
    dsimp [endIdem, endEmbed]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (i = q) with rfl | hq
      · rw [dif_pos rfl, dif_pos rfl]; exact C.inDeg_id (L i)
      · rw [dif_pos rfl, dif_neg hq]; exact C.inDeg_zero 0
    · rw [dif_neg hp]; exact C.inDeg_zero 0
  d_e i := by
    funext p q
    dsimp [EndDGA, endD, endIdem, endEmbed, endZero]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (i = q) with rfl | hq
      · rw [dif_pos rfl, dif_pos rfl]; exact C.d_id (L i)
      · rw [dif_pos rfl, dif_neg hq]; exact dgc_d_zero C
    · rw [dif_neg hp]; exact dgc_d_zero C
  idem i := by
    change endMul C (endEmbed C L i i (C.id (L i))) (endEmbed C L i i (C.id (L i))) =
           endEmbed C L i i (C.id (L i))
    rw [endEmbed_mul, C.id_comp]
  orth i j hne :=
    endEmbed_mul_diff C L j j i i (fun h => hne h.symm) (C.id (L i)) (C.id (L j))
  sum_one := by
    funext p q
    have hval : (finSum (endZero C L) (endAdd C) (endIdem C L)) p q =
        finSum C.zero C.add (fun r => endIdem C L r p q) :=
      finSum_map (endZero C L) (endAdd C) C.zero C.add (fun M => M p q) rfl (fun _ _ => rfl) _
    change (finSum (endZero C L) (endAdd C) (endIdem C L)) p q = (EndDGA C L).one p q
    rw [hval]
    dsimp [EndDGA, endOne]
    rcases Decidable.em (p = q) with rfl | hpq
    · rw [dif_pos rfl]
      rw [finSum_single C.zero C.add C.zero_add (dgc_add_zero C) p]
      · exact endEmbed_same C L p p (C.id (L p))
      · intro r hne
        exact endEmbed_diff C L r r p p (C.id (L r)) (Or.inl hne)
    · rw [dif_neg hpq]
      rw [finSum_congr C.zero C.add (g := fun _ => C.zero)]
      · exact finSum_zero C.zero C.add (C.zero_add C.zero)
      · intro r
        rcases Decidable.em (r = p) with rfl | hrp
        · exact endEmbed_diff C L r r r q (C.id (L r)) (Or.inr hpq)
        · exact endEmbed_diff C L r r p q (C.id (L r)) (Or.inl hrp)

private def endDGA_isEnd {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) :
    IsEndDGA C L (EndDGA C L) where
  idems := endIdems C L
  entry i j M := M i j
  embed := endEmbed C L
  entry_embed_same := endEmbed_same C L
  entry_embed_diff i j p q f h := endEmbed_diff C L i j p q f h
  ext _ _ h := funext fun i => funext fun j => h i j
  entry_zero _ _ := rfl
  entry_add _ _ _ _ := rfl
  entry_smul _ _ _ _ := rfl
  entry_d _ _ _ := rfl
  entry_parity _ _ _ := rfl
  inDeg_iff _ _ := Iff.rfl
  entry_idems_same i := endEmbed_same C L i i (C.id (L i))
  entry_idems_diff i p q h :=
    endEmbed_diff C L i i p q (C.id (L i)) (h.imp Ne.symm Ne.symm)
  embed_comp := endEmbed_mul C L
  embed_id _ := rfl

private def endQuiverRep {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) :
    DGQuiverRep (sectionDGQuiver C L) (EndDGA C L) (endIdems C L) where
  mapArr {i j} f := endEmbed C L i j f
  map_zero {i j} := by
    funext p q
    dsimp [endEmbed, EndDGA, endZero, sectionDGQuiver]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (j = q) with rfl | hq
      · rw [dif_pos rfl, dif_pos rfl]
      · rw [dif_pos rfl, dif_neg hq]
    · rw [dif_neg hp]
  map_add {i j} f g := by
    change C.Hom (L i) (L j) at f g
    funext p q
    dsimp [endEmbed, EndDGA, endAdd, sectionDGQuiver]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (j = q) with rfl | hq
      · simp only [↓reduceDIte]
      · simp only [↓reduceDIte, hq, C.zero_add]
    · simp only [↓reduceDIte, hp, C.zero_add]
  map_smul {i j} r f := by
    change C.Hom (L i) (L j) at f
    funext p q
    dsimp [endEmbed, EndDGA, endSmul, sectionDGQuiver]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (j = q) with rfl | hq
      · simp only [↓reduceDIte]
      · simp only [↓reduceDIte, hq]
        exact (dgc_add_self_zero C (by rw [← C.smul_add, C.zero_add])).symm
    · simp only [↓reduceDIte, hp]
      exact (dgc_add_self_zero C (by rw [← C.smul_add, C.zero_add])).symm
  map_inDeg {i j k f} hf p q := by
    dsimp [endEmbed]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (j = q) with rfl | hq
      · rw [dif_pos rfl, dif_pos rfl]; exact hf
      · rw [dif_pos rfl, dif_neg hq]; exact C.inDeg_zero k
    · rw [dif_neg hp]; exact C.inDeg_zero k
  map_parity {i j} f := by
    change C.Hom (L i) (L j) at f
    funext p q
    dsimp [endEmbed, EndDGA, endParity, sectionDGQuiver]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (j = q) with rfl | hq
      · simp only [↓reduceDIte]
      · simp only [↓reduceDIte, hq]; exact (dgc_parity_zero C).symm
    · simp only [↓reduceDIte, hp]; exact (dgc_parity_zero C).symm
  map_d {i j} f := by
    change C.Hom (L i) (L j) at f
    funext p q
    dsimp [endEmbed, EndDGA, endD, sectionDGQuiver]
    rcases Decidable.em (i = p) with rfl | hp
    · rcases Decidable.em (j = q) with rfl | hq
      · simp only [↓reduceDIte]
      · simp only [↓reduceDIte, hq]; exact (dgc_d_zero C).symm
    · simp only [↓reduceDIte, hp]; exact (dgc_d_zero C).symm
  left_idem {i j} f := by
    change C.Hom (L i) (L j) at f
    change endMul C (endEmbed C L j j (C.id (L j))) (endEmbed C L i j f) = endEmbed C L i j f
    rw [endEmbed_mul, C.id_comp]
  right_idem {i j} f := by
    change C.Hom (L i) (L j) at f
    change endMul C (endEmbed C L i j f) (endEmbed C L i i (C.id (L i))) = endEmbed C L i j f
    rw [endEmbed_mul, C.comp_id]

/-! ### Kernel dg-ideal and quotient DGA -/

private def kerDGIdeal {R : CRing} {A B : DGA R} (f : DGAlgHom A B) : DGIdeal A where
  mem x := f.toFun x = B.zero
  zero_mem := f.map_zero
  add_mem hx hy := by rw [f.map_add, hx, hy, B.zero_add]
  neg_mem hx := by rw [f.map_neg, hx, dga_neg_zero]
  smul_mem r {_} hx := by rw [f.map_smul, hx, dga_smul_zero]
  mul_left_mem x {_} hy := by rw [f.map_mul, hy, dga_mul_zero]
  mul_right_mem y hx := by rw [f.map_mul, hx, dga_zero_mul]
  parity_mem hx := by rw [f.map_parity, hx, dga_parity_zero]
  d_mem hx := by rw [f.map_d, hx, dga_d_zero]

private def QuotRel {R : CRing} (A : DGA R) (I : DGIdeal A) (x y : A.Carrier) : Prop :=
  I.mem (A.add x (A.neg y))

private theorem quotRel_refl {R : CRing} (A : DGA R) (I : DGIdeal A) (x : A.Carrier) :
    QuotRel A I x x := by
  dsimp [QuotRel]; rw [A.add_neg]; exact I.zero_mem

private theorem quotRel_symm {R : CRing} (A : DGA R) (I : DGIdeal A) {x y : A.Carrier}
    (h : QuotRel A I x y) : QuotRel A I y x := by
  dsimp [QuotRel] at h ⊢
  have heq : A.add y (A.neg x) = A.neg (A.add x (A.neg y)) := by
    rw [dga_neg_add_distrib, dga_neg_neg, A.add_comm]
  rw [heq]
  exact I.neg_mem h

private theorem quotRel_trans {R : CRing} (A : DGA R) (I : DGIdeal A) {x y z : A.Carrier}
    (h1 : QuotRel A I x y) (h2 : QuotRel A I y z) : QuotRel A I x z := by
  dsimp [QuotRel] at h1 h2 ⊢
  have heq : A.add x (A.neg z) = A.add (A.add x (A.neg y)) (A.add y (A.neg z)) := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) y, dga_neg_add, A.zero_add]
  rw [heq]
  exact I.add_mem h1 h2

private abbrev QuotCarrier {R : CRing} (A : DGA R) (I : DGIdeal A) : Type :=
  Quot (QuotRel A I)

private abbrev qMk {R : CRing} {A : DGA R} {I : DGIdeal A} (x : A.Carrier) : QuotCarrier A I :=
  Quot.mk (QuotRel A I) x

private def qAdd {R : CRing} {A : DGA R} {I : DGIdeal A} :
    QuotCarrier A I → QuotCarrier A I → QuotCarrier A I :=
  Quot.lift₂ (fun x y => qMk (A.add x y))
    (fun x y₁ y₂ hy => Quot.sound <| by
      dsimp [QuotRel] at hy ⊢
      have heq : A.add (A.add x y₁) (A.neg (A.add x y₂)) = A.add y₁ (A.neg y₂) := by
        rw [dga_neg_add_distrib, A.add_assoc, ← A.add_assoc y₁ (A.neg x),
            A.add_comm y₁ (A.neg x), A.add_assoc (A.neg x), ← A.add_assoc x (A.neg x),
            A.add_neg, A.zero_add]
      rw [heq]; exact hy)
    (fun x₁ x₂ y hx => Quot.sound <| by
      dsimp [QuotRel] at hx ⊢
      have heq : A.add (A.add x₁ y) (A.neg (A.add x₂ y)) = A.add x₁ (A.neg x₂) := by
        rw [dga_neg_add_distrib, A.add_assoc, ← A.add_assoc y (A.neg x₂),
            A.add_comm y (A.neg x₂), A.add_assoc (A.neg x₂), A.add_neg, dga_add_zero]
      rw [heq]; exact hx)

private def qNeg {R : CRing} {A : DGA R} {I : DGIdeal A} : QuotCarrier A I → QuotCarrier A I :=
  Quot.lift (fun x => qMk (A.neg x)) fun x y h => Quot.sound <| by
    dsimp [QuotRel] at h ⊢
    have heq : A.add (A.neg x) (A.neg (A.neg y)) = A.neg (A.add x (A.neg y)) := by
      rw [dga_neg_add_distrib]
    rw [heq]; exact I.neg_mem h

private def qSmul {R : CRing} {A : DGA R} {I : DGIdeal A} (r : R.Carrier) :
    QuotCarrier A I → QuotCarrier A I :=
  Quot.lift (fun x => qMk (A.smul r x)) fun x y h => Quot.sound <| by
    dsimp [QuotRel] at h ⊢
    rw [← dga_smul_neg, ← A.smul_add]
    exact I.smul_mem r h

private def qMul {R : CRing} {A : DGA R} {I : DGIdeal A} :
    QuotCarrier A I → QuotCarrier A I → QuotCarrier A I :=
  Quot.lift₂ (fun x y => qMk (A.mul x y))
    (fun x y₁ y₂ hy => Quot.sound <| by
      dsimp [QuotRel] at hy ⊢
      rw [← dga_mul_neg, ← A.mul_add]
      exact I.mul_left_mem x hy)
    (fun x₁ x₂ y hx => Quot.sound <| by
      dsimp [QuotRel] at hx ⊢
      rw [← dga_neg_mul, ← A.add_mul]
      exact I.mul_right_mem y hx)

private def qParity {R : CRing} {A : DGA R} {I : DGIdeal A} :
    QuotCarrier A I → QuotCarrier A I :=
  Quot.lift (fun x => qMk (A.parity x)) fun x y h => Quot.sound <| by
    dsimp [QuotRel] at h ⊢
    rw [← dga_parity_neg, ← A.parity_add]
    exact I.parity_mem h

private def qD {R : CRing} {A : DGA R} {I : DGIdeal A} :
    QuotCarrier A I → QuotCarrier A I :=
  Quot.lift (fun x => qMk (A.d x)) fun x y h => Quot.sound <| by
    dsimp [QuotRel] at h ⊢
    rw [← dga_d_neg, ← A.d_add]
    exact I.d_mem h

private def QuotDGA {R : CRing} (A : DGA R) (I : DGIdeal A) : DGA R where
  Carrier := QuotCarrier A I
  zero := qMk A.zero
  one := qMk A.one
  add := qAdd
  neg := qNeg
  smul := qSmul
  mul := qMul
  add_assoc x y z := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact congrArg qMk (A.add_assoc a b c)
  add_comm x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.add_comm a b)
  zero_add x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.zero_add a)
  add_neg x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.add_neg a)
  smul_add r x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.smul_add r a b)
  add_smul r s x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.add_smul r s a)
  mul_smul r s x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.mul_smul r s a)
  one_smul x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.one_smul a)
  mul_assoc x y z := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact congrArg qMk (A.mul_assoc a b c)
  one_mul x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.one_mul a)
  mul_one x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.mul_one a)
  mul_add x y z := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact congrArg qMk (A.mul_add a b c)
  add_mul x y z := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with | _ c => exact congrArg qMk (A.add_mul a b c)
  mul_smul_right r x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.mul_smul_right r a b)
  smul_mul_left r x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.smul_mul_left r a b)
  InDeg k y := ∃ x, A.InDeg k x ∧ qMk (I := I) x = y
  inDeg_zero k := ⟨A.zero, A.inDeg_zero k, rfl⟩
  inDeg_add := by
    rintro k _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨A.add x y, A.inDeg_add hx hy, rfl⟩
  inDeg_neg := by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨A.neg x, A.inDeg_neg hx, rfl⟩
  inDeg_smul := by
    rintro k r _ ⟨x, hx, rfl⟩
    exact ⟨A.smul r x, A.inDeg_smul r hx, rfl⟩
  inDeg_one := ⟨A.one, A.inDeg_one, rfl⟩
  inDeg_mul := by
    rintro k l _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨A.mul x y, A.inDeg_mul hx hy, rfl⟩
  parity := qParity
  parity_add x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.parity_add a b)
  parity_smul r x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.parity_smul r a)
  parity_parity x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.parity_parity a)
  parity_one := congrArg qMk A.parity_one
  parity_mul x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.parity_mul a b)
  parity_inDeg := by
    rintro k _ ⟨x, hx, rfl⟩
    exact congrArg qMk (A.parity_inDeg hx)
  d := qD
  d_add x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.d_add a b)
  d_smul r x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.d_smul r a)
  d_d x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.d_d a)
  d_one := congrArg qMk A.d_one
  d_inDeg := by
    rintro k _ ⟨x, hx, rfl⟩
    exact ⟨A.d x, A.d_inDeg hx, rfl⟩
  d_parity x := by induction x using Quot.ind with | _ a => exact congrArg qMk (A.d_parity a)
  d_mul x y := by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact congrArg qMk (A.d_mul a b)

private def quotProj {R : CRing} (A : DGA R) (I : DGIdeal A) : DGAlgHom A (QuotDGA A I) where
  toFun := qMk
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_neg _ := rfl
  map_smul _ _ := rfl
  map_mul _ _ := rfl
  map_inDeg hx := ⟨_, hx, rfl⟩
  map_parity _ := rfl
  map_d _ := rfl

private theorem quotRel_of_qMk_eq {R : CRing} (A : DGA R) (I : DGIdeal A)
    {x y : A.Carrier} (h : qMk (I := I) x = qMk (I := I) y) : QuotRel A I x y := by
  let P : QuotCarrier A I → Prop :=
    Quot.lift (fun z => QuotRel A I x z) fun z₁ z₂ hz =>
      propext ⟨fun h1 => quotRel_trans A I h1 hz,
               fun h2 => quotRel_trans A I h2 (quotRel_symm A I hz)⟩
  have hx : P (qMk x) := quotRel_refl A I x
  rw [h] at hx
  exact hx

private def quotDGA_isQuot {R : CRing} (A : DGA R) (I : DGIdeal A) :
    IsQuotDGA A I (QuotDGA A I) where
  proj := quotProj A I
  proj_surj y := by induction y using Quot.ind with | _ x => exact ⟨x, rfl⟩
  proj_ker x := by
    constructor
    · intro h
      have hr := quotRel_of_qMk_eq A I h
      dsimp [QuotRel] at hr
      rw [dga_neg_zero, dga_add_zero] at hr
      exact hr
    · intro hx
      apply Quot.sound
      dsimp [QuotRel]
      rw [dga_neg_zero, dga_add_zero]
      exact hx
  proj_inDeg hy := hy

private def h0AlgIso_of_dgAlgIso {R : CRing} {A B : DGA R} (iso : DGAlgIso A B) :
    H0AlgIso A B where
  fwd x := ⟨iso.fwd.toFun x.1, iso.fwd.map_inDeg x.2.1, by rw [← iso.fwd.map_d, x.2.2, iso.fwd.map_zero]⟩
  bwd y := ⟨iso.bwd.toFun y.1, iso.bwd.map_inDeg y.2.1, by rw [← iso.bwd.map_d, y.2.2, iso.bwd.map_zero]⟩
  fwd_resp x₁ x₂ h := by
    rcases h with ⟨hdeg, u, hu, hdu⟩
    refine ⟨iso.fwd.map_inDeg hdeg |> fun hd => by rw [iso.fwd.map_add, iso.fwd.map_neg] at hd; exact hd,
            iso.fwd.toFun u, iso.fwd.map_inDeg hu, ?_⟩
    rw [← iso.fwd.map_d, hdu, iso.fwd.map_add, iso.fwd.map_neg]
  bwd_resp y₁ y₂ h := by
    rcases h with ⟨hdeg, u, hu, hdu⟩
    refine ⟨iso.bwd.map_inDeg hdeg |> fun hd => by rw [iso.bwd.map_add, iso.bwd.map_neg] at hd; exact hd,
            iso.bwd.toFun u, iso.bwd.map_inDeg hu, ?_⟩
    rw [← iso.bwd.map_d, hdu, iso.bwd.map_add, iso.bwd.map_neg]
  bwd_fwd x := by
    refine ⟨A.inDeg_add (iso.bwd.map_inDeg (iso.fwd.map_inDeg x.2.1)) (A.inDeg_neg x.2.1),
            A.zero, A.inDeg_zero _, ?_⟩
    dsimp only
    rw [dga_d_zero, iso.bwd_fwd, A.add_neg]
  fwd_bwd y := by
    refine ⟨B.inDeg_add (iso.fwd.map_inDeg (iso.bwd.map_inDeg y.2.1)) (B.inDeg_neg y.2.1),
            B.zero, B.inDeg_zero _, ?_⟩
    dsimp only
    rw [dga_d_zero, iso.fwd_bwd, B.add_neg]
  map_one := by
    refine ⟨B.inDeg_add (iso.fwd.map_inDeg A.inDeg_one) (B.inDeg_neg B.inDeg_one),
            B.zero, B.inDeg_zero _, ?_⟩
    dsimp only
    rw [dga_d_zero, iso.fwd.map_one, B.add_neg]
  map_add x₁ x₂ := by
    refine ⟨B.inDeg_add (iso.fwd.map_inDeg (A.inDeg_add x₁.2.1 x₂.2.1))
              (B.inDeg_neg (B.inDeg_add (iso.fwd.map_inDeg x₁.2.1) (iso.fwd.map_inDeg x₂.2.1))),
            B.zero, B.inDeg_zero _, ?_⟩
    dsimp only
    rw [dga_d_zero, iso.fwd.map_add, B.add_neg]
  map_smul r x := by
    refine ⟨B.inDeg_add (iso.fwd.map_inDeg (A.inDeg_smul r x.2.1))
              (B.inDeg_neg (B.inDeg_smul r (iso.fwd.map_inDeg x.2.1))),
            B.zero, B.inDeg_zero _, ?_⟩
    dsimp only
    rw [dga_d_zero, iso.fwd.map_smul, B.add_neg]
  map_mul x₁ x₂ := by
    refine ⟨B.inDeg_add (iso.fwd.map_inDeg (A.inDeg_mul x₁.2.1 x₂.2.1))
              (B.inDeg_neg (B.inDeg_mul (iso.fwd.map_inDeg x₁.2.1) (iso.fwd.map_inDeg x₂.2.1))),
            B.zero, B.inDeg_zero _, ?_⟩
    dsimp only
    rw [dga_d_zero, iso.fwd.map_mul, B.add_neg]

private theorem clause2_bound_dg_quiver_presentation
    (R : CRing) (C : DGCategory R) (n : Nat) (L : Fin n → C.Obj) :
    ∃ (Λ : DGA R) (hΛ : IsEndDGA C L Λ)
      (P : DGA R) (hP : IsFreePathDGA (sectionDGQuiver C L) P)
      (I : DGIdeal P) (QAlg : DGA R) (hQ : IsQuotDGA P I QAlg)
      (iso : DGAlgIso QAlg Λ),
      (∀ i j k (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j)),
        I.mem (P.add (P.mul (hP.incl.mapArr g) (hP.incl.mapArr f))
          (P.neg (hP.incl.mapArr (C.comp g f))))) ∧
      (∀ i, I.mem (P.add (hP.incl.mapArr (C.id (L i))) (P.neg (hP.idems.e i)))) ∧
      (∀ i, iso.fwd.toFun (hQ.proj.toFun (hP.idems.e i)) = hΛ.idems.e i) ∧
      Nonempty (H0AlgIso QAlg Λ) := by
  let Q := sectionDGQuiver C L
  let Λ := EndDGA C L
  let hΛ := endDGA_isEnd C L
  let P := PathDGA R Q
  let hP := pathDGA_isFree R Q
  let Φ : DGAlgHom P Λ := hP.extend Λ hΛ.idems (endQuiverRep C L)
  let I : DGIdeal P := kerDGIdeal Φ
  let QAlg := QuotDGA P I
  let hQ := quotDGA_isQuot P I
  let liftMat : Λ.Carrier → P.Carrier := fun M =>
    finSum P.zero P.add fun i => finSum P.zero P.add fun j => hP.incl.mapArr (M i j)
  have hΦ_lift : ∀ M : Λ.Carrier, Φ.toFun (liftMat M) = M := by
    intro M
    funext p q
    dsimp [liftMat]
    rw [finSum_map P.zero P.add Λ.zero Λ.add Φ.toFun Φ.map_zero Φ.map_add]
    have hval1 : (finSum Λ.zero Λ.add fun i =>
        Φ.toFun (finSum P.zero P.add fun j => hP.incl.mapArr (M i j))) p q =
        finSum C.zero C.add fun i =>
        (Φ.toFun (finSum P.zero P.add fun j => hP.incl.mapArr (M i j))) p q :=
      finSum_map Λ.zero Λ.add C.zero C.add (fun N => N p q) rfl (fun _ _ => rfl) _
    rw [hval1]
    have hinner : ∀ i,
        (Φ.toFun (finSum P.zero P.add fun j => hP.incl.mapArr (M i j))) p q =
        finSum C.zero C.add fun j => endEmbed C L i j (M i j) p q := by
      intro i
      rw [finSum_map P.zero P.add Λ.zero Λ.add Φ.toFun Φ.map_zero Φ.map_add]
      exact finSum_map Λ.zero Λ.add C.zero C.add (fun N => N p q) rfl (fun _ _ => rfl) _
    rw [finSum_congr C.zero C.add hinner]
    rw [finSum_single C.zero C.add C.zero_add (dgc_add_zero C) p]
    · rw [finSum_single C.zero C.add C.zero_add (dgc_add_zero C) q]
      · exact endEmbed_same C L p q (M p q)
      · intro j hne
        exact endEmbed_diff C L p j p q (M p j) (Or.inr hne)
    · intro i hne
      rw [finSum_congr C.zero C.add (g := fun _ => C.zero)]
      · exact finSum_zero C.zero C.add (C.zero_add C.zero)
      · intro j
        exact endEmbed_diff C L i j p q (M i j) (Or.inl hne)
  have hlift_inDeg : ∀ {k M}, Λ.InDeg k M → P.InDeg k (liftMat M) := fun hM =>
    finSum_inDeg P _ _ fun i => finSum_inDeg P _ _ fun j => hP.incl.map_inDeg (hM i j)
  let fwdHom : DGAlgHom QAlg Λ := {
    toFun := Quot.lift Φ.toFun fun x y h => by
      dsimp [QuotRel, I, kerDGIdeal] at h
      rw [Φ.map_add, Φ.map_neg] at h
      have h2 := congrArg (fun t => Λ.add t (Φ.toFun y)) h
      rw [Λ.add_assoc, dga_neg_add, dga_add_zero, Λ.zero_add] at h2
      exact h2
    map_zero := Φ.map_zero
    map_one := Φ.map_one
    map_add := fun x y => by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact Φ.map_add a b
    map_neg := fun x => by induction x using Quot.ind with | _ a => exact Φ.map_neg a
    map_smul := fun r x => by induction x using Quot.ind with | _ a => exact Φ.map_smul r a
    map_mul := fun x y => by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact Φ.map_mul a b
    map_inDeg := by
      rintro k _ ⟨x, hx, rfl⟩
      exact Φ.map_inDeg hx
    map_parity := fun x => by induction x using Quot.ind with | _ a => exact Φ.map_parity a
    map_d := fun x => by induction x using Quot.ind with | _ a => exact Φ.map_d a
  }
  have hq_eq_of_Φ : ∀ {x y : P.Carrier}, Φ.toFun x = Φ.toFun y →
      qMk (I := I) x = qMk (I := I) y := by
    intro x y h
    apply Quot.sound
    dsimp [QuotRel, I, kerDGIdeal]
    rw [Φ.map_add, Φ.map_neg, h, Λ.add_neg]
  let bwdHom : DGAlgHom Λ QAlg := {
    toFun := fun M => qMk (I := I) (liftMat M)
    map_zero := hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_zero])
    map_one := hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_one])
    map_add := fun M N => hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_add, hΦ_lift, hΦ_lift])
    map_neg := fun M => hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_neg, hΦ_lift])
    map_smul := fun r M => hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_smul, hΦ_lift])
    map_mul := fun M N => hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_mul, hΦ_lift, hΦ_lift])
    map_inDeg := fun hM => ⟨liftMat _, hlift_inDeg hM, rfl⟩
    map_parity := fun M => hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_parity, hΦ_lift])
    map_d := fun M => hq_eq_of_Φ (by rw [hΦ_lift, Φ.map_d, hΦ_lift])
  }
  let iso : DGAlgIso QAlg Λ := {
    fwd := fwdHom
    bwd := bwdHom
    bwd_fwd := fun y => by induction y using Quot.ind with | _ x => exact hq_eq_of_Φ (hΦ_lift (Φ.toFun x))
    fwd_bwd := fun M => hΦ_lift M
  }
  refine ⟨Λ, hΛ, P, hP, I, QAlg, hQ, iso, ?_, ?_, ?_, ⟨h0AlgIso_of_dgAlgIso iso⟩⟩
  · intro i j k g f
    dsimp [I, kerDGIdeal]
    have hg : Φ.toFun (hP.incl.mapArr (g : Q.Arr j k)) = endEmbed C L j k g :=
      hP.extend_arr Λ hΛ.idems (endQuiverRep C L) (g : Q.Arr j k)
    have hf : Φ.toFun (hP.incl.mapArr (f : Q.Arr i j)) = endEmbed C L i j f :=
      hP.extend_arr Λ hΛ.idems (endQuiverRep C L) (f : Q.Arr i j)
    have hgf : Φ.toFun (hP.incl.mapArr (C.comp g f : Q.Arr i k)) = endEmbed C L i k (C.comp g f) :=
      hP.extend_arr Λ hΛ.idems (endQuiverRep C L) (C.comp g f : Q.Arr i k)
    rw [Φ.map_add, Φ.map_mul, Φ.map_neg, hg, hf, hgf]
    change Λ.add (endMul C (endEmbed C L j k g) (endEmbed C L i j f))
                 (Λ.neg (endEmbed C L i k (C.comp g f))) = Λ.zero
    rw [endEmbed_mul]; exact Λ.add_neg _
  · intro i
    dsimp [I, kerDGIdeal]
    have hid : Φ.toFun (hP.incl.mapArr (C.id (L i) : Q.Arr i i)) = endEmbed C L i i (C.id (L i)) :=
      hP.extend_arr Λ hΛ.idems (endQuiverRep C L) (C.id (L i) : Q.Arr i i)
    have he : Φ.toFun (hP.idems.e i) = endEmbed C L i i (C.id (L i)) :=
      hP.extend_idem Λ hΛ.idems (endQuiverRep C L) i
    rw [Φ.map_add, Φ.map_neg, hid, he]
    exact Λ.add_neg _
  · intro i
    exact hP.extend_idem Λ hΛ.idems (endQuiverRep C L) i

/-! ## Section 4: Concrete `F₂` Witnesses for Clauses 3 & 4 -/

private def F2Ring : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private theorem f2_signPow (k : Int) : signPow F2Ring k = true := by
  dsimp [signPow, F2Ring]
  cases intParity k <;> rfl

private def fin2ToBool (i : Fin 2) : Bool := Nat.beq i.1 1

/-- `C₁`: 2-object dg-category over `F₂` with `Obj = Bool`, `Hom b b = F₂` in degree `0`,
    off-diagonal `Hom = PUnit`, and `d = 0`. -/
private def diagHom : Bool → Bool → Type
  | false, false => Bool
  | true, true => Bool
  | _, _ => PUnit

private def diagF2Cat : DGCategory F2Ring where
  Obj := Bool
  Hom := diagHom
  zero {i j} := match i, j with | false, false => false | true, true => false | false, true => PUnit.unit | true, false => PUnit.unit
  add {i j} f g := match i, j, f, g with
    | false, false, a, b => xor a b
    | true, true, a, b => xor a b
    | false, true, _, _ => PUnit.unit
    | true, false, _, _ => PUnit.unit
  neg f := f
  smul {i j} r f := match i, j, f with
    | false, false, a => and r a
    | true, true, a => and r a
    | false, true, _ => PUnit.unit
    | true, false, _ => PUnit.unit
  add_assoc {i j} f g h := by cases i <;> cases j <;> (try cases f <;> cases g <;> cases h) <;> rfl
  add_comm {i j} f g := by cases i <;> cases j <;> (try cases f <;> cases g) <;> rfl
  zero_add {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  add_neg {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  smul_add {i j} r f g := by cases i <;> cases j <;> (try cases r <;> cases f <;> cases g) <;> rfl
  add_smul {i j} r s f := by cases i <;> cases j <;> (try cases r <;> cases s <;> cases f) <;> rfl
  mul_smul {i j} r s f := by cases i <;> cases j <;> (try cases r <;> cases s <;> cases f) <;> rfl
  one_smul {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  id i := match i with | false => true | true => true
  comp {i j k} g f := match i, j, k, g, f with
    | false, false, false, a, b => and a b
    | true, true, true, a, b => and a b
    | false, true, false, _, _ => false
    | true, false, true, _, _ => false
    | false, _, true, _, _ => PUnit.unit
    | true, _, false, _, _ => PUnit.unit
  comp_assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      (try cases h) <;> (try cases g) <;> (try cases f) <;> rfl
  id_comp {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  comp_id {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  comp_add {i j k} g f₁ f₂ := by
    cases i <;> cases j <;> cases k <;>
      (try cases g) <;> (try cases f₁) <;> (try cases f₂) <;> rfl
  add_comp {i j k} g₁ g₂ f := by
    cases i <;> cases j <;> cases k <;>
      (try cases g₁) <;> (try cases g₂) <;> (try cases f) <;> rfl
  comp_smul {i j k} r g f := by
    cases i <;> cases j <;> cases k <;>
      (try cases r) <;> (try cases g) <;> (try cases f) <;> rfl
  smul_comp {i j k} r g f := by
    cases i <;> cases j <;> cases k <;>
      (try cases r) <;> (try cases g) <;> (try cases f) <;> rfl
  InDeg {i j} k f := match i, j, f with
    | false, false, a => k = 0 ∨ a = false
    | true, true, a => k = 0 ∨ a = false
    | false, true, _ => True
    | true, false, _ => True
  inDeg_zero {i j} _ := by cases i <;> cases j <;> first | exact Or.inr rfl | trivial
  inDeg_add {i j _ f g} hf hg := by
    cases i <;> cases j
    · cases f <;> cases g <;> simp_all
    · trivial
    · trivial
    · cases f <;> cases g <;> simp_all
  inDeg_neg hf := hf
  inDeg_smul {i j _} r {f} hf := by
    cases i <;> cases j
    · cases r <;> cases f <;> simp_all
    · trivial
    · trivial
    · cases r <;> cases f <;> simp_all
  inDeg_id i := by cases i <;> exact Or.inl rfl
  inDeg_comp {i j k _ _ g f} hg hf := by
    cases i <;> cases j <;> cases k
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
    · trivial
    · exact Or.inr rfl
    · trivial
    · trivial
    · exact Or.inr rfl
    · trivial
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
  parity f := f
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_parity _ := rfl
  parity_id _ := rfl
  parity_comp _ _ := rfl
  parity_inDeg {i j _ f} _ := by
    rw [f2_signPow]; cases i <;> cases j <;> (try cases f) <;> rfl
  d {i j} _ := match i, j with | false, false => false | true, true => false | false, true => PUnit.unit | true, false => PUnit.unit
  d_add {i j} _ _ := by cases i <;> cases j <;> rfl
  d_smul {i j} r _ := by cases i <;> cases j <;> (try cases r) <;> rfl
  d_d {i j} _ := by cases i <;> cases j <;> rfl
  d_id i := by cases i <;> rfl
  d_inDeg {i j _ _} _ := by cases i <;> cases j <;> first | exact Or.inr rfl | trivial
  d_parity _ := rfl
  d_comp {i j k} g f := by
    cases i <;> cases j <;> cases k <;> (try cases g) <;> (try cases f) <;> rfl

/-- `C₂`: 2-object dg-category over `F₂` with `Obj = Bool`, `Hom b b = F₂` in degree `0`,
    `Hom false true = F₂` in degree `1`, `Hom true false = PUnit`, and `d = 0`. -/
private def deg1Hom : Bool → Bool → Type
  | true, false => PUnit
  | _, _ => Bool

private def deg1ArrowF2Cat : DGCategory F2Ring where
  Obj := Bool
  Hom := deg1Hom
  zero {i j} := match i, j with | true, false => PUnit.unit | false, false => false | false, true => false | true, true => false
  add {i j} f g := match i, j, f, g with
    | true, false, _, _ => PUnit.unit
    | false, false, a, b => xor a b
    | false, true, a, b => xor a b
    | true, true, a, b => xor a b
  neg f := f
  smul {i j} r f := match i, j, f with
    | true, false, _ => PUnit.unit
    | false, false, a => and r a
    | false, true, a => and r a
    | true, true, a => and r a
  add_assoc {i j} f g h := by cases i <;> cases j <;> (try cases f <;> cases g <;> cases h) <;> rfl
  add_comm {i j} f g := by cases i <;> cases j <;> (try cases f <;> cases g) <;> rfl
  zero_add {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  add_neg {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  smul_add {i j} r f g := by cases i <;> cases j <;> (try cases r <;> cases f <;> cases g) <;> rfl
  add_smul {i j} r s f := by cases i <;> cases j <;> (try cases r <;> cases s <;> cases f) <;> rfl
  mul_smul {i j} r s f := by cases i <;> cases j <;> (try cases r <;> cases s <;> cases f) <;> rfl
  one_smul {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  id i := match i with | false => true | true => true
  comp {i j k} g f := match i, j, k, g, f with
    | false, false, false, a, b => and a b
    | false, false, true, a, b => and a b
    | false, true, true, a, b => and a b
    | true, true, true, a, b => and a b
    | false, true, false, _, _ => false
    | true, false, true, _, _ => false
    | true, _, false, _, _ => PUnit.unit
  comp_assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      (try cases h) <;> (try cases g) <;> (try cases f) <;> rfl
  id_comp {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  comp_id {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  comp_add {i j k} g f₁ f₂ := by
    cases i <;> cases j <;> cases k <;>
      (try cases g) <;> (try cases f₁) <;> (try cases f₂) <;> rfl
  add_comp {i j k} g₁ g₂ f := by
    cases i <;> cases j <;> cases k <;>
      (try cases g₁) <;> (try cases g₂) <;> (try cases f) <;> rfl
  comp_smul {i j k} r g f := by
    cases i <;> cases j <;> cases k <;>
      (try cases r) <;> (try cases g) <;> (try cases f) <;> rfl
  smul_comp {i j k} r g f := by
    cases i <;> cases j <;> cases k <;>
      (try cases r) <;> (try cases g) <;> (try cases f) <;> rfl
  InDeg {i j} k f := match i, j, f with
    | false, false, a => k = 0 ∨ a = false
    | true, true, a => k = 0 ∨ a = false
    | false, true, a => k = 1 ∨ a = false
    | true, false, _ => True
  inDeg_zero {i j} _ := by cases i <;> cases j <;> first | exact Or.inr rfl | trivial
  inDeg_add {i j _ f g} hf hg := by
    cases i <;> cases j
    · cases f <;> cases g <;> simp_all
    · cases f <;> cases g <;> simp_all
    · trivial
    · cases f <;> cases g <;> simp_all
  inDeg_neg hf := hf
  inDeg_smul {i j _} r {f} hf := by
    cases i <;> cases j
    · cases r <;> cases f <;> simp_all
    · cases r <;> cases f <;> simp_all
    · trivial
    · cases r <;> cases f <;> simp_all
  inDeg_id i := by cases i <;> exact Or.inl rfl
  inDeg_comp {i j k _ _ g f} hg hf := by
    cases i <;> cases j <;> cases k
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
    · exact Or.inr rfl
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
    · trivial
    · exact Or.inr rfl
    · trivial
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
  parity f := f
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_parity _ := rfl
  parity_id _ := rfl
  parity_comp _ _ := rfl
  parity_inDeg {i j _ f} _ := by
    rw [f2_signPow]; cases i <;> cases j <;> (try cases f) <;> rfl
  d {i j} _ := match i, j with | true, false => PUnit.unit | false, false => false | false, true => false | true, true => false
  d_add {i j} _ _ := by cases i <;> cases j <;> rfl
  d_smul {i j} r _ := by cases i <;> cases j <;> (try cases r) <;> rfl
  d_d {i j} _ := by cases i <;> cases j <;> rfl
  d_id i := by cases i <;> rfl
  d_inDeg {i j _ _} _ := by cases i <;> cases j <;> first | exact Or.inr rfl | trivial
  d_parity _ := rfl
  d_comp {i j k} g f := by
    cases i <;> cases j <;> cases k <;> (try cases g) <;> (try cases f) <;> rfl

private theorem fin2_elim {P : Fin 2 → Prop} (h0 : P ⟨0, Nat.zero_lt_succ 1⟩)
    (h1 : P ⟨1, Nat.lt_succ_self 1⟩) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem clause3_negative_witness :
    ∃ (R : CRing) (C₁ C₂ : DGCategory R) (L₁ : Fin 2 → C₁.Obj) (L₂ : Fin 2 → C₂.Obj)
      (Λ₁ Λ₂ : DGA R),
      Nonempty (IsEndDGA C₁ L₁ Λ₁) ∧
      Nonempty (IsEndDGA C₂ L₂ Λ₂) ∧
      Nonempty (H0AlgIso Λ₁ Λ₂) ∧
      (∀ f : DGAlgHom Λ₁ Λ₂, ¬ IsQuasiIso f) ∧
      (∀ g : DGAlgHom Λ₂ Λ₁, ¬ IsQuasiIso g) := by
  let Λ₁ := EndDGA diagF2Cat fin2ToBool
  let Λ₂ := EndDGA deg1ArrowF2Cat fin2ToBool
  let i0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let i1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  let E01 : Λ₂.Carrier := endEmbed deg1ArrowF2Cat fin2ToBool i0 i1 true
  have hE01_deg : Λ₂.InDeg 1 E01 := by
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · exact Or.inr rfl
    · exact Or.inl rfl
    · trivial
    · exact Or.inr rfl
  have hE01_coc : IsCocycle Λ₂ 1 E01 := ⟨hE01_deg, by
    funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl⟩
  have hE01_not_cob : ¬ IsCoboundary Λ₂ 1 E01 := by
    rintro ⟨_, y, _, hdy⟩
    have h01eq := congrFun (congrFun hdy i0) i1
    cases h01eq
  have hΛ1_deg1_zero : ∀ x : Λ₁.Carrier, Λ₁.InDeg 1 x → x = Λ₁.zero := by
    intro x hx
    funext p q
    revert p q
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · rcases hx i0 i0 with h | h
      · exact absurd h (by decide)
      · exact h
    · rfl
    · rfl
    · rcases hx i1 i1 with h | h
      · exact absurd h (by decide)
      · exact h
  let toΛ₂ : Λ₁.Carrier → Λ₂.Carrier := fun M p q =>
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => M i0 i0
    | ⟨1, _⟩, ⟨1, _⟩ => M i1 i1
    | ⟨0, _⟩, ⟨1, _⟩ => false
    | ⟨1, _⟩, ⟨0, _⟩ => PUnit.unit
  let toΛ₁ : Λ₂.Carrier → Λ₁.Carrier := fun M p q =>
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => M i0 i0
    | ⟨1, _⟩, ⟨1, _⟩ => M i1 i1
    | ⟨0, _⟩, ⟨1, _⟩ => PUnit.unit
    | ⟨1, _⟩, ⟨0, _⟩ => PUnit.unit
  have hto₂_deg0 : ∀ M, Λ₁.InDeg 0 M → Λ₂.InDeg 0 (toΛ₂ M) := by
    intro M _
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · exact Or.inl rfl
    · exact Or.inr rfl
    · trivial
    · exact Or.inl rfl
  have hto₁_deg0 : ∀ M, Λ₂.InDeg 0 M → Λ₁.InDeg 0 (toΛ₁ M) := by
    intro M _
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · exact Or.inl rfl
    · trivial
    · trivial
    · exact Or.inl rfl
  have h12 : ∀ M, toΛ₁ (toΛ₂ M) = M := by
    intro M; funext p q; revert p q
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
  have h21 : ∀ M, Λ₂.InDeg 0 M → toΛ₂ (toΛ₁ M) = M := by
    intro M hM; funext p q; revert p q
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · rfl
    · rcases hM i0 i1 with h | h
      · exact absurd h (by decide)
      · exact h.symm
    · rfl
    · rfl
  have hcob₁ : ∀ M, IsCoboundary Λ₁ 0 M ↔ M = Λ₁.zero := by
    intro M; constructor
    · rintro ⟨_, y, _, hdy⟩
      rw [← hdy]; funext p q; revert p q
      refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
    · rintro rfl; exact ⟨Λ₁.inDeg_zero 0, Λ₁.zero, Λ₁.inDeg_zero _, by
        funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl⟩
  have hcob₂ : ∀ M, IsCoboundary Λ₂ 0 M ↔ M = Λ₂.zero := by
    intro M; constructor
    · rintro ⟨_, y, _, hdy⟩
      rw [← hdy]; funext p q; revert p q
      refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
    · rintro rfl; exact ⟨Λ₂.inDeg_zero 0, Λ₂.zero, Λ₂.inDeg_zero _, by
        funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl⟩
  have hto₂_zero : toΛ₂ Λ₁.zero = Λ₂.zero := by
    funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
  have hto₂_add : ∀ M N, toΛ₂ (Λ₁.add M N) = Λ₂.add (toΛ₂ M) (toΛ₂ N) := by
    intro M N; funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
  have hto₂_one : toΛ₂ Λ₁.one = Λ₂.one := by
    funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
  have hto₂_smul : ∀ r M, toΛ₂ (Λ₁.smul r M) = Λ₂.smul r (toΛ₂ M) := by
    intro r M; funext p q; revert p q
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · rfl
    · cases r <;> rfl
    · rfl
    · rfl
  have hto₂_mul : ∀ M N, toΛ₂ (Λ₁.mul M N) = Λ₂.mul (toΛ₂ M) (toΛ₂ N) := by
    intro M N; funext p q; revert p q
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · rfl
    · change false = xor (xor false (and false (N i0 i0))) (and (M i1 i1) false)
      cases (M i1 i1 : Bool) <;> cases (N i0 i0 : Bool) <;> rfl
    · rfl
    · rfl
  let h0iso : H0AlgIso Λ₁ Λ₂ := {
    fwd := fun x => ⟨toΛ₂ x.1, hto₂_deg0 x.1 x.2.1, by
      funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl⟩
    bwd := fun y => ⟨toΛ₁ y.1, hto₁_deg0 y.1 y.2.1, by
      funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl⟩
    fwd_resp := fun x₁ x₂ h => by
      rw [hcob₁] at h; rw [hcob₂]
      change Λ₂.add (toΛ₂ x₁.1) (toΛ₂ x₂.1) = Λ₂.zero
      have h' : Λ₁.add x₁.1 x₂.1 = Λ₁.zero := h
      rw [← hto₂_add, h', hto₂_zero]
    bwd_resp := fun y₁ y₂ h => by
      rw [hcob₂] at h; rw [hcob₁]
      have heq : y₁.1 = y₂.1 := by
        have h2 := congrArg (fun t => Λ₂.add t y₂.1) h
        rw [Λ₂.add_assoc, Λ₂.add_comm (Λ₂.neg y₂.1) y₂.1, Λ₂.add_neg,
            dga_add_zero, Λ₂.zero_add] at h2
        exact h2
      dsimp only
      rw [heq]; exact Λ₁.add_neg _
    bwd_fwd := fun x => by
      rw [hcob₁]; dsimp only; rw [h12]; exact Λ₁.add_neg _
    fwd_bwd := fun y => by
      rw [hcob₂]; dsimp only; rw [h21 y.1 y.2.1]; exact Λ₂.add_neg _
    map_one := by
      rw [hcob₂]; dsimp only; rw [hto₂_one]; exact Λ₂.add_neg _
    map_add := fun x₁ x₂ => by
      rw [hcob₂]; dsimp only; rw [hto₂_add]; exact Λ₂.add_neg _
    map_smul := fun r x => by
      rw [hcob₂]; dsimp only; rw [hto₂_smul]; exact Λ₂.add_neg _
    map_mul := fun x₁ x₂ => by
      rw [hcob₂]; dsimp only; rw [hto₂_mul]; exact Λ₂.add_neg _
  }
  refine ⟨F2Ring, diagF2Cat, deg1ArrowF2Cat, fin2ToBool, fin2ToBool, Λ₁, Λ₂,
          ⟨endDGA_isEnd diagF2Cat fin2ToBool⟩, ⟨endDGA_isEnd deg1ArrowF2Cat fin2ToBool⟩,
          ⟨h0iso⟩, ?_, ?_⟩
  · intro f hqi
    rcases (hqi 1).1 E01 hE01_coc with ⟨x, hx, hcob⟩
    have hx0 : x = Λ₁.zero := hΛ1_deg1_zero x hx.1
    rw [hx0, f.map_zero, Λ₂.zero_add] at hcob
    exact hE01_not_cob hcob
  · intro g hqi
    have hgx_deg : Λ₁.InDeg 1 (g.toFun E01) := g.map_inDeg hE01_deg
    have hgx0 : g.toFun E01 = Λ₁.zero := hΛ1_deg1_zero _ hgx_deg
    have hgx_cob : IsCoboundary Λ₁ 1 (g.toFun E01) := by
      rw [hgx0]; exact ⟨Λ₁.inDeg_zero 1, Λ₁.zero, Λ₁.inDeg_zero _, by
        funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl⟩
    exact hE01_not_cob ((hqi 1).2 E01 hE01_coc hgx_cob)

/-- 4-component `F₂`-cochain complex for `Hom(false, true)` in Clause 4. -/
private structure Hom01Pos where
  a0 : Bool
  b0 : Bool
  c1 : Bool
  d1 : Bool

private def hom01Zero : Hom01Pos := ⟨false, false, false, false⟩
private def hom01Add (x y : Hom01Pos) : Hom01Pos :=
  ⟨xor x.a0 y.a0, xor x.b0 y.b0, xor x.c1 y.c1, xor x.d1 y.d1⟩
private def hom01Smul (r : Bool) (x : Hom01Pos) : Hom01Pos :=
  ⟨and r x.a0, and r x.b0, and r x.c1, and r x.d1⟩
private def hom01D (x : Hom01Pos) : Hom01Pos :=
  ⟨false, false, x.b0, false⟩
private def hom01InDeg (k : Int) (x : Hom01Pos) : Prop :=
  (k = 0 ∧ x.c1 = false ∧ x.d1 = false) ∨
  (k = 1 ∧ x.a0 = false ∧ x.b0 = false) ∨
  (x = hom01Zero)

private def posHom : Bool → Bool → Type
  | false, false => Bool
  | true, true => Bool
  | false, true => Hom01Pos
  | true, false => PUnit

private def posF2Cat : DGCategory F2Ring where
  Obj := Bool
  Hom := posHom
  zero {i j} := match i, j with
    | false, false => false | true, true => false
    | false, true => hom01Zero | true, false => PUnit.unit
  add {i j} f g := match i, j, f, g with
    | false, false, a, b => xor a b
    | true, true, a, b => xor a b
    | false, true, a, b => hom01Add a b
    | true, false, _, _ => PUnit.unit
  neg f := f
  smul {i j} r f := match i, j, f with
    | false, false, a => and r a
    | true, true, a => and r a
    | false, true, a => hom01Smul r a
    | true, false, _ => PUnit.unit
  add_assoc {i j} f g h := by
    cases i <;> cases j
    · cases f <;> cases g <;> cases h <;> rfl
    · cases f; cases g; cases h; dsimp [hom01Add]; congr 1 <;> apply Bool.xor_assoc
    · rfl
    · cases f <;> cases g <;> cases h <;> rfl
  add_comm {i j} f g := by
    cases i <;> cases j
    · cases f <;> cases g <;> rfl
    · cases f; cases g; dsimp [hom01Add]; congr 1 <;> apply Bool.xor_comm
    · rfl
    · cases f <;> cases g <;> rfl
  zero_add {i j} f := by
    cases i <;> cases j
    · cases f <;> rfl
    · cases f; dsimp [hom01Add, hom01Zero]; congr 1 <;> apply Bool.false_xor
    · rfl
    · cases f <;> rfl
  add_neg {i j} f := by
    cases i <;> cases j
    · cases f <;> rfl
    · cases f; dsimp [hom01Add, hom01Zero]; congr 1 <;> apply Bool.xor_self
    · rfl
    · cases f <;> rfl
  smul_add {i j} r f g := by
    cases i <;> cases j
    · cases r <;> cases f <;> cases g <;> rfl
    · cases f; cases g; cases r <;> rfl
    · rfl
    · cases r <;> cases f <;> cases g <;> rfl
  add_smul {i j} r s f := by
    cases i <;> cases j
    · cases r <;> cases s <;> cases f <;> rfl
    · cases f; cases r <;> cases s <;> dsimp [F2Ring, hom01Smul, hom01Add] <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false, Bool.xor_self] <;> rfl
    · rfl
    · cases r <;> cases s <;> cases f <;> rfl
  mul_smul {i j} r s f := by
    cases i <;> cases j
    · cases r <;> cases s <;> cases f <;> rfl
    · cases f; cases r <;> cases s <;> rfl
    · rfl
    · cases r <;> cases s <;> cases f <;> rfl
  one_smul {i j} f := by
    cases i <;> cases j
    · cases f <;> rfl
    · cases f; rfl
    · rfl
    · cases f <;> rfl
  id i := match i with | false => true | true => true
  comp {i j k} g f := match i, j, k, g, f with
    | false, false, false, a, b => and a b
    | true, true, true, a, b => and a b
    | false, false, true, a, b => hom01Smul b a
    | false, true, true, a, b => hom01Smul a b
    | false, true, false, _, _ => false
    | true, false, true, _, _ => false
    | true, _, false, _, _ => PUnit.unit
  comp_assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z
    · cases h <;> cases g <;> cases f <;> rfl
    · cases h; cases g <;> cases f <;> rfl
    · rfl
    · cases g; cases h <;> cases f <;> rfl
    · cases h <;> rfl
    · rfl
    · rfl
    · cases f; cases h <;> cases g <;> rfl
    · rfl
    · rfl
    · rfl
    · cases h <;> rfl
    · rfl
    · rfl
    · rfl
    · cases h <;> cases g <;> cases f <;> rfl
  id_comp {i j} f := by
    cases i <;> cases j
    · cases f <;> rfl
    · cases f; rfl
    · rfl
    · cases f <;> rfl
  comp_id {i j} f := by
    cases i <;> cases j
    · cases f <;> rfl
    · cases f; rfl
    · rfl
    · cases f <;> rfl
  comp_add {i j k} g f₁ f₂ := by
    cases i <;> cases j <;> cases k
    · cases g <;> cases f₁ <;> cases f₂ <;> rfl
    · cases g; cases f₁ <;> cases f₂ <;> dsimp [hom01Smul, hom01Add] <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false, Bool.xor_self] <;> rfl
    · rfl
    · cases f₁; cases f₂; cases g <;> rfl
    · rfl
    · rfl
    · rfl
    · cases g <;> cases f₁ <;> cases f₂ <;> rfl
  add_comp {i j k} g₁ g₂ f := by
    cases i <;> cases j <;> cases k
    · cases g₁ <;> cases g₂ <;> cases f <;> rfl
    · cases g₁; cases g₂; cases f <;> rfl
    · rfl
    · cases f; cases g₁ <;> cases g₂ <;> dsimp [hom01Smul, hom01Add] <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false, Bool.xor_self] <;> rfl
    · rfl
    · rfl
    · rfl
    · cases g₁ <;> cases g₂ <;> cases f <;> rfl
  comp_smul {i j k} r g f := by
    cases i <;> cases j <;> cases k
    · cases r <;> cases g <;> cases f <;> rfl
    · cases g; cases r <;> cases f <;> rfl
    · cases r <;> rfl
    · cases f; cases r <;> cases g <;> rfl
    · rfl
    · cases r <;> rfl
    · rfl
    · cases r <;> cases g <;> cases f <;> rfl
  smul_comp {i j k} r g f := by
    cases i <;> cases j <;> cases k
    · cases r <;> cases g <;> cases f <;> rfl
    · cases g; cases r <;> cases f <;> rfl
    · cases r <;> rfl
    · cases f; cases r <;> cases g <;> rfl
    · rfl
    · cases r <;> rfl
    · rfl
    · cases r <;> cases g <;> cases f <;> rfl
  InDeg {i j} k f := match i, j, f with
    | false, false, a => k = 0 ∨ a = false
    | true, true, a => k = 0 ∨ a = false
    | false, true, a => hom01InDeg k a
    | true, false, _ => True
  inDeg_zero {i j} _ := by
    cases i <;> cases j
    · exact Or.inr rfl
    · exact Or.inr (Or.inr rfl)
    · trivial
    · exact Or.inr rfl
  inDeg_add {i j _ f g} hf hg := by
    cases i <;> cases j
    · cases f <;> cases g <;> simp_all
    · rcases hf with ⟨rfl, hc1, hd1⟩ | ⟨rfl, ha1, hb1⟩ | rfl
      · rcases hg with ⟨_, hc2, hd2⟩ | ⟨h01, _, _⟩ | rfl
        · exact Or.inl ⟨rfl, by dsimp [hom01Add]; rw [hc1, hc2]; rfl,
                              by dsimp [hom01Add]; rw [hd1, hd2]; rfl⟩
        · exact absurd h01 (by decide)
        · exact Or.inl ⟨rfl, by dsimp [hom01Add, hom01Zero]; rw [hc1]; rfl,
                              by dsimp [hom01Add, hom01Zero]; rw [hd1]; rfl⟩
      · rcases hg with ⟨h10, _, _⟩ | ⟨_, ha2, hb2⟩ | rfl
        · exact absurd h10 (by decide)
        · exact Or.inr (Or.inl ⟨rfl, by dsimp [hom01Add]; rw [ha1, ha2]; rfl,
                                      by dsimp [hom01Add]; rw [hb1, hb2]; rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, by dsimp [hom01Add, hom01Zero]; rw [ha1]; rfl,
                                      by dsimp [hom01Add, hom01Zero]; rw [hb1]; rfl⟩)
      · cases g; dsimp [hom01Add, hom01Zero]; simp only [Bool.false_xor]; exact hg
    · trivial
    · cases f <;> cases g <;> simp_all
  inDeg_neg hf := hf
  inDeg_smul {i j _} r {f} hf := by
    cases i <;> cases j
    · cases r <;> cases f <;> simp_all
    · cases r
      · exact Or.inr (Or.inr rfl)
      · cases f; dsimp [hom01Smul]; simp only [Bool.true_and]; exact hf
    · trivial
    · cases r <;> cases f <;> simp_all
  inDeg_id i := by cases i <;> exact Or.inl rfl
  inDeg_comp {i j k _ _ g f} hg hf := by
    cases i <;> cases j <;> cases k
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
    · rcases hf with rfl | rfl
      · cases (f : Bool)
        · exact Or.inr (Or.inr rfl)
        · cases g; rw [Int.add_zero]; dsimp [hom01Smul]; simp only [Bool.true_and]; exact hg
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr rfl
    · rcases hg with rfl | rfl
      · cases (g : Bool)
        · exact Or.inr (Or.inr rfl)
        · cases f; rw [Int.zero_add]; dsimp [hom01Smul]; simp only [Bool.true_and]; exact hf
      · exact Or.inr (Or.inr rfl)
    · trivial
    · exact Or.inr rfl
    · trivial
    · cases g <;> cases f <;> first | exact Or.inr rfl | simp_all
  parity f := f
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_parity _ := rfl
  parity_id _ := rfl
  parity_comp _ _ := rfl
  parity_inDeg {i j _ f} _ := by
    rw [f2_signPow]
    cases i <;> cases j
    · cases f <;> rfl
    · cases f; rfl
    · rfl
    · cases f <;> rfl
  d {i j} f := match i, j, f with
    | false, false, _ => false
    | true, true, _ => false
    | false, true, a => hom01D a
    | true, false, _ => PUnit.unit
  d_add {i j} f g := by
    cases i <;> cases j
    · rfl
    · cases f; cases g; rfl
    · rfl
    · rfl
  d_smul {i j} r f := by
    cases i <;> cases j
    · cases r <;> rfl
    · cases f; cases r <;> rfl
    · rfl
    · cases r <;> rfl
  d_d {i j} f := by cases i <;> cases j <;> (try cases f) <;> rfl
  d_id i := by cases i <;> rfl
  d_inDeg {i j _ f} hf := by
    cases i <;> cases j
    · exact Or.inr rfl
    · rcases hf with ⟨rfl, _, _⟩ | ⟨rfl, _, hb⟩ | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (by dsimp [hom01D, hom01Zero]; rw [hb]))
      · exact Or.inr (Or.inr rfl)
    · trivial
    · exact Or.inr rfl
  d_parity _ := rfl
  d_comp {i j k} g f := by
    cases i <;> cases j <;> cases k
    · cases g <;> rfl
    · cases g; cases f <;> dsimp [hom01D, hom01Smul, hom01Add, hom01Zero] <;>
        simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_self] <;> rfl
    · rfl
    · cases f; cases g <;> dsimp [hom01D, hom01Smul, hom01Add, hom01Zero] <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_self] <;> rfl
    · rfl
    · rfl
    · rfl
    · cases g <;> rfl

private theorem clause4_positive_witness :
    ∃ (R : CRing) (C : DGCategory R) (L : Fin 2 → C.Obj) (Λ : DGA R) (hΛ : IsEndDGA C L Λ),
      (∃ x, Λ.InDeg 0 x ∧ Λ.d x ≠ Λ.zero) ∧
      (∃ x y, Λ.InDeg 0 x ∧ Λ.InDeg 0 y ∧ Λ.mul x y ≠ Λ.mul y x) ∧
      (∃ x, IsCocycle Λ 0 x ∧ ¬ IsCoboundary Λ 0 x ∧
        Λ.mul (hΛ.idems.e ⟨1, Nat.lt_succ_self 1⟩)
          (Λ.mul x (hΛ.idems.e ⟨0, Nat.zero_lt_succ 1⟩)) = x) ∧
      (∃ x, IsCocycle Λ 1 x ∧ ¬ IsCoboundary Λ 1 x ∧
        Λ.mul (hΛ.idems.e ⟨1, Nat.lt_succ_self 1⟩)
          (Λ.mul x (hΛ.idems.e ⟨0, Nat.zero_lt_succ 1⟩)) = x) := by
  let L : Fin 2 → posF2Cat.Obj := fin2ToBool
  let Λ := EndDGA posF2Cat L
  let hΛ := endDGA_isEnd posF2Cat L
  let i0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let i1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  let emb01 : Hom01Pos → Λ.Carrier := fun v => endEmbed posF2Cat L i0 i1 v
  have hemb_deg : ∀ k v, hom01InDeg k v → Λ.InDeg k (emb01 v) := by
    intro k v hv
    refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_
    · exact Or.inr rfl
    · exact hv
    · trivial
    · exact Or.inr rfl
  have hemb_peirce : ∀ v, Λ.mul (hΛ.idems.e i1) (Λ.mul (emb01 v) (hΛ.idems.e i0)) = emb01 v := by
    intro v
    let v' : posF2Cat.Hom (L i0) (L i1) := v
    change endMul posF2Cat (endEmbed posF2Cat L i1 i1 (posF2Cat.id (L i1)))
             (endMul posF2Cat (endEmbed posF2Cat L i0 i1 v')
               (endEmbed posF2Cat L i0 i0 (posF2Cat.id (L i0)))) =
           endEmbed posF2Cat L i0 i1 v'
    rw [endEmbed_mul, posF2Cat.comp_id, endEmbed_mul, posF2Cat.id_comp]
  refine ⟨F2Ring, posF2Cat, L, Λ, hΛ, ?_, ?_, ?_, ?_⟩
  · let x := emb01 ⟨false, true, false, false⟩
    refine ⟨x, hemb_deg 0 _ (Or.inl ⟨rfl, rfl, rfl⟩), fun h => ?_⟩
    have h01 := congrFun (congrFun h i0) i1
    cases h01
  · let x := emb01 ⟨true, false, false, false⟩
    let y := hΛ.idems.e i0
    refine ⟨x, y, hemb_deg 0 _ (Or.inl ⟨rfl, rfl, rfl⟩), hΛ.idems.inDeg i0, fun h => ?_⟩
    have hxy : Λ.mul x y = x := by
      let v' : posF2Cat.Hom (L i0) (L i1) := ⟨true, false, false, false⟩
      change endMul posF2Cat (endEmbed posF2Cat L i0 i1 v')
               (endEmbed posF2Cat L i0 i0 (posF2Cat.id (L i0))) = endEmbed posF2Cat L i0 i1 v'
      rw [endEmbed_mul, posF2Cat.comp_id]
    have hyx : Λ.mul y x = Λ.zero :=
      endEmbed_mul_diff posF2Cat L i0 i1 i0 i0 (by decide) (posF2Cat.id (L i0)) _
    rw [hxy, hyx] at h
    have h01 := congrFun (congrFun h i0) i1
    cases h01
  · let x := emb01 ⟨true, false, false, false⟩
    refine ⟨x, ⟨hemb_deg 0 _ (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩, ?_, hemb_peirce _⟩
    · funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
    · rintro ⟨_, y, _, hdy⟩
      have h01 := congrFun (congrFun hdy i0) i1
      have h1 := congrArg Hom01Pos.a0 h01
      cases h1
  · let x := emb01 ⟨false, false, false, true⟩
    refine ⟨x, ⟨hemb_deg 1 _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩, ?_, hemb_peirce _⟩
    · funext p q; revert p q; refine fin2_elim ?_ ?_ <;> refine fin2_elim ?_ ?_ <;> rfl
    · rintro ⟨_, y, _, hdy⟩
      have h01 := congrFun (congrFun hdy i0) i1
      have h4 := congrArg Hom01Pos.d1 h01
      cases h4

end OMA.S_mo_258339.Proof

theorem OMA.solution : type_of% @OMA.S_mo_258339.main :=
  ⟨OMA.S_mo_258339.Proof.clause1_free_path_dga,
   OMA.S_mo_258339.Proof.clause2_bound_dg_quiver_presentation,
   OMA.S_mo_258339.Proof.clause3_negative_witness,
   OMA.S_mo_258339.Proof.clause4_positive_witness⟩
