import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 323065: Alexander-Whitney for cyclic objects

We formalize the cyclic Alexander-Whitney theory for cyclic abelian groups
(Hood-Jones 1987, Loday, Bauval 1998):

1. Every cyclic abelian group canonically determines a mixed complex `(X, b, B)`
   satisfying `b^2 = 0`, `B^2 = 0`, and `b B + B b = 0`, and the degreewise
   tensor product of two cyclic abelian groups carries a diagonal cyclic structure.
2. The classical simplicial Alexander-Whitney map `AW : (X ⊗ Y) → Tot(X, Y)` is
   a chain map for the Hochschild boundary `b`, but does not strictly commute
   with Connes's operator `B` (witnessed explicitly on cyclic bar complexes).
3. Explicit homological perturbation theory (Basic Perturbation Lemma + Bauval's
   closed-form inversion) extends any simplicial strong deformation retract
   `(p, i, h)` together with a cyclic shuffle `S`-morphism `sh` to an explicit
   `A_∞`-like sequence of degree-`2k` maps `aw_k` (`aw_0 = p`) forming an
   `S`-morphism of mixed complexes with `aw ∘ sh = id` and an explicit perturbed
   homotopy `H` satisfying `id - sh ∘ aw = D H + H D` and the SDR side conditions.
4. The first correction `aw_1` satisfies the closed-form formula
   `aw_1 = - p B_M h (id - i p) - p sh_1 p`; when `sh` is strict, `aw_k`
   collapses to `(-1)^k p (B_M h)^k`; and `(aw, sh, H)` induces an explicit
   strong deformation retract on negative cyclic complexes `CC⁻`.
-/

namespace OMA.S_mo_323065

/-- An abelian group with its additive structure bundled explicitly. -/
structure Ab where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ x y z : carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : carrier, add zero x = x
  add_zero : ∀ x : carrier, add x zero = x
  add_comm : ∀ x y : carrier, add x y = add y x
  neg_add_cancel : ∀ x : carrier, add (neg x) x = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : Ab) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Zero homomorphism between abelian groups. -/
def abZero (A B : Ab) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero B.zero).symm

/-- Identity homomorphism on an abelian group. -/
def abId (A : Ab) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

/-- Composition of abelian group homomorphisms. -/
def abComp {A B C : Ab} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
  map_add x y := (congrArg g.toFun (f.map_add x y)).trans (g.map_add (f.toFun x) (f.toFun y))

/-- Pointwise sum of abelian group homomorphisms. -/
def abAdd {A B : Ab} (f g : AbHom A B) : AbHom A B where
  toFun x := B.add (f.toFun x) (g.toFun x)
  map_zero := (congrArg₂ B.add f.map_zero g.map_zero).trans (B.add_zero B.zero)
  map_add x y :=
    let a := f.toFun x
    let b := f.toFun y
    let c := g.toFun x
    let d := g.toFun y
    let hswap : B.add (B.add a b) (B.add c d) = B.add (B.add a c) (B.add b d) :=
      (B.add_assoc a b (B.add c d)).trans
        ((congrArg (B.add a)
          ((B.add_assoc b c d).symm.trans
            ((congrArg (fun u => B.add u d) (B.add_comm b c)).trans
              (B.add_assoc c b d)))).trans
          (B.add_assoc a c (B.add b d)).symm)
    (congrArg₂ B.add (f.map_add x y) (g.map_add x y)).trans hswap

/-- Pointwise negation of an abelian group homomorphism. -/
def abNeg {A B : Ab} (f : AbHom A B) : AbHom A B where
  toFun x := B.neg (f.toFun x)
  map_zero := (congrArg B.neg f.map_zero).trans
    ((B.add_zero (B.neg B.zero)).symm.trans (B.neg_add_cancel B.zero))
  map_add x y :=
    let a := f.toFun x
    let b := f.toFun y
    let hswap : B.add (B.add a b) (B.add (B.neg a) (B.neg b)) =
        B.add (B.add a (B.neg a)) (B.add b (B.neg b)) :=
      (B.add_assoc a b (B.add (B.neg a) (B.neg b))).trans
        ((congrArg (B.add a)
          ((B.add_assoc b (B.neg a) (B.neg b)).symm.trans
            ((congrArg (fun u => B.add u (B.neg b)) (B.add_comm b (B.neg a))).trans
              (B.add_assoc (B.neg a) b (B.neg b))))).trans
          (B.add_assoc a (B.neg a) (B.add b (B.neg b))).symm)
    let hcancel : B.add (B.add a b) (B.add (B.neg a) (B.neg b)) = B.zero :=
      hswap.trans
        ((congrArg₂ B.add ((B.add_comm a (B.neg a)).trans (B.neg_add_cancel a))
          ((B.add_comm b (B.neg b)).trans (B.neg_add_cancel b))).trans (B.add_zero B.zero))
    let hneg : B.neg (B.add a b) = B.add (B.neg a) (B.neg b) :=
      (B.add_zero (B.neg (B.add a b))).symm.trans
        ((congrArg (B.add (B.neg (B.add a b))) hcancel.symm).trans
          ((B.add_assoc (B.neg (B.add a b)) (B.add a b) (B.add (B.neg a) (B.neg b))).symm.trans
            ((congrArg (fun u => B.add u (B.add (B.neg a) (B.neg b)))
              (B.neg_add_cancel (B.add a b))).trans
              (B.zero_add (B.add (B.neg a) (B.neg b))))))
    (congrArg B.neg (f.map_add x y)).trans hneg

/-- Pointwise subtraction of abelian group homomorphisms. -/
def abSub {A B : Ab} (f g : AbHom A B) : AbHom A B :=
  abAdd f (abNeg g)

/-- Sign-twisted homomorphism `(-1)^n f`. -/
def abSign {A B : Ab} (n : Nat) (f : AbHom A B) : AbHom A B :=
  if n % 2 = 0 then f else abNeg f

/-- Iterated endomorphism `f^k`. -/
def abIter {A : Ab} (f : AbHom A A) : Nat → AbHom A A
  | 0 => abId A
  | k + 1 => abComp f (abIter f k)

/-- Finite sum `∑_{i=0}^{m-1} g i` of homomorphisms. -/
def abFinSum {A B : Ab} : (m : Nat) → (Fin m → AbHom A B) → AbHom A B
  | 0, _ => abZero A B
  | m + 1, g => abAdd (abFinSum m (fun i => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩)

/-- Cast homomorphism along a natural-number equality. -/
def abCast {F : Nat → Ab} {m n : Nat} (h : m = n) : AbHom (F m) (F n) :=
  h ▸ abId (F m)

/-- Formal expression tree for the tensor product `A ⊗_ℤ B`. -/
inductive TensorExpr (A B : Ab) : Type
  | zero : TensorExpr A B
  | tmul : A.carrier → B.carrier → TensorExpr A B
  | add : TensorExpr A B → TensorExpr A B → TensorExpr A B
  | neg : TensorExpr A B → TensorExpr A B

/-- Bilinearity and abelian group relations for `A ⊗_ℤ B`. -/
inductive TensorRel (A B : Ab) : TensorExpr A B → TensorExpr A B → Prop
  | add_assoc (x y z) : TensorRel A B (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel A B (.add .zero x) x
  | add_zero (x) : TensorRel A B (.add x .zero) x
  | add_comm (x y) : TensorRel A B (.add x y) (.add y x)
  | neg_add (x) : TensorRel A B (.add (.neg x) x) .zero
  | add_left (a₁ a₂ b) : TensorRel A B (.tmul (A.add a₁ a₂) b) (.add (.tmul a₁ b) (.tmul a₂ b))
  | add_right (a b₁ b₂) : TensorRel A B (.tmul a (B.add b₁ b₂)) (.add (.tmul a b₁) (.tmul a b₂))
  | zero_left (b) : TensorRel A B (.tmul A.zero b) .zero
  | zero_right (a) : TensorRel A B (.tmul a B.zero) .zero
  | add_congr_l {x₁ x₂} (y) : TensorRel A B x₁ x₂ → TensorRel A B (.add x₁ y) (.add x₂ y)
  | add_congr_r (x) {y₁ y₂} : TensorRel A B y₁ y₂ → TensorRel A B (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂} : TensorRel A B x₁ x₂ → TensorRel A B (.neg x₁) (.neg x₂)

/-- Carrier of the tensor product `A ⊗_ℤ B`. -/
def TensorCarrier (A B : Ab) : Type := Quot (TensorRel A B)

/-- Addition on `TensorCarrier A B`. -/
def tensorAdd (A B : Ab) : TensorCarrier A B → TensorCarrier A B → TensorCarrier A B :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (TensorRel A B) (.add x y))
      (fun _ _ h => Quot.sound (TensorRel.add_congr_r x h)))
    (fun _ _ h => funext (Quot.ind (fun y => Quot.sound (TensorRel.add_congr_l y h))))

/-- Tensor product `A ⊗_ℤ B` of abelian groups. -/
def AbTensor (A B : Ab) : Ab where
  carrier := TensorCarrier A B
  zero := Quot.mk (TensorRel A B) .zero
  add := tensorAdd A B
  neg := Quot.lift (fun x => Quot.mk (TensorRel A B) (.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
  add_assoc := Quot.ind (fun x => Quot.ind (fun y => Quot.ind (fun z =>
    Quot.sound (TensorRel.add_assoc x y z))))
  zero_add := Quot.ind (fun x => Quot.sound (TensorRel.zero_add x))
  add_zero := Quot.ind (fun x => Quot.sound (TensorRel.add_zero x))
  add_comm := Quot.ind (fun x => Quot.ind (fun y => Quot.sound (TensorRel.add_comm x y)))
  neg_add_cancel := Quot.ind (fun x => Quot.sound (TensorRel.neg_add x))

/-- Pure tensor `a ⊗ b` in `AbTensor A B`. -/
def abTmul {A B : Ab} (a : A.carrier) (b : B.carrier) : (AbTensor A B).carrier :=
  Quot.mk (TensorRel A B) (.tmul a b)

/-- Expression-level bilinear lift `TensorExpr A B → C`. -/
def tensorLiftExpr {A B C : Ab} (f : A.carrier → B.carrier → C.carrier) :
    TensorExpr A B → C.carrier
  | .zero => C.zero
  | .tmul a b => f a b
  | .add x y => C.add (tensorLiftExpr f x) (tensorLiftExpr f y)
  | .neg x => C.neg (tensorLiftExpr f x)

/-- Universal lift of a bilinear map `A × B → C` to `AbHom (AbTensor A B) C`. -/
def abTensorLift {A B C : Ab} (f : A.carrier → B.carrier → C.carrier)
    (hzl : ∀ b, f A.zero b = C.zero) (hzr : ∀ a, f a B.zero = C.zero)
    (hal : ∀ a₁ a₂ b, f (A.add a₁ a₂) b = C.add (f a₁ b) (f a₂ b))
    (har : ∀ a b₁ b₂, f a (B.add b₁ b₂) = C.add (f a b₁) (f a b₂)) :
    AbHom (AbTensor A B) C where
  toFun :=
    let rec sound : ∀ {x y : TensorExpr A B}, TensorRel A B x y →
        tensorLiftExpr f x = tensorLiftExpr f y
      | _, _, .add_assoc _ _ _ => C.add_assoc _ _ _
      | _, _, .zero_add _ => C.zero_add _
      | _, _, .add_zero _ => C.add_zero _
      | _, _, .add_comm _ _ => C.add_comm _ _
      | _, _, .neg_add _ => C.neg_add_cancel _
      | _, _, .add_left a₁ a₂ b => hal a₁ a₂ b
      | _, _, .add_right a b₁ b₂ => har a b₁ b₂
      | _, _, .zero_left b => hzl b
      | _, _, .zero_right a => hzr a
      | _, _, .add_congr_l y h =>
          congrArg (fun u => C.add u (tensorLiftExpr f y)) (sound h)
      | _, _, .add_congr_r x h =>
          congrArg (C.add (tensorLiftExpr f x)) (sound h)
      | _, _, .neg_congr h => congrArg C.neg (sound h)
    Quot.lift (tensorLiftExpr f) (fun _ _ h => sound h)
  map_zero := rfl
  map_add := Quot.ind (fun _ => Quot.ind (fun _ => rfl))

/-- Functorial tensor product `f ⊗ g : AbTensor A B → AbTensor A' B'`. -/
def abTensorMap {A A' B B' : Ab} (f : AbHom A A') (g : AbHom B B') :
    AbHom (AbTensor A B) (AbTensor A' B') :=
  abTensorLift (fun a b => abTmul (f.toFun a) (g.toFun b))
    (fun b => (congrArg (fun a' => abTmul a' (g.toFun b)) f.map_zero).trans
      (Quot.sound (TensorRel.zero_left (g.toFun b))))
    (fun a => (congrArg (fun b' => abTmul (f.toFun a) b') g.map_zero).trans
      (Quot.sound (TensorRel.zero_right (f.toFun a))))
    (fun a₁ a₂ b => (congrArg (fun a' => abTmul a' (g.toFun b)) (f.map_add a₁ a₂)).trans
      (Quot.sound (TensorRel.add_left (f.toFun a₁) (f.toFun a₂) (g.toFun b))))
    (fun a b₁ b₂ => (congrArg (fun b' => abTmul (f.toFun a) b') (g.map_add b₁ b₂)).trans
      (Quot.sound (TensorRel.add_right (f.toFun a) (g.toFun b₁) (g.toFun b₂))))

/-- A cyclic abelian group in the sense of Connes. -/
structure CyclicAb where
  obj : Nat → Ab
  d : (n : Nat) → Fin (n + 2) → AbHom (obj (n + 1)) (obj n)
  s : (n : Nat) → Fin (n + 1) → AbHom (obj n) (obj (n + 1))
  t : (n : Nat) → AbHom (obj n) (obj n)
  d_d : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val),
    abComp (d n i) (d (n + 1) j) =
      abComp (d n ⟨j.val - 1, Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)).symm ▸ j.isLt)⟩)
        (d (n + 1) ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
  s_s : ∀ (n : Nat) (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i.val ≤ j.val),
    abComp (s (n + 1) ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩) (s n j) =
      abComp (s (n + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (s n i)
  d_s_lt : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.val < j.val),
    abComp (d n i) (s n j) =
      match n, i, j, hij with
      | 0, i, j, hij =>
          False.elim (Nat.not_lt_zero i.val (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)))
      | m + 1, i, j, hij =>
          abComp (s m ⟨j.val - 1, Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)).symm ▸ j.isLt)⟩)
            (d m ⟨i.val, Nat.lt_trans hij j.isLt⟩)
  d_s_eq : ∀ (n : Nat) (j : Fin (n + 1)),
    abComp (d n ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) (s n j) = abId (obj n)
  d_s_succ : ∀ (n : Nat) (j : Fin (n + 1)),
    abComp (d n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (s n j) = abId (obj n)
  d_s_gt : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : j.val + 1 < i.val),
    abComp (d n i) (s n j) =
      match n, i, j, hij with
      | 0, i, j, hij =>
          False.elim (Nat.not_lt_zero j.val
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ i.isLt))))
      | m + 1, i, j, hij =>
          abComp (s m ⟨j.val, Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ i.isLt))⟩)
            (d m ⟨i.val - 1, Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel (Nat.lt_trans (Nat.zero_lt_succ j.val) hij)).symm ▸ i.isLt)⟩)
  t_pow : ∀ n : Nat, abIter (t n) (n + 1) = abId (obj n)
  d_zero_t : ∀ n : Nat,
    abComp (d n ⟨0, Nat.zero_lt_succ _⟩) (t (n + 1)) = d n ⟨n + 1, Nat.lt_succ_self _⟩
  d_succ_t : ∀ (n : Nat) (i : Fin (n + 1)),
    abComp (d n ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (t (n + 1)) =
      abComp (t n) (d n ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
  s_zero_t : ∀ n : Nat,
    abComp (s n ⟨0, Nat.zero_lt_succ _⟩) (t n) =
      abComp (t (n + 1)) (abComp (t (n + 1)) (s n ⟨n, Nat.lt_succ_self _⟩))
  s_succ_t : ∀ (n : Nat) (i : Fin n),
    abComp (s n ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (t n) =
      abComp (t (n + 1)) (s n ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)

/-- Hochschild / simplicial boundary `b_n = ∑_{i=0}^{n+1} (-1)^i d_i`. -/
def cyclicBdry (X : CyclicAb) (n : Nat) : AbHom (X.obj (n + 1)) (X.obj n) :=
  abFinSum (n + 2) (fun i => abSign i.val (X.d n i))

/-- Signed cyclic operator `T_n = (-1)^n t_n`. -/
def cyclicSignedT (X : CyclicAb) (n : Nat) : AbHom (X.obj n) (X.obj n) :=
  abSign n (X.t n)

/-- Cyclic norm operator `N_n = ∑_{j=0}^{n} T_n^j`. -/
def cyclicNorm (X : CyclicAb) (n : Nat) : AbHom (X.obj n) (X.obj n) :=
  abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) j.val)

/-- Extra degeneracy `s_{-1} = t_{n+1} ∘ s_n`. -/
def cyclicExtraS (X : CyclicAb) (n : Nat) : AbHom (X.obj n) (X.obj (n + 1)) :=
  abComp (X.t (n + 1)) (X.s n ⟨n, Nat.lt_succ_self n⟩)

/-- Connes boundary operator `B_n = (1 - T_{n+1}) ∘ s_{-1} ∘ N_n`. -/
def cyclicConnes (X : CyclicAb) (n : Nat) : AbHom (X.obj n) (X.obj (n + 1)) :=
  abComp (abSub (abId (X.obj (n + 1))) (cyclicSignedT X (n + 1)))
    (abComp (cyclicExtraS X n) (cyclicNorm X n))

/-- A mixed complex `(C, b, B)` of abelian groups in the sense of Kassel. -/
structure MixedComplex where
  obj : Nat → Ab
  b : (n : Nat) → AbHom (obj (n + 1)) (obj n)
  B : (n : Nat) → AbHom (obj n) (obj (n + 1))
  b_sq : ∀ n : Nat, abComp (b n) (b (n + 1)) = abZero (obj (n + 2)) (obj n)
  B_sq : ∀ n : Nat, abComp (B (n + 1)) (B n) = abZero (obj n) (obj (n + 2))
  bB_zero : abComp (b 0) (B 0) = abZero (obj 0) (obj 0)
  bB_add_Bb : ∀ n : Nat,
    abAdd (abComp (b (n + 1)) (B (n + 1))) (abComp (B n) (b n)) = abZero (obj (n + 1)) (obj (n + 1))

/-- Predicate that `(obj, b, B)` forms a mixed complex. -/
def IsMixedOps (obj : Nat → Ab)
    (b : (n : Nat) → AbHom (obj (n + 1)) (obj n))
    (B : (n : Nat) → AbHom (obj n) (obj (n + 1))) : Prop :=
  (∀ n : Nat, abComp (b n) (b (n + 1)) = abZero (obj (n + 2)) (obj n)) ∧
  (∀ n : Nat, abComp (B (n + 1)) (B n) = abZero (obj n) (obj (n + 2))) ∧
  (abComp (b 0) (B 0) = abZero (obj 0) (obj 0)) ∧
  (∀ n : Nat,
    abAdd (abComp (b (n + 1)) (B (n + 1))) (abComp (B n) (b n)) = abZero (obj (n + 1)) (obj (n + 1)))

/-- Degreewise tensor product `(X ⊗ Y)_n = X_n ⊗_ℤ Y_n`. -/
def diagObj (X Y : CyclicAb) (n : Nat) : Ab :=
  AbTensor (X.obj n) (Y.obj n)

/-- Diagonal face map `d_i ⊗ d_i` on `(X ⊗ Y)_n`. -/
def diagD (X Y : CyclicAb) (n : Nat) (i : Fin (n + 2)) :
    AbHom (diagObj X Y (n + 1)) (diagObj X Y n) :=
  abTensorMap (X.d n i) (Y.d n i)

/-- Diagonal degeneracy map `s_i ⊗ s_i` on `(X ⊗ Y)_n`. -/
def diagS (X Y : CyclicAb) (n : Nat) (i : Fin (n + 1)) :
    AbHom (diagObj X Y n) (diagObj X Y (n + 1)) :=
  abTensorMap (X.s n i) (Y.s n i)

/-- Diagonal cyclic operator `t_n ⊗ t_n` on `(X ⊗ Y)_n`. -/
def diagT (X Y : CyclicAb) (n : Nat) :
    AbHom (diagObj X Y n) (diagObj X Y n) :=
  abTensorMap (X.t n) (Y.t n)

/-- Diagonal Hochschild boundary `b_×` on `(X ⊗ Y)_•`. -/
def diagBdry (X Y : CyclicAb) (n : Nat) :
    AbHom (diagObj X Y (n + 1)) (diagObj X Y n) :=
  abFinSum (n + 2) (fun i => abSign i.val (diagD X Y n i))

/-- Diagonal Connes boundary `B_×` on `(X ⊗ Y)_•`. -/
def diagConnes (X Y : CyclicAb) (n : Nat) :
    AbHom (diagObj X Y n) (diagObj X Y (n + 1)) :=
  let T := fun m => abSign m (diagT X Y m)
  let N := abFinSum (n + 1) (fun j => abIter (T n) j.val)
  let sNeg := abComp (diagT X Y (n + 1)) (diagS X Y n ⟨n, Nat.lt_succ_self n⟩)
  abComp (abSub (abId (diagObj X Y (n + 1))) (T (n + 1))) (abComp sNeg N)

/-- Finite direct sum `∏_{p : Fin (n + 1)} X_p ⊗_ℤ Y_{n - p}` as an `Ab`. -/
def totObj (X Y : CyclicAb) (n : Nat) : Ab where
  carrier := (p : Fin (n + 1)) → (AbTensor (X.obj p.val) (Y.obj (n - p.val))).carrier
  zero := fun p => (AbTensor (X.obj p.val) (Y.obj (n - p.val))).zero
  add := fun u v p => (AbTensor (X.obj p.val) (Y.obj (n - p.val))).add (u p) (v p)
  neg := fun u p => (AbTensor (X.obj p.val) (Y.obj (n - p.val))).neg (u p)
  add_assoc := fun u v w => funext (fun p => (AbTensor _ _).add_assoc (u p) (v p) (w p))
  zero_add := fun u => funext (fun p => (AbTensor _ _).zero_add (u p))
  add_zero := fun u => funext (fun p => (AbTensor _ _).add_zero (u p))
  add_comm := fun u v => funext (fun p => (AbTensor _ _).add_comm (u p) (v p))
  neg_add_cancel := fun u => funext (fun p => (AbTensor _ _).neg_add_cancel (u p))

/-- Coordinate projection `Tot_n(X, Y) → X_p ⊗ Y_{n-p}`. -/
def totProj (X Y : CyclicAb) (n : Nat) (p : Fin (n + 1)) :
    AbHom (totObj X Y n) (AbTensor (X.obj p.val) (Y.obj (n - p.val))) where
  toFun v := v p
  map_zero := rfl
  map_add _ _ := rfl

/-- Universal pairing into `Tot_n(X, Y)`. -/
def totMk {A : Ab} (X Y : CyclicAb) (n : Nat)
    (f : (p : Fin (n + 1)) → AbHom A (AbTensor (X.obj p.val) (Y.obj (n - p.val)))) :
    AbHom A (totObj X Y n) where
  toFun a p := (f p).toFun a
  map_zero := funext (fun p => (f p).map_zero)
  map_add a₁ a₂ := funext (fun p => (f p).map_add a₁ a₂)

/-- Total Hochschild boundary `b_⊗ = b_X ⊗ 1 + (-1)^p 1 ⊗ b_Y` on `Tot(X, Y)`. -/
def totBdry (X Y : CyclicAb) (n : Nat) : AbHom (totObj X Y (n + 1)) (totObj X Y n) :=
  totMk X Y n (fun p =>
    let h1 : n + 1 - (p.val + 1) = n - p.val := Nat.succ_sub_succ_eq_sub n p.val
    let h2 : n + 1 - p.val = (n - p.val) + 1 := Nat.succ_sub (Nat.le_of_lt_succ p.isLt)
    abAdd
      (abComp (abTensorMap (cyclicBdry X p.val) (abCast (F := Y.obj) h1))
        (totProj X Y (n + 1) ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩))
      (abComp
        (abSign p.val (abTensorMap (abId (X.obj p.val))
          (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) h2))))
        (totProj X Y (n + 1) ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_self _)⟩)))

/-- Total Connes boundary `B_⊗ = B_X ⊗ 1 + (-1)^p 1 ⊗ B_Y` on `Tot(X, Y)`. -/
def totConnes (X Y : CyclicAb) (n : Nat) : AbHom (totObj X Y n) (totObj X Y (n + 1)) :=
  totMk X Y (n + 1) (fun p =>
    let leftHom : AbHom (totObj X Y n) (AbTensor (X.obj p.val) (Y.obj (n + 1 - p.val))) :=
      if hp : p.val = 0 then
        abZero _ _
      else
        let pm : Nat := p.val - 1
        let hpm : pm + 1 = p.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)
        let hlt : pm < n + 1 := Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 2) hpm.symm) p.isLt)
        let hq : n - pm = n + 1 - p.val :=
          (Nat.succ_sub_succ_eq_sub n pm).symm.trans (congrArg (n + 1 - ·) hpm)
        abComp
          (abTensorMap (abComp (abCast (F := X.obj) hpm) (cyclicConnes X pm))
            (abCast (F := Y.obj) hq))
          (totProj X Y n ⟨pm, hlt⟩)
    let rightHom : AbHom (totObj X Y n) (AbTensor (X.obj p.val) (Y.obj (n + 1 - p.val))) :=
      if hp : p.val < n + 1 then
        let hq : (n - p.val) + 1 = n + 1 - p.val :=
          (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm
        abComp
          (abSign p.val (abTensorMap (abId (X.obj p.val))
            (abComp (abCast (F := Y.obj) hq) (cyclicConnes Y (n - p.val)))))
          (totProj X Y n ⟨p.val, hp⟩)
      else
        abZero _ _
    abAdd leftHom rightHom)

/-- Iterated back face `d_{p+1} ∘ ⋯ ∘ d_{p+k} : X_{p+k} → X_p`. -/
def backFace (X : CyclicAb) (p : Nat) : (k : Nat) → AbHom (X.obj (p + k)) (X.obj p)
  | 0 => abId (X.obj p)
  | k + 1 => abComp (backFace X p k) (X.d (p + k) ⟨p + k + 1, Nat.lt_succ_self _⟩)

/-- Iterated front face `d_0^k : Y_{q+k} → Y_q`. -/
def frontFace (Y : CyclicAb) (q : Nat) : (k : Nat) → AbHom (Y.obj (q + k)) (Y.obj q)
  | 0 => abId (Y.obj q)
  | k + 1 => abComp (frontFace Y q k) (Y.d (q + k) ⟨0, Nat.zero_lt_succ _⟩)

/-- Classical simplicial Alexander-Whitney map `AW_n : (X ⊗ Y)_n → Tot_n(X, Y)`. -/
def alexWhitney (X Y : CyclicAb) (n : Nat) : AbHom (diagObj X Y n) (totObj X Y n) :=
  totMk X Y n (fun p =>
    let h1 : n = p.val + (n - p.val) := (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)).symm
    let h2 : n = (n - p.val) + p.val := (Nat.sub_add_cancel (Nat.le_of_lt_succ p.isLt)).symm
    abTensorMap
      (abComp (backFace X p.val (n - p.val)) (abCast (F := X.obj) h1))
      (abComp (frontFace Y (n - p.val) p.val) (abCast (F := Y.obj) h2)))

/-- A formal power series of degree-`2k` graded maps `f_k : M_n → N_{n + 2k}`. -/
def SeriesMap (M N : MixedComplex) : Type :=
  (k n : Nat) → AbHom (M.obj n) (N.obj (n + 2 * k))

/-- A formal power series of degree-`(2k+1)` graded homotopies `H_k : M_n → N_{n + 2k + 1}`. -/
def SeriesHomotopy (M N : MixedComplex) : Type :=
  (k n : Nat) → AbHom (M.obj n) (N.obj (n + 2 * k + 1))

/-- Identity series map `(id, 0, 0, ...)`. -/
def seriesId (M : MixedComplex) : SeriesMap M M :=
  fun k n => match k with
    | 0 => abId (M.obj n)
    | k + 1 => abZero (M.obj n) (M.obj (n + 2 * (k + 1)))

/-- Composition of series maps `(g ∘ f)_k = ∑_{j=0}^k g_j ∘ f_{k - j}`. -/
def seriesComp {M N P : MixedComplex} (g : SeriesMap N P) (f : SeriesMap M N) : SeriesMap M P :=
  fun k n => abFinSum (k + 1) (fun j =>
    abComp (abCast (F := P.obj) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt))))))))
      (abComp (g j.val (n + 2 * (k - j.val))) (f (k - j.val) n)))

/-- Composition of a series map with a series homotopy `(g ∘ H)_k = ∑_{j=0}^k g_j ∘ H_{k-j}`. -/
def seriesCompMapHom {M N P : MixedComplex} (g : SeriesMap N P) (H : SeriesHomotopy M N) :
    SeriesHomotopy M P :=
  fun k n => abFinSum (k + 1) (fun j =>
    let hdeg : (n + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * k + 1 :=
      (Nat.add_right_comm (n + 2 * (k - j.val)) 1 (2 * j.val)).trans
        (congrArg (· + 1) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt))))))))
    abComp (abCast (F := P.obj) hdeg)
      (abComp (g j.val (n + 2 * (k - j.val) + 1)) (H (k - j.val) n)))

/-- Composition of a series homotopy with a series map `(H ∘ f)_k = ∑_{j=0}^k H_j ∘ f_{k-j}`. -/
def seriesCompHomMap {M N P : MixedComplex} (H : SeriesHomotopy N P) (f : SeriesMap M N) :
    SeriesHomotopy M P :=
  fun k n => abFinSum (k + 1) (fun j =>
    let hdeg : (n + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * k + 1 :=
      congrArg (· + 1) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)))))))
    abComp (abCast (F := P.obj) hdeg)
      (abComp (H j.val (n + 2 * (k - j.val))) (f (k - j.val) n)))

/-- Composition of two series homotopies `(H₁ ∘ H₂)_k = ∑_{j=0}^k H₁_j ∘ H₂_{k-j}` of degree `2k+2`. -/
def seriesCompHomHom {M N P : MixedComplex} (H₁ : SeriesHomotopy N P) (H₂ : SeriesHomotopy M N)
    (k n : Nat) : AbHom (M.obj n) (P.obj (n + 2 * k + 2)) :=
  abFinSum (k + 1) (fun j =>
    let hdeg : (n + 2 * (k - j.val) + 1) + 2 * j.val + 1 = n + 2 * k + 2 :=
      congrArg (· + 1)
        ((Nat.add_right_comm (n + 2 * (k - j.val)) 1 (2 * j.val)).trans
          (congrArg (· + 1) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)))))))))
    abComp (abCast (F := P.obj) hdeg)
      (abComp (H₁ j.val (n + 2 * (k - j.val) + 1)) (H₂ (k - j.val) n)))

/-- Predicate that a series map `f` is an `S`-morphism of mixed complexes
(`b f_0 = f_0 b` and `b f_{k+1} - f_{k+1} b = f_k B - B f_k`). -/
def IsMixedMorphism {M N : MixedComplex} (f : SeriesMap M N) : Prop :=
  (∀ n : Nat, abComp (N.b n) (f 0 (n + 1)) = abComp (f 0 n) (M.b n)) ∧
  (∀ k : Nat,
    abComp (N.b (2 * k + 1))
      (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1)))) (f (k + 1) 0)) =
    abSub
      (abComp (abCast (F := N.obj) (Nat.add_comm 1 (2 * k))) (abComp (f k 1) (M.B 0)))
      (abComp (N.B (2 * k)) (abComp (abCast (F := N.obj) (Nat.zero_add (2 * k))) (f k 0)))) ∧
  (∀ k n : Nat,
    let hL : (n + 1) + 2 * (k + 1) = (n + 2 * (k + 1)) + 1 := Nat.add_right_comm n 1 (2 * (k + 1))
    let hR1 : (n + 2) + 2 * k = n + 2 * (k + 1) := Nat.add_right_comm n 2 (2 * k)
    let hR2 : (n + 1) + 2 * k + 1 = n + 2 * (k + 1) :=
      congrArg (· + 1) (Nat.add_right_comm n 1 (2 * k))
    abSub
      (abComp (N.b (n + 2 * (k + 1))) (abComp (abCast (F := N.obj) hL) (f (k + 1) (n + 1))))
      (abComp (f (k + 1) n) (M.b n)) =
    abSub
      (abComp (abCast (F := N.obj) hR1) (abComp (f k (n + 2)) (M.B (n + 1))))
      (abComp (abCast (F := N.obj) hR2) (abComp (N.B ((n + 1) + 2 * k)) (f k (n + 1)))))

/-- Predicate that `H` is an `S`-chain homotopy between `f` and `g` (`f - g = D H + H D`). -/
def IsMixedHomotopy {M N : MixedComplex} (f g : SeriesMap M N) (H : SeriesHomotopy M N) : Prop :=
  (abSub (f 0 0) (g 0 0) = abComp (N.b 0) (H 0 0)) ∧
  (∀ n : Nat,
    abSub (f 0 (n + 1)) (g 0 (n + 1)) =
      abAdd (abComp (N.b (n + 1)) (H 0 (n + 1))) (abComp (H 0 n) (M.b n))) ∧
  (∀ k : Nat,
    let h1 : 0 + 2 * (k + 1) = 2 * k + 2 := Nat.zero_add (2 * (k + 1))
    let h2 : 0 + 2 * (k + 1) + 1 = (2 * k + 2) + 1 := congrArg (· + 1) h1
    let h3 : 1 + 2 * k + 1 = 2 * k + 2 := congrArg (· + 1) (Nat.add_comm 1 (2 * k))
    let h4 : 0 + 2 * k + 1 = 2 * k + 1 := congrArg (· + 1) (Nat.zero_add (2 * k))
    abComp (abCast (F := N.obj) h1) (abSub (f (k + 1) 0) (g (k + 1) 0)) =
      abAdd
        (abComp (N.b (2 * k + 2)) (abComp (abCast (F := N.obj) h2) (H (k + 1) 0)))
        (abAdd
          (abComp (N.B (2 * k + 1)) (abComp (abCast (F := N.obj) h4) (H k 0)))
          (abComp (abCast (F := N.obj) h3) (abComp (H k 1) (M.B 0))))) ∧
  (∀ k n : Nat,
    let hL : (n + 1) + 2 * (k + 1) = n + 2 * k + 3 :=
      (Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl
    let h1 : (n + 1) + 2 * (k + 1) + 1 = (n + 2 * k + 3) + 1 := congrArg (· + 1) hL
    let h2 : n + 2 * (k + 1) + 1 = n + 2 * k + 3 := rfl
    let h3 : (n + 1) + 2 * k + 1 + 1 = n + 2 * k + 3 :=
      congrArg (· + 2) (Nat.add_right_comm n 1 (2 * k))
    let h4 : (n + 2) + 2 * k + 1 = n + 2 * k + 3 :=
      congrArg (· + 1) (Nat.add_right_comm n 2 (2 * k))
    abComp (abCast (F := N.obj) hL) (abSub (f (k + 1) (n + 1)) (g (k + 1) (n + 1))) =
      abAdd
        (abAdd
          (abComp (N.b (n + 2 * k + 3)) (abComp (abCast (F := N.obj) h1) (H (k + 1) (n + 1))))
          (abComp (abCast (F := N.obj) h2) (abComp (H (k + 1) n) (M.b n))))
        (abAdd
          (abComp (abCast (F := N.obj) h3) (abComp (N.B ((n + 1) + 2 * k + 1)) (H k (n + 1))))
          (abComp (abCast (F := N.obj) h4) (abComp (H k (n + 2)) (M.B (n + 1))))))

/-- Strong deformation retract of the underlying `b`-chain complexes of `M` and `N`. -/
structure ChainSDR (M N : MixedComplex) where
  p : (n : Nat) → AbHom (M.obj n) (N.obj n)
  i : (n : Nat) → AbHom (N.obj n) (M.obj n)
  h : (n : Nat) → AbHom (M.obj n) (M.obj (n + 1))
  p_b : ∀ n : Nat, abComp (N.b n) (p (n + 1)) = abComp (p n) (M.b n)
  i_b : ∀ n : Nat, abComp (M.b n) (i (n + 1)) = abComp (i n) (N.b n)
  p_i : ∀ n : Nat, abComp (p n) (i n) = abId (N.obj n)
  homotopy_zero : abSub (abId (M.obj 0)) (abComp (i 0) (p 0)) = abComp (M.b 0) (h 0)
  homotopy_succ : ∀ n : Nat,
    abSub (abId (M.obj (n + 1))) (abComp (i (n + 1)) (p (n + 1))) =
      abAdd (abComp (M.b (n + 1)) (h (n + 1))) (abComp (h n) (M.b n))
  p_h : ∀ n : Nat, abComp (p (n + 1)) (h n) = abZero (M.obj n) (N.obj (n + 1))
  h_i : ∀ n : Nat, abComp (h n) (i n) = abZero (N.obj n) (M.obj (n + 1))
  h_h : ∀ n : Nat, abComp (h (n + 1)) (h n) = abZero (M.obj n) (M.obj (n + 2))

/-- Iterated operator `(B_M ∘ h)^k : M_n → M_{n + 2k}` used in the Basic Perturbation Lemma. -/
def bplBhIter {M N : MixedComplex} (sdr : ChainSDR M N) :
    (k n : Nat) → AbHom (M.obj n) (M.obj (n + 2 * k))
  | 0, n => abId (M.obj n)
  | k + 1, n => abComp (M.B (n + 2 * k + 1)) (abComp (sdr.h (n + 2 * k)) (bplBhIter sdr k n))

/-- Explicit Basic Perturbation Lemma retraction series `p^∞_k = (-1)^k p ∘ (B_M ∘ h)^k`. -/
def bplRetract {M N : MixedComplex} (sdr : ChainSDR M N) : SeriesMap M N :=
  fun k n => abSign k (abComp (sdr.p (n + 2 * k)) (bplBhIter sdr k n))

/-- Degree-`n` chains of the negative cyclic complex `CC⁻_n(M) = ∏_{k ≥ 0} M_{n + 2k}`. -/
def NegCyclicChain (M : MixedComplex) (n : Nat) : Type :=
  (k : Nat) → (M.obj (n + 2 * k)).carrier

/-- Negative cyclic differential `D = b + u B : CC⁻_{n+1}(M) → CC⁻_n(M)`. -/
def negCyclicDiff (M : MixedComplex) (n : Nat) (x : NegCyclicChain M (n + 1)) :
    NegCyclicChain M n
  | 0 => (M.b n).toFun (x 0)
  | k' + 1 =>
    let bTerm := (M.b (n + 2 * (k' + 1))).toFun
      ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k' + 1)))).toFun (x (k' + 1)))
    let hB : (n + 1) + 2 * k' + 1 = n + 2 * (k' + 1) :=
      congrArg (· + 1) (Nat.add_right_comm n 1 (2 * k'))
    (M.obj (n + 2 * (k' + 1))).add bTerm
      ((abCast (F := M.obj) hB).toFun ((M.B ((n + 1) + 2 * k')).toFun (x k')))

/-- Finite sum of elements in an abelian group. -/
def abElemFinSum {A : Ab} : (m : Nat) → (Fin m → A.carrier) → A.carrier
  | 0, _ => A.zero
  | m + 1, g => A.add (abElemFinSum m (fun i => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩)

/-- Map `CC⁻_n(M) → CC⁻_n(N)` induced by a series map `f`. -/
def negCyclicMap {M N : MixedComplex} (f : SeriesMap M N) (n : Nat)
    (x : NegCyclicChain M n) : NegCyclicChain N n :=
  fun k => abElemFinSum (k + 1) (fun j =>
    (abCast (F := N.obj) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)))))))).toFun
      ((f j.val (n + 2 * (k - j.val))).toFun (x (k - j.val))))

/-- Degree-`+1` homotopy map `CC⁻_n(M) → CC⁻_{n+1}(N)` induced by a series homotopy `H`. -/
def negCyclicHomotopyMap {M N : MixedComplex} (H : SeriesHomotopy M N) (n : Nat)
    (x : NegCyclicChain M n) : NegCyclicChain N (n + 1) :=
  fun k => abElemFinSum (k + 1) (fun j =>
    let hdeg : (n + 2 * (k - j.val)) + 2 * j.val + 1 = (n + 1) + 2 * k :=
      (congrArg (· + 1) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)))))))).trans
        (Nat.add_right_comm n 1 (2 * k)).symm
    (abCast (F := N.obj) hdeg).toFun
      ((H j.val (n + 2 * (k - j.val))).toFun (x (k - j.val))))

/--
**Main Theorem (MathOverflow 323065 — Explicit Cyclic Alexander-Whitney Map):**

1. **Cyclic objects to mixed complexes & diagonal cyclic structure**:
   For every cyclic abelian group `X`, `(X.obj, cyclicBdry X, cyclicConnes X)`
   is a mixed complex; and for any two cyclic abelian groups `X, Y`, both the
   diagonal tensor product `(diagObj X Y, diagBdry X Y, diagConnes X Y)` and
   the total complex `(totObj X Y, totBdry X Y, totConnes X Y)` are mixed complexes.

2. **Simplicial Alexander-Whitney map & failure of strict `B`-commutation**:
   For any `X, Y : CyclicAb`, `alexWhitney X Y` is a chain map for the Hochschild
   boundary (`totBdry ∘ AW = AW ∘ diagBdry`), yet there exist cyclic abelian
   groups `X, Y` and `z ∈ (X ⊗ Y)_1` such that `AW_2 (B_× z) ≠ B_⊗ (AW_1 z)`.

3. **Explicit Homological Perturbation / Bauval `A_∞`-like extension**:
   For any mixed complexes `M, N`, any strong deformation retract `sdr : ChainSDR M N`,
   and any `S`-morphism `sh : SeriesMap N M` extending `sdr.i` (`sh 0 = sdr.i`),
   there exist an explicit `S`-morphism `aw : SeriesMap M N` extending `sdr.p`
   (`aw 0 = sdr.p`) and an explicit `S`-homotopy `H : SeriesHomotopy M M` such that:
   - `seriesComp aw sh = seriesId N` (exact left inverse);
   - `IsMixedHomotopy (seriesId M) (seriesComp sh aw) H`;
   - SDR side conditions: `seriesCompMapHom aw H = 0`, `seriesCompHomMap H sh = 0`,
     and `seriesCompHomHom H H = 0`;
   - **Closed-form first correction**: for every `n`,
     `aw 1 n = - p B_M h (id - i p) - p sh_1 p`;
   - **Strict-`B` collapse**: if `∀ k n, sh (k + 1) n = 0`, then
     `aw = bplRetract sdr` (`aw k n = (-1)^k p (B_M h)^k`);
   - **Negative cyclic SDR**: on `CC⁻`, `negCyclicMap aw` and `negCyclicMap sh`
     are chain maps with `negCyclicMap aw ∘ negCyclicMap sh = id` and
     `x - negCyclicMap sh (negCyclicMap aw x) = D (H_* x) + H_* (D x)`.
-/
theorem main :
    (∀ X : CyclicAb, IsMixedOps X.obj (cyclicBdry X) (cyclicConnes X)) ∧
    (∀ X Y : CyclicAb,
      IsMixedOps (diagObj X Y) (diagBdry X Y) (diagConnes X Y) ∧
      IsMixedOps (totObj X Y) (totBdry X Y) (totConnes X Y)) ∧
    (∀ (X Y : CyclicAb) (n : Nat),
      abComp (totBdry X Y n) (alexWhitney X Y (n + 1)) =
        abComp (alexWhitney X Y n) (diagBdry X Y n)) ∧
    (∃ (X Y : CyclicAb) (z : (diagObj X Y 1).carrier),
      (alexWhitney X Y 2).toFun ((diagConnes X Y 1).toFun z) ≠
        (totConnes X Y 1).toFun ((alexWhitney X Y 1).toFun z)) ∧
    (∀ (M N : MixedComplex) (sdr : ChainSDR M N) (sh : SeriesMap N M),
      IsMixedMorphism sh →
      (∀ n : Nat, sh 0 n = sdr.i n) →
      ∃ (aw : SeriesMap M N) (H : SeriesHomotopy M M),
        IsMixedMorphism aw ∧
        (∀ n : Nat, aw 0 n = sdr.p n) ∧
        seriesComp aw sh = seriesId N ∧
        IsMixedHomotopy (seriesId M) (seriesComp sh aw) H ∧
        (∀ k n : Nat, seriesCompMapHom aw H k n = abZero (M.obj n) (N.obj (n + 2 * k + 1))) ∧
        (∀ k n : Nat, seriesCompHomMap H sh k n = abZero (N.obj n) (M.obj (n + 2 * k + 1))) ∧
        (∀ k n : Nat, seriesCompHomHom H H k n = abZero (M.obj n) (M.obj (n + 2 * k + 2))) ∧
        (∀ n : Nat,
          aw 1 n =
            abSub
              (abNeg (abComp (sdr.p (n + 2))
                (abComp (M.B (n + 1))
                  (abComp (sdr.h n) (abSub (abId (M.obj n)) (abComp (sdr.i n) (sdr.p n)))))))
              (abComp (sdr.p (n + 2)) (abComp (sh 1 n) (sdr.p n)))) ∧
        ((∀ k n : Nat, sh (k + 1) n = abZero (N.obj n) (M.obj (n + 2 * (k + 1)))) →
          aw = bplRetract sdr) ∧
        (∀ (n : Nat) (x : NegCyclicChain M (n + 1)),
          negCyclicDiff N n (negCyclicMap aw (n + 1) x) =
            negCyclicMap aw n (negCyclicDiff M n x)) ∧
        (∀ (n : Nat) (y : NegCyclicChain N (n + 1)),
          negCyclicDiff M n (negCyclicMap sh (n + 1) y) =
            negCyclicMap sh n (negCyclicDiff N n y)) ∧
        (∀ (n : Nat) (y : NegCyclicChain N n),
          negCyclicMap aw n (negCyclicMap sh n y) = y) ∧
        (∀ (n : Nat) (x : NegCyclicChain M (n + 1)) (k : Nat),
          (M.obj ((n + 1) + 2 * k)).add (x k)
            ((M.obj ((n + 1) + 2 * k)).neg
              (negCyclicMap sh (n + 1) (negCyclicMap aw (n + 1) x) k)) =
          (M.obj ((n + 1) + 2 * k)).add
            (negCyclicDiff M (n + 1) (negCyclicHomotopyMap H (n + 1) x) k)
            (negCyclicHomotopyMap H n (negCyclicDiff M n x) k))) := by
  sorry

end OMA.S_mo_323065
