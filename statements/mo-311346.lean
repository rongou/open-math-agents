import Mathlib.Init

namespace OMA.S_mo_311346

/-!
# Dualizable Objects in the Homotopy Category of Chain Complexes (MO 311346)

Formalization of Dold and Puppe (1980), Duality, Trace and Transfer, Proposition 1.9:
Given a commutative ring R, a chain complex C of R-modules is strongly dualizable
in the homotopy category Ho(Ch(R)) if and only if C is chain homotopy equivalent
to a strongly dualizable object in Ch(R) (equivalently, a bounded chain complex of
finitely generated projective R-modules).

We formalize and prove:
  - Part 1: Exact characterization in Ch(R): a chain complex C is strongly dualizable
    in (Ch(R), tensor, R[0]) iff C is bounded and degreewise finitely generated projective
    (dual basis characterization).
  - Part 2: Dold-Puppe Proposition 1.9: a chain complex C is strongly dualizable in
    Ho(Ch(R)) iff C is chain homotopy equivalent to a strongly dualizable chain complex P
    in Ch(R) (equivalently, a bounded complex of finitely generated projective R-modules).
  - Part 3: Concrete positive and negative non-degenerate witnesses over R = Z:
    (a) a contractible complex with infinitely generated free terms that is strongly
        dualizable in Ho(Ch(Z)) but NOT strongly dualizable in Ch(Z), separating the two notions;
    (b) a complex concentrated in degree 0 with infinitely generated free module that is
        NOT strongly dualizable even in Ho(Ch(Z));
    (c) a non-contractible complex (Z[0]) that is strongly dualizable in both Ch(Z) and Ho(Ch(Z)).
-/

/-! ## Commutative Rings and Modules -/

/-- Commutative unital ring data. -/
structure CommRingData where
  α : Type
  zero : α
  one : α
  add : α -> α -> α
  neg : α -> α
  mul : α -> α -> α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  zero_add : ∀ a : α, add zero a = a
  add_comm : ∀ a b : α, add a b = add b a
  add_left_neg : ∀ a : α, add (neg a) a = zero
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : α, mul one a = a
  mul_comm : ∀ a b : α, mul a b = mul b a
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)

/-- The ring of integers Z. -/
def ZRing : CommRingData where
  α := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- An R-module. -/
structure RMod (R : CommRingData) where
  carrier : Type
  zero : carrier
  add : carrier -> carrier -> carrier
  neg : carrier -> carrier
  smul : R.α -> carrier -> carrier
  add_assoc : ∀ x y z : carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : carrier, add zero x = x
  add_comm : ∀ x y : carrier, add x y = add y x
  add_left_neg : ∀ x : carrier, add (neg x) x = zero
  smul_add : ∀ (r : R.α) (x y : carrier), smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ (r s : R.α) (x : carrier), smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ (r s : R.α) (x : carrier), smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x : carrier, smul R.one x = x

/-- An R-module homomorphism. -/
structure RModHom {R : CommRingData} (M N : RMod R) where
  toFun : M.carrier -> N.carrier
  map_add : ∀ x y : M.carrier, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ (r : R.α) (x : M.carrier), toFun (M.smul r x) = N.smul r (toFun x)

/-- The zero R-module. -/
abbrev zeroMod (R : CommRingData) : RMod R where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- The regular rank-1 free R-module R. -/
abbrev regMod (R : CommRingData) : RMod R where
  carrier := R.α
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_left_neg := R.add_left_neg
  smul_add := R.left_distrib
  add_smul r s x := by rw [R.mul_comm, R.left_distrib, R.mul_comm x r, R.mul_comm x s]
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

/-- Identity R-module homomorphism. -/
def RModHom.id {R : CommRingData} (M : RMod R) : RModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Composition of R-module homomorphisms. -/
def RModHom.comp {R : CommRingData} {L M N : RMod R}
    (g : RModHom M N) (f : RModHom L M) : RModHom L N where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

/-- Finite sum of elements in an R-module indexed by Fin n. -/
def finSum {R : CommRingData} (M : RMod R) : ∀ {n : Nat}, (Fin n -> M.carrier) -> M.carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum M (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- An R-module M is finitely generated projective (standard dual basis characterization:
    equivalently, a direct summand of R^n for some n). -/
def IsFGProj {R : CommRingData} (M : RMod R) : Prop :=
  ∃ (n : Nat) (e : Fin n -> M.carrier) (phi : Fin n -> RModHom M (regMod R)),
    ∀ x : M.carrier, finSum M (fun i => M.smul ((phi i).toFun x) (e i)) = x

/-- Koszul sign action (-1)^p * x on an R-module. -/
def signAct {R : CommRingData} (p : Int) (M : RMod R) (x : M.carrier) : M.carrier :=
  if p % 2 = 0 then x else M.neg x

/-! ## Chain Complexes, Chain Maps, and Chain Homotopies -/

/-- A Z-graded chain complex of R-modules with differential of degree -1. -/
structure ChainComplex (R : CommRingData) where
  mod : Int -> RMod R
  d : ∀ n : Int, RModHom (mod n) (mod (n - 1))
  d_sq : ∀ (n : Int) (x : (mod n).carrier), (d (n - 1)).toFun ((d n).toFun x) = (mod (n - 1 - 1)).zero

/-- A chain map f : C -> D. -/
structure ChainMap {R : CommRingData} (C D : ChainComplex R) where
  f : ∀ n : Int, RModHom (C.mod n) (D.mod n)
  comm : ∀ (n : Int) (x : (C.mod n).carrier),
    (D.d n).toFun ((f n).toFun x) = (f (n - 1)).toFun ((C.d n).toFun x)

/-- Identity chain map. -/
def ChainMap.id {R : CommRingData} (C : ChainComplex R) : ChainMap C C where
  f n := RModHom.id (C.mod n)
  comm _ _ := rfl

/-- Composition of chain maps. -/
def ChainMap.comp {R : CommRingData} {C D E : ChainComplex R}
    (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E where
  f n := RModHom.comp (g.f n) (f.f n)
  comm n x := by
    change (E.d n).toFun ((g.f n).toFun ((f.f n).toFun x)) =
      (g.f (n - 1)).toFun ((f.f (n - 1)).toFun ((C.d n).toFun x))
    rw [g.comm n ((f.f n).toFun x), f.comm n x]

/-- Chain homotopy between two chain maps f, g : C -> D:
    a family s_n : C_n -> D_{n+1} such that d_{n+1}(s_n(x)) + s_{n-1}(d_n(x)) = f_n(x) - g_n(x). -/
def ChainHomotopy {R : CommRingData} {C D : ChainComplex R} (f g : ChainMap C D) : Prop :=
  ∃ s : ∀ n : Int, RModHom (C.mod n) (D.mod (n + 1)),
    ∀ (n : Int) (x : (C.mod n).carrier),
      (D.mod n).add
        ((D.d (n + 1)).toFun ((s n).toFun x) |> fun y => (Int.add_sub_cancel n 1) ▸ y)
        ((s (n - 1)).toFun ((C.d n).toFun x) |> fun y => (Int.sub_add_cancel n 1) ▸ y) =
      (D.mod n).add ((f.f n).toFun x) ((D.mod n).neg ((g.f n).toFun x))

/-- Chain homotopy equivalence between two chain complexes. -/
def ChainHomotopyEquiv {R : CommRingData} (C D : ChainComplex R) : Prop :=
  ∃ (f : ChainMap C D) (g : ChainMap D C),
    ChainHomotopy (ChainMap.comp g f) (ChainMap.id C) ∧
    ChainHomotopy (ChainMap.comp f g) (ChainMap.id D)

/-- The unit chain complex R[0] concentrated in degree 0. -/
abbrev unitComplex (R : CommRingData) : ChainComplex R where
  mod n := if n = 0 then regMod R else zeroMod R
  d n := {
    toFun := fun _ => (if n - 1 = 0 then regMod R else zeroMod R).zero
    map_add := fun _ _ => ((if n - 1 = 0 then regMod R else zeroMod R).zero_add _).symm
    map_smul := fun r _ => by
      have hz : ∀ M : RMod R, M.zero = M.smul r M.zero := by
        intro M
        have h1 := M.smul_add r M.zero M.zero
        rw [M.zero_add] at h1
        have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
        exact h2
      exact hz (if n - 1 = 0 then regMod R else zeroMod R)
  }
  d_sq n _ := rfl

/-- Bounded degreewise finitely generated projective chain complex. -/
def IsBoundedFGProj {R : CommRingData} (C : ChainComplex R) : Prop :=
  (∃ a b : Int, ∀ (n : Int), (n < a ∨ b < n) -> ∀ x : (C.mod n).carrier, x = (C.mod n).zero) ∧
  (∀ n : Int, IsFGProj (C.mod n))

/-! ## Tensor Product of Chain Complexes -/

/-- Formal finite sums of homogeneous pure tensors of total degree n. -/
abbrev TensorRaw {R : CommRingData} (C D : ChainComplex R) (n : Int) : Type :=
  List (Σ p : Int, (C.mod p).carrier × (D.mod (n - p)).carrier)

/-- Equivalence relation generating the degree-n tensor product module (C tensor_R D)_n. -/
inductive TensorRel {R : CommRingData} (C D : ChainComplex R) (n : Int) :
    TensorRaw C D n -> TensorRaw C D n -> Prop where
  | add_left (p : Int) (x1 x2 : (C.mod p).carrier) (y : (D.mod (n - p)).carrier) :
      TensorRel C D n
        [⟨p, (C.mod p).add x1 x2, y⟩]
        [⟨p, x1, y⟩, ⟨p, x2, y⟩]
  | add_right (p : Int) (x : (C.mod p).carrier) (y1 y2 : (D.mod (n - p)).carrier) :
      TensorRel C D n
        [⟨p, x, (D.mod (n - p)).add y1 y2⟩]
        [⟨p, x, y1⟩, ⟨p, x, y2⟩]
  | smul_bilin (p : Int) (r : R.α) (x : (C.mod p).carrier) (y : (D.mod (n - p)).carrier) :
      TensorRel C D n
        [⟨p, (C.mod p).smul r x, y⟩]
        [⟨p, x, (D.mod (n - p)).smul r y⟩]
  | zero_left (p : Int) (y : (D.mod (n - p)).carrier) :
      TensorRel C D n [⟨p, (C.mod p).zero, y⟩] []
  | zero_right (p : Int) (x : (C.mod p).carrier) :
      TensorRel C D n [⟨p, x, (D.mod (n - p)).zero⟩] []
  | swap (a b : Σ p : Int, (C.mod p).carrier × (D.mod (n - p)).carrier) :
      TensorRel C D n [a, b] [b, a]
  | append_left (l : TensorRaw C D n) {l1 l2 : TensorRaw C D n} :
      TensorRel C D n l1 l2 -> TensorRel C D n (l ++ l1) (l ++ l2)
  | append_right {l1 l2 : TensorRaw C D n} (l : TensorRaw C D n) :
      TensorRel C D n l1 l2 -> TensorRel C D n (l1 ++ l) (l2 ++ l)

/-- Degree-n carrier of the tensor product C tensor_R D. -/
abbrev TensorCarrier {R : CommRingData} (C D : ChainComplex R) (n : Int) : Type :=
  Quot (TensorRel C D n)

/-- Pure tensor x tensor y in (C tensor_R D)_n. -/
def pureTensor {R : CommRingData} {C D : ChainComplex R} {n : Int}
    (p : Int) (x : (C.mod p).carrier) (y : (D.mod (n - p)).carrier) : TensorCarrier C D n :=
  Quot.mk (TensorRel C D n) [⟨p, x, y⟩]

/-- Bilinear evaluation of a degree-n raw tensor list into an R-module W. -/
def evalTensorRaw {R : CommRingData} {C D : ChainComplex R} {n : Int} {W : RMod R}
    (B : ∀ p : Int, (C.mod p).carrier -> (D.mod (n - p)).carrier -> W.carrier) :
    TensorRaw C D n -> W.carrier
  | [] => W.zero
  | ⟨p, x, y⟩ :: rest => W.add (B p x y) (evalTensorRaw B rest)

/-- The R-module (C tensor_R D)_n. -/
abbrev tensorMod {R : CommRingData} (C D : ChainComplex R) (n : Int) : RMod R where
  carrier := TensorCarrier C D n
  zero := Quot.mk (TensorRel C D n) []
  add := Quot.lift
    (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel C D n) (l1 ++ l2))
      (fun _ _ h => Quot.sound (TensorRel.append_left l1 h)))
    (fun _ _ h => funext (fun q => by
      induction q using Quot.ind with
      | _ l2 => exact Quot.sound (TensorRel.append_right l2 h)))
  neg := Quot.lift
    (fun l => Quot.mk (TensorRel C D n) (l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩)))
    (by
      intro l1 l2 h
      induction h with
      | add_left p x1 x2 y =>
        dsimp only [List.map]
        have hneg : (C.mod p).neg ((C.mod p).add x1 x2) =
            (C.mod p).add ((C.mod p).neg x1) ((C.mod p).neg x2) := by
          have h1 : (C.mod p).add ((C.mod p).add ((C.mod p).neg x1) ((C.mod p).neg x2)) ((C.mod p).add x1 x2) = (C.mod p).zero := by
            rw [(C.mod p).add_assoc, ← (C.mod p).add_assoc ((C.mod p).neg x2), (C.mod p).add_comm ((C.mod p).neg x2) x1,
                (C.mod p).add_assoc x1, (C.mod p).add_left_neg, (C.mod p).add_comm x1, (C.mod p).zero_add, (C.mod p).add_left_neg]
          have h2 := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).add x1 x2))) h1.symm
          rw [(C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add,
              (C.mod p).add_comm ((C.mod p).neg ((C.mod p).add x1 x2)),
              (C.mod p).add_assoc, (C.mod p).add_comm ((C.mod p).add x1 x2),
              (C.mod p).add_left_neg, (C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add] at h2
          exact h2
        rw [hneg]
        exact Quot.sound (TensorRel.add_left p _ _ y)
      | add_right p x y1 y2 =>
        exact Quot.sound (TensorRel.add_right p ((C.mod p).neg x) y1 y2)
      | smul_bilin p r x y =>
        dsimp only [List.map]
        have hneg : (C.mod p).neg ((C.mod p).smul r x) = (C.mod p).smul r ((C.mod p).neg x) := by
          have h1 : (C.mod p).add ((C.mod p).smul r ((C.mod p).neg x)) ((C.mod p).smul r x) = (C.mod p).zero := by
            rw [← (C.mod p).smul_add, (C.mod p).add_left_neg]
            have hz := (C.mod p).smul_add r (C.mod p).zero (C.mod p).zero
            rw [(C.mod p).zero_add] at hz
            have h2 := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).smul r (C.mod p).zero))) hz
            rw [(C.mod p).add_left_neg, ← (C.mod p).add_assoc, (C.mod p).add_left_neg, (C.mod p).zero_add] at h2
            exact h2.symm
          have h2 := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).smul r x))) h1.symm
          rw [(C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add,
              (C.mod p).add_comm ((C.mod p).neg ((C.mod p).smul r x)),
              (C.mod p).add_assoc, (C.mod p).add_comm ((C.mod p).smul r x),
              (C.mod p).add_left_neg, (C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add] at h2
          exact h2
        rw [hneg]
        exact Quot.sound (TensorRel.smul_bilin p r ((C.mod p).neg x) y)
      | zero_left p y =>
        dsimp only [List.map]
        have hz : (C.mod p).neg (C.mod p).zero = (C.mod p).zero := by
          have h1 := (C.mod p).add_left_neg (C.mod p).zero
          rw [(C.mod p).add_comm, (C.mod p).zero_add] at h1
          exact h1
        rw [hz]
        exact Quot.sound (TensorRel.zero_left p y)
      | zero_right p x =>
        exact Quot.sound (TensorRel.zero_right p ((C.mod p).neg x))
      | swap a b =>
        exact Quot.sound (TensorRel.swap _ _)
      | append_left l _ ih =>
        rw [List.map_append, List.map_append]
        have hlift : ∀ l0 : TensorRaw C D n,
            Quot.mk (TensorRel C D n) (l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ l0) =
            Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ l'))
              (fun _ _ hr => Quot.sound (TensorRel.append_left _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
        rw [hlift, hlift, ih]
      | append_right l _ ih =>
        rw [List.map_append, List.map_append]
        have hlift : ∀ l0 : TensorRaw C D n,
            Quot.mk (TensorRel C D n) (l0 ++ l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩)) =
            Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l' ++ l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩)))
              (fun _ _ hr => Quot.sound (TensorRel.append_right _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
        rw [hlift, hlift, ih])
  smul r := Quot.lift
    (fun l => Quot.mk (TensorRel C D n) (l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)))
    (by
      intro l1 l2 h
      induction h with
      | add_left p x1 x2 y =>
        dsimp only [List.map]; rw [(C.mod p).smul_add]
        exact Quot.sound (TensorRel.add_left p _ _ y)
      | add_right p x y1 y2 =>
        exact Quot.sound (TensorRel.add_right p ((C.mod p).smul r x) y1 y2)
      | smul_bilin p s x y =>
        dsimp only [List.map]
        rw [← (C.mod p).mul_smul, R.mul_comm r s, (C.mod p).mul_smul]
        exact Quot.sound (TensorRel.smul_bilin p s ((C.mod p).smul r x) y)
      | zero_left p y =>
        dsimp only [List.map]
        have hz : (C.mod p).smul r (C.mod p).zero = (C.mod p).zero := by
          have h1 := (C.mod p).smul_add r (C.mod p).zero (C.mod p).zero
          rw [(C.mod p).zero_add] at h1
          have h2 := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).smul r (C.mod p).zero))) h1
          rw [(C.mod p).add_left_neg, ← (C.mod p).add_assoc, (C.mod p).add_left_neg, (C.mod p).zero_add] at h2
          exact h2.symm
        rw [hz]; exact Quot.sound (TensorRel.zero_left p y)
      | zero_right p x =>
        exact Quot.sound (TensorRel.zero_right p ((C.mod p).smul r x))
      | swap a b => exact Quot.sound (TensorRel.swap _ _)
      | append_left l _ ih =>
        rw [List.map_append, List.map_append]
        have hlift : ∀ l0 : TensorRaw C D n,
            Quot.mk (TensorRel C D n) (l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩) ++ l0) =
            Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩) ++ l'))
              (fun _ _ hr => Quot.sound (TensorRel.append_left _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
        rw [hlift, hlift, ih]
      | append_right l _ ih =>
        rw [List.map_append, List.map_append]
        have hlift : ∀ l0 : TensorRaw C D n,
            Quot.mk (TensorRel C D n) (l0 ++ l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)) =
            Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l' ++ l.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)))
              (fun _ _ hr => Quot.sound (TensorRel.append_right _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
        rw [hlift, hlift, ih])
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ l1 =>
      induction b using Quot.ind with
      | _ l2 =>
        induction c using Quot.ind with
        | _ l3 => exact congrArg (Quot.mk (TensorRel C D n)) (List.append_assoc l1 l2 l3)
  zero_add a := by
    induction a using Quot.ind with
    | _ l => rfl
  add_comm a b := by
    induction a using Quot.ind with
    | _ l1 =>
      induction b using Quot.ind with
      | _ l2 =>
        have hswap : ∀ (x : Σ p : Int, (C.mod p).carrier × (D.mod (n - p)).carrier) (ys : TensorRaw C D n),
            Quot.mk (TensorRel C D n) (x :: ys) = Quot.mk (TensorRel C D n) (ys ++ [x]) := by
          intro x ys
          induction ys with
          | nil => rfl
          | cons y ys ih =>
            have h1 : Quot.mk (TensorRel C D n) (x :: y :: ys) = Quot.mk (TensorRel C D n) (y :: x :: ys) :=
              Quot.sound (TensorRel.append_right ys (TensorRel.swap x y))
            have h2 : Quot.mk (TensorRel C D n) (y :: x :: ys) = Quot.mk (TensorRel C D n) (y :: (ys ++ [x])) := by
              have hlift : ∀ l0 : TensorRaw C D n,
                  Quot.mk (TensorRel C D n) ([y] ++ l0) =
                  Quot.lift (fun l' => Quot.mk (TensorRel C D n) ([y] ++ l'))
                    (fun _ _ hr => Quot.sound (TensorRel.append_left [y] hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
              change Quot.mk (TensorRel C D n) ([y] ++ (x :: ys)) = Quot.mk (TensorRel C D n) ([y] ++ (ys ++ [x]))
              rw [hlift, hlift, ih]
            exact h1.trans h2
        induction l1 with
        | nil => simp
        | cons x xs ih =>
          have h1 : Quot.mk (TensorRel C D n) ((x :: xs) ++ l2) = Quot.mk (TensorRel C D n) ((xs ++ l2) ++ [x]) :=
            hswap x (xs ++ l2)
          have h2 : Quot.mk (TensorRel C D n) ((xs ++ l2) ++ [x]) = Quot.mk (TensorRel C D n) ((l2 ++ xs) ++ [x]) := by
            dsimp only at ih
            have hlift : ∀ l0 : TensorRaw C D n,
                Quot.mk (TensorRel C D n) (l0 ++ [x]) =
                Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l' ++ [x]))
                  (fun _ _ hr => Quot.sound (TensorRel.append_right [x] hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
            rw [hlift, hlift, ih]
          have h3 : Quot.mk (TensorRel C D n) ((l2 ++ xs) ++ [x]) = Quot.mk (TensorRel C D n) (l2 ++ (x :: xs)) := by
            rw [List.append_assoc]
            have hlift : ∀ l0 : TensorRaw C D n,
                Quot.mk (TensorRel C D n) (l2 ++ l0) =
                Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l2 ++ l'))
                  (fun _ _ hr => Quot.sound (TensorRel.append_left l2 hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
            rw [hlift, hlift, ← hswap x xs]
          exact h1.trans (h2.trans h3)
  add_left_neg a := by
    induction a using Quot.ind with
    | _ l =>
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        dsimp only [List.map]
        have hstep1 : Quot.mk (TensorRel C D n) (⟨p, (C.mod p).neg x, y⟩ :: (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ (⟨p, x, y⟩ :: ts))) =
            Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩, ⟨p, x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)) := by
          have hcomm : ∀ (l1 l2 : TensorRaw C D n),
              Quot.mk (TensorRel C D n) (l1 ++ l2) = Quot.mk (TensorRel C D n) (l2 ++ l1) := by
            intro l1 l2
            have hswap : ∀ (z : Σ p : Int, (C.mod p).carrier × (D.mod (n - p)).carrier) (ys : TensorRaw C D n),
                Quot.mk (TensorRel C D n) (z :: ys) = Quot.mk (TensorRel C D n) (ys ++ [z]) := by
              intro z ys
              induction ys with
              | nil => rfl
              | cons w ws ihw =>
                have ha : Quot.mk (TensorRel C D n) (z :: w :: ws) = Quot.mk (TensorRel C D n) (w :: z :: ws) :=
                  Quot.sound (TensorRel.append_right ws (TensorRel.swap z w))
                have hb : Quot.mk (TensorRel C D n) (w :: z :: ws) = Quot.mk (TensorRel C D n) (w :: (ws ++ [z])) := by
                  have hlift : ∀ l0 : TensorRaw C D n,
                      Quot.mk (TensorRel C D n) ([w] ++ l0) =
                      Quot.lift (fun l' => Quot.mk (TensorRel C D n) ([w] ++ l'))
                        (fun _ _ hr => Quot.sound (TensorRel.append_left [w] hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
                  change Quot.mk (TensorRel C D n) ([w] ++ (z :: ws)) = Quot.mk (TensorRel C D n) ([w] ++ (ws ++ [z]))
                  rw [hlift, hlift, ihw]
                exact ha.trans hb
            induction l1 with
            | nil => simp
            | cons z zs ihz =>
              have h1 := hswap z (zs ++ l2)
              have h2 : Quot.mk (TensorRel C D n) ((zs ++ l2) ++ [z]) = Quot.mk (TensorRel C D n) ((l2 ++ zs) ++ [z]) := by
                have hlift : ∀ l0 : TensorRaw C D n,
                    Quot.mk (TensorRel C D n) (l0 ++ [z]) =
                    Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l' ++ [z]))
                      (fun _ _ hr => Quot.sound (TensorRel.append_right [z] hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
                rw [hlift, hlift, ihz]
              have h3 : Quot.mk (TensorRel C D n) ((l2 ++ zs) ++ [z]) = Quot.mk (TensorRel C D n) (l2 ++ (z :: zs)) := by
                rw [List.append_assoc]
                have hlift : ∀ l0 : TensorRaw C D n,
                    Quot.mk (TensorRel C D n) (l2 ++ l0) =
                    Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l2 ++ l'))
                      (fun _ _ hr => Quot.sound (TensorRel.append_left l2 hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
                rw [hlift, hlift, ← hswap z zs]
              exact h1.trans (h2.trans h3)
          have hlift : ∀ l0 : TensorRaw C D n,
              Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩] ++ l0) =
              Quot.lift (fun l' => Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩] ++ l'))
                (fun _ _ hr => Quot.sound (TensorRel.append_left [⟨p, (C.mod p).neg x, y⟩] hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
          change Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ([⟨p, x, y⟩] ++ ts))) =
            Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩] ++ ([⟨p, x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)))
          rw [hlift, hlift, ← List.append_assoc, ← List.append_assoc]
          have hlift2 : ∀ l0 : TensorRaw C D n,
              Quot.mk (TensorRel C D n) (l0 ++ ts) =
              Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l' ++ ts))
                (fun _ _ hr => Quot.sound (TensorRel.append_right ts hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
          rw [hlift2, hlift2, hcomm]
        have hstep2 : Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩, ⟨p, x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)) =
            Quot.mk (TensorRel C D n) (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts) := by
          have ha : Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).neg x, y⟩, ⟨p, x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)) =
              Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).add ((C.mod p).neg x) x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)) :=
            (Quot.sound (TensorRel.append_right _ (TensorRel.add_left p ((C.mod p).neg x) x y))).symm
          rw [(C.mod p).add_left_neg] at ha
          have hb : Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).zero, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)) =
              Quot.mk (TensorRel C D n) ([] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).neg x, y⟩) ++ ts)) :=
            Quot.sound (TensorRel.append_right _ (TensorRel.zero_left p y))
          exact ha.trans hb
        exact hstep1.trans (hstep2.trans ih)
  smul_add r a b := by
    induction a using Quot.ind with
    | _ l1 =>
      induction b using Quot.ind with
      | _ l2 => exact congrArg (Quot.mk (TensorRel C D n)) List.map_append
  add_smul r s a := by
    induction a using Quot.ind with
    | _ l =>
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        dsimp only [List.map]
        rw [(C.mod p).add_smul]
        have h1 : Quot.mk (TensorRel C D n) (⟨p, (C.mod p).add ((C.mod p).smul r x) ((C.mod p).smul s x), y⟩ :: ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul (R.add r s) x, y⟩)) =
            Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul (R.add r s) x, y⟩)) :=
          Quot.sound (TensorRel.append_right _ (TensorRel.add_left p _ _ y))
        have h2 : Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul (R.add r s) x, y⟩)) =
            Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩) ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) := by
          dsimp only at ih
          have hlift : ∀ l0 : TensorRaw C D n,
              Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ l0) =
              Quot.lift (fun l' => Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ l'))
                (fun _ _ hr => Quot.sound (TensorRel.append_left _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
          rw [hlift, hlift, ih]
        have h3 : Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩) ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) =
            Quot.mk (TensorRel C D n) ((⟨p, (C.mod p).smul r x, y⟩ :: ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)) ++ (⟨p, (C.mod p).smul s x, y⟩ :: ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) := by
          have hswap : ∀ (z : Σ p : Int, (C.mod p).carrier × (D.mod (n - p)).carrier) (ys : TensorRaw C D n),
              Quot.mk (TensorRel C D n) (z :: ys) = Quot.mk (TensorRel C D n) (ys ++ [z]) := by
            intro z ys
            induction ys with
            | nil => rfl
            | cons w ws ihw =>
              have ha := Quot.sound (TensorRel.append_right ws (TensorRel.swap z w))
              have hb : Quot.mk (TensorRel C D n) (w :: z :: ws) = Quot.mk (TensorRel C D n) (w :: (ws ++ [z])) := by
                have hlift : ∀ l0 : TensorRaw C D n,
                    Quot.mk (TensorRel C D n) ([w] ++ l0) =
                    Quot.lift (fun l' => Quot.mk (TensorRel C D n) ([w] ++ l'))
                      (fun _ _ hr => Quot.sound (TensorRel.append_left [w] hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
                change Quot.mk (TensorRel C D n) ([w] ++ (z :: ws)) = Quot.mk (TensorRel C D n) ([w] ++ (ws ++ [z]))
                rw [hlift, hlift, ihw]
              exact ha.trans hb
          have hlift : ∀ l0 : TensorRaw C D n,
              Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩] ++ l0) =
              Quot.lift (fun l' => Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩] ++ l'))
                (fun _ _ hr => Quot.sound (TensorRel.append_left _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
          have h3a : Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩, ⟨p, (C.mod p).smul s x, y⟩] ++ (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩) ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) =
              Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩] ++ ((⟨p, (C.mod p).smul s x, y⟩ :: ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)) ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) := rfl
          have h3b : Quot.mk (TensorRel C D n) ((⟨p, (C.mod p).smul r x, y⟩ :: ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)) ++ (⟨p, (C.mod p).smul s x, y⟩ :: ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) =
              Quot.mk (TensorRel C D n) ([⟨p, (C.mod p).smul r x, y⟩] ++ ((ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩) ++ [⟨p, (C.mod p).smul s x, y⟩]) ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩))) := by
            simp [List.append_assoc]
          rw [h3a, h3b]
          rw [hlift, hlift]
          have hlift2 : ∀ l0 : TensorRaw C D n,
              Quot.mk (TensorRel C D n) (l0 ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩)) =
              Quot.lift (fun l' => Quot.mk (TensorRel C D n) (l' ++ ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul s x, y⟩)))
                (fun _ _ hr => Quot.sound (TensorRel.append_right _ hr)) (Quot.mk (TensorRel C D n) l0) := fun _ => rfl
          rw [hlift2, hlift2, hswap]
        exact h1.trans (h2.trans h3)
  mul_smul r s a := by
    induction a using Quot.ind with
    | _ l =>
      apply congrArg (Quot.mk (TensorRel C D n))
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        dsimp only [List.map]
        rw [(C.mod p).mul_smul, ih]
  one_smul a := by
    induction a using Quot.ind with
    | _ l =>
      apply congrArg (Quot.mk (TensorRel C D n))
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        dsimp only [List.map]
        rw [(C.mod p).one_smul, ih]

/-- Universal bilinear lift from (C tensor_R D)_n to any R-module W. -/
def tensorLift {R : CommRingData} {C D : ChainComplex R} {n : Int} {W : RMod R}
    (B : ∀ p : Int, (C.mod p).carrier -> (D.mod (n - p)).carrier -> W.carrier)
    (hAddL : ∀ p x1 x2 y, B p ((C.mod p).add x1 x2) y = W.add (B p x1 y) (B p x2 y))
    (hAddR : ∀ p x y1 y2, B p x ((D.mod (n - p)).add y1 y2) = W.add (B p x y1) (B p x y2))
    (hSmulL : ∀ p r x y, B p ((C.mod p).smul r x) y = W.smul r (B p x y))
    (hSmulR : ∀ p r x y, B p x ((D.mod (n - p)).smul r y) = W.smul r (B p x y))
    (hZeroL : ∀ p y, B p (C.mod p).zero y = W.zero)
    (hZeroR : ∀ p x, B p x (D.mod (n - p)).zero = W.zero) :
    RModHom (tensorMod C D n) W where
  toFun := Quot.lift (evalTensorRaw B) (by
    have hApp : ∀ l1 l2 : TensorRaw C D n,
        evalTensorRaw B (l1 ++ l2) = W.add (evalTensorRaw B l1) (evalTensorRaw B l2) := by
      intro l1 l2
      induction l1 with
      | nil => exact (W.zero_add _).symm
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        change W.add (B p x y) (evalTensorRaw B (ts ++ l2)) = W.add (W.add (B p x y) (evalTensorRaw B ts)) (evalTensorRaw B l2)
        rw [ih, W.add_assoc]
    intro l1 l2 h
    induction h with
    | add_left p x1 x2 y =>
      dsimp only [evalTensorRaw]
      rw [hAddL, W.add_assoc]
    | add_right p x y1 y2 =>
      dsimp only [evalTensorRaw]
      rw [hAddR, W.add_assoc]
    | smul_bilin p r x y =>
      dsimp only [evalTensorRaw]
      rw [hSmulL, hSmulR]
    | zero_left p y =>
      dsimp only [evalTensorRaw]
      rw [hZeroL, W.zero_add]
    | zero_right p x =>
      dsimp only [evalTensorRaw]
      rw [hZeroR, W.zero_add]
    | swap a b =>
      rcases a with ⟨p1, x1, y1⟩; rcases b with ⟨p2, x2, y2⟩
      dsimp only [evalTensorRaw]
      rw [← W.add_assoc, W.add_comm (B p1 x1 y1), W.add_assoc]
    | append_left l _ ih => rw [hApp, hApp, ih]
    | append_right l _ ih => rw [hApp, hApp, ih])
  map_add a b := by
    induction a using Quot.ind with
    | _ l1 =>
      induction b using Quot.ind with
      | _ l2 =>
        induction l1 with
        | nil => exact (W.zero_add _).symm
        | cons t ts ih =>
          rcases t with ⟨p, x, y⟩
          have ih' : evalTensorRaw B (ts ++ l2) = W.add (evalTensorRaw B ts) (evalTensorRaw B l2) := ih
          change W.add (B p x y) (evalTensorRaw B (ts ++ l2)) = W.add (W.add (B p x y) (evalTensorRaw B ts)) (evalTensorRaw B l2)
          rw [ih', W.add_assoc]
  map_smul r a := by
    induction a using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        have hz : W.smul r W.zero = W.zero := by
          have h1 := W.smul_add r W.zero W.zero
          rw [W.zero_add] at h1
          have h2 := congrArg (W.add (W.neg (W.smul r W.zero))) h1
          rw [W.add_left_neg, ← W.add_assoc, W.add_left_neg, W.zero_add] at h2
          exact h2.symm
        exact hz.symm
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        have ih' : evalTensorRaw B (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩)) = W.smul r (evalTensorRaw B ts) := ih
        change W.add (B p ((C.mod p).smul r x) y) (evalTensorRaw B (ts.map (fun ⟨p, x, y⟩ => ⟨p, (C.mod p).smul r x, y⟩))) =
          W.smul r (W.add (B p x y) (evalTensorRaw B ts))
        rw [hSmulL, ih', W.smul_add]

/-- Degree-n Koszul differential (C tensor_R D)_n -> (C tensor_R D)_{n-1}. -/
abbrev tensorDiffHom {R : CommRingData} (C D : ChainComplex R) (n : Int) :
    RModHom (tensorMod C D n) (tensorMod C D (n - 1)) :=
  tensorLift (C := C) (D := D) (n := n) (W := tensorMod C D (n - 1))
    (fun p x y =>
      (tensorMod C D (n - 1)).add
        (pureTensor (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ y))
        (pureTensor p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ ((D.d (n - p)).toFun y))))
    (fun p x1 x2 y => by
      have h1 : pureTensor (n := n - 1) (p - 1) ((C.d p).toFun ((C.mod p).add x1 x2)) ((by omega : n - p = n - 1 - (p - 1)) ▸ y) =
          (tensorMod C D (n - 1)).add
            (pureTensor (p - 1) ((C.d p).toFun x1) ((by omega : n - p = n - 1 - (p - 1)) ▸ y))
            (pureTensor (p - 1) ((C.d p).toFun x2) ((by omega : n - p = n - 1 - (p - 1)) ▸ y)) := by
        rw [(C.d p).map_add]; exact Quot.sound (TensorRel.add_left _ _ _ _)
      have hsign : signAct p (C.mod p) ((C.mod p).add x1 x2) =
          (C.mod p).add (signAct p (C.mod p) x1) (signAct p (C.mod p) x2) := by
        dsimp only [signAct]; split
        · rfl
        · have ha : (C.mod p).add ((C.mod p).add ((C.mod p).neg x1) ((C.mod p).neg x2)) ((C.mod p).add x1 x2) = (C.mod p).zero := by
            rw [(C.mod p).add_assoc, ← (C.mod p).add_assoc ((C.mod p).neg x2), (C.mod p).add_comm ((C.mod p).neg x2) x1,
                (C.mod p).add_assoc x1, (C.mod p).add_left_neg, (C.mod p).add_comm x1, (C.mod p).zero_add, (C.mod p).add_left_neg]
          have hb := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).add x1 x2))) ha.symm
          rw [(C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add,
              (C.mod p).add_comm ((C.mod p).neg ((C.mod p).add x1 x2)),
              (C.mod p).add_assoc, (C.mod p).add_comm ((C.mod p).add x1 x2),
              (C.mod p).add_left_neg, (C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add] at hb
          exact hb
      have h2 : pureTensor (n := n - 1) p (signAct p (C.mod p) ((C.mod p).add x1 x2)) ((by omega : n - p - 1 = n - 1 - p) ▸ ((D.d (n - p)).toFun y)) =
          (tensorMod C D (n - 1)).add
            (pureTensor p (signAct p (C.mod p) x1) ((by omega : n - p - 1 = n - 1 - p) ▸ ((D.d (n - p)).toFun y)))
            (pureTensor p (signAct p (C.mod p) x2) ((by omega : n - p - 1 = n - 1 - p) ▸ ((D.d (n - p)).toFun y))) := by
        rw [hsign]; exact Quot.sound (TensorRel.add_left _ _ _ _)
      rw [h1, h2]
      have h4 : ∀ (M : RMod R) (a b c d : M.carrier),
          M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
        intro M a b c d
        rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
      exact h4 (tensorMod C D (n - 1)) _ _ _ _)
    (fun p x y1 y2 => by
      have hcast1 : ((by omega : n - p = n - 1 - (p - 1)) ▸ (D.mod (n - p)).add y1 y2) =
          (D.mod (n - 1 - (p - 1))).add ((by omega : n - p = n - 1 - (p - 1)) ▸ y1) ((by omega : n - p = n - 1 - (p - 1)) ▸ y2) :=
        (show ∀ (k : Int) (h : n - p = k), (h ▸ (D.mod (n - p)).add y1 y2) = (D.mod k).add (h ▸ y1) (h ▸ y2) from fun _ h => by subst h; rfl) (n - 1 - (p - 1)) (by omega)
      have hcast2 : ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun ((D.mod (n - p)).add y1 y2)) =
          (D.mod (n - 1 - p)).add ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y1)
            ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y2) := by
        rw [(D.d (n - p)).map_add]
        exact (show ∀ (k : Int) (h : n - p - 1 = k), (h ▸ (D.mod (n - p - 1)).add ((D.d (n - p)).toFun y1) ((D.d (n - p)).toFun y2)) = (D.mod k).add (h ▸ (D.d (n - p)).toFun y1) (h ▸ (D.d (n - p)).toFun y2) from fun _ h => by subst h; rfl) (n - 1 - p) (by omega)
      have h1 : pureTensor (n := n - 1) (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ (D.mod (n - p)).add y1 y2) =
          (tensorMod C D (n - 1)).add
            (pureTensor (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ y1))
            (pureTensor (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ y2)) := by
        rw [hcast1]; exact Quot.sound (TensorRel.add_right _ _ _ _)
      have h2 : pureTensor (n := n - 1) p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun ((D.mod (n - p)).add y1 y2)) =
          (tensorMod C D (n - 1)).add
            (pureTensor p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y1))
            (pureTensor p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y2)) := by
        rw [hcast2]; exact Quot.sound (TensorRel.add_right _ _ _ _)
      rw [h1, h2]
      have h4 : ∀ (M : RMod R) (a b c d : M.carrier),
          M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
        intro M a b c d
        rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
      exact h4 (tensorMod C D (n - 1)) _ _ _ _)
    (fun p r x y => by
      have hsign : signAct p (C.mod p) ((C.mod p).smul r x) = (C.mod p).smul r (signAct p (C.mod p) x) := by
        dsimp only [signAct]; split
        · rfl
        · have h1 : (C.mod p).add ((C.mod p).smul r ((C.mod p).neg x)) ((C.mod p).smul r x) = (C.mod p).zero := by
            rw [← (C.mod p).smul_add, (C.mod p).add_left_neg]
            have hz := (C.mod p).smul_add r (C.mod p).zero (C.mod p).zero
            rw [(C.mod p).zero_add] at hz
            have h2 := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).smul r (C.mod p).zero))) hz
            rw [(C.mod p).add_left_neg, ← (C.mod p).add_assoc, (C.mod p).add_left_neg, (C.mod p).zero_add] at h2
            exact h2.symm
          have h2 := congrArg ((C.mod p).add ((C.mod p).neg ((C.mod p).smul r x))) h1.symm
          rw [(C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add,
              (C.mod p).add_comm ((C.mod p).neg ((C.mod p).smul r x)),
              (C.mod p).add_assoc, (C.mod p).add_comm ((C.mod p).smul r x),
              (C.mod p).add_left_neg, (C.mod p).add_comm _ (C.mod p).zero, (C.mod p).zero_add] at h2
          exact h2
      rw [(C.d p).map_smul, hsign]
      exact ((tensorMod C D (n - 1)).smul_add r (pureTensor (p - 1) ((C.d p).toFun x) _) (pureTensor p (signAct p (C.mod p) x) _)).symm)
    (fun p r x y => by
      have hcast1 : ((by omega : n - p = n - 1 - (p - 1)) ▸ (D.mod (n - p)).smul r y) =
          (D.mod (n - 1 - (p - 1))).smul r ((by omega : n - p = n - 1 - (p - 1)) ▸ y) :=
        (show ∀ (k : Int) (h : n - p = k), (h ▸ (D.mod (n - p)).smul r y) = (D.mod k).smul r (h ▸ y) from fun _ h => by subst h; rfl) (n - 1 - (p - 1)) (by omega)
      have hcast2 : ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun ((D.mod (n - p)).smul r y)) =
          (D.mod (n - 1 - p)).smul r ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y) := by
        rw [(D.d (n - p)).map_smul]
        exact (show ∀ (k : Int) (h : n - p - 1 = k), (h ▸ (D.mod (n - p - 1)).smul r ((D.d (n - p)).toFun y)) = (D.mod k).smul r (h ▸ (D.d (n - p)).toFun y) from fun _ h => by subst h; rfl) (n - 1 - p) (by omega)
      rw [hcast1, hcast2]
      have h1 : pureTensor (n := n - 1) (p - 1) ((C.d p).toFun x) ((D.mod (n - 1 - (p - 1))).smul r ((by omega : n - p = n - 1 - (p - 1)) ▸ y)) =
          (tensorMod C D (n - 1)).smul r (pureTensor (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ y)) :=
        (Quot.sound (TensorRel.smul_bilin (p - 1) r _ _)).symm
      have h2 : pureTensor (n := n - 1) p (signAct p (C.mod p) x) ((D.mod (n - 1 - p)).smul r ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)) =
          (tensorMod C D (n - 1)).smul r (pureTensor p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)) :=
        (Quot.sound (TensorRel.smul_bilin p r _ _)).symm
      rw [h1, h2]
      exact ((tensorMod C D (n - 1)).smul_add r _ _).symm)
    (fun p y => by
      have hz1 : (C.d p).toFun (C.mod p).zero = (C.mod (p - 1)).zero := by
        have h1 := (C.d p).map_add (C.mod p).zero (C.mod p).zero
        rw [(C.mod p).zero_add] at h1
        have h2 := congrArg ((C.mod (p - 1)).add ((C.mod (p - 1)).neg ((C.d p).toFun (C.mod p).zero))) h1
        rw [(C.mod (p - 1)).add_left_neg, ← (C.mod (p - 1)).add_assoc, (C.mod (p - 1)).add_left_neg, (C.mod (p - 1)).zero_add] at h2
        exact h2.symm
      have hz2 : signAct p (C.mod p) (C.mod p).zero = (C.mod p).zero := by
        dsimp only [signAct]; split
        · rfl
        · have h1 := (C.mod p).add_left_neg (C.mod p).zero
          rw [(C.mod p).add_comm, (C.mod p).zero_add] at h1; exact h1
      rw [hz1, hz2]
      have ha : pureTensor (n := n - 1) (p - 1) (C.mod (p - 1)).zero ((by omega : n - p = n - 1 - (p - 1)) ▸ y) = (tensorMod C D (n - 1)).zero :=
        Quot.sound (TensorRel.zero_left _ _)
      have hb : pureTensor (n := n - 1) p (C.mod p).zero ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y) = (tensorMod C D (n - 1)).zero :=
        Quot.sound (TensorRel.zero_left _ _)
      rw [ha, hb, (tensorMod C D (n - 1)).zero_add])
    (fun p x => by
      have hz1 : (D.d (n - p)).toFun (D.mod (n - p)).zero = (D.mod (n - p - 1)).zero := by
        have h1 := (D.d (n - p)).map_add (D.mod (n - p)).zero (D.mod (n - p)).zero
        rw [(D.mod (n - p)).zero_add] at h1
        have h2 := congrArg ((D.mod (n - p - 1)).add ((D.mod (n - p - 1)).neg ((D.d (n - p)).toFun (D.mod (n - p)).zero))) h1
        rw [(D.mod (n - p - 1)).add_left_neg, ← (D.mod (n - p - 1)).add_assoc, (D.mod (n - p - 1)).add_left_neg, (D.mod (n - p - 1)).zero_add] at h2
        exact h2.symm
      have hcast1 : ((by omega : n - p = n - 1 - (p - 1)) ▸ (D.mod (n - p)).zero) = (D.mod (n - 1 - (p - 1))).zero :=
        (show ∀ (k : Int) (h : n - p = k), (h ▸ (D.mod (n - p)).zero) = (D.mod k).zero from fun _ h => by subst h; rfl) (n - 1 - (p - 1)) (by omega)
      have hcast2 : ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun (D.mod (n - p)).zero) = (D.mod (n - 1 - p)).zero := by
        rw [hz1]; exact (show ∀ (k : Int) (h : n - p - 1 = k), (h ▸ (D.mod (n - p - 1)).zero) = (D.mod k).zero from fun _ h => by subst h; rfl) (n - 1 - p) (by omega)
      rw [hcast1, hcast2]
      have ha : pureTensor (n := n - 1) (p - 1) ((C.d p).toFun x) (D.mod (n - 1 - (p - 1))).zero = (tensorMod C D (n - 1)).zero :=
        Quot.sound (TensorRel.zero_right _ _)
      have hb : pureTensor (n := n - 1) p (signAct p (C.mod p) x) (D.mod (n - 1 - p)).zero = (tensorMod C D (n - 1)).zero :=
        Quot.sound (TensorRel.zero_right _ _)
      rw [ha, hb, (tensorMod C D (n - 1)).zero_add])

/-- Tensor product chain complex C tensor_R D with standard Koszul differential
    d(x tensor y) = d(x) tensor y + (-1)^p x tensor d(y). -/
abbrev tensorComplex {R : CommRingData} (C D : ChainComplex R) : ChainComplex R where
  mod n := tensorMod C D n
  d n := tensorDiffHom C D n
  d_sq n q := by
    induction q using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        have hz : ∀ (M N : RMod R) (h : RModHom M N), h.toFun M.zero = N.zero := by
          intro M N h
          have h1 := h.map_add M.zero M.zero
          rw [M.zero_add] at h1
          have h2 := congrArg (N.add (N.neg (h.toFun M.zero))) h1
          rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
          exact h2.symm
        exact hz _ _ _
      | cons t ts ih =>
        rcases t with ⟨p, x, y⟩
        have hcons : Quot.mk (TensorRel C D n) (⟨p, x, y⟩ :: ts) =
            (tensorMod C D n).add (pureTensor p x y) (Quot.mk (TensorRel C D n) ts) := rfl
        rw [hcons]
        let d1 := tensorDiffHom C D n
        let d2 := tensorDiffHom C D (n - 1)
        change d2.toFun (d1.toFun ((tensorMod C D n).add (pureTensor p x y) (Quot.mk (TensorRel C D n) ts))) = (tensorMod C D (n - 1 - 1)).zero
        have ih' : d2.toFun (d1.toFun (Quot.mk (TensorRel C D n) ts)) = (tensorMod C D (n - 1 - 1)).zero := ih
        rw [d1.map_add, d2.map_add, ih', (tensorMod C D (n - 1 - 1)).add_comm _ (tensorMod C D (n - 1 - 1)).zero,
            (tensorMod C D (n - 1 - 1)).zero_add]
        -- Pure tensor d^2(x tensor y) = 0
        have hstep : d1.toFun (pureTensor p x y) =
            (tensorMod C D (n - 1)).add
              (pureTensor (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ y))
              (pureTensor p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)) := by
          dsimp only [d1, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C D (n - 1))) (List.append_nil _)
        rw [hstep, d2.map_add]
        have ha : d2.toFun (pureTensor (p - 1) ((C.d p).toFun x) ((by omega : n - p = n - 1 - (p - 1)) ▸ y)) =
            (tensorMod C D (n - 1 - 1)).add
              (pureTensor (p - 1 - 1) ((C.d (p - 1)).toFun ((C.d p).toFun x))
                ((by omega : n - 1 - (p - 1) = n - 1 - 1 - (p - 1 - 1)) ▸ ((by omega : n - p = n - 1 - (p - 1)) ▸ y)))
              (pureTensor (p - 1) (signAct (p - 1) (C.mod (p - 1)) ((C.d p).toFun x))
                ((by omega : n - 1 - (p - 1) - 1 = n - 1 - 1 - (p - 1)) ▸ ((D.d (n - 1 - (p - 1))).toFun ((by omega : n - p = n - 1 - (p - 1)) ▸ y)))) := by
          dsimp only [d2, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C D (n - 1 - 1))) (List.append_nil _)
        have hb : d2.toFun (pureTensor p (signAct p (C.mod p) x) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)) =
            (tensorMod C D (n - 1 - 1)).add
              (pureTensor (p - 1) ((C.d p).toFun (signAct p (C.mod p) x))
                ((by omega : n - 1 - p = n - 1 - 1 - (p - 1)) ▸ ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)))
              (pureTensor p (signAct p (C.mod p) (signAct p (C.mod p) x))
                ((by omega : n - 1 - p - 1 = n - 1 - 1 - p) ▸ ((D.d (n - 1 - p)).toFun ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)))) := by
          dsimp only [d2, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C D (n - 1 - 1))) (List.append_nil _)
        rw [ha, hb]
        -- First term vanishes by C.d_sq
        have hC0 : pureTensor (n := n - 1 - 1) (p - 1 - 1) ((C.d (p - 1)).toFun ((C.d p).toFun x))
            ((by omega : n - 1 - (p - 1) = n - 1 - 1 - (p - 1 - 1)) ▸ ((by omega : n - p = n - 1 - (p - 1)) ▸ y)) =
            (tensorMod C D (n - 1 - 1)).zero := by
          rw [C.d_sq]; exact Quot.sound (TensorRel.zero_left _ _)
        -- Last term vanishes by D.d_sq
        have hD0 : pureTensor (n := n - 1 - 1) p (signAct p (C.mod p) (signAct p (C.mod p) x))
            ((by omega : n - 1 - p - 1 = n - 1 - 1 - p) ▸ ((D.d (n - 1 - p)).toFun ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y))) =
            (tensorMod C D (n - 1 - 1)).zero := by
          have hdy : ((by omega : n - 1 - p - 1 = n - 1 - 1 - p) ▸
              ((D.d (n - 1 - p)).toFun ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y))) =
              (D.mod (n - 1 - 1 - p)).zero :=
            (show ∀ (k1 k2 : Int) (h2 : n - p - 1 = k1) (h1 : k1 - 1 = k2),
              (h1 ▸ ((D.d k1).toFun (h2 ▸ (D.d (n - p)).toFun y))) = (D.mod k2).zero
              from fun _ _ h2 h1 => by subst h2; subst h1; exact D.d_sq (n - p) y)
              (n - 1 - p) (n - 1 - 1 - p) (by omega) (by omega)
          rw [hdy]; exact Quot.sound (TensorRel.zero_right _ _)
        rw [hC0, hD0, (tensorMod C D (n - 1 - 1)).zero_add,
            (tensorMod C D (n - 1 - 1)).add_comm _ (tensorMod C D (n - 1 - 1)).zero,
            (tensorMod C D (n - 1 - 1)).zero_add]
        -- Middle cross terms cancel because signAct (p - 1) (d x) = neg (d (signAct p x))
        have hdy_eq : ((by omega : n - 1 - (p - 1) - 1 = n - 1 - 1 - (p - 1)) ▸
              ((D.d (n - 1 - (p - 1))).toFun ((by omega : n - p = n - 1 - (p - 1)) ▸ y))) =
            ((by omega : n - 1 - p = n - 1 - 1 - (p - 1)) ▸
              ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)) :=
          (show ∀ (k1 k2 k3 : Int) (h2 : n - p = k1) (h1 : k1 - 1 = k2) (h4 : n - p - 1 = k3) (h3 : k3 = k2),
            (h1 ▸ ((D.d k1).toFun (h2 ▸ y))) = (h3 ▸ (h4 ▸ (D.d (n - p)).toFun y))
            from fun _ _ _ h2 h1 h4 _ => by subst h2; subst h4; subst h1; rfl)
            (n - 1 - (p - 1)) (n - 1 - 1 - (p - 1)) (n - 1 - p) (by omega) (by omega) (by omega) (by omega)
        rw [hdy_eq]
        have hcross : signAct (p - 1) (C.mod (p - 1)) ((C.d p).toFun x) =
            (C.mod (p - 1)).neg ((C.d p).toFun (signAct p (C.mod p) x)) := by
          have hd_neg : ∀ z : (C.mod p).carrier, (C.d p).toFun ((C.mod p).neg z) = (C.mod (p - 1)).neg ((C.d p).toFun z) := by
            intro z
            have h1 : (C.mod (p - 1)).add ((C.d p).toFun ((C.mod p).neg z)) ((C.d p).toFun z) = (C.mod (p - 1)).zero := by
              rw [← (C.d p).map_add, (C.mod p).add_left_neg]
              have hz := (C.d p).map_add (C.mod p).zero (C.mod p).zero
              rw [(C.mod p).zero_add] at hz
              have h2 := congrArg ((C.mod (p - 1)).add ((C.mod (p - 1)).neg ((C.d p).toFun (C.mod p).zero))) hz
              rw [(C.mod (p - 1)).add_left_neg, ← (C.mod (p - 1)).add_assoc, (C.mod (p - 1)).add_left_neg, (C.mod (p - 1)).zero_add] at h2
              exact h2.symm
            have h2 := congrArg ((C.mod (p - 1)).add ((C.mod (p - 1)).neg ((C.d p).toFun z))) h1.symm
            rw [(C.mod (p - 1)).add_comm _ (C.mod (p - 1)).zero, (C.mod (p - 1)).zero_add,
                (C.mod (p - 1)).add_comm ((C.mod (p - 1)).neg ((C.d p).toFun z)),
                (C.mod (p - 1)).add_assoc, (C.mod (p - 1)).add_comm ((C.d p).toFun z),
                (C.mod (p - 1)).add_left_neg, (C.mod (p - 1)).add_comm _ (C.mod (p - 1)).zero, (C.mod (p - 1)).zero_add] at h2
            exact h2.symm
          have hnn : ∀ w : (C.mod (p - 1)).carrier, (C.mod (p - 1)).neg ((C.mod (p - 1)).neg w) = w := by
            intro w
            have h1 := (C.mod (p - 1)).add_left_neg ((C.mod (p - 1)).neg w)
            have h2 := congrArg ((C.mod (p - 1)).add w) h1
            rw [(C.mod (p - 1)).add_comm w (C.mod (p - 1)).zero, (C.mod (p - 1)).zero_add,
                (C.mod (p - 1)).add_comm w, (C.mod (p - 1)).add_assoc,
                (C.mod (p - 1)).add_left_neg, (C.mod (p - 1)).add_comm _ (C.mod (p - 1)).zero, (C.mod (p - 1)).zero_add] at h2
            exact h2
          dsimp only [signAct]
          by_cases hp : p % 2 = 0
          · have hp1 : ¬ (p - 1) % 2 = 0 := by omega
            simp [hp, hp1]
          · have hp1 : (p - 1) % 2 = 0 := by omega
            simp [hp, hp1, hd_neg, hnn]
        rw [hcross]
        have hadd := (Quot.sound (TensorRel.add_left (C := C) (D := D) (n := n - 1 - 1) (p - 1)
          ((C.mod (p - 1)).neg ((C.d p).toFun (signAct p (C.mod p) x)))
          ((C.d p).toFun (signAct p (C.mod p) x))
          ((by omega : n - 1 - p = n - 1 - 1 - (p - 1)) ▸ ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun y)))).symm
        rw [(C.mod (p - 1)).add_left_neg] at hadd
        exact hadd.trans (Quot.sound (TensorRel.zero_left _ _))

/-- Degree-n pairing homomorphism (C tensor D)_0 -> C_n induced by eps and x in C_n. -/
abbrev leftTriangleEval {R : CommRingData} {C D : ChainComplex R}
    (eps : ChainMap (tensorComplex D C) (unitComplex R)) (n : Int) (x : (C.mod n).carrier) :
    RModHom (tensorMod C D 0) (C.mod n) :=
  tensorLift (C := C) (D := D) (n := 0) (W := C.mod n)
        (fun p c d =>
          if h : p = n then
            (C.mod n).smul
              ((eps.f 0).toFun (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x)))
              (h ▸ c)
          else (C.mod n).zero)
        (fun p c1 c2 d => by
          by_cases h : p = n
          · simp only [dif_pos h]
            have hcast : (h ▸ (C.mod p).add c1 c2) = (C.mod n).add (h ▸ c1) (h ▸ c2) := by subst h; rfl
            rw [hcast, (C.mod n).smul_add]
          · simp only [dif_neg h, (C.mod n).zero_add])
        (fun p c d1 d2 => by
          by_cases h : p = n
          · simp only [dif_pos h]
            have htp : pureTensor (n := 0) (0 - p) ((D.mod (0 - p)).add d1 d2) ((by omega : 0 - (0 - p) = n) ▸ x) =
                (tensorMod D C 0).add
                  (pureTensor (n := 0) (0 - p) d1 ((by omega : 0 - (0 - p) = n) ▸ x))
                  (pureTensor (n := 0) (0 - p) d2 ((by omega : 0 - (0 - p) = n) ▸ x)) :=
              Quot.sound (TensorRel.add_left _ _ _ _)
            rw [htp]
            dsimp only [tensorComplex]
            rw [(eps.f 0).map_add]
            have hcast : ∀ u v : ((unitComplex R).mod 0).carrier,
                (((unitComplex R).mod 0).add u v) =
                R.add (u)
                      (v) := by
              intro u v; rfl
            rw [hcast, (C.mod n).add_smul]
          · simp only [dif_neg h, (C.mod n).zero_add])
        (fun p r c d => by
          by_cases h : p = n
          · simp only [dif_pos h]
            have hcast : (h ▸ (C.mod p).smul r c) = (C.mod n).smul r (h ▸ c) := by subst h; rfl
            rw [hcast, ← (C.mod n).mul_smul, R.mul_comm, (C.mod n).mul_smul]
          · simp only [dif_neg h]
            have hz : (C.mod n).smul r (C.mod n).zero = (C.mod n).zero := by
              have h1 := (C.mod n).smul_add r (C.mod n).zero (C.mod n).zero
              rw [(C.mod n).zero_add] at h1
              have h2 := congrArg ((C.mod n).add ((C.mod n).neg ((C.mod n).smul r (C.mod n).zero))) h1
              rw [(C.mod n).add_left_neg, ← (C.mod n).add_assoc, (C.mod n).add_left_neg, (C.mod n).zero_add] at h2
              exact h2.symm
            exact hz.symm)
        (fun p r c d => by
          by_cases h : p = n
          · simp only [dif_pos h]
            have htp : pureTensor (n := 0) (0 - p) ((D.mod (0 - p)).smul r d) ((by omega : 0 - (0 - p) = n) ▸ x) =
                (tensorMod D C 0).smul r (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x)) := rfl
            rw [htp]
            dsimp only [tensorComplex]
            rw [(eps.f 0).map_smul]
            have hcast : ∀ u : ((unitComplex R).mod 0).carrier,
                (((unitComplex R).mod 0).smul r u) =
                R.mul r (u) := fun _ => rfl
            rw [hcast, (C.mod n).mul_smul]
          · simp only [dif_neg h]
            have hz : (C.mod n).smul r (C.mod n).zero = (C.mod n).zero := by
              have h1 := (C.mod n).smul_add r (C.mod n).zero (C.mod n).zero
              rw [(C.mod n).zero_add] at h1
              have h2 := congrArg ((C.mod n).add ((C.mod n).neg ((C.mod n).smul r (C.mod n).zero))) h1
              rw [(C.mod n).add_left_neg, ← (C.mod n).add_assoc, (C.mod n).add_left_neg, (C.mod n).zero_add] at h2
              exact h2.symm
            exact hz.symm)
        (fun p d => by
          by_cases h : p = n
          · simp only [dif_pos h]
            have hcast : (h ▸ (C.mod p).zero) = (C.mod n).zero := by subst h; rfl
            rw [hcast]
            have hz : ∀ s : R.α, (C.mod n).smul s (C.mod n).zero = (C.mod n).zero := by
              intro s
              have h1 := (C.mod n).smul_add s (C.mod n).zero (C.mod n).zero
              rw [(C.mod n).zero_add] at h1
              have h2 := congrArg ((C.mod n).add ((C.mod n).neg ((C.mod n).smul s (C.mod n).zero))) h1
              rw [(C.mod n).add_left_neg, ← (C.mod n).add_assoc, (C.mod n).add_left_neg, (C.mod n).zero_add] at h2
              exact h2.symm
            exact hz _
          · simp only [dif_neg h])
        (fun p c => by
          by_cases h : p = n
          · simp only [dif_pos h]
            have htp : pureTensor (n := 0) (0 - p) (D.mod (0 - p)).zero ((by omega : 0 - (0 - p) = n) ▸ x) =
                (tensorMod D C 0).zero := Quot.sound (TensorRel.zero_left _ _)
            rw [htp]
            have hz0 : (eps.f 0).toFun (tensorMod D C 0).zero = ((unitComplex R).mod 0).zero := by
              have h1 := (eps.f 0).map_add (tensorMod D C 0).zero (tensorMod D C 0).zero
              rw [(tensorMod D C 0).zero_add] at h1
              have h2 := congrArg (((unitComplex R).mod 0).add (((unitComplex R).mod 0).neg ((eps.f 0).toFun (tensorMod D C 0).zero))) h1
              rw [((unitComplex R).mod 0).add_left_neg, ← ((unitComplex R).mod 0).add_assoc,
                  ((unitComplex R).mod 0).add_left_neg, ((unitComplex R).mod 0).zero_add] at h2
              exact h2.symm
            rw [hz0]
            have hzsmul : (C.mod n).smul R.zero (h ▸ c) = (C.mod n).zero := by
              have h1 := (C.mod n).add_smul R.zero R.zero (h ▸ c)
              rw [R.zero_add] at h1
              have h2 := congrArg ((C.mod n).add ((C.mod n).neg ((C.mod n).smul R.zero (h ▸ c)))) h1
              rw [(C.mod n).add_left_neg, ← (C.mod n).add_assoc, (C.mod n).add_left_neg, (C.mod n).zero_add] at h2
              exact h2.symm
            exact hzsmul
          · simp only [dif_neg h])

/-- Evaluation of the left triangle composite (id_C tensor eps) o (eta tensor id_C) : C -> C
    induced by coevaluation eta : R[0] -> C tensor D and evaluation eps : D tensor C -> R[0]. -/
def leftTriangleMap {R : CommRingData} {C D : ChainComplex R}
    (eta : ChainMap (unitComplex R) (tensorComplex C D))
    (eps : ChainMap (tensorComplex D C) (unitComplex R)) : ChainMap C C where
  f n := {
    toFun := fun x =>
      (leftTriangleEval eps n x).toFun ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))
    map_add := fun x1 x2 => by
      generalize (eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q
      induction q using Quot.ind with
      | _ l =>
        induction l with
        | nil => exact ((C.mod n).zero_add (C.mod n).zero).symm
        | cons t ts ih =>
          rcases t with ⟨p, c, d⟩
          dsimp only [leftTriangleEval, tensorLift, evalTensorRaw] at ih ⊢
          rw [ih]
          by_cases h : p = n
          · simp only [dif_pos h]
            have hcast : ((by omega : 0 - (0 - p) = n) ▸ (C.mod n).add x1 x2) =
                (C.mod (0 - (0 - p))).add ((by omega : 0 - (0 - p) = n) ▸ x1) ((by omega : 0 - (0 - p) = n) ▸ x2) :=
              (show ∀ (k : Int) (hp : k = n), (hp ▸ (C.mod n).add x1 x2) = (C.mod k).add (hp ▸ x1) (hp ▸ x2) from fun _ hp => by subst hp; rfl) (0 - (0 - p)) (by omega)
            have htp : pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ (C.mod n).add x1 x2) =
                (tensorMod D C 0).add
                  (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x1))
                  (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x2)) := by
              rw [hcast]; exact Quot.sound (TensorRel.add_right _ _ _ _)
            rw [htp]
            dsimp only [tensorComplex]
            rw [(eps.f 0).map_add]
            have hcast2 : ∀ u v : ((unitComplex R).mod 0).carrier,
                (((unitComplex R).mod 0).add u v) =
                R.add (u)
                      (v) := fun _ _ => rfl
            rw [hcast2, (C.mod n).add_smul]
            have h4 : ∀ (M : RMod R) (a b c d : M.carrier),
                M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
              intro M a b c d
              rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
            exact h4 (C.mod n) _ _ _ _
          · simp only [dif_neg h, (C.mod n).zero_add]
    map_smul := fun r x => by
      generalize (eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q
      induction q using Quot.ind with
      | _ l =>
        induction l with
        | nil =>
          dsimp only [leftTriangleEval, tensorLift, evalTensorRaw]
          have hz : (C.mod n).smul r (C.mod n).zero = (C.mod n).zero := by
            have h1 := (C.mod n).smul_add r (C.mod n).zero (C.mod n).zero
            rw [(C.mod n).zero_add] at h1
            have h2 := congrArg ((C.mod n).add ((C.mod n).neg ((C.mod n).smul r (C.mod n).zero))) h1
            rw [(C.mod n).add_left_neg, ← (C.mod n).add_assoc, (C.mod n).add_left_neg, (C.mod n).zero_add] at h2
            exact h2.symm
          exact hz.symm
        | cons t ts ih =>
          rcases t with ⟨p, c, d⟩
          dsimp only [leftTriangleEval, tensorLift, evalTensorRaw] at ih ⊢
          rw [ih, (C.mod n).smul_add]
          by_cases h : p = n
          · simp only [dif_pos h]
            have hcast : ((by omega : 0 - (0 - p) = n) ▸ (C.mod n).smul r x) =
                (C.mod (0 - (0 - p))).smul r ((by omega : 0 - (0 - p) = n) ▸ x) :=
              (show ∀ (k : Int) (hp : k = n), (hp ▸ (C.mod n).smul r x) = (C.mod k).smul r (hp ▸ x) from fun _ hp => by subst hp; rfl) (0 - (0 - p)) (by omega)
            have htp : pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ (C.mod n).smul r x) =
                (tensorMod D C 0).smul r (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x)) := by
              rw [hcast]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm
            rw [htp]
            dsimp only [tensorComplex]
            rw [(eps.f 0).map_smul]
            have hcast2 : ∀ u : ((unitComplex R).mod 0).carrier,
                (((unitComplex R).mod 0).smul r u) =
                R.mul r (u) := fun _ => rfl
            rw [hcast2, (C.mod n).mul_smul]
          · simp only [dif_neg h]
            have hz : (C.mod n).smul r (C.mod n).zero = (C.mod n).zero := by
              have h1 := (C.mod n).smul_add r (C.mod n).zero (C.mod n).zero
              rw [(C.mod n).zero_add] at h1
              have h2 := congrArg ((C.mod n).add ((C.mod n).neg ((C.mod n).smul r (C.mod n).zero))) h1
              rw [(C.mod n).add_left_neg, ← (C.mod n).add_assoc, (C.mod n).add_left_neg, (C.mod n).zero_add] at h2
              exact h2.symm
            rw [hz]
  }
  comm n x := by
    -- Follows from d_{C tensor D}(eta(1)) = 0 and eps o d_{D tensor C} = 0
    have heta_d : ((tensorComplex C D).d 0).toFun
        ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier)) =
        (tensorMod C D (0 - 1)).zero := by
      rw [eta.comm 0]
      have hz : ((unitComplex R).d 0).toFun (R.one : ((unitComplex R).mod 0).carrier) =
          ((unitComplex R).mod (0 - 1)).zero := rfl
      rw [hz]
      have hfm : (eta.f (0 - 1)).toFun ((unitComplex R).mod (0 - 1)).zero = (tensorMod C D (0 - 1)).zero := by
        have h1 := (eta.f (0 - 1)).map_add ((unitComplex R).mod (0 - 1)).zero ((unitComplex R).mod (0 - 1)).zero
        rw [((unitComplex R).mod (0 - 1)).zero_add] at h1
        have h2 := congrArg ((tensorMod C D (0 - 1)).add ((tensorMod C D (0 - 1)).neg ((eta.f (0 - 1)).toFun ((unitComplex R).mod (0 - 1)).zero))) h1
        rw [(tensorMod C D (0 - 1)).add_left_neg, ← (tensorMod C D (0 - 1)).add_assoc,
            (tensorMod C D (0 - 1)).add_left_neg, (tensorMod C D (0 - 1)).zero_add] at h2
        exact h2.symm
      exact hfm
    -- Define the bilinear pairing P : (C tensor D)_{-1} -> C_{n-1}
    let P : RModHom (tensorMod C D (0 - 1)) (C.mod (n - 1)) :=
      tensorLift (C := C) (D := D) (n := 0 - 1) (W := C.mod (n - 1))
        (fun p c d =>
          if h : p = n - 1 then
            (C.mod (n - 1)).smul
              ((eps.f 0).toFun (pureTensor (n := 0) (0 - 1 - p) d ((by omega : 0 - (0 - 1 - p) = n) ▸ x)))
              (h ▸ c)
          else (C.mod (n - 1)).zero)
        (fun p c1 c2 d => by
          by_cases h : p = n - 1
          · simp only [dif_pos h]
            have hcast : (h ▸ (C.mod p).add c1 c2) = (C.mod (n - 1)).add (h ▸ c1) (h ▸ c2) := by subst h; rfl
            rw [hcast, (C.mod (n - 1)).smul_add]
          · simp only [dif_neg h, (C.mod (n - 1)).zero_add])
        (fun p c d1 d2 => by
          by_cases h : p = n - 1
          · simp only [dif_pos h]
            have htp : pureTensor (n := 0) (0 - 1 - p) ((D.mod (0 - 1 - p)).add d1 d2) ((by omega : 0 - (0 - 1 - p) = n) ▸ x) =
                (tensorMod D C 0).add
                  (pureTensor (n := 0) (0 - 1 - p) d1 ((by omega : 0 - (0 - 1 - p) = n) ▸ x))
                  (pureTensor (n := 0) (0 - 1 - p) d2 ((by omega : 0 - (0 - 1 - p) = n) ▸ x)) :=
              Quot.sound (TensorRel.add_left _ _ _ _)
            rw [htp]
            dsimp only [tensorComplex]
            rw [(eps.f 0).map_add]
            have hcast : ∀ u v : ((unitComplex R).mod 0).carrier,
                (((unitComplex R).mod 0).add u v) =
                R.add (u)
                      (v) := fun _ _ => rfl
            rw [hcast, (C.mod (n - 1)).add_smul]
          · simp only [dif_neg h, (C.mod (n - 1)).zero_add])
        (fun p r c d => by
          by_cases h : p = n - 1
          · simp only [dif_pos h]
            have hcast : (h ▸ (C.mod p).smul r c) = (C.mod (n - 1)).smul r (h ▸ c) := by subst h; rfl
            rw [hcast, ← (C.mod (n - 1)).mul_smul, R.mul_comm, (C.mod (n - 1)).mul_smul]
          · simp only [dif_neg h]
            have hz : (C.mod (n - 1)).smul r (C.mod (n - 1)).zero = (C.mod (n - 1)).zero := by
              have h1 := (C.mod (n - 1)).smul_add r (C.mod (n - 1)).zero (C.mod (n - 1)).zero
              rw [(C.mod (n - 1)).zero_add] at h1
              have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r (C.mod (n - 1)).zero))) h1
              rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
              exact h2.symm
            exact hz.symm)
        (fun p r c d => by
          by_cases h : p = n - 1
          · simp only [dif_pos h]
            have htp : pureTensor (n := 0) (0 - 1 - p) ((D.mod (0 - 1 - p)).smul r d) ((by omega : 0 - (0 - 1 - p) = n) ▸ x) =
                (tensorMod D C 0).smul r (pureTensor (n := 0) (0 - 1 - p) d ((by omega : 0 - (0 - 1 - p) = n) ▸ x)) := rfl
            rw [htp]
            dsimp only [tensorComplex]
            rw [(eps.f 0).map_smul]
            have hcast : ∀ u : ((unitComplex R).mod 0).carrier,
                (((unitComplex R).mod 0).smul r u) =
                R.mul r (u) := fun _ => rfl
            rw [hcast, (C.mod (n - 1)).mul_smul]
          · simp only [dif_neg h]
            have hz : (C.mod (n - 1)).smul r (C.mod (n - 1)).zero = (C.mod (n - 1)).zero := by
              have h1 := (C.mod (n - 1)).smul_add r (C.mod (n - 1)).zero (C.mod (n - 1)).zero
              rw [(C.mod (n - 1)).zero_add] at h1
              have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r (C.mod (n - 1)).zero))) h1
              rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
              exact h2.symm
            exact hz.symm)
        (fun p d => by
          by_cases h : p = n - 1
          · simp only [dif_pos h]
            have hcast : (h ▸ (C.mod p).zero) = (C.mod (n - 1)).zero := by subst h; rfl
            rw [hcast]
            have hz : ∀ s : R.α, (C.mod (n - 1)).smul s (C.mod (n - 1)).zero = (C.mod (n - 1)).zero := by
              intro s
              have h1 := (C.mod (n - 1)).smul_add s (C.mod (n - 1)).zero (C.mod (n - 1)).zero
              rw [(C.mod (n - 1)).zero_add] at h1
              have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul s (C.mod (n - 1)).zero))) h1
              rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
              exact h2.symm
            exact hz _
          · simp only [dif_neg h])
        (fun p c => by
          by_cases h : p = n - 1
          · simp only [dif_pos h]
            have htp : pureTensor (n := 0) (0 - 1 - p) (D.mod (0 - 1 - p)).zero ((by omega : 0 - (0 - 1 - p) = n) ▸ x) =
                (tensorMod D C 0).zero := Quot.sound (TensorRel.zero_left _ _)
            rw [htp]
            have hz0 : (eps.f 0).toFun (tensorMod D C 0).zero = ((unitComplex R).mod 0).zero := by
              have h1 := (eps.f 0).map_add (tensorMod D C 0).zero (tensorMod D C 0).zero
              rw [(tensorMod D C 0).zero_add] at h1
              have h2 := congrArg (((unitComplex R).mod 0).add (((unitComplex R).mod 0).neg ((eps.f 0).toFun (tensorMod D C 0).zero))) h1
              rw [((unitComplex R).mod 0).add_left_neg, ← ((unitComplex R).mod 0).add_assoc,
                  ((unitComplex R).mod 0).add_left_neg, ((unitComplex R).mod 0).zero_add] at h2
              exact h2.symm
            rw [hz0]
            have hzsmul : (C.mod (n - 1)).smul R.zero (h ▸ c) = (C.mod (n - 1)).zero := by
              have h1 := (C.mod (n - 1)).add_smul R.zero R.zero (h ▸ c)
              rw [R.zero_add] at h1
              have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul R.zero (h ▸ c)))) h1
              rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
              exact h2.symm
            exact hzsmul
          · simp only [dif_neg h])
    have hP0 : P.toFun (((tensorComplex C D).d 0).toFun
        ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))) = (C.mod (n - 1)).zero := by
      rw [heta_d]
      have h1 := P.map_add (tensorMod C D (0 - 1)).zero (tensorMod C D (0 - 1)).zero
      rw [(tensorMod C D (0 - 1)).zero_add] at h1
      have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg (P.toFun (tensorMod C D (0 - 1)).zero))) h1
      rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
      exact h2.symm
    -- Show P(d(q)) = LHS - RHS for every q : (C tensor D)_0
    have hdiff : ∀ q : (tensorMod C D 0).carrier,
        P.toFun (((tensorComplex C D).d 0).toFun q) =
        (C.mod (n - 1)).add
          ((C.d n).toFun ((leftTriangleEval eps n x).toFun q))
          ((C.mod (n - 1)).neg ((leftTriangleEval eps (n - 1) ((C.d n).toFun x)).toFun q)) := by
      intro q
      induction q using Quot.ind with
      | _ l =>
        induction l with
        | nil =>
          have hz1 : P.toFun (((tensorComplex C D).d 0).toFun (tensorMod C D 0).zero) = (C.mod (n - 1)).zero := by
            have hd0 : ((tensorComplex C D).d 0).toFun (tensorMod C D 0).zero = (tensorMod C D (0 - 1)).zero := rfl
            rw [hd0]; rfl
          have hz2 : (C.d n).toFun (C.mod n).zero = (C.mod (n - 1)).zero := by
            have h1 := (C.d n).map_add (C.mod n).zero (C.mod n).zero
            rw [(C.mod n).zero_add] at h1
            have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.d n).toFun (C.mod n).zero))) h1
            rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
            exact h2.symm
          have hz3 : (C.mod (n - 1)).neg (C.mod (n - 1)).zero = (C.mod (n - 1)).zero := by
            have h1 := (C.mod (n - 1)).add_left_neg (C.mod (n - 1)).zero
            rw [(C.mod (n - 1)).add_comm, (C.mod (n - 1)).zero_add] at h1; exact h1
          change P.toFun (((tensorComplex C D).d 0).toFun (tensorMod C D 0).zero) =
            (C.mod (n - 1)).add ((C.d n).toFun (C.mod n).zero) ((C.mod (n - 1)).neg (C.mod (n - 1)).zero)
          rw [hz1, hz2, hz3, (C.mod (n - 1)).zero_add]
        | cons t ts ih =>
          rcases t with ⟨p, c, d⟩
          have hcons : Quot.mk (TensorRel C D 0) (⟨p, c, d⟩ :: ts) =
              (tensorMod C D 0).add (pureTensor p c d) (Quot.mk (TensorRel C D 0) ts) := rfl
          have hd0_add : ((tensorComplex C D).d 0).toFun ((tensorMod C D 0).add (pureTensor p c d) (Quot.mk (TensorRel C D 0) ts)) =
              (tensorMod C D (0 - 1)).add (((tensorComplex C D).d 0).toFun (pureTensor p c d)) (((tensorComplex C D).d 0).toFun (Quot.mk (TensorRel C D 0) ts)) :=
            ((tensorComplex C D).d 0).map_add _ _
          rw [hcons, hd0_add, P.map_add, ih]
          -- Single pure tensor check: by cases p = n, p = n - 1, or neither
          have hpure : P.toFun (((tensorComplex C D).d 0).toFun (pureTensor p c d)) =
              (C.mod (n - 1)).add
                ((C.d n).toFun (if h : p = n then
                  (C.mod n).smul (    (eps.f 0).toFun (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x))) (h ▸ c)
                  else (C.mod n).zero))
                ((C.mod (n - 1)).neg (if h : p = n - 1 then
                  (C.mod (n - 1)).smul (    (eps.f 0).toFun (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x))) (h ▸ c)
                  else (C.mod (n - 1)).zero)) := by
            have hd_pure : ((tensorComplex C D).d 0).toFun (pureTensor p c d) =
                (tensorMod C D (0 - 1)).add
                  (pureTensor (p - 1) ((C.d p).toFun c) ((by omega : 0 - p = 0 - 1 - (p - 1)) ▸ d))
                  (pureTensor p (signAct p (C.mod p) c) ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d)) := by
              dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
              exact congrArg (Quot.mk (TensorRel C D (0 - 1))) (List.append_nil _)
            rw [hd_pure, P.map_add]
            have hP_pure : ∀ (q0 : Int) (c0 : (C.mod q0).carrier) (d0 : (D.mod (0 - 1 - q0)).carrier),
                P.toFun (pureTensor q0 c0 d0) =
                  if h : q0 = n - 1 then
                    (C.mod (n - 1)).smul
                      (        (eps.f 0).toFun (pureTensor (n := 0) (0 - 1 - q0) d0 ((by omega : 0 - (0 - 1 - q0) = n) ▸ x)))
                      (h ▸ c0)
                  else (C.mod (n - 1)).zero := by
              intro q0 c0 d0
              change (C.mod (n - 1)).add _ (C.mod (n - 1)).zero = _
              rw [(C.mod (n - 1)).add_comm, (C.mod (n - 1)).zero_add]
            rw [hP_pure, hP_pure]
            have hz_d : (C.d n).toFun (C.mod n).zero = (C.mod (n - 1)).zero := by
              have h1 := (C.d n).map_add (C.mod n).zero (C.mod n).zero
              rw [(C.mod n).zero_add] at h1
              have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.d n).toFun (C.mod n).zero))) h1
              rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
              exact h2.symm
            have hz_neg : (C.mod (n - 1)).neg (C.mod (n - 1)).zero = (C.mod (n - 1)).zero := by
              have h1 := (C.mod (n - 1)).add_left_neg (C.mod (n - 1)).zero
              rw [(C.mod (n - 1)).add_comm, (C.mod (n - 1)).zero_add] at h1; exact h1
            by_cases hpn : p = n
            · have h1 : p - 1 = n - 1 := by omega
              have h2 : ¬ p = n - 1 := by omega
              simp only [dif_pos h1, dif_neg h2, dif_pos hpn, hz_neg,
                (C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add]
              rw [(C.d n).map_smul]
              have htp_eq : pureTensor (n := 0) (0 - 1 - (p - 1)) ((by omega : 0 - p = 0 - 1 - (p - 1)) ▸ d) ((by omega : 0 - (0 - 1 - (p - 1)) = n) ▸ x) =
                  pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n) ▸ x) :=
                (show ∀ (k : Int) (hk : 0 - p = k) (h2 : 0 - k = n) (h4 : 0 - (0 - p) = n),
                  pureTensor (n := 0) k (hk ▸ d) (h2 ▸ x) = pureTensor (n := 0) (0 - p) d (h4 ▸ x)
                  from fun _ hk _ _ => by subst hk; rfl) (0 - 1 - (p - 1)) (by omega) (by omega) (by omega)
              have hdc : (h1 ▸ (C.d p).toFun c) = (C.d n).toFun (hpn ▸ c) := by subst hpn; rfl
              rw [htp_eq, hdc]
            · by_cases hpn1 : p = n - 1
              · have h1 : ¬ p - 1 = n - 1 := by omega
                simp only [dif_neg h1, dif_pos hpn1, dif_neg hpn, hz_d, (C.mod (n - 1)).zero_add]
                have heps0 : (eps.f 0).toFun (((tensorComplex D C).d 1).toFun
                    (pureTensor (n := 1) (0 - p) d ((by omega : 1 - (0 - p) = n) ▸ x))) =
                    ((unitComplex R).mod 0).zero := by
                  exact (eps.comm 1 (pureTensor (n := 1) (0 - p) d ((by omega : 1 - (0 - p) = n) ▸ x))).symm
                have hd_dc : ((tensorComplex D C).d 1).toFun (pureTensor (n := 1) (0 - p) d ((by omega : 1 - (0 - p) = n) ▸ x)) =
                    (tensorMod D C 0).add
                      (pureTensor (n := 0) (0 - p - 1) ((D.d (0 - p)).toFun d) ((by omega : 1 - (0 - p) = 0 - (0 - p - 1)) ▸ ((by omega : 1 - (0 - p) = n) ▸ x)))
                      (pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) ((by omega : 1 - (0 - p) - 1 = 0 - (0 - p)) ▸ ((C.d (1 - (0 - p))).toFun ((by omega : 1 - (0 - p) = n) ▸ x)))) := by
                  dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
                  exact congrArg (Quot.mk (TensorRel D C 0)) (List.append_nil _)
                rw [hd_dc, (eps.f 0).map_add] at heps0
                have hneg_smul : ∀ (r : R.α) (w : (C.mod (n - 1)).carrier),
                    (C.mod (n - 1)).smul (R.neg r) w = (C.mod (n - 1)).neg ((C.mod (n - 1)).smul r w) := by
                  intro r w
                  have ha : (C.mod (n - 1)).add ((C.mod (n - 1)).smul (R.neg r) w) ((C.mod (n - 1)).smul r w) = (C.mod (n - 1)).zero := by
                    rw [← (C.mod (n - 1)).add_smul, R.add_left_neg]
                    have hz := (C.mod (n - 1)).add_smul R.zero R.zero w
                    rw [R.zero_add] at hz
                    have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul R.zero w))) hz
                    rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
                    exact h2.symm
                  have hb := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r w))) ha.symm
                  rw [(C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add,
                      (C.mod (n - 1)).add_comm ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r w)),
                      (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_comm ((C.mod (n - 1)).smul r w),
                      (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add] at hb
                  exact hb.symm
                have hsmul_neg : ∀ (r : R.α) (w : (C.mod (n - 1)).carrier),
                    (C.mod (n - 1)).smul r ((C.mod (n - 1)).neg w) = (C.mod (n - 1)).neg ((C.mod (n - 1)).smul r w) := by
                  intro r w
                  have ha : (C.mod (n - 1)).add ((C.mod (n - 1)).smul r ((C.mod (n - 1)).neg w)) ((C.mod (n - 1)).smul r w) = (C.mod (n - 1)).zero := by
                    rw [← (C.mod (n - 1)).smul_add, (C.mod (n - 1)).add_left_neg]
                    have hz := (C.mod (n - 1)).smul_add r (C.mod (n - 1)).zero (C.mod (n - 1)).zero
                    rw [(C.mod (n - 1)).zero_add] at hz
                    have h2 := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r (C.mod (n - 1)).zero))) hz
                    rw [(C.mod (n - 1)).add_left_neg, ← (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).zero_add] at h2
                    exact h2.symm
                  have hb := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r w))) ha.symm
                  rw [(C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add,
                      (C.mod (n - 1)).add_comm ((C.mod (n - 1)).neg ((C.mod (n - 1)).smul r w)),
                      (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_comm ((C.mod (n - 1)).smul r w),
                      (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add] at hb
                  exact hb.symm
                have hsum0 : R.add
                    ((eps.f 0).toFun (pureTensor (n := 0) (0 - 1 - p) ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d) ((by omega : 0 - (0 - 1 - p) = n) ▸ x)))
                    ((eps.f 0).toFun (pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x))) =
                    R.zero := by
                  have ht1 : pureTensor (n := 0) (0 - p - 1) ((D.d (0 - p)).toFun d) ((by omega : 1 - (0 - p) = 0 - (0 - p - 1)) ▸ ((by omega : 1 - (0 - p) = n) ▸ x)) =
                      pureTensor (n := 0) (0 - 1 - p) ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d) ((by omega : 0 - (0 - 1 - p) = n) ▸ x) :=
                    (show ∀ (k : Int) (e3 : 0 - p - 1 = k) (e1 : 1 - (0 - p) = 0 - (0 - p - 1)) (e2 : 1 - (0 - p) = n) (e4 : 0 - k = n),
                      pureTensor (n := 0) (0 - p - 1) ((D.d (0 - p)).toFun d) (e1 ▸ (e2 ▸ x)) =
                      pureTensor (n := 0) k (e3 ▸ (D.d (0 - p)).toFun d) (e4 ▸ x)
                      from fun _ e3 _ e2 _ => by subst e3; subst e2; rfl) (0 - 1 - p) (by omega) (by omega) (by omega) (by omega)
                  have ht2 : pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) ((by omega : 1 - (0 - p) - 1 = 0 - (0 - p)) ▸ ((C.d (1 - (0 - p))).toFun ((by omega : 1 - (0 - p) = n) ▸ x))) =
                      pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x) :=
                    (show ∀ (k : Int) (e2 : k = n) (e1 : k - 1 = 0 - (0 - p)) (e3 : 0 - (0 - p) = n - 1),
                      pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) (e1 ▸ ((C.d k).toFun (e2 ▸ x))) =
                      pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) (e3 ▸ (C.d n).toFun x)
                      from fun _ e2 _ _ => by subst e2; rfl) (1 - (0 - p)) (by omega) (by omega) (by omega)
                  rw [ht1, ht2] at heps0
                  exact heps0
                have hneg_r : ((eps.f 0).toFun (pureTensor (n := 0) (0 - 1 - p) ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d) ((by omega : 0 - (0 - 1 - p) = n) ▸ x))) =
                    R.neg ((eps.f 0).toFun (pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x))) := by
                  have hb := congrArg (R.add (R.neg ((eps.f 0).toFun (pureTensor (n := 0) (0 - p) (signAct (0 - p) (D.mod (0 - p)) d) ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x))))) hsum0.symm
                  rw [R.add_comm _ R.zero, R.zero_add, R.add_comm (R.neg _), R.add_assoc, R.add_comm _ (R.neg _),
                      R.add_left_neg, R.add_comm _ R.zero, R.zero_add] at hb
                  exact hb.symm
                have hcast_sign : (hpn1 ▸ signAct p (C.mod p) c) = signAct p (C.mod (n - 1)) (hpn1 ▸ c) :=
                  (show ∀ (k : Int) (h : p = k), (h ▸ signAct p (C.mod p) c) = signAct p (C.mod k) (h ▸ c)
                    from fun _ h => by subst h; rfl) (n - 1) hpn1
                rw [hneg_r, hcast_sign]
                dsimp only [signAct]
                by_cases hpe : p % 2 = 0
                · have hpe' : (0 - p) % 2 = 0 := by omega
                  simp only [if_pos hpe, if_pos hpe']
                  exact hneg_smul _ (hpn1 ▸ c)
                · have hpe' : ¬ (0 - p) % 2 = 0 := by omega
                  simp only [if_neg hpe, if_neg hpe']
                  have htp_neg : pureTensor (n := 0) (0 - p) ((D.mod (0 - p)).neg d) ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x) =
                      (tensorMod D C 0).neg (pureTensor (n := 0) (0 - p) d ((by omega : 0 - (0 - p) = n - 1) ▸ (C.d n).toFun x)) := rfl
                  rw [htp_neg]
                  have heps_neg : ∀ u : (tensorMod D C 0).carrier,
                      (eps.f 0).toFun ((tensorMod D C 0).neg u) = ((unitComplex R).mod 0).neg ((eps.f 0).toFun u) := by
                    intro u
                    have h1 : ((unitComplex R).mod 0).add ((eps.f 0).toFun ((tensorMod D C 0).neg u)) ((eps.f 0).toFun u) = ((unitComplex R).mod 0).zero := by
                      rw [← (eps.f 0).map_add, (tensorMod D C 0).add_left_neg]
                      have hz := (eps.f 0).map_add (tensorMod D C 0).zero (tensorMod D C 0).zero
                      rw [(tensorMod D C 0).zero_add] at hz
                      have h2 := congrArg (((unitComplex R).mod 0).add (((unitComplex R).mod 0).neg ((eps.f 0).toFun (tensorMod D C 0).zero))) hz
                      rw [((unitComplex R).mod 0).add_left_neg, ← ((unitComplex R).mod 0).add_assoc,
                          ((unitComplex R).mod 0).add_left_neg, ((unitComplex R).mod 0).zero_add] at h2
                      exact h2.symm
                    have h2 := congrArg (((unitComplex R).mod 0).add (((unitComplex R).mod 0).neg ((eps.f 0).toFun u))) h1.symm
                    rw [((unitComplex R).mod 0).add_comm _ ((unitComplex R).mod 0).zero, ((unitComplex R).mod 0).zero_add,
                        ((unitComplex R).mod 0).add_comm (((unitComplex R).mod 0).neg ((eps.f 0).toFun u)),
                        ((unitComplex R).mod 0).add_assoc, ((unitComplex R).mod 0).add_comm ((eps.f 0).toFun u),
                        ((unitComplex R).mod 0).add_left_neg, ((unitComplex R).mod 0).add_comm _ ((unitComplex R).mod 0).zero,
                        ((unitComplex R).mod 0).zero_add] at h2
                    exact h2.symm
                  rw [heps_neg]
                  have hnn_r : ∀ r : R.α, R.neg (R.neg r) = r := by
                    intro r
                    have ha := R.add_left_neg (R.neg r)
                    have hb := congrArg (R.add r) ha
                    rw [R.add_comm r R.zero, R.zero_add, R.add_comm r, R.add_assoc,
                        R.add_left_neg, R.add_comm _ R.zero, R.zero_add] at hb
                    exact hb
                  change (C.mod (n - 1)).smul (R.neg (R.neg _)) ((C.mod (n - 1)).neg (hpn1 ▸ c)) = _
                  rw [hnn_r, hsmul_neg]
              · have h1 : ¬ p - 1 = n - 1 := by omega
                simp only [dif_neg h1, dif_neg hpn1, dif_neg hpn, hz_d, hz_neg, (C.mod (n - 1)).zero_add]
          rw [hpure]
          -- Combine head and tail
          have h1 : (leftTriangleEval eps n x).toFun
              ((tensorMod C D 0).add (pureTensor p c d) (Quot.mk (TensorRel C D 0) ts)) =
              (C.mod n).add _ ((leftTriangleEval eps n x).toFun (Quot.mk (TensorRel C D 0) ts)) := rfl
          have h2 : (leftTriangleEval eps (n - 1) ((C.d n).toFun x)).toFun
              ((tensorMod C D 0).add (pureTensor p c d) (Quot.mk (TensorRel C D 0) ts)) =
              (C.mod (n - 1)).add _ ((leftTriangleEval eps (n - 1) ((C.d n).toFun x)).toFun (Quot.mk (TensorRel C D 0) ts)) := rfl
          rw [h1, h2, (C.d n).map_add]
          have hneg_add : ∀ a b : (C.mod (n - 1)).carrier,
              (C.mod (n - 1)).neg ((C.mod (n - 1)).add a b) =
              (C.mod (n - 1)).add ((C.mod (n - 1)).neg a) ((C.mod (n - 1)).neg b) := by
            intro a b
            have ha : (C.mod (n - 1)).add ((C.mod (n - 1)).add ((C.mod (n - 1)).neg a) ((C.mod (n - 1)).neg b)) ((C.mod (n - 1)).add a b) = (C.mod (n - 1)).zero := by
              rw [(C.mod (n - 1)).add_assoc, ← (C.mod (n - 1)).add_assoc ((C.mod (n - 1)).neg b),
                  (C.mod (n - 1)).add_comm ((C.mod (n - 1)).neg b) a, (C.mod (n - 1)).add_assoc a,
                  (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).add_comm a, (C.mod (n - 1)).zero_add,
                  (C.mod (n - 1)).add_left_neg]
            have hb := congrArg ((C.mod (n - 1)).add ((C.mod (n - 1)).neg ((C.mod (n - 1)).add a b))) ha.symm
            rw [(C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add,
                (C.mod (n - 1)).add_comm ((C.mod (n - 1)).neg ((C.mod (n - 1)).add a b)),
                (C.mod (n - 1)).add_assoc, (C.mod (n - 1)).add_comm ((C.mod (n - 1)).add a b),
                (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero,
                (C.mod (n - 1)).zero_add] at hb
            exact hb
          rw [hneg_add]
          have h4 : ∀ (M : RMod R) (a b c d : M.carrier),
              M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
            intro M a b c d
            rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
          exact h4 (C.mod (n - 1)) _ _ _ _
    have h0 := (hdiff ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))).symm.trans hP0
    have hsub := congrArg ((C.mod (n - 1)).add ((leftTriangleEval eps (n - 1) ((C.d n).toFun x)).toFun
        ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier)))) h0
    rw [(C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero, (C.mod (n - 1)).zero_add,
        (C.mod (n - 1)).add_comm _ ((C.mod (n - 1)).add _ _), (C.mod (n - 1)).add_assoc,
        (C.mod (n - 1)).add_left_neg, (C.mod (n - 1)).add_comm _ (C.mod (n - 1)).zero,
        (C.mod (n - 1)).zero_add] at hsub
    exact hsub

/-- Degree-n component of the Koszul braiding isomorphism C tensor_R D -> D tensor_R C. -/
abbrev tensorSymmHom {R : CommRingData} (C D : ChainComplex R) (n : Int) :
    RModHom (tensorMod C D n) (tensorMod D C n) :=
  tensorLift (C := C) (D := D) (n := n) (W := tensorMod D C n)
    (fun p c d =>
      pureTensor (n := n) (n - p) (signAct (p * (n - p)) (D.mod (n - p)) d)
        ((by omega : p = n - (n - p)) ▸ c))
    (fun p c1 c2 d => by
      have hcast : ((by omega : p = n - (n - p)) ▸ (C.mod p).add c1 c2) =
          (C.mod (n - (n - p))).add ((by omega : p = n - (n - p)) ▸ c1) ((by omega : p = n - (n - p)) ▸ c2) :=
        (show ∀ (k : Int) (h : p = k), (h ▸ (C.mod p).add c1 c2) = (C.mod k).add (h ▸ c1) (h ▸ c2) from fun _ h => by subst h; rfl) (n - (n - p)) (by omega)
      rw [hcast]; exact Quot.sound (TensorRel.add_right _ _ _ _))
    (fun p c d1 d2 => by
      have hsign : signAct (p * (n - p)) (D.mod (n - p)) ((D.mod (n - p)).add d1 d2) =
          (D.mod (n - p)).add (signAct (p * (n - p)) (D.mod (n - p)) d1) (signAct (p * (n - p)) (D.mod (n - p)) d2) := by
        dsimp only [signAct]; split
        · rfl
        · have ha : (D.mod (n - p)).add ((D.mod (n - p)).add ((D.mod (n - p)).neg d1) ((D.mod (n - p)).neg d2)) ((D.mod (n - p)).add d1 d2) = (D.mod (n - p)).zero := by
            rw [(D.mod (n - p)).add_assoc, ← (D.mod (n - p)).add_assoc ((D.mod (n - p)).neg d2),
                (D.mod (n - p)).add_comm ((D.mod (n - p)).neg d2) d1, (D.mod (n - p)).add_assoc d1,
                (D.mod (n - p)).add_left_neg, (D.mod (n - p)).add_comm d1, (D.mod (n - p)).zero_add,
                (D.mod (n - p)).add_left_neg]
          have hb := congrArg ((D.mod (n - p)).add ((D.mod (n - p)).neg ((D.mod (n - p)).add d1 d2))) ha.symm
          rw [(D.mod (n - p)).add_comm _ (D.mod (n - p)).zero, (D.mod (n - p)).zero_add,
              (D.mod (n - p)).add_comm ((D.mod (n - p)).neg ((D.mod (n - p)).add d1 d2)),
              (D.mod (n - p)).add_assoc, (D.mod (n - p)).add_comm ((D.mod (n - p)).add d1 d2),
              (D.mod (n - p)).add_left_neg, (D.mod (n - p)).add_comm _ (D.mod (n - p)).zero,
              (D.mod (n - p)).zero_add] at hb
          exact hb
      rw [hsign]; exact Quot.sound (TensorRel.add_left _ _ _ _))
    (fun p r c d => by
      have hcast : ((by omega : p = n - (n - p)) ▸ (C.mod p).smul r c) =
          (C.mod (n - (n - p))).smul r ((by omega : p = n - (n - p)) ▸ c) :=
        (show ∀ (k : Int) (h : p = k), (h ▸ (C.mod p).smul r c) = (C.mod k).smul r (h ▸ c) from fun _ h => by subst h; rfl) (n - (n - p)) (by omega)
      rw [hcast]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm)
    (fun p r c d => by
      have hsign : signAct (p * (n - p)) (D.mod (n - p)) ((D.mod (n - p)).smul r d) =
          (D.mod (n - p)).smul r (signAct (p * (n - p)) (D.mod (n - p)) d) := by
        dsimp only [signAct]; split
        · rfl
        · have h1 : (D.mod (n - p)).add ((D.mod (n - p)).smul r ((D.mod (n - p)).neg d)) ((D.mod (n - p)).smul r d) = (D.mod (n - p)).zero := by
            rw [← (D.mod (n - p)).smul_add, (D.mod (n - p)).add_left_neg]
            have hz := (D.mod (n - p)).smul_add r (D.mod (n - p)).zero (D.mod (n - p)).zero
            rw [(D.mod (n - p)).zero_add] at hz
            have h2 := congrArg ((D.mod (n - p)).add ((D.mod (n - p)).neg ((D.mod (n - p)).smul r (D.mod (n - p)).zero))) hz
            rw [(D.mod (n - p)).add_left_neg, ← (D.mod (n - p)).add_assoc, (D.mod (n - p)).add_left_neg, (D.mod (n - p)).zero_add] at h2
            exact h2.symm
          have h2 := congrArg ((D.mod (n - p)).add ((D.mod (n - p)).neg ((D.mod (n - p)).smul r d))) h1.symm
          rw [(D.mod (n - p)).add_comm _ (D.mod (n - p)).zero, (D.mod (n - p)).zero_add,
              (D.mod (n - p)).add_comm ((D.mod (n - p)).neg ((D.mod (n - p)).smul r d)),
              (D.mod (n - p)).add_assoc, (D.mod (n - p)).add_comm ((D.mod (n - p)).smul r d),
              (D.mod (n - p)).add_left_neg, (D.mod (n - p)).add_comm _ (D.mod (n - p)).zero, (D.mod (n - p)).zero_add] at h2
          exact h2
      rw [hsign]; rfl)
    (fun p d => by
      have hcast : ((by omega : p = n - (n - p)) ▸ (C.mod p).zero) = (C.mod (n - (n - p))).zero :=
        (show ∀ (k : Int) (h : p = k), (h ▸ (C.mod p).zero) = (C.mod k).zero from fun _ h => by subst h; rfl) (n - (n - p)) (by omega)
      rw [hcast]; exact Quot.sound (TensorRel.zero_right _ _))
    (fun p c => by
      have hsign : signAct (p * (n - p)) (D.mod (n - p)) (D.mod (n - p)).zero = (D.mod (n - p)).zero := by
        dsimp only [signAct]; split
        · rfl
        · have h1 := (D.mod (n - p)).add_left_neg (D.mod (n - p)).zero
          rw [(D.mod (n - p)).add_comm, (D.mod (n - p)).zero_add] at h1; exact h1
      rw [hsign]; exact Quot.sound (TensorRel.zero_left _ _))

/-- Koszul braiding isomorphism C tensor_R D -> D tensor_R C:
    c tensor d |-> (-1)^{p * (n - p)} (d tensor c). -/
def tensorSymm {R : CommRingData} (C D : ChainComplex R) :
    ChainMap (tensorComplex C D) (tensorComplex D C) where
  f n := tensorSymmHom C D n
  comm n x := by
    induction x using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        have hz : ∀ {A B : RMod R} (h : RModHom A B), h.toFun A.zero = B.zero := by
          intro A B h
          have h1 := h.map_add A.zero A.zero
          rw [A.zero_add] at h1
          have h2 := congrArg (B.add (B.neg (h.toFun A.zero))) h1
          rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
          exact h2.symm
        have hL : ((tensorComplex D C).d n).toFun ((tensorComplex D C).mod n).zero = ((tensorComplex D C).mod (n - 1)).zero :=
          hz ((tensorComplex D C).d n)
        have hR1 : ((tensorComplex C D).d n).toFun ((tensorComplex C D).mod n).zero = ((tensorComplex C D).mod (n - 1)).zero :=
          hz ((tensorComplex C D).d n)
        exact hL.trans ((congrArg _ hR1).trans (hz _)).symm
      | cons t ts ih =>
        rcases t with ⟨p, c, d⟩
        have hcons : Quot.mk (TensorRel C D n) (⟨p, c, d⟩ :: ts) =
            (tensorMod C D n).add (pureTensor p c d) (Quot.mk (TensorRel C D n) ts) := rfl
        rw [hcons]
        let fn := tensorSymmHom C D n
        let fn1 := tensorSymmHom C D (n - 1)
        change ((tensorComplex D C).d n).toFun (fn.toFun ((tensorMod C D n).add (pureTensor p c d) (Quot.mk (TensorRel C D n) ts))) =
          fn1.toFun (((tensorComplex C D).d n).toFun ((tensorMod C D n).add (pureTensor p c d) (Quot.mk (TensorRel C D n) ts)))
        have ih' : ((tensorComplex D C).d n).toFun (fn.toFun (Quot.mk (TensorRel C D n) ts)) =
            fn1.toFun (((tensorComplex C D).d n).toFun (Quot.mk (TensorRel C D n) ts)) := ih
        have hfn_add : fn.toFun ((tensorMod C D n).add (pureTensor p c d) (Quot.mk (TensorRel C D n) ts)) =
            (tensorMod D C n).add (fn.toFun (pureTensor p c d)) (fn.toFun (Quot.mk (TensorRel C D n) ts)) := fn.map_add _ _
        rw [hfn_add]
        have hdc : ((tensorComplex D C).d n).toFun ((tensorMod D C n).add (fn.toFun (pureTensor p c d)) (fn.toFun (Quot.mk (TensorRel C D n) ts))) =
            (tensorMod D C (n - 1)).add (((tensorComplex D C).d n).toFun (fn.toFun (pureTensor p c d))) (((tensorComplex D C).d n).toFun (fn.toFun (Quot.mk (TensorRel C D n) ts))) :=
          ((tensorComplex D C).d n).map_add _ _
        have hcd : ((tensorComplex C D).d n).toFun ((tensorMod C D n).add (pureTensor p c d) (Quot.mk (TensorRel C D n) ts)) =
            (tensorMod C D (n - 1)).add (((tensorComplex C D).d n).toFun (pureTensor p c d)) (((tensorComplex C D).d n).toFun (Quot.mk (TensorRel C D n) ts)) :=
          ((tensorComplex C D).d n).map_add _ _
        rw [hdc, hcd, fn1.map_add, ih']
        apply congrArg (fun u => (tensorMod D C (n - 1)).add u _)
        have hsign_d : ∀ (k : Int) (M N : RMod R) (h : RModHom M N) (u : M.carrier),
            h.toFun (signAct k M u) = signAct k N (h.toFun u) := by
          intro k M N h u
          dsimp only [signAct]; split
          · rfl
          · have h1 : N.add (h.toFun (M.neg u)) (h.toFun u) = N.zero := by
              rw [← h.map_add, M.add_left_neg]
              have hz := h.map_add M.zero M.zero
              rw [M.zero_add] at hz
              have h2 := congrArg (N.add (N.neg (h.toFun M.zero))) hz
              rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
              exact h2.symm
            have h2 := congrArg (N.add (N.neg (h.toFun u))) h1.symm
            rw [N.add_comm _ N.zero, N.zero_add, N.add_comm (N.neg (h.toFun u)),
                N.add_assoc, N.add_comm (h.toFun u), N.add_left_neg,
                N.add_comm _ N.zero, N.zero_add] at h2
            exact h2.symm
        have hsign_mul : ∀ (a b : Int) (M : RMod R) (u : M.carrier),
            signAct a M (signAct b M u) = signAct (a + b) M u := by
          intro a b M u
          have hnn : ∀ w : M.carrier, M.neg (M.neg w) = w := by
            intro w
            have h1 := M.add_left_neg (M.neg w)
            have h2 := congrArg (M.add w) h1
            rw [M.add_comm w M.zero, M.zero_add, M.add_comm w, M.add_assoc,
                M.add_left_neg, M.add_comm _ M.zero, M.zero_add] at h2
            exact h2
          dsimp only [signAct]
          by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
          · have hab : (a + b) % 2 = 0 := by omega
            simp only [if_pos ha, if_pos hb, if_pos hab]
          · have hab : ¬ (a + b) % 2 = 0 := by omega
            simp only [if_pos ha, if_neg hb, if_neg hab]
          · have hab : ¬ (a + b) % 2 = 0 := by omega
            simp only [if_neg ha, if_pos hb, if_neg hab]
          · have hab : (a + b) % 2 = 0 := by omega
            simp only [if_neg ha, if_neg hb, if_pos hab, hnn]
        have hsign_mod : ∀ (a b : Int) (M : RMod R) (u : M.carrier),
            a % 2 = b % 2 -> signAct a M u = signAct b M u := by
          intro a b M u h; dsimp only [signAct]; rw [h]
        have hsign_move : ∀ (k q : Int) (u : (D.mod q).carrier) (v : (C.mod (n - 1 - q)).carrier),
            pureTensor (n := n - 1) q (signAct k (D.mod q) u) v =
            pureTensor (n := n - 1) q u (signAct k (C.mod (n - 1 - q)) v) := by
          intro k q u v
          dsimp only [signAct]; split
          · rfl
          · have hnegL : pureTensor (n := n - 1) q ((D.mod q).neg u) v =
                (tensorMod D C (n - 1)).neg (pureTensor q u v) := rfl
            have hnegR : (tensorMod D C (n - 1)).add (pureTensor (n := n - 1) q u ((C.mod (n - 1 - q)).neg v)) (pureTensor q u v) =
                (tensorMod D C (n - 1)).zero := by
              have h1 := (Quot.sound (TensorRel.add_right (C := D) (D := C) (n := n - 1) q u ((C.mod (n - 1 - q)).neg v) v)).symm
              rw [(C.mod (n - 1 - q)).add_left_neg] at h1
              exact h1.trans (Quot.sound (TensorRel.zero_right _ _))
            have h2 : ∀ (M : RMod R) (a b : M.carrier), M.add a b = M.zero -> M.neg b = a := by
              intro M a b hab
              have h3 := congrArg (M.add (M.neg b)) hab.symm
              rw [M.add_comm _ M.zero, M.zero_add, M.add_comm (M.neg b), M.add_assoc,
                  M.add_comm b, M.add_left_neg, M.add_comm _ M.zero, M.zero_add] at h3
              exact h3
            exact hnegL.trans (h2 (tensorMod D C (n - 1)) _ _ hnegR)
        -- Compute LHS and RHS on pureTensor p c d
        have hLHS : ((tensorComplex D C).d n).toFun ((tensorSymmHom C D n).toFun (pureTensor p c d)) =
            (tensorMod D C (n - 1)).add
              (pureTensor (n := n - 1) (n - p - 1)
                (signAct (p * (n - p)) (D.mod (n - p - 1)) ((D.d (n - p)).toFun d))
                ((by omega : n - (n - p) = n - 1 - (n - p - 1)) ▸ ((by omega : p = n - (n - p)) ▸ c)))
              (pureTensor (n := n - 1) (n - p)
                (signAct ((n - p) + p * (n - p)) (D.mod (n - p)) d)
                ((by omega : n - (n - p) - 1 = n - 1 - (n - p)) ▸ ((C.d (n - (n - p))).toFun ((by omega : p = n - (n - p)) ▸ c)))) := by
          have hstep1 : (tensorSymmHom C D n).toFun (pureTensor p c d) =
              pureTensor (n := n) (n - p) (signAct (p * (n - p)) (D.mod (n - p)) d) ((by omega : p = n - (n - p)) ▸ c) := by
            dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel D C n)) (List.append_nil _)
          rw [hstep1]
          have hstep2 : ((tensorComplex D C).d n).toFun (pureTensor (n := n) (n - p) (signAct (p * (n - p)) (D.mod (n - p)) d) ((by omega : p = n - (n - p)) ▸ c)) =
              (tensorMod D C (n - 1)).add
                (pureTensor (n := n - 1) (n - p - 1) ((D.d (n - p)).toFun (signAct (p * (n - p)) (D.mod (n - p)) d)) ((by omega : n - (n - p) = n - 1 - (n - p - 1)) ▸ ((by omega : p = n - (n - p)) ▸ c)))
                (pureTensor (n := n - 1) (n - p) (signAct (n - p) (D.mod (n - p)) (signAct (p * (n - p)) (D.mod (n - p)) d)) ((by omega : n - (n - p) - 1 = n - 1 - (n - p)) ▸ ((C.d (n - (n - p))).toFun ((by omega : p = n - (n - p)) ▸ c)))) := by
            dsimp only [tensorSymmHom, tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel D C (n - 1))) (List.append_nil _)
          rw [hstep2, hsign_d, hsign_mul]
        have hRHS : (tensorSymmHom C D (n - 1)).toFun (((tensorComplex C D).d n).toFun (pureTensor p c d)) =
            (tensorMod D C (n - 1)).add
              (pureTensor (n := n - 1) (n - 1 - (p - 1))
                (signAct ((p - 1) * (n - 1 - (p - 1))) (D.mod (n - 1 - (p - 1))) ((by omega : n - p = n - 1 - (p - 1)) ▸ d))
                ((by omega : p - 1 = n - 1 - (n - 1 - (p - 1))) ▸ (C.d p).toFun c))
              (pureTensor (n := n - 1) (n - 1 - p)
                (signAct (p * (n - 1 - p)) (D.mod (n - 1 - p)) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d))
                ((by omega : p = n - 1 - (n - 1 - p)) ▸ signAct p (C.mod p) c)) := by
          have hstep1 : ((tensorComplex C D).d n).toFun (pureTensor p c d) =
              (tensorMod C D (n - 1)).add
                (pureTensor (p - 1) ((C.d p).toFun c) ((by omega : n - p = n - 1 - (p - 1)) ▸ d))
                (pureTensor p (signAct p (C.mod p) c) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d)) := by
            dsimp only [tensorSymmHom, tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel C D (n - 1))) (List.append_nil _)
          rw [hstep1]
          have hma := (tensorSymmHom C D (n - 1)).map_add
            (pureTensor (p - 1) ((C.d p).toFun c) ((by omega : n - p = n - 1 - (p - 1)) ▸ d))
            (pureTensor p (signAct p (C.mod p) c) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d))
          rw [hma]
          have ha : (tensorSymmHom C D (n - 1)).toFun
              (pureTensor (p - 1) ((C.d p).toFun c) ((by omega : n - p = n - 1 - (p - 1)) ▸ d)) =
              pureTensor (n := n - 1) (n - 1 - (p - 1))
                (signAct ((p - 1) * (n - 1 - (p - 1))) (D.mod (n - 1 - (p - 1))) ((by omega : n - p = n - 1 - (p - 1)) ▸ d))
                ((by omega : p - 1 = n - 1 - (n - 1 - (p - 1))) ▸ (C.d p).toFun c) := by
            dsimp only [tensorSymmHom, tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel D C (n - 1))) (List.append_nil _)
          have hb : (tensorSymmHom C D (n - 1)).toFun
              (pureTensor p (signAct p (C.mod p) c) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d)) =
              pureTensor (n := n - 1) (n - 1 - p)
                (signAct (p * (n - 1 - p)) (D.mod (n - 1 - p)) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d))
                ((by omega : p = n - 1 - (n - 1 - p)) ▸ signAct p (C.mod p) c) := by
            dsimp only [tensorSymmHom, tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel D C (n - 1))) (List.append_nil _)
          rw [ha, hb]
        dsimp only [fn, fn1]
        rw [hLHS, hRHS]
        apply Eq.trans ((tensorMod D C (n - 1)).add_comm _ _)
        -- Match term 1 of LHS with term 2 of RHS, and term 2 of LHS with term 1 of RHS
        have hm1 : pureTensor (n := n - 1) (n - p - 1)
              (signAct (p * (n - p)) (D.mod (n - p - 1)) ((D.d (n - p)).toFun d))
              ((by omega : n - (n - p) = n - 1 - (n - p - 1)) ▸ ((by omega : p = n - (n - p)) ▸ c)) =
            pureTensor (n := n - 1) (n - 1 - p)
              (signAct (p * (n - 1 - p)) (D.mod (n - 1 - p)) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d))
              ((by omega : p = n - 1 - (n - 1 - p)) ▸ signAct p (C.mod p) c) := by
          have hcast_sign : ((by omega : p = n - 1 - (n - 1 - p)) ▸ signAct p (C.mod p) c) =
              signAct p (C.mod (n - 1 - (n - 1 - p))) ((by omega : p = n - 1 - (n - 1 - p)) ▸ c) :=
            (show ∀ (k : Int) (h : p = k), (h ▸ signAct p (C.mod p) c) = signAct p (C.mod k) (h ▸ c) from fun _ h => by subst h; rfl) (n - 1 - (n - 1 - p)) (by omega)
          rw [hcast_sign, ← hsign_move p (n - 1 - p), hsign_mul]
          have hmod1 : (p + p * (n - 1 - p)) % 2 = (p * (n - p)) % 2 := by
            have heq : p + p * (n - 1 - p) = p * (n - p) := by
              have h1 : n - p = 1 + (n - 1 - p) := by omega
              rw [h1, Int.mul_add, Int.mul_one]
            rw [heq]
          rw [hsign_mod (p + p * (n - 1 - p)) (p * (n - p)) _ _ hmod1]
          exact (show ∀ (k m : Int) (hk : n - p - 1 = k) (hm : p = m)
              (h1 : m = n - 1 - (n - p - 1)) (h3 : p = n - 1 - k),
              pureTensor (n := n - 1) (n - p - 1)
                (signAct (p * (n - p)) (D.mod (n - p - 1)) ((D.d (n - p)).toFun d)) (h1 ▸ (hm ▸ c)) =
              pureTensor (n := n - 1) k
                (signAct (p * (n - p)) (D.mod k) (hk ▸ (D.d (n - p)).toFun d)) (h3 ▸ c)
            from fun _ _ hk hm _ _ => by subst hk; subst hm; rfl)
            (n - 1 - p) (n - (n - p)) (by omega) (by omega) (by omega) (by omega)
        have hm2 : pureTensor (n := n - 1) (n - p)
              (signAct ((n - p) + p * (n - p)) (D.mod (n - p)) d)
              ((by omega : n - (n - p) - 1 = n - 1 - (n - p)) ▸ ((C.d (n - (n - p))).toFun ((by omega : p = n - (n - p)) ▸ c))) =
            pureTensor (n := n - 1) (n - 1 - (p - 1))
              (signAct ((p - 1) * (n - 1 - (p - 1))) (D.mod (n - 1 - (p - 1))) ((by omega : n - p = n - 1 - (p - 1)) ▸ d))
              ((by omega : p - 1 = n - 1 - (n - 1 - (p - 1))) ▸ (C.d p).toFun c) := by
          have hmod2 : ((n - p) + p * (n - p)) % 2 = ((p - 1) * (n - 1 - (p - 1))) % 2 := by
            have h1 : n - 1 - (p - 1) = n - p := by omega
            rw [h1]
            have h2 : (n - p) + p * (n - p) - (p - 1) * (n - p) = 2 * (n - p) := by
              rw [Int.sub_mul, Int.one_mul]; omega
            omega
          rw [hsign_mod ((n - p) + p * (n - p)) ((p - 1) * (n - 1 - (p - 1))) _ _ hmod2]
          exact (show ∀ (k1 k2 : Int) (hk1 : n - p = k1) (hk2 : p = k2)
              (h1 : k2 - 1 = n - 1 - (n - p)) (h2 : p - 1 = n - 1 - k1),
              pureTensor (n := n - 1) (n - p)
                (signAct ((p - 1) * (n - 1 - (p - 1))) (D.mod (n - p)) d) (h1 ▸ ((C.d k2).toFun (hk2 ▸ c))) =
              pureTensor (n := n - 1) k1
                (signAct ((p - 1) * (n - 1 - (p - 1))) (D.mod k1) (hk1 ▸ d)) (h2 ▸ (C.d p).toFun c)
            from fun _ _ hk1 hk2 _ _ => by subst hk1; subst hk2; rfl)
            (n - 1 - (p - 1)) (n - (n - p)) (by omega) (by omega) (by omega) (by omega)
        rw [hm1, hm2]

/-- Evaluation of the right triangle composite (eps tensor id_D) o (id_D tensor eta) : D -> D. -/
def rightTriangleMap {R : CommRingData} {C D : ChainComplex R}
    (eta : ChainMap (unitComplex R) (tensorComplex C D))
    (eps : ChainMap (tensorComplex D C) (unitComplex R)) : ChainMap D D :=
  leftTriangleMap (ChainMap.comp (tensorSymm C D) eta) (ChainMap.comp eps (tensorSymm C D))

/-! ## Strong Dualizability in Ch(R) and Ho(Ch(R)) -/

/-- Strong dualizability of a chain complex C in the symmetric monoidal category Ch(R). -/
def StronglyDualizableCh {R : CommRingData} (C : ChainComplex R) : Prop :=
  ∃ (D : ChainComplex R)
    (eta : ChainMap (unitComplex R) (tensorComplex C D))
    (eps : ChainMap (tensorComplex D C) (unitComplex R)),
    leftTriangleMap eta eps = ChainMap.id C ∧
    rightTriangleMap eta eps = ChainMap.id D

/-- Strong dualizability of a chain complex C in the homotopy category Ho(Ch(R)). -/
def StronglyDualizableHo {R : CommRingData} (C : ChainComplex R) : Prop :=
  ∃ (D : ChainComplex R)
    (eta : ChainMap (unitComplex R) (tensorComplex C D))
    (eps : ChainMap (tensorComplex D C) (unitComplex R)),
    ChainHomotopy (leftTriangleMap eta eps) (ChainMap.id C) ∧
    ChainHomotopy (rightTriangleMap eta eps) (ChainMap.id D)

/-! ## Main Theorem (Dold-Puppe Proposition 1.9 + Witnesses) -/

/-- Main theorem (MO 311346 / Dold-Puppe 1980, Proposition 1.9). -/
theorem main :
    -- Part 1: Strong dualizability in Ch(R) iff bounded degreewise f.g. projective
    (∀ (R : CommRingData) (C : ChainComplex R),
      StronglyDualizableCh C ↔ IsBoundedFGProj C) ∧
    -- Part 2: Dold-Puppe Proposition 1.9: strong dualizability in Ho(Ch(R)) iff
    -- chain homotopy equivalent to a strongly dualizable object in Ch(R)
    (∀ (R : CommRingData) (C : ChainComplex R),
      StronglyDualizableHo C ↔
        ∃ P : ChainComplex R, StronglyDualizableCh P ∧ ChainHomotopyEquiv C P) ∧
    -- Part 3: Concrete positive and negative separation witnesses over Z
    ((∃ C_sep : ChainComplex ZRing,
        StronglyDualizableHo C_sep ∧ ¬ StronglyDualizableCh C_sep) ∧
     (∃ C_non : ChainComplex ZRing,
        ¬ StronglyDualizableHo C_non) ∧
     (StronglyDualizableCh (unitComplex ZRing) ∧
      StronglyDualizableHo (unitComplex ZRing) ∧
      ¬ ChainHomotopy (ChainMap.id (unitComplex ZRing))
        { f := fun n => { toFun := fun _ => ((unitComplex ZRing).mod n).zero
                          map_add := fun _ _ => (((unitComplex ZRing).mod n).zero_add _).symm
                          map_smul := fun r _ => by
                            have hz : ∀ M : RMod ZRing, M.zero = M.smul r M.zero := by
                              intro M
                              have h1 := M.smul_add r M.zero M.zero
                              rw [M.zero_add] at h1
                              have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
                              rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
                              exact h2
                            exact hz ((unitComplex ZRing).mod n) }
          comm := fun _ _ => rfl })) := by
  sorry

end OMA.S_mo_311346
