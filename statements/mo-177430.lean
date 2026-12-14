import Mathlib.Init

/-!
# Base-change morphism between the tensored long exact sequence and the fiber cohomology sequence

For a projective morphism `f : X → Y` over an affine base `Y = Spec R`, a closed point `y ∈ Y`
with residue field `k` (viewed as an `R`-module), and a short exact sequence of locally free
sheaves `0 → F' → F → F'' → 0` on `X`, computing `R^n f_*` and `H^n(X_y, i^*(-))` via a finite
affine open cover (Čech complexes) reduces the comparison of
  (1) `0 → R^0 f_* F' ⊗ k → R^0 f_* F ⊗ k → R^0 f_* F'' ⊗ k → R^1 f_* F' ⊗ k → ...`
and
  (2) `0 → H^0(i^* F') → H^0(i^* F) → H^0(i^* F'') → H^1(i^* F') → ...`
to a short exact sequence of cochain complexes of `R`-modules
  `0 → C' → C → C'' → 0`
that remains exact after tensoring with an `R`-module `M`.

We formalize `R`-modules, quotient modules, tensor products over `R`, cochain complexes,
cohomology, connecting homomorphisms, and the canonical base-change maps
`H^n(D) ⊗_R M → H^n(D ⊗_R M)`, and state that:
1. The untensored cohomology long sequence and the fiber cohomology sequence (2) are exact,
   and the canonical base-change maps assemble into a morphism of cochain complexes from the
   tensored sequence (1) to the exact sequence (2) (commuting with all differentials, including
   the connecting homomorphisms).
2. The tensored sequence (1) may indeed fail to be exact in general, even when the short exact
   sequence of cochain complexes remains exact after tensoring with `M`.
-/

namespace OMA.S_mo_177430

universe u

/-- A commutative ring with unity. -/
structure CommRing where
  carrier : Type u
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure RModule (R : CommRing.{u}) where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-linear map between `R`-modules. -/
structure LinMap {R : CommRing.{u}} (M N : RModule R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- A submodule of an `R`-module `M`. -/
structure Submodule {R : CommRing.{u}} (M : RModule R) where
  mem : M.carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  smul_mem : ∀ r {x}, mem x → mem (M.smul r x)

/-- Equivalence relation defining the quotient module `M / S`. -/
def QuotRel {R : CommRing.{u}} (M : RModule R) (S : Submodule M) (x y : M.carrier) : Prop :=
  S.mem (M.add x (M.neg y))

/-- Underlying type of the quotient module `M / S`. -/
def QuotCarrier {R : CommRing.{u}} (M : RModule R) (S : Submodule M) : Type u :=
  Quot (QuotRel M S)

/-- Canonical projection `M → M / S`. -/
def quotMk {R : CommRing.{u}} (M : RModule R) (S : Submodule M) (x : M.carrier) :
    QuotCarrier M S :=
  Quot.mk (QuotRel M S) x

/-- The quotient `R`-module `M / S`. -/
def quotMod {R : CommRing.{u}} (M : RModule R) (S : Submodule M) : RModule R where
  carrier := QuotCarrier M S
  zero := quotMk M S M.zero
  add :=
    Quot.lift
      (fun x => Quot.lift (fun y => quotMk M S (M.add x y))
        (fun y1 y2 hy => Quot.sound (by
          show S.mem (M.add (M.add x y1) (M.neg (M.add x y2)))
          have add_zero_m : ∀ a : M.carrier, M.add a M.zero = a :=
            fun a => (M.add_comm a M.zero).trans (M.zero_add a)
          have add_neg_m : ∀ a : M.carrier, M.add a (M.neg a) = M.zero :=
            fun a => (M.add_comm a (M.neg a)).trans (M.neg_add_cancel a)
          have neg_add_m : ∀ a b : M.carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
            intro a b
            have h1 : M.add (M.neg (M.add a b)) (M.add a b) = M.zero := M.neg_add_cancel (M.add a b)
            have h2 : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
              calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
                  = M.add a (M.add b (M.add (M.neg a) (M.neg b))) := M.add_assoc _ _ _
                _ = M.add a (M.add (M.neg a) (M.add b (M.neg b))) := by
                      rw [← M.add_assoc b (M.neg a), M.add_comm b (M.neg a), M.add_assoc]
                _ = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := (M.add_assoc _ _ _).symm
                _ = M.add M.zero M.zero := by rw [add_neg_m, add_neg_m]
                _ = M.zero := M.zero_add _
            calc M.neg (M.add a b)
                = M.add (M.neg (M.add a b)) M.zero := (add_zero_m _).symm
              _ = M.add (M.neg (M.add a b)) (M.add (M.add a b) (M.add (M.neg a) (M.neg b))) := by
                    rw [h2]
              _ = M.add (M.add (M.neg (M.add a b)) (M.add a b)) (M.add (M.neg a) (M.neg b)) :=
                    (M.add_assoc _ _ _).symm
              _ = M.add M.zero (M.add (M.neg a) (M.neg b)) := by rw [h1]
              _ = M.add (M.neg a) (M.neg b) := M.zero_add _
          have heq : M.add (M.add x y1) (M.neg (M.add x y2)) = M.add y1 (M.neg y2) := by
            rw [neg_add_m, M.add_assoc, ← M.add_assoc y1 (M.neg x), M.add_comm y1 (M.neg x),
              M.add_assoc (M.neg x), ← M.add_assoc x (M.neg x), add_neg_m, M.zero_add]
          rw [heq]; exact hy)))
      (fun x1 x2 hx => by
        funext qy
        induction qy using Quot.ind with
        | _ y =>
        refine Quot.sound ?_
        show S.mem (M.add (M.add x1 y) (M.neg (M.add x2 y)))
        have add_zero_m : ∀ a : M.carrier, M.add a M.zero = a :=
          fun a => (M.add_comm a M.zero).trans (M.zero_add a)
        have add_neg_m : ∀ a : M.carrier, M.add a (M.neg a) = M.zero :=
          fun a => (M.add_comm a (M.neg a)).trans (M.neg_add_cancel a)
        have neg_add_m : ∀ a b : M.carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
          intro a b
          have h1 : M.add (M.neg (M.add a b)) (M.add a b) = M.zero := M.neg_add_cancel (M.add a b)
          have h2 : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
            calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
                = M.add a (M.add b (M.add (M.neg a) (M.neg b))) := M.add_assoc _ _ _
              _ = M.add a (M.add (M.neg a) (M.add b (M.neg b))) := by
                    rw [← M.add_assoc b (M.neg a), M.add_comm b (M.neg a), M.add_assoc]
              _ = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := (M.add_assoc _ _ _).symm
              _ = M.add M.zero M.zero := by rw [add_neg_m, add_neg_m]
              _ = M.zero := M.zero_add _
          calc M.neg (M.add a b)
              = M.add (M.neg (M.add a b)) M.zero := (add_zero_m _).symm
            _ = M.add (M.neg (M.add a b)) (M.add (M.add a b) (M.add (M.neg a) (M.neg b))) := by
                  rw [h2]
            _ = M.add (M.add (M.neg (M.add a b)) (M.add a b)) (M.add (M.neg a) (M.neg b)) :=
                  (M.add_assoc _ _ _).symm
            _ = M.add M.zero (M.add (M.neg a) (M.neg b)) := by rw [h1]
            _ = M.add (M.neg a) (M.neg b) := M.zero_add _
        have heq : M.add (M.add x1 y) (M.neg (M.add x2 y)) = M.add x1 (M.neg x2) := by
          rw [neg_add_m, M.add_assoc, ← M.add_assoc y (M.neg x2), M.add_comm y (M.neg x2),
            M.add_assoc (M.neg x2), add_neg_m, add_zero_m]
        rw [heq]; exact hx)
  neg :=
    Quot.lift (fun x => quotMk M S (M.neg x)) (fun x1 x2 hx => Quot.sound (by
      show S.mem (M.add (M.neg x1) (M.neg (M.neg x2)))
      have add_zero_m : ∀ a : M.carrier, M.add a M.zero = a :=
        fun a => (M.add_comm a M.zero).trans (M.zero_add a)
      have add_neg_m : ∀ a : M.carrier, M.add a (M.neg a) = M.zero :=
        fun a => (M.add_comm a (M.neg a)).trans (M.neg_add_cancel a)
      have neg_add_m : ∀ a b : M.carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
        intro a b
        have h1 : M.add (M.neg (M.add a b)) (M.add a b) = M.zero := M.neg_add_cancel (M.add a b)
        have h2 : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
          calc M.add (M.add a b) (M.add (M.neg a) (M.neg b))
              = M.add a (M.add b (M.add (M.neg a) (M.neg b))) := M.add_assoc _ _ _
            _ = M.add a (M.add (M.neg a) (M.add b (M.neg b))) := by
                  rw [← M.add_assoc b (M.neg a), M.add_comm b (M.neg a), M.add_assoc]
            _ = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := (M.add_assoc _ _ _).symm
            _ = M.add M.zero M.zero := by rw [add_neg_m, add_neg_m]
            _ = M.zero := M.zero_add _
        calc M.neg (M.add a b)
            = M.add (M.neg (M.add a b)) M.zero := (add_zero_m _).symm
          _ = M.add (M.neg (M.add a b)) (M.add (M.add a b) (M.add (M.neg a) (M.neg b))) := by
                rw [h2]
          _ = M.add (M.add (M.neg (M.add a b)) (M.add a b)) (M.add (M.neg a) (M.neg b)) :=
                (M.add_assoc _ _ _).symm
          _ = M.add M.zero (M.add (M.neg a) (M.neg b)) := by rw [h1]
          _ = M.add (M.neg a) (M.neg b) := M.zero_add _
      have heq : M.add (M.neg x1) (M.neg (M.neg x2)) = M.neg (M.add x1 (M.neg x2)) :=
        (neg_add_m x1 (M.neg x2)).symm
      rw [heq]; exact S.neg_mem hx))
  smul r :=
    Quot.lift (fun x => quotMk M S (M.smul r x)) (fun x1 x2 hx => Quot.sound (by
      show S.mem (M.add (M.smul r x1) (M.neg (M.smul r x2)))
      have add_zero_m : ∀ a : M.carrier, M.add a M.zero = a :=
        fun a => (M.add_comm a M.zero).trans (M.zero_add a)
      have add_neg_m : ∀ a : M.carrier, M.add a (M.neg a) = M.zero :=
        fun a => (M.add_comm a (M.neg a)).trans (M.neg_add_cancel a)
      have smul_neg_m : M.smul r (M.neg x2) = M.neg (M.smul r x2) := by
        have h0 : M.smul r M.zero = M.zero := by
          have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
            rw [← M.smul_add, M.zero_add]
          calc M.smul r M.zero
              = M.add (M.neg (M.smul r M.zero)) (M.add (M.smul r M.zero) (M.smul r M.zero)) := by
                  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add]
            _ = M.add (M.neg (M.smul r M.zero)) (M.smul r M.zero) := by rw [h1]
            _ = M.zero := M.neg_add_cancel _
        have h : M.add (M.smul r x2) (M.smul r (M.neg x2)) = M.zero := by
          rw [← M.smul_add, add_neg_m, h0]
        calc M.smul r (M.neg x2)
            = M.add M.zero (M.smul r (M.neg x2)) := (M.zero_add _).symm
          _ = M.add (M.add (M.neg (M.smul r x2)) (M.smul r x2)) (M.smul r (M.neg x2)) := by
                rw [M.neg_add_cancel]
          _ = M.add (M.neg (M.smul r x2)) (M.add (M.smul r x2) (M.smul r (M.neg x2))) :=
                M.add_assoc _ _ _
          _ = M.add (M.neg (M.smul r x2)) M.zero := by rw [h]
          _ = M.neg (M.smul r x2) := add_zero_m _
      have heq : M.add (M.smul r x1) (M.neg (M.smul r x2)) = M.smul r (M.add x1 (M.neg x2)) := by
        rw [M.smul_add, smul_neg_m]
      rw [heq]; exact S.smul_mem r hx))
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (quotMk M S) (M.add_assoc x y z)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (quotMk M S) (M.zero_add x)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (quotMk M S) (M.add_comm x y)
  neg_add_cancel a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (quotMk M S) (M.neg_add_cancel x)
  one_smul a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (quotMk M S) (M.one_smul x)
  mul_smul r s a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (quotMk M S) (M.mul_smul r s x)
  smul_add r a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (quotMk M S) (M.smul_add r x y)
  add_smul r s a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (quotMk M S) (M.add_smul r s x)

/-- Generating relations for the tensor product `M ⊗_R N` represented by formal sums
    `List (M.carrier × N.carrier)`. -/
inductive TensorRel {R : CommRing.{u}} (M N : RModule R) :
    List (M.carrier × N.carrier) → List (M.carrier × N.carrier) → Prop
  | add_comm (l1 l2 : List (M.carrier × N.carrier)) :
      TensorRel M N (l1 ++ l2) (l2 ++ l1)
  | zero_left (n : N.carrier) :
      TensorRel M N [(M.zero, n)] []
  | add_left (m1 m2 : M.carrier) (n : N.carrier) :
      TensorRel M N [(M.add m1 m2, n)] [(m1, n), (m2, n)]
  | add_right (m : M.carrier) (n1 n2 : N.carrier) :
      TensorRel M N [(m, N.add n1 n2)] [(m, n1), (m, n2)]
  | smul_mid (r : R.carrier) (m : M.carrier) (n : N.carrier) :
      TensorRel M N [(M.smul r m, n)] [(m, N.smul r n)]
  | append_left {l1 l2 : List (M.carrier × N.carrier)} (l : List (M.carrier × N.carrier)) :
      TensorRel M N l1 l2 → TensorRel M N (l ++ l1) (l ++ l2)
  | append_right {l1 l2 : List (M.carrier × N.carrier)} (l : List (M.carrier × N.carrier)) :
      TensorRel M N l1 l2 → TensorRel M N (l1 ++ l) (l2 ++ l)

/-- Underlying type of the tensor product `M ⊗_R N`. -/
def TensorCarrier {R : CommRing.{u}} (M N : RModule R) : Type u :=
  Quot (TensorRel M N)

/-- Elementary tensor `m ⊗ n` in `M ⊗_R N`. -/
def tmul {R : CommRing.{u}} {M N : RModule R} (m : M.carrier) (n : N.carrier) :
    TensorCarrier M N :=
  Quot.mk (TensorRel M N) [(m, n)]

/-- The tensor product `R`-module `M ⊗_R N`. -/
def tensorMod {R : CommRing.{u}} (M N : RModule R) : RModule R where
  carrier := TensorCarrier M N
  zero := Quot.mk (TensorRel M N) []
  add :=
    Quot.lift
      (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel M N) (l1 ++ l2))
        (fun _ _ h => Quot.sound (TensorRel.append_left l1 h)))
      (fun _ _ h => by
        funext q
        induction q using Quot.ind with | _ l2 =>
        exact Quot.sound (TensorRel.append_right l2 h))
  neg :=
    Quot.lift (fun l => Quot.mk (TensorRel M N) (l.map (fun p => (M.neg p.1, p.2))))
      (fun l1 l2 h => by
        have rel_smul : ∀ (r : R.carrier) {a b : List (M.carrier × N.carrier)},
            TensorRel M N a b →
            Quot.mk (TensorRel M N) (a.map (fun p => (M.smul r p.1, p.2))) =
            Quot.mk (TensorRel M N) (b.map (fun p => (M.smul r p.1, p.2))) := by
          intro r a b hab
          induction hab with
          | add_comm x y => simp only [List.map_append]; exact Quot.sound (TensorRel.add_comm _ _)
          | zero_left n =>
              simp only [List.map]
              have h0 : M.smul r M.zero = M.zero := by
                have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
                  rw [← M.smul_add, M.zero_add]
                calc M.smul r M.zero
                    = M.add (M.neg (M.smul r M.zero))
                        (M.add (M.smul r M.zero) (M.smul r M.zero)) := by
                        rw [← M.add_assoc, M.neg_add_cancel, M.zero_add]
                  _ = M.add (M.neg (M.smul r M.zero)) (M.smul r M.zero) := by rw [h1]
                  _ = M.zero := M.neg_add_cancel _
              rw [h0]; exact Quot.sound (TensorRel.zero_left n)
          | add_left m1 m2 n =>
              simp only [List.map, M.smul_add]; exact Quot.sound (TensorRel.add_left _ _ _)
          | add_right m n1 n2 =>
              simp only [List.map]; exact Quot.sound (TensorRel.add_right _ _ _)
          | smul_mid s m n =>
              simp only [List.map]
              calc Quot.mk (TensorRel M N) [(M.smul r (M.smul s m), n)]
                  = Quot.mk (TensorRel M N) [(M.smul (R.mul r s) m, n)] := by rw [M.mul_smul]
                _ = Quot.mk (TensorRel M N) [(M.smul (R.mul s r) m, n)] := by rw [R.mul_comm]
                _ = Quot.mk (TensorRel M N) [(M.smul s (M.smul r m), n)] := by rw [M.mul_smul]
                _ = Quot.mk (TensorRel M N) [(M.smul r m, N.smul s n)] :=
                      Quot.sound (TensorRel.smul_mid s (M.smul r m) n)
          | append_left l _ ih =>
              simp only [List.map_append]
              let g : Quot (TensorRel M N) → Quot (TensorRel M N) :=
                Quot.lift (fun x => Quot.mk (TensorRel M N)
                  ((l.map (fun p => (M.smul r p.1, p.2))) ++ x))
                  (fun _ _ hrel => Quot.sound (TensorRel.append_left _ hrel))
              exact congrArg g ih
          | append_right l _ ih =>
              simp only [List.map_append]
              let g : Quot (TensorRel M N) → Quot (TensorRel M N) :=
                Quot.lift (fun x => Quot.mk (TensorRel M N)
                  (x ++ (l.map (fun p => (M.smul r p.1, p.2)))))
                  (fun _ _ hrel => Quot.sound (TensorRel.append_right _ hrel))
              exact congrArg g ih
        have hzero_smul : ∀ m : M.carrier, M.smul R.zero m = M.zero := by
          intro m
          have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.smul R.zero m := by
            rw [← M.add_smul, R.zero_add]
          calc M.smul R.zero m
              = M.add (M.neg (M.smul R.zero m)) (M.add (M.smul R.zero m) (M.smul R.zero m)) := by
                  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add]
            _ = M.add (M.neg (M.smul R.zero m)) (M.smul R.zero m) := by rw [h1]
            _ = M.zero := M.neg_add_cancel _
        have hneg : ∀ m : M.carrier, M.neg m = M.smul (R.neg R.one) m := by
          intro m
          have hsum : M.add (M.smul (R.neg R.one) m) m = M.zero := by
            calc M.add (M.smul (R.neg R.one) m) m
                = M.add (M.smul (R.neg R.one) m) (M.smul R.one m) := by rw [M.one_smul]
              _ = M.smul (R.add (R.neg R.one) R.one) m := (M.add_smul _ _ _).symm
              _ = M.smul R.zero m := by rw [R.neg_add_cancel]
              _ = M.zero := hzero_smul m
          calc M.neg m
              = M.add M.zero (M.neg m) := (M.zero_add _).symm
            _ = M.add (M.add (M.smul (R.neg R.one) m) m) (M.neg m) := by rw [hsum]
            _ = M.add (M.smul (R.neg R.one) m) (M.add m (M.neg m)) := M.add_assoc _ _ _
            _ = M.add (M.smul (R.neg R.one) m) M.zero := by rw [M.add_comm m, M.neg_add_cancel]
            _ = M.smul (R.neg R.one) m := (M.add_comm _ _).trans (M.zero_add _)
        have hmap : ∀ l : List (M.carrier × N.carrier),
            l.map (fun p => (M.neg p.1, p.2)) = l.map (fun p => (M.smul (R.neg R.one) p.1, p.2)) := by
          intro l
          induction l with
          | nil => rfl
          | cons p t ih => simp only [List.map, hneg]
        rw [hmap l1, hmap l2]
        exact rel_smul (R.neg R.one) h)
  smul r :=
    Quot.lift (fun l => Quot.mk (TensorRel M N) (l.map (fun p => (M.smul r p.1, p.2))))
      (fun _ _ h => by
        induction h with
        | add_comm x y => simp only [List.map_append]; exact Quot.sound (TensorRel.add_comm _ _)
        | zero_left n =>
            simp only [List.map]
            have h0 : M.smul r M.zero = M.zero := by
              have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
                rw [← M.smul_add, M.zero_add]
              calc M.smul r M.zero
                  = M.add (M.neg (M.smul r M.zero)) (M.add (M.smul r M.zero) (M.smul r M.zero)) := by
                      rw [← M.add_assoc, M.neg_add_cancel, M.zero_add]
                _ = M.add (M.neg (M.smul r M.zero)) (M.smul r M.zero) := by rw [h1]
                _ = M.zero := M.neg_add_cancel _
            rw [h0]; exact Quot.sound (TensorRel.zero_left n)
        | add_left m1 m2 n =>
            simp only [List.map, M.smul_add]; exact Quot.sound (TensorRel.add_left _ _ _)
        | add_right m n1 n2 =>
            simp only [List.map]; exact Quot.sound (TensorRel.add_right _ _ _)
        | smul_mid s m n =>
            simp only [List.map]
            calc Quot.mk (TensorRel M N) [(M.smul r (M.smul s m), n)]
                = Quot.mk (TensorRel M N) [(M.smul (R.mul r s) m, n)] := by rw [M.mul_smul]
              _ = Quot.mk (TensorRel M N) [(M.smul (R.mul s r) m, n)] := by rw [R.mul_comm]
              _ = Quot.mk (TensorRel M N) [(M.smul s (M.smul r m), n)] := by rw [M.mul_smul]
              _ = Quot.mk (TensorRel M N) [(M.smul r m, N.smul s n)] :=
                    Quot.sound (TensorRel.smul_mid s (M.smul r m) n)
        | append_left l _ ih =>
            simp only [List.map_append]
            let g : Quot (TensorRel M N) → Quot (TensorRel M N) :=
              Quot.lift (fun x => Quot.mk (TensorRel M N)
                ((l.map (fun p => (M.smul r p.1, p.2))) ++ x))
                (fun _ _ hrel => Quot.sound (TensorRel.append_left _ hrel))
            exact congrArg g ih
        | append_right l _ ih =>
            simp only [List.map_append]
            let g : Quot (TensorRel M N) → Quot (TensorRel M N) :=
              Quot.lift (fun x => Quot.mk (TensorRel M N)
                (x ++ (l.map (fun p => (M.smul r p.1, p.2)))))
                (fun _ _ hrel => Quot.sound (TensorRel.append_right _ hrel))
            exact congrArg g ih)
  add_assoc a b c := by
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    induction c using Quot.ind with | _ l3 =>
    exact congrArg (Quot.mk (TensorRel M N)) (List.append_assoc l1 l2 l3)
  zero_add a := by
    induction a using Quot.ind with | _ _ =>
    rfl
  add_comm a b := by
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    exact Quot.sound (TensorRel.add_comm l1 l2)
  neg_add_cancel a := by
    induction a using Quot.ind with | _ l =>
    induction l with
    | nil => rfl
    | cons p t ih =>
        let addQ : Quot (TensorRel M N) → Quot (TensorRel M N) → Quot (TensorRel M N) :=
          Quot.lift
            (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel M N) (l1 ++ l2))
              (fun _ _ h => Quot.sound (TensorRel.append_left l1 h)))
            (fun _ _ h => by
              funext q
              induction q using Quot.ind with | _ l2 =>
        exact Quot.sound (TensorRel.append_right l2 h))
        have hpair : Quot.mk (TensorRel M N) [(M.neg p.1, p.2), p] = Quot.mk (TensorRel M N) [] :=
          (Quot.sound (TensorRel.add_left (M.neg p.1) p.1 p.2)).symm.trans
            (by rw [M.neg_add_cancel]; exact Quot.sound (TensorRel.zero_left p.2))
        have hc : ∀ x y z : List (M.carrier × N.carrier),
            addQ (Quot.mk (TensorRel M N) x) (addQ (Quot.mk (TensorRel M N) y)
              (Quot.mk (TensorRel M N) z)) =
            addQ (Quot.mk (TensorRel M N) y) (addQ (Quot.mk (TensorRel M N) x)
              (Quot.mk (TensorRel M N) z)) := by
          intro x y z
          show Quot.mk (TensorRel M N) (x ++ (y ++ z)) = Quot.mk (TensorRel M N) (y ++ (x ++ z))
          rw [← List.append_assoc, ← List.append_assoc]
          exact Quot.sound (TensorRel.append_right z (TensorRel.add_comm x y))
        calc Quot.mk (TensorRel M N)
              (((M.neg p.1, p.2) :: t.map (fun q => (M.neg q.1, q.2))) ++ (p :: t))
            = addQ (Quot.mk (TensorRel M N) [(M.neg p.1, p.2)])
                (addQ (Quot.mk (TensorRel M N) (t.map (fun q => (M.neg q.1, q.2))))
                  (addQ (Quot.mk (TensorRel M N) [p]) (Quot.mk (TensorRel M N) t))) := rfl
          _ = addQ (Quot.mk (TensorRel M N) [(M.neg p.1, p.2)])
                (addQ (Quot.mk (TensorRel M N) [p])
                  (addQ (Quot.mk (TensorRel M N) (t.map (fun q => (M.neg q.1, q.2))))
                    (Quot.mk (TensorRel M N) t))) := by rw [hc (t.map (fun q => (M.neg q.1, q.2))) [p] t]
          _ = addQ (Quot.mk (TensorRel M N) [(M.neg p.1, p.2), p])
                (Quot.mk (TensorRel M N) (t.map (fun q => (M.neg q.1, q.2)) ++ t)) := rfl
          _ = addQ (Quot.mk (TensorRel M N) []) (Quot.mk (TensorRel M N) []) := by
                have ih' : Quot.mk (TensorRel M N) (t.map (fun q => (M.neg q.1, q.2)) ++ t) =
                    Quot.mk (TensorRel M N) [] := ih
                rw [hpair, ih']
          _ = Quot.mk (TensorRel M N) [] := rfl
  one_smul a := by
    induction a using Quot.ind with | _ l =>
    have hmap : l.map (fun p => (M.smul R.one p.1, p.2)) = l := by
      induction l with
      | nil => rfl
      | cons p t ih => rcases p with ⟨pm, pn⟩; show (M.smul R.one pm, pn) :: _ = (pm, pn) :: t; rw [M.one_smul, ih]
    exact congrArg (Quot.mk (TensorRel M N)) hmap
  mul_smul r s a := by
    induction a using Quot.ind with | _ l =>
    have hmap : l.map (fun p => (M.smul (R.mul r s) p.1, p.2)) =
        (l.map (fun p => (M.smul s p.1, p.2))).map (fun p => (M.smul r p.1, p.2)) := by
      induction l with
      | nil => rfl
      | cons p t ih => show (M.smul (R.mul r s) p.1, p.2) :: _ = (M.smul r (M.smul s p.1), p.2) :: _; rw [M.mul_smul, ih]
    exact congrArg (Quot.mk (TensorRel M N)) hmap
  smul_add r a b := by
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    exact congrArg (Quot.mk (TensorRel M N)) List.map_append
  add_smul r s a := by
    induction a using Quot.ind with | _ l =>
    induction l with
    | nil => rfl
    | cons p t ih =>
        let addQ : Quot (TensorRel M N) → Quot (TensorRel M N) → Quot (TensorRel M N) :=
          Quot.lift
            (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel M N) (l1 ++ l2))
              (fun _ _ h => Quot.sound (TensorRel.append_left l1 h)))
            (fun _ _ h => by
              funext q
              induction q using Quot.ind with | _ l2 =>
        exact Quot.sound (TensorRel.append_right l2 h))
        have hhead : Quot.mk (TensorRel M N) [(M.smul (R.add r s) p.1, p.2)] =
            Quot.mk (TensorRel M N) [(M.smul r p.1, p.2), (M.smul s p.1, p.2)] := by
          rw [M.add_smul]
          exact Quot.sound (TensorRel.add_left _ _ _)
        have hc : ∀ x y z : List (M.carrier × N.carrier),
            addQ (Quot.mk (TensorRel M N) x) (addQ (Quot.mk (TensorRel M N) y)
              (Quot.mk (TensorRel M N) z)) =
            addQ (Quot.mk (TensorRel M N) y) (addQ (Quot.mk (TensorRel M N) x)
              (Quot.mk (TensorRel M N) z)) := by
          intro x y z
          show Quot.mk (TensorRel M N) (x ++ (y ++ z)) = Quot.mk (TensorRel M N) (y ++ (x ++ z))
          rw [← List.append_assoc, ← List.append_assoc]
          exact Quot.sound (TensorRel.append_right z (TensorRel.add_comm x y))
        calc Quot.mk (TensorRel M N)
              ((M.smul (R.add r s) p.1, p.2) :: t.map (fun q => (M.smul (R.add r s) q.1, q.2)))
            = addQ (Quot.mk (TensorRel M N) [(M.smul (R.add r s) p.1, p.2)])
                (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul (R.add r s) q.1, q.2)))) := rfl
          _ = addQ (Quot.mk (TensorRel M N) [(M.smul r p.1, p.2), (M.smul s p.1, p.2)])
                (addQ (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul r q.1, q.2))))
                  (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul s q.1, q.2))))) := by
                have ih' : Quot.mk (TensorRel M N) (t.map (fun q => (M.smul (R.add r s) q.1, q.2))) =
                    addQ (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul r q.1, q.2))))
                      (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul s q.1, q.2)))) := ih
                rw [hhead, ih']
          _ = addQ (Quot.mk (TensorRel M N) [(M.smul r p.1, p.2)])
                (addQ (Quot.mk (TensorRel M N) [(M.smul s p.1, p.2)])
                  (addQ (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul r q.1, q.2))))
                    (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul s q.1, q.2)))))) := rfl
          _ = addQ (Quot.mk (TensorRel M N) [(M.smul r p.1, p.2)])
                (addQ (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul r q.1, q.2))))
                  (addQ (Quot.mk (TensorRel M N) [(M.smul s p.1, p.2)])
                    (Quot.mk (TensorRel M N) (t.map (fun q => (M.smul s q.1, q.2)))))) :=
                by rw [hc [(M.smul s p.1, p.2)] (t.map (fun q => (M.smul r q.1, q.2))) (t.map (fun q => (M.smul s q.1, q.2)))]
          _ = Quot.mk (TensorRel M N)
                (((M.smul r p.1, p.2) :: t.map (fun q => (M.smul r q.1, q.2))) ++
                 ((M.smul s p.1, p.2) :: t.map (fun q => (M.smul s q.1, q.2)))) := rfl

/-- The induced `R`-linear map `f ⊗ id_N : M1 ⊗_R N → M2 ⊗_R N`. -/
def tensorMapLeft {R : CommRing.{u}} {M1 M2 : RModule R} (f : LinMap M1 M2) (N : RModule R) :
    LinMap (tensorMod M1 N) (tensorMod M2 N) where
  toFun :=
    Quot.lift (fun l => Quot.mk (TensorRel M2 N) (l.map (fun p => (f.toFun p.1, p.2))))
      (fun _ _ h => by
        have hzero : f.toFun M1.zero = M2.zero := by
          have h1 : M2.add (f.toFun M1.zero) (f.toFun M1.zero) = f.toFun M1.zero := by
            rw [← f.map_add, M1.zero_add]
          calc f.toFun M1.zero
              = M2.add (M2.neg (f.toFun M1.zero)) (M2.add (f.toFun M1.zero) (f.toFun M1.zero)) := by
                  rw [← M2.add_assoc, M2.neg_add_cancel, M2.zero_add]
            _ = M2.add (M2.neg (f.toFun M1.zero)) (f.toFun M1.zero) := by rw [h1]
            _ = M2.zero := M2.neg_add_cancel _
        induction h with
        | add_comm a b => simp only [List.map_append]; exact Quot.sound (TensorRel.add_comm _ _)
        | zero_left n => simp only [List.map, hzero]; exact Quot.sound (TensorRel.zero_left n)
        | add_left m1 m2 n =>
            simp only [List.map, f.map_add]; exact Quot.sound (TensorRel.add_left _ _ _)
        | add_right m n1 n2 => simp only [List.map]; exact Quot.sound (TensorRel.add_right _ _ _)
        | smul_mid r m n =>
            simp only [List.map, f.map_smul]; exact Quot.sound (TensorRel.smul_mid r _ _)
        | append_left l _ ih =>
            simp only [List.map_append]
            let g : Quot (TensorRel M2 N) → Quot (TensorRel M2 N) :=
              Quot.lift (fun x => Quot.mk (TensorRel M2 N)
                ((l.map (fun p => (f.toFun p.1, p.2))) ++ x))
                (fun _ _ hrel => Quot.sound (TensorRel.append_left _ hrel))
            exact congrArg g ih
        | append_right l _ ih =>
            simp only [List.map_append]
            let g : Quot (TensorRel M2 N) → Quot (TensorRel M2 N) :=
              Quot.lift (fun x => Quot.mk (TensorRel M2 N)
                (x ++ (l.map (fun p => (f.toFun p.1, p.2)))))
                (fun _ _ hrel => Quot.sound (TensorRel.append_right _ hrel))
            exact congrArg g ih)
  map_add a b := by
    induction a using Quot.ind with | _ l1 =>
    induction b using Quot.ind with | _ l2 =>
    exact congrArg (Quot.mk (TensorRel M2 N)) List.map_append
  map_smul r a := by
    induction a using Quot.ind with | _ l =>
    have hmap : (l.map (fun p => (M1.smul r p.1, p.2))).map (fun p => (f.toFun p.1, p.2)) =
        (l.map (fun p => (f.toFun p.1, p.2))).map (fun p => (M2.smul r p.1, p.2)) := by
      induction l with
      | nil => rfl
      | cons p t ih => simp only [List.map, f.map_smul, ih]
    exact congrArg (Quot.mk (TensorRel M2 N)) hmap

/-- A non-negatively graded cochain complex of `R`-modules. -/
structure CochainComplex (R : CommRing.{u}) where
  obj : Nat → RModule R
  d : (n : Nat) → LinMap (obj n) (obj (n + 1))
  d_comp_d : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- A morphism of cochain complexes of `R`-modules. -/
structure CochainMap {R : CommRing.{u}} (C D : CochainComplex R) where
  f : (n : Nat) → LinMap (C.obj n) (D.obj n)
  comm : ∀ n x, (D.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((C.d n).toFun x)

/-- Exactness of a short sequence `0 → C' → C → C'' → 0` of cochain complexes. -/
structure IsShortExact {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    (u : CochainMap C' C) (v : CochainMap C C'') : Prop where
  u_inj : ∀ n x y, (u.f n).toFun x = (u.f n).toFun y → x = y
  v_surj : ∀ n z, ∃ y, (v.f n).toFun y = z
  exact : ∀ n y, (v.f n).toFun y = (C''.obj n).zero ↔ ∃ x, (u.f n).toFun x = y

/-- Exactness of a cochain complex `0 → K^0 → K^1 → K^2 → ...` at every degree. -/
def IsExactComplex {R : CommRing.{u}} (K : CochainComplex R) : Prop :=
  (∀ x y, (K.d 0).toFun x = (K.d 0).toFun y → x = y) ∧
  (∀ m y, (K.d (m + 1)).toFun y = (K.obj (m + 2)).zero ↔ ∃ x, (K.d m).toFun x = y)

/-- Tensor product of a cochain complex `C` with an `R`-module `M`. -/
def tensorComplex {R : CommRing.{u}} (C : CochainComplex R) (M : RModule R) : CochainComplex R where
  obj n := tensorMod (C.obj n) M
  d n := tensorMapLeft (C.d n) M
  d_comp_d n x := by
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => rfl
    | cons p t ih =>
        show Quot.mk (TensorRel (C.obj (n + 2)) M)
            (((C.d (n + 1)).toFun ((C.d n).toFun p.1), p.2) ::
              (t.map (fun q => ((C.d n).toFun q.1, q.2))).map
                (fun q => ((C.d (n + 1)).toFun q.1, q.2))) =
          Quot.mk (TensorRel (C.obj (n + 2)) M) []
        rw [C.d_comp_d n p.1]
        have hzero : Quot.mk (TensorRel (C.obj (n + 2)) M) [((C.obj (n + 2)).zero, p.2)] =
            Quot.mk (TensorRel (C.obj (n + 2)) M) [] :=
          Quot.sound (TensorRel.zero_left p.2)
        let addQ : Quot (TensorRel (C.obj (n + 2)) M) → Quot (TensorRel (C.obj (n + 2)) M) →
            Quot (TensorRel (C.obj (n + 2)) M) :=
          (tensorMod (C.obj (n + 2)) M).add
        exact (congrArg (fun a => addQ a _) hzero).trans (congrArg (addQ _) ih)

/-- Induced morphism `f ⊗ id_M : C ⊗_R M → D ⊗_R M` of cochain complexes. -/
def tensorCochainMap {R : CommRing.{u}} {C D : CochainComplex R}
    (φ : CochainMap C D) (M : RModule R) :
    CochainMap (tensorComplex C M) (tensorComplex D M) where
  f n := tensorMapLeft (φ.f n) M
  comm n x := by
    induction x using Quot.ind with | _ l =>
    have hmap :
        (l.map (fun p => ((φ.f n).toFun p.1, p.2))).map (fun p => ((D.d n).toFun p.1, p.2)) =
        (l.map (fun p => ((C.d n).toFun p.1, p.2))).map (fun p => ((φ.f (n + 1)).toFun p.1, p.2)) := by
      induction l with
      | nil => rfl
      | cons p t ih => simp only [List.map, φ.comm n p.1, ih]
    exact congrArg (Quot.mk (TensorRel (D.obj (n + 1)) M)) hmap

/-- Degree-`n` cocycles `Z^n(C) = ker(d^n)` of a cochain complex `C`. -/
def Cocycle {R : CommRing.{u}} (C : CochainComplex R) (n : Nat) : Type u :=
  { x : (C.obj n).carrier // (C.d n).toFun x = (C.obj (n + 1)).zero }

/-- The `R`-module of degree-`n` cocycles `Z^n(C)`. -/
def cocycleMod {R : CommRing.{u}} (C : CochainComplex R) (n : Nat) : RModule R where
  carrier := Cocycle C n
  zero := ⟨(C.obj n).zero, by
    have h1 : (C.obj (n + 1)).add ((C.d n).toFun (C.obj n).zero) ((C.d n).toFun (C.obj n).zero) =
        (C.d n).toFun (C.obj n).zero := by
      rw [← (C.d n).map_add, (C.obj n).zero_add]
    calc (C.d n).toFun (C.obj n).zero
        = (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.d n).toFun (C.obj n).zero))
            ((C.obj (n + 1)).add ((C.d n).toFun (C.obj n).zero)
              ((C.d n).toFun (C.obj n).zero)) := by
            rw [← (C.obj (n + 1)).add_assoc, (C.obj (n + 1)).neg_add_cancel,
                (C.obj (n + 1)).zero_add]
      _ = (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.d n).toFun (C.obj n).zero))
            ((C.d n).toFun (C.obj n).zero) := by rw [h1]
      _ = (C.obj (n + 1)).zero := (C.obj (n + 1)).neg_add_cancel _⟩
  add x y := ⟨(C.obj n).add x.1 y.1, by rw [(C.d n).map_add, x.2, y.2, (C.obj (n + 1)).zero_add]⟩
  neg x := ⟨(C.obj n).neg x.1, by
    have hzero : (C.d n).toFun (C.obj n).zero = (C.obj (n + 1)).zero := by
      have h1 : (C.obj (n + 1)).add ((C.d n).toFun (C.obj n).zero) ((C.d n).toFun (C.obj n).zero) =
          (C.d n).toFun (C.obj n).zero := by
        rw [← (C.d n).map_add, (C.obj n).zero_add]
      calc (C.d n).toFun (C.obj n).zero
          = (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.d n).toFun (C.obj n).zero))
              ((C.obj (n + 1)).add ((C.d n).toFun (C.obj n).zero)
                ((C.d n).toFun (C.obj n).zero)) := by
              rw [← (C.obj (n + 1)).add_assoc, (C.obj (n + 1)).neg_add_cancel,
                  (C.obj (n + 1)).zero_add]
        _ = (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.d n).toFun (C.obj n).zero))
              ((C.d n).toFun (C.obj n).zero) := by rw [h1]
        _ = (C.obj (n + 1)).zero := (C.obj (n + 1)).neg_add_cancel _
    have h2 : (C.obj (n + 1)).add ((C.d n).toFun ((C.obj n).neg x.1)) ((C.d n).toFun x.1) =
        (C.obj (n + 1)).zero := by
      rw [← (C.d n).map_add, (C.obj n).neg_add_cancel, hzero]
    rw [x.2, (C.obj (n + 1)).add_comm, (C.obj (n + 1)).zero_add] at h2
    exact h2⟩
  smul r x := ⟨(C.obj n).smul r x.1, by
    rw [(C.d n).map_smul, x.2]
    have h1 : (C.obj (n + 1)).add ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero)
        ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero) =
        (C.obj (n + 1)).smul r (C.obj (n + 1)).zero := by
      rw [← (C.obj (n + 1)).smul_add, (C.obj (n + 1)).zero_add]
    calc (C.obj (n + 1)).smul r (C.obj (n + 1)).zero
        = (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero))
            ((C.obj (n + 1)).add ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero)
              ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero)) := by
            rw [← (C.obj (n + 1)).add_assoc, (C.obj (n + 1)).neg_add_cancel,
                (C.obj (n + 1)).zero_add]
      _ = (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero))
            ((C.obj (n + 1)).smul r (C.obj (n + 1)).zero) := by rw [h1]
      _ = (C.obj (n + 1)).zero := (C.obj (n + 1)).neg_add_cancel _⟩
  add_assoc x y z := Subtype.ext ((C.obj n).add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext ((C.obj n).zero_add x.1)
  add_comm x y := Subtype.ext ((C.obj n).add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext ((C.obj n).neg_add_cancel x.1)
  one_smul x := Subtype.ext ((C.obj n).one_smul x.1)
  mul_smul r s x := Subtype.ext ((C.obj n).mul_smul r s x.1)
  smul_add r x y := Subtype.ext ((C.obj n).smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext ((C.obj n).add_smul r s x.1)

/-- Degree-`n` coboundary predicate on `Z^n(C)`. -/
def IsCoboundary {R : CommRing.{u}} (C : CochainComplex R) : (n : Nat) → Cocycle C n → Prop
  | 0, z => z.1 = (C.obj 0).zero
  | k + 1, z => ∃ y : (C.obj k).carrier, (C.d k).toFun y = z.1

/-- The submodule `B^n(C) ⊆ Z^n(C)` of coboundaries. -/
def coboundarySub {R : CommRing.{u}} (C : CochainComplex R) (n : Nat) :
    Submodule (cocycleMod C n) where
  mem := IsCoboundary C n
  zero_mem := by
    cases n with
    | zero => rfl
    | succ k =>
        refine ⟨(C.obj k).zero, ?_⟩
        have h1 : (C.obj (k + 1)).add ((C.d k).toFun (C.obj k).zero) ((C.d k).toFun (C.obj k).zero) =
            (C.d k).toFun (C.obj k).zero := by
          rw [← (C.d k).map_add, (C.obj k).zero_add]
        calc (C.d k).toFun (C.obj k).zero
            = (C.obj (k + 1)).add ((C.obj (k + 1)).neg ((C.d k).toFun (C.obj k).zero))
                ((C.obj (k + 1)).add ((C.d k).toFun (C.obj k).zero)
                  ((C.d k).toFun (C.obj k).zero)) := by
                rw [← (C.obj (k + 1)).add_assoc, (C.obj (k + 1)).neg_add_cancel,
                    (C.obj (k + 1)).zero_add]
          _ = (C.obj (k + 1)).add ((C.obj (k + 1)).neg ((C.d k).toFun (C.obj k).zero))
                ((C.d k).toFun (C.obj k).zero) := by rw [h1]
          _ = (C.obj (k + 1)).zero := (C.obj (k + 1)).neg_add_cancel _
  add_mem := by
    intro x y hx hy
    cases n with
    | zero => show (C.obj 0).add x.1 y.1 = (C.obj 0).zero; rw [hx, hy, (C.obj 0).zero_add]
    | succ k =>
        rcases hx with ⟨a, ha⟩
        rcases hy with ⟨b, hb⟩
        exact ⟨(C.obj k).add a b, by rw [(C.d k).map_add, ha, hb]; rfl⟩
  neg_mem := by
    intro x hx
    cases n with
    | zero =>
        show (C.obj 0).neg x.1 = (C.obj 0).zero
        rw [hx]
        calc (C.obj 0).neg (C.obj 0).zero
            = (C.obj 0).add ((C.obj 0).neg (C.obj 0).zero) (C.obj 0).zero :=
                (((C.obj 0).add_comm _ _).trans ((C.obj 0).zero_add _)).symm
          _ = (C.obj 0).zero := (C.obj 0).neg_add_cancel _
    | succ k =>
        rcases hx with ⟨a, ha⟩
        refine ⟨(C.obj k).neg a, ?_⟩
        have hzero : (C.d k).toFun (C.obj k).zero = (C.obj (k + 1)).zero := by
          have h1 : (C.obj (k + 1)).add ((C.d k).toFun (C.obj k).zero)
              ((C.d k).toFun (C.obj k).zero) = (C.d k).toFun (C.obj k).zero := by
            rw [← (C.d k).map_add, (C.obj k).zero_add]
          calc (C.d k).toFun (C.obj k).zero
              = (C.obj (k + 1)).add ((C.obj (k + 1)).neg ((C.d k).toFun (C.obj k).zero))
                  ((C.obj (k + 1)).add ((C.d k).toFun (C.obj k).zero)
                    ((C.d k).toFun (C.obj k).zero)) := by
                  rw [← (C.obj (k + 1)).add_assoc, (C.obj (k + 1)).neg_add_cancel,
                      (C.obj (k + 1)).zero_add]
            _ = (C.obj (k + 1)).add ((C.obj (k + 1)).neg ((C.d k).toFun (C.obj k).zero))
                  ((C.d k).toFun (C.obj k).zero) := by rw [h1]
            _ = (C.obj (k + 1)).zero := (C.obj (k + 1)).neg_add_cancel _
        have hsum : (C.obj (k + 1)).add ((C.d k).toFun a) ((C.d k).toFun ((C.obj k).neg a)) =
            (C.obj (k + 1)).zero := by
          rw [← (C.d k).map_add, (C.obj k).add_comm, (C.obj k).neg_add_cancel, hzero]
        rw [ha] at hsum
        calc (C.d k).toFun ((C.obj k).neg a)
            = (C.obj (k + 1)).add (C.obj (k + 1)).zero ((C.d k).toFun ((C.obj k).neg a)) :=
                ((C.obj (k + 1)).zero_add _).symm
          _ = (C.obj (k + 1)).add ((C.obj (k + 1)).add ((C.obj (k + 1)).neg x.1) x.1)
                ((C.d k).toFun ((C.obj k).neg a)) := by rw [(C.obj (k + 1)).neg_add_cancel]
          _ = (C.obj (k + 1)).add ((C.obj (k + 1)).neg x.1)
                ((C.obj (k + 1)).add x.1 ((C.d k).toFun ((C.obj k).neg a))) :=
                (C.obj (k + 1)).add_assoc _ _ _
          _ = (C.obj (k + 1)).add ((C.obj (k + 1)).neg x.1) (C.obj (k + 1)).zero := by rw [hsum]
          _ = (C.obj (k + 1)).neg x.1 :=
                ((C.obj (k + 1)).add_comm _ _).trans ((C.obj (k + 1)).zero_add _)
  smul_mem := by
    intro r x hx
    cases n with
    | zero =>
        show (C.obj 0).smul r x.1 = (C.obj 0).zero
        rw [hx]
        have h1 : (C.obj 0).add ((C.obj 0).smul r (C.obj 0).zero)
            ((C.obj 0).smul r (C.obj 0).zero) = (C.obj 0).smul r (C.obj 0).zero := by
          rw [← (C.obj 0).smul_add, (C.obj 0).zero_add]
        calc (C.obj 0).smul r (C.obj 0).zero
            = (C.obj 0).add ((C.obj 0).neg ((C.obj 0).smul r (C.obj 0).zero))
                ((C.obj 0).add ((C.obj 0).smul r (C.obj 0).zero)
                  ((C.obj 0).smul r (C.obj 0).zero)) := by
                rw [← (C.obj 0).add_assoc, (C.obj 0).neg_add_cancel, (C.obj 0).zero_add]
          _ = (C.obj 0).add ((C.obj 0).neg ((C.obj 0).smul r (C.obj 0).zero))
                ((C.obj 0).smul r (C.obj 0).zero) := by rw [h1]
          _ = (C.obj 0).zero := (C.obj 0).neg_add_cancel _
    | succ k =>
        rcases hx with ⟨a, ha⟩
        exact ⟨(C.obj k).smul r a, by rw [(C.d k).map_smul, ha]; rfl⟩

/-- The `n`-th cohomology `R`-module `H^n(C) = Z^n(C) / B^n(C)`. -/
def cohomologyMod {R : CommRing.{u}} (C : CochainComplex R) (n : Nat) : RModule R :=
  quotMod (cocycleMod C n) (coboundarySub C n)

/-- The cohomology class `[z] ∈ H^n(C)` of a cocycle `z ∈ Z^n(C)`. -/
def cohomologyClass {R : CommRing.{u}} (C : CochainComplex R) (n : Nat) (z : Cocycle C n) :
    (cohomologyMod C n).carrier :=
  quotMk (cocycleMod C n) (coboundarySub C n) z

/-- The induced map `H^n(φ) : H^n(C) →ₗ H^n(D)` on cohomology. -/
def cohomologyMap {R : CommRing.{u}} {C D : CochainComplex R} (φ : CochainMap C D) (n : Nat) :
    LinMap (cohomologyMod C n) (cohomologyMod D n) where
  toFun :=
    Quot.lift
      (fun z : Cocycle C n =>
        cohomologyClass D n
          ⟨(φ.f n).toFun z.1, by
            have map_zero : (φ.f (n + 1)).toFun (C.obj (n + 1)).zero = (D.obj (n + 1)).zero := by
              have h1 : (D.obj (n + 1)).add ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero)
                  ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero) =
                  (φ.f (n + 1)).toFun (C.obj (n + 1)).zero := by
                rw [← (φ.f (n + 1)).map_add, (C.obj (n + 1)).zero_add]
              calc (φ.f (n + 1)).toFun (C.obj (n + 1)).zero
                  = (D.obj (n + 1)).add ((D.obj (n + 1)).neg ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero))
                      ((D.obj (n + 1)).add ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero)
                        ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero)) := by
                      rw [← (D.obj (n + 1)).add_assoc, (D.obj (n + 1)).neg_add_cancel,
                          (D.obj (n + 1)).zero_add]
                _ = (D.obj (n + 1)).add ((D.obj (n + 1)).neg ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero))
                      ((φ.f (n + 1)).toFun (C.obj (n + 1)).zero) := by rw [h1]
                _ = (D.obj (n + 1)).zero := (D.obj (n + 1)).neg_add_cancel _
            rw [φ.comm n z.1, z.2, map_zero]⟩)
      (fun z1 z2 hz => Quot.sound (by
        have map_zero : ∀ k, (φ.f k).toFun (C.obj k).zero = (D.obj k).zero := by
          intro k
          have h1 : (D.obj k).add ((φ.f k).toFun (C.obj k).zero) ((φ.f k).toFun (C.obj k).zero) =
              (φ.f k).toFun (C.obj k).zero := by
            rw [← (φ.f k).map_add, (C.obj k).zero_add]
          calc (φ.f k).toFun (C.obj k).zero
              = (D.obj k).add ((D.obj k).neg ((φ.f k).toFun (C.obj k).zero))
                  ((D.obj k).add ((φ.f k).toFun (C.obj k).zero) ((φ.f k).toFun (C.obj k).zero)) := by
                  rw [← (D.obj k).add_assoc, (D.obj k).neg_add_cancel, (D.obj k).zero_add]
            _ = (D.obj k).add ((D.obj k).neg ((φ.f k).toFun (C.obj k).zero))
                  ((φ.f k).toFun (C.obj k).zero) := by rw [h1]
            _ = (D.obj k).zero := (D.obj k).neg_add_cancel _
        have map_neg : ∀ k x, (φ.f k).toFun ((C.obj k).neg x) = (D.obj k).neg ((φ.f k).toFun x) := by
          intro k x
          have hsum : (D.obj k).add ((φ.f k).toFun x) ((φ.f k).toFun ((C.obj k).neg x)) =
              (D.obj k).zero := by
            rw [← (φ.f k).map_add, (C.obj k).add_comm, (C.obj k).neg_add_cancel, map_zero k]
          calc (φ.f k).toFun ((C.obj k).neg x)
              = (D.obj k).add (D.obj k).zero ((φ.f k).toFun ((C.obj k).neg x)) :=
                  ((D.obj k).zero_add _).symm
            _ = (D.obj k).add ((D.obj k).add ((D.obj k).neg ((φ.f k).toFun x)) ((φ.f k).toFun x))
                  ((φ.f k).toFun ((C.obj k).neg x)) := by rw [(D.obj k).neg_add_cancel]
            _ = (D.obj k).add ((D.obj k).neg ((φ.f k).toFun x))
                  ((D.obj k).add ((φ.f k).toFun x) ((φ.f k).toFun ((C.obj k).neg x))) :=
                  (D.obj k).add_assoc _ _ _
            _ = (D.obj k).add ((D.obj k).neg ((φ.f k).toFun x)) (D.obj k).zero := by rw [hsum]
            _ = (D.obj k).neg ((φ.f k).toFun x) :=
                  ((D.obj k).add_comm _ _).trans ((D.obj k).zero_add _)
        cases n with
        | zero =>
            show (D.obj 0).add ((φ.f 0).toFun z1.1) ((D.obj 0).neg ((φ.f 0).toFun z2.1)) =
              (D.obj 0).zero
            have hz' : (C.obj 0).add z1.1 ((C.obj 0).neg z2.1) = (C.obj 0).zero := hz
            rw [← map_neg 0, ← (φ.f 0).map_add, hz', map_zero 0]
        | succ k =>
            rcases hz with ⟨a, ha⟩
            refine ⟨(φ.f k).toFun a, ?_⟩
            show (D.d k).toFun ((φ.f k).toFun a) =
              (D.obj (k + 1)).add ((φ.f (k + 1)).toFun z1.1)
                ((D.obj (k + 1)).neg ((φ.f (k + 1)).toFun z2.1))
            have ha' : (C.d k).toFun a = (C.obj (k + 1)).add z1.1 ((C.obj (k + 1)).neg z2.1) := ha
            rw [φ.comm k a, ha', (φ.f (k + 1)).map_add, map_neg (k + 1)]))
  map_add a b := by
    induction a using Quot.ind with | _ z1 =>
    induction b using Quot.ind with | _ z2 =>
    exact congrArg (cohomologyClass D n) (Subtype.ext ((φ.f n).map_add z1.1 z2.1))
  map_smul r a := by
    induction a using Quot.ind with | _ z =>
    exact congrArg (cohomologyClass D n) (Subtype.ext ((φ.f n).map_smul r z.1))

/-- The cocycle `z ⊗ m ∈ Z^n(C ⊗_R M)` associated to `z ∈ Z^n(C)` and `m ∈ M`. -/
def cocycleTensor {R : CommRing.{u}} (C : CochainComplex R) (M : RModule R) (n : Nat)
    (z : Cocycle C n) (m : M.carrier) : Cocycle (tensorComplex C M) n :=
  ⟨tmul z.1 m, by
    show Quot.mk (TensorRel (C.obj (n + 1)) M) [((C.d n).toFun z.1, m)] =
      Quot.mk (TensorRel (C.obj (n + 1)) M) []
    rw [z.2]
    exact Quot.sound (TensorRel.zero_left m)⟩

/-- Characterization of the canonical base-change map `H^n(C) ⊗_R M →ₗ H^n(C ⊗_R M)`. -/
def IsBaseChangeMap {R : CommRing.{u}} (C : CochainComplex R) (M : RModule R) (n : Nat)
    (β : LinMap (tensorMod (cohomologyMod C n) M) (cohomologyMod (tensorComplex C M) n)) : Prop :=
  ∀ (z : Cocycle C n) (m : M.carrier),
    β.toFun (tmul (cohomologyClass C n z) m) =
      cohomologyClass (tensorComplex C M) n (cocycleTensor C M n z m)

/-- Characterization of the snake-lemma connecting homomorphism `δ^n : H^n(C'') →ₗ H^{n+1}(C')`. -/
def IsConnectingHom {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    (u : CochainMap C' C) (v : CochainMap C C'') (n : Nat)
    (δ : LinMap (cohomologyMod C'' n) (cohomologyMod C' (n + 1))) : Prop :=
  ∀ (z'' : Cocycle C'' n) (c : (C.obj n).carrier) (c' : Cocycle C' (n + 1)),
    (v.f n).toFun c = z''.1 →
    (u.f (n + 1)).toFun c'.1 = (C.d n).toFun c →
    δ.toFun (cohomologyClass C'' n z'') = cohomologyClass C' (n + 1) c'

/-- Objects of the long cohomology sequence `H^n(C') → H^n(C) → H^n(C'') → H^{n+1}(C') → ...`,
    shifted by starting cohomological degree `n`. -/
def longSeqObjAux {R : CommRing.{u}} (C' C C'' : CochainComplex R) : Nat → Nat → RModule R
  | n, 0 => cohomologyMod C' n
  | n, 1 => cohomologyMod C n
  | n, 2 => cohomologyMod C'' n
  | n, m + 3 => longSeqObjAux C' C C'' (n + 1) m

/-- Differentials of the long cohomology sequence `H^n(C') → H^n(C) → H^n(C'') → H^{n+1}(C') → ...`,
    shifted by starting cohomological degree `n`. -/
def longSeqDiffAux {R : CommRing.{u}} {C' C C'' : CochainComplex R}
    (u : CochainMap C' C) (v : CochainMap C C'')
    (δ : (n : Nat) → LinMap (cohomologyMod C'' n) (cohomologyMod C' (n + 1))) :
    (n m : Nat) → LinMap (longSeqObjAux C' C C'' n m) (longSeqObjAux C' C C'' n (m + 1))
  | n, 0 => cohomologyMap u n
  | n, 1 => cohomologyMap v n
  | n, 2 => δ n
  | n, m + 3 => longSeqDiffAux u v δ (n + 1) m

/-- Degreewise predicate stating that a map in degree `m` of the long sequence is the canonical
    base-change map `H^n(-) ⊗_R M → H^n(- ⊗_R M)`. -/
def IsBaseChangeSeqAux {R : CommRing.{u}} {C' C C'' : CochainComplex R} (M : RModule R) :
    (n m : Nat) →
    LinMap (tensorMod (longSeqObjAux C' C C'' n m) M)
           (longSeqObjAux (tensorComplex C' M) (tensorComplex C M) (tensorComplex C'' M) n m) →
    Prop
  | n, 0, g => IsBaseChangeMap C' M n g
  | n, 1, g => IsBaseChangeMap C M n g
  | n, 2, g => IsBaseChangeMap C'' M n g
  | n, m + 3, g => IsBaseChangeSeqAux M (n + 1) m g

/-- Main theorem (MO 177430):
    1. For any commutative ring `R`, any `R`-module `M`, and any short exact sequence of cochain
       complexes `0 → C' → C → C'' → 0` that remains short exact after tensoring with `M`, the
       connecting homomorphisms `δ` and `δM` exist and make both the untensored long cohomology
       sequence and the tensored-complex cohomology sequence (2) exact; furthermore, the canonical
       base-change maps `H^n(-) ⊗_R M → H^n(- ⊗_R M)` assemble into a morphism of cochain
       complexes from the tensored long sequence (1) to the exact sequence (2).
    2. Even when `0 → C' ⊗_R M → C ⊗_R M → C'' ⊗_R M → 0` remains short exact, the tensored long
       sequence (1) may fail to be exact. -/
theorem main :
    (∀ {R : CommRing.{u}} (M : RModule R) {C' C C'' : CochainComplex R}
        (u : CochainMap C' C) (v : CochainMap C C''),
      IsShortExact u v →
      IsShortExact (tensorCochainMap u M) (tensorCochainMap v M) →
      ∃ (δ : (n : Nat) → LinMap (cohomologyMod C'' n) (cohomologyMod C' (n + 1)))
        (δM : (n : Nat) → LinMap (cohomologyMod (tensorComplex C'' M) n)
                                  (cohomologyMod (tensorComplex C' M) (n + 1)))
        (hcomp1 : ∀ m x, (longSeqDiffAux u v δ 0 (m + 1)).toFun
                          ((longSeqDiffAux u v δ 0 m).toFun x) =
                          (longSeqObjAux C' C C'' 0 (m + 2)).zero)
        (hcomp2 : ∀ m x, (longSeqDiffAux (tensorCochainMap u M) (tensorCochainMap v M) δM 0 (m + 1)).toFun
                          ((longSeqDiffAux (tensorCochainMap u M) (tensorCochainMap v M) δM 0 m).toFun x) =
                          (longSeqObjAux (tensorComplex C' M) (tensorComplex C M)
                            (tensorComplex C'' M) 0 (m + 2)).zero),
        let long1 : CochainComplex R :=
          { obj := longSeqObjAux C' C C'' 0
            d := longSeqDiffAux u v δ 0
            d_comp_d := hcomp1 }
        let complex1 : CochainComplex R := tensorComplex long1 M
        let complex2 : CochainComplex R :=
          { obj := longSeqObjAux (tensorComplex C' M) (tensorComplex C M) (tensorComplex C'' M) 0
            d := longSeqDiffAux (tensorCochainMap u M) (tensorCochainMap v M) δM 0
            d_comp_d := hcomp2 }
        (∀ n, IsConnectingHom u v n (δ n)) ∧
        (∀ n, IsConnectingHom (tensorCochainMap u M) (tensorCochainMap v M) n (δM n)) ∧
        IsExactComplex long1 ∧
        IsExactComplex complex2 ∧
        ∃ (Φ : CochainMap complex1 complex2),
          ∀ m, IsBaseChangeSeqAux M 0 m (Φ.f m))
    ∧
    (∃ (R : CommRing.{u}) (M : RModule R) (C' C C'' : CochainComplex R)
       (u : CochainMap C' C) (v : CochainMap C C''),
      IsShortExact u v ∧
      IsShortExact (tensorCochainMap u M) (tensorCochainMap v M) ∧
      ∀ (δ : (n : Nat) → LinMap (cohomologyMod C'' n) (cohomologyMod C' (n + 1)))
        (hcomp : ∀ m x, (longSeqDiffAux u v δ 0 (m + 1)).toFun
                          ((longSeqDiffAux u v δ 0 m).toFun x) =
                          (longSeqObjAux C' C C'' 0 (m + 2)).zero),
        (∀ n, IsConnectingHom u v n (δ n)) →
        ¬ IsExactComplex
            (tensorComplex
              { obj := longSeqObjAux C' C C'' 0
                d := longSeqDiffAux u v δ 0
                d_comp_d := hcomp } M)) := by
  sorry

end OMA.S_mo_177430
