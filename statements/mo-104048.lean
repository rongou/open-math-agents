import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_104048

/-!
# MathOverflow 104048: Defining the cup product in Ext using a Kunneth formula

We formalize commutative rings `CRing`, modules `KMod`, tensor products `TensorProd` over `K`,
`K`-Hopf algebras `HopfAlg` (with algebra structure, counit, coproduct, and antipode),
left `R`-modules `RMod`, `K`-split `R`-free resolutions `FreeRRes` of the trivial `R`-module `K`,
the total tensor product complex `tensorComplexObj`/`tensorComplexDiff`, diagonal approximations
`DiagApprox`, the external Kunneth product `kunnethProd`, the cup product `cupProd`, and the
Yoneda product `yonedaProd` via chain lifts `YonedaLift`.

Main results established in `main`:
1. **Kunneth Leibniz rule & diagonal existence/uniqueness for any `R`-free resolution**:
   For any `FreeRRes R`, `kunnethProd` satisfies the graded Leibniz rule, a diagonal
   approximation `Δ : C_* → C_* ⊗_K C_*` lifting `id_K` exists, and any two diagonal
   approximations are `R`-chain homotopic.
2. **Well-defined cup product & coincidence with the Yoneda product**:
   `(a ∪_Δ b)(σ) = (a × b)(Δ σ)` maps cocycles to cocycles, respects cohomology classes,
   is independent of the choice of diagonal approximation `Δ`, and coincides on cohomology
   with the Yoneda product `[a ∘ L]` for every Yoneda chain lift `L` of `b`.
3. **Positive non-degenerate witness (non-bar resolution)**:
   There exist `K`, a `K`-Hopf algebra `R`, an `R`-free resolution `res`, a diagonal
   approximation `Δ`, and a 1-cocycle `x` whose cup square `x ∪_Δ x` is not a coboundary.
4. **Negative witness (necessity of augmentation compatibility)**:
   For the same `res` and `x`, there exists an `R`-chain map `Δ_bad : C_* → C_* ⊗_K C_*`
   not lifting `id_K` whose induced product fails to be cohomologous to the Yoneda product.
-/

/-- A commutative unital ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Subtraction in a commutative ring. -/
def CRing.sub (K : CRing) (a b : K.Carrier) : K.Carrier :=
  K.add a (K.neg b)

/-- A module over a commutative ring `K`. -/
structure KMod (K : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul K.one x = x

/-- Subtraction in a `K`-module. -/
def KMod.sub {K : CRing} (M : KMod K) (a b : M.Carrier) : M.Carrier :=
  M.add a (M.neg b)

/-- Sign action `(-1)^p • x` in a `K`-module. -/
def signSmul {K : CRing} (M : KMod K) (p : Nat) (x : M.Carrier) : M.Carrier :=
  if p % 2 = 0 then x else M.neg x

private def km_add_zero {K : CRing} (M : KMod K) (a : M.Carrier) :
    PLift (M.add a M.zero = a) :=
  ⟨by rw [M.add_comm, M.zero_add]⟩

private def km_add_right_neg {K : CRing} (M : KMod K) (a : M.Carrier) :
    PLift (M.add a (M.neg a) = M.zero) :=
  ⟨by rw [M.add_comm, M.add_left_neg]⟩

private def km_neg_add {K : CRing} (M : KMod K) (u v : M.Carrier) :
    PLift (M.neg (M.add u v) = M.add (M.neg u) (M.neg v)) :=
  ⟨by
    have hz : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
      rw [M.add_assoc, ← M.add_assoc (M.neg v) u v, M.add_comm (M.neg v) u,
          M.add_assoc u (M.neg v) v, M.add_left_neg, (km_add_zero M _).down, M.add_left_neg]
    have h2 := congrArg (fun z => M.add z (M.neg (M.add u v))) hz
    rw [M.add_assoc, (km_add_right_neg M _).down, (km_add_zero M _).down, M.zero_add] at h2
    exact h2.symm⟩

private def km_add_four {K : CRing} (M : KMod K) (a b c d : M.Carrier) :
    PLift (M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)) :=
  ⟨by rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]⟩

private def km_smul_zero {K : CRing} (M : KMod K) (c : K.Carrier) :
    PLift (M.smul c M.zero = M.zero) :=
  ⟨by
    have h1 := M.smul_add c M.zero M.zero
    rw [M.zero_add] at h1
    have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h1
    rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm⟩

private def km_smul_neg {K : CRing} (M : KMod K) (c : K.Carrier) (u : M.Carrier) :
    PLift (M.smul c (M.neg u) = M.neg (M.smul c u)) :=
  ⟨by
    have h1 := M.smul_add c (M.neg u) u
    rw [M.add_left_neg, (km_smul_zero M c).down] at h1
    have h2 := congrArg (fun z => M.add z (M.neg (M.smul c u))) h1
    rw [M.add_assoc, (km_add_right_neg M _).down, (km_add_zero M _).down, M.zero_add] at h2
    exact h2.symm⟩

/-- A `K`-linear homomorphism between `K`-modules. -/
structure KHom {K : CRing} (M N : KMod K) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (M.smul c x) = N.smul c (toFun x)

private def khom_map_zero {K : CRing} {M N : KMod K} (f : KHom M N) :
    PLift (f.toFun M.zero = N.zero) :=
  ⟨by
    have h1 := f.map_add M.zero M.zero
    rw [M.zero_add] at h1
    have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2.symm⟩

private def khom_map_neg {K : CRing} {M N : KMod K} (f : KHom M N) (u : M.Carrier) :
    PLift (f.toFun (M.neg u) = N.neg (f.toFun u)) :=
  ⟨by
    have h1 := f.map_add (M.neg u) u
    rw [M.add_left_neg, (khom_map_zero f).down] at h1
    have h2 := congrArg (fun z => N.add z (N.neg (f.toFun u))) h1
    rw [N.add_assoc, (km_add_right_neg N _).down, (km_add_zero N _).down, N.zero_add] at h2
    exact h2.symm⟩

/-- A `K`-bilinear map `M × N → P`. -/
structure KBilin {K : CRing} (M N P : KMod K) where
  toFun : M.Carrier → N.Carrier → P.Carrier
  map_add_left : ∀ x1 x2 y, toFun (M.add x1 x2) y = P.add (toFun x1 y) (toFun x2 y)
  map_add_right : ∀ x y1 y2, toFun x (N.add y1 y2) = P.add (toFun x y1) (toFun x y2)
  map_smul_left : ∀ c x y, toFun (M.smul c x) y = P.smul c (toFun x y)
  map_smul_right : ∀ c x y, toFun x (N.smul c y) = P.smul c (toFun x y)

/-- Formal syntax tree for elements of the tensor product `M ⊗_K N`. -/
inductive TensorExpr (K : CRing) (M N : KMod K) : Type where
  | zero : TensorExpr K M N
  | tmul : M.Carrier → N.Carrier → TensorExpr K M N
  | add : TensorExpr K M N → TensorExpr K M N → TensorExpr K M N
  | neg : TensorExpr K M N → TensorExpr K M N
  | smul : K.Carrier → TensorExpr K M N → TensorExpr K M N

/-- Generating relations for the tensor product `M ⊗_K N`. -/
inductive TensorRel (K : CRing) (M N : KMod K) : TensorExpr K M N → TensorExpr K M N → Prop where
  | add_assoc (a b c) : TensorRel K M N (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b) : TensorRel K M N (.add a b) (.add b a)
  | zero_add (a) : TensorRel K M N (.add .zero a) a
  | add_left_neg (a) : TensorRel K M N (.add (.neg a) a) .zero
  | smul_add (c a b) : TensorRel K M N (.smul c (.add a b)) (.add (.smul c a) (.smul c b))
  | add_smul (c d a) : TensorRel K M N (.smul (K.add c d) a) (.add (.smul c a) (.smul d a))
  | mul_smul (c d a) : TensorRel K M N (.smul (K.mul c d) a) (.smul c (.smul d a))
  | one_smul (a) : TensorRel K M N (.smul K.one a) a
  | tmul_add_left (x1 x2 y) :
      TensorRel K M N (.tmul (M.add x1 x2) y) (.add (.tmul x1 y) (.tmul x2 y))
  | tmul_add_right (x y1 y2) :
      TensorRel K M N (.tmul x (N.add y1 y2)) (.add (.tmul x y1) (.tmul x y2))
  | tmul_smul_left (c x y) :
      TensorRel K M N (.tmul (M.smul c x) y) (.smul c (.tmul x y))
  | tmul_smul_right (c x y) :
      TensorRel K M N (.tmul x (N.smul c y)) (.smul c (.tmul x y))
  | add_congr_left {a1 a2} (b) : TensorRel K M N a1 a2 → TensorRel K M N (.add a1 b) (.add a2 b)
  | add_congr_right (a) {b1 b2} : TensorRel K M N b1 b2 → TensorRel K M N (.add a b1) (.add a b2)
  | neg_congr {a1 a2} : TensorRel K M N a1 a2 → TensorRel K M N (.neg a1) (.neg a2)
  | smul_congr (c) {a1 a2} : TensorRel K M N a1 a2 → TensorRel K M N (.smul c a1) (.smul c a2)

/-- The tensor product `M ⊗_K N` as a quotient of formal expressions. -/
abbrev TensorProd (K : CRing) (M N : KMod K) : Type :=
  Quot (TensorRel K M N)

/-- Pure tensor `m ⊗ n` in `M ⊗_K N`. -/
def tmul {K : CRing} {M N : KMod K} (m : M.Carrier) (n : N.Carrier) : TensorProd K M N :=
  Quot.mk (TensorRel K M N) (.tmul m n)

/-- `K`-module structure on `M ⊗_K N`. -/
def tensorKMod {K : CRing} (M N : KMod K) : KMod K where
  Carrier := TensorProd K M N
  zero := Quot.mk (TensorRel K M N) .zero
  add := Quot.lift₂ (fun a b => Quot.mk (TensorRel K M N) (.add a b))
    (fun a _ _ h => Quot.sound (.add_congr_right a h))
    (fun _ _ b h => Quot.sound (.add_congr_left b h))
  neg := Quot.lift (fun a => Quot.mk (TensorRel K M N) (.neg a))
    (fun _ _ h => Quot.sound (.neg_congr h))
  smul c := Quot.lift (fun a => Quot.mk (TensorRel K M N) (.smul c a))
    (fun _ _ h => Quot.sound (.smul_congr c h))
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (.add_assoc x y z)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (.add_comm x y)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (.zero_add x)
  add_left_neg a := by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (.add_left_neg x)
  smul_add c a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (.smul_add c x y)
  add_smul c d a := by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (.add_smul c d x)
  mul_smul c d a := by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (.mul_smul c d x)
  one_smul a := by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (.one_smul x)

private def tensorEval {K : CRing} {M N P : KMod K} (f : KBilin M N P) :
    TensorExpr K M N → P.Carrier
  | .zero => P.zero
  | .tmul m n => f.toFun m n
  | .add a b => P.add (tensorEval f a) (tensorEval f b)
  | .neg a => P.neg (tensorEval f a)
  | .smul c a => P.smul c (tensorEval f a)

private def tensorEval_rel {K : CRing} {M N P : KMod K} (f : KBilin M N P)
    {a b : TensorExpr K M N} (h : TensorRel K M N a b) : PLift (tensorEval f a = tensorEval f b) :=
  ⟨by
    induction h with
    | add_assoc a b c => exact P.add_assoc (tensorEval f a) (tensorEval f b) (tensorEval f c)
    | add_comm a b => exact P.add_comm (tensorEval f a) (tensorEval f b)
    | zero_add a => exact P.zero_add (tensorEval f a)
    | add_left_neg a => exact P.add_left_neg (tensorEval f a)
    | smul_add c a b => exact P.smul_add c (tensorEval f a) (tensorEval f b)
    | add_smul c d a => exact P.add_smul c d (tensorEval f a)
    | mul_smul c d a => exact P.mul_smul c d (tensorEval f a)
    | one_smul a => exact P.one_smul (tensorEval f a)
    | tmul_add_left x1 x2 y => exact f.map_add_left x1 x2 y
    | tmul_add_right x y1 y2 => exact f.map_add_right x y1 y2
    | tmul_smul_left c x y => exact f.map_smul_left c x y
    | tmul_smul_right c x y => exact f.map_smul_right c x y
    | add_congr_left b _ ih => exact congrArg (fun z => P.add z (tensorEval f b)) ih
    | add_congr_right a _ ih => exact congrArg (P.add (tensorEval f a)) ih
    | neg_congr _ ih => exact congrArg P.neg ih
    | smul_congr c _ ih => exact congrArg (P.smul c) ih⟩

/-- Universal `K`-linear lift of a `K`-bilinear map `M × N → P` to `M ⊗_K N → P`. -/
def tensorLift {K : CRing} {M N P : KMod K} (f : KBilin M N P) :
    KHom (tensorKMod M N) P where
  toFun := Quot.lift (tensorEval f) (fun _ _ h => (tensorEval_rel f h).down)
  map_add a b := by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ => rfl
  map_smul c a := by
    induction a using Quot.ind with | _ _ => rfl

private def tensorHom_eq_of_tmul {K : CRing} {M N P : KMod K}
    (f g : KHom (tensorKMod M N) P)
    (h : ∀ (m : M.Carrier) (n : N.Carrier), f.toFun (@tmul K M N m n) = g.toFun (@tmul K M N m n)) :
    PLift (∀ t : TensorProd K M N, f.toFun t = g.toFun t) :=
  ⟨fun t => by
    induction t using Quot.ind with | _ e =>
    induction e with
    | zero =>
      change f.toFun (tensorKMod M N).zero = g.toFun (tensorKMod M N).zero
      rw [(khom_map_zero f).down, (khom_map_zero g).down]
    | tmul m n => exact h m n
    | add e1 e2 ih1 ih2 =>
      let t1 : (tensorKMod M N).Carrier := Quot.mk (TensorRel K M N) e1
      let t2 : (tensorKMod M N).Carrier := Quot.mk (TensorRel K M N) e2
      exact (f.map_add t1 t2).trans ((congrArg₂ P.add ih1 ih2).trans (g.map_add t1 t2).symm)
    | neg e1 ih =>
      let t1 : (tensorKMod M N).Carrier := Quot.mk (TensorRel K M N) e1
      exact ((khom_map_neg f t1).down).trans ((congrArg P.neg ih).trans ((khom_map_neg g t1).down).symm)
    | smul c e1 ih =>
      let t1 : (tensorKMod M N).Carrier := Quot.mk (TensorRel K M N) e1
      exact (f.map_smul c t1).trans ((congrArg (P.smul c) ih).trans (g.map_smul c t1).symm)⟩

/-- Tensor product of two `K`-linear maps `f ⊗ g : M ⊗ N → M' ⊗ N'`. -/
def tensorMap {K : CRing} {M M' N N' : KMod K} (f : KHom M M') (g : KHom N N') :
    KHom (tensorKMod M N) (tensorKMod M' N') :=
  tensorLift
    { toFun := fun m n => @tmul K M' N' (f.toFun m) (g.toFun n)
      map_add_left := fun x1 x2 y => by
        rw [f.map_add]; exact Quot.sound (.tmul_add_left _ _ _)
      map_add_right := fun x y1 y2 => by
        rw [g.map_add]; exact Quot.sound (.tmul_add_right _ _ _)
      map_smul_left := fun c x y => by
        rw [f.map_smul]; exact Quot.sound (.tmul_smul_left _ _ _)
      map_smul_right := fun c x y => by
        rw [g.map_smul]; exact Quot.sound (.tmul_smul_right _ _ _) }

/-- A `K`-algebra (underlying algebra of a `K`-Hopf algebra). -/
structure KAlg (K : CRing) where
  mod : KMod K
  one : mod.Carrier
  mul : mod.Carrier → mod.Carrier → mod.Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (mod.add b c) = mod.add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (mod.add a b) c = mod.add (mul a c) (mul b c)
  smul_mul_assoc : ∀ c a b, mul (mod.smul c a) b = mod.smul c (mul a b)
  mul_smul_comm : ∀ c a b, mul a (mod.smul c b) = mod.smul c (mul a b)

/-- Multiplication on `R ⊗_K R` for a `K`-algebra `R`. -/
def tensorAlgMul {K : CRing} (R : KAlg K) :
    TensorProd K R.mod R.mod → TensorProd K R.mod R.mod → TensorProd K R.mod R.mod :=
  fun t1 t2 =>
    let T := tensorKMod R.mod R.mod
    let leftMul (a1 b1 : R.mod.Carrier) : KHom T T :=
      tensorLift
        { toFun := fun a2 b2 => @tmul K R.mod R.mod (R.mul a1 a2) (R.mul b1 b2)
          map_add_left := fun x1 x2 y => by
            rw [R.left_distrib]; exact Quot.sound (.tmul_add_left _ _ _)
          map_add_right := fun x y1 y2 => by
            rw [R.left_distrib]; exact Quot.sound (.tmul_add_right _ _ _)
          map_smul_left := fun c x y => by
            rw [R.mul_smul_comm]; exact Quot.sound (.tmul_smul_left _ _ _)
          map_smul_right := fun c x y => by
            rw [R.mul_smul_comm]; exact Quot.sound (.tmul_smul_right _ _ _) }
    (tensorLift
      { toFun := fun a1 b1 => (leftMul a1 b1).toFun t2
        map_add_left := fun x1 x2 y =>
          (tensorHom_eq_of_tmul (leftMul (R.mod.add x1 x2) y)
            { toFun := fun u => T.add ((leftMul x1 y).toFun u) ((leftMul x2 y).toFun u)
              map_add := fun u v => by
                rw [(leftMul x1 y).map_add, (leftMul x2 y).map_add, (km_add_four T _ _ _ _).down]
              map_smul := fun c u => by
                rw [(leftMul x1 y).map_smul, (leftMul x2 y).map_smul, T.smul_add] }
            (fun a2 b2 => by
              change @tmul K R.mod R.mod (R.mul (R.mod.add x1 x2) a2) (R.mul y b2) =
                T.add (@tmul K R.mod R.mod (R.mul x1 a2) (R.mul y b2))
                  (@tmul K R.mod R.mod (R.mul x2 a2) (R.mul y b2))
              rw [R.right_distrib]; exact Quot.sound (.tmul_add_left _ _ _))).down t2
        map_add_right := fun x y1 y2 =>
          (tensorHom_eq_of_tmul (leftMul x (R.mod.add y1 y2))
            { toFun := fun u => T.add ((leftMul x y1).toFun u) ((leftMul x y2).toFun u)
              map_add := fun u v => by
                rw [(leftMul x y1).map_add, (leftMul x y2).map_add, (km_add_four T _ _ _ _).down]
              map_smul := fun c u => by
                rw [(leftMul x y1).map_smul, (leftMul x y2).map_smul, T.smul_add] }
            (fun a2 b2 => by
              change @tmul K R.mod R.mod (R.mul x a2) (R.mul (R.mod.add y1 y2) b2) =
                T.add (@tmul K R.mod R.mod (R.mul x a2) (R.mul y1 b2))
                  (@tmul K R.mod R.mod (R.mul x a2) (R.mul y2 b2))
              rw [R.right_distrib]; exact Quot.sound (.tmul_add_right _ _ _))).down t2
        map_smul_left := fun c x y =>
          (tensorHom_eq_of_tmul (leftMul (R.mod.smul c x) y)
            { toFun := fun u => T.smul c ((leftMul x y).toFun u)
              map_add := fun u v => by rw [(leftMul x y).map_add, T.smul_add]
              map_smul := fun d u => by
                rw [(leftMul x y).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
            (fun a2 b2 => by
              change @tmul K R.mod R.mod (R.mul (R.mod.smul c x) a2) (R.mul y b2) =
                T.smul c (@tmul K R.mod R.mod (R.mul x a2) (R.mul y b2))
              rw [R.smul_mul_assoc]; exact Quot.sound (.tmul_smul_left _ _ _))).down t2
        map_smul_right := fun c x y =>
          (tensorHom_eq_of_tmul (leftMul x (R.mod.smul c y))
            { toFun := fun u => T.smul c ((leftMul x y).toFun u)
              map_add := fun u v => by rw [(leftMul x y).map_add, T.smul_add]
              map_smul := fun d u => by
                rw [(leftMul x y).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
            (fun a2 b2 => by
              change @tmul K R.mod R.mod (R.mul x a2) (R.mul (R.mod.smul c y) b2) =
                T.smul c (@tmul K R.mod R.mod (R.mul x a2) (R.mul y b2))
              rw [R.smul_mul_assoc]; exact Quot.sound (.tmul_smul_right _ _ _))).down t2 }).toFun t1

/-- A Hopf algebra over a commutative ring `K` with counit, coproduct, and antipode. -/
structure HopfAlg (K : CRing) where
  alg : KAlg K
  counit : alg.mod.Carrier → K.Carrier
  counit_one : counit alg.one = K.one
  counit_add : ∀ a b, counit (alg.mod.add a b) = K.add (counit a) (counit b)
  counit_mul : ∀ a b, counit (alg.mul a b) = K.mul (counit a) (counit b)
  counit_smul : ∀ c a, counit (alg.mod.smul c a) = K.mul c (counit a)
  comul : alg.mod.Carrier → TensorProd K alg.mod alg.mod
  comul_one : comul alg.one = @tmul K alg.mod alg.mod alg.one alg.one
  comul_add : ∀ a b, comul (alg.mod.add a b) =
    (tensorKMod alg.mod alg.mod).add (comul a) (comul b)
  comul_mul : ∀ a b, comul (alg.mul a b) = tensorAlgMul alg (comul a) (comul b)
  comul_smul : ∀ c a, comul (alg.mod.smul c a) =
    (tensorKMod alg.mod alg.mod).smul c (comul a)
  counit_comul_left : ∀ a,
    (tensorLift
      { toFun := fun x y => alg.mod.smul (counit x) y
        map_add_left := fun x1 x2 y => by rw [counit_add, alg.mod.add_smul]
        map_add_right := fun x y1 y2 => alg.mod.smul_add (counit x) y1 y2
        map_smul_left := fun c x y => by rw [counit_smul, alg.mod.mul_smul]
        map_smul_right := fun c x y => by
          rw [← alg.mod.mul_smul, K.mul_comm, alg.mod.mul_smul] }).toFun (comul a) = a
  counit_comul_right : ∀ a,
    (tensorLift
      { toFun := fun x y => alg.mod.smul (counit y) x
        map_add_left := fun x1 x2 y => alg.mod.smul_add (counit y) x1 x2
        map_add_right := fun x y1 y2 => by rw [counit_add, alg.mod.add_smul]
        map_smul_left := fun c x y => by
          rw [← alg.mod.mul_smul, K.mul_comm, alg.mod.mul_smul]
        map_smul_right := fun c x y => by rw [counit_smul, alg.mod.mul_smul] }).toFun (comul a) = a
  antipode : alg.mod.Carrier → alg.mod.Carrier
  antipode_add : ∀ a b, antipode (alg.mod.add a b) = alg.mod.add (antipode a) (antipode b)
  antipode_smul : ∀ c a, antipode (alg.mod.smul c a) = alg.mod.smul c (antipode a)
  antipode_left : ∀ a,
    (tensorLift
      { toFun := fun x y => alg.mul (antipode x) y
        map_add_left := fun x1 x2 y => by rw [antipode_add, alg.right_distrib]
        map_add_right := fun x y1 y2 => alg.left_distrib (antipode x) y1 y2
        map_smul_left := fun c x y => by rw [antipode_smul, alg.smul_mul_assoc]
        map_smul_right := fun c x y => alg.mul_smul_comm c (antipode x) y }).toFun (comul a) =
      alg.mod.smul (counit a) alg.one
  antipode_right : ∀ a,
    (tensorLift
      { toFun := fun x y => alg.mul x (antipode y)
        map_add_left := fun x1 x2 y => alg.right_distrib x1 x2 (antipode y)
        map_add_right := fun x y1 y2 => by rw [antipode_add, alg.left_distrib]
        map_smul_left := fun c x y => alg.smul_mul_assoc c x (antipode y)
        map_smul_right := fun c x y => by rw [antipode_smul, alg.mul_smul_comm] }).toFun (comul a) =
      alg.mod.smul (counit a) alg.one

/-- A left `R`-module over a `K`-Hopf algebra `R` (compatible with the `K`-module structure). -/
structure RMod {K : CRing} (R : HopfAlg K) where
  mod : KMod K
  act : R.alg.mod.Carrier → mod.Carrier → mod.Carrier
  act_add : ∀ r x y, act r (mod.add x y) = mod.add (act r x) (act r y)
  add_act : ∀ r s x, act (R.alg.mod.add r s) x = mod.add (act r x) (act s x)
  mul_act : ∀ r s x, act (R.alg.mul r s) x = act r (act s x)
  one_act : ∀ x, act R.alg.one x = x
  smul_act : ∀ c r x, act (R.alg.mod.smul c r) x = mod.smul c (act r x)
  act_smul : ∀ r c x, act r (mod.smul c x) = mod.smul c (act r x)

/-- An `R`-linear homomorphism between left `R`-modules. -/
structure RHom {K : CRing} {R : HopfAlg K} (M N : RMod R) where
  hom : KHom M.mod N.mod
  map_act : ∀ r x, hom.toFun (M.act r x) = N.act r (hom.toFun x)

/-- Composition of `R`-linear homomorphisms. -/
def RHom.comp {K : CRing} {R : HopfAlg K} {M N P : RMod R}
    (g : RHom N P) (f : RHom M N) : RHom M P where
  hom :=
    { toFun := fun x => g.hom.toFun (f.hom.toFun x)
      map_add := fun x y => by rw [f.hom.map_add, g.hom.map_add]
      map_smul := fun c x => by rw [f.hom.map_smul, g.hom.map_smul] }
  map_act r x := by dsimp only; rw [f.map_act, g.map_act]

/-- The trivial left `R`-module `K`, where `r` acts by `counit r`. -/
def trivialMod {K : CRing} (R : HopfAlg K) : RMod R where
  mod :=
    { Carrier := K.Carrier
      zero := K.zero
      add := K.add
      neg := K.neg
      smul := K.mul
      add_assoc := K.add_assoc
      add_comm := K.add_comm
      zero_add := K.zero_add
      add_left_neg := K.add_left_neg
      smul_add := K.left_distrib
      add_smul := fun c d x => by
        rw [K.mul_comm, K.left_distrib, K.mul_comm x c, K.mul_comm x d]
      mul_smul := K.mul_assoc
      one_smul := K.one_mul }
  act r c := K.mul (R.counit r) c
  act_add r x y := K.left_distrib (R.counit r) x y
  add_act r s x := by
    rw [R.counit_add, K.mul_comm, K.left_distrib, K.mul_comm x (R.counit r), K.mul_comm x (R.counit s)]
  mul_act r s x := by rw [R.counit_mul, K.mul_assoc]
  one_act x := by rw [R.counit_one, K.one_mul]
  smul_act c r x := by rw [R.counit_smul, K.mul_assoc]
  act_smul r c x := by rw [← K.mul_assoc, K.mul_comm (R.counit r) c, K.mul_assoc]

/-- Action of `R ⊗_K R` on a fixed pure tensor `m ⊗ n` in `M ⊗_K N`. -/
def pairActHom {K : CRing} {R : HopfAlg K} (M N : RMod R) (m : M.mod.Carrier) (n : N.mod.Carrier) :
    KHom (tensorKMod R.alg.mod R.alg.mod) (tensorKMod M.mod N.mod) :=
  tensorLift
    { toFun := fun r1 r2 => @tmul K M.mod N.mod (M.act r1 m) (N.act r2 n)
      map_add_left := fun a1 a2 b => by
        rw [M.add_act]; exact Quot.sound (.tmul_add_left _ _ _)
      map_add_right := fun a b1 b2 => by
        rw [N.add_act]; exact Quot.sound (.tmul_add_right _ _ _)
      map_smul_left := fun c a b => by
        rw [M.smul_act]; exact Quot.sound (.tmul_smul_left _ _ _)
      map_smul_right := fun c a b => by
        rw [N.smul_act]; exact Quot.sound (.tmul_smul_right _ _ _) }

/-- Diagonal action of `r ∈ R` on `m ⊗ n ∈ M ⊗_K N` via the coproduct `comul r`. -/
def diagActPure {K : CRing} {R : HopfAlg K} (M N : RMod R) (r : R.alg.mod.Carrier) :
    KBilin M.mod N.mod (tensorKMod M.mod N.mod) where
  toFun m n := (pairActHom M N m n).toFun (R.comul r)
  map_add_left m1 m2 n := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (pairActHom M N (M.mod.add m1 m2) n)
      { toFun := fun u => T.add ((pairActHom M N m1 n).toFun u) ((pairActHom M N m2 n).toFun u)
        map_add := fun u v => by
          rw [(pairActHom M N m1 n).map_add, (pairActHom M N m2 n).map_add,
              (km_add_four T _ _ _ _).down]
        map_smul := fun c u => by
          rw [(pairActHom M N m1 n).map_smul, (pairActHom M N m2 n).map_smul, T.smul_add] }
      (fun r1 r2 => by
        change @tmul K M.mod N.mod (M.act r1 (M.mod.add m1 m2)) (N.act r2 n) =
          T.add (@tmul K M.mod N.mod (M.act r1 m1) (N.act r2 n))
            (@tmul K M.mod N.mod (M.act r1 m2) (N.act r2 n))
        rw [M.act_add]; exact Quot.sound (.tmul_add_left _ _ _))).down (R.comul r)
  map_add_right m n1 n2 := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (pairActHom M N m (N.mod.add n1 n2))
      { toFun := fun u => T.add ((pairActHom M N m n1).toFun u) ((pairActHom M N m n2).toFun u)
        map_add := fun u v => by
          rw [(pairActHom M N m n1).map_add, (pairActHom M N m n2).map_add,
              (km_add_four T _ _ _ _).down]
        map_smul := fun c u => by
          rw [(pairActHom M N m n1).map_smul, (pairActHom M N m n2).map_smul, T.smul_add] }
      (fun r1 r2 => by
        change @tmul K M.mod N.mod (M.act r1 m) (N.act r2 (N.mod.add n1 n2)) =
          T.add (@tmul K M.mod N.mod (M.act r1 m) (N.act r2 n1))
            (@tmul K M.mod N.mod (M.act r1 m) (N.act r2 n2))
        rw [N.act_add]; exact Quot.sound (.tmul_add_right _ _ _))).down (R.comul r)
  map_smul_left c m n := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (pairActHom M N (M.mod.smul c m) n)
      { toFun := fun u => T.smul c ((pairActHom M N m n).toFun u)
        map_add := fun u v => by rw [(pairActHom M N m n).map_add, T.smul_add]
        map_smul := fun d u => by
          rw [(pairActHom M N m n).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
      (fun r1 r2 => by
        change @tmul K M.mod N.mod (M.act r1 (M.mod.smul c m)) (N.act r2 n) =
          T.smul c (@tmul K M.mod N.mod (M.act r1 m) (N.act r2 n))
        rw [M.act_smul]; exact Quot.sound (.tmul_smul_left _ _ _))).down (R.comul r)
  map_smul_right c m n := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (pairActHom M N m (N.mod.smul c n))
      { toFun := fun u => T.smul c ((pairActHom M N m n).toFun u)
        map_add := fun u v => by rw [(pairActHom M N m n).map_add, T.smul_add]
        map_smul := fun d u => by
          rw [(pairActHom M N m n).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
      (fun r1 r2 => by
        change @tmul K M.mod N.mod (M.act r1 m) (N.act r2 (N.mod.smul c n)) =
          T.smul c (@tmul K M.mod N.mod (M.act r1 m) (N.act r2 n))
        rw [N.act_smul]; exact Quot.sound (.tmul_smul_right _ _ _))).down (R.comul r)

/-- Tensor product `M ⊗_K N` as a left `R`-module via the Hopf algebra coproduct. -/
def tensorRMod {K : CRing} {R : HopfAlg K} (M N : RMod R) : RMod R where
  mod := tensorKMod M.mod N.mod
  act r := (tensorLift (diagActPure M N r)).toFun
  act_add r x y := (tensorLift (diagActPure M N r)).map_add x y
  add_act r s x := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (tensorLift (diagActPure M N (R.alg.mod.add r s)))
      { toFun := fun t => T.add ((tensorLift (diagActPure M N r)).toFun t)
          ((tensorLift (diagActPure M N s)).toFun t)
        map_add := fun a b => by
          rw [(tensorLift (diagActPure M N r)).map_add, (tensorLift (diagActPure M N s)).map_add,
              (km_add_four T _ _ _ _).down]
        map_smul := fun c a => by
          rw [(tensorLift (diagActPure M N r)).map_smul, (tensorLift (diagActPure M N s)).map_smul,
              T.smul_add] }
      (fun m n => by
        change (pairActHom M N m n).toFun (R.comul (R.alg.mod.add r s)) =
          T.add ((pairActHom M N m n).toFun (R.comul r)) ((pairActHom M N m n).toFun (R.comul s))
        exact (congrArg (pairActHom M N m n).toFun (R.comul_add r s)).trans ((pairActHom M N m n).map_add (R.comul r) (R.comul s)))).down x
  mul_act r s x := by
    let T := tensorKMod M.mod N.mod
    let RR := tensorKMod R.alg.mod R.alg.mod
    exact (tensorHom_eq_of_tmul (tensorLift (diagActPure M N (R.alg.mul r s)))
      { toFun := fun t => (tensorLift (diagActPure M N r)).toFun
          ((tensorLift (diagActPure M N s)).toFun t)
        map_add := fun a b => by
          rw [(tensorLift (diagActPure M N s)).map_add, (tensorLift (diagActPure M N r)).map_add]
        map_smul := fun c a => by
          rw [(tensorLift (diagActPure M N s)).map_smul, (tensorLift (diagActPure M N r)).map_smul] }
      (fun m n => by
        change (pairActHom M N m n).toFun (R.comul (R.alg.mul r s)) =
          (tensorLift (diagActPure M N r)).toFun ((pairActHom M N m n).toFun (R.comul s))
        rw [R.comul_mul]
        let g1 : KHom RR T :=
          { toFun := fun t1 => (pairActHom M N m n).toFun (tensorAlgMul R.alg t1 (R.comul s))
            map_add := fun t1 t2 => by
              dsimp only [tensorAlgMul]
              rw [(tensorLift _).map_add, (pairActHom M N m n).map_add]
            map_smul := fun c t1 => by
              dsimp only [tensorAlgMul]
              rw [(tensorLift _).map_smul, (pairActHom M N m n).map_smul] }
        let inner (t1 : RR.Carrier) : KHom RR T :=
          tensorLift
                { toFun := fun s1 s2 => (pairActHom M N (M.act s1 m) (N.act s2 n)).toFun t1
                  map_add_left := fun s1 s1' s2 =>
                    (tensorHom_eq_of_tmul (pairActHom M N (M.act (R.alg.mod.add s1 s1') m) (N.act s2 n))
                      { toFun := fun u => T.add ((pairActHom M N (M.act s1 m) (N.act s2 n)).toFun u)
                          ((pairActHom M N (M.act s1' m) (N.act s2 n)).toFun u)
                        map_add := fun u v => by
                          rw [(pairActHom _ _ _ _).map_add, (pairActHom _ _ _ _).map_add,
                              (km_add_four T _ _ _ _).down]
                        map_smul := fun c u => by
                          rw [(pairActHom _ _ _ _).map_smul, (pairActHom _ _ _ _).map_smul, T.smul_add] }
                      (fun r1 r2 => by
                        change @tmul K M.mod N.mod (M.act r1 (M.act (R.alg.mod.add s1 s1') m)) (N.act r2 (N.act s2 n)) =
                          T.add (@tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act s2 n)))
                            (@tmul K M.mod N.mod (M.act r1 (M.act s1' m)) (N.act r2 (N.act s2 n)))
                        rw [M.add_act, M.act_add]; exact Quot.sound (.tmul_add_left _ _ _))).down t1
                  map_add_right := fun s1 s2 s2' =>
                    (tensorHom_eq_of_tmul (pairActHom M N (M.act s1 m) (N.act (R.alg.mod.add s2 s2') n))
                      { toFun := fun u => T.add ((pairActHom M N (M.act s1 m) (N.act s2 n)).toFun u)
                          ((pairActHom M N (M.act s1 m) (N.act s2' n)).toFun u)
                        map_add := fun u v => by
                          rw [(pairActHom _ _ _ _).map_add, (pairActHom _ _ _ _).map_add,
                              (km_add_four T _ _ _ _).down]
                        map_smul := fun c u => by
                          rw [(pairActHom _ _ _ _).map_smul, (pairActHom _ _ _ _).map_smul, T.smul_add] }
                      (fun r1 r2 => by
                        change @tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act (R.alg.mod.add s2 s2') n)) =
                          T.add (@tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act s2 n)))
                            (@tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act s2' n)))
                        rw [N.add_act, N.act_add]; exact Quot.sound (.tmul_add_right _ _ _))).down t1
                  map_smul_left := fun c s1 s2 =>
                    (tensorHom_eq_of_tmul (pairActHom M N (M.act (R.alg.mod.smul c s1) m) (N.act s2 n))
                      { toFun := fun u => T.smul c ((pairActHom M N (M.act s1 m) (N.act s2 n)).toFun u)
                        map_add := fun u v => by rw [(pairActHom _ _ _ _).map_add, T.smul_add]
                        map_smul := fun d u => by
                          rw [(pairActHom _ _ _ _).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
                      (fun r1 r2 => by
                        change @tmul K M.mod N.mod (M.act r1 (M.act (R.alg.mod.smul c s1) m)) (N.act r2 (N.act s2 n)) =
                          T.smul c (@tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act s2 n)))
                        rw [M.smul_act, M.act_smul]; exact Quot.sound (.tmul_smul_left _ _ _))).down t1
                  map_smul_right := fun c s1 s2 =>
                    (tensorHom_eq_of_tmul (pairActHom M N (M.act s1 m) (N.act (R.alg.mod.smul c s2) n))
                      { toFun := fun u => T.smul c ((pairActHom M N (M.act s1 m) (N.act s2 n)).toFun u)
                        map_add := fun u v => by rw [(pairActHom _ _ _ _).map_add, T.smul_add]
                        map_smul := fun d u => by
                          rw [(pairActHom _ _ _ _).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
                      (fun r1 r2 => by
                        change @tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act (R.alg.mod.smul c s2) n)) =
                          T.smul c (@tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act s2 n)))
                        rw [N.smul_act, N.act_smul]; exact Quot.sound (.tmul_smul_right _ _ _))).down t1 }
        let g2 : KHom RR T :=
          { toFun := fun t1 => (inner t1).toFun (R.comul s)
            map_add := fun t1 t2 =>
              (tensorHom_eq_of_tmul
                (inner (RR.add t1 t2))
                { toFun := fun u => T.add ((inner t1).toFun u) ((inner t2).toFun u)
                  map_add := fun u v => by
                    rw [(inner t1).map_add, (inner t2).map_add, (km_add_four T _ _ _ _).down]
                  map_smul := fun c u => by
                    rw [(inner t1).map_smul, (inner t2).map_smul, T.smul_add] }
                (fun s1 s2 => (pairActHom M N (M.act s1 m) (N.act s2 n)).map_add t1 t2)).down (R.comul s)
            map_smul := fun c t1 =>
              (tensorHom_eq_of_tmul
                (inner (RR.smul c t1))
                { toFun := fun u => T.smul c ((inner t1).toFun u)
                  map_add := fun u v => by rw [(inner t1).map_add, T.smul_add]
                  map_smul := fun d u => by
                    rw [(inner t1).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
                (fun s1 s2 => (pairActHom M N (M.act s1 m) (N.act s2 n)).map_smul c t1)).down (R.comul s) }
        have h12 : g1.toFun (R.comul r) = g2.toFun (R.comul r) :=
          (tensorHom_eq_of_tmul g1 g2 (fun r1 r2 =>
            (tensorHom_eq_of_tmul
              { toFun := fun t2 => (pairActHom M N m n).toFun
                  (tensorAlgMul R.alg (@tmul K R.alg.mod R.alg.mod r1 r2) t2)
                map_add := fun a b => by
                  let L : KHom RR RR := tensorLift
                    { toFun := fun a2 b2 => @tmul K R.alg.mod R.alg.mod (R.alg.mul r1 a2) (R.alg.mul r2 b2)
                      map_add_left := fun x1 x2 y => by rw [R.alg.left_distrib]; exact Quot.sound (.tmul_add_left _ _ _)
                      map_add_right := fun x y1 y2 => by rw [R.alg.left_distrib]; exact Quot.sound (.tmul_add_right _ _ _)
                      map_smul_left := fun c x y => by rw [R.alg.mul_smul_comm]; exact Quot.sound (.tmul_smul_left _ _ _)
                      map_smul_right := fun c x y => by rw [R.alg.mul_smul_comm]; exact Quot.sound (.tmul_smul_right _ _ _) }
                  change (pairActHom M N m n).toFun (L.toFun (RR.add a b)) =
                    T.add ((pairActHom M N m n).toFun (L.toFun a)) ((pairActHom M N m n).toFun (L.toFun b))
                  rw [L.map_add, (pairActHom M N m n).map_add]
                map_smul := fun c a => by
                  let L : KHom RR RR := tensorLift
                    { toFun := fun a2 b2 => @tmul K R.alg.mod R.alg.mod (R.alg.mul r1 a2) (R.alg.mul r2 b2)
                      map_add_left := fun x1 x2 y => by rw [R.alg.left_distrib]; exact Quot.sound (.tmul_add_left _ _ _)
                      map_add_right := fun x y1 y2 => by rw [R.alg.left_distrib]; exact Quot.sound (.tmul_add_right _ _ _)
                      map_smul_left := fun c x y => by rw [R.alg.mul_smul_comm]; exact Quot.sound (.tmul_smul_left _ _ _)
                      map_smul_right := fun c x y => by rw [R.alg.mul_smul_comm]; exact Quot.sound (.tmul_smul_right _ _ _) }
                  change (pairActHom M N m n).toFun (L.toFun (RR.smul c a)) =
                    T.smul c ((pairActHom M N m n).toFun (L.toFun a))
                  rw [L.map_smul, (pairActHom M N m n).map_smul] }
              (inner (@tmul K R.alg.mod R.alg.mod r1 r2))
              (fun s1 s2 => by
                change @tmul K M.mod N.mod (M.act (R.alg.mul r1 s1) m) (N.act (R.alg.mul r2 s2) n) =
                  @tmul K M.mod N.mod (M.act r1 (M.act s1 m)) (N.act r2 (N.act s2 n))
                rw [M.mul_act, N.mul_act])).down (R.comul s))).down (R.comul r)
        have h23 : g2.toFun (R.comul r) =
            (tensorLift (diagActPure M N r)).toFun ((pairActHom M N m n).toFun (R.comul s)) :=
          (tensorHom_eq_of_tmul
            (inner (R.comul r))
            { toFun := fun t2 => (tensorLift (diagActPure M N r)).toFun ((pairActHom M N m n).toFun t2)
              map_add := fun a b => by
                rw [(pairActHom M N m n).map_add, (tensorLift (diagActPure M N r)).map_add]
              map_smul := fun c a => by
                rw [(pairActHom M N m n).map_smul, (tensorLift (diagActPure M N r)).map_smul] }
            (fun _ _ => rfl)).down (R.comul s)
        exact h12.trans h23)).down x
  one_act x := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (tensorLift (diagActPure M N R.alg.one))
      { toFun := fun t => t, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      (fun m n => by
        change (pairActHom M N m n).toFun (R.comul R.alg.one) = @tmul K M.mod N.mod m n
        rw [R.comul_one]
        change @tmul K M.mod N.mod (M.act R.alg.one m) (N.act R.alg.one n) = @tmul K M.mod N.mod m n
        rw [M.one_act, N.one_act])).down x
  smul_act c r x := by
    let T := tensorKMod M.mod N.mod
    exact (tensorHom_eq_of_tmul (tensorLift (diagActPure M N (R.alg.mod.smul c r)))
      { toFun := fun t => T.smul c ((tensorLift (diagActPure M N r)).toFun t)
        map_add := fun a b => by rw [(tensorLift (diagActPure M N r)).map_add, T.smul_add]
        map_smul := fun d a => by
          rw [(tensorLift (diagActPure M N r)).map_smul, ← T.mul_smul, ← T.mul_smul, K.mul_comm] }
      (fun m n => by
        change (pairActHom M N m n).toFun (R.comul (R.alg.mod.smul c r)) =
          T.smul c ((pairActHom M N m n).toFun (R.comul r))
        exact (congrArg (pairActHom M N m n).toFun (R.comul_smul c r)).trans ((pairActHom M N m n).map_smul c (R.comul r)))).down x
  act_smul r c x := (tensorLift (diagActPure M N r)).map_smul c x

/-- A `K`-split `R`-free resolution `C_* → K → 0` of the trivial left `R`-module `K`. -/
structure FreeRRes {K : CRing} (R : HopfAlg K) where
  C : Nat → RMod R
  d : ∀ n : Nat, RHom (C (n + 1)) (C n)
  d_sq : ∀ (n : Nat) (x : (C (n + 2)).mod.Carrier),
    (d n).hom.toFun ((d (n + 1)).hom.toFun x) = (C n).mod.zero
  aug : RHom (C 0) (trivialMod R)
  aug_d : ∀ x : (C 1).mod.Carrier, aug.hom.toFun ((d 0).hom.toFun x) = K.zero
  Basis : Nat → Type
  basis : ∀ n : Nat, Basis n → (C n).mod.Carrier
  freeLift : ∀ {n : Nat} {M : RMod R}, (Basis n → M.mod.Carrier) → RHom (C n) M
  freeLift_basis : ∀ {n : Nat} {M : RMod R} (f : Basis n → M.mod.Carrier) (b : Basis n),
    (freeLift f).hom.toFun (basis n b) = f b
  freeLift_uniq : ∀ {n : Nat} {M : RMod R} (g h : RHom (C n) M),
    (∀ b : Basis n, g.hom.toFun (basis n b) = h.hom.toFun (basis n b)) →
    ∀ x : (C n).mod.Carrier, g.hom.toFun x = h.hom.toFun x
  eta : KHom (trivialMod R).mod (C 0).mod
  aug_eta : ∀ c : K.Carrier, aug.hom.toFun (eta.toFun c) = c
  s : ∀ n : Nat, KHom (C n).mod (C (n + 1)).mod
  contract_zero : ∀ x : (C 0).mod.Carrier,
    (C 0).mod.add ((d 0).hom.toFun ((s 0).toFun x)) (eta.toFun (aug.hom.toFun x)) = x
  contract_succ : ∀ (n : Nat) (x : (C (n + 1)).mod.Carrier),
    (C (n + 1)).mod.add ((d (n + 1)).hom.toFun ((s (n + 1)).toFun x))
      ((s n).toFun ((d n).hom.toFun x)) = x

/-- Degree-`n` module of the total tensor complex `(C ⊗_K C)_n = ∏_{p : Fin (n+1)} (C_p ⊗_K C_{n-p})`. -/
def tensorComplexObj {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (n : Nat) : RMod R where
  mod :=
    { Carrier := ∀ p : Fin (n + 1), (tensorRMod (res.C p.val) (res.C (n - p.val))).mod.Carrier
      zero := fun p => (tensorRMod (res.C p.val) (res.C (n - p.val))).mod.zero
      add := fun x y p => (tensorRMod (res.C p.val) (res.C (n - p.val))).mod.add (x p) (y p)
      neg := fun x p => (tensorRMod (res.C p.val) (res.C (n - p.val))).mod.neg (x p)
      smul := fun c x p => (tensorRMod (res.C p.val) (res.C (n - p.val))).mod.smul c (x p)
      add_assoc := fun a b c => funext fun p => (tensorRMod _ _).mod.add_assoc (a p) (b p) (c p)
      add_comm := fun a b => funext fun p => (tensorRMod _ _).mod.add_comm (a p) (b p)
      zero_add := fun a => funext fun p => (tensorRMod _ _).mod.zero_add (a p)
      add_left_neg := fun a => funext fun p => (tensorRMod _ _).mod.add_left_neg (a p)
      smul_add := fun c x y => funext fun p => (tensorRMod _ _).mod.smul_add c (x p) (y p)
      add_smul := fun c d x => funext fun p => (tensorRMod _ _).mod.add_smul c d (x p)
      mul_smul := fun c d x => funext fun p => (tensorRMod _ _).mod.mul_smul c d (x p)
      one_smul := fun x => funext fun p => (tensorRMod _ _).mod.one_smul (x p) }
  act r x p := (tensorRMod (res.C p.val) (res.C (n - p.val))).act r (x p)
  act_add r x y := funext fun p => (tensorRMod _ _).act_add r (x p) (y p)
  add_act r s x := funext fun p => (tensorRMod _ _).add_act r s (x p)
  mul_act r s x := funext fun p => (tensorRMod _ _).mul_act r s (x p)
  one_act x := funext fun p => (tensorRMod _ _).one_act (x p)
  smul_act c r x := funext fun p => (tensorRMod _ _).smul_act c r (x p)
  act_smul r c x := funext fun p => (tensorRMod _ _).act_smul r c (x p)

/-- Transport an element of `res.C k1` along `k1 = k2`. -/
def resCast {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {k1 k2 : Nat} (h : k1 = k2)
    (x : (res.C k1).mod.Carrier) : (res.C k2).mod.Carrier :=
  cast (congrArg (fun k => (res.C k).mod.Carrier) h) x

/-- Transport an `R`-linear map from `res.C k1` to `res.C k2`. -/
def resCastRHom {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {k1 k2 : Nat} (h : k1 = k2) :
    RHom (res.C k1) (res.C k2) where
  hom :=
    { toFun := resCast res h
      map_add := fun _ _ => by subst h; rfl
      map_smul := fun _ _ => by subst h; rfl }
  map_act _ _ := by subst h; rfl

/-- Identity `R`-linear map on an `R`-module. -/
def idRHom {K : CRing} {R : HopfAlg K} (M : RMod R) : RHom M M where
  hom := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  map_act _ _ := rfl

private def tensorMap_act {K : CRing} {R : HopfAlg K} {M M' N N' : RMod R}
    (f : RHom M M') (g : RHom N N') (r : R.alg.mod.Carrier) (t : (tensorRMod M N).mod.Carrier) :
    PLift ((tensorMap f.hom g.hom).toFun ((tensorRMod M N).act r t) =
      (tensorRMod M' N').act r ((tensorMap f.hom g.hom).toFun t)) :=
  ⟨(tensorHom_eq_of_tmul
    { toFun := fun u => (tensorMap f.hom g.hom).toFun ((tensorRMod M N).act r u)
      map_add := fun a b => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_add, (tensorMap f.hom g.hom).map_add]
      map_smul := fun c a => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_smul, (tensorMap f.hom g.hom).map_smul] }
    { toFun := fun u => (tensorRMod M' N').act r ((tensorMap f.hom g.hom).toFun u)
      map_add := fun a b => by dsimp only [tensorRMod]; rw [(tensorMap f.hom g.hom).map_add, (tensorLift (diagActPure M' N' r)).map_add]
      map_smul := fun c a => by dsimp only [tensorRMod]; rw [(tensorMap f.hom g.hom).map_smul, (tensorLift (diagActPure M' N' r)).map_smul] }
    (fun m n =>
      (tensorHom_eq_of_tmul
        { toFun := fun u => (tensorMap f.hom g.hom).toFun ((pairActHom M N m n).toFun u)
          map_add := fun a b => by rw [(pairActHom M N m n).map_add, (tensorMap f.hom g.hom).map_add]
          map_smul := fun c a => by rw [(pairActHom M N m n).map_smul, (tensorMap f.hom g.hom).map_smul] }
        (pairActHom M' N' (f.hom.toFun m) (g.hom.toFun n))
        (fun r1 r2 => by
          change @tmul K M'.mod N'.mod (f.hom.toFun (M.act r1 m)) (g.hom.toFun (N.act r2 n)) =
            @tmul K M'.mod N'.mod (M'.act r1 (f.hom.toFun m)) (N'.act r2 (g.hom.toFun n))
          rw [f.map_act, g.map_act])).down (R.comul r))).down t⟩

/-- Differential `d_n : (C ⊗_K C)_{n+1} → (C ⊗_K C)_n` given componentwise by
`(d_n τ)_p = (d_p ⊗ id)(τ_{p+1}) + (-1)^p (id ⊗ d_{n-p})(τ_p)`. -/
def tensorComplexDiff {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (n : Nat) :
    RHom (tensorComplexObj res (n + 1)) (tensorComplexObj res n) where
  hom :=
    { toFun := fun tau p =>
        let M := tensorRMod (res.C p.val) (res.C (n - p.val))
        let cast1 := resCastRHom res (by omega : n + 1 - (p.val + 1) = n - p.val)
        let dRight := RHom.comp (res.d (n - p.val))
          (resCastRHom res (by omega : n + 1 - p.val = n - p.val + 1))
        let t1 := (tensorMap (res.d p.val).hom cast1.hom).toFun (tau ⟨p.val + 1, by omega⟩)
        let t2 := signSmul M.mod p.val
          ((tensorMap (idRHom (res.C p.val)).hom dRight.hom).toFun (tau ⟨p.val, by omega⟩))
        M.mod.add t1 t2
      map_add := fun x y => funext fun p => by
        let M := tensorKMod (res.C p.val).mod (res.C (n - p.val)).mod
        let f1 := tensorMap (res.d p.val).hom (resCastRHom res (by omega : n + 1 - (p.val + 1) = n - p.val)).hom
        let f2 := tensorMap (idRHom (res.C p.val)).hom
          (RHom.comp (res.d (n - p.val)) (resCastRHom res (by omega : n + 1 - p.val = n - p.val + 1))).hom
        dsimp only [tensorComplexObj, tensorRMod, signSmul]
        have h1 := f1.map_add (x ⟨p.val + 1, by omega⟩) (y ⟨p.val + 1, by omega⟩)
        have h2 := f2.map_add (x ⟨p.val, by omega⟩) (y ⟨p.val, by omega⟩)
        change M.add (f1.toFun _) (if p.val % 2 = 0 then f2.toFun _ else M.neg (f2.toFun _)) =
          M.add (M.add (f1.toFun _) (if p.val % 2 = 0 then f2.toFun _ else M.neg (f2.toFun _)))
                (M.add (f1.toFun _) (if p.val % 2 = 0 then f2.toFun _ else M.neg (f2.toFun _)))
        rw [h1, h2]
        by_cases hp : p.val % 2 = 0
        · rw [if_pos hp, if_pos hp, if_pos hp, (km_add_four M _ _ _ _).down]
        · rw [if_neg hp, if_neg hp, if_neg hp, (km_neg_add M _ _).down, (km_add_four M _ _ _ _).down]
      map_smul := fun c x => funext fun p => by
        let M := tensorKMod (res.C p.val).mod (res.C (n - p.val)).mod
        let f1 := tensorMap (res.d p.val).hom (resCastRHom res (by omega : n + 1 - (p.val + 1) = n - p.val)).hom
        let f2 := tensorMap (idRHom (res.C p.val)).hom
          (RHom.comp (res.d (n - p.val)) (resCastRHom res (by omega : n + 1 - p.val = n - p.val + 1))).hom
        dsimp only [tensorComplexObj, tensorRMod, signSmul]
        have h1 := f1.map_smul c (x ⟨p.val + 1, by omega⟩)
        have h2 := f2.map_smul c (x ⟨p.val, by omega⟩)
        change M.add (f1.toFun _) (if p.val % 2 = 0 then f2.toFun _ else M.neg (f2.toFun _)) =
          M.smul c (M.add (f1.toFun _) (if p.val % 2 = 0 then f2.toFun _ else M.neg (f2.toFun _)))
        rw [h1, h2]
        by_cases hp : p.val % 2 = 0
        · rw [if_pos hp, if_pos hp, M.smul_add]
        · rw [if_neg hp, if_neg hp, M.smul_add, (km_smul_neg M _ _).down] }
  map_act r x := funext fun p => by
    let M := tensorRMod (res.C p.val) (res.C (n - p.val))
    let cast1 := resCastRHom res (by omega : n + 1 - (p.val + 1) = n - p.val)
    let dRight := RHom.comp (res.d (n - p.val))
      (resCastRHom res (by omega : n + 1 - p.val = n - p.val + 1))
    dsimp only [tensorComplexObj, signSmul]
    have h1 := (tensorMap_act (res.d p.val) cast1 r (x ⟨p.val + 1, by omega⟩)).down
    have h2 := (tensorMap_act (idRHom (res.C p.val)) dRight r (x ⟨p.val, by omega⟩)).down
    rw [h1, h2]
    by_cases hp : p.val % 2 = 0
    · simp only [hp, ↓reduceIte]
      exact (M.act_add r _ _).symm
    · simp only [hp, ↓reduceIte]
      have hneg : ∀ u : M.mod.Carrier, M.act r (M.mod.neg u) = M.mod.neg (M.act r u) := fun u => by
        have h0 : M.act r M.mod.zero = M.mod.zero := by
          have ha := M.act_add r M.mod.zero M.mod.zero
          rw [M.mod.zero_add] at ha
          have hb := congrArg (M.mod.add (M.mod.neg (M.act r M.mod.zero))) ha
          rw [← M.mod.add_assoc, M.mod.add_left_neg, M.mod.zero_add] at hb
          exact hb.symm
        have ha := M.act_add r (M.mod.neg u) u
        rw [M.mod.add_left_neg, h0] at ha
        have hb := congrArg (fun z => M.mod.add z (M.mod.neg (M.act r u))) ha
        rw [M.mod.add_assoc, (km_add_right_neg M.mod _).down,
            (km_add_zero M.mod _).down, M.mod.zero_add] at hb
        exact hb.symm
      exact (Eq.trans (M.act_add r _ _) (congrArg (M.mod.add _) (hneg _))).symm

private def counitTensorBil {K : CRing} (R : HopfAlg K) :
    KBilin R.alg.mod R.alg.mod (trivialMod R).mod where
  toFun r1 r2 := K.mul (R.counit r1) (R.counit r2)
  map_add_left x1 x2 y := by
    dsimp only [trivialMod]
    rw [R.counit_add, K.mul_comm, K.left_distrib,
        K.mul_comm (R.counit y), K.mul_comm (R.counit y)]
  map_add_right x y1 y2 := by dsimp only [trivialMod]; rw [R.counit_add, K.left_distrib]
  map_smul_left c x y := by dsimp only [trivialMod]; rw [R.counit_smul, K.mul_assoc]
  map_smul_right c x y := by
    dsimp only [trivialMod]
    rw [R.counit_smul, ← K.mul_assoc, K.mul_comm (R.counit x) c, K.mul_assoc]

private def counitLeftBil {K : CRing} (R : HopfAlg K) :
    KBilin R.alg.mod R.alg.mod R.alg.mod where
  toFun x y := R.alg.mod.smul (R.counit x) y
  map_add_left x1 x2 y := by rw [R.counit_add, R.alg.mod.add_smul]
  map_add_right x y1 y2 := R.alg.mod.smul_add (R.counit x) y1 y2
  map_smul_left c x y := by rw [R.counit_smul, R.alg.mod.mul_smul]
  map_smul_right c x y := by rw [← R.alg.mod.mul_smul, K.mul_comm, R.alg.mod.mul_smul]

private def counit_tensor_eq {K : CRing} (R : HopfAlg K) (r : R.alg.mod.Carrier) :
    PLift ((tensorLift (counitTensorBil R)).toFun (R.comul r) = R.counit r) :=
  ⟨by
    have h1 := congrArg R.counit (R.counit_comul_left r)
    have h2 : R.counit ((tensorLift (counitLeftBil R)).toFun (R.comul r)) =
        (tensorLift (counitTensorBil R)).toFun (R.comul r) :=
      (tensorHom_eq_of_tmul
        { toFun := fun u => R.counit ((tensorLift (counitLeftBil R)).toFun u)
          map_add := fun u1 u2 => by
            dsimp only [trivialMod]; rw [(tensorLift (counitLeftBil R)).map_add, R.counit_add]
          map_smul := fun c u => by
            dsimp only [trivialMod]; rw [(tensorLift (counitLeftBil R)).map_smul, R.counit_smul] }
        (tensorLift (counitTensorBil R))
        (fun r1 r2 => R.counit_smul (R.counit r1) r2)).down (R.comul r)
    exact h2.symm.trans h1⟩

private def tensorMulTrivialBil {K : CRing} {R : HopfAlg K} {M N : RMod R}
    (a : RHom M (trivialMod R)) (b : RHom N (trivialMod R)) :
    KBilin M.mod N.mod (trivialMod R).mod where
  toFun x y := K.mul (a.hom.toFun x) (b.hom.toFun y)
  map_add_left x1 x2 y := by
    have ha := a.hom.map_add x1 x2
    dsimp only [trivialMod] at ha ⊢
    rw [ha, K.mul_comm, K.left_distrib,
        K.mul_comm (b.hom.toFun y), K.mul_comm (b.hom.toFun y)]
  map_add_right x y1 y2 := by
    have hb := b.hom.map_add y1 y2
    dsimp only [trivialMod] at hb ⊢
    rw [hb, K.left_distrib]
  map_smul_left c x y := by
    have ha := a.hom.map_smul c x
    dsimp only [trivialMod] at ha ⊢
    rw [ha]; exact K.mul_assoc c (a.hom.toFun x) (b.hom.toFun y)
  map_smul_right c x y := by
    have hb := b.hom.map_smul c y
    dsimp only [trivialMod] at hb ⊢
    rw [hb]
    let ax : K.Carrier := a.hom.toFun x
    let by_ : K.Carrier := b.hom.toFun y
    change K.mul ax (K.mul c by_) = K.mul c (K.mul ax by_)
    rw [← K.mul_assoc, K.mul_comm ax c, K.mul_assoc]

private def tensorMulTrivial {K : CRing} {R : HopfAlg K} {M N : RMod R}
    (a : RHom M (trivialMod R)) (b : RHom N (trivialMod R)) :
    RHom (tensorRMod M N) (trivialMod R) where
  hom := tensorLift (tensorMulTrivialBil a b)
  map_act r x := by
    let F : KHom (tensorKMod M.mod N.mod) (trivialMod R).mod :=
      tensorLift (tensorMulTrivialBil a b)
    exact (tensorHom_eq_of_tmul
      { toFun := fun u => F.toFun ((tensorRMod M N).act r u)
        map_add := fun u1 u2 => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_add, F.map_add]
        map_smul := fun c u => by dsimp only [tensorRMod]; rw [(tensorLift (diagActPure M N r)).map_smul, F.map_smul] }
      { toFun := fun u => (trivialMod R).act r (F.toFun u)
        map_add := fun u1 u2 => by rw [F.map_add, (trivialMod R).act_add]
        map_smul := fun c u => by rw [F.map_smul, (trivialMod R).act_smul] }
      (fun u v => by
        have h3 : F.toFun ((tensorRMod M N).act r (@tmul K M.mod N.mod u v)) =
            K.mul
              ((tensorLift (counitTensorBil R)).toFun (R.comul r))
              (K.mul (a.hom.toFun u) (b.hom.toFun v)) :=
          (tensorHom_eq_of_tmul
            { toFun := fun w => F.toFun ((pairActHom M N u v).toFun w)
              map_add := fun w1 w2 => by rw [(pairActHom M N u v).map_add, F.map_add]
              map_smul := fun c w => by rw [(pairActHom M N u v).map_smul, F.map_smul] }
            { toFun := fun w => K.mul ((tensorLift (counitTensorBil R)).toFun w) (K.mul (a.hom.toFun u) (b.hom.toFun v))
              map_add := fun w1 w2 => by
                have hc := (tensorLift (counitTensorBil R)).map_add w1 w2
                dsimp only [trivialMod] at hc ⊢
                rw [hc, K.mul_comm, K.left_distrib,
                    K.mul_comm (K.mul (a.hom.toFun u) (b.hom.toFun v)),
                    K.mul_comm (K.mul (a.hom.toFun u) (b.hom.toFun v))]
              map_smul := fun c w => by
                have hc := (tensorLift (counitTensorBil R)).map_smul c w
                dsimp only [trivialMod] at hc ⊢
                rw [hc]; exact K.mul_assoc c _ _ }
            (fun r1 r2 => by
              change K.mul (a.hom.toFun (M.act r1 u)) (b.hom.toFun (N.act r2 v)) =
                K.mul (K.mul (R.counit r1) (R.counit r2)) (K.mul (a.hom.toFun u) (b.hom.toFun v))
              rw [a.map_act, b.map_act]
              let au : K.Carrier := a.hom.toFun u
              let bv : K.Carrier := b.hom.toFun v
              change K.mul (K.mul (R.counit r1) au) (K.mul (R.counit r2) bv) =
                K.mul (K.mul (R.counit r1) (R.counit r2)) (K.mul au bv)
              rw [K.mul_assoc, ← K.mul_assoc au (R.counit r2),
                  K.mul_comm au (R.counit r2),
                  K.mul_assoc (R.counit r2), ← K.mul_assoc])).down (R.comul r)
        rw [h3, (counit_tensor_eq R r).down]; rfl)).down x

/-- Augmentation `ε_{C ⊗ C} : (C ⊗_K C)_0 → K` sending `x ⊗ y ↦ ε(x) · ε(y)`. -/
def tensorAug {K : CRing} {R : HopfAlg K} (res : FreeRRes R) :
    RHom (tensorComplexObj res 0) (trivialMod R) where
  hom :=
    { toFun := fun tau => (tensorMulTrivial res.aug res.aug).hom.toFun (tau ⟨0, by omega⟩)
      map_add := fun x y => (tensorMulTrivial res.aug res.aug).hom.map_add _ _
      map_smul := fun c x => (tensorMulTrivial res.aug res.aug).hom.map_smul c _ }
  map_act r x := (tensorMulTrivial res.aug res.aug).map_act r (x ⟨0, by omega⟩)

/-- An `R`-linear chain map `C_* → C_* ⊗_K C_*`. -/
structure TensorChainMap {K : CRing} {R : HopfAlg K} (res : FreeRRes R) where
  map : ∀ n : Nat, RHom (res.C n) (tensorComplexObj res n)
  comm : ∀ (n : Nat) (x : (res.C (n + 1)).mod.Carrier),
    (tensorComplexDiff res n).hom.toFun ((map (n + 1)).hom.toFun x) =
      (map n).hom.toFun ((res.d n).hom.toFun x)

/-- A diagonal approximation `Δ : C_* → C_* ⊗_K C_*` commuting with the augmentation. -/
structure DiagApprox {K : CRing} {R : HopfAlg K} (res : FreeRRes R) where
  chain : TensorChainMap res
  aug_comm : ∀ x : (res.C 0).mod.Carrier,
    (tensorAug res).hom.toFun ((chain.map 0).hom.toFun x) = res.aug.hom.toFun x

/-- An `R`-linear chain homotopy between two `R`-chain maps `C_* → C_* ⊗_K C_*`. -/
structure TensorChainHomotopy {K : CRing} {R : HopfAlg K} {res : FreeRRes R}
    (f g : TensorChainMap res) where
  h : ∀ n : Nat, RHom (res.C n) (tensorComplexObj res (n + 1))
  homotopy_zero : ∀ x : (res.C 0).mod.Carrier,
    (tensorComplexObj res 0).mod.sub ((f.map 0).hom.toFun x) ((g.map 0).hom.toFun x) =
      (tensorComplexDiff res 0).hom.toFun ((h 0).hom.toFun x)
  homotopy_succ : ∀ (n : Nat) (x : (res.C (n + 1)).mod.Carrier),
    (tensorComplexObj res (n + 1)).mod.sub ((f.map (n + 1)).hom.toFun x) ((g.map (n + 1)).hom.toFun x) =
      (tensorComplexObj res (n + 1)).mod.add
        ((tensorComplexDiff res (n + 1)).hom.toFun ((h (n + 1)).hom.toFun x))
        ((h n).hom.toFun ((res.d n).hom.toFun x))

/-- An `n`-cochain in `Hom_R(C_n, K)`. -/
abbrev Cochain {K : CRing} {R : HopfAlg K} (res : FreeRRes R) (n : Nat) : Type :=
  RHom (res.C n) (trivialMod R)

/-- Coboundary `(δ a)(x) = a(d_n x)` on `Hom_R(C_*, K)`. -/
def coboundary {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {n : Nat}
    (a : Cochain res n) : Cochain res (n + 1) :=
  RHom.comp a (res.d n)

/-- Predicate that a cochain `a ∈ Hom_R(C_n, K)` is a cocycle (`δ a = 0`). -/
def IsCocycle {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {n : Nat}
    (a : Cochain res n) : Prop :=
  ∀ x : (res.C (n + 1)).mod.Carrier, (coboundary a).hom.toFun x = K.zero

/-- Predicate that a cochain `a ∈ Hom_R(C_n, K)` is a coboundary (`a = δ u` for `n > 0`, or `a = 0` for `n = 0`). -/
def IsCoboundary {K : CRing} {R : HopfAlg K} (res : FreeRRes R) :
    ∀ {n : Nat}, Cochain res n → Prop
  | 0, a => ∀ x : (res.C 0).mod.Carrier, a.hom.toFun x = K.zero
  | n + 1, a => ∃ u : Cochain res n, ∀ x : (res.C (n + 1)).mod.Carrier,
      a.hom.toFun x = (coboundary u).hom.toFun x

/-- Difference `a - b` of two `n`-cochains. -/
def cochainSub {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {n : Nat}
    (a b : Cochain res n) : Cochain res n where
  hom :=
    { toFun := fun x => K.sub (a.hom.toFun x) (b.hom.toFun x)
      map_add := fun x y => by
        rw [a.hom.map_add, b.hom.map_add]
        dsimp only [CRing.sub]
        change (trivialMod R).mod.add
            ((trivialMod R).mod.add (a.hom.toFun x) (a.hom.toFun y))
            ((trivialMod R).mod.neg ((trivialMod R).mod.add (b.hom.toFun x) (b.hom.toFun y))) =
          (trivialMod R).mod.add
            ((trivialMod R).mod.add (a.hom.toFun x) ((trivialMod R).mod.neg (b.hom.toFun x)))
            ((trivialMod R).mod.add (a.hom.toFun y) ((trivialMod R).mod.neg (b.hom.toFun y)))
        rw [(km_neg_add (trivialMod R).mod _ _).down, (km_add_four (trivialMod R).mod _ _ _ _).down]
      map_smul := fun c x => by
        rw [a.hom.map_smul, b.hom.map_smul]
        dsimp only [CRing.sub]
        change (trivialMod R).mod.add ((trivialMod R).mod.smul c (a.hom.toFun x))
            ((trivialMod R).mod.neg ((trivialMod R).mod.smul c (b.hom.toFun x))) =
          (trivialMod R).mod.smul c ((trivialMod R).mod.add (a.hom.toFun x)
            ((trivialMod R).mod.neg (b.hom.toFun x)))
        rw [(trivialMod R).mod.smul_add, (km_smul_neg (trivialMod R).mod c _).down] }
  map_act r x := by
    dsimp only [CRing.sub]
    rw [a.map_act, b.map_act]
    change (trivialMod R).mod.add ((trivialMod R).mod.smul (R.counit r) (a.hom.toFun x))
        ((trivialMod R).mod.neg ((trivialMod R).mod.smul (R.counit r) (b.hom.toFun x))) =
      (trivialMod R).mod.smul (R.counit r) ((trivialMod R).mod.add (a.hom.toFun x)
        ((trivialMod R).mod.neg (b.hom.toFun x)))
    rw [(trivialMod R).mod.smul_add, (km_smul_neg (trivialMod R).mod (R.counit r) _).down]

/-- Cohomologous relation `[a] = [b]` in `Ext_R^n(K, K)` (`a - b` is a coboundary). -/
def Cohomologous {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {n : Nat}
    (a b : Cochain res n) : Prop :=
  IsCoboundary res (cochainSub a b)

/-- External Kunneth product `× : Hom_R(C_p, K) × Hom_R(C_q, K) → Hom_R((C ⊗_K C)_{p+q}, K)`
evaluating `(a × b)(τ) = (a ⊗ b)(τ_p)`. -/
def kunnethProd {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {p q : Nat}
    (a : Cochain res p) (b : Cochain res q) :
    RHom (tensorComplexObj res (p + q)) (trivialMod R) where
  hom :=
    let b' := RHom.comp b (resCastRHom res (by omega : p + q - p = q))
    { toFun := fun tau => (tensorMulTrivial a b').hom.toFun (tau ⟨p, by omega⟩)
      map_add := fun x y => (tensorMulTrivial a b').hom.map_add _ _
      map_smul := fun c x => (tensorMulTrivial a b').hom.map_smul c _ }
  map_act r x :=
    let b' := RHom.comp b (resCastRHom res (by omega : p + q - p = q))
    (tensorMulTrivial a b').map_act r (x ⟨p, by omega⟩)

/-- Cochain-level cup product `(a ∪_Δ b)(σ) = (a × b)(Δ σ)` induced by a diagonal approximation `Δ`. -/
def cupProd {K : CRing} {R : HopfAlg K} {res : FreeRRes R} (Δ : DiagApprox res) {p q : Nat}
    (a : Cochain res p) (b : Cochain res q) : Cochain res (p + q) :=
  RHom.comp (kunnethProd a b) (Δ.chain.map (p + q))

/-- A Yoneda chain lift `L : C_{*+q} → C_*` of a `q`-cocycle `b ∈ Hom_R(C_q, K)`. -/
structure YonedaLift {K : CRing} {R : HopfAlg K} (res : FreeRRes R) {q : Nat}
    (b : Cochain res q) where
  map : ∀ p : Nat, RHom (res.C (p + q)) (res.C p)
  aug_lift : ∀ x : (res.C (0 + q)).mod.Carrier,
    res.aug.hom.toFun ((map 0).hom.toFun x) = b.hom.toFun (resCast res (by omega : 0 + q = q) x)
  comm : ∀ (p : Nat) (x : (res.C (p + 1 + q)).mod.Carrier),
    (res.d p).hom.toFun ((map (p + 1)).hom.toFun x) =
      (map p).hom.toFun ((res.d (p + q)).hom.toFun (resCast res (by omega : p + 1 + q = p + q + 1) x))

/-- Cochain-level Yoneda product `a ∘ L_p ∈ Hom_R(C_{p+q}, K)`. -/
def yonedaProd {K : CRing} {R : HopfAlg K} {res : FreeRRes R} {p q : Nat}
    (a : Cochain res p) {b : Cochain res q} (L : YonedaLift res b) : Cochain res (p + q) :=
  RHom.comp a (L.map p)

theorem main :
    -- Part 1: Kunneth Leibniz rule and existence/uniqueness of diagonal approximation for any R-free resolution
    (∀ (K : CRing) (R : HopfAlg K) (res : FreeRRes R),
      (∀ (p q : Nat) (a : Cochain res p) (b : Cochain res q)
          (tau : (tensorComplexObj res (p + q + 1)).mod.Carrier),
        (kunnethProd a b).hom.toFun ((tensorComplexDiff res (p + q)).hom.toFun tau) =
          K.add
            ((kunnethProd (coboundary a) b).hom.toFun
              (cast (congrArg (fun m => (tensorComplexObj res m).mod.Carrier) (by omega : p + q + 1 = p + 1 + q)) tau))
            (signSmul (trivialMod R).mod p
              ((kunnethProd a (coboundary b)).hom.toFun tau))) ∧
      Nonempty (DiagApprox res) ∧
      (∀ Δ Δ' : DiagApprox res, Nonempty (TensorChainHomotopy Δ.chain Δ'.chain))) ∧
    -- Part 2: Well-defined cup product on Ext independent of Δ, coinciding with the Yoneda product
    (∀ (K : CRing) (R : HopfAlg K) (res : FreeRRes R)
        (Δ Δ' : DiagApprox res) (p q : Nat)
        (a a' : Cochain res p) (b b' : Cochain res q),
      IsCocycle a → IsCocycle a' → IsCocycle b → IsCocycle b' →
      Cohomologous res a' a → Cohomologous res b' b →
      IsCocycle (cupProd Δ a b) ∧
      Cohomologous res (cupProd Δ a' b') (cupProd Δ a b) ∧
      Cohomologous res (cupProd Δ a b) (cupProd Δ' a b) ∧
      Nonempty (YonedaLift res b) ∧
      (∀ L : YonedaLift res b, Cohomologous res (cupProd Δ a b) (yonedaProd a L))) ∧
    -- Part 3: Positive non-degenerate witness (non-zero cup square in Ext^2)
    (∃ (K : CRing) (R : HopfAlg K) (res : FreeRRes R) (Δ : DiagApprox res)
        (x : Cochain res 1),
      IsCocycle x ∧ ¬ IsCoboundary res (cupProd Δ x x)) ∧
    -- Part 4: Negative witness (chain map not lifting id_K fails to reproduce the Yoneda product)
    (∃ (K : CRing) (R : HopfAlg K) (res : FreeRRes R) (x : Cochain res 1)
        (Δ_bad : TensorChainMap res),
      IsCocycle x ∧
      ∀ L : YonedaLift res x,
        ¬ Cohomologous res (RHom.comp (kunnethProd x x) (Δ_bad.map (1 + 1))) (yonedaProd x L)) := by
  sorry

end OMA.S_mo_104048
