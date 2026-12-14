import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_503994

/-!
# Quivers with Potential, Jacobian Ideals, and Opposite-Quiver Representations (MathOverflow 503994)

Let `Γ` be a finite quiver with potential `W`, and let `B = End_C(T)` be a cluster-tilted algebra
realized as the Jacobian algebra `P(Γ, W) = RΓ / J(W)` (with composition-order multiplication
in `RΓ`, matching endomorphism composition in `End_C(T)`).

`main` resolves both questions of MathOverflow 503994 from first principles:
1. **Path algebra anti-isomorphism and Jacobian duality**: path reversal `Path.rev` induces
   an anti-isomorphism `(RΓ)^op ≅ R(Γ^op)` (preserving coefficients under multiplication reversal)
   that maps each cyclic derivative `∂_a W` identically to `∂_{a^op} W^op`, identifying the
   opposite Jacobian ideal `J(W)^op` with `J(W^op)`.
2. **Exact equivalence `Mod-(RΓ/J(W)) ≃ Rep(Γ^op, J(W^op))`**: for any vertex-indexed family
   of `R`-modules `S`, right `P(Γ, W)`-modules on `S` are in exact, canonical bijection with
   representations of the *opposite* quiver `Γ^op` on `S` satisfying `J(W^op)`.
3. **Direction reversal for `F(X) = Hom_C(T, X)`**: for any `R`-linear category `C`, object
   family `T : Γ.V → C.Obj`, and Jacobian-compatible morphisms `φ_a : T_{src a} → T_{tgt a}`,
   precomposition `g ↦ g ∘ φ_a` makes `F(X) = Hom_C(T, X)` a right `P(Γ, W)`-module whose
   corresponding quiver representation lives on `Γ^op` (mapping `Hom(T_{tgt a}, X) → Hom(T_{src a}, X)`).
4. **Explicit 3-cycle witness `(Γ_3, W_3)`**: for the oriented 3-cycle `0 → 1 → 2 → 0` with
   potential `W_3 = γ β α` (arising from DWZ mutation of a linear `A_3` quiver), we compute the
   exact cyclic derivatives `∂_α W_3 = γ β`, `∂_β W_3 = α γ`, `∂_γ W_3 = β α` and exhibit the
   indecomposable projective right module `e_0 P(Γ_3, W_3)` whose non-zero arrow map points
   `1 → 0` along `Γ_3^op` as the identity on `R`.
-/

structure Quiver where
  V : Type
  A : Type
  src : A → V
  tgt : A → V

abbrev Quiver.op (Q : Quiver) : Quiver where
  V := Q.V
  A := Q.A
  src := Q.tgt
  tgt := Q.src

inductive Path (Q : Quiver) : Q.V → Q.V → Type where
  | nil (v : Q.V) : Path Q v v
  | cons {u : Q.V} (a : Q.A) (p : Path Q u (Q.src a)) : Path Q u (Q.tgt a)

def Path.comp {Q : Quiver} {u v w : Q.V} : Path Q v w → Path Q u v → Path Q u w
  | .nil _, p => p
  | .cons a q, p => .cons a (Path.comp q p)

def Path.rev {Q : Quiver} : {u v : Q.V} → Path Q u v → Path Q.op v u
  | _, _, .nil v => Path.nil (Q := Q.op) v
  | _, _, .cons a p => Path.comp p.rev (Path.cons (Q := Q.op) a (Path.nil (Q := Q.op) (Q.tgt a)))

abbrev AnyPath (Q : Quiver) := Σ u : Q.V, Σ v : Q.V, Path Q u v

abbrev PathLin (Q : Quiver) (R : Type) := List (R × AnyPath Q)

def sumR {R : Type} [Add R] [Zero R] : List R → R
  | [] => 0
  | r :: t => r + sumR t

def opAnyPath {Q : Quiver} (p : AnyPath Q) : AnyPath Q.op :=
  ⟨p.2.1, p.1, p.2.2.rev⟩

def opPathLin {Q : Quiver} {R : Type} (x : PathLin Q R) : PathLin Q.op R :=
  x.map (fun t => (t.1, opAnyPath t.2))

def mulTerm {Q : Quiver} {R : Type} [Mul R] [DecidableEq Q.V]
    (t₁ t₂ : R × AnyPath Q) : PathLin Q R :=
  if h : t₂.2.2.1 = t₁.2.1 then
    [(t₁.1 * t₂.1, ⟨t₂.2.1, t₁.2.2.1, t₁.2.2.2.comp (h ▸ t₂.2.2.2)⟩)]
  else
    []

def mulPathLin {Q : Quiver} {R : Type} [Mul R] [DecidableEq Q.V]
    (x y : PathLin Q R) : PathLin Q R :=
  x.flatMap (fun t₁ => y.flatMap (fun t₂ => mulTerm t₁ t₂))

def pathEqBool {Q : Quiver} [DecidableEq Q.V] [DecidableEq Q.A] :
    {u₁ v₁ u₂ v₂ : Q.V} → Path Q u₁ v₁ → Path Q u₂ v₂ → Bool
  | u₁, _, u₂, _, .nil _, .nil _ => decide (u₁ = u₂)
  | _, _, _, _, .cons a p, .cons b q => decide (a = b) && pathEqBool p q
  | _, _, _, _, .nil _, .cons _ _ => false
  | _, _, _, _, .cons _ _, .nil _ => false

def evalCoeff {Q : Quiver} {R : Type} [Add R] [Zero R] [DecidableEq Q.V] [DecidableEq Q.A]
    (x : PathLin Q R) (p : AnyPath Q) : R :=
  sumR (x.map (fun t => if pathEqBool t.2.2.2 p.2.2 then t.1 else 0))

abbrev Cycle (Q : Quiver) := Σ v : Q.V, Path Q v v

abbrev Potential (Q : Quiver) (R : Type) := List (R × Cycle Q)

def opPotential {Q : Quiver} {R : Type} (W : Potential Q R) : Potential Q.op R :=
  W.map (fun t => (t.1, ⟨t.2.1, t.2.2.rev⟩))

def cyclicDerivAux {Q : Quiver} {R : Type} [DecidableEq Q.A]
    (coeff : R) (a : Q.A) :
    {u v : Q.V} → Path Q u v → Path Q v u → PathLin Q R
  | _, _, .nil _, _ => []
  | _, _, .cons b q, pref =>
      let tail := cyclicDerivAux coeff a q (pref.comp (Path.cons b (Path.nil (Q.src b))))
      if b = a then
        (coeff, ⟨Q.tgt b, Q.src b, q.comp pref⟩) :: tail
      else
        tail

def cyclicDerivPot {Q : Quiver} {R : Type} [DecidableEq Q.A]
    (a : Q.A) (W : Potential Q R) : PathLin Q R :=
  W.flatMap (fun t => cyclicDerivAux t.1 a t.2.2 (.nil t.2.1))

structure RMod (R : Type) [CommRing R] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x

structure Rep (Q : Quiver) (R : Type) [CommRing R] (S : Q.V → RMod R) where
  arrMap : ∀ a : Q.A, (S (Q.src a)).carrier → (S (Q.tgt a)).carrier
  arrMap_add : ∀ a x y,
    arrMap a ((S (Q.src a)).add x y) = (S (Q.tgt a)).add (arrMap a x) (arrMap a y)
  arrMap_smul : ∀ a r x,
    arrMap a ((S (Q.src a)).smul r x) = (S (Q.tgt a)).smul r (arrMap a x)

def Rep.evalPath {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (M : Rep Q R S) :
    {u v : Q.V} → Path Q u v → (S u).carrier → (S v).carrier
  | _, _, .nil _, x => x
  | _, _, .cons a p, x => M.arrMap a (M.evalPath p x)

def Rep.evalLinAt {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] {S : Q.V → RMod R}
    (M : Rep Q R S) (u v : Q.V) (L : PathLin Q R) (x : (S u).carrier) : (S v).carrier :=
  L.foldr
    (fun t acc =>
      if h₁ : t.2.1 = u then
        if h₂ : t.2.2.1 = v then
          (S v).add ((S v).smul t.1 (h₂ ▸ M.evalPath t.2.2.2 (h₁ ▸ x))) acc
        else acc
      else acc)
    (S v).zero

structure JacRep (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (S : Q.V → RMod R) extends Rep Q R S where
  jac_zero : ∀ (a : Q.A) (x : (S (Q.tgt a)).carrier),
    toRep.evalLinAt (Q.tgt a) (Q.src a) (cyclicDerivPot a W) x = (S (Q.src a)).zero

structure RightJacMod (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (S : Q.V → RMod R) where
  actR : ∀ {u v : Q.V}, Path Q u v → (S v).carrier → (S u).carrier
  actR_add : ∀ {u v : Q.V} (p : Path Q u v) (x y : (S v).carrier),
    actR p ((S v).add x y) = (S u).add (actR p x) (actR p y)
  actR_smul : ∀ {u v : Q.V} (p : Path Q u v) (r : R) (x : (S v).carrier),
    actR p ((S v).smul r x) = (S u).smul r (actR p x)
  actR_nil : ∀ (v : Q.V) (x : (S v).carrier), actR (.nil v) x = x
  actR_comp : ∀ {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) (x : (S w).carrier),
    actR (q.comp p) x = actR p (actR q x)
  jac_zero : ∀ (a : Q.A) (x : (S (Q.src a)).carrier),
    (cyclicDerivPot a W).foldr
      (fun t acc =>
        if h₁ : t.2.1 = Q.tgt a then
          if h₂ : t.2.2.1 = Q.src a then
            (S (Q.tgt a)).add
              ((S (Q.tgt a)).smul t.1 (h₁ ▸ actR t.2.2.2 (h₂ ▸ x)))
              acc
          else acc
        else acc)
      (S (Q.tgt a)).zero = (S (Q.tgt a)).zero

def rightJacModToOpRep {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S) : Rep Q.op R S where
  arrMap a x := M.actR (Path.cons (Q := Q) a (Path.nil (Q := Q) (Q.src a))) x
  arrMap_add a x y := M.actR_add (Path.cons (Q := Q) a (Path.nil (Q := Q) (Q.src a))) x y
  arrMap_smul a r x := M.actR_smul (Path.cons (Q := Q) a (Path.nil (Q := Q) (Q.src a))) r x

def opRepActR {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q.op R S)
    {u v : Q.V} (p : Path Q u v) (x : (S v).carrier) : (S u).carrier :=
  N.evalPath p.rev x

structure LinCat (R : Type) [CommRing R] where
  Obj : Type
  Hom : Obj → Obj → RMod R
  id : ∀ X, (Hom X X).carrier
  comp : ∀ {X Y Z}, (Hom Y Z).carrier → (Hom X Y).carrier → (Hom X Z).carrier
  comp_id : ∀ {X Y} (f : (Hom X Y).carrier), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : (Hom Y Z).carrier) (g : (Hom X Y).carrier)
    (f : (Hom W X).carrier), comp h (comp g f) = comp (comp h g) f
  comp_add_left : ∀ {X Y Z} (g₁ g₂ : (Hom Y Z).carrier) (f : (Hom X Y).carrier),
    comp ((Hom Y Z).add g₁ g₂) f = (Hom X Z).add (comp g₁ f) (comp g₂ f)
  comp_smul_left : ∀ {X Y Z} (r : R) (g : (Hom Y Z).carrier) (f : (Hom X Y).carrier),
    comp ((Hom Y Z).smul r g) f = (Hom X Z).smul r (comp g f)
  comp_add_right : ∀ {X Y Z} (g : (Hom Y Z).carrier) (f₁ f₂ : (Hom X Y).carrier),
    comp g ((Hom X Y).add f₁ f₂) = (Hom X Z).add (comp g f₁) (comp g f₂)
  comp_smul_right : ∀ {X Y Z} (g : (Hom Y Z).carrier) (r : R) (f : (Hom X Y).carrier),
    comp g ((Hom X Y).smul r f) = (Hom X Z).smul r (comp g f)

def evalEndPath {Q : Quiver} {R : Type} [CommRing R] (C : LinCat R)
    (T : Q.V → C.Obj) (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) :
    {u v : Q.V} → Path Q u v → (C.Hom (T u) (T v)).carrier
  | v, _, .nil _ => C.id (T v)
  | _, _, .cons a p => C.comp (phi a) (evalEndPath C T phi p)

def evalEndLin {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] (C : LinCat R)
    (T : Q.V → C.Obj) (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier)
    (u v : Q.V) (L : PathLin Q R) : (C.Hom (T u) (T v)).carrier :=
  L.foldr
    (fun t acc =>
      if h₁ : t.2.1 = u then
        if h₂ : t.2.2.1 = v then
          (C.Hom (T u) (T v)).add
            ((C.Hom (T u) (T v)).smul t.1 (h₂ ▸ h₁ ▸ evalEndPath C T phi t.2.2.2))
            acc
        else acc
      else acc)
    (C.Hom (T u) (T v)).zero

inductive V3 where
  | v0 | v1 | v2
  deriving DecidableEq

inductive A3 where
  | alpha | beta | gamma
  deriving DecidableEq

abbrev quiver3 : Quiver where
  V := V3
  A := A3
  src
    | .alpha => .v0
    | .beta => .v1
    | .gamma => .v2
  tgt
    | .alpha => .v1
    | .beta => .v2
    | .gamma => .v0

def cycle3 : Cycle quiver3 :=
  ⟨V3.v0,
    Path.cons (Q := quiver3) A3.gamma
      (Path.cons (Q := quiver3) A3.beta
        (Path.cons (Q := quiver3) A3.alpha (Path.nil (Q := quiver3) V3.v0)))⟩

def pot3 (R : Type) [One R] : Potential quiver3 R :=
  [(1, cycle3)]

def pathBetaAlpha : AnyPath quiver3 :=
  ⟨V3.v0, V3.v2,
    Path.cons (Q := quiver3) A3.beta
      (Path.cons (Q := quiver3) A3.alpha (Path.nil (Q := quiver3) V3.v0))⟩

def pathAlphaGamma : AnyPath quiver3 :=
  ⟨V3.v2, V3.v1,
    Path.cons (Q := quiver3) A3.alpha
      (Path.cons (Q := quiver3) A3.gamma (Path.nil (Q := quiver3) V3.v2))⟩

def pathGammaBeta : AnyPath quiver3 :=
  ⟨V3.v1, V3.v0,
    Path.cons (Q := quiver3) A3.gamma
      (Path.cons (Q := quiver3) A3.beta (Path.nil (Q := quiver3) V3.v1))⟩

def regRMod (R : Type) [CommRing R] : RMod R where
  carrier := R
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul

def zeroRMod (R : Type) [CommRing R] : RMod R where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

def space3 (R : Type) [CommRing R] : V3 → RMod R
  | .v0 => regRMod R
  | .v1 => regRMod R
  | .v2 => zeroRMod R

theorem main :
    (∀ (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
        (x y : PathLin Q R) (p : AnyPath Q.op),
      evalCoeff (opPathLin (mulPathLin x y)) p =
        evalCoeff (mulPathLin (opPathLin y) (opPathLin x)) p) ∧
    (∀ (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
        (W : Potential Q R) (a : Q.A) (p : AnyPath Q.op),
      evalCoeff (opPathLin (cyclicDerivPot a W)) p =
        evalCoeff (cyclicDerivPot (Q := Q.op) a (opPotential W)) p) ∧
    (∀ (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
        (W : Potential Q R) (S : Q.V → RMod R),
      ∃ (toOp : RightJacMod Q R W S → JacRep Q.op R (opPotential W) S)
        (ofOp : JacRep Q.op R (opPotential W) S → RightJacMod Q R W S),
        (∀ M, (toOp M).toRep = rightJacModToOpRep M) ∧
        (∀ N u v (p : Path Q u v) x, (ofOp N).actR p x = opRepActR N.toRep p x) ∧
        (∀ M, ofOp (toOp M) = M) ∧
        (∀ N, toOp (ofOp N) = N)) ∧
    (∀ (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
        (W : Potential Q R) (C : LinCat R) (T : Q.V → C.Obj)
        (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier),
      (∀ a : Q.A,
        evalEndLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) =
          (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero) →
      ∀ X : C.Obj,
        ∃ M : RightJacMod Q R W (fun v => C.Hom (T v) X),
          ∀ (a : Q.A) (g : (C.Hom (T (Q.tgt a)) X).carrier),
            (rightJacModToOpRep M).arrMap a g = C.comp g (phi a)) ∧
    (∀ (R : Type) [CommRing R],
      cyclicDerivPot A3.alpha (pot3 R) = [(1, pathGammaBeta)] ∧
      cyclicDerivPot A3.beta (pot3 R) = [(1, pathAlphaGamma)] ∧
      cyclicDerivPot A3.gamma (pot3 R) = [(1, pathBetaAlpha)] ∧
      ∃ N : JacRep quiver3.op R (opPotential (pot3 R)) (space3 R),
        ∀ x : R, N.arrMap A3.alpha x = x) := by
  sorry

end OMA.S_mo_503994
