import Mathlib.Logic.Basic

/-!
# MathOverflow 219204: When is the base change map for Ext an isomorphism?

In Altman and Kleiman, *Compactifying the Picard scheme* (Adv. Math. 35, 1980, §1, Theorem 1.9),
for a finitely presented morphism `f : X -> S`, locally finitely presented `O_X`-modules `I, F`,
and a base change `g : T -> S` with quasi-coherent `O_T`-module `M`, the derived-hom complex
representing `RHom(I, F)` yields canonical base change homomorphisms
`b^q(M) : H^q(K) ⊗_S M -> H^q(K ⊗_S M)` (modeling `Ext^q(I, F) ⊗_S M -> Ext^q(I_T, F ⊗_S M)`).

This formalization develops the commutative-algebraic and homological core over an arbitrary
commutative ring `S`, constructing the tensor product `M ⊗_S N`, cochain complexes `K`,
cohomology modules `H^q(K)`, and the canonical base change maps `b^q(K, M)`, and proves:
1. Naturality of `b^q(K, M)` in `M` and the Flat Base Change Theorem: whenever `M` is flat
   over `S`, `b^q(K, M)` is an isomorphism for every degree `q`.
2. The Altman-Kleiman Split / Locally-Free Criterion: whenever `0 -> Z^q(K) -> K^q -> B^{q+1}(K) -> 0`
   splits and `B^{q+1}(K) -> K^{q+1}` admits a retraction, `b^q(K, M)` is an isomorphism for
   every `S`-module `M` (including every residue field `k(s)` without flatness).
3. Exactness characterization of injectivity and surjectivity of `b^q(K, M)` via cocycle lifting,
   together with unconditional base change isomorphism in top degree (`K^{q+1} = 0`).
4. A concrete counterexample over `S = Z` (`K : 0 -> Z --(*2)--> Z -> 0` with `M = Z/2Z`):
   `b^1(K, Z/2Z)` is an isomorphism in top degree, whereas `b^0(K, Z/2Z)` fails to be surjective
   (hence is not an isomorphism) due to non-flatness of `H^1(K) = Z/2Z`.
-/

namespace OMA.S_mo_219204

/-- A commutative ring with unity. -/
structure CommRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A module over a commutative ring `S`. -/
structure Mod (S : CommRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : S.carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (S.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (S.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul S.one a = a

/-- An `S`-module homomorphism. -/
structure ModHom {S : CommRing} (M N : Mod S) where
  toFun : M.carrier → N.carrier
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (M.smul r a) = N.smul r (toFun a)

/-- Bijectivity of an `S`-module homomorphism (i.e. isomorphism of `S`-modules). -/
def IsBijective {S : CommRing} {M N : Mod S} (f : ModHom M N) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧ (∀ y, ∃ x, f.toFun x = y)

/-- Identity module homomorphism. -/
def idHom {S : CommRing} (M : Mod S) : ModHom M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of module homomorphisms. -/
def compHom {S : CommRing} {A B C : Mod S} (g : ModHom B C) (f : ModHom A B) : ModHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_smul := fun r a => by rw [f.map_smul, g.map_smul]

/-- The zero `S`-module. -/
def zeroMod (S : CommRing) : Mod S where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

/-- The zero homomorphism between any two `S`-modules. -/
def zeroHom {S : CommRing} (M N : Mod S) : ModHom M N where
  toFun := fun _ => N.zero
  map_add := fun _ _ => (N.add_zero N.zero).symm
  map_smul := fun r _ => by
    have h0 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
      rw [← N.smul_add, N.add_zero]
    have h1 : N.add (N.neg (N.smul r N.zero)) (N.add (N.smul r N.zero) (N.smul r N.zero)) =
        N.add (N.neg (N.smul r N.zero)) (N.smul r N.zero) := congrArg (N.add _) h0
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h1
    exact h1.symm

/-- Binary quotient lift helper. -/
abbrev quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b) :
    Quot ra → Quot rb → γ :=
  fun x y => Quot.lift (fun a => Quot.lift (f a) (hr a) y)
    (fun a₁ a₂ h => Quot.inductionOn y (fun b => hl a₁ a₂ b h)) x

/-- Free syntactic terms for the tensor product `M ⊗_S N`. -/
inductive PreTensor (A B : Type) : Type where
  | pure : A → B → PreTensor A B
  | zero : PreTensor A B
  | add : PreTensor A B → PreTensor A B → PreTensor A B
  | neg : PreTensor A B → PreTensor A B

/-- Scalar multiplication on `PreTensor` acting on the left factor. -/
def preTensorSmul {S : CommRing} {M N : Mod S} (r : S.carrier) :
    PreTensor M.carrier N.carrier → PreTensor M.carrier N.carrier
  | .pure m n => .pure (M.smul r m) n
  | .zero => .zero
  | .add x y => .add (preTensorSmul r x) (preTensorSmul r y)
  | .neg x => .neg (preTensorSmul r x)

/-- Defining congruence relation for the tensor product `M ⊗_S N`. -/
inductive TensorRel {S : CommRing} (M N : Mod S) :
    PreTensor M.carrier N.carrier → PreTensor M.carrier N.carrier → Prop where
  | refl : ∀ x, TensorRel M N x x
  | symm : ∀ {x y}, TensorRel M N x y → TensorRel M N y x
  | trans : ∀ {x y z}, TensorRel M N x y → TensorRel M N y z → TensorRel M N x z
  | add_congr : ∀ {x₁ x₂ y₁ y₂}, TensorRel M N x₁ x₂ → TensorRel M N y₁ y₂ →
      TensorRel M N (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr : ∀ {x₁ x₂}, TensorRel M N x₁ x₂ → TensorRel M N (.neg x₁) (.neg x₂)
  | add_assoc : ∀ x y z, TensorRel M N (.add (.add x y) z) (.add x (.add y z))
  | zero_add : ∀ x, TensorRel M N (.add .zero x) x
  | add_zero : ∀ x, TensorRel M N (.add x .zero) x
  | add_left_neg : ∀ x, TensorRel M N (.add (.neg x) x) .zero
  | add_comm : ∀ x y, TensorRel M N (.add x y) (.add y x)
  | pure_add_left : ∀ m₁ m₂ n,
      TensorRel M N (.pure (M.add m₁ m₂) n) (.add (.pure m₁ n) (.pure m₂ n))
  | pure_add_right : ∀ m n₁ n₂,
      TensorRel M N (.pure m (N.add n₁ n₂)) (.add (.pure m n₁) (.pure m n₂))
  | pure_smul : ∀ r m n,
      TensorRel M N (.pure (M.smul r m) n) (.pure m (N.smul r n))

/-- The tensor product `M ⊗_S N` as an `S`-module. -/
abbrev tensorProdMod {S : CommRing} (M N : Mod S) : Mod S where
  carrier := Quot (TensorRel M N)
  zero := Quot.mk (TensorRel M N) PreTensor.zero
  add := quotLift2 (fun x y => Quot.mk (TensorRel M N) (PreTensor.add x y))
    (fun x y₁ y₂ hy => Quot.sound (TensorRel.add_congr (TensorRel.refl x) hy))
    (fun x₁ x₂ y hx => Quot.sound (TensorRel.add_congr hx (TensorRel.refl y)))
  neg := Quot.lift (fun x => Quot.mk (TensorRel M N) (PreTensor.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
  smul := fun r => Quot.lift (fun x => Quot.mk _ (preTensorSmul r x)) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 =>
      change quotLift2 (fun a b => Quot.mk (TensorRel M N) (.add a b))
          (fun a b₁ b₂ hb => Quot.sound (TensorRel.add_congr (TensorRel.refl a) hb))
          (fun a₁ a₂ b ha => Quot.sound (TensorRel.add_congr ha (TensorRel.refl b)))
          (Quot.mk _ _) (Quot.mk _ _) =
        quotLift2 (fun a b => Quot.mk (TensorRel M N) (.add a b))
          (fun a b₁ b₂ hb => Quot.sound (TensorRel.add_congr (TensorRel.refl a) hb))
          (fun a₁ a₂ b ha => Quot.sound (TensorRel.add_congr ha (TensorRel.refl b)))
          (Quot.mk _ _) (Quot.mk _ _)
      rw [ih1, ih2]
    | neg_congr _ ih =>
      change Quot.lift (fun a => Quot.mk (TensorRel M N) (.neg a))
        (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) (Quot.mk _ _) =
        Quot.lift (fun a => Quot.mk (TensorRel M N) (.neg a))
        (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) (Quot.mk _ _)
      rw [ih]
    | add_assoc a b c => exact Quot.sound (TensorRel.add_assoc _ _ _)
    | zero_add a => exact Quot.sound (TensorRel.zero_add _)
    | add_zero a => exact Quot.sound (TensorRel.add_zero _)
    | add_left_neg a => exact Quot.sound (TensorRel.add_left_neg _)
    | add_comm a b => exact Quot.sound (TensorRel.add_comm _ _)
    | pure_add_left m₁ m₂ n =>
      show Quot.mk (TensorRel M N) (PreTensor.pure (M.smul r (M.add m₁ m₂)) n) =
        Quot.mk (TensorRel M N) (PreTensor.add (PreTensor.pure (M.smul r m₁) n) (PreTensor.pure (M.smul r m₂) n))
      rw [M.smul_add]
      exact Quot.sound (TensorRel.pure_add_left _ _ _)
    | pure_add_right m n₁ n₂ =>
      exact Quot.sound (TensorRel.pure_add_right _ _ _)
    | pure_smul s m n =>
      show Quot.mk (TensorRel M N) (PreTensor.pure (M.smul r (M.smul s m)) n) =
        Quot.mk (TensorRel M N) (PreTensor.pure (M.smul r m) (N.smul s n))
      rw [← M.mul_smul, S.mul_comm, M.mul_smul]
      exact Quot.sound (TensorRel.pure_smul s (M.smul r m) n))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z => exact Quot.sound (TensorRel.add_assoc x y z)
  zero_add := fun a => by induction a using Quot.ind with | _ x => exact Quot.sound (TensorRel.zero_add x)
  add_zero := fun a => by induction a using Quot.ind with | _ x => exact Quot.sound (TensorRel.add_zero x)
  add_left_neg := fun a => by induction a using Quot.ind with | _ x => exact Quot.sound (TensorRel.add_left_neg x)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => exact Quot.sound (TensorRel.add_comm x y)
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => rfl
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    dsimp only
    induction x with
    | pure m n =>
      show Quot.mk (TensorRel M N) (PreTensor.pure (M.smul (S.add r s) m) n) =
        Quot.mk (TensorRel M N) (PreTensor.add (PreTensor.pure (M.smul r m) n) (PreTensor.pure (M.smul s m) n))
      rw [M.add_smul]
      exact Quot.sound (TensorRel.pure_add_left _ _ _)
    | zero => exact (Quot.sound (TensorRel.add_zero .zero)).symm
    | add x y ihx ihy =>
      let addQ : Quot (TensorRel M N) → Quot (TensorRel M N) → Quot (TensorRel M N) :=
        quotLift2 (fun u v => Quot.mk (TensorRel M N) (PreTensor.add u v))
          (fun u v₁ v₂ hv => Quot.sound (TensorRel.add_congr (TensorRel.refl u) hv))
          (fun u₁ u₂ v hu => Quot.sound (TensorRel.add_congr hu (TensorRel.refl v)))
      have hAssoc : ∀ u v w, addQ (addQ u v) w = addQ u (addQ v w) := fun u v w => by
        induction u using Quot.ind with | _ a =>
        induction v using Quot.ind with | _ b =>
        induction w using Quot.ind with | _ c => exact Quot.sound (TensorRel.add_assoc a b c)
      have hComm : ∀ u v, addQ u v = addQ v u := fun u v => by
        induction u using Quot.ind with | _ a =>
        induction v using Quot.ind with | _ b => exact Quot.sound (TensorRel.add_comm a b)
      change addQ (Quot.mk _ (preTensorSmul (S.add r s) x))
          (Quot.mk _ (preTensorSmul (S.add r s) y)) =
        addQ (addQ (Quot.mk _ (preTensorSmul r x)) (Quot.mk _ (preTensorSmul r y)))
          (addQ (Quot.mk _ (preTensorSmul s x)) (Quot.mk _ (preTensorSmul s y)))
      rw [ihx, ihy]
      rw [hAssoc, ← hAssoc (Quot.mk _ (preTensorSmul s x)),
        hComm (Quot.mk _ (preTensorSmul s x)), hAssoc, ← hAssoc]
    | neg x ihx =>
      let addQ : Quot (TensorRel M N) → Quot (TensorRel M N) → Quot (TensorRel M N) :=
        quotLift2 (fun u v => Quot.mk (TensorRel M N) (PreTensor.add u v))
          (fun u v₁ v₂ hv => Quot.sound (TensorRel.add_congr (TensorRel.refl u) hv))
          (fun u₁ u₂ v hu => Quot.sound (TensorRel.add_congr hu (TensorRel.refl v)))
      let negQ : Quot (TensorRel M N) → Quot (TensorRel M N) :=
        Quot.lift (fun u => Quot.mk (TensorRel M N) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      have hNegAdd : ∀ u v, negQ (addQ u v) = addQ (negQ u) (negQ v) := fun u v => by
        have h1 : addQ (addQ (negQ (addQ u v)) (addQ u v)) (addQ (negQ u) (negQ v)) =
            addQ (negQ u) (negQ v) := by
          have hl : addQ (negQ (addQ u v)) (addQ u v) = Quot.mk (TensorRel M N) PreTensor.zero := by
            exact Quot.inductionOn (addQ u v) (fun a => Quot.sound (TensorRel.add_left_neg a))
          rw [hl]
          exact Quot.inductionOn (addQ (negQ u) (negQ v)) (fun a => Quot.sound (TensorRel.zero_add a))
        have hAssoc : ∀ a b c, addQ (addQ a b) c = addQ a (addQ b c) := fun a b c => by
          induction a using Quot.ind with | _ x =>
          induction b using Quot.ind with | _ y =>
          induction c using Quot.ind with | _ z => exact Quot.sound (TensorRel.add_assoc x y z)
        have hComm : ∀ a b, addQ a b = addQ b a := fun a b => by
          induction a using Quot.ind with | _ x =>
          induction b using Quot.ind with | _ y => exact Quot.sound (TensorRel.add_comm x y)
        have hZeroR : ∀ a, addQ a (Quot.mk (TensorRel M N) PreTensor.zero) = a := fun a => by
          induction a using Quot.ind with | _ x => exact Quot.sound (TensorRel.add_zero x)
        have hInvR : ∀ a, addQ a (negQ a) = Quot.mk (TensorRel M N) PreTensor.zero := fun a => by
          rw [hComm]
          induction a using Quot.ind with | _ x => exact Quot.sound (TensorRel.add_left_neg x)
        rw [hAssoc] at h1
        have h2 : addQ (addQ u v) (addQ (negQ u) (negQ v)) = Quot.mk (TensorRel M N) PreTensor.zero := by
          rw [hAssoc, ← hAssoc v (negQ u) (negQ v), hComm v (negQ u), hAssoc, hInvR, hZeroR, hInvR]
        rw [h2, hZeroR] at h1
        exact h1
      change negQ (Quot.mk _ (preTensorSmul (S.add r s) x)) =
        addQ (negQ (Quot.mk _ (preTensorSmul r x))) (negQ (Quot.mk _ (preTensorSmul s x)))
      rw [ihx]; exact hNegAdd (Quot.mk _ (preTensorSmul r x)) (Quot.mk _ (preTensorSmul s x))
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    dsimp only
    induction x with
    | pure m n =>
      show Quot.mk (TensorRel M N) (PreTensor.pure (M.smul (S.mul r s) m) n) =
        Quot.mk (TensorRel M N) (PreTensor.pure (M.smul r (M.smul s m)) n)
      rw [M.mul_smul]
    | zero => rfl
    | add x y ihx ihy =>
      change quotLift2 (fun u v => Quot.mk (TensorRel M N) (.add u v))
        (fun u v₁ v₂ hv => Quot.sound (TensorRel.add_congr (TensorRel.refl u) hv))
        (fun u₁ u₂ v hu => Quot.sound (TensorRel.add_congr hu (TensorRel.refl v)))
        (Quot.mk _ _) (Quot.mk _ _) =
        quotLift2 (fun u v => Quot.mk (TensorRel M N) (.add u v))
        (fun u v₁ v₂ hv => Quot.sound (TensorRel.add_congr (TensorRel.refl u) hv))
        (fun u₁ u₂ v hu => Quot.sound (TensorRel.add_congr hu (TensorRel.refl v)))
        (Quot.mk _ _) (Quot.mk _ _)
      rw [ihx, ihy]
    | neg x ihx =>
      change Quot.lift (fun u => Quot.mk (TensorRel M N) (.neg u))
        (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) (Quot.mk _ _) =
        Quot.lift (fun u => Quot.mk (TensorRel M N) (.neg u))
        (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) (Quot.mk _ _)
      rw [ihx]
  one_smul := fun a => by
    induction a using Quot.ind with | _ x =>
    dsimp only
    induction x with
    | pure m n =>
      show Quot.mk (TensorRel M N) (PreTensor.pure (M.smul S.one m) n) = Quot.mk (TensorRel M N) (PreTensor.pure m n)
      rw [M.one_smul]
    | zero => rfl
    | add x y ihx ihy =>
      change quotLift2 (fun u v => Quot.mk (TensorRel M N) (.add u v))
        (fun u v₁ v₂ hv => Quot.sound (TensorRel.add_congr (TensorRel.refl u) hv))
        (fun u₁ u₂ v hu => Quot.sound (TensorRel.add_congr hu (TensorRel.refl v)))
        (Quot.mk _ _) (Quot.mk _ _) =
        quotLift2 (fun u v => Quot.mk (TensorRel M N) (.add u v))
        (fun u v₁ v₂ hv => Quot.sound (TensorRel.add_congr (TensorRel.refl u) hv))
        (fun u₁ u₂ v hu => Quot.sound (TensorRel.add_congr hu (TensorRel.refl v)))
        (Quot.mk _ _) (Quot.mk _ _)
      rw [ihx, ihy]
    | neg x ihx =>
      change Quot.lift (fun u => Quot.mk (TensorRel M N) (.neg u))
        (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) (Quot.mk _ _) =
        Quot.lift (fun u => Quot.mk (TensorRel M N) (.neg u))
        (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) (Quot.mk _ _)
      rw [ihx]

/-- Pure tensor element `m ⊗ n` in `M ⊗_S N`. -/
def pureTensor {S : CommRing} {M N : Mod S} (m : M.carrier) (n : N.carrier) :
    (tensorProdMod M N).carrier :=
  Quot.mk (TensorRel M N) (PreTensor.pure m n)

/-- Structural evaluation of `PreTensor` terms into a target `S`-module `P`. -/
def preTensorEval {S : CommRing} {M N P : Mod S} (f : M.carrier → N.carrier → P.carrier) :
    PreTensor M.carrier N.carrier → P.carrier
  | .pure m n => f m n
  | .zero => P.zero
  | .add x y => P.add (preTensorEval f x) (preTensorEval f y)
  | .neg x => P.neg (preTensorEval f x)

def tensorLift {S : CommRing} {M N P : Mod S}
    (f : M.carrier → N.carrier → P.carrier)
    (hAddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (hAddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hSmulL : ∀ r m n, f (M.smul r m) n = P.smul r (f m n))
    (hSmulR : ∀ r m n, f m (N.smul r n) = P.smul r (f m n)) :
    ModHom (tensorProdMod M N) P :=
  { toFun := Quot.lift (preTensorEval f) (by
      intro x y h
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | add_congr _ _ ih1 ih2 => show P.add _ _ = P.add _ _; rw [ih1, ih2]
      | neg_congr _ ih => exact congrArg P.neg ih
      | add_assoc a b c => exact P.add_assoc _ _ _
      | zero_add a => exact P.zero_add _
      | add_zero a => exact P.add_zero _
      | add_left_neg a => exact P.add_left_neg _
      | add_comm a b => exact P.add_comm _ _
      | pure_add_left m₁ m₂ n => exact hAddL m₁ m₂ n
      | pure_add_right m n₁ n₂ => exact hAddR m n₁ n₂
      | pure_smul r m n => show f (M.smul r m) n = f m (N.smul r n); rw [hSmulL, hSmulR])
    map_add := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y => rfl
    map_smul := fun r a => by
      induction a using Quot.ind with | _ x =>
      dsimp only
      induction x with
      | pure m n => exact hSmulL r m n
      | zero =>
        have h0 : P.add (P.smul r P.zero) (P.smul r P.zero) = P.smul r P.zero := by
          rw [← P.smul_add, P.add_zero]
        have h1 := congrArg (P.add (P.neg (P.smul r P.zero))) h0
        rw [← P.add_assoc, P.add_left_neg, P.zero_add] at h1
        exact h1.symm
      | add x y ihx ihy =>
        show P.add (preTensorEval f (preTensorSmul r x)) (preTensorEval f (preTensorSmul r y)) =
          P.smul r (P.add (preTensorEval f x) (preTensorEval f y))
        rw [ihx, ihy, P.smul_add]
      | neg x ihx =>
        show P.neg (preTensorEval f (preTensorSmul r x)) = P.smul r (P.neg (preTensorEval f x))
        rw [ihx]
        have h0 : P.add (P.smul r (P.neg (preTensorEval f x))) (P.smul r (preTensorEval f x)) = P.zero := by
          rw [← P.smul_add, P.add_left_neg]
          have hz : P.add (P.smul r P.zero) (P.smul r P.zero) = P.smul r P.zero := by
            rw [← P.smul_add, P.add_zero]
          have hz1 := congrArg (P.add (P.neg (P.smul r P.zero))) hz
          rw [← P.add_assoc, P.add_left_neg, P.zero_add] at hz1
          exact hz1
        have h1 := congrArg (fun z => P.add z (P.neg (P.smul r (preTensorEval f x)))) h0
        rw [P.add_assoc, P.add_comm (P.smul r (preTensorEval f x)), P.add_left_neg, P.add_zero, P.zero_add] at h1
        exact h1.symm }

/-- Functorial action `f ⊗ g : M₁ ⊗_S N₁ -> M₂ ⊗_S N₂`. -/
def tensorMap {S : CommRing} {M₁ M₂ N₁ N₂ : Mod S}
    (f : ModHom M₁ M₂) (g : ModHom N₁ N₂) :
    ModHom (tensorProdMod M₁ N₁) (tensorProdMod M₂ N₂) :=
  tensorLift (fun m n => pureTensor (f.toFun m) (g.toFun n))
    (fun m₁ m₂ n => by
      show pureTensor (f.toFun (M₁.add m₁ m₂)) (g.toFun n) =
        (tensorProdMod M₂ N₂).add (pureTensor (f.toFun m₁) (g.toFun n))
          (pureTensor (f.toFun m₂) (g.toFun n))
      rw [f.map_add]
      exact Quot.sound (TensorRel.pure_add_left _ _ _))
    (fun m n₁ n₂ => by
      show pureTensor (f.toFun m) (g.toFun (N₁.add n₁ n₂)) =
        (tensorProdMod M₂ N₂).add (pureTensor (f.toFun m) (g.toFun n₁))
          (pureTensor (f.toFun m) (g.toFun n₂))
      rw [g.map_add]
      exact Quot.sound (TensorRel.pure_add_right _ _ _))
    (fun r m n => by
      show pureTensor (f.toFun (M₁.smul r m)) (g.toFun n) =
        (tensorProdMod M₂ N₂).smul r (pureTensor (f.toFun m) (g.toFun n))
      rw [f.map_smul]; rfl)
    (fun r m n => by
      show pureTensor (f.toFun m) (g.toFun (N₁.smul r n)) =
        (tensorProdMod M₂ N₂).smul r (pureTensor (f.toFun m) (g.toFun n))
      rw [g.map_smul]
      exact (Quot.sound (TensorRel.pure_smul r (f.toFun m) (g.toFun n))).symm)

/-- Exactness of a 3-term sequence `A --f--> B --g--> C` at `B`. -/
def IsExactAt {S : CommRing} {A B C : Mod S} (f : ModHom A B) (g : ModHom B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- Flatness of an `S`-module `M`: `- ⊗_S M` preserves exactness of all 3-term exact sequences. -/
def IsFlat {S : CommRing} (M : Mod S) : Prop :=
  ∀ {A B C : Mod S} (f : ModHom A B) (g : ModHom B C),
    IsExactAt f g → IsExactAt (tensorMap f (idHom M)) (tensorMap g (idHom M))

/-- A non-negatively graded cochain complex of `S`-modules. -/
structure CochainComplex (S : CommRing) where
  obj : Nat → Mod S
  d : ∀ n : Nat, ModHom (obj n) (obj (n + 1))
  d_comp_d : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- Previous degree object (`0` in degree `0`, `K^{n}` in degree `n + 1`). -/
def prevObj {S : CommRing} (K : CochainComplex S) : Nat → Mod S
  | 0 => zeroMod S
  | n + 1 => K.obj n

/-- Incoming differential `prevObj K q -> K^q`. -/
def prevMap {S : CommRing} (K : CochainComplex S) : ∀ q : Nat, ModHom (prevObj K q) (K.obj q)
  | 0 => zeroHom (zeroMod S) (K.obj 0)
  | n + 1 => K.d n

/-- Module of `q`-cocycles `Z^q(K) = ker(d^q)`. -/
abbrev cocycleMod {S : CommRing} (K : CochainComplex S) (q : Nat) : Mod S where
  carrier := { x : (K.obj q).carrier // (K.d q).toFun x = (K.obj (q + 1)).zero }
  zero := ⟨(K.obj q).zero, by
    have h0 := (K.d q).map_add (K.obj q).zero (K.obj q).zero
    rw [(K.obj q).add_zero] at h0
    have h1 := congrArg ((K.obj (q + 1)).add ((K.obj (q + 1)).neg ((K.d q).toFun (K.obj q).zero))) h0
    rw [← (K.obj (q + 1)).add_assoc, (K.obj (q + 1)).add_left_neg, (K.obj (q + 1)).zero_add] at h1
    exact h1.symm⟩
  add := fun x y => ⟨(K.obj q).add x.val y.val, by
    rw [(K.d q).map_add, x.property, y.property, (K.obj (q + 1)).add_zero]⟩
  neg := fun x => ⟨(K.obj q).neg x.val, by
    have h0 : (K.obj (q + 1)).add ((K.d q).toFun ((K.obj q).neg x.val)) ((K.d q).toFun x.val) =
        (K.obj (q + 1)).zero := by
      rw [← (K.d q).map_add, (K.obj q).add_left_neg]
      have hz := (K.d q).map_add (K.obj q).zero (K.obj q).zero
      rw [(K.obj q).add_zero] at hz
      have hz1 := congrArg ((K.obj (q + 1)).add ((K.obj (q + 1)).neg ((K.d q).toFun (K.obj q).zero))) hz
      rw [← (K.obj (q + 1)).add_assoc, (K.obj (q + 1)).add_left_neg, (K.obj (q + 1)).zero_add] at hz1
      exact hz1.symm
    rw [x.property, (K.obj (q + 1)).add_zero] at h0
    exact h0⟩
  smul := fun r x => ⟨(K.obj q).smul r x.val, by
    rw [(K.d q).map_smul, x.property]
    have h0 : (K.obj (q + 1)).add ((K.obj (q + 1)).smul r (K.obj (q + 1)).zero)
        ((K.obj (q + 1)).smul r (K.obj (q + 1)).zero) =
        (K.obj (q + 1)).smul r (K.obj (q + 1)).zero := by
      rw [← (K.obj (q + 1)).smul_add, (K.obj (q + 1)).add_zero]
    have h1 := congrArg ((K.obj (q + 1)).add ((K.obj (q + 1)).neg
      ((K.obj (q + 1)).smul r (K.obj (q + 1)).zero))) h0
    rw [← (K.obj (q + 1)).add_assoc, (K.obj (q + 1)).add_left_neg, (K.obj (q + 1)).zero_add] at h1
    exact h1⟩
  add_assoc := fun a b c => Subtype.ext ((K.obj q).add_assoc a.val b.val c.val)
  zero_add := fun a => Subtype.ext ((K.obj q).zero_add a.val)
  add_zero := fun a => Subtype.ext ((K.obj q).add_zero a.val)
  add_left_neg := fun a => Subtype.ext ((K.obj q).add_left_neg a.val)
  add_comm := fun a b => Subtype.ext ((K.obj q).add_comm a.val b.val)
  smul_add := fun r a b => Subtype.ext ((K.obj q).smul_add r a.val b.val)
  add_smul := fun r s a => Subtype.ext ((K.obj q).add_smul r s a.val)
  mul_smul := fun r s a => Subtype.ext ((K.obj q).mul_smul r s a.val)
  one_smul := fun a => Subtype.ext ((K.obj q).one_smul a.val)

/-- Canonical inclusion `Z^q(K) -> K^q`. -/
def cocycleIncl {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (cocycleMod K q) (K.obj q) where
  toFun := Subtype.val
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Module of `q`-coboundaries `B^q(K) = im(prevMap K q)` as a submodule of `K^q`. -/
abbrev coboundaryMod {S : CommRing} (K : CochainComplex S) (q : Nat) : Mod S where
  carrier := { x : (K.obj q).carrier // ∃ y : (prevObj K q).carrier, (prevMap K q).toFun y = x }
  zero := ⟨(K.obj q).zero, ⟨(prevObj K q).zero, by
    have h0 := (prevMap K q).map_add (prevObj K q).zero (prevObj K q).zero
    rw [(prevObj K q).add_zero] at h0
    have h1 := congrArg ((K.obj q).add ((K.obj q).neg ((prevMap K q).toFun (prevObj K q).zero))) h0
    rw [← (K.obj q).add_assoc, (K.obj q).add_left_neg, (K.obj q).zero_add] at h1
    exact h1.symm⟩⟩
  add := fun x y => ⟨(K.obj q).add x.val y.val, by
    rcases x.property with ⟨ux, hux⟩
    rcases y.property with ⟨uy, huy⟩
    exact ⟨(prevObj K q).add ux uy, by rw [(prevMap K q).map_add, hux, huy]⟩⟩
  neg := fun x => ⟨(K.obj q).neg x.val, by
    rcases x.property with ⟨ux, hux⟩
    refine ⟨(prevObj K q).neg ux, ?_⟩
    have h0 : (K.obj q).add ((prevMap K q).toFun ((prevObj K q).neg ux))
        ((prevMap K q).toFun ux) = (K.obj q).zero := by
      rw [← (prevMap K q).map_add, (prevObj K q).add_left_neg]
      have hz := (prevMap K q).map_add (prevObj K q).zero (prevObj K q).zero
      rw [(prevObj K q).add_zero] at hz
      have hz1 := congrArg ((K.obj q).add ((K.obj q).neg ((prevMap K q).toFun (prevObj K q).zero))) hz
      rw [← (K.obj q).add_assoc, (K.obj q).add_left_neg, (K.obj q).zero_add] at hz1
      exact hz1.symm
    rw [hux] at h0
    have h1 := congrArg (fun z => (K.obj q).add z ((K.obj q).neg x.val)) h0
    rw [(K.obj q).add_assoc, (K.obj q).add_comm x.val, (K.obj q).add_left_neg,
      (K.obj q).add_zero, (K.obj q).zero_add] at h1
    exact h1⟩
  smul := fun r x => ⟨(K.obj q).smul r x.val, by
    rcases x.property with ⟨ux, hux⟩
    exact ⟨(prevObj K q).smul r ux, by rw [(prevMap K q).map_smul, hux]⟩⟩
  add_assoc := fun a b c => Subtype.ext ((K.obj q).add_assoc a.val b.val c.val)
  zero_add := fun a => Subtype.ext ((K.obj q).zero_add a.val)
  add_zero := fun a => Subtype.ext ((K.obj q).add_zero a.val)
  add_left_neg := fun a => Subtype.ext ((K.obj q).add_left_neg a.val)
  add_comm := fun a b => Subtype.ext ((K.obj q).add_comm a.val b.val)
  smul_add := fun r a b => Subtype.ext ((K.obj q).smul_add r a.val b.val)
  add_smul := fun r s a => Subtype.ext ((K.obj q).add_smul r s a.val)
  mul_smul := fun r s a => Subtype.ext ((K.obj q).mul_smul r s a.val)
  one_smul := fun a => Subtype.ext ((K.obj q).one_smul a.val)

/-- Canonical inclusion `B^q(K) -> K^q`. -/
def coboundaryIncl {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (coboundaryMod K q) (K.obj q) where
  toFun := Subtype.val
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Corestricted differential `K^q -> B^{q+1}(K)`. -/
def dToCoboundary {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (K.obj q) (coboundaryMod K (q + 1)) where
  toFun := fun x => ⟨(K.d q).toFun x, ⟨x, rfl⟩⟩
  map_add := fun a b => Subtype.ext ((K.d q).map_add a b)
  map_smul := fun r a => Subtype.ext ((K.d q).map_smul r a)

/-- Cohomology equivalence relation on `Z^q(K)`: `x ~ y` iff `x - y ∈ B^q(K)`. -/
def CohomRel {S : CommRing} (K : CochainComplex S) (q : Nat)
    (x y : (cocycleMod K q).carrier) : Prop :=
  ∃ u : (prevObj K q).carrier,
    (prevMap K q).toFun u = (K.obj q).add x.val ((K.obj q).neg y.val)

/-- The `q`-th cohomology module `H^q(K) = Z^q(K) / B^q(K)`. -/
abbrev cohomologyMod {S : CommRing} (K : CochainComplex S) (q : Nat) : Mod S where
  carrier := Quot (CohomRel K q)
  zero := Quot.mk _ (cocycleMod K q).zero
  add := quotLift2 (fun x y => Quot.mk _ ((cocycleMod K q).add x y))
    (fun x y₁ y₂ hy => Quot.sound (by
      rcases hy with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      change (prevMap K q).toFun u =
        (K.obj q).add ((K.obj q).add x.val y₁.val) ((K.obj q).neg ((K.obj q).add x.val y₂.val))
      have hNegAdd : ∀ a b : (K.obj q).carrier,
          (K.obj q).neg ((K.obj q).add a b) = (K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b) := by
        intro a b
        have h1 : (K.obj q).add ((K.obj q).add ((K.obj q).neg ((K.obj q).add a b)) ((K.obj q).add a b))
            ((K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b)) =
            (K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b) := by
          rw [(K.obj q).add_left_neg, (K.obj q).zero_add]
        rw [(K.obj q).add_assoc] at h1
        have h2 : (K.obj q).add ((K.obj q).add a b)
            ((K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b)) = (K.obj q).zero := by
          rw [(K.obj q).add_assoc, ← (K.obj q).add_assoc b, (K.obj q).add_comm b ((K.obj q).neg a),
            (K.obj q).add_assoc, (K.obj q).add_comm b, (K.obj q).add_left_neg, (K.obj q).add_zero,
            (K.obj q).add_comm, (K.obj q).add_left_neg]
        rw [h2, (K.obj q).add_zero] at h1
        exact h1
      rw [hu, hNegAdd, (K.obj q).add_assoc, ← (K.obj q).add_assoc y₁.val,
        (K.obj q).add_comm y₁.val ((K.obj q).neg x.val), ← (K.obj q).add_assoc,
        (K.obj q).add_comm x.val, (K.obj q).add_comm ((K.obj q).neg x.val) y₁.val,
        (K.obj q).add_assoc y₁.val, (K.obj q).add_left_neg, (K.obj q).add_zero]))
    (fun x₁ x₂ y hx => Quot.sound (by
      rcases hx with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      change (prevMap K q).toFun u =
        (K.obj q).add ((K.obj q).add x₁.val y.val) ((K.obj q).neg ((K.obj q).add x₂.val y.val))
      have hNegAdd : ∀ a b : (K.obj q).carrier,
          (K.obj q).neg ((K.obj q).add a b) = (K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b) := by
        intro a b
        have h1 : (K.obj q).add ((K.obj q).add ((K.obj q).neg ((K.obj q).add a b)) ((K.obj q).add a b))
            ((K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b)) =
            (K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b) := by
          rw [(K.obj q).add_left_neg, (K.obj q).zero_add]
        rw [(K.obj q).add_assoc] at h1
        have h2 : (K.obj q).add ((K.obj q).add a b)
            ((K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b)) = (K.obj q).zero := by
          rw [(K.obj q).add_assoc, ← (K.obj q).add_assoc b, (K.obj q).add_comm b ((K.obj q).neg a),
            (K.obj q).add_assoc, (K.obj q).add_comm b, (K.obj q).add_left_neg, (K.obj q).add_zero,
            (K.obj q).add_comm, (K.obj q).add_left_neg]
        rw [h2, (K.obj q).add_zero] at h1
        exact h1
      rw [hu, hNegAdd, (K.obj q).add_assoc, ← (K.obj q).add_assoc y.val,
        (K.obj q).add_comm y.val ((K.obj q).neg x₂.val), (K.obj q).add_assoc,
        (K.obj q).add_comm y.val, (K.obj q).add_left_neg, (K.obj q).add_zero]))
  neg := Quot.lift (fun x => Quot.mk _ ((cocycleMod K q).neg x)) (by
    intro x y h
    rcases h with ⟨u, hu⟩
    apply Quot.sound
    refine ⟨(prevObj K q).neg u, ?_⟩
    have hMapNeg : (prevMap K q).toFun ((prevObj K q).neg u) =
        (K.obj q).neg ((prevMap K q).toFun u) := by
      have h0 : (K.obj q).add ((prevMap K q).toFun ((prevObj K q).neg u))
          ((prevMap K q).toFun u) = (K.obj q).zero := by
        rw [← (prevMap K q).map_add, (prevObj K q).add_left_neg]
        have hz := (prevMap K q).map_add (prevObj K q).zero (prevObj K q).zero
        rw [(prevObj K q).add_zero] at hz
        have hz1 := congrArg ((K.obj q).add ((K.obj q).neg ((prevMap K q).toFun (prevObj K q).zero))) hz
        rw [← (K.obj q).add_assoc, (K.obj q).add_left_neg, (K.obj q).zero_add] at hz1
        exact hz1.symm
      have h1 := congrArg (fun z => (K.obj q).add z ((K.obj q).neg ((prevMap K q).toFun u))) h0
      rw [(K.obj q).add_assoc, (K.obj q).add_comm ((prevMap K q).toFun u), (K.obj q).add_left_neg,
        (K.obj q).add_zero, (K.obj q).zero_add] at h1
      exact h1
    have hNegAdd : ∀ a b : (K.obj q).carrier,
        (K.obj q).neg ((K.obj q).add a b) = (K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b) := by
      intro a b
      have h1 : (K.obj q).add ((K.obj q).add ((K.obj q).neg ((K.obj q).add a b)) ((K.obj q).add a b))
          ((K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b)) =
          (K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b) := by
        rw [(K.obj q).add_left_neg, (K.obj q).zero_add]
      rw [(K.obj q).add_assoc] at h1
      have h2 : (K.obj q).add ((K.obj q).add a b)
          ((K.obj q).add ((K.obj q).neg a) ((K.obj q).neg b)) = (K.obj q).zero := by
        rw [(K.obj q).add_assoc, ← (K.obj q).add_assoc b, (K.obj q).add_comm b ((K.obj q).neg a),
          (K.obj q).add_assoc, (K.obj q).add_comm b, (K.obj q).add_left_neg, (K.obj q).add_zero,
          (K.obj q).add_comm, (K.obj q).add_left_neg]
      rw [h2, (K.obj q).add_zero] at h1
      exact h1
    rw [hMapNeg, hu, hNegAdd])
  smul := fun r => Quot.lift (fun x => Quot.mk _ ((cocycleMod K q).smul r x)) (by
    intro x y h
    rcases h with ⟨u, hu⟩
    apply Quot.sound
    refine ⟨(prevObj K q).smul r u, ?_⟩
    have hSmulNeg : (K.obj q).smul r ((K.obj q).neg y.val) =
        (K.obj q).neg ((K.obj q).smul r y.val) := by
      have h0 : (K.obj q).add ((K.obj q).smul r ((K.obj q).neg y.val)) ((K.obj q).smul r y.val) =
          (K.obj q).zero := by
        rw [← (K.obj q).smul_add, (K.obj q).add_left_neg]
        have hz : (K.obj q).add ((K.obj q).smul r (K.obj q).zero) ((K.obj q).smul r (K.obj q).zero) =
            (K.obj q).smul r (K.obj q).zero := by
          rw [← (K.obj q).smul_add, (K.obj q).add_zero]
        have hz1 := congrArg ((K.obj q).add ((K.obj q).neg ((K.obj q).smul r (K.obj q).zero))) hz
        rw [← (K.obj q).add_assoc, (K.obj q).add_left_neg, (K.obj q).zero_add] at hz1
        exact hz1
      have h1 := congrArg (fun z => (K.obj q).add z ((K.obj q).neg ((K.obj q).smul r y.val))) h0
      rw [(K.obj q).add_assoc, (K.obj q).add_comm ((K.obj q).smul r y.val), (K.obj q).add_left_neg,
        (K.obj q).add_zero, (K.obj q).zero_add] at h1
      exact h1
    rw [(prevMap K q).map_smul, hu, (K.obj q).smul_add, hSmulNeg])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z => exact congrArg (Quot.mk _) ((cocycleMod K q).add_assoc x y z)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x => exact congrArg (Quot.mk _) ((cocycleMod K q).zero_add x)
  add_zero := fun a => by
    induction a using Quot.ind with | _ x => exact congrArg (Quot.mk _) ((cocycleMod K q).add_zero x)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x => exact congrArg (Quot.mk _) ((cocycleMod K q).add_left_neg x)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => exact congrArg (Quot.mk _) ((cocycleMod K q).add_comm x y)
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => exact congrArg (Quot.mk _) ((cocycleMod K q).smul_add r x y)
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ x => exact congrArg (Quot.mk _) ((cocycleMod K q).add_smul r s x)
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ x => exact congrArg (Quot.mk _) ((cocycleMod K q).mul_smul r s x)
  one_smul := fun a => by
    induction a using Quot.ind with | _ x => exact congrArg (Quot.mk _) ((cocycleMod K q).one_smul x)

/-- The base-changed cochain complex `K ⊗_S M`. -/
abbrev baseChangeComplex {S : CommRing} (K : CochainComplex S) (M : Mod S) : CochainComplex S where
  obj := fun n => tensorProdMod (K.obj n) M
  d := fun n => tensorMap (K.d n) (idHom M)
  d_comp_d := fun n x => by
    induction x using Quot.ind with | _ t =>
    induction t with
    | pure a m =>
      show pureTensor ((K.d (n + 1)).toFun ((K.d n).toFun a)) m = (tensorProdMod (K.obj (n + 2)) M).zero
      rw [K.d_comp_d]
      have h0 : (tensorProdMod (K.obj (n + 2)) M).add (pureTensor (K.obj (n + 2)).zero m)
          (pureTensor (K.obj (n + 2)).zero m) = pureTensor (K.obj (n + 2)).zero m := by
        have hp : pureTensor (M := K.obj (n + 2)) (N := M)
            ((K.obj (n + 2)).add (K.obj (n + 2)).zero (K.obj (n + 2)).zero) m =
            (tensorProdMod (K.obj (n + 2)) M).add
              (pureTensor (K.obj (n + 2)).zero m) (pureTensor (K.obj (n + 2)).zero m) :=
          Quot.sound (TensorRel.pure_add_left (M := K.obj (n + 2)) (N := M)
            (K.obj (n + 2)).zero (K.obj (n + 2)).zero m)
        rw [(K.obj (n + 2)).add_zero] at hp
        exact hp.symm
      have h1 := congrArg ((tensorProdMod (K.obj (n + 2)) M).add
        ((tensorProdMod (K.obj (n + 2)) M).neg (pureTensor (K.obj (n + 2)).zero m))) h0
      rw [← (tensorProdMod (K.obj (n + 2)) M).add_assoc,
        (tensorProdMod (K.obj (n + 2)) M).add_left_neg,
        (tensorProdMod (K.obj (n + 2)) M).zero_add] at h1
      exact h1
    | zero =>
      show (tensorMap (K.d (n + 1)) (idHom M)).toFun ((tensorProdMod (K.obj (n + 1)) M).zero) =
        (tensorProdMod (K.obj (n + 2)) M).zero
      have h0 := (tensorMap (K.d (n + 1)) (idHom M)).map_add
        (tensorProdMod (K.obj (n + 1)) M).zero (tensorProdMod (K.obj (n + 1)) M).zero
      rw [(tensorProdMod (K.obj (n + 1)) M).add_zero] at h0
      have h1 := congrArg ((tensorProdMod (K.obj (n + 2)) M).add
        ((tensorProdMod (K.obj (n + 2)) M).neg
          ((tensorMap (K.d (n + 1)) (idHom M)).toFun (tensorProdMod (K.obj (n + 1)) M).zero))) h0
      rw [← (tensorProdMod (K.obj (n + 2)) M).add_assoc,
        (tensorProdMod (K.obj (n + 2)) M).add_left_neg,
        (tensorProdMod (K.obj (n + 2)) M).zero_add] at h1
      exact h1.symm
    | add u v ihu ihv =>
      change (tensorMap (K.d (n + 1)) (idHom M)).toFun
        ((tensorMap (K.d n) (idHom M)).toFun
          ((tensorProdMod (K.obj n) M).add (Quot.mk _ u) (Quot.mk _ v))) =
        (tensorProdMod (K.obj (n + 2)) M).zero
      rw [(tensorMap (K.d n) (idHom M)).map_add, (tensorMap (K.d (n + 1)) (idHom M)).map_add,
        ihu, ihv, (tensorProdMod (K.obj (n + 2)) M).add_zero]
    | neg u ihu =>
      change (tensorMap (K.d (n + 1)) (idHom M)).toFun
        ((tensorMap (K.d n) (idHom M)).toFun
          ((tensorProdMod (K.obj n) M).neg (Quot.mk _ u))) =
        (tensorProdMod (K.obj (n + 2)) M).zero
      have hMapNeg : ∀ (A B : Mod S) (f : ModHom A B) (z : A.carrier),
          f.toFun (A.neg z) = B.neg (f.toFun z) := by
        intro A B f z
        have h0 : B.add (f.toFun (A.neg z)) (f.toFun z) = B.zero := by
          rw [← f.map_add, A.add_left_neg]
          have hz := f.map_add A.zero A.zero
          rw [A.add_zero] at hz
          have hz1 := congrArg (B.add (B.neg (f.toFun A.zero))) hz
          rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz1
          exact hz1.symm
        have h1 := congrArg (fun w => B.add w (B.neg (f.toFun z))) h0
        rw [B.add_assoc, B.add_comm (f.toFun z), B.add_left_neg, B.add_zero, B.zero_add] at h1
        exact h1
      rw [hMapNeg, hMapNeg, ihu]
      have hNegZero : (tensorProdMod (K.obj (n + 2)) M).neg (tensorProdMod (K.obj (n + 2)) M).zero =
          (tensorProdMod (K.obj (n + 2)) M).zero := by
        have hz := (tensorProdMod (K.obj (n + 2)) M).add_left_neg
          (tensorProdMod (K.obj (n + 2)) M).zero
        rw [(tensorProdMod (K.obj (n + 2)) M).add_zero] at hz
        exact hz
      exact hNegZero

/-- Functorial action `H^q(id_K ⊗ φ) : H^q(K ⊗_S M) -> H^q(K ⊗_S N)`. -/
def cohomologyBaseChangeFunctor {S : CommRing} (K : CochainComplex S) {M N : Mod S}
    (φ : ModHom M N) (q : Nat) :
    ModHom (cohomologyMod (baseChangeComplex K M) q) (cohomologyMod (baseChangeComplex K N) q) where
  toFun := Quot.lift (fun z => Quot.mk _ ⟨(tensorMap (idHom (K.obj q)) φ).toFun z.val, by
    have hComm : ∀ t : (tensorProdMod (K.obj q) M).carrier,
        (tensorMap (K.d q) (idHom N)).toFun ((tensorMap (idHom (K.obj q)) φ).toFun t) =
        (tensorMap (idHom (K.obj (q + 1))) φ).toFun ((tensorMap (K.d q) (idHom M)).toFun t) := by
      intro t
      induction t using Quot.ind with | _ u =>
      induction u with
      | pure a m => rfl
      | zero =>
        have hZero : ∀ (A B : Mod S) (f : ModHom A B), f.toFun A.zero = B.zero := by
          intro A B f
          have h0 := f.map_add A.zero A.zero
          rw [A.add_zero] at h0
          have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h0
          rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
          exact h1.symm
        change (tensorMap (K.d q) (idHom N)).toFun
            ((tensorMap (idHom (K.obj q)) φ).toFun (tensorProdMod (K.obj q) M).zero) =
          (tensorMap (idHom (K.obj (q + 1))) φ).toFun
            ((tensorMap (K.d q) (idHom M)).toFun (tensorProdMod (K.obj q) M).zero)
        rw [hZero, hZero, hZero, hZero]
      | add u₁ u₂ ih1 ih2 =>
        change (tensorMap (K.d q) (idHom N)).toFun
            ((tensorMap (idHom (K.obj q)) φ).toFun
              ((tensorProdMod (K.obj q) M).add (Quot.mk _ u₁) (Quot.mk _ u₂))) =
          (tensorMap (idHom (K.obj (q + 1))) φ).toFun
            ((tensorMap (K.d q) (idHom M)).toFun
              ((tensorProdMod (K.obj q) M).add (Quot.mk _ u₁) (Quot.mk _ u₂)))
        rw [(tensorMap (idHom (K.obj q)) φ).map_add, (tensorMap (K.d q) (idHom N)).map_add,
          (tensorMap (K.d q) (idHom M)).map_add, (tensorMap (idHom (K.obj (q + 1))) φ).map_add,
          ih1, ih2]
      | neg u₁ ih1 =>
        have hNeg : ∀ (A B : Mod S) (f : ModHom A B) (a : A.carrier),
            f.toFun (A.neg a) = B.neg (f.toFun a) := by
          intro A B f a
          have h0 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
            rw [← f.map_add, A.add_left_neg]
            have hz := f.map_add A.zero A.zero
            rw [A.add_zero] at hz
            have hz1 := congrArg (B.add (B.neg (f.toFun A.zero))) hz
            rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz1
            exact hz1.symm
          have h1 := congrArg (fun w => B.add w (B.neg (f.toFun a))) h0
          rw [B.add_assoc, B.add_comm (f.toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
          exact h1
        change (tensorMap (K.d q) (idHom N)).toFun
            ((tensorMap (idHom (K.obj q)) φ).toFun
              ((tensorProdMod (K.obj q) M).neg (Quot.mk _ u₁))) =
          (tensorMap (idHom (K.obj (q + 1))) φ).toFun
            ((tensorMap (K.d q) (idHom M)).toFun
              ((tensorProdMod (K.obj q) M).neg (Quot.mk _ u₁)))
        rw [hNeg, hNeg, hNeg, hNeg, ih1]
    have hZero : ∀ (A B : Mod S) (f : ModHom A B), f.toFun A.zero = B.zero := by
      intro A B f
      have h0 := f.map_add A.zero A.zero
      rw [A.add_zero] at h0
      have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h0
      rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
      exact h1.symm
    change (tensorMap (K.d q) (idHom N)).toFun ((tensorMap (idHom (K.obj q)) φ).toFun z.val) = _
    rw [hComm, z.property, hZero]⟩) (by
    intro x y h
    rcases h with ⟨u, hu⟩
    apply Quot.sound
    have hNeg : ∀ (A B : Mod S) (f : ModHom A B) (a : A.carrier),
        f.toFun (A.neg a) = B.neg (f.toFun a) := by
      intro A B f a
      have h0 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
        rw [← f.map_add, A.add_left_neg]
        have hz := f.map_add A.zero A.zero
        rw [A.add_zero] at hz
        have hz1 := congrArg (B.add (B.neg (f.toFun A.zero))) hz
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hz1
        exact hz1.symm
      have h1 := congrArg (fun w => B.add w (B.neg (f.toFun a))) h0
      rw [B.add_assoc, B.add_comm (f.toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
      exact h1
    have hZero : ∀ (A B : Mod S) (f : ModHom A B), f.toFun A.zero = B.zero := by
      intro A B f
      have h0 := f.map_add A.zero A.zero
      rw [A.add_zero] at h0
      have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h0
      rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
      exact h1.symm
    cases q with
    | zero =>
      refine ⟨(), ?_⟩
      change (tensorProdMod (K.obj 0) N).zero =
        (tensorProdMod (K.obj 0) N).add ((tensorMap (idHom (K.obj 0)) φ).toFun x.val)
          ((tensorProdMod (K.obj 0) N).neg ((tensorMap (idHom (K.obj 0)) φ).toFun y.val))
      rw [← hNeg, ← (tensorMap (idHom (K.obj 0)) φ).map_add]
      change (tensorProdMod (K.obj 0) M).zero = _ at hu
      rw [← hu, hZero]
    | succ n =>
      refine ⟨(tensorMap (idHom (K.obj n)) φ).toFun u, ?_⟩
      have hComm : ∀ t : (tensorProdMod (K.obj n) M).carrier,
          (tensorMap (K.d n) (idHom N)).toFun ((tensorMap (idHom (K.obj n)) φ).toFun t) =
          (tensorMap (idHom (K.obj (n + 1))) φ).toFun ((tensorMap (K.d n) (idHom M)).toFun t) := by
        intro t
        induction t using Quot.ind with | _ w =>
        induction w with
        | pure a m => rfl
        | zero =>
          change (tensorMap (K.d n) (idHom N)).toFun
              ((tensorMap (idHom (K.obj n)) φ).toFun (tensorProdMod (K.obj n) M).zero) =
            (tensorMap (idHom (K.obj (n + 1))) φ).toFun
              ((tensorMap (K.d n) (idHom M)).toFun (tensorProdMod (K.obj n) M).zero)
          rw [hZero, hZero, hZero, hZero]
        | add w₁ w₂ ih1 ih2 =>
          change (tensorMap (K.d n) (idHom N)).toFun
              ((tensorMap (idHom (K.obj n)) φ).toFun
                ((tensorProdMod (K.obj n) M).add (Quot.mk _ w₁) (Quot.mk _ w₂))) =
            (tensorMap (idHom (K.obj (n + 1))) φ).toFun
              ((tensorMap (K.d n) (idHom M)).toFun
                ((tensorProdMod (K.obj n) M).add (Quot.mk _ w₁) (Quot.mk _ w₂)))
          rw [(tensorMap (idHom (K.obj n)) φ).map_add, (tensorMap (K.d n) (idHom N)).map_add,
            (tensorMap (K.d n) (idHom M)).map_add, (tensorMap (idHom (K.obj (n + 1))) φ).map_add,
            ih1, ih2]
        | neg w₁ ih1 =>
          change (tensorMap (K.d n) (idHom N)).toFun
              ((tensorMap (idHom (K.obj n)) φ).toFun
                ((tensorProdMod (K.obj n) M).neg (Quot.mk _ w₁))) =
            (tensorMap (idHom (K.obj (n + 1))) φ).toFun
              ((tensorMap (K.d n) (idHom M)).toFun
                ((tensorProdMod (K.obj n) M).neg (Quot.mk _ w₁)))
          rw [hNeg, hNeg, hNeg, hNeg, ih1]
      change (tensorMap (K.d n) (idHom N)).toFun ((tensorMap (idHom (K.obj n)) φ).toFun u) = _
      rw [hComm u]
      change (tensorMap (K.d n) (idHom M)).toFun u = _ at hu
      rw [hu, (tensorMap (idHom (K.obj (n + 1))) φ).map_add, hNeg])
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
      exact congrArg (Quot.mk _) (Subtype.ext ((tensorMap (idHom (K.obj q)) φ).map_add x.val y.val))
  map_smul := fun r a => by
    induction a using Quot.ind with | _ x =>
      exact congrArg (Quot.mk _) (Subtype.ext ((tensorMap (idHom (K.obj q)) φ).map_smul r x.val))

/-- The canonical Altman-Kleiman base change homomorphism
`b^q(K, M) : H^q(K) ⊗_S M -> H^q(K ⊗_S M)` sending `[z] ⊗ m` to `[z ⊗ m]`. -/
def baseChangeMap {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat) :
    ModHom (tensorProdMod (cohomologyMod K q) M) (cohomologyMod (baseChangeComplex K M) q) :=
  let pureZero : ∀ (A B : Mod S) (b : B.carrier),
      pureTensor (M := A) (N := B) A.zero b = (tensorProdMod A B).zero := by
    intro A B b
    have h0 : (tensorProdMod A B).add (pureTensor (M := A) (N := B) A.zero b)
        (pureTensor (M := A) (N := B) A.zero b) = pureTensor (M := A) (N := B) A.zero b := by
      have hp : pureTensor (M := A) (N := B) (A.add A.zero A.zero) b =
          (tensorProdMod A B).add (pureTensor (M := A) (N := B) A.zero b)
            (pureTensor (M := A) (N := B) A.zero b) :=
        Quot.sound (TensorRel.pure_add_left (M := A) (N := B) A.zero A.zero b)
      rw [A.add_zero] at hp
      exact hp.symm
    have h1 := congrArg ((tensorProdMod A B).add
      ((tensorProdMod A B).neg (pureTensor (M := A) (N := B) A.zero b))) h0
    rw [← (tensorProdMod A B).add_assoc, (tensorProdMod A B).add_left_neg,
      (tensorProdMod A B).zero_add] at h1
    exact h1
  let mapOnCocycle (z : (cocycleMod K q).carrier) (m : M.carrier) :
      (cohomologyMod (baseChangeComplex K M) q).carrier :=
    Quot.mk _ ⟨pureTensor z.val m, by
      show pureTensor ((K.d q).toFun z.val) m = (tensorProdMod (K.obj (q + 1)) M).zero
      rw [z.property]
      exact pureZero (K.obj (q + 1)) M m⟩
  let bilFun (c : (cohomologyMod K q).carrier) (m : M.carrier) :
      (cohomologyMod (baseChangeComplex K M) q).carrier :=
    Quot.lift (fun z => mapOnCocycle z m) (by
      intro x y h
      rcases h with ⟨u, hu⟩
      apply Quot.sound
      have hPureNeg : ∀ (A B : Mod S) (a : A.carrier) (b : B.carrier),
          pureTensor (M := A) (N := B) (A.neg a) b =
            (tensorProdMod A B).neg (pureTensor (M := A) (N := B) a b) := by
        intro A B a b
        have h0 : (tensorProdMod A B).add (pureTensor (M := A) (N := B) (A.neg a) b)
            (pureTensor (M := A) (N := B) a b) = (tensorProdMod A B).zero := by
          have hp := (Quot.sound (TensorRel.pure_add_left (M := A) (N := B) (A.neg a) a b)).symm
          change (tensorProdMod A B).add (pureTensor (M := A) (N := B) (A.neg a) b)
              (pureTensor (M := A) (N := B) a b) =
            pureTensor (M := A) (N := B) (A.add (A.neg a) a) b at hp
          rw [hp, A.add_left_neg]
          exact pureZero A B b
        have h1 := congrArg (fun w => (tensorProdMod A B).add w
          ((tensorProdMod A B).neg (pureTensor (M := A) (N := B) a b))) h0
        rw [(tensorProdMod A B).add_assoc,
          (tensorProdMod A B).add_comm (pureTensor (M := A) (N := B) a b),
          (tensorProdMod A B).add_left_neg, (tensorProdMod A B).add_zero,
          (tensorProdMod A B).zero_add] at h1
        exact h1
      cases q with
      | zero =>
        refine ⟨(), ?_⟩
        change (tensorProdMod (K.obj 0) M).zero =
          (tensorProdMod (K.obj 0) M).add (pureTensor x.val m)
            ((tensorProdMod (K.obj 0) M).neg (pureTensor y.val m))
        rw [← hPureNeg]
        have hp := (Quot.sound (TensorRel.pure_add_left (M := K.obj 0) (N := M)
          x.val ((K.obj 0).neg y.val) m)).symm
        change (tensorProdMod (K.obj 0) M).add (pureTensor x.val m)
            (pureTensor ((K.obj 0).neg y.val) m) =
          pureTensor ((K.obj 0).add x.val ((K.obj 0).neg y.val)) m at hp
        rw [hp]
        change (K.obj 0).zero = _ at hu
        rw [← hu]
        exact (pureZero (K.obj 0) M m).symm
      | succ n =>
        refine ⟨pureTensor u m, ?_⟩
        change pureTensor ((K.d n).toFun u) m =
          (tensorProdMod (K.obj (n + 1)) M).add (pureTensor x.val m)
            ((tensorProdMod (K.obj (n + 1)) M).neg (pureTensor y.val m))
        change (K.d n).toFun u = _ at hu
        rw [hu, ← hPureNeg]
        exact Quot.sound (TensorRel.pure_add_left x.val ((K.obj (n + 1)).neg y.val) m)) c
  tensorLift bilFun
    (fun c₁ c₂ m => by
      induction c₁ using Quot.ind with | _ x =>
      induction c₂ using Quot.ind with | _ y =>
        exact congrArg (Quot.mk _) (Subtype.ext (Quot.sound (TensorRel.pure_add_left x.val y.val m))))
    (fun c m₁ m₂ => by
      induction c using Quot.ind with | _ x =>
        exact congrArg (Quot.mk _) (Subtype.ext (Quot.sound (TensorRel.pure_add_right x.val m₁ m₂))))
    (fun r c m => by
      induction c using Quot.ind with | _ x => rfl)
    (fun r c m => by
      induction c using Quot.ind with | _ x =>
        exact congrArg (Quot.mk _) (Subtype.ext (Quot.sound (TensorRel.pure_smul r x.val m)).symm))

/-- A split short exact sequence `0 -> A --i--> B --p--> C -> 0` of `S`-modules. -/
structure SplitSES {S : CommRing} {A B C : Mod S} (i : ModHom A B) (p : ModHom B C) where
  retract : ModHom B A
  sectionMap : ModHom C B
  retract_incl : ∀ a, retract.toFun (i.toFun a) = a
  proj_section : ∀ c, p.toFun (sectionMap.toFun c) = c
  proj_incl : ∀ a, p.toFun (i.toFun a) = C.zero
  decomp : ∀ b, B.add (i.toFun (retract.toFun b)) (sectionMap.toFun (p.toFun b)) = b

/-- A retraction `r : B -> A` of a module homomorphism `i : A -> B`. -/
structure Retraction {S : CommRing} {A B : Mod S} (i : ModHom A B) where
  retract : ModHom B A
  retract_incl : ∀ a, retract.toFun (i.toFun a) = a

/-- The commutative ring of integers `Z`. -/
def intRing : CommRing where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- `Z` as a module over itself. -/
def intMod : Mod intRing where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

/-- The residue field `Z/2Z` (encoded via `Bool`) as a `Z`-module. -/
def zMod2Mod : Mod intRing where
  carrier := Bool
  zero := false
  add := Bool.xor
  neg := fun b => b
  smul := fun (k : Int) (b : Bool) => if k % 2 == 0 then false else b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  smul_add := fun (r : Int) (a b : Bool) => by
    cases h : (r % 2 == 0) <;> cases a <;> cases b <;> rfl
  add_smul := fun (r s : Int) (a : Bool) => by
    change (if (r + s) % 2 == 0 then false else a) =
      Bool.xor (if r % 2 == 0 then false else a) (if s % 2 == 0 then false else a)
    have hmod : (r + s) % 2 = (r % 2 + s % 2) % 2 := Int.add_emod r s 2
    rcases Int.emod_two_eq r with hr | hr <;> rcases Int.emod_two_eq s with hs | hs <;>
      rw [hmod, hr, hs] <;> cases a <;> rfl
  mul_smul := fun (r s : Int) (a : Bool) => by
    change (if (r * s) % 2 == 0 then false else a) =
      (if r % 2 == 0 then false else (if s % 2 == 0 then false else a))
    have hmod : (r * s) % 2 = ((r % 2) * (s % 2)) % 2 := Int.mul_emod r s 2
    rcases Int.emod_two_eq r with hr | hr <;> rcases Int.emod_two_eq s with hs | hs <;>
      rw [hmod, hr, hs] <;> cases a <;> rfl
  one_smul := fun (a : Bool) => by
    change (if (1 : Int) % 2 == 0 then false else a) = a
    rfl

/-- The multiplication-by-2 endomorphism on `Z`. -/
def mulTwoHom : ModHom intMod intMod where
  toFun := fun (x : Int) => 2 * x
  map_add := fun (a b : Int) => Int.mul_add 2 a b
  map_smul := fun (r a : Int) => by
    show 2 * (r * a) = r * (2 * a)
    rw [← Int.mul_assoc, Int.mul_comm 2 r, Int.mul_assoc]

/-- The two-term free `Z`-complex `0 -> Z --(*2)--> Z -> 0` in degrees `0` and `1`. -/
def mulTwoComplex : CochainComplex intRing where
  obj := fun n => match n with
    | 0 => intMod
    | 1 => intMod
    | _ + 2 => zeroMod intRing
  d := fun n => match n with
    | 0 => mulTwoHom
    | 1 => zeroHom intMod (zeroMod intRing)
    | _ + 2 => zeroHom (zeroMod intRing) (zeroMod intRing)
  d_comp_d := fun n x => by
    cases n with
    | zero => rfl
    | succ m =>
      cases m <;> rfl

/--
**Main Theorem (Altman-Kleiman Base Change for Ext / Cochain Cohomology, MO 219204).**
1. *(Naturality & Flat Base Change)* The canonical base change map `b^q(K, M)` is natural in `M`,
   and whenever `M` is flat over `S`, `b^q(K, M)` is an isomorphism for every degree `q`.
2. *(Altman-Kleiman Split / Locally-Free Criterion)* Whenever `0 -> Z^q(K) -> K^q -> B^{q+1}(K) -> 0`
   is a split short exact sequence and `B^{q+1}(K) -> K^{q+1}` admits a retraction, `b^q(K, M)` is
   an isomorphism for every `S`-module `M` (including non-flat residue fields `k(s)`).
3. *(Exactness Characterization & Top-Degree Unconditional Isomorphism)* For every `K, M, q`:
   - if `Z^q(K) ⊗_S M -> K^q ⊗_S M` is injective, then `b^q(K, M)` is injective;
   - if every cocycle in `K^q ⊗_S M` lies in the image of `Z^q(K) ⊗_S M -> K^q ⊗_S M`, then
     `b^q(K, M)` is surjective;
   - if `K^{q+1}` is zero (`∀ y, y = 0`), then `b^q(K, M)` is unconditionally an isomorphism.
4. *(Concrete Non-Flat Counterexample)* For the free `Z`-complex `0 -> Z --(*2)--> Z -> 0` and
   residue field `M = Z/2Z`, the top-degree base change map `b^1(K, Z/2Z)` is an isomorphism,
   whereas `b^0(K, Z/2Z)` fails to be surjective (hence is not an isomorphism).
-/
theorem main :
    (∀ {S : CommRing} (K : CochainComplex S) {M N : Mod S} (φ : ModHom M N) (q : Nat) (x : (tensorProdMod (cohomologyMod K q) M).carrier),
      (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q)).toFun x =
      (compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ)).toFun x) ∧
    (∀ {S : CommRing} (K : CochainComplex S) (M : Mod S),
      IsFlat M → ∀ q : Nat, IsBijective (baseChangeMap K M q)) ∧
    (∀ {S : CommRing} (K : CochainComplex S) (q : Nat),
      Nonempty (SplitSES (cocycleIncl K q) (dToCoboundary K q)) →
      Nonempty (Retraction (coboundaryIncl K (q + 1))) →
      ∀ (M : Mod S), IsBijective (baseChangeMap K M q)) ∧
    (∀ {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat),
      ((∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
          (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v) →
        ∀ x y, (baseChangeMap K M q).toFun x = (baseChangeMap K M q).toFun y → x = y) ∧
      ((∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
          ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
            (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val) →
        ∀ y, ∃ x, (baseChangeMap K M q).toFun x = y) ∧
      ((∀ y : (K.obj (q + 1)).carrier, y = (K.obj (q + 1)).zero) →
        IsBijective (baseChangeMap K M q))) ∧
    (IsBijective (baseChangeMap mulTwoComplex zMod2Mod 1) ∧
      ¬ (∀ y, ∃ x, (baseChangeMap mulTwoComplex zMod2Mod 0).toFun x = y)) := by
  sorry

end OMA.S_mo_219204
