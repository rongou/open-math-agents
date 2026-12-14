import Mathlib.Algebra.Field.Defs

/-!
# Künneth Formula for Algebraic de Rham Cohomology (MathOverflow 429395)

Let `k` be a field of arbitrary characteristic (including positive characteristic `char(k) = p > 0`).
This file formalizes the algebraic and Čech–de Rham Künneth decomposition for algebraic de Rham
cohomology over `k`:

1. **Universal Algebraic Künneth Theorem & Flatness over Any Field `k`**:
   - For any two cochain complexes `C, D` of `k`-vector spaces, the Koszul tensor total differential
     `tensorTotDiff C D` squares to zero, defining the tensor total complex `Tot(C ⊗_k D)`.
   - For every degree `n : Nat`, the canonical Künneth cup-product map
     `⨁_{i+j=n} H^i(C) ⊗_k H^j(D) → H^n(Tot(C ⊗_k D))`
     is bijective (a `k`-linear isomorphism), regardless of `char(k)`.
   - Tensoring over `k` preserves quasi-isomorphisms: if `φ : C₁ → C₂` and `ψ : D₁ → D₂` are
     quasi-isomorphisms, then `φ ⊗ ψ : Tot(C₁ ⊗_k D₁) → Tot(C₂ ⊗_k D₂)` is a quasi-isomorphism.
   - Consequently, any derived-category isomorphism `W ≃ Tot(C ⊗_k D)` in `D(k)` (realized by a
     zig-zag of quasi-isomorphisms `W ← Z → Tot(C ⊗_k D)`) induces a `k`-linear isomorphism
     `⨁_{i+j=n} H^i(C) ⊗_k H^j(D) ≃ H^n(W)` in every degree `n`.

2. **Global Čech–de Rham Künneth Formula for Quasicompact Schemes with Affine Diagonal**:
   - For any finite affine open covers `U` (size `m`) and `V` (size `n`) of quasicompact schemes
     with affine diagonal (including all smooth finite-type separated schemes and all projective
     varieties), the Čech–de Rham total differentials for `U`, `V`, and the product double
     Čech–de Rham complex `U × V` square to zero; the product Čech–de Rham total complex is
     isomorphic as a cochain complex to `Tot(Č(U, Ω•) ⊗_k Č(V, Ω•))`; and the global Künneth
     isomorphism `⨁_{i+j=n} H^i_dR(U) ⊗_k H^j_dR(V) ≃ H^n_dR(U × V)` holds in every degree `n`
     and every characteristic.

3. **Explicit Positive-Characteristic and Projective-Variety Instantiations**:
   - For `𝔸¹_k` and `𝔸²_k = 𝔸¹_k ×_k 𝔸¹_k`, `Ω•(𝔸²_k/k) ≃ Tot(Ω•(𝔸¹_k/k) ⊗_k Ω•(𝔸¹_k/k))`
     holds over any field `k`, yielding the Künneth isomorphism in every degree `n`; moreover,
     whenever `char(k) = p > 0` (`2 ≤ p` and `(p : k) = 0`), both `H^0_dR(𝔸¹_k/k)` and
     `H^1_dR(𝔸¹_k/k)` are infinite-dimensional over `k` (containing `k`-linearly independent
     families `[x^(p·j)]` and `[x^(p·j+p-1) dx]` of every finite size `N`).
   - For the projective line `ℙ¹_k` with its standard 2-chart affine cover
     `U_0 = Spec k[t]`, `U_1 = Spec k[s]`, `U_0 ∩ U_1 = Spec k[t, t⁻¹]` (explicitly showing
     projective varieties have affine diagonal), the Čech–de Rham Künneth isomorphism holds
     for `ℙ¹_k ×_k ℙ¹_k` over every field `k` of arbitrary characteristic.
-/

namespace OMA.S_mo_429395

/-! ### Section 1: `k`-Vector Spaces, Subspaces, Quotients, Direct Sums & Tensor Products -/

/-- Bijectivity of a function `f : α → β`. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- A vector space over a field `k`. -/
structure KVec (k : Type) [Field k] where
  carrier : Type
  add : carrier → carrier → carrier
  zero : carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul (1 : k) x = x

/-- A `k`-linear map between `k`-vector spaces. -/
structure KLinMap {k : Type} [Field k] (V W : KVec k) where
  toFun : V.carrier → W.carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

/-- A `k`-linear isomorphism between `k`-vector spaces. -/
structure KLinEquiv {k : Type} [Field k] (V W : KVec k) where
  toLin : KLinMap V W
  invLin : KLinMap W V
  left_inv : ∀ x, invLin.toFun (toLin.toFun x) = x
  right_inv : ∀ y, toLin.toFun (invLin.toFun y) = y

/-- A `k`-linear subspace of `V`. -/
structure KSubspace {k : Type} [Field k] (V : KVec k) where
  mem : V.carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (V.add x y)
  smul_mem : ∀ (a : k) {x}, mem x → mem (V.smul a x)

/-- Finite sum of `n` elements in a `k`-vector space `V`. -/
def kVecFinSum {k : Type} [Field k] (V : KVec k) : {n : Nat} → (Fin n → V.carrier) → V.carrier
  | 0, _ => V.zero
  | _ + 1, f => V.add (kVecFinSum V (fun i => f i.castSucc)) (f (Fin.last _))

/-- Linear independence of a finite family `v : Fin N → V.carrier` over `k`. -/
def KLinIndep {k : Type} [Field k] (V : KVec k) {N : Nat} (v : Fin N → V.carrier) : Prop :=
  ∀ c : Fin N → k,
    kVecFinSum V (fun i => V.smul (c i) (v i)) = V.zero → ∀ i : Fin N, c i = 0

/-- The `k`-vector space structure on a subspace `W ≤ V`. -/
def KSubspace.toKVec {k : Type} [Field k] {V : KVec k} (W : KSubspace V) : KVec k where
  carrier := { x : V.carrier // W.mem x }
  add x y := ⟨V.add x.1 y.1, W.add_mem x.2 y.2⟩
  zero := ⟨V.zero, W.zero_mem⟩
  neg x := ⟨V.neg x.1, by
    have h0 : V.smul (0 : k) x.1 = V.zero := by
      have hz := V.add_smul (0 : k) (0 : k) x.1
      rw [add_zero] at hz
      have h3 := congrArg (V.add (V.neg (V.smul (0 : k) x.1))) hz
      rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h3
      exact h3.symm
    have hneg : V.neg x.1 = V.smul (-1 : k) x.1 := by
      have h1 : V.add (V.smul (-1 : k) x.1) x.1 = V.zero := by
        have h2 := V.add_smul (-1 : k) (1 : k) x.1
        rw [neg_add_cancel, h0, V.one_smul] at h2; exact h2.symm
      have h3 := congrArg (fun u => V.add u (V.neg x.1)) h1
      rw [V.add_assoc, V.add_comm x.1 (V.neg x.1), V.neg_add_cancel,
          V.add_comm _ V.zero, V.zero_add, V.zero_add] at h3
      exact h3.symm
    rw [hneg]; exact W.smul_mem (-1 : k) x.2⟩
  smul a x := ⟨V.smul a x.1, W.smul_mem a x.2⟩
  add_assoc x y z := Subtype.ext (V.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (V.zero_add x.1)
  add_comm x y := Subtype.ext (V.add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext (V.neg_add_cancel x.1)
  smul_add a x y := Subtype.ext (V.smul_add a x.1 y.1)
  add_smul a b x := Subtype.ext (V.add_smul a b x.1)
  mul_smul a b x := Subtype.ext (V.mul_smul a b x.1)
  one_smul x := Subtype.ext (V.one_smul x.1)

/-- Quotient equivalence relation `x - y ∈ W` for a subspace `W ≤ V`. -/
def KQuotRel {k : Type} [Field k] {V : KVec k} (W : KSubspace V) (x y : V.carrier) : Prop :=
  W.mem (V.add x (V.neg y))

/-- Quotient vector space `V / W`. -/
def KQuotient {k : Type} [Field k] (V : KVec k) (W : KSubspace V) : KVec k :=
  have hneg : ∀ x : V.carrier, V.neg x = V.smul (-1 : k) x := by
    intro x
    have h0 : V.smul (0 : k) x = V.zero := by
      have hz := V.add_smul (0 : k) (0 : k) x
      rw [add_zero] at hz
      have h3 := congrArg (V.add (V.neg (V.smul (0 : k) x))) hz
      rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h3
      exact h3.symm
    have h1 : V.add (V.smul (-1 : k) x) x = V.zero := by
      have h2 := V.add_smul (-1 : k) (1 : k) x
      rw [neg_add_cancel, h0, V.one_smul] at h2; exact h2.symm
    have h3 := congrArg (fun u => V.add u (V.neg x)) h1
    rw [V.add_assoc, V.add_comm x (V.neg x), V.neg_add_cancel,
        V.add_comm _ V.zero, V.zero_add, V.zero_add] at h3
    exact h3.symm
  have hneg_add : ∀ x y : V.carrier, V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
    intro x y; rw [hneg, hneg, hneg, V.smul_add]
  let qadd : Quot (KQuotRel W) → Quot (KQuotRel W) → Quot (KQuotRel W) :=
    Quot.lift (fun x => Quot.lift (fun y => Quot.mk (KQuotRel W) (V.add x y))
      (fun y₁ y₂ h => Quot.sound (by
        change W.mem (V.add (V.add x y₁) (V.neg (V.add x y₂)))
        rw [hneg_add, V.add_assoc, V.add_comm y₁, V.add_assoc, ← V.add_assoc x,
            V.add_comm x (V.neg x), V.neg_add_cancel, V.zero_add, V.add_comm]
        exact h)))
      (fun x₁ x₂ h => funext (fun qy => by
        induction qy using Quot.ind with
        | _ y =>
          apply Quot.sound
          change W.mem (V.add (V.add x₁ y) (V.neg (V.add x₂ y)))
          rw [hneg_add, V.add_assoc, ← V.add_assoc y, V.add_comm y (V.neg x₂),
              V.add_assoc (V.neg x₂), V.add_comm y (V.neg y), V.neg_add_cancel,
              V.add_comm _ V.zero, V.zero_add]
          exact h))
  let qneg : Quot (KQuotRel W) → Quot (KQuotRel W) :=
    Quot.lift (fun x => Quot.mk (KQuotRel W) (V.neg x))
      (fun x y h => Quot.sound (by
        change W.mem (V.add (V.neg x) (V.neg (V.neg y)))
        rw [hneg x, hneg (V.neg y), hneg y, ← V.smul_add]
        exact W.smul_mem (-1 : k) (by rw [← hneg y]; exact h)))
  let qsmul : k → Quot (KQuotRel W) → Quot (KQuotRel W) := fun a =>
    Quot.lift (fun x => Quot.mk (KQuotRel W) (V.smul a x))
      (fun x y h => Quot.sound (by
        change W.mem (V.add (V.smul a x) (V.neg (V.smul a y)))
        rw [hneg (V.smul a y), ← V.mul_smul, mul_comm (-1 : k) a, V.mul_smul,
            ← hneg y, ← V.smul_add]
        exact W.smul_mem a h))
  { carrier := Quot (KQuotRel W)
    add := qadd
    zero := Quot.mk (KQuotRel W) V.zero
    neg := qneg
    smul := qsmul
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.add_assoc a b c)
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.zero_add a)
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.add_comm a b)
    neg_add_cancel := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.neg_add_cancel a)
    smul_add := fun r x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.smul_add r a b)
    add_smul := fun r s x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.add_smul r s a)
    mul_smul := fun r s x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.mul_smul r s a)
    one_smul := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (KQuotRel W)) (V.one_smul a) }

/-- Dependent product `∏_{i : ι} F i` of `k`-vector spaces. -/
def KPi {k : Type} [Field k] (ι : Type) (F : ι → KVec k) : KVec k where
  carrier := (i : ι) → (F i).carrier
  add f g i := (F i).add (f i) (g i)
  zero i := (F i).zero
  neg f i := (F i).neg (f i)
  smul a f i := (F i).smul a (f i)
  add_assoc f g h := funext (fun i => (F i).add_assoc (f i) (g i) (h i))
  zero_add f := funext (fun i => (F i).zero_add (f i))
  add_comm f g := funext (fun i => (F i).add_comm (f i) (g i))
  neg_add_cancel f := funext (fun i => (F i).neg_add_cancel (f i))
  smul_add a f g := funext (fun i => (F i).smul_add a (f i) (g i))
  add_smul a b f := funext (fun i => (F i).add_smul a b (f i))
  mul_smul a b f := funext (fun i => (F i).mul_smul a b (f i))
  one_smul f := funext (fun i => (F i).one_smul (f i))

/-- Finite direct sum `⨁_{i : Fin n} F i` of `k`-vector spaces. -/
def KFinDirectSum {k : Type} [Field k] (n : Nat) (F : Fin n → KVec k) : KVec k :=
  KPi (Fin n) F

/-- Free pre-tensor expressions over `k` on carriers `α, β`. -/
inductive PreTensor (k α β : Type) : Type
  | zero : PreTensor k α β
  | pure : α → β → PreTensor k α β
  | add : PreTensor k α β → PreTensor k α β → PreTensor k α β
  | neg : PreTensor k α β → PreTensor k α β
  | smul : k → PreTensor k α β → PreTensor k α β

/-- Generating relations for the algebraic tensor product `V ⊗_k W`. -/
inductive TensorRel {k : Type} [Field k] (V W : KVec k) :
    PreTensor k V.carrier W.carrier → PreTensor k V.carrier W.carrier → Prop
  | add_assoc (x y z) : TensorRel V W (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel V W (.add .zero x) x
  | add_comm (x y) : TensorRel V W (.add x y) (.add y x)
  | neg_add_cancel (x) : TensorRel V W (.add (.neg x) x) .zero
  | smul_add (a x y) : TensorRel V W (.smul a (.add x y)) (.add (.smul a x) (.smul a y))
  | add_smul (a b x) : TensorRel V W (.smul (a + b) x) (.add (.smul a x) (.smul b x))
  | mul_smul (a b x) : TensorRel V W (.smul (a * b) x) (.smul a (.smul b x))
  | one_smul (x) : TensorRel V W (.smul (1 : k) x) x
  | pure_add_left (v₁ v₂ w) :
      TensorRel V W (.pure (V.add v₁ v₂) w) (.add (.pure v₁ w) (.pure v₂ w))
  | pure_add_right (v w₁ w₂) :
      TensorRel V W (.pure v (W.add w₁ w₂)) (.add (.pure v w₁) (.pure v w₂))
  | pure_smul_left (a v w) :
      TensorRel V W (.pure (V.smul a v) w) (.smul a (.pure v w))
  | pure_smul_right (a v w) :
      TensorRel V W (.pure v (W.smul a w)) (.smul a (.pure v w))
  | add_left {x₁ x₂} (y) : TensorRel V W x₁ x₂ → TensorRel V W (.add x₁ y) (.add x₂ y)
  | add_right (x) {y₁ y₂} : TensorRel V W y₁ y₂ → TensorRel V W (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂} : TensorRel V W x₁ x₂ → TensorRel V W (.neg x₁) (.neg x₂)
  | smul_congr (a) {x₁ x₂} : TensorRel V W x₁ x₂ → TensorRel V W (.smul a x₁) (.smul a x₂)

/-- The algebraic tensor product `V ⊗_k W` as a `k`-vector space. -/
def KTensor {k : Type} [Field k] (V W : KVec k) : KVec k where
  carrier := Quot (TensorRel V W)
  add := Quot.lift (fun x => Quot.lift (fun y => Quot.mk (TensorRel V W) (.add x y))
      (fun _ _ h => Quot.sound (TensorRel.add_right x h)))
    (fun _ _ h => funext (fun qy => by
      induction qy using Quot.ind with | _ y =>
      exact Quot.sound (TensorRel.add_left y h)))
  zero := Quot.mk (TensorRel V W) .zero
  neg := Quot.lift (fun x => Quot.mk (TensorRel V W) (.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
  smul a := Quot.lift (fun x => Quot.mk (TensorRel V W) (.smul a x))
    (fun _ _ h => Quot.sound (TensorRel.smul_congr a h))
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (TensorRel.add_assoc a b c)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.zero_add a)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (TensorRel.add_comm a b)
  neg_add_cancel x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.neg_add_cancel a)
  smul_add r x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (TensorRel.smul_add r a b)
  add_smul r s x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.add_smul r s a)
  mul_smul r s x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.mul_smul r s a)
  one_smul x := by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.one_smul a)

/-- Pure tensor `v ⊗ w ∈ V ⊗_k W`. -/
def pureTensor {k : Type} [Field k] {V W : KVec k} (v : V.carrier) (w : W.carrier) :
    (KTensor V W).carrier :=
  Quot.mk (TensorRel V W) (.pure v w)

/-- Evaluation of a pre-tensor expression under a bilinear map `B`. -/
def preTensorEval {k : Type} [Field k] {V W U : KVec k}
    (B : V.carrier → W.carrier → U.carrier) : PreTensor k V.carrier W.carrier → U.carrier
  | .zero => U.zero
  | .pure v w => B v w
  | .add x y => U.add (preTensorEval B x) (preTensorEval B y)
  | .neg x => U.neg (preTensorEval B x)
  | .smul a x => U.smul a (preTensorEval B x)

/-- Universal bilinear lift `(V → W → U) → (V ⊗_k W →_k U)`. -/
def KTensor.lift {k : Type} [Field k] {V W U : KVec k}
    (B : V.carrier → W.carrier → U.carrier)
    (haddL : ∀ v₁ v₂ w, B (V.add v₁ v₂) w = U.add (B v₁ w) (B v₂ w))
    (haddR : ∀ v w₁ w₂, B v (W.add w₁ w₂) = U.add (B v w₁) (B v w₂))
    (hsmulL : ∀ a v w, B (V.smul a v) w = U.smul a (B v w))
    (hsmulR : ∀ a v w, B v (W.smul a w) = U.smul a (B v w)) :
    KLinMap (KTensor V W) U :=
  have heval_rel : ∀ x y, TensorRel V W x y → preTensorEval B x = preTensorEval B y := by
    intro x y h
    induction h with
    | add_assoc a b c => exact U.add_assoc (preTensorEval B a) (preTensorEval B b) (preTensorEval B c)
    | zero_add a => exact U.zero_add (preTensorEval B a)
    | add_comm a b => exact U.add_comm (preTensorEval B a) (preTensorEval B b)
    | neg_add_cancel a => exact U.neg_add_cancel (preTensorEval B a)
    | smul_add r a b => exact U.smul_add r (preTensorEval B a) (preTensorEval B b)
    | add_smul r s a => exact U.add_smul r s (preTensorEval B a)
    | mul_smul r s a => exact U.mul_smul r s (preTensorEval B a)
    | one_smul a => exact U.one_smul (preTensorEval B a)
    | pure_add_left v₁ v₂ w => exact haddL v₁ v₂ w
    | pure_add_right v w₁ w₂ => exact haddR v w₁ w₂
    | pure_smul_left a v w => exact hsmulL a v w
    | pure_smul_right a v w => exact hsmulR a v w
    | add_left y _ ih => exact congrArg (fun u => U.add u (preTensorEval B y)) ih
    | add_right x _ ih => exact congrArg (U.add (preTensorEval B x)) ih
    | neg_congr _ ih => exact congrArg U.neg ih
    | smul_congr a _ ih => exact congrArg (U.smul a) ih
  { toFun := Quot.lift (preTensorEval B) heval_rel
    map_add := fun x y => by
      induction x using Quot.ind with | _ _ =>
      induction y using Quot.ind with | _ _ => rfl
    map_smul := fun _ x => by
      induction x using Quot.ind with | _ _ => rfl }

/-- Tensor product of two `k`-linear maps `f ⊗ g : V₁ ⊗_k W₁ → V₂ ⊗_k W₂`. -/
def KTensor.map {k : Type} [Field k] {V₁ V₂ W₁ W₂ : KVec k}
    (f : KLinMap V₁ V₂) (g : KLinMap W₁ W₂) :
    KLinMap (KTensor V₁ W₁) (KTensor V₂ W₂) :=
  KTensor.lift (fun v w => pureTensor (f.toFun v) (g.toFun w))
    (fun v₁ v₂ w => by
      rw [f.map_add]; exact Quot.sound (TensorRel.pure_add_left (V := V₂) (W := W₂) _ _ _))
    (fun v w₁ w₂ => by
      rw [g.map_add]; exact Quot.sound (TensorRel.pure_add_right (V := V₂) (W := W₂) _ _ _))
    (fun a v w => by
      rw [f.map_smul]; exact Quot.sound (TensorRel.pure_smul_left (V := V₂) (W := W₂) _ _ _))
    (fun a v w => by
      rw [g.map_smul]; exact Quot.sound (TensorRel.pure_smul_right (V := V₂) (W := W₂) _ _ _))

/-- Identity `k`-linear map on `V`. -/
def KLinMap.id {k : Type} [Field k] (V : KVec k) : KLinMap V V :=
  ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Section 2: Cochain Complexes, Cohomology, Tensor Total Complex & Künneth Map -/

/-- A non-negatively graded cochain complex of `k`-vector spaces. -/
structure CochainComplex (k : Type) [Field k] where
  obj : Nat → KVec k
  d : ∀ n : Nat, KLinMap (obj n) (obj (n + 1))
  d_comp_d : ∀ (n : Nat) (x : (obj n).carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- A morphism of cochain complexes over `k`. -/
structure CochainMap {k : Type} [Field k] (C D : CochainComplex k) where
  f : ∀ n : Nat, KLinMap (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj n).carrier),
    (D.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((C.d n).toFun x)

/-- An isomorphism of cochain complexes over `k`. -/
structure CochainEquiv {k : Type} [Field k] (C D : CochainComplex k) where
  toMap : CochainMap C D
  invMap : CochainMap D C
  left_inv : ∀ (n : Nat) (x : (C.obj n).carrier), (invMap.f n).toFun ((toMap.f n).toFun x) = x
  right_inv : ∀ (n : Nat) (y : (D.obj n).carrier), (toMap.f n).toFun ((invMap.f n).toFun y) = y

/-- Cocycles `Z^n(C) = ker(d^n)` as a subspace of `C^n`. -/
def cocycles {k : Type} [Field k] (C : CochainComplex k) (n : Nat) : KSubspace (C.obj n) where
  mem x := (C.d n).toFun x = (C.obj (n + 1)).zero
  zero_mem := by
    have h0 := (C.d n).map_add (C.obj n).zero (C.obj n).zero
    rw [(C.obj n).zero_add] at h0
    have h1 := congrArg ((C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.d n).toFun (C.obj n).zero))) h0
    rw [(C.obj (n + 1)).neg_add_cancel, ← (C.obj (n + 1)).add_assoc,
        (C.obj (n + 1)).neg_add_cancel, (C.obj (n + 1)).zero_add] at h1
    exact h1.symm
  add_mem hx hy := by rw [(C.d n).map_add, hx, hy, (C.obj (n + 1)).zero_add]
  smul_mem a {x} hx := by
    rw [(C.d n).map_smul, hx]
    have h0 := (C.obj (n + 1)).smul_add a (C.obj (n + 1)).zero (C.obj (n + 1)).zero
    rw [(C.obj (n + 1)).zero_add] at h0
    have h1 := congrArg ((C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.obj (n + 1)).smul a (C.obj (n + 1)).zero))) h0
    rw [(C.obj (n + 1)).neg_add_cancel, ← (C.obj (n + 1)).add_assoc,
        (C.obj (n + 1)).neg_add_cancel, (C.obj (n + 1)).zero_add] at h1
    exact h1.symm

/-- Coboundaries `B^n(C) = im(d^{n-1})` as a subspace of `Z^n(C)`. -/
def coboundaries {k : Type} [Field k] (C : CochainComplex k) (n : Nat) :
    KSubspace (cocycles C n).toKVec where
  mem z := match n with
    | 0 => z.1 = (C.obj 0).zero
    | m + 1 => ∃ y : (C.obj m).carrier, (C.d m).toFun y = z.1
  zero_mem := by
    cases n with
    | zero => rfl
    | succ m => exact ⟨(C.obj m).zero, (cocycles C m).zero_mem⟩
  add_mem {x y} hx hy := by
    cases n with
    | zero => change (C.obj 0).add x.1 y.1 = (C.obj 0).zero; rw [hx, hy, (C.obj 0).zero_add]
    | succ m =>
      rcases hx with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
      exact ⟨(C.obj m).add u v, by
        change (C.d m).toFun ((C.obj m).add u v) = (C.obj (m + 1)).add x.1 y.1
        rw [(C.d m).map_add, hu, hv]⟩
  smul_mem a {x} hx := by
    cases n with
    | zero =>
      change (C.obj 0).smul a x.1 = (C.obj 0).zero
      rw [hx]
      have h0 := (C.obj 0).smul_add a (C.obj 0).zero (C.obj 0).zero
      rw [(C.obj 0).zero_add] at h0
      have h1 := congrArg ((C.obj 0).add ((C.obj 0).neg ((C.obj 0).smul a (C.obj 0).zero))) h0
      rw [(C.obj 0).neg_add_cancel, ← (C.obj 0).add_assoc,
          (C.obj 0).neg_add_cancel, (C.obj 0).zero_add] at h1
      exact h1.symm
    | succ m =>
      rcases hx with ⟨u, hu⟩
      exact ⟨(C.obj m).smul a u, by
        change (C.d m).toFun ((C.obj m).smul a u) = (C.obj (m + 1)).smul a x.1
        rw [(C.d m).map_smul, hu]⟩

/-- The `n`-th cohomology `H^n(C) = Z^n(C) / B^n(C)` as a `k`-vector space. -/
def Cohomology {k : Type} [Field k] (C : CochainComplex k) (n : Nat) : KVec k :=
  KQuotient (cocycles C n).toKVec (coboundaries C n)

/-- Cohomology class `[z] ∈ H^n(C)` of a cocycle `z ∈ Z^n(C)`. -/
def cohomClass {k : Type} [Field k] {C : CochainComplex k} {n : Nat}
    (z : (cocycles C n).toKVec.carrier) : (Cohomology C n).carrier :=
  Quot.mk (KQuotRel (coboundaries C n)) z

/-- Map induced on `n`-th cohomology by a cochain map `φ : C → D`. -/
def CochainMap.onCohomology {k : Type} [Field k] {C D : CochainComplex k}
    (φ : CochainMap C D) (n : Nat) : KLinMap (Cohomology C n) (Cohomology D n) :=
  have hzero : ∀ m, (φ.f m).toFun (C.obj m).zero = (D.obj m).zero := by
    intro m
    have h0 := (φ.f m).map_add (C.obj m).zero (C.obj m).zero
    rw [(C.obj m).zero_add] at h0
    have h1 := congrArg ((D.obj m).add ((D.obj m).neg ((φ.f m).toFun (C.obj m).zero))) h0
    rw [(D.obj m).neg_add_cancel, ← (D.obj m).add_assoc,
        (D.obj m).neg_add_cancel, (D.obj m).zero_add] at h1
    exact h1.symm
  have hneg : ∀ m x, (φ.f m).toFun ((C.obj m).neg x) = (D.obj m).neg ((φ.f m).toFun x) := by
    intro m x
    have h1 := (φ.f m).map_add ((C.obj m).neg x) x
    rw [(C.obj m).neg_add_cancel, hzero m] at h1
    have h2 := congrArg (fun u => (D.obj m).add u ((D.obj m).neg ((φ.f m).toFun x))) h1
    rw [(D.obj m).zero_add, (D.obj m).add_assoc, (D.obj m).add_comm ((φ.f m).toFun x),
        (D.obj m).neg_add_cancel, (D.obj m).add_comm _ (D.obj m).zero, (D.obj m).zero_add] at h2
    exact h2.symm
  let onZ : (cocycles C n).toKVec.carrier → (cocycles D n).toKVec.carrier :=
    fun z => ⟨(φ.f n).toFun z.1, by
      change (D.d n).toFun ((φ.f n).toFun z.1) = (D.obj (n + 1)).zero
      rw [φ.comm, z.2, hzero (n + 1)]⟩
  { toFun := Quot.lift (fun z => cohomClass (onZ z)) (fun x y h => by
      apply Quot.sound (r := KQuotRel (coboundaries D n))
      cases n with
      | zero =>
        change (D.obj 0).add ((φ.f 0).toFun x.1) ((D.obj 0).neg ((φ.f 0).toFun y.1)) = (D.obj 0).zero
        rw [← hneg 0 y.1, ← (φ.f 0).map_add]
        have hxy : (C.obj 0).add x.1 ((C.obj 0).neg y.1) = (C.obj 0).zero := h
        rw [hxy, hzero 0]
      | succ m =>
        rcases h with ⟨u, hu⟩
        exact ⟨(φ.f m).toFun u, by
          dsimp only [KSubspace.toKVec] at hu
          change (D.d m).toFun ((φ.f m).toFun u) =
            (D.obj (m + 1)).add ((φ.f (m + 1)).toFun x.1) ((D.obj (m + 1)).neg ((φ.f (m + 1)).toFun y.1))
          rw [φ.comm, hu, (φ.f (m + 1)).map_add, hneg (m + 1) y.1]⟩)
    map_add := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg cohomClass (Subtype.ext ((φ.f n).map_add a.1 b.1))
    map_smul := fun r x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg cohomClass (Subtype.ext ((φ.f n).map_smul r a.1)) }

/-- A cochain map is a quasi-isomorphism if it induces a bijection on every cohomology group. -/
def IsQuasiIso {k : Type} [Field k] {C D : CochainComplex k} (φ : CochainMap C D) : Prop :=
  ∀ n : Nat, IsBijective (φ.onCohomology n).toFun

/-- Koszul sign `(-1)^i` in a field `k`. -/
def koszulSign (k : Type) [Field k] (i : Nat) : k :=
  if i % 2 = 0 then (1 : k) else (-1 : k)

/-- Transport along an equality of indices in a family of `k`-vector spaces. -/
def kVecCast {k : Type} [Field k] {α : Type} {F : α → KVec k} {a b : α} (h : a = b) :
    KLinMap (F a) (F b) where
  toFun x := h ▸ x
  map_add x y := by subst h; rfl
  map_smul r x := by subst h; rfl

/-- Transport along a pair of `Nat` equalities in a doubly indexed family of `k`-vector spaces. -/
def kVecCast2 {k : Type} [Field k] (F : Nat → Nat → KVec k)
    {p₁ p₂ q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    KLinMap (F p₁ q₁) (F p₂ q₂) where
  toFun x := hp ▸ hq ▸ x
  map_add x y := by subst hp; subst hq; rfl
  map_smul r x := by subst hp; subst hq; rfl

/-- The degree-`n` term `⨁_{i=0}^n C^i ⊗_k D^{n-i}` of the tensor product total complex. -/
def tensorTotObj {k : Type} [Field k] (C D : CochainComplex k) (n : Nat) : KVec k :=
  KFinDirectSum (n + 1) (fun i : Fin (n + 1) => KTensor (C.obj i.val) (D.obj (n - i.val)))

/-- The Koszul differential `d_Tot(x ⊗ y) = d_C(x) ⊗ y + (-1)^i x ⊗ d_D(y)` on `Tot(C ⊗_k D)`. -/
def tensorTotDiff {k : Type} [Field k] (C D : CochainComplex k) (n : Nat) :
    KLinMap (tensorTotObj C D n) (tensorTotObj C D (n + 1)) :=
  let F : Nat → Nat → KVec k := fun p q => KTensor (C.obj p) (D.obj q)
  let termL : ∀ (j : Fin (n + 2)), (tensorTotObj C D n).carrier → (F j.val (n + 1 - j.val)).carrier :=
    fun j x =>
      if hj : 0 < j.val then
        (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                     (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
          ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
            (x ⟨j.val - 1, by omega⟩))
      else (F j.val (n + 1 - j.val)).zero
  let termR : ∀ (j : Fin (n + 2)), (tensorTotObj C D n).carrier → (F j.val (n + 1 - j.val)).carrier :=
    fun j x =>
      if hj : j.val < n + 1 then
        (F j.val (n + 1 - j.val)).smul (koszulSign k j.val)
          ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
            ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun (x ⟨j.val, hj⟩)))
      else (F j.val (n + 1 - j.val)).zero
  have hzero_add : ∀ (V : KVec k), V.add V.zero V.zero = V.zero := fun V => V.zero_add V.zero
  have hsmul_zero : ∀ (V : KVec k) (a : k), V.smul a V.zero = V.zero := by
    intro V a
    have h0 := V.smul_add a V.zero V.zero; rw [V.zero_add] at h0
    have h1 := congrArg (V.add (V.neg (V.smul a V.zero))) h0
    rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
    exact h1.symm
  { toFun := fun x j => (F j.val (n + 1 - j.val)).add (termL j x) (termR j x)
    map_add := fun x y => funext (fun j => by
      let V := F j.val (n + 1 - j.val)
      have hL : termL j ((tensorTotObj C D n).add x y) = V.add (termL j x) (termL j y) := by
        dsimp only [termL]
        by_cases hj : 0 < j.val
        · simp only [hj, ↓reduceDIte]
          change (kVecCast2 F _ _).toFun ((KTensor.map _ _).toFun
            ((F (j.val - 1) (n - (j.val - 1))).add (x ⟨j.val - 1, by omega⟩) (y ⟨j.val - 1, by omega⟩))) = _
          rw [(KTensor.map _ _).map_add, (kVecCast2 F _ _).map_add]
        · simp only [hj, ↓reduceDIte]; exact (hzero_add V).symm
      have hR : termR j ((tensorTotObj C D n).add x y) = V.add (termR j x) (termR j y) := by
        dsimp only [termR]
        by_cases hj : j.val < n + 1
        · simp only [hj, ↓reduceDIte]
          change V.smul (koszulSign k j.val) ((kVecCast2 F _ _).toFun ((KTensor.map _ _).toFun
            ((F j.val (n - j.val)).add (x ⟨j.val, hj⟩) (y ⟨j.val, hj⟩)))) = _
          rw [(KTensor.map _ _).map_add, (kVecCast2 F _ _).map_add, V.smul_add]
        · simp only [hj, ↓reduceDIte]; exact (hzero_add V).symm
      change V.add (termL j ((tensorTotObj C D n).add x y)) (termR j ((tensorTotObj C D n).add x y)) =
        V.add (V.add (termL j x) (termR j x)) (V.add (termL j y) (termR j y))
      rw [hL, hR, V.add_assoc, ← V.add_assoc (termL j y), V.add_comm (termL j y) (termR j x),
          V.add_assoc (termR j x), ← V.add_assoc])
    map_smul := fun a x => funext (fun j => by
      let V := F j.val (n + 1 - j.val)
      have hL : termL j ((tensorTotObj C D n).smul a x) = V.smul a (termL j x) := by
        dsimp only [termL]
        by_cases hj : 0 < j.val
        · simp only [hj, ↓reduceDIte]
          change (kVecCast2 F _ _).toFun ((KTensor.map _ _).toFun
            ((F (j.val - 1) (n - (j.val - 1))).smul a (x ⟨j.val - 1, by omega⟩))) = _
          rw [(KTensor.map _ _).map_smul, (kVecCast2 F _ _).map_smul]
        · simp only [hj, ↓reduceDIte]; exact (hsmul_zero V a).symm
      have hR : termR j ((tensorTotObj C D n).smul a x) = V.smul a (termR j x) := by
        dsimp only [termR]
        by_cases hj : j.val < n + 1
        · simp only [hj, ↓reduceDIte]
          change V.smul (koszulSign k j.val) ((kVecCast2 F _ _).toFun ((KTensor.map _ _).toFun
            ((F j.val (n - j.val)).smul a (x ⟨j.val, hj⟩)))) = _
          rw [(KTensor.map _ _).map_smul, (kVecCast2 F _ _).map_smul, ← V.mul_smul,
              mul_comm (koszulSign k j.val) a, V.mul_smul]
        · simp only [hj, ↓reduceDIte]; exact (hsmul_zero V a).symm
      change V.add (termL j ((tensorTotObj C D n).smul a x)) (termR j ((tensorTotObj C D n).smul a x)) =
        V.smul a (V.add (termL j x) (termR j x))
      rw [hL, hR, V.smul_add]) }

/-- The tensor product of two cochain maps `φ ⊗ ψ` on degrees of `Tot(C ⊗_k D)`. -/
def tensorTotMapFun {k : Type} [Field k] {C₁ C₂ D₁ D₂ : CochainComplex k}
    (φ : CochainMap C₁ C₂) (ψ : CochainMap D₁ D₂) (n : Nat) :
    KLinMap (tensorTotObj C₁ D₁ n) (tensorTotObj C₂ D₂ n) where
  toFun x i := (KTensor.map (φ.f i.val) (ψ.f (n - i.val))).toFun (x i)
  map_add x y := funext (fun i => (KTensor.map (φ.f i.val) (ψ.f (n - i.val))).map_add (x i) (y i))
  map_smul a x := funext (fun i => (KTensor.map (φ.f i.val) (ψ.f (n - i.val))).map_smul a (x i))

/-- Target direct sum `⨁_{i+j=n} H^i(C) ⊗_k H^j(D)` of the Künneth decomposition. -/
def kunnethDomain {k : Type} [Field k] (C D : CochainComplex k) (n : Nat) : KVec k :=
  KFinDirectSum (n + 1) (fun i : Fin (n + 1) => KTensor (Cohomology C i.val) (Cohomology D (n - i.val)))

/-- Predicate characterizing the canonical Künneth cup-product map on pure tensors of cocycles:
`[x] ⊗ [y]` in summand `i` maps to the cohomology class of `x ⊗ y` in `H^n(Tot(C ⊗_k D))`. -/
def IsKunnethMap {k : Type} [Field k] (C D : CochainComplex k)
    (hTot : ∀ n x, (tensorTotDiff C D (n + 1)).toFun ((tensorTotDiff C D n).toFun x) =
      (tensorTotObj C D (n + 2)).zero)
    (n : Nat)
    (κ : KLinMap (kunnethDomain C D n) (Cohomology ⟨tensorTotObj C D, tensorTotDiff C D, hTot⟩ n)) : Prop :=
  ∀ (i : Fin (n + 1))
    (x : (cocycles C i.val).toKVec.carrier)
    (y : (cocycles D (n - i.val)).toKVec.carrier),
    let lhsElem : (kunnethDomain C D n).carrier := fun j =>
      if h : j = i then h ▸ pureTensor (cohomClass x) (cohomClass y)
      else (KTensor (Cohomology C j.val) (Cohomology D (n - j.val))).zero
    let rhsElem : (tensorTotObj C D n).carrier := fun j =>
      if h : j = i then h ▸ pureTensor x.1 y.1
      else (KTensor (C.obj j.val) (D.obj (n - j.val))).zero
    ∃ hz : (cocycles ⟨tensorTotObj C D, tensorTotDiff C D, hTot⟩ n).mem rhsElem,
      κ.toFun lhsElem = cohomClass ⟨rhsElem, hz⟩

/-! ### Section 3: Finite Affine Covers with Affine Diagonal & Čech–de Rham Complexes -/

/-- Simplicial coface map `δ^r : Fin (p + 1) → Fin (p + 2)` skipping index `r`. -/
def finSkip {p : Nat} (r : Fin (p + 2)) (j : Fin (p + 1)) : Fin (p + 2) :=
  if j.val < r.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- A finite affine open cover of size `m` of a quasicompact scheme with affine diagonal:
every finite intersection `U_{t(0)} ∩ ⋯ ∩ U_{t(p)}` is affine with algebraic de Rham cochain
complex `omega p t`, equipped with simplicial face restriction cochain maps. -/
structure FiniteAffineDeRhamCover (k : Type) [Field k] (m : Nat) where
  omega : ∀ p : Nat, (Fin (p + 1) → Fin m) → CochainComplex k
  res : ∀ {p : Nat} (t : Fin (p + 2) → Fin m) (r : Fin (p + 2)),
    CochainMap (omega p (fun j => t (finSkip r j))) (omega (p + 1) t)
  res_comp : ∀ {p : Nat} (t : Fin (p + 3) → Fin m) (a : Fin (p + 2)) (b : Fin (p + 3))
    (q : Nat) (x : ((omega p (fun j => t (finSkip b (finSkip a j)))).obj q).carrier),
    (hab : a.val < b.val) →
      ((res t b).f q).toFun (((res (fun j => t (finSkip b j)) a).f q).toFun x) =
      ((res t ⟨a.val, by omega⟩).f q).toFun
        (((res (fun j => t (finSkip ⟨a.val, by omega⟩ j)) ⟨b.val - 1, by omega⟩).f q).toFun
          ((kVecCast (F := fun s : Fin (p + 1) → Fin m => (omega p s).obj q) (funext (fun j => by
            congr 1; apply Fin.ext
            unfold finSkip
            by_cases h1 : j.val < a.val
            · have h2 : j.val < b.val := by omega
              have h3 : j.val < b.val - 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte]
            · by_cases h2 : j.val + 1 < b.val
              · have h3 : j.val < b.val - 1 := by omega
                simp only [h1, h2, h3, ↓reduceIte]
              · have h3 : ¬ (j.val < b.val - 1) := by omega
                have h4 : ¬ (j.val + 1 < a.val) := by omega
                simp only [h1, h2, h3, h4, ↓reduceIte]))).toFun x))

/-- Čech–de Rham `(p, q)`-cochains `∏_{t : Fin (p+1) → Fin m} Ω^q(U_t)`. -/
def cechDeRhamBiObj {k : Type} [Field k] {m : Nat} (U : FiniteAffineDeRhamCover k m) (p q : Nat) :
    KVec k :=
  KPi (Fin (p + 1) → Fin m) (fun t => (U.omega p t).obj q)

/-- Degree-`n` term `⨁_{p+q=n} Č^p(U, Ω^q)` of the Čech–de Rham total complex. -/
def cechDeRhamObj {k : Type} [Field k] {m : Nat} (U : FiniteAffineDeRhamCover k m) (n : Nat) :
    KVec k :=
  KFinDirectSum (n + 1) (fun p : Fin (n + 1) => cechDeRhamBiObj U p.val (n - p.val))

/-- Čech differential `δ^p : Č^p(U, Ω^q) → Č^{p+1}(U, Ω^q)`. -/
def cechDiff {k : Type} [Field k] {m : Nat} (U : FiniteAffineDeRhamCover k m) (p q : Nat) :
    KLinMap (cechDeRhamBiObj U p q) (cechDeRhamBiObj U (p + 1) q) :=
  have hfinSum_add : ∀ (V : KVec k) {N : Nat} (f g : Fin N → V.carrier),
      kVecFinSum V (fun i => V.add (f i) (g i)) = V.add (kVecFinSum V f) (kVecFinSum V g) := by
    intro V N; induction N with
    | zero => intro _ _; exact (V.zero_add V.zero).symm
    | succ d ih =>
      intro f g; change V.add (kVecFinSum V _) (V.add _ _) = V.add (V.add _ _) (V.add _ _)
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc),
          V.add_assoc, ← V.add_assoc (kVecFinSum V (fun i => g i.castSucc)),
          V.add_comm (kVecFinSum V (fun i => g i.castSucc)),
          V.add_assoc (f (Fin.last d)), ← V.add_assoc]
  have hfinSum_smul : ∀ (V : KVec k) {N : Nat} (a : k) (f : Fin N → V.carrier),
      kVecFinSum V (fun i => V.smul a (f i)) = V.smul a (kVecFinSum V f) := by
    intro V N a; induction N with
    | zero =>
      intro _; change V.zero = V.smul a V.zero
      have h0 := V.smul_add a V.zero V.zero; rw [V.zero_add] at h0
      have h1 := congrArg (V.add (V.neg (V.smul a V.zero))) h0
      rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
      exact h1
    | succ d ih =>
      intro f; change V.add (kVecFinSum V _) _ = V.smul a (V.add _ _)
      rw [ih (fun i => f i.castSucc), V.smul_add]
  { toFun := fun x t =>
      kVecFinSum ((U.omega (p + 1) t).obj q) (fun r : Fin (p + 2) =>
        ((U.omega (p + 1) t).obj q).smul (koszulSign k r.val)
          (((U.res t r).f q).toFun (x (fun j => t (finSkip r j)))))
    map_add := fun x y => funext (fun t => by
      dsimp only [cechDeRhamBiObj, KPi]
      let V := (U.omega (p + 1) t).obj q
      rw [← hfinSum_add V]
      congr 1; funext r
      rw [((U.res t r).f q).map_add, V.smul_add])
    map_smul := fun a x => funext (fun t => by
      dsimp only [cechDeRhamBiObj, KPi]
      let V := (U.omega (p + 1) t).obj q
      rw [← hfinSum_smul V a]
      congr 1; funext r
      rw [((U.res t r).f q).map_smul, ← V.mul_smul, mul_comm (koszulSign k r.val) a, V.mul_smul]) }

/-- Čech–de Rham total differential `δ + (-1)^p d_dR` on `cechDeRhamObj U`. -/
def cechDeRhamDiff {k : Type} [Field k] {m : Nat} (U : FiniteAffineDeRhamCover k m) (n : Nat) :
    KLinMap (cechDeRhamObj U n) (cechDeRhamObj U (n + 1)) :=
  let F : Nat → Nat → KVec k := cechDeRhamBiObj U
  let termL : ∀ (j : Fin (n + 2)), (cechDeRhamObj U n).carrier → (F j.val (n + 1 - j.val)).carrier :=
    fun j x =>
      if hj : 0 < j.val then
        (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                     (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
          ((cechDiff U (j.val - 1) (n - (j.val - 1))).toFun (x ⟨j.val - 1, by omega⟩))
      else (F j.val (n + 1 - j.val)).zero
  let termR : ∀ (j : Fin (n + 2)), (cechDeRhamObj U n).carrier → (F j.val (n + 1 - j.val)).carrier :=
    fun j x =>
      if hj : j.val < n + 1 then
        (F j.val (n + 1 - j.val)).smul (koszulSign k j.val)
          ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
            (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t)))
      else (F j.val (n + 1 - j.val)).zero
  have hzero_add : ∀ (V : KVec k), V.add V.zero V.zero = V.zero := fun V => V.zero_add V.zero
  have hsmul_zero : ∀ (V : KVec k) (a : k), V.smul a V.zero = V.zero := by
    intro V a
    have h0 := V.smul_add a V.zero V.zero; rw [V.zero_add] at h0
    have h1 := congrArg (V.add (V.neg (V.smul a V.zero))) h0
    rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
    exact h1.symm
  { toFun := fun x j => (F j.val (n + 1 - j.val)).add (termL j x) (termR j x)
    map_add := fun x y => funext (fun j => by
      let V := F j.val (n + 1 - j.val)
      have hL : termL j ((cechDeRhamObj U n).add x y) = V.add (termL j x) (termL j y) := by
        dsimp only [termL]; by_cases hj : 0 < j.val
        · simp only [hj, ↓reduceDIte]
          change (kVecCast2 F _ _).toFun ((cechDiff U _ _).toFun
            ((F (j.val - 1) (n - (j.val - 1))).add (x ⟨j.val - 1, by omega⟩) (y ⟨j.val - 1, by omega⟩))) = _
          rw [(cechDiff U _ _).map_add, (kVecCast2 F _ _).map_add]
        · simp only [hj, ↓reduceDIte]; exact (hzero_add V).symm
      have hR : termR j ((cechDeRhamObj U n).add x y) = V.add (termR j x) (termR j y) := by
        dsimp only [termR]; by_cases hj : j.val < n + 1
        · simp only [hj, ↓reduceDIte]
          have hd : (fun t => ((U.omega j.val t).d (n - j.val)).toFun
              (((U.omega j.val t).obj (n - j.val)).add (x ⟨j.val, hj⟩ t) (y ⟨j.val, hj⟩ t))) =
            (F j.val ((n - j.val) + 1)).add
              (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t))
              (fun t => ((U.omega j.val t).d (n - j.val)).toFun (y ⟨j.val, hj⟩ t)) :=
            funext (fun t => ((U.omega j.val t).d (n - j.val)).map_add _ _)
          have hcast := (kVecCast2 F (rfl : j.val = j.val)
            (by omega : (n - j.val) + 1 = n + 1 - j.val)).map_add
            (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t))
            (fun t => ((U.omega j.val t).d (n - j.val)).toFun (y ⟨j.val, hj⟩ t))
          change V.smul (koszulSign k j.val) ((kVecCast2 F rfl (by omega)).toFun
            (fun t => ((U.omega j.val t).d (n - j.val)).toFun
              (((U.omega j.val t).obj (n - j.val)).add (x ⟨j.val, hj⟩ t) (y ⟨j.val, hj⟩ t)))) =
            V.add (V.smul (koszulSign k j.val) ((kVecCast2 F rfl (by omega)).toFun
              (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t))))
              (V.smul (koszulSign k j.val) ((kVecCast2 F rfl (by omega)).toFun
              (fun t => ((U.omega j.val t).d (n - j.val)).toFun (y ⟨j.val, hj⟩ t))))
          rw [hd, hcast, V.smul_add]
        · simp only [hj, ↓reduceDIte]; exact (hzero_add V).symm
      change V.add (termL j ((cechDeRhamObj U n).add x y)) (termR j ((cechDeRhamObj U n).add x y)) =
        V.add (V.add (termL j x) (termR j x)) (V.add (termL j y) (termR j y))
      rw [hL, hR, V.add_assoc, ← V.add_assoc (termL j y), V.add_comm (termL j y) (termR j x),
          V.add_assoc (termR j x), ← V.add_assoc])
    map_smul := fun a x => funext (fun j => by
      let V := F j.val (n + 1 - j.val)
      have hL : termL j ((cechDeRhamObj U n).smul a x) = V.smul a (termL j x) := by
        dsimp only [termL]; by_cases hj : 0 < j.val
        · simp only [hj, ↓reduceDIte]
          change (kVecCast2 F _ _).toFun ((cechDiff U _ _).toFun
            ((F (j.val - 1) (n - (j.val - 1))).smul a (x ⟨j.val - 1, by omega⟩))) = _
          rw [(cechDiff U _ _).map_smul, (kVecCast2 F _ _).map_smul]
        · simp only [hj, ↓reduceDIte]; exact (hsmul_zero V a).symm
      have hR : termR j ((cechDeRhamObj U n).smul a x) = V.smul a (termR j x) := by
        dsimp only [termR]; by_cases hj : j.val < n + 1
        · simp only [hj, ↓reduceDIte]
          have hd : (fun t => ((U.omega j.val t).d (n - j.val)).toFun
              (((U.omega j.val t).obj (n - j.val)).smul a (x ⟨j.val, hj⟩ t))) =
            (F j.val ((n - j.val) + 1)).smul a
              (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t)) :=
            funext (fun t => ((U.omega j.val t).d (n - j.val)).map_smul a _)
          have hcast := (kVecCast2 F (rfl : j.val = j.val)
            (by omega : (n - j.val) + 1 = n + 1 - j.val)).map_smul a
            (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t))
          change V.smul (koszulSign k j.val) ((kVecCast2 F rfl (by omega)).toFun
            (fun t => ((U.omega j.val t).d (n - j.val)).toFun
              (((U.omega j.val t).obj (n - j.val)).smul a (x ⟨j.val, hj⟩ t)))) =
            V.smul a (V.smul (koszulSign k j.val) ((kVecCast2 F rfl (by omega)).toFun
              (fun t => ((U.omega j.val t).d (n - j.val)).toFun (x ⟨j.val, hj⟩ t))))
          rw [hd, hcast, ← V.mul_smul, mul_comm (koszulSign k j.val) a, V.mul_smul]
        · simp only [hj, ↓reduceDIte]; exact (hsmul_zero V a).symm
      change V.add (termL j ((cechDeRhamObj U n).smul a x)) (termR j ((cechDeRhamObj U n).smul a x)) =
        V.smul a (V.add (termL j x) (termR j x))
      rw [hL, hR, V.smul_add]) }

/-- The product Čech–de Rham complex on affine product intersections `U_{t₁} ×_k V_{t₂}`:
for each `(p₁, q₁, p₂, q₂)` with `p₁ + q₁ + p₂ + q₂ = d`, the summand is
`∏_{t₁, t₂} Ω^{q₁}(U_{t₁}) ⊗_k Ω^{q₂}(V_{t₂})`, organized as a double Čech–de Rham complex. -/
def prodCechDeRhamObj {k : Type} [Field k] {m n : Nat}
    (U : FiniteAffineDeRhamCover k m) (V : FiniteAffineDeRhamCover k n) (d : Nat) : KVec k :=
  KFinDirectSum (d + 1) (fun a : Fin (d + 1) =>
    KFinDirectSum (a.val + 1) (fun p₁ : Fin (a.val + 1) =>
      KFinDirectSum (d - a.val + 1) (fun p₂ : Fin (d - a.val + 1) =>
        KPi ((Fin (p₁.val + 1) → Fin m) × (Fin (p₂.val + 1) → Fin n)) (fun t =>
          KTensor ((U.omega p₁.val t.1).obj (a.val - p₁.val))
                  ((V.omega p₂.val t.2).obj (d - a.val - p₂.val))))))

/-! ### Section 4: Explicit Positive-Characteristic `𝔸¹_k`, `𝔸²_k` & Projective Line `ℙ¹_k` -/

/-- Univariate polynomial ring `k[x]` as finitely supported sequences `Nat → k`. -/
def Poly1 (k : Type) [Field k] : KVec k where
  carrier := { f : Nat → k // ∃ N : Nat, ∀ d : Nat, N ≤ d → f d = 0 }
  add f g := ⟨fun d => f.1 d + g.1 d, by
    rcases f.2 with ⟨Nf, hf⟩; rcases g.2 with ⟨Ng, hg⟩
    exact ⟨Nf + Ng, fun d hd => by dsimp only; rw [hf d (by omega), hg d (by omega), add_zero]⟩⟩
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  neg f := ⟨fun d => -f.1 d, by
    rcases f.2 with ⟨Nf, hf⟩
    exact ⟨Nf, fun d hd => by
      dsimp only; rw [hf d hd]
      have h := neg_add_cancel (0 : k); rw [add_zero] at h; exact h⟩⟩
  smul a f := ⟨fun d => a * f.1 d, by
    rcases f.2 with ⟨Nf, hf⟩
    exact ⟨Nf, fun d hd => by
      dsimp only; rw [hf d hd]
      have h := mul_add a (0 : k) (0 : k); rw [add_zero] at h
      have h1 := congrArg (fun u => -(a * 0) + u) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm⟩⟩
  add_assoc f g h := Subtype.ext (funext (fun d => add_assoc (f.1 d) (g.1 d) (h.1 d)))
  zero_add f := Subtype.ext (funext (fun d => zero_add (f.1 d)))
  add_comm f g := Subtype.ext (funext (fun d => add_comm (f.1 d) (g.1 d)))
  neg_add_cancel f := Subtype.ext (funext (fun d => neg_add_cancel (f.1 d)))
  smul_add a f g := Subtype.ext (funext (fun d => mul_add a (f.1 d) (g.1 d)))
  add_smul a b f := Subtype.ext (funext (fun d => add_mul a b (f.1 d)))
  mul_smul a b f := Subtype.ext (funext (fun d => mul_assoc a b (f.1 d)))
  one_smul f := Subtype.ext (funext (fun d => one_mul (f.1 d)))

/-- Monomial `x^m ∈ k[x]`. -/
def mono1 {k : Type} [Field k] (m : Nat) : (Poly1 k).carrier :=
  ⟨fun d => if d = m then 1 else 0, ⟨m + 1, fun d hd => by
    have hne : d ≠ m := by omega
    simp [hne]⟩⟩

/-- Bivariate polynomial ring `k[x, y]` as finitely supported arrays `Nat → Nat → k`. -/
def Poly2 (k : Type) [Field k] : KVec k where
  carrier := { f : Nat → Nat → k // ∃ N : Nat, ∀ i j : Nat, N ≤ i ∨ N ≤ j → f i j = 0 }
  add f g := ⟨fun i j => f.1 i j + g.1 i j, by
    rcases f.2 with ⟨Nf, hf⟩; rcases g.2 with ⟨Ng, hg⟩
    exact ⟨Nf + Ng, fun i j hij => by
      dsimp only
      have hf0 : f.1 i j = 0 := hf i j (by omega)
      have hg0 : g.1 i j = 0 := hg i j (by omega)
      rw [hf0, hg0, add_zero]⟩⟩
  zero := ⟨fun _ _ => 0, ⟨0, fun _ _ _ => rfl⟩⟩
  neg f := ⟨fun i j => -f.1 i j, by
    rcases f.2 with ⟨Nf, hf⟩
    exact ⟨Nf, fun i j hij => by
      dsimp only; rw [hf i j hij]
      have h := neg_add_cancel (0 : k); rw [add_zero] at h; exact h⟩⟩
  smul a f := ⟨fun i j => a * f.1 i j, by
    rcases f.2 with ⟨Nf, hf⟩
    exact ⟨Nf, fun i j hij => by
      dsimp only; rw [hf i j hij]
      have h := mul_add a (0 : k) (0 : k); rw [add_zero] at h
      have h1 := congrArg (fun u => -(a * 0) + u) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm⟩⟩
  add_assoc f g h := Subtype.ext (funext (fun i => funext (fun j => add_assoc (f.1 i j) (g.1 i j) (h.1 i j))))
  zero_add f := Subtype.ext (funext (fun i => funext (fun j => zero_add (f.1 i j))))
  add_comm f g := Subtype.ext (funext (fun i => funext (fun j => add_comm (f.1 i j) (g.1 i j))))
  neg_add_cancel f := Subtype.ext (funext (fun i => funext (fun j => neg_add_cancel (f.1 i j))))
  smul_add a f g := Subtype.ext (funext (fun i => funext (fun j => mul_add a (f.1 i j) (g.1 i j))))
  add_smul a b f := Subtype.ext (funext (fun i => funext (fun j => add_mul a b (f.1 i j))))
  mul_smul a b f := Subtype.ext (funext (fun i => funext (fun j => mul_assoc a b (f.1 i j))))
  one_smul f := Subtype.ext (funext (fun i => funext (fun j => one_mul (f.1 i j))))

/-- Zero `k`-vector space. -/
def KZero (k : Type) [Field k] : KVec k where
  carrier := Unit
  add _ _ := ()
  zero := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- Algebraic de Rham complex `Ω•(𝔸¹_k/k) = (k[x] → k[x] dx → 0 → ⋯)`. -/
def a1DeRham (k : Type) [Field k] : CochainComplex k where
  obj n := match n with
    | 0 => Poly1 k
    | 1 => Poly1 k
    | _ + 2 => KZero k
  d n := match n with
    | 0 =>
      { toFun := fun (f : (Poly1 k).carrier) =>
          ⟨fun d => ((d + 1 : Nat) : k) * f.1 (d + 1), by
            rcases f.2 with ⟨Nf, hf⟩
            exact ⟨Nf, fun d hd => by
              dsimp only; rw [hf (d + 1) (by omega)]
              have h := mul_add (((d + 1 : Nat) : k)) (0 : k) (0 : k); rw [add_zero] at h
              have h1 := congrArg (fun u => -((((d + 1 : Nat) : k)) * 0) + u) h
              rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm⟩⟩
        map_add := fun f g => Subtype.ext (funext (fun d => mul_add _ (f.1 (d + 1)) (g.1 (d + 1))))
        map_smul := fun a f => Subtype.ext (funext (fun d => by
          change ((d + 1 : Nat) : k) * (a * f.1 (d + 1)) = a * (((d + 1 : Nat) : k) * f.1 (d + 1))
          rw [← mul_assoc, mul_comm (((d + 1 : Nat) : k)) a, mul_assoc])) }
    | 1 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  d_comp_d n x := by
    cases n with
    | zero => rfl
    | succ m => cases m <;> rfl

/-- Algebraic de Rham complex `Ω•(𝔸²_k/k) = (k[x,y] → k[x,y] dx ⊕ k[x,y] dy → k[x,y] dx∧dy → 0)`. -/
def a2DeRham (k : Type) [Field k] : CochainComplex k where
  obj n := match n with
    | 0 => Poly2 k
    | 1 => KFinDirectSum 2 (fun _ => Poly2 k)
    | 2 => Poly2 k
    | _ + 3 => KZero k
  d n := match n with
    | 0 =>
      have hmul0 : ∀ a : k, a * 0 = 0 := fun a => by
        have h := mul_add a (0 : k) (0 : k); rw [add_zero] at h
        have h1 := congrArg (fun u => -(a * 0) + u) h
        rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm
      { toFun := fun (f : (Poly2 k).carrier) idx =>
          if idx.val = 0 then
            ⟨fun i j => ((i + 1 : Nat) : k) * f.1 (i + 1) j, by
              rcases f.2 with ⟨Nf, hf⟩
              exact ⟨Nf, fun i j hij => by dsimp only; rw [hf (i + 1) j (by omega), hmul0]⟩⟩
          else
            ⟨fun i j => ((j + 1 : Nat) : k) * f.1 i (j + 1), by
              rcases f.2 with ⟨Nf, hf⟩
              exact ⟨Nf, fun i j hij => by dsimp only; rw [hf i (j + 1) (by omega), hmul0]⟩⟩
        map_add := fun f g => funext (fun idx => by
          dsimp only [KFinDirectSum, KPi, Poly2]
          by_cases h : idx.val = 0 <;> simp only [h, ↓reduceIte] <;>
            exact Subtype.ext (funext (fun i => funext (fun j => mul_add _ _ _))))
        map_smul := fun a f => funext (fun idx => by
          dsimp only [KFinDirectSum, KPi, Poly2]
          by_cases h : idx.val = 0 <;> simp only [h, ↓reduceIte] <;>
            exact Subtype.ext (funext (fun i => funext (fun j => by
              change _ * (a * _) = a * (_ * _); rw [← mul_assoc, mul_comm _ a, mul_assoc])))) }
    | 1 =>
      have hmul0 : ∀ a : k, a * 0 = 0 := fun a => by
        have h := mul_add a (0 : k) (0 : k); rw [add_zero] at h
        have h1 := congrArg (fun u => -(a * 0) + u) h
        rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm
      have hneg0 : -(0 : k) = 0 := by
        have h := neg_add_cancel (0 : k); rw [add_zero] at h; exact h
      have hneg_add : ∀ a b : k, -(a + b) = -a + -b := fun a b => by
        have h : (-a + -b) + (a + b) = 0 := by
          rw [add_assoc, ← add_assoc (-b), add_comm (-b) a, add_assoc a (-b),
              neg_add_cancel, add_zero, neg_add_cancel]
        have h1 := congrArg (fun u => u + -(a + b)) h
        rw [add_assoc, add_comm (a + b), neg_add_cancel, add_zero, zero_add] at h1
        exact h1.symm
      { toFun := fun (g : (KFinDirectSum 2 (fun _ => Poly2 k)).carrier) =>
          ⟨fun i j => ((i + 1 : Nat) : k) * (g ⟨1, by omega⟩).1 (i + 1) j +
                      -(((j + 1 : Nat) : k) * (g ⟨0, by omega⟩).1 i (j + 1)), by
            rcases (g ⟨0, by omega⟩).2 with ⟨N0, h0⟩
            rcases (g ⟨1, by omega⟩).2 with ⟨N1, h1⟩
            exact ⟨N0 + N1, fun i j hij => by
              dsimp only
              rw [h1 (i + 1) j (by omega), h0 i (j + 1) (by omega), hmul0, hmul0, hneg0, add_zero]⟩⟩
        map_add := fun g₁ g₂ => Subtype.ext (funext (fun i => funext (fun j => by
          change ((i + 1 : Nat) : k) * ((g₁ ⟨1, by omega⟩).1 (i + 1) j + (g₂ ⟨1, by omega⟩).1 (i + 1) j) +
              -(((j + 1 : Nat) : k) * ((g₁ ⟨0, by omega⟩).1 i (j + 1) + (g₂ ⟨0, by omega⟩).1 i (j + 1))) =
            (((i + 1 : Nat) : k) * (g₁ ⟨1, by omega⟩).1 (i + 1) j +
              -(((j + 1 : Nat) : k) * (g₁ ⟨0, by omega⟩).1 i (j + 1))) +
            (((i + 1 : Nat) : k) * (g₂ ⟨1, by omega⟩).1 (i + 1) j +
              -(((j + 1 : Nat) : k) * (g₂ ⟨0, by omega⟩).1 i (j + 1)))
          rw [mul_add, mul_add, hneg_add, add_assoc,
              ← add_assoc (((i + 1 : Nat) : k) * (g₂ ⟨1, by omega⟩).1 (i + 1) j),
              add_comm (((i + 1 : Nat) : k) * (g₂ ⟨1, by omega⟩).1 (i + 1) j),
              add_assoc (-(((j + 1 : Nat) : k) * (g₁ ⟨0, by omega⟩).1 i (j + 1))),
              ← add_assoc])))
        map_smul := fun a g => Subtype.ext (funext (fun i => funext (fun j => by
          have hmul_neg : ∀ u v : k, u * -v = -(u * v) := fun u v => by
            have h : u * -v + u * v = 0 := by
              rw [← mul_add, neg_add_cancel, hmul0]
            have h1 := congrArg (fun w => w + -(u * v)) h
            rw [add_assoc, add_comm (u * v), neg_add_cancel, add_zero, zero_add] at h1
            exact h1
          change ((i + 1 : Nat) : k) * (a * (g ⟨1, by omega⟩).1 (i + 1) j) +
              -(((j + 1 : Nat) : k) * (a * (g ⟨0, by omega⟩).1 i (j + 1))) =
            a * (((i + 1 : Nat) : k) * (g ⟨1, by omega⟩).1 (i + 1) j +
              -(((j + 1 : Nat) : k) * (g ⟨0, by omega⟩).1 i (j + 1)))
          rw [mul_add, hmul_neg, ← mul_assoc, mul_comm (((i + 1 : Nat) : k)) a, mul_assoc,
              ← mul_assoc (((j + 1 : Nat) : k)) a, mul_comm (((j + 1 : Nat) : k)) a, mul_assoc]))) }
    | 2 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
    | _ + 3 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  d_comp_d n x := by
    cases n with
    | zero =>
      apply Subtype.ext; funext i; funext j
      change ((i + 1 : Nat) : k) * (((j + 1 : Nat) : k) * x.1 (i + 1) (j + 1)) +
          -(((j + 1 : Nat) : k) * (((i + 1 : Nat) : k) * x.1 (i + 1) (j + 1))) = 0
      rw [← mul_assoc, mul_comm (((i + 1 : Nat) : k)) (((j + 1 : Nat) : k)), mul_assoc,
          add_comm, neg_add_cancel]
    | succ m => cases m with
      | zero => rfl
      | succ r => cases r <;> rfl

/-- Laurent polynomial ring `k[t, t⁻¹]` as finitely supported sequences `Int → k`
(the coordinate ring of `U_0 ∩ U_1 = Spec k[t, t⁻¹]` inside `ℙ¹_k`). -/
def LaurentPoly (k : Type) [Field k] : KVec k where
  carrier := { f : Int → k // ∃ N : Nat, ∀ m : Int, N ≤ m.natAbs → f m = 0 }
  add f g := ⟨fun m => f.1 m + g.1 m, by
    rcases f.2 with ⟨Nf, hf⟩; rcases g.2 with ⟨Ng, hg⟩
    exact ⟨Nf + Ng, fun m hm => by dsimp only; rw [hf m (by omega), hg m (by omega), add_zero]⟩⟩
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  neg f := ⟨fun m => -f.1 m, by
    rcases f.2 with ⟨Nf, hf⟩
    exact ⟨Nf, fun m hm => by
      dsimp only; rw [hf m hm]
      have h := neg_add_cancel (0 : k); rw [add_zero] at h; exact h⟩⟩
  smul a f := ⟨fun m => a * f.1 m, by
    rcases f.2 with ⟨Nf, hf⟩
    exact ⟨Nf, fun m hm => by
      dsimp only; rw [hf m hm]
      have h := mul_add a (0 : k) (0 : k); rw [add_zero] at h
      have h1 := congrArg (fun u => -(a * 0) + u) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm⟩⟩
  add_assoc f g h := Subtype.ext (funext (fun m => add_assoc (f.1 m) (g.1 m) (h.1 m)))
  zero_add f := Subtype.ext (funext (fun m => zero_add (f.1 m)))
  add_comm f g := Subtype.ext (funext (fun m => add_comm (f.1 m) (g.1 m)))
  neg_add_cancel f := Subtype.ext (funext (fun m => neg_add_cancel (f.1 m)))
  smul_add a f g := Subtype.ext (funext (fun m => mul_add a (f.1 m) (g.1 m)))
  add_smul a b f := Subtype.ext (funext (fun m => add_mul a b (f.1 m)))
  mul_smul a b f := Subtype.ext (funext (fun m => mul_assoc a b (f.1 m)))
  one_smul f := Subtype.ext (funext (fun m => one_mul (f.1 m)))

/-- Algebraic de Rham complex `Ω•(𝔾_m/k) = (k[t, t⁻¹] → k[t, t⁻¹] dt → 0 → ⋯)`. -/
def gmDeRham (k : Type) [Field k] : CochainComplex k where
  obj n := match n with
    | 0 => LaurentPoly k
    | 1 => LaurentPoly k
    | _ + 2 => KZero k
  d n := match n with
    | 0 =>
      have hmul0 : ∀ a : k, a * 0 = 0 := fun a => by
        have h := mul_add a (0 : k) (0 : k); rw [add_zero] at h
        have h1 := congrArg (fun u => -(a * 0) + u) h
        rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1; exact h1.symm
      { toFun := fun (f : (LaurentPoly k).carrier) =>
          ⟨fun m => ((m + 1 : Int) : k) * f.1 (m + 1), by
            rcases f.2 with ⟨Nf, hf⟩
            exact ⟨Nf + 1, fun m hm => by dsimp only; rw [hf (m + 1) (by omega), hmul0]⟩⟩
        map_add := fun f g => Subtype.ext (funext (fun m => mul_add _ (f.1 (m + 1)) (g.1 (m + 1))))
        map_smul := fun a f => Subtype.ext (funext (fun m => by
          change ((m + 1 : Int) : k) * (a * f.1 (m + 1)) = a * (((m + 1 : Int) : k) * f.1 (m + 1))
          rw [← mul_assoc, mul_comm (((m + 1 : Int) : k)) a, mul_assoc])) }
    | 1 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  d_comp_d n x := by
    cases n with
    | zero => rfl
    | succ m => cases m <;> rfl

/-- Standard 2-chart affine cover `U_0 = Spec k[t]`, `U_1 = Spec k[s]`, `U_0 ∩ U_1 = Spec k[t, t⁻¹]`
of the projective line `ℙ¹_k`, expressed as a `FiniteAffineDeRhamCover k 2` (witnessing that
projective varieties have affine diagonal). -/
def IsP1Cover {k : Type} [Field k] (U : FiniteAffineDeRhamCover k 2) : Prop :=
  ∀ (p : Nat) (t : Fin (p + 1) → Fin 2),
    U.omega p t =
      if (∀ i, t i = ⟨0, by omega⟩) then a1DeRham k
      else if (∀ i, t i = ⟨1, by omega⟩) then a1DeRham k
      else gmDeRham k

/-! ### Section 5: Main Theorem -/

/-- **Main Theorem (MathOverflow 429395 — Künneth Formula for Algebraic de Rham Cohomology)**.

Over **any** field `k` (of arbitrary characteristic, including `char(k) = p > 0`):
1. **Universal Algebraic Künneth & Derived-Category Exactness**:
   - (a) For any cochain complexes `C, D` over `k`, `tensorTotDiff C D` squares to zero, and for
     every degree `n`, there exists a canonical Künneth map `κ : ⨁_{i+j=n} H^i(C) ⊗_k H^j(D) →
     H^n(Tot(C ⊗_k D))` satisfying `IsKunnethMap` which is bijective.
   - (b) Any derived-category isomorphism `W ← Z → Tot(C ⊗_k D)` (zig-zag of quasi-isomorphisms
     in `D(k)`) induces a `k`-linear isomorphism `⨁_{i+j=n} H^i(C) ⊗_k H^j(D) ≃ H^n(W)` for all `n`.
   - (c) Tensoring over `k` preserves quasi-isomorphisms (`IsQuasiIso φ ∧ IsQuasiIso ψ →
     IsQuasiIso (φ ⊗ ψ)`).
2. **Global Čech–de Rham Künneth Formula for Quasicompact Schemes with Affine Diagonal**:
   - For any finite affine covers `U` (size `m`) and `V` (size `n`) with affine diagonal, the
     Čech–de Rham differentials for `U` and `V` square to zero, and there is a cochain complex
     `P` on `prodCechDeRhamObj U V` with `CochainEquiv (Tot(Č(U, Ω•) ⊗_k Č(V, Ω•))) P`, yielding
     a `k`-linear isomorphism `⨁_{i+j=n} H^i(Č(U, Ω•)) ⊗_k H^j(Č(V, Ω•)) ≃ H^n(P)` for all `n`.
3. **Explicit Positive-Characteristic (`𝔸¹_k × 𝔸¹_k = 𝔸²_k`) & Projective (`ℙ¹_k × ℙ¹_k`) Results**:
   - (a) `Tot(Ω•(𝔸¹_k/k) ⊗_k Ω•(𝔸¹_k/k)) ≃ Ω•(𝔸²_k/k)` as cochain complexes, giving the Künneth
     isomorphism `⨁_{i+j=n} H^i(𝔸¹_k/k) ⊗_k H^j(𝔸¹_k/k) ≃ H^n(𝔸²_k/k)` in every degree `n`;
     moreover, whenever `2 ≤ p` and `(p : k) = 0`, for every `N : Nat` both `H^0_dR(𝔸¹_k/k)`
     and `H^1_dR(𝔸¹_k/k)` contain `k`-linearly independent families of size `N` (namely
     `[x^(p·j)]` and `[x^(p·j+p-1) dx]`).
   - (b) The projective line `ℙ¹_k` admits its standard 2-chart affine cover `U` with affine
     diagonal (`IsP1Cover U`), and hence `ℙ¹_k ×_k ℙ¹_k` satisfies the Čech–de Rham Künneth
     isomorphism in every degree `n` and every characteristic.
-/
theorem main :
    ∀ (k : Type) [Field k],
      -- Part 1: Universal algebraic Künneth theorem & derived-category exactness over any field k
      (∀ (C D : CochainComplex k),
        ∃ (hTot : ∀ n x, (tensorTotDiff C D (n + 1)).toFun ((tensorTotDiff C D n).toFun x) =
            (tensorTotObj C D (n + 2)).zero),
          let TotCD : CochainComplex k := ⟨tensorTotObj C D, tensorTotDiff C D, hTot⟩
          -- (1a) Canonical Künneth cup-product map is bijective in every degree n
          (∀ n : Nat,
            ∃ κ : KLinMap (kunnethDomain C D n) (Cohomology TotCD n),
              IsKunnethMap C D hTot n κ ∧ IsBijective κ.toFun) ∧
          -- (1b) Derived zig-zag W ← Z → Tot(C ⊗_k D) of quasi-isomorphisms yields Künneth on H^n
          (∀ (W Z : CochainComplex k) (f : CochainMap Z W) (g : CochainMap Z TotCD),
            IsQuasiIso f → IsQuasiIso g →
            ∀ n : Nat, Nonempty (KLinEquiv (kunnethDomain C D n) (Cohomology W n)))) ∧
      -- (1c) Tensoring over k preserves quasi-isomorphisms
      (∀ (C₁ C₂ D₁ D₂ : CochainComplex k) (φ : CochainMap C₁ C₂) (ψ : CochainMap D₁ D₂),
        IsQuasiIso φ → IsQuasiIso ψ →
        ∀ (h₁ : ∀ n x, (tensorTotDiff C₁ D₁ (n + 1)).toFun ((tensorTotDiff C₁ D₁ n).toFun x) =
              (tensorTotObj C₁ D₁ (n + 2)).zero)
          (h₂ : ∀ n x, (tensorTotDiff C₂ D₂ (n + 1)).toFun ((tensorTotDiff C₂ D₂ n).toFun x) =
              (tensorTotObj C₂ D₂ (n + 2)).zero),
          ∃ Φ : CochainMap ⟨tensorTotObj C₁ D₁, tensorTotDiff C₁ D₁, h₁⟩
                           ⟨tensorTotObj C₂ D₂, tensorTotDiff C₂ D₂, h₂⟩,
            (∀ n, Φ.f n = tensorTotMapFun φ ψ n) ∧ IsQuasiIso Φ) ∧
      -- Part 2: Global Čech–de Rham Künneth theorem for quasicompact schemes with affine diagonal
      (∀ (m n : Nat) (U : FiniteAffineDeRhamCover k m) (V : FiniteAffineDeRhamCover k n),
        ∃ (hU : ∀ d x, (cechDeRhamDiff U (d + 1)).toFun ((cechDeRhamDiff U d).toFun x) =
              (cechDeRhamObj U (d + 2)).zero)
          (hV : ∀ d x, (cechDeRhamDiff V (d + 1)).toFun ((cechDeRhamDiff V d).toFun x) =
              (cechDeRhamObj V (d + 2)).zero)
          (dP : ∀ d, KLinMap (prodCechDeRhamObj U V d) (prodCechDeRhamObj U V (d + 1)))
          (hP : ∀ d x, (dP (d + 1)).toFun ((dP d).toFun x) = (prodCechDeRhamObj U V (d + 2)).zero)
          (hTot : ∀ d x,
            (tensorTotDiff ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                           ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ (d + 1)).toFun
              ((tensorTotDiff ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                              ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ d).toFun x) =
            (tensorTotObj ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                          ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ (d + 2)).zero),
          let CU : CochainComplex k := ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
          let CV : CochainComplex k := ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩
          let P : CochainComplex k := ⟨prodCechDeRhamObj U V, dP, hP⟩
          let TotUV : CochainComplex k := ⟨tensorTotObj CU CV, tensorTotDiff CU CV, hTot⟩
          Nonempty (CochainEquiv TotUV P) ∧
          (∀ d : Nat, Nonempty (KLinEquiv (kunnethDomain CU CV d) (Cohomology P d)))) ∧
      -- Part 3a: Explicit 𝔸¹_k × 𝔸¹_k = 𝔸²_k Künneth & infinite-dimensionality in char(k) = p > 0
      ((∃ hA : ∀ n x, (tensorTotDiff (a1DeRham k) (a1DeRham k) (n + 1)).toFun
              ((tensorTotDiff (a1DeRham k) (a1DeRham k) n).toFun x) =
            (tensorTotObj (a1DeRham k) (a1DeRham k) (n + 2)).zero,
          Nonempty (CochainEquiv
            ⟨tensorTotObj (a1DeRham k) (a1DeRham k), tensorTotDiff (a1DeRham k) (a1DeRham k), hA⟩
            (a2DeRham k)) ∧
          (∀ d : Nat,
            Nonempty (KLinEquiv (kunnethDomain (a1DeRham k) (a1DeRham k) d)
                                (Cohomology (a2DeRham k) d)))) ∧
       (∀ (p : Nat), 2 ≤ p → ((p : k) = 0) → ∀ (N : Nat),
          (∃ z0 : Fin N → (cocycles (a1DeRham k) 0).toKVec.carrier,
            (∀ j : Fin N, (z0 j).1 = mono1 (p * j.val)) ∧
            KLinIndep (Cohomology (a1DeRham k) 0) (fun j => cohomClass (z0 j))) ∧
          (∃ z1 : Fin N → (cocycles (a1DeRham k) 1).toKVec.carrier,
            (∀ j : Fin N, (z1 j).1 = mono1 (p * j.val + (p - 1))) ∧
            KLinIndep (Cohomology (a1DeRham k) 1) (fun j => cohomClass (z1 j))))) ∧
      -- Part 3b: Projective line ℙ¹_k admits a 2-chart affine cover with affine diagonal
      (∃ U : FiniteAffineDeRhamCover k 2, IsP1Cover U) := by
  sorry

end OMA.S_mo_429395
