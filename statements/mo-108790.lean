import Mathlib.Logic.Basic

/-!
# Hochschild Cohomology of an Algebra with Coefficients in End(V)

Formalization of `mo-108790`: representation-theoretic and deformation-obstruction
interpretation of the Hochschild cohomology `H^n(A, End_K(V))` of an associative
`K`-algebra `A` with coefficients in the `A`-bimodule `End_K(V)` associated to a
representation `ρ : A → End_K(V)`.

We establish:
1. For every `n : Nat`, the Hochschild cochain complex `(C^•(A, End_K(V)), δ^•)` satisfies
   `δ^{n+1} ∘ δ^n = 0` and is canonically isomorphic as a cochain complex to
   `Hom_A(B_•(A, V), V)` for the bar resolution `B_•(A, V)` of `V`, identifying
   `H^n(A, End_K(V)) ≅ Ext_A^n(V, V)`.
2. In degree 0, `Z^0(A, End_K(V)) = End_A(V)` consists of `A`-module intertwiners.
3. In degree 1, `Z^1(A, End_K(V))` classifies first-order deformations of `ρ` over
   `K[ε]/(ε^2)`, modulo `B^1` for gauge equivalence, and simultaneously classifies
   self-extensions `0 → V → E → V → 0` modulo splitting.
4. In degree 2, for every `m ≥ 1` and every `m`-th order deformation `ρ_{≤ m}` over
   `K[ε]/(ε^{m+1})`, the `(m+1)`-th order obstruction `obs_{m+1}(ρ_{≤ m})` is
   automatically a 2-cocycle (`δ^2 = 0`), a lift to order `m + 1` exists iff
   `obs_{m+1}(ρ_{≤ m}) ∈ B^2`, and at `m = 1` the obstruction class in `H^2` is
   gauge-invariant.
5. If `A` admits a separability idempotent (semisimple/separable case), then
   `H^n(A, End_K(V)) = 0` for all `n ≥ 1`.
6. For every nontrivial commutative ring `K`, the dual-numbers algebra `K[x]/(x^2)` acting
   on the 1-dimensional augmentation module `K` exhibits a first-order deformation `ρ_1`
   with `[ρ_1] ≠ 0` in `H^1` and non-vanishing obstruction `[obs_2(ρ_1)] ≠ 0` in `H^2`,
   genuinely blocking any second-order lift.
-/

namespace OMA.S_mo_108790

/-- A commutative unital ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- An associative unital `K`-algebra. -/
structure KAlg (K : CRing) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (K.add c d) a = add (smul c a) (smul d a)
  smul_mul_assoc : ∀ c a b, smul c (mul a b) = mul (smul c a) b
  mul_smul_comm : ∀ c a b, smul c (mul a b) = mul a (smul c b)
  one_smul : ∀ a, smul K.one a = a
  mul_smul : ∀ c d a, smul (K.mul c d) a = smul c (smul d a)

/-- A `K`-module. -/
structure KMod (K : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)

/-- A `K`-linear endomorphism of `V`. -/
structure LinEnd (K : CRing) (V : KMod K) where
  toFun : V.Carrier → V.Carrier
  map_add : ∀ x y, toFun (V.add x y) = V.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = V.smul c (toFun x)

/-- Zero endomorphism of `V`. -/
def linZero (K : CRing) (V : KMod K) : LinEnd K V where
  toFun := fun _ => V.zero
  map_add := fun _ _ => (V.zero_add V.zero).symm
  map_smul := fun c _ => by
    have h0 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
      rw [← V.smul_add, V.zero_add]
    have h1 := congrArg (fun z => V.add z (V.neg (V.smul c V.zero))) h0
    rw [V.add_assoc, V.add_neg_cancel, V.add_comm (V.smul c V.zero) V.zero, V.zero_add] at h1
    exact h1.symm

/-- Identity endomorphism of `V`. -/
def linId (K : CRing) (V : KMod K) : LinEnd K V where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Pointwise sum of endomorphisms. -/
def linAdd (K : CRing) (V : KMod K) (f g : LinEnd K V) : LinEnd K V where
  toFun := fun x => V.add (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    rw [f.map_add, g.map_add]
    rw [V.add_assoc (f.toFun x), ← V.add_assoc (f.toFun y),
        V.add_comm (f.toFun y) (g.toFun x), V.add_assoc (g.toFun x), ← V.add_assoc]
  map_smul := fun c x => by
    rw [f.map_smul, g.map_smul, V.smul_add]

/-- Pointwise negation of an endomorphism. -/
def linNeg (K : CRing) (V : KMod K) (f : LinEnd K V) : LinEnd K V where
  toFun := fun x => V.neg (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    have h : V.add (V.add (f.toFun x) (f.toFun y))
                   (V.add (V.neg (f.toFun x)) (V.neg (f.toFun y))) = V.zero := by
      rw [V.add_assoc (f.toFun x), ← V.add_assoc (f.toFun y),
          V.add_comm (f.toFun y) (V.neg (f.toFun x)), V.add_assoc (V.neg (f.toFun x)),
          V.add_neg_cancel, V.add_comm (V.neg (f.toFun x)) V.zero, V.zero_add, V.add_neg_cancel]
    have h2 := congrArg (fun z => V.add (V.neg (V.add (f.toFun x) (f.toFun y))) z) h
    rw [← V.add_assoc, V.add_comm (V.neg (V.add (f.toFun x) (f.toFun y))),
        V.add_neg_cancel, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h2
    exact h2.symm
  map_smul := fun c x => by
    rw [f.map_smul]
    have h0 : V.add (V.smul c (f.toFun x)) (V.smul c (V.neg (f.toFun x))) = V.zero := by
      rw [← V.smul_add, V.add_neg_cancel]
      exact (linZero K V).map_smul c V.zero |>.symm
    have h2 := congrArg (fun z => V.add (V.neg (V.smul c (f.toFun x))) z) h0
    rw [← V.add_assoc, V.add_comm (V.neg (V.smul c (f.toFun x))),
        V.add_neg_cancel, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h2
    exact h2.symm

/-- Composition of endomorphisms. -/
def linComp (K : CRing) (V : KMod K) (f g : LinEnd K V) : LinEnd K V where
  toFun := fun x => f.toFun (g.toFun x)
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_smul := fun c x => by rw [g.map_smul, f.map_smul]

/-- Finite sum of endomorphisms indexed by `Fin m`. -/
def linSum (K : CRing) (V : KMod K) : {m : Nat} → (Fin m → LinEnd K V) → LinEnd K V
  | 0, _ => linZero K V
  | _ + 1, f => linAdd K V (linSum K V (fun i => f i.castSucc)) (f (Fin.last _))

/-- Alternating sign `(-1)^k` on `LinEnd K V`. -/
def altSign (K : CRing) (V : KMod K) : Nat → LinEnd K V → LinEnd K V
  | 0, f => f
  | k + 1, f => linNeg K V (altSign K V k f)

/-- A representation of `A` on `V` (left `A`-module structure extending the `K`-module structure). -/
structure AlgRep (K : CRing) (A : KAlg K) (V : KMod K) where
  act : A.Carrier → LinEnd K V
  map_one : act A.one = linId K V
  map_add : ∀ a b, act (A.add a b) = linAdd K V (act a) (act b)
  map_mul : ∀ a b, act (A.mul a b) = linComp K V (act a) (act b)
  map_smul : ∀ c a x, (act (A.smul c a)).toFun x = V.smul c ((act a).toFun x)

/-- Replace entry `i` of a tuple `a : Fin n → A.Carrier` with `x`. -/
def updAt {α : Type} {n : Nat} (a : Fin n → α) (i : Fin n) (x : α) : Fin n → α :=
  fun j => if j = i then x else a j

/-- A Hochschild `n`-cochain in `C^n(A, End_K(V)) = Hom_K(A^{⊗ n}, End_K(V))`. -/
structure HochCochain (K : CRing) (A : KAlg K) (V : KMod K) (n : Nat) where
  fn : (Fin n → A.Carrier) → LinEnd K V
  map_add_at : ∀ (a : Fin n → A.Carrier) (i : Fin n) (x y : A.Carrier),
    fn (updAt a i (A.add x y)) = linAdd K V (fn (updAt a i x)) (fn (updAt a i y))
  map_smul_at : ∀ (a : Fin n → A.Carrier) (i : Fin n) (c : K.Carrier) (x : A.Carrier) (v : V.Carrier),
    (fn (updAt a i (A.smul c x))).toFun v = V.smul c ((fn (updAt a i x)).toFun v)

/-- Tail of a tuple of length `n + 1`. -/
def tailVec {α : Type} {n : Nat} (a : Fin (n + 1) → α) : Fin n → α :=
  fun i => a i.succ

/-- Initial prefix of a tuple of length `n + 1`. -/
def initVec {α : Type} {n : Nat} (a : Fin (n + 1) → α) : Fin n → α :=
  fun i => a i.castSucc

/-- Multiply adjacent entries `i` and `i + 1` in a tuple of length `n + 1`. -/
def mulAt {K : CRing} {A : KAlg K} {n : Nat} (i : Fin n)
    (a : Fin (n + 1) → A.Carrier) : Fin n → A.Carrier :=
  fun j =>
    if j.val < i.val then a j.castSucc
    else if j.val = i.val then A.mul (a j.castSucc) (a j.succ)
    else a j.succ

/-- Underlying function of the Hochschild coboundary `δ^n f : C^n → C^{n+1}`. -/
def hochDiffFn (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 1) → A.Carrier) : LinEnd K V :=
  linAdd K V
    (linAdd K V
      (linComp K V (ρ.act (a 0)) (f.fn (tailVec a)))
      (linSum K V (fun i : Fin n => altSign K V (i.val + 1) (f.fn (mulAt i a)))))
    (altSign K V (n + 1) (linComp K V (f.fn (initVec a)) (ρ.act (a (Fin.last n)))))

/-- A Hochschild `n`-cocycle (`δ^n f = 0`). -/
def IsHochCocycle (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) : Prop :=
  ∀ a : Fin (n + 1) → A.Carrier, hochDiffFn K A V ρ f a = linZero K V

/-- A Hochschild `(n+1)`-coboundary (`f = δ^n g` for some `n`-cochain `g`). -/
def IsHochCoboundary (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V (n + 1)) : Prop :=
  ∃ g : HochCochain K A V n, ∀ a : Fin (n + 1) → A.Carrier, hochDiffFn K A V ρ g a = f.fn a

/-- A left `A`-linear map from the `n`-th bar resolution term `B_n(A, V) = A ⊗ A^{⊗ n} ⊗ V` to `V`. -/
structure BarHom (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V) (n : Nat) where
  eval : A.Carrier → (Fin n → A.Carrier) → V.Carrier → V.Carrier
  left_equiv : ∀ (a a0 : A.Carrier) (t : Fin n → A.Carrier) (v : V.Carrier),
    eval (A.mul a a0) t v = (ρ.act a).toFun (eval a0 t v)
  map_add_v : ∀ (a0 : A.Carrier) (t : Fin n → A.Carrier) (v w : V.Carrier),
    eval a0 t (V.add v w) = V.add (eval a0 t v) (eval a0 t w)
  map_smul_v : ∀ (a0 : A.Carrier) (t : Fin n → A.Carrier) (c : K.Carrier) (v : V.Carrier),
    eval a0 t (V.smul c v) = V.smul c (eval a0 t v)
  map_add_at : ∀ (a0 : A.Carrier) (t : Fin n → A.Carrier) (i : Fin n) (x y : A.Carrier) (v : V.Carrier),
    eval a0 (updAt t i (A.add x y)) v = V.add (eval a0 (updAt t i x) v) (eval a0 (updAt t i y) v)
  map_smul_at : ∀ (a0 : A.Carrier) (t : Fin n → A.Carrier) (i : Fin n) (c : K.Carrier) (x : A.Carrier) (v : V.Carrier),
    eval a0 (updAt t i (A.smul c x)) v = V.smul c (eval a0 (updAt t i x) v)

/-- Alternating sign `(-1)^k` on `V`. -/
def altSignV (K : CRing) (V : KMod K) : Nat → V.Carrier → V.Carrier
  | 0, x => x
  | k + 1, x => V.neg (altSignV K V k x)

/-- Finite sum in `V` indexed by `Fin m`. -/
def modSum (K : CRing) (V : KMod K) : {m : Nat} → (Fin m → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | _ + 1, f => V.add (modSum K V (fun i => f i.castSucc)) (f (Fin.last _))

/-- Bar-resolution coboundary `d_n^* ψ` on `Hom_A(B_n(A, V), V)`. -/
def barDiffEval (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (ψ : BarHom K A V ρ n) (a0 : A.Carrier) (a : Fin (n + 1) → A.Carrier)
    (v : V.Carrier) : V.Carrier :=
  V.add
    (V.add
      (ψ.eval (A.mul a0 (a 0)) (tailVec a) v)
      (modSum K V (fun i : Fin n => altSignV K V (i.val + 1) (ψ.eval a0 (mulAt i a) v))))
    (altSignV K V (n + 1) (ψ.eval a0 (initVec a) ((ρ.act (a (Fin.last n))).toFun v)))

/-- Canonical currying map `C^n(A, End_K(V)) → Hom_A(B_n(A, V), V)`. -/
def hochToBar (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) : BarHom K A V ρ n where
  eval := fun a0 t v => (ρ.act a0).toFun ((f.fn t).toFun v)
  left_equiv := fun a a0 t v => by rw [ρ.map_mul]; rfl
  map_add_v := fun a0 t v w => by rw [(f.fn t).map_add, (ρ.act a0).map_add]
  map_smul_v := fun a0 t c v => by rw [(f.fn t).map_smul, (ρ.act a0).map_smul]
  map_add_at := fun a0 t i x y v => by rw [f.map_add_at]; exact (ρ.act a0).map_add _ _
  map_smul_at := fun a0 t i c x v => by rw [f.map_smul_at, (ρ.act a0).map_smul]

/-- Canonical inverse map `Hom_A(B_n(A, V), V) → C^n(A, End_K(V))`. -/
def barToHoch (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (ψ : BarHom K A V ρ n) : HochCochain K A V n where
  fn := fun t =>
    { toFun := fun v => ψ.eval A.one t v
      map_add := fun v w => ψ.map_add_v A.one t v w
      map_smul := fun c v => ψ.map_smul_v A.one t c v }
  map_add_at := fun t i x y => by
    have hfun : (fun v => ψ.eval A.one (updAt t i (A.add x y)) v) =
                (fun v => V.add (ψ.eval A.one (updAt t i x) v) (ψ.eval A.one (updAt t i y) v)) :=
      funext (fun v => ψ.map_add_at A.one t i x y v)
    simp only [linAdd, LinEnd.mk.injEq]
    exact hfun
  map_smul_at := fun t i c x v => ψ.map_smul_at A.one t i c x v

/-- A 1-cochain `ρ_1` defines a first-order deformation `ρ + ε ρ_1` over `K[ε]/(ε^2)`. -/
def IsFirstOrderDef (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 : HochCochain K A V 1) : Prop :=
  ∀ a b : A.Carrier,
    ρ1.fn (fun _ => A.mul a b) =
      linAdd K V (linComp K V (ρ.act a) (ρ1.fn (fun _ => b)))
                 (linComp K V (ρ1.fn (fun _ => a)) (ρ.act b))

/-- Gauge equivalence of two first-order deformations via `I + ε T`. -/
def IsGaugeEquiv (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 ρ1' : HochCochain K A V 1) : Prop :=
  ∃ T : LinEnd K V, ∀ a : A.Carrier,
    linAdd K V (ρ1'.fn (fun _ => a)) (linNeg K V (ρ1.fn (fun _ => a))) =
      linAdd K V (linComp K V (ρ.act a) T) (linNeg K V (linComp K V T (ρ.act a)))

/-- Splitting of the self-extension `0 → V → E_{ρ_1} → V → 0` associated to a 1-cocycle `ρ_1`,
    where `A` acts on `V × V` by `a · (v1, v2) = (ρ(a) v1 + ρ_1(a) v2, ρ(a) v2)`. -/
def IsSplitSelfExt (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 : HochCochain K A V 1) : Prop :=
  ∃ s : LinEnd K V, ∀ (a : A.Carrier) (v : V.Carrier),
    V.add ((ρ.act a).toFun (s.toFun v)) ((ρ1.fn (fun _ => a)).toFun v) =
      s.toFun ((ρ.act a).toFun v)

/-- An `m`-th order deformation `ρ_0 + ε ρ_1 + ... + ε^m ρ_m` of `ρ` over `K[ε]/(ε^{m+1})`,
    represented by a family `ρs : Fin (m + 1) → HochCochain K A V 1` with `ρs 0 = ρ`. -/
def IsOrderMDef (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) : Prop :=
  (∀ a : A.Carrier, (ρs 0).fn (fun _ => a) = ρ.act a) ∧
  (∀ (k : Fin (m + 1)) (a b : A.Carrier),
    (ρs k).fn (fun _ => A.mul a b) =
      linSum K V (fun j : Fin (k.val + 1) =>
        linComp K V
          ((ρs ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩).fn (fun _ => a))
          ((ρs ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩).fn (fun _ => b))))

/-- The `(m+1)`-th order obstruction 2-cochain `obs_{m+1}(a, b) = ∑_{j=1}^m ρ_j(a) ∘ ρ_{m+1-j}(b)`. -/
def obsFn (K : CRing) (A : KAlg K) (V : KMod K)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (a : Fin 2 → A.Carrier) : LinEnd K V :=
  linSum K V (fun j : Fin m =>
    linComp K V
      ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => a 0))
      ((ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).fn (fun _ => a 1)))

/-- A separability idempotent `∑_{k=0}^{r-1} u_k ⊗ v_k ∈ A ⊗_K A`. -/
structure SepIdempotent (K : CRing) (A : KAlg K) where
  len : Nat
  u : Fin len → A.Carrier
  v : Fin len → A.Carrier
  mul_sum_one : ∀ (V : KMod K) (ρ : AlgRep K A V),
    linSum K V (fun k => linComp K V (ρ.act (u k)) (ρ.act (v k))) = linId K V
  central : ∀ (V : KMod K) (a : A.Carrier) (F : A.Carrier → A.Carrier → LinEnd K V),
    (∀ x y z, F (A.add x y) z = linAdd K V (F x z) (F y z)) →
    (∀ x y z, F x (A.add y z) = linAdd K V (F x y) (F x z)) →
    (∀ c x y w, (F (A.smul c x) y).toFun w = V.smul c ((F x y).toFun w)) →
    (∀ c x y w, (F x (A.smul c y)).toFun w = V.smul c ((F x y).toFun w)) →
    linSum K V (fun k => F (A.mul a (u k)) (v k)) =
      linSum K V (fun k => F (u k) (A.mul (v k) a))

/-- The dual-numbers `K`-algebra `K[x]/(x^2)` on `K.Carrier × K.Carrier`. -/
def dualNumAlg (K : CRing) : KAlg K where
  Carrier := K.Carrier × K.Carrier
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add := fun p q => (K.add p.1 q.1, K.add p.2 q.2)
  neg := fun p => (K.neg p.1, K.neg p.2)
  mul := fun p q => (K.mul p.1 q.1, K.add (K.mul p.1 q.2) (K.mul p.2 q.1))
  smul := fun c p => (K.mul c p.1, K.mul c p.2)
  add_assoc := fun a b c => by
    show (K.add (K.add a.1 b.1) c.1, K.add (K.add a.2 b.2) c.2) =
         (K.add a.1 (K.add b.1 c.1), K.add a.2 (K.add b.2 c.2))
    rw [K.add_assoc, K.add_assoc]
  zero_add := fun a => by
    show (K.add K.zero a.1, K.add K.zero a.2) = a
    rw [K.zero_add, K.zero_add]
  add_comm := fun a b => by
    show (K.add a.1 b.1, K.add a.2 b.2) = (K.add b.1 a.1, K.add b.2 a.2)
    rw [K.add_comm a.1 b.1, K.add_comm a.2 b.2]
  add_neg_cancel := fun a => by
    show (K.add a.1 (K.neg a.1), K.add a.2 (K.neg a.2)) = (K.zero, K.zero)
    rw [K.add_neg_cancel, K.add_neg_cancel]
  mul_assoc := fun a b c => by
    show (K.mul (K.mul a.1 b.1) c.1,
          K.add (K.mul (K.mul a.1 b.1) c.2) (K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) c.1)) =
         (K.mul a.1 (K.mul b.1 c.1),
          K.add (K.mul a.1 (K.add (K.mul b.1 c.2) (K.mul b.2 c.1))) (K.mul a.2 (K.mul b.1 c.1)))
    have hrd : ∀ x y z, K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := fun x y z => by
      rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]
    rw [K.mul_assoc a.1 b.1 c.1, hrd, K.left_distrib,
        K.mul_assoc a.1 b.1 c.2, K.mul_assoc a.1 b.2 c.1, K.mul_assoc a.2 b.1 c.1, K.add_assoc]
  one_mul := fun a => by
    have h0 : ∀ x, K.mul K.zero x = K.zero := fun x => by
      have h : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
        rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun z => K.add z (K.neg (K.mul K.zero x))) h
      rw [K.add_assoc, K.add_neg_cancel, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    show (K.mul K.one a.1, K.add (K.mul K.one a.2) (K.mul K.zero a.1)) = a
    rw [K.one_mul, K.one_mul, h0, K.add_comm _ K.zero, K.zero_add]
  mul_one := fun a => by
    have h0 : ∀ x, K.mul x K.zero = K.zero := fun x => by
      have h : K.add (K.mul x K.zero) (K.mul x K.zero) = K.mul x K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun z => K.add z (K.neg (K.mul x K.zero))) h
      rw [K.add_assoc, K.add_neg_cancel, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    show (K.mul a.1 K.one, K.add (K.mul a.1 K.zero) (K.mul a.2 K.one)) = a
    rw [K.mul_comm a.1 K.one, K.one_mul, h0, K.zero_add, K.mul_comm a.2 K.one, K.one_mul]
  left_distrib := fun a b c => by
    show (K.mul a.1 (K.add b.1 c.1),
          K.add (K.mul a.1 (K.add b.2 c.2)) (K.mul a.2 (K.add b.1 c.1))) =
         (K.add (K.mul a.1 b.1) (K.mul a.1 c.1),
          K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.add (K.mul a.1 c.2) (K.mul a.2 c.1)))
    rw [K.left_distrib, K.left_distrib, K.left_distrib,
        K.add_assoc (K.mul a.1 b.2), ← K.add_assoc (K.mul a.1 c.2),
        K.add_comm (K.mul a.1 c.2) (K.mul a.2 b.1), K.add_assoc (K.mul a.2 b.1), ← K.add_assoc]
  right_distrib := fun a b c => by
    have hrd : ∀ x y z, K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := fun x y z => by
      rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]
    show (K.mul (K.add a.1 b.1) c.1,
          K.add (K.mul (K.add a.1 b.1) c.2) (K.mul (K.add a.2 b.2) c.1)) =
         (K.add (K.mul a.1 c.1) (K.mul b.1 c.1),
          K.add (K.add (K.mul a.1 c.2) (K.mul a.2 c.1)) (K.add (K.mul b.1 c.2) (K.mul b.2 c.1)))
    rw [hrd, hrd, hrd,
        K.add_assoc (K.mul a.1 c.2), ← K.add_assoc (K.mul b.1 c.2),
        K.add_comm (K.mul b.1 c.2) (K.mul a.2 c.1), K.add_assoc (K.mul a.2 c.1), ← K.add_assoc]
  smul_add := fun c a b => by
    show (K.mul c (K.add a.1 b.1), K.mul c (K.add a.2 b.2)) =
         (K.add (K.mul c a.1) (K.mul c b.1), K.add (K.mul c a.2) (K.mul c b.2))
    rw [K.left_distrib, K.left_distrib]
  add_smul := fun c d a => by
    have hrd : ∀ x y z, K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := fun x y z => by
      rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]
    show (K.mul (K.add c d) a.1, K.mul (K.add c d) a.2) =
         (K.add (K.mul c a.1) (K.mul d a.1), K.add (K.mul c a.2) (K.mul d a.2))
    rw [hrd, hrd]
  smul_mul_assoc := fun c a b => by
    show (K.mul c (K.mul a.1 b.1), K.mul c (K.add (K.mul a.1 b.2) (K.mul a.2 b.1))) =
         (K.mul (K.mul c a.1) b.1, K.add (K.mul (K.mul c a.1) b.2) (K.mul (K.mul c a.2) b.1))
    rw [K.left_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc]
  mul_smul_comm := fun c a b => by
    show (K.mul c (K.mul a.1 b.1), K.mul c (K.add (K.mul a.1 b.2) (K.mul a.2 b.1))) =
         (K.mul a.1 (K.mul c b.1), K.add (K.mul a.1 (K.mul c b.2)) (K.mul a.2 (K.mul c b.1)))
    rw [K.left_distrib, ← K.mul_assoc c a.1, K.mul_comm c a.1, K.mul_assoc a.1 c,
        ← K.mul_assoc c a.1, K.mul_comm c a.1, K.mul_assoc a.1 c,
        ← K.mul_assoc c a.2, K.mul_comm c a.2, K.mul_assoc a.2 c]
  one_smul := fun a => by
    show (K.mul K.one a.1, K.mul K.one a.2) = a
    rw [K.one_mul, K.one_mul]
  mul_smul := fun c d a => by
    show (K.mul (K.mul c d) a.1, K.mul (K.mul c d) a.2) =
         (K.mul c (K.mul d a.1), K.mul c (K.mul d a.2))
    rw [K.mul_assoc, K.mul_assoc]

/-- The regular 1-dimensional `K`-module `K`. -/
def selfMod (K : CRing) : KMod K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_comm := K.add_comm
  add_neg_cancel := K.add_neg_cancel
  smul_add := K.left_distrib
  add_smul := fun c d x => by rw [K.mul_comm, K.left_distrib, K.mul_comm x c, K.mul_comm x d]
  one_smul := K.one_mul
  mul_smul := K.mul_assoc

/-- The augmentation representation of `K[x]/(x^2)` on `K`: `(a_0 + a_1 x) · v = a_0 v`. -/
def dualNumAugRep (K : CRing) : AlgRep K (dualNumAlg K) (selfMod K) where
  act := fun p =>
    { toFun := fun v => K.mul p.1 v
      map_add := fun x y => K.left_distrib p.1 x y
      map_smul := fun c x =>
        (K.mul_assoc p.1 c x).symm.trans
          ((congrArg (fun z => K.mul z x) (K.mul_comm p.1 c)).trans (K.mul_assoc c p.1 x)) }
  map_one := by
    simp only [dualNumAlg, linId]
    congr 1
    exact funext K.one_mul
  map_add := fun a b => by
    simp only [dualNumAlg, linAdd, selfMod, LinEnd.mk.injEq]
    exact funext (fun v => by rw [K.mul_comm, K.left_distrib, K.mul_comm v a.1, K.mul_comm v b.1])
  map_mul := fun a b => by
    simp only [dualNumAlg, linComp]
    congr 1
    exact funext (K.mul_assoc a.1 b.1)
  map_smul := fun c a x => K.mul_assoc c a.1 x

/-- Main theorem (`mo-108790`): Representation-theoretic and deformation-obstruction
    interpretation of `H^n(A, End_K(V))`. -/
theorem main :
    -- Part 1: Cochain complex property and canonical isomorphism C^•(A, End_K(V)) ≅ Hom_A(B_•(A, V), V)
    (∀ (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V) (n : Nat),
      (∀ (f : HochCochain K A V n),
        ∃ df : HochCochain K A V (n + 1),
          (∀ a, df.fn a = hochDiffFn K A V ρ f a) ∧
          IsHochCocycle K A V ρ df) ∧
      (∀ (f : HochCochain K A V n),
        barToHoch K A V ρ (hochToBar K A V ρ f) = f) ∧
      (∀ (ψ : BarHom K A V ρ n),
        hochToBar K A V ρ (barToHoch K A V ρ ψ) = ψ) ∧
      (∀ (f : HochCochain K A V n) (a0 : A.Carrier) (a : Fin (n + 1) → A.Carrier) (v : V.Carrier),
        barDiffEval K A V ρ (hochToBar K A V ρ f) a0 a v =
          (ρ.act a0).toFun ((hochDiffFn K A V ρ f a).toFun v))) ∧
    -- Part 2: Degree 0 classifies A-module endomorphisms (intertwiners)
    (∀ (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V) (T : HochCochain K A V 0),
      IsHochCocycle K A V ρ T ↔
        ∀ a : A.Carrier,
          linComp K V (ρ.act a) (T.fn Fin.elim0) = linComp K V (T.fn Fin.elim0) (ρ.act a)) ∧
    -- Part 3: Degree 1 classifies first-order deformations mod gauge equivalence and self-extensions mod splitting
    (∀ (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V) (ρ1 : HochCochain K A V 1),
      (IsHochCocycle K A V ρ ρ1 ↔ IsFirstOrderDef K A V ρ ρ1) ∧
      (∀ ρ1' : HochCochain K A V 1,
        IsGaugeEquiv K A V ρ ρ1 ρ1' ↔
          ∃ d : HochCochain K A V 1,
            (∀ a, d.fn a = linAdd K V (ρ1'.fn a) (linNeg K V (ρ1.fn a))) ∧
            IsHochCoboundary K A V ρ d) ∧
      (IsSplitSelfExt K A V ρ ρ1 ↔ IsHochCoboundary K A V ρ ρ1)) ∧
    -- Part 4: Degree 2 is the exact obstruction space for lifting m-th order deformations
    (∀ (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
       (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1),
      IsOrderMDef K A V ρ m ρs →
        ∃ obs : HochCochain K A V 2,
          (∀ a, obs.fn a = obsFn K A V m ρs a) ∧
          IsHochCocycle K A V ρ obs ∧
          ((∃ ρs' : Fin (m + 2) → HochCochain K A V 1,
              IsOrderMDef K A V ρ (m + 1) ρs' ∧
              ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k) ↔
            IsHochCoboundary K A V ρ obs)) ∧
    -- Part 4c: Gauge invariance of the primary obstruction class in H^2
    (∀ (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
       (ρ1 ρ1' : HochCochain K A V 1),
      IsFirstOrderDef K A V ρ ρ1 →
      IsFirstOrderDef K A V ρ ρ1' →
      IsGaugeEquiv K A V ρ ρ1 ρ1' →
        ∃ dObs : HochCochain K A V 2,
          (∀ a, dObs.fn a =
            linAdd K V
              (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
              (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))))) ∧
          IsHochCoboundary K A V ρ dObs) ∧
    -- Part 5: Separable/semisimple vanishing (H^n = 0 for all n ≥ 1)
    (∀ (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V),
      SepIdempotent K A →
        ∀ (n : Nat) (f : HochCochain K A V (n + 1)),
          IsHochCocycle K A V ρ f → IsHochCoboundary K A V ρ f) ∧
    -- Part 6: Non-semisimple witness K[x]/(x^2) with nontrivial H^1 and non-vanishing H^2 obstruction
    (∀ (K : CRing), K.one ≠ K.zero →
      ∃ ρ1 : HochCochain K (dualNumAlg K) (selfMod K) 1,
        IsFirstOrderDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
        ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
        ∃ obs : HochCochain K (dualNumAlg K) (selfMod K) 2,
          (∀ a, obs.fn a =
            linComp K (selfMod K) (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))) ∧
          IsHochCocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs ∧
          ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs) := by
  sorry

end OMA.S_mo_108790
