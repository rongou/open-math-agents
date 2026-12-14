import Mathlib.Logic.Equiv.Defs

/-!
# MO-158205: Unparameterized chains and singular homology

This formalizes the mathematical answer to MathOverflow 158205 (John Pardon):
Can we use unparameterized chains (identifying a singular simplex `σ : Δⁿ → X`
with `σ ∘ a` for automorphisms `a ∈ Aut(Δⁿ) = S_{n+1}`) to calculate singular homology?

We work over symmetric simplicial sets (contravariant functors from nonempty finite
sets `Fin (n + 1)` and all functions to `Type`, which includes the singular simplicial
set `Sing(T)` of every topological space `T` with `Aut(Δⁿ) = S_{n+1}` acting by
permuting vertices) and any field `k` of characteristic `0` (such as `ℚ`), proving both:
1. **Positive result (oriented unparameterized chains)**: Passing to the quotient
   `C_*^{alt}(X; k)` where `σ ∘ π = sgn(π) · σ` for all `π ∈ S_{n+1}` (in particular
   identifying `σ ∘ π = σ` for all orientation-preserving automorphisms `π ∈ A_{n+1}`)
   yields a chain complex whose canonical quotient map `q : C_*(X; k) → C_*^{alt}(X; k)`
   is a chain homotopy equivalence and induces a bijection on homology in every degree.
2. **Obstruction (unoriented quotient)**: Without the orientation sign, identifying
   `σ ∘ τ = σ` for the orientation-reversing automorphism `τ = swap(0, 1) ∈ S₂` is
   incompatible with the boundary operator: for any `1`-simplex `σ` with distinct
   endpoints `d₀(σ) ≠ d₁(σ)`, `∂₁(σ - σ ∘ τ) ≠ 0`.
-/

namespace OMA.S_mo_158205

/-- A field structure in `Type 0`. -/
structure FieldStruct where
  Carrier : Type 0
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

/-- Embedding of `Nat` into a field `k`. -/
def fieldOfNat (k : FieldStruct) : Nat → k.Carrier
  | 0 => k.zero
  | n + 1 => k.add (fieldOfNat k n) k.one

/-- Characteristic zero condition on a field `k`. -/
def IsCharZero (k : FieldStruct) : Prop :=
  ∀ n : Nat, 0 < n → fieldOfNat k n ≠ k.zero

/-- A `k`-vector space in `Type 0`. -/
structure KVec (k : FieldStruct) where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (k.add c d) x = add (smul c x) (smul d x)
  smul_smul : ∀ c d x, smul (k.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul k.one x = x

/-- A `k`-linear map between `k`-vector spaces. -/
structure LinMap {k : FieldStruct} (V W : KVec k) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (V.neg x) = W.neg (toFun x)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)

/-- Finite sum indexed by `Fin n` in a `k`-vector space. -/
def finSum {k : FieldStruct} (V : KVec k) : ∀ {n : Nat}, (Fin n → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | _ + 1, f => V.add (f 0) (finSum V (fun i => f i.succ))

/-- Order-preserving face inclusion `δ_i : Fin n → Fin (n + 1)` skipping `i`. -/
def faceMap {n : Nat} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < i.val then
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Alternating sign `(-1)^m` in a field `k`. -/
def signK (k : FieldStruct) (m : Nat) : k.Carrier :=
  if m % 2 = 0 then k.one else k.neg k.one

/-- Count of indices `j : Fin n` satisfying a Boolean predicate. -/
def finCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p 0 then 1 else 0) + finCount (fun i => p i.succ)

/-- Number of inversions `i < j` with `π(j) < π(i)` of a permutation `π : Fin n ≃ Fin n`. -/
def invCount {n : Nat} (π : Fin n ≃ Fin n) : Nat :=
  (List.finRange n).foldl
      (fun acc i => acc + finCount (fun j : Fin n => decide (i.val < j.val ∧ (π j).val < (π i).val)))
      0

/-- Sign of a permutation `π : Fin n ≃ Fin n` in a field `k`. -/
def permSignK (k : FieldStruct) {n : Nat} (π : Fin n ≃ Fin n) : k.Carrier :=
  signK k (invCount π)

/-- Swap of `0` and `1` in `Fin 2`. -/
def swapTwo : Fin 2 ≃ Fin 2 where
  toFun i := if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun i := if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv i := by
    rcases i with ⟨_ | _ | m, hm⟩
    · rfl
    · rfl
    · omega
  right_inv i := by
    rcases i with ⟨_ | _ | m, hm⟩
    · rfl
    · rfl
    · omega

/-- A symmetric simplicial set: a contravariant functor from nonempty finite sets
`Fin (n + 1)` and all functions to `Type 0`. -/
structure SymSimplicialSet where
  obj : Nat → Type 0
  map : ∀ {m n : Nat}, (Fin (m + 1) → Fin (n + 1)) → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map id x = x
  map_comp : ∀ {k m n : Nat} (g : Fin (m + 1) → Fin (n + 1))
    (f : Fin (k + 1) → Fin (m + 1)) (x : obj n),
    map (g ∘ f) x = map f (map g x)

/-- A non-negatively graded chain complex of `k`-vector spaces. -/
structure ChainComplex (k : FieldStruct) where
  obj : Nat → KVec k
  d : ∀ n : Nat, LinMap (obj (n + 1)) (obj n)
  d_comp_d : ∀ (n : Nat) (x : (obj (n + 2)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- A chain map between chain complexes. -/
structure ChainMap {k : FieldStruct} (C D : ChainComplex k) where
  f : ∀ n : Nat, LinMap (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Identity chain map. -/
def idChainMap {k : FieldStruct} (C : ChainComplex k) : ChainMap C C where
  f _ :=
    { toFun := id
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl
      map_smul := fun _ _ => rfl }
  comm _ _ := rfl

/-- Composition of chain maps. -/
def compChainMap {k : FieldStruct} {C D E : ChainComplex k}
    (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E where
  f n :=
    { toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
      map_zero := by rw [(f.f n).map_zero, (g.f n).map_zero]
      map_add := fun x y => by rw [(f.f n).map_add, (g.f n).map_add]
      map_neg := fun x => by rw [(f.f n).map_neg, (g.f n).map_neg]
      map_smul := fun c x => by rw [(f.f n).map_smul, (g.f n).map_smul] }
  comm n x := by rw [g.comm, f.comm]

/-- A chain homotopy between two chain maps `f` and `g` (`∂ h + h ∂ = f - g`). -/
structure ChainHomotopy {k : FieldStruct} {C D : ChainComplex k} (f g : ChainMap C D) where
  h : ∀ n : Nat, LinMap (C.obj n) (D.obj (n + 1))
  homotopy_zero : ∀ x : (C.obj 0).Carrier,
    (D.d 0).toFun ((h 0).toFun x) =
      (D.obj 0).add ((f.f 0).toFun x) ((D.obj 0).neg ((g.f 0).toFun x))
  homotopy_succ : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.obj (n + 1)).add ((D.d (n + 1)).toFun ((h (n + 1)).toFun x))
      ((h n).toFun ((C.d n).toFun x)) =
      (D.obj (n + 1)).add ((f.f (n + 1)).toFun x) ((D.obj (n + 1)).neg ((g.f (n + 1)).toFun x))

/-- `f` and `g` form a chain homotopy equivalence. -/
def IsChainHomotopyEquiv {k : FieldStruct} {C D : ChainComplex k}
    (f : ChainMap C D) (g : ChainMap D C) : Prop :=
  Nonempty (ChainHomotopy (compChainMap g f) (idChainMap C)) ∧
  Nonempty (ChainHomotopy (compChainMap f g) (idChainMap D))

/-- Cycles in degree `n` of a chain complex `C`. -/
def Cycle {k : FieldStruct} (C : ChainComplex k) : Nat → Type 0
  | 0 => (C.obj 0).Carrier
  | n + 1 => { x : (C.obj (n + 1)).Carrier // (C.d n).toFun x = (C.obj n).zero }

/-- Underlying chain of a cycle. -/
def cycleVal {k : FieldStruct} {C : ChainComplex k} : ∀ {n : Nat}, Cycle C n → (C.obj n).Carrier
  | 0, x => x
  | _ + 1, x => x.1

/-- Two `n`-cycles are homologous if their difference is a boundary. -/
def Homologous {k : FieldStruct} (C : ChainComplex k) (n : Nat) (x y : Cycle C n) : Prop :=
  ∃ b : (C.obj (n + 1)).Carrier,
    (C.d n).toFun b = (C.obj n).add (cycleVal x) ((C.obj n).neg (cycleVal y))

/-- Degree-`n` homology of `C`. -/
def Homology {k : FieldStruct} (C : ChainComplex k) (n : Nat) : Type 0 :=
  Quot (Homologous C n)

/-- Map on cycles induced by a chain map. -/
def cycleMap {k : FieldStruct} {C D : ChainComplex k} (f : ChainMap C D) :
    ∀ n : Nat, Cycle C n → Cycle D n
  | 0, x => (f.f 0).toFun x
  | n + 1, ⟨x, hx⟩ => ⟨(f.f (n + 1)).toFun x, by rw [f.comm, hx, (f.f n).map_zero]⟩

/-- Map on homology induced by a chain map. -/
def inducedHomologyMap {k : FieldStruct} {C D : ChainComplex k} (f : ChainMap C D) (n : Nat) :
    Homology C n → Homology D n :=
  Quot.lift (fun x => Quot.mk _ (cycleMap f n x)) (fun x y ⟨b, hb⟩ =>
    Quot.sound ⟨(f.f (n + 1)).toFun b, by
      cases n with
      | zero =>
        change (D.d 0).toFun ((f.f 1).toFun b) =
          (D.obj 0).add ((f.f 0).toFun x) ((D.obj 0).neg ((f.f 0).toFun y))
        rw [f.comm, hb, (f.f 0).map_add, (f.f 0).map_neg]; rfl
      | succ n =>
        change (D.d (n + 1)).toFun ((f.f (n + 2)).toFun b) =
          (D.obj (n + 1)).add ((f.f (n + 1)).toFun x.1) ((D.obj (n + 1)).neg ((f.f (n + 1)).toFun y.1))
        rw [f.comm, hb, (f.f (n + 1)).map_add, (f.f (n + 1)).map_neg]; rfl⟩)

/-- Specification that `(C, single)` is the standard parameterized simplicial/singular
chain complex of `X` over `k`. -/
def IsSingChainComplex {k : FieldStruct} (X : SymSimplicialSet) (C : ChainComplex k)
    (single : ∀ n : Nat, X.obj n → (C.obj n).Carrier) : Prop :=
  (∀ (n : Nat) (V : KVec k) (φ : X.obj n → V.Carrier),
    ∃! L : LinMap (C.obj n) V, ∀ σ : X.obj n, L.toFun (single n σ) = φ σ) ∧
  (∀ (n : Nat) (σ : X.obj (n + 1)),
    (C.d n).toFun (single (n + 1) σ) =
      finSum (C.obj n) (fun i : Fin (n + 2) =>
        (C.obj n).smul (signK k i.val) (single n (X.map (faceMap i) σ))))

/-- Specification that `q : C → A` is the oriented unparameterized quotient of `(C, single)`,
identifying `σ ∘ π` with `sgn(π) · σ` for every `π ∈ Aut(Δⁿ) = S_{n+1}` (hence `σ ∘ π = σ`
for every orientation-preserving automorphism). -/
def IsOrientedUnparamQuot {k : FieldStruct} (X : SymSimplicialSet) (C A : ChainComplex k)
    (q : ChainMap C A) (single : ∀ n : Nat, X.obj n → (C.obj n).Carrier) : Prop :=
  (∀ (n : Nat) (σ : X.obj n) (π : Fin (n + 1) ≃ Fin (n + 1)),
    (q.f n).toFun (single n (X.map π σ)) =
      (A.obj n).smul (permSignK k π) ((q.f n).toFun (single n σ))) ∧
  (∀ (n : Nat) (V : KVec k) (L : LinMap (C.obj n) V),
    (∀ (σ : X.obj n) (π : Fin (n + 1) ≃ Fin (n + 1)),
      L.toFun (single n (X.map π σ)) = V.smul (permSignK k π) (L.toFun (single n σ))) →
    ∃! M : LinMap (A.obj n) V, ∀ x : (C.obj n).Carrier, M.toFun ((q.f n).toFun x) = L.toFun x)

/-- Main theorem for MO-158205:
Over any field `k` of characteristic `0` (such as `ℚ`):
1. For every symmetric simplicial set `X`, the oriented unparameterized chain complex
   `A = C_*^{alt}(X; k)` exists, and the canonical quotient map `q : C_*(X; k) → A`
   is a chain homotopy equivalence inducing a bijection on homology in every degree.
2. Without orientation signs, the boundary map fails to annihilate `σ - σ ∘ swap(0, 1)`
   for any `1`-simplex `σ` with distinct endpoints, so the naive unoriented quotient
   does not inherit the boundary operator. -/
theorem main :
    ∀ (k : FieldStruct), IsCharZero k →
      (∀ X : SymSimplicialSet,
        ∃ (C A : ChainComplex k) (single : ∀ n : Nat, X.obj n → (C.obj n).Carrier)
          (q : ChainMap C A) (g : ChainMap A C),
          IsSingChainComplex X C single ∧
          IsOrientedUnparamQuot X C A q single ∧
          IsChainHomotopyEquiv q g ∧
          ∀ n : Nat, Function.Bijective (inducedHomologyMap q n)) ∧
      (∀ (X : SymSimplicialSet) (σ : X.obj 1),
        X.map (faceMap (0 : Fin 2)) σ ≠ X.map (faceMap (1 : Fin 2)) σ →
        ∀ (C : ChainComplex k) (single : ∀ n : Nat, X.obj n → (C.obj n).Carrier),
          IsSingChainComplex X C single →
          (C.d 0).toFun ((C.obj 1).add (single 1 σ)
            ((C.obj 1).neg (single 1 (X.map swapTwo σ)))) ≠ (C.obj 0).zero) := by
  sorry

end OMA.S_mo_158205
