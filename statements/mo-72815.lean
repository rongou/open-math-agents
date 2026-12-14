import Mathlib.Data.Int.Basic

/-!
# MathOverflow 72815: Equivalence between parabolic bundles and bundles on orbicurves

By the algebraic correspondence of Biswas (1997) and Borne (2007, *Sur les représentations
du groupe fondamental d'une variété privée d'un diviseur à croisements normaux simples*),
vector bundles (and more generally coherent sheaves) on an `N`-th root orbicurve
`√[N]{(X, x)}` are equivalent to parabolic bundles (or parabolic coherent sheaves) with
weights in `(1/N)ℤ` on the coarse moduli curve `X`.

Locally around a point `x ∈ X` with local parameter `t ∈ R = 𝒪_{X,x}`, the `N`-th root cover
is `S = R[u]/(u^N - t)` with `μ_N`-grading `deg(u) = 1 ∈ ℤ/Nℤ`:

1. **Parabolic category `Par_N(R, t)`**: Objects are `N`-tuples of `R`-modules
   `(E_i)_{i ∈ Fin N}` with `R`-linear transition maps `α_i : E_i → E_{i+1 mod N}` whose
   `N`-fold cyclic composition around every index `i` equals multiplication by `t`.
2. **Orbifold / `μ_N`-equivariant category `Orb_N(R, t)`**: Objects are `ℤ/Nℤ`-graded
   `R`-modules `⊕_{i ∈ Fin N} M_i` equipped with a degree-`+1` `R`-linear operator `U`
   (action of `u = t^{1/N}`) satisfying `U^N = t · id`.
3. **Equivalence of categories**: `Par_N(R, t)` and `Orb_N(R, t)` are strictly equivalent
   (isomorphic) categories via `E ↦ (⊕ E_i, U(s)_j = α_{j-1}(s_{j-1}))` and weight-space
   extraction `α_i(x) = U(ι_i(x))_{i+1}`, preserving identities and composition.
4. **Pullback and orbifold twists**: Every `R`-module `E` admits a canonical trivial parabolic
   structure whose corresponding `μ_N`-equivariant module on `R[u]/(u^N - t)` has the explicit
   action `U(s_0, ..., s_{N-1}) = (t · s_{N-1}, s_0, ..., s_{N-2})`, and shifting the grading
   by `k ∈ Fin N` produces the twisted parabolic structure `E(k/N · x)`.
-/

namespace OMA.S_mo_72815

/-- A commutative ring presented explicitly. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over an explicit commutative ring `R`. -/
structure RMod (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  smul_zero : ∀ r, smul r zero = zero

/-- An `R`-linear homomorphism between `R`-modules. -/
structure RModHom (R : CommRingData) (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Cyclic successor `(i + 1) mod N` on `Fin N` for `N > 0`. -/
def cycNext {N : Nat} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩

/-- Iterated cyclic shift on `Fin N`, defined by recursion on `k`. -/
def cycShift {N : Nat} (hN : 0 < N) : Nat → Fin N → Fin N
  | 0, i => i
  | k + 1, i => cycNext hN (cycShift hN k i)

/-- The `k`-fold iterate of an endofunction `f : α → α`. -/
def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

/-- Direct sum `⨁_{i ∈ Fin N} E_i` of `N` `R`-modules. -/
def directSum {R : CommRingData} {N : Nat} (E : Fin N → RMod R) : RMod R where
  Carrier := ∀ i : Fin N, (E i).Carrier
  zero := fun i => (E i).zero
  add s₁ s₂ := fun i => (E i).add (s₁ i) (s₂ i)
  neg s := fun i => (E i).neg (s i)
  smul r s := fun i => (E i).smul r (s i)
  add_assoc a b c := funext (fun i => (E i).add_assoc (a i) (b i) (c i))
  add_comm a b := funext (fun i => (E i).add_comm (a i) (b i))
  zero_add a := funext (fun i => (E i).zero_add (a i))
  add_neg a := funext (fun i => (E i).add_neg (a i))
  smul_add r a b := funext (fun i => (E i).smul_add r (a i) (b i))
  add_smul r s a := funext (fun i => (E i).add_smul r s (a i))
  mul_smul r s a := funext (fun i => (E i).mul_smul r s (a i))
  one_smul a := funext (fun i => (E i).one_smul (a i))
  smul_zero r := funext (fun i => (E i).smul_zero r)

/-- Canonical inclusion of the `i`-th summand `E_i ↪ ⨁_j E_j`. -/
def embed {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (x : (E i).Carrier) : (directSum E).Carrier :=
  fun j => if h : i = j then h ▸ x else (E j).zero

/-- The `k`-step parabolic composition along transition maps `α_i : E_i → E_{i+1}`. -/
def parIter {R : CommRingData} {N : Nat} (hN : 0 < N) (E : Fin N → RMod R)
    (trans : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i))) :
    (k : Nat) → (i : Fin N) → (E i).Carrier → (E (cycShift hN k i)).Carrier
  | 0, _, x => x
  | k + 1, i, x => (trans (cycShift hN k i)).toFun (parIter hN E trans k i x)

/--
An object of `Par_N(R, t)`: a parabolic `R`-module with weights in `(1/N)ℤ`
at a divisor defined by `t ∈ R`, i.e., `E_0 → E_1 → ⋯ → E_{N-1} → E_0` whose
`N`-step cycle starting at every `i` equals multiplication by `t`.
-/
structure ParObj (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N) where
  piece : Fin N → RMod R
  trans : ∀ i : Fin N, RModHom R (piece i) (piece (cycNext hN i))
  cycle_eq_t : ∀ (i : Fin N) (x : (piece i).Carrier) (h : cycShift hN N i = i),
    h ▸ parIter hN piece trans N i x = (piece i).smul t x

/-- A morphism in `Par_N(R, t)`. -/
structure ParHom {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P Q : ParObj R t hN) where
  comp : ∀ i : Fin N, RModHom R (P.piece i) (Q.piece i)
  comm : ∀ (i : Fin N) (x : (P.piece i).Carrier),
    (comp (cycNext hN i)).toFun ((P.trans i).toFun x) =
    (Q.trans i).toFun ((comp i).toFun x)

/--
An object of `Orb_N(R, t)`: a `ℤ/Nℤ`-graded `R[u]/(u^N - t)`-module, modeling a
`μ_N`-equivariant sheaf on the `N`-th root cover `Spec(R[u]/(u^N - t)) / μ_N`.
-/
structure OrbObj (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N) where
  piece : Fin N → RMod R
  uOp : RModHom R (directSum piece) (directSum piece)
  uOp_deg1 : ∀ (i : Fin N) (x : (piece i).Carrier) (j : Fin N),
    j ≠ cycNext hN i → uOp.toFun (embed piece i x) j = (piece j).zero
  uOp_pow_N : ∀ s : (directSum piece).Carrier,
    iterFun uOp.toFun N s = fun i => (piece i).smul t (s i)

/-- A `μ_N`-equivariant `R[u]/(u^N - t)`-linear morphism in `Orb_N(R, t)`. -/
structure OrbHom {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A B : OrbObj R t hN) where
  comp : ∀ i : Fin N, RModHom R (A.piece i) (B.piece i)
  comm_u : ∀ (s : (directSum A.piece).Carrier) (j : Fin N),
    (comp j).toFun (A.uOp.toFun s j) = B.uOp.toFun (fun i => (comp i).toFun (s i)) j

/-- Identity morphism in `Par_N(R, t)`. -/
def parId {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P : ParObj R t hN) : ParHom P P where
  comp _ := { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comm _ _ := rfl

/-- Composition of morphisms in `Par_N(R, t)`. -/
def parComp {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {P Q S : ParObj R t hN} (g : ParHom Q S) (f : ParHom P Q) : ParHom P S where
  comp i := {
    toFun := fun x => (g.comp i).toFun ((f.comp i).toFun x)
    map_zero := by rw [(f.comp i).map_zero, (g.comp i).map_zero]
    map_add := fun x y => by rw [(f.comp i).map_add, (g.comp i).map_add]
    map_smul := fun r x => by rw [(f.comp i).map_smul, (g.comp i).map_smul]
  }
  comm i x := by dsimp only; rw [f.comm i x, g.comm i ((f.comp i).toFun x)]

/-- Identity morphism in `Orb_N(R, t)`. -/
def orbId {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) : OrbHom A A where
  comp _ := { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comm_u _ _ := rfl

/-- Composition of morphisms in `Orb_N(R, t)`. -/
def orbComp {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {A B C : OrbObj R t hN} (g : OrbHom B C) (f : OrbHom A B) : OrbHom A C where
  comp i := {
    toFun := fun x => (g.comp i).toFun ((f.comp i).toFun x)
    map_zero := by rw [(f.comp i).map_zero, (g.comp i).map_zero]
    map_add := fun x y => by rw [(f.comp i).map_add, (g.comp i).map_add]
    map_smul := fun r x => by rw [(f.comp i).map_smul, (g.comp i).map_smul]
  }
  comm_u s j := by
    dsimp only
    rw [f.comm_u s j, g.comm_u (fun i => (f.comp i).toFun (s i)) j]

/--
Main theorem for MathOverflow 72815 (Biswas–Borne equivalence of categories):
For every commutative ring `R`, divisor parameter `t ∈ R`, and root order `N > 0`:
1. **Strict equivalence (isomorphism) of categories** `Par_N(R, t) ≃ Orb_N(R, t)`:
   There exist mutually inverse functors `F : Par_N(R, t) → Orb_N(R, t)` and
   `G : Orb_N(R, t) → Par_N(R, t)` (on both objects and morphisms, preserving identities
   and composition, with `G (F P) = P` and `F (G A) = A`).
2. **Pullback of ordinary bundles**: Every `R`-module `E` admits a canonical parabolic
   object `P` (constant pieces `E`) whose image `F P` in `Orb_N(R, t)` has the explicit
   `t^{1/N}`-action `(U s)_0 = t · s_{N-1}` and `(U s)_{j+1} = s_j`.
3. **Weight-`k/N` orbifold twists**: For every `E : RMod R` and every `k : Fin N`, there
   exists a parabolic object `P_k` (all pieces equal to `E`) whose transition map is
   multiplication by `t` at index `k` and identity at all other indices `i ≠ k`.
-/
theorem main :
    ∀ (R : CommRingData) (t : R.Carrier) (N : Nat) (hN : 0 < N),
    (∃ (F_obj : ParObj R t hN → OrbObj R t hN)
       (G_obj : OrbObj R t hN → ParObj R t hN)
       (F_hom : ∀ {P Q : ParObj R t hN}, ParHom P Q → OrbHom (F_obj P) (F_obj Q))
       (G_hom : ∀ {A B : OrbObj R t hN}, OrbHom A B → ParHom (G_obj A) (G_obj B)),
      (∀ P, G_obj (F_obj P) = P) ∧
      (∀ A, F_obj (G_obj A) = A) ∧
      (∀ P, F_hom (parId P) = orbId (F_obj P)) ∧
      (∀ {P Q S} (g : ParHom Q S) (f : ParHom P Q),
        F_hom (parComp g f) = orbComp (F_hom g) (F_hom f)) ∧
      (∀ A, G_hom (orbId A) = parId (G_obj A)) ∧
      (∀ {A B C} (g : OrbHom B C) (f : OrbHom A B),
        G_hom (orbComp g f) = parComp (G_hom g) (G_hom f)) ∧
      (∀ (P Q : ParObj R t hN) (f₁ f₂ : ParHom P Q), F_hom f₁ = F_hom f₂ → f₁ = f₂) ∧
      (∀ (P Q : ParObj R t hN) (φ : OrbHom (F_obj P) (F_obj Q)),
        ∃ f : ParHom P Q, F_hom f = φ)) ∧
    (∀ (E : RMod R),
      ∃ A : OrbObj R t hN,
        ∃ h : A.piece = (fun _ => E),
          ∀ (s : Fin N → E.Carrier) (j : Fin N),
            (congrArg RMod.Carrier (congrFun h j)) ▸
              (A.uOp.toFun (fun i => (congrArg RMod.Carrier (congrFun h i)).symm ▸ s i) j) =
            if j.val = 0 then E.smul t (s ⟨N - 1, by omega⟩)
            else s ⟨j.val - 1, by omega⟩) ∧
    (∀ (E : RMod R) (k : Fin N),
      ∃ P : ParObj R t hN,
        ∃ h : P.piece = (fun _ => E),
          ∀ (i : Fin N) (x : E.Carrier),
            (congrArg RMod.Carrier (congrFun h (cycNext hN i))) ▸
              (P.trans i).toFun ((congrArg RMod.Carrier (congrFun h i)).symm ▸ x) =
            if i = k then E.smul t x else x) := by
  sorry

end OMA.S_mo_72815
