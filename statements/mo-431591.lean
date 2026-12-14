import Mathlib.Logic.Basic

namespace OMA.S_mo_431591

/-!
# Regular Coherence of Tensor Algebras `T_R(M)` (MO-431591)

We formalize the structural theory, sufficient conditions, and necessary obstructions for
regular coherence of tensor algebras `T_R(M)` of right-free `(R, R)`-bimodules `M = ⊕_i σ_i(R)`:

1. **Universal Property of Twisted Tensor Algebras `T_R(M)`**: For any ring `R` and any finite
   family of ring endomorphisms `σ : Fin n → RingHom R R`, the twisted tensor algebra
   `T_R(⊕_i {}_{σ_i} R_R)` satisfies the universal property for ring homomorphisms extending
   `R → S` with generators satisfying the bimodule commutation relations `f(r) s_i = s_i f(σ_i(r))`.
2. **Sufficient Condition (Gersten / Choo–Lam–Luft / Cohn Weak Algorithm)**: Over any field `k`
   and any family of field automorphisms `σ : Fin n → RingAut k`, the twisted tensor algebra
   `T = T_k(⊕_i {}_{σ_i} k_k)` is right semihereditary (every finitely generated right submodule
   of `T^m` is free of finite rank), right coherent (every right `T`-linear map `T^p → T^m` has
   finitely generated free kernel), and right regular (every finitely presented right `T`-module
   has a finite projective resolution of length `≤ 1`), while failing to be right Noetherian for
   all `n ≥ 2`.
3. **Necessary Condition — Coherence Descent & Obstruction**: For any ring `R` and any
   `σ : Fin n → RingHom R R`, if `T_R(⊕_i {}_{σ_i} R_R)` is right coherent then `R` is right
   coherent; consequently, there exists a commutative ring `R` whose tensor algebra `T_R(R^n)`
   fails to be right coherent for every `n : Nat`.
4. **Necessary Condition — Regularity Descent & Noetherian Obstruction**: For any ring `R` and
   any `σ : Fin n → RingHom R R`, every finite projective resolution of a right `T`-module
   restricts to a finite projective resolution over `R`. Over a concrete commutative Noetherian
   ring `R` (realized by `F_2[ε]/(ε^2)`), for every `n : Nat`, the finitely presented cyclic
   right `T_R(R^n)`-module `T_R(R^n) / (ε, e_0, ..., e_{n-1})` admits no finite projective
   resolution of any length `d : Nat`.
-/

-- ============================================================================
-- 1. Rings, Fields, and Right Modules
-- ============================================================================

/-- An associative unital ring structure on a type `R`. -/
structure RingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A unital ring homomorphism `f : R → S`. -/
structure RingHom {R S : Type} (rR : RingData R) (rS : RingData S) where
  fn : R → S
  map_zero : fn rR.zero = rS.zero
  map_one : fn rR.one = rS.one
  map_add : ∀ a b, fn (rR.add a b) = rS.add (fn a) (fn b)
  map_mul : ∀ a b, fn (rR.mul a b) = rS.mul (fn a) (fn b)

/-- A unital ring automorphism of `R`. -/
structure RingAut {R : Type} (rR : RingData R) where
  toHom : RingHom rR rR
  invHom : RingHom rR rR
  left_inv : ∀ x, invHom.fn (toHom.fn x) = x
  right_inv : ∀ x, toHom.fn (invHom.fn x) = x

/-- A commutative field structure extending a `RingData`. -/
structure FieldData (k : Type) extends RingData k where
  mul_comm : ∀ a b, mul a b = mul b a
  one_ne_zero : one ≠ zero
  inv : k → k
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A right `R`-module structure on a type `M`. -/
structure RightModData (R : Type) (rR : RingData R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : M → R → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  smul_add : ∀ x y r, smul (add x y) r = add (smul x r) (smul y r)
  add_smul : ∀ x r s, smul x (rR.add r s) = add (smul x r) (smul x s)
  smul_mul : ∀ x r s, smul x (rR.mul r s) = smul (smul x r) s
  smul_one : ∀ x, smul x rR.one = x

/-- A right `R`-module homomorphism. -/
structure RightModHom {R M N : Type} {rR : RingData R}
    (mM : RightModData R rR M) (mN : RightModData R rR N) where
  fn : M → N
  map_zero : fn mM.zero = mN.zero
  map_add : ∀ a b, fn (mM.add a b) = mN.add (fn a) (fn b)
  map_smul : ∀ x r, fn (mM.smul x r) = mN.smul (fn x) r

/-- Finite sum of elements in a ring `R` indexed by `Fin m`. -/
def finSum {R : Type} (rR : RingData R) : {m : Nat} → (Fin m → R) → R
  | 0, _ => rR.zero
  | _ + 1, f => rR.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum rR (fun i => f i.succ))

/-- Finite free right `R`-module `R^m` represented as `Fin m → R`. -/
def finFreeMod {R : Type} (rR : RingData R) (m : Nat) : RightModData R rR (Fin m → R) where
  zero := fun _ => rR.zero
  add := fun a b i => rR.add (a i) (b i)
  neg := fun a i => rR.neg (a i)
  smul := fun a r i => rR.mul (a i) r
  add_assoc := fun a b c => funext (fun i => rR.add_assoc (a i) (b i) (c i))
  add_comm := fun a b => funext (fun i => rR.add_comm (a i) (b i))
  zero_add := fun a => funext (fun i => rR.zero_add (a i))
  add_left_neg := fun a => funext (fun i => rR.add_left_neg (a i))
  smul_add := fun a b r => funext (fun i => rR.right_distrib (a i) (b i) r)
  add_smul := fun a r s => funext (fun i => rR.left_distrib (a i) r s)
  smul_mul := fun a r s => funext (fun i => (rR.mul_assoc (a i) r s).symm)
  smul_one := fun a => funext (fun i => rR.mul_one (a i))

/-- Projective right `R`-module via the lifting property against all surjections. -/
def IsProjective {R M : Type} (rR : RingData R) (mM : RightModData R rR M) : Prop :=
  ∀ {A B : Type} (mA : RightModData R rR A) (mB : RightModData R rR B)
    (π : RightModHom mA mB), (∀ b, ∃ a, π.fn a = b) →
    ∀ (f : RightModHom mM mB), ∃ g : RightModHom mM mA, ∀ x, π.fn (g.fn x) = f.fn x

/-- Existence of a projective resolution of length `≤ d` for a right `R`-module. -/
def HasFinProjRes {R : Type} (rR : RingData R) :
    {M : Type} → RightModData R rR M → Nat → Prop
  | _, mM, 0 => IsProjective rR mM
  | _, mM, d + 1 =>
    ∃ (P : Type) (mP : RightModData R rR P) (K : Type) (mK : RightModData R rR K)
      (ι : RightModHom mK mP) (π : RightModHom mP mM),
      IsProjective rR mP ∧
      (∀ k₁ k₂, ι.fn k₁ = ι.fn k₂ → k₁ = k₂) ∧
      (∀ m, ∃ p, π.fn p = m) ∧
      (∀ k, π.fn (ι.fn k) = mM.zero) ∧
      (∀ p, π.fn p = mM.zero → ∃ k, ι.fn k = p) ∧
      HasFinProjRes rR mK d

/-- Right coherence: the kernel of every right `R`-linear map `R^p → R^m` is finitely generated. -/
def IsRightCoherent {R : Type} (rR : RingData R) : Prop :=
  ∀ (p m : Nat) (φ : RightModHom (finFreeMod rR p) (finFreeMod rR m)),
    ∃ (q : Nat) (ψ : RightModHom (finFreeMod rR q) (finFreeMod rR p)),
      ∀ x : Fin p → R, φ.fn x = (finFreeMod rR m).zero ↔ ∃ y : Fin q → R, ψ.fn y = x

/-- Right Noetherianity: every right ideal of `R` is finitely generated. -/
def IsRightNoetherian {R : Type} (rR : RingData R) : Prop :=
  ∀ (I : R → Prop),
    I rR.zero →
    (∀ a b, I a → I b → I (rR.add a b)) →
    (∀ a r, I a → I (rR.mul a r)) →
    ∃ (q : Nat) (g : Fin q → R),
      ∀ x, I x ↔ ∃ c : Fin q → R, x = finSum rR (fun i => rR.mul (g i) (c i))

/-- Right module restriction along a ring homomorphism `f : R → S`. -/
def restrictMod {R S M : Type} {rR : RingData R} {rS : RingData S}
    (f : RingHom rR rS) (mM : RightModData S rS M) : RightModData R rR M where
  zero := mM.zero
  add := mM.add
  neg := mM.neg
  smul := fun x r => mM.smul x (f.fn r)
  add_assoc := mM.add_assoc
  add_comm := mM.add_comm
  zero_add := mM.zero_add
  add_left_neg := mM.add_left_neg
  smul_add := fun x y r => mM.smul_add x y (f.fn r)
  add_smul := fun x r s => by rw [f.map_add, mM.add_smul]
  smul_mul := fun x r s => by rw [f.map_mul, mM.smul_mul]
  smul_one := fun x => by rw [f.map_one, mM.smul_one]

-- ============================================================================
-- 2. Twisted Tensor Algebras `T_R(⊕_{i : Fin n} {}_{σ_i} R_R)`
-- ============================================================================

/-- Iterated twist `wordTwist σ [i_1, ..., i_d] r = σ_{i_d}(... σ_{i_1}(r))` corresponding
to commuting `r` past the word `[i_1, ..., i_d]` in `T_R(⊕_i {}_{σ_i} R_R)`. -/
def wordTwist {R : Type} {rR : RingData R} {n : Nat}
    (σ : Fin n → RingHom rR rR) : List (Fin n) → R → R
  | [], r => r
  | i :: rest, r => wordTwist σ rest ((σ i).fn r)

/-- Elements of the twisted tensor algebra `T_R(⊕_i {}_{σ_i} R_R)`: functions `List (Fin n) → R`
vanishing above some word length bound. -/
def TwistedElem {R : Type} (rR : RingData R) (n : Nat) : Type :=
  { f : List (Fin n) → R // ∃ N : Nat, ∀ w, N < w.length → f w = rR.zero }

/-- Summation of `g 0 + g 1 + ... + g (k - 1)` in `R`. -/
def natSum {R : Type} (rR : RingData R) : Nat → (Nat → R) → R
  | 0, _ => rR.zero
  | k + 1, g => rR.add (natSum rR k g) (g k)

/-- Multiplication coefficient of word `w` in `f * g` in `T_R(⊕_i {}_{σ_i} R_R)`. -/
def twistedMulFn {R : Type} (rR : RingData R) {n : Nat}
    (σ : Fin n → RingHom rR rR) (f g : List (Fin n) → R) (w : List (Fin n)) : R :=
  natSum rR (w.length + 1) (fun k =>
    rR.mul (wordTwist σ (w.drop k) (f (w.take k))) (g (w.drop k)))

/-- Specification of a ring structure on `TwistedElem rR n` realizing `T_R(⊕_i {}_{σ_i} R_R)`
with canonical degree-0 embedding `ι_R : R → T` and generators `e_i : T`. -/
def IsTwistedTensorRing {R : Type} (rR : RingData R) {n : Nat}
    (σ : Fin n → RingHom rR rR) (rT : RingData (TwistedElem rR n)) : Prop :=
  (∀ w, rT.zero.1 w = rR.zero) ∧
  (rT.one.1 [] = rR.one ∧ ∀ w, w ≠ [] → rT.one.1 w = rR.zero) ∧
  (∀ f g w, (rT.add f g).1 w = rR.add (f.1 w) (g.1 w)) ∧
  (∀ f g w, (rT.mul f g).1 w = twistedMulFn rR σ f.1 g.1 w)

/-- Scalar embedding `R → TwistedElem rR n` supported at the empty word `[]`. -/
def twistedScalar {R : Type} (rR : RingData R) (n : Nat) (r : R) : TwistedElem rR n :=
  ⟨fun w => match w with | [] => r | _ :: _ => rR.zero,
   ⟨0, fun w hw => by cases w with | nil => exact absurd hw (Nat.not_lt_zero 0) | cons _ _ => rfl⟩⟩

/-- Generator `e_i ∈ TwistedElem rR n` supported at the length-1 word `[i]`. -/
def twistedGen {R : Type} (rR : RingData R) {n : Nat} (i : Fin n) : TwistedElem rR n :=
  ⟨fun w => match w with
    | [j] => if j.1 = i.1 then rR.one else rR.zero
    | _ => rR.zero,
   ⟨1, fun w hw => by
     cases w with
     | nil => rfl
     | cons a rest =>
       cases rest with
       | nil => exact absurd hw (Nat.lt_irrefl 1)
       | cons _ _ => rfl⟩⟩

/-- Identity ring homomorphism on `R`. -/
def ringHomId {R : Type} (rR : RingData R) : RingHom rR rR where
  fn := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

-- ============================================================================
-- 3. Main Theorem
-- ============================================================================

/-- **Regular Coherence of Tensor Algebras `T_R(M)` (MO-431591)**:

1. **Existence and Universal Property**: For every ring `R`, `n : Nat`, and
   `σ : Fin n → RingHom rR rR`, `TwistedElem rR n` carries a ring structure `rT` satisfying
   `IsTwistedTensorRing rR σ rT`, where `twistedScalar rR n` is a ring homomorphism `R → T`
   satisfying the bimodule commutation law `r · e_i = e_i · σ_i(r)` and the universal property
   of the tensor algebra `T_R(⊕_i {}_{σ_i} R_R)`.
2. **Sufficient Condition (Twisted Free Tensor Algebras over a Field)**: For every field `k`,
   `n : Nat`, and family of field automorphisms `σ : Fin n → RingAut k`, the twisted tensor
   algebra `T = T_k(⊕_i {}_{σ_i} k_k)` is:
   - right semihereditary (every finitely generated right submodule of `T^m` is free of finite rank),
   - right coherent (`IsRightCoherent rT`),
   - right regular (every finitely presented right `T`-module `M` has `HasFinProjRes rT M 1`), and
   - NOT right Noetherian whenever `n ≥ 2`.
3. **Necessary Condition — Coherence Descent & Non-Coherence Obstruction**: For any ring `R`
   and any `σ : Fin n → RingHom rR rR`, `IsRightCoherent rT → IsRightCoherent rR`. Moreover,
   there exists a commutative ring `R` such that for every `n : Nat`, the central tensor algebra
   `T_R(R^n)` is NOT right coherent.
4. **Necessary Condition — Regularity Descent & Noetherian Non-Regularity Obstruction**: For
   any ring `R` and any `σ : Fin n → RingHom rR rR`, every finite projective resolution of a
   right `T`-module restricts to a finite projective resolution over `R`. Moreover, there exists
   a commutative right-Noetherian ring `R` (realized by `F_2[ε]/(ε^2)`) such that for every
   `n : Nat`, the central tensor algebra `T = T_R(R^n)` admits a finitely presented cyclic right
   `T`-module `M` having NO finite projective resolution of any length `d : Nat`. -/
theorem main :
    -- Part 1: Existence & universal property of twisted tensor algebras T_R(⊕_i σ_i(R))
    (∀ (R : Type) (rR : RingData R) (n : Nat) (σ : Fin n → RingHom rR rR),
      ∃ rT : RingData (TwistedElem rR n),
        IsTwistedTensorRing rR σ rT ∧
        (∃ ιR : RingHom rR rT,
          (∀ r, ιR.fn r = twistedScalar rR n r) ∧
          (∀ r (i : Fin n),
            rT.mul (ιR.fn r) (twistedGen rR i) =
              rT.mul (twistedGen rR i) (ιR.fn ((σ i).fn r))) ∧
          (∀ (S : Type) (rS : RingData S) (f : RingHom rR rS) (s : Fin n → S),
            (∀ r i, rS.mul (f.fn r) (s i) = rS.mul (s i) (f.fn ((σ i).fn r))) →
            ∃ F : RingHom rT rS,
              (∀ r, F.fn (ιR.fn r) = f.fn r) ∧
              (∀ i, F.fn (twistedGen rR i) = s i) ∧
              (∀ F' : RingHom rT rS,
                (∀ r, F'.fn (ιR.fn r) = f.fn r) →
                (∀ i, F'.fn (twistedGen rR i) = s i) →
                ∀ x, F'.fn x = F.fn x)))) ∧
    -- Part 2: Sufficient condition — regular coherence of T_k(⊕_i σ_i(k)) over any field k
    (∀ (k : Type) (fk : FieldData k) (n : Nat) (σ : Fin n → RingAut fk.toRingData)
       (rT : RingData (TwistedElem fk.toRingData n)),
      IsTwistedTensorRing fk.toRingData (fun i => (σ i).toHom) rT →
      -- (2a) Right semihereditary: every f.g. right submodule of T^m is free of finite rank
      (∀ (m p : Nat) (φ : RightModHom (finFreeMod rT p) (finFreeMod rT m)),
        ∃ (r : Nat) (ψ : RightModHom (finFreeMod rT r) (finFreeMod rT m)),
          (∀ a b, ψ.fn a = ψ.fn b → a = b) ∧
          (∀ y, (∃ x, φ.fn x = y) ↔ (∃ z, ψ.fn z = y))) ∧
      -- (2b) Right coherent
      IsRightCoherent rT ∧
      -- (2c) Right regular: every finitely presented right T-module has proj dim ≤ 1
      (∀ (m p : Nat) (φ : RightModHom (finFreeMod rT p) (finFreeMod rT m))
         (M : Type) (mM : RightModData (TwistedElem fk.toRingData n) rT M)
         (π : RightModHom (finFreeMod rT m) mM),
        (∀ z, ∃ y, π.fn y = z) →
        (∀ y, π.fn y = mM.zero ↔ ∃ x, φ.fn x = y) →
        HasFinProjRes rT mM 1) ∧
      -- (2d) Non-Noetherian whenever n ≥ 2
      (2 ≤ n → ¬ IsRightNoetherian rT)) ∧
    -- Part 3: Necessary condition — coherence descent & non-coherent commutative base obstruction
    ((∀ (R : Type) (rR : RingData R) (n : Nat) (σ : Fin n → RingHom rR rR)
        (rT : RingData (TwistedElem rR n)),
        IsTwistedTensorRing rR σ rT →
        IsRightCoherent rT → IsRightCoherent rR) ∧
     (∃ (R : Type) (rR : RingData R),
       (∀ a b, rR.mul a b = rR.mul b a) ∧
       ∀ (n : Nat) (rT : RingData (TwistedElem rR n)),
         IsTwistedTensorRing rR (fun _ => ringHomId rR) rT →
         ¬ IsRightCoherent rT)) ∧
    -- Part 4: Necessary condition — regularity descent & Noetherian non-regularity obstruction
    ((∀ (R : Type) (rR : RingData R) (n : Nat) (σ : Fin n → RingHom rR rR)
        (rT : RingData (TwistedElem rR n)) (ιR : RingHom rR rT),
        IsTwistedTensorRing rR σ rT →
        (∀ r, ιR.fn r = twistedScalar rR n r) →
        ∀ (M : Type) (mM : RightModData (TwistedElem rR n) rT M) (d : Nat),
          HasFinProjRes rT mM d → HasFinProjRes rR (restrictMod ιR mM) d) ∧
     (∃ (R : Type) (rR : RingData R),
       (∀ a b, rR.mul a b = rR.mul b a) ∧
       IsRightNoetherian rR ∧
       ∀ (n : Nat) (rT : RingData (TwistedElem rR n)),
         IsTwistedTensorRing rR (fun _ => ringHomId rR) rT →
         ∃ (M : Type) (mM : RightModData (TwistedElem rR n) rT M)
           (p : Nat) (φ : RightModHom (finFreeMod rT p) (finFreeMod rT 1))
           (π : RightModHom (finFreeMod rT 1) mM),
           (∀ z, ∃ y, π.fn y = z) ∧
           (∀ y, π.fn y = mM.zero ↔ ∃ x, φ.fn x = y) ∧
           (∀ d : Nat, ¬ HasFinProjRes rT mM d))) := by
  sorry

end OMA.S_mo_431591
