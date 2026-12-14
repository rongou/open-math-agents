import Mathlib.Logic.Basic

/-!
# Universal non-degenerate map over the space of complete linear maps (MO 44237)

Formalization of the moduli space `M(E, F)` of complete linear maps between
finite-dimensional vector spaces `E, F` and the question of whether there exist
vector bundles `E_cal, F_cal` over `M(E, F)` with a global morphism
`phi : E_cal -> F_cal` coinciding pointwise with the graded nondegenerate map
`oplus f'_i : oplus E'_i -> oplus F'_i`:

1. **Pointwise graded isomorphism**: For any two-step complete linear map
   `(f1, f2)` (a linear map `f1 : E -> F` together with a bijective linear map
   `f2 : Ker f1 -> Coker f1`), `f1` factors canonically through a linear
   bijection `f1' : E / Ker f1 -> Im f1`, yielding a nondegenerate graded
   isomorphism `f1' ⊕ f2 : (E / Ker f1) × Ker f1 ≃ Im f1 × Coker f1`.
2. **Intrinsic projective-scaling obstruction**: In `M(E, F)`, each `f_i` is
   defined only up to an independent nonzero scalar `λ_i ∈ K^x`. At any genuine
   boundary point (`Im f1 ≠ 0` and `Ker f1 ≠ 0`) over any field with
   `λ ≠ 0, 1`, the equivalent representative `(f1, λ • f2)` yields a graded map
   `f1' ⊕ (λ • f2)` that is NOT even a scalar multiple `μ • (f1' ⊕ f2)` of the
   original graded map. Thus `oplus f'_i` is not well-defined as a morphism (or
   even projective morphism) on `M(E, F)` without globally splitting the
   filtration and twisting each summand separately.
3. **Global determinant / Picard obstruction**: Any vector-bundle isomorphism
   `E_cal ≃ F_cal` forces `det(E_cal) = det(F_cal)` in `Pic(M)`. When a
   tautological map `u : E_0 -> F_0` degenerates along a divisor with nonzero
   class `[D] ≠ 0` (`det(F_0) = det(E_0) + [D]`), no global isomorphism
   `E_0 ≃ F_0` exists.
4. **Concrete `n = 2` witness over `F_3`**: Explicit rank-1 complete linear
   map `(f1, f2)` on `F_3^2 -> F_3^2` with `λ = 2 ∈ F_3 \ {0, 1}` witnessing
   both the pointwise graded isomorphism and the scaling obstruction, together
   with the `Pic(P^3) = Z` determinant obstruction `0 ≠ 2`.
-/

namespace OMA.S_mo_44237

/-- Concrete field structure. -/
structure FieldData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Concrete vector space over a concrete field `K`. -/
structure VecSpace (K : FieldData) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ v, add zero v = v
  add_left_neg : ∀ v, add (neg v) v = zero
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b v, smul (K.add a b) v = add (smul a v) (smul b v)
  mul_smul : ∀ a b v, smul (K.mul a b) v = smul a (smul b v)
  one_smul : ∀ v, smul K.one v = v

/-- Concrete linear map between vector spaces over `K`. -/
structure LinMap {K : FieldData} (E F : VecSpace K) where
  fn : E.carrier → F.carrier
  map_zero : fn E.zero = F.zero
  map_add : ∀ u v, fn (E.add u v) = F.add (fn u) (fn v)
  map_smul : ∀ a v, fn (E.smul a v) = F.smul a (fn v)

/-- Kernel equivalence relation `x ~ y <-> f1(x) = f1(y)` on `E`. -/
def KerRel {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F) (x y : E.carrier) : Prop :=
  f1.fn x = f1.fn y

/-- Quotient `E'_1 = E / Ker(f1)`. -/
def Coimage {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F) : Type :=
  Quot (KerRel f1)

/-- Kernel `E_2 = Ker(f1)`. -/
def KerSub {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F) : Type :=
  { x : E.carrier // f1.fn x = F.zero }

/-- Image `F'_1 = Im(f1)`. -/
def ImSub {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F) : Type :=
  { y : F.carrier // ∃ x : E.carrier, f1.fn x = y }

/-- Cokernel relation `y1 ~ y2 <-> ∃ x, y1 - y2 = f1(x)` on `F`. -/
def CokerRel {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F) (y1 y2 : F.carrier) : Prop :=
  ∃ x : E.carrier, F.add y1 (F.neg y2) = f1.fn x

/-- Cokernel `F_2 = F / Im(f1)`. -/
def CokerQuot {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F) : Type :=
  Quot (CokerRel f1)

/-- A two-step complete linear map `(f1, f2)` from `E` to `F`:
    a linear map `f1 : E -> F` together with a linear bijection
    `f2 : Ker(f1) ≃ Coker(f1)` (defined up to independent scalars in `M(E, F)`). -/
structure CompleteMap2 {K : FieldData} (E F : VecSpace K) where
  f1 : LinMap E F
  f2 : KerSub f1 → CokerQuot f1
  f2_inv : CokerQuot f1 → KerSub f1
  f2_left_inv : ∀ x, f2_inv (f2 x) = x
  f2_right_inv : ∀ y, f2 (f2_inv y) = y
  f2_zero : f2 ⟨E.zero, f1.map_zero⟩ = Quot.mk (CokerRel f1) F.zero
  f2_smul : ∀ (a : K.carrier) (x : KerSub f1),
    f2 ⟨E.smul a x.1, by rw [f1.map_smul, x.2]; exact (by
      have h0 : F.smul a F.zero = F.zero := by
        have h1 : F.add (F.smul a F.zero) (F.smul a F.zero) = F.smul a F.zero := by
          rw [← F.smul_add, F.zero_add]
        have h2 := congrArg (F.add (F.neg (F.smul a F.zero))) h1
        rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
        exact h2
      exact h0)⟩ =
    Quot.lift (fun y => Quot.mk (CokerRel f1) (F.smul a y)) (by
      intro y1 y2 ⟨x0, hx0⟩
      apply Quot.sound
      refine ⟨E.smul a x0, ?_⟩
      have hNeg : F.neg (F.smul a y2) = F.smul a (F.neg y2) := by
        have hSum : F.add (F.smul a (F.neg y2)) (F.smul a y2) = F.zero := by
          rw [← F.smul_add, F.add_left_neg]
          have h1 : F.add (F.smul a F.zero) (F.smul a F.zero) = F.smul a F.zero := by
            rw [← F.smul_add, F.zero_add]
          have h2 := congrArg (F.add (F.neg (F.smul a F.zero))) h1
          rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
          exact h2
        have hEq : F.add (F.neg (F.smul a y2)) (F.smul a y2) =
            F.add (F.smul a (F.neg y2)) (F.smul a y2) :=
          (F.add_left_neg _).trans hSum.symm
        have h3 := congrArg (fun z => F.add z (F.neg (F.smul a y2))) hEq
        rw [F.add_assoc, F.add_assoc, F.add_comm (F.smul a y2) (F.neg (F.smul a y2)),
            F.add_left_neg, F.add_comm _ F.zero, F.zero_add, F.add_comm _ F.zero, F.zero_add] at h3
        exact h3
      rw [hNeg, ← F.smul_add, hx0, f1.map_smul]) (f2 x)

/-- Scalar action on `ImSub f1`. -/
def smulIm {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F)
    (a : K.carrier) (y : ImSub f1) : ImSub f1 :=
  ⟨F.smul a y.1, by
    rcases y.2 with ⟨x, hx⟩
    exact ⟨E.smul a x, by rw [f1.map_smul, hx]⟩⟩

/-- Scalar action on `CokerQuot f1`. -/
def smulCoker {K : FieldData} {E F : VecSpace K} (f1 : LinMap E F)
    (a : K.carrier) : CokerQuot f1 → CokerQuot f1 :=
  Quot.lift (fun y => Quot.mk (CokerRel f1) (F.smul a y)) (by
    intro y1 y2 ⟨x0, hx0⟩
    apply Quot.sound
    refine ⟨E.smul a x0, ?_⟩
    have hZ : F.smul a F.zero = F.zero := by
      have h1 : F.add (F.smul a F.zero) (F.smul a F.zero) = F.smul a F.zero := by
        rw [← F.smul_add, F.zero_add]
      have h2 := congrArg (F.add (F.neg (F.smul a F.zero))) h1
      rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2
    have hNeg : F.neg (F.smul a y2) = F.smul a (F.neg y2) := by
      have hSum : F.add (F.smul a (F.neg y2)) (F.smul a y2) = F.zero := by
        rw [← F.smul_add, F.add_left_neg, hZ]
      have hEq : F.add (F.neg (F.smul a y2)) (F.smul a y2) =
          F.add (F.smul a (F.neg y2)) (F.smul a y2) :=
        (F.add_left_neg _).trans hSum.symm
      have h3 := congrArg (fun z => F.add z (F.neg (F.smul a y2))) hEq
      rw [F.add_assoc, F.add_assoc, F.add_comm (F.smul a y2) (F.neg (F.smul a y2)),
          F.add_left_neg, F.add_comm _ F.zero, F.zero_add, F.add_comm _ F.zero, F.zero_add] at h3
      exact h3
    rw [hNeg, ← F.smul_add, hx0, f1.map_smul])

/-- Concrete abelian group for Picard group determinant obstructions. -/
structure PicGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Abstract bundle-determinant model over a base `M` with Picard group `Pic`. -/
structure BundleDetModel where
  Pic : PicGroup
  Bundle : Type
  Iso : Bundle → Bundle → Prop
  det : Bundle → Pic.carrier
  det_of_iso : ∀ E F, Iso E F → det E = det F

/-- Main theorem for MO 44237:
    1. **Pointwise graded isomorphism**: Every two-step complete linear map
       `M : CompleteMap2 E F` induces a canonical bijection
       `gradedMap : Coimage M.f1 × KerSub M.f1 ≃ ImSub M.f1 × CokerQuot M.f1`
       with `(gradedMap (Quot.mk _ x, k)).1.1 = M.f1.fn x` and
       `(gradedMap (q, k)).2 = M.f2 k`.
    2. **Projective-scaling obstruction**: Whenever `M : CompleteMap2 E F` is
       a genuine boundary point (`∃ x1, M.f1.fn x1 ≠ F.zero` and
       `∃ x2 : KerSub M.f1, x2.1 ≠ E.zero`) and `λ : K.carrier` satisfies
       `λ ≠ K.zero ∧ λ ≠ K.one`, rescaling `f2` to `λ • f2` (same point of
       `M(E, F)`) produces a graded map that is NOT proportional by any single
       global scalar `μ : K.carrier` to the original graded map.
    3. **Global determinant obstruction**: In any `BundleDetModel`, if
       `det F = det E + D` with `D ≠ 0` in `Pic`, then no global bundle
       isomorphism `Iso E F` exists.
    4. **Concrete `n = 2` witness over `F_3`**: Explicit rank-1 complete linear
       map on `F_3^2 -> F_3^2` with `λ = 2 ∈ F_3 \ {0, 1}` realizing both the
       boundary scaling obstruction and the `Pic(P^3) = Z` determinant
       obstruction `0 ≠ 2`. -/
theorem main :
    (∀ {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F),
      ∃ (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1)
        (bwd : ImSub M.f1 × CokerQuot M.f1 → Coimage M.f1 × KerSub M.f1),
        (∀ p, bwd (fwd p) = p) ∧
        (∀ q, fwd (bwd q) = q) ∧
        (∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x) ∧
        (∀ c k, (fwd (c, k)).2 = M.f2 k)) ∧
    (∀ {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F) (lam : K.carrier),
      lam ≠ K.zero → lam ≠ K.one →
      (∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero) →
      (∃ k2 : KerSub M.f1, k2.1 ≠ E.zero) →
      ∀ (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1),
        (∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x) →
        (∀ c k, (fwd (c, k)).2 = M.f2 k) →
        ¬ ∃ mu : K.carrier,
          ∀ (p : Coimage M.f1 × KerSub M.f1),
            ((fwd p).1, smulCoker M.f1 lam (fwd p).2) =
            (smulIm M.f1 mu (fwd p).1, smulCoker M.f1 mu (fwd p).2)) ∧
    (∀ (B : BundleDetModel) (E F : B.Bundle) (D : B.Pic.carrier),
      B.det F = B.Pic.add (B.det E) D →
      D ≠ B.Pic.zero →
      ¬ B.Iso E F) ∧
    (∃ (K : FieldData) (E F : VecSpace K) (M : CompleteMap2 E F) (lam : K.carrier)
       (B : BundleDetModel) (Eb Fb : B.Bundle) (D : B.Pic.carrier),
      lam ≠ K.zero ∧ lam ≠ K.one ∧
      (∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero) ∧
      (∃ k2 : KerSub M.f1, k2.1 ≠ E.zero) ∧
      B.det Fb = B.Pic.add (B.det Eb) D ∧
      D ≠ B.Pic.zero ∧
      ¬ B.Iso Eb Fb) := by
  sorry

end OMA.S_mo_44237
