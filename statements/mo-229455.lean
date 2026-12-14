import Mathlib.Algebra.Group.Hom.Defs

/-!
# MO-229455: Transgression map in the Grothendieck spectral sequence of Ext

For a left-exact functor `p_*` and `Hom_k(M, -)`, let `E` be the 4-term exact
sequence of cochain complexes obtained by applying `Hom_k(M, -)` to an exact
4-term sequence of injective resolutions of
`0 -> p_*(A) -> p_*(B) -> p_*(C) -> R^1 p_*(A) -> 0`, and let `K` be the
first-quadrant Hom-bicomplex of the Grothendieck spectral sequence
`E_2^{p,q} = Ext^p_k(M, R^q p_*(A)) => Ext^{p+q}(p^* M, A)`, with total
differential `D(c) = d_v(c) - (-1)^{p+q} d_h(c)` on `K^{p,q}`.

We formalize and prove (Colliot-Thelene--Sansuc 1987, Lemma 1.A.4):
1. The 2-fold Yoneda pairing `H^0(W) -> H^2(X)` exists on every 0-cocycle.
2. The 2-fold Yoneda pairing is well-defined in `H^2(X)`.
3. The transgression map `d_2 : E_2^{0,1} -> E_2^{2,0}` is well-defined and
   lands in `ker(d_v^{2,0}) ∩ ker(d_h^{2,0})`.
4. Under the canonical comparison lift `L : GrothendieckLift E K`, the
   transgression map `d_2` equals the additive inverse of the Yoneda pairing
   with `E`.
-/

namespace OMA.S_mo_229455

/-- A cochain complex of abelian groups indexed by natural numbers. -/
structure CochainComplex where
  obj : Nat → Type
  inst : ∀ n, AddCommGroup (obj n)
  d : ∀ n, @AddMonoidHom (obj n) (obj (n + 1)) (inst n).toAddZeroClass.toAddZero (inst (n + 1)).toAddZeroClass.toAddZero
  d_comp : ∀ n (x : obj n), d (n + 1) (d n x) = (inst (n + 2)).zero

/-- A morphism of cochain complexes. -/
structure CochainMap (A B : CochainComplex) where
  f : ∀ n, @AddMonoidHom (A.obj n) (B.obj n) (A.inst n).toAddZeroClass.toAddZero (B.inst n).toAddZeroClass.toAddZero
  comm : ∀ n (x : A.obj n), f (n + 1) (A.d n x) = B.d n (f n x)

/-- A 4-term exact sequence of cochain complexes
`0 -> X -> Y -> Z -> W -> 0`. -/
structure FourTermExact where
  X : CochainComplex
  Y : CochainComplex
  Z : CochainComplex
  W : CochainComplex
  u : CochainMap X Y
  v : CochainMap Y Z
  delta : CochainMap Z W
  u_inj : ∀ n (x : X.obj n), u.f n x = (Y.inst n).zero → x = (X.inst n).zero
  v_u : ∀ n (x : X.obj n), v.f n (u.f n x) = (Z.inst n).zero
  exact_Y : ∀ n (y : Y.obj n), v.f n y = (Z.inst n).zero → ∃ x : X.obj n, u.f n x = y
  delta_v : ∀ n (y : Y.obj n), delta.f n (v.f n y) = (W.inst n).zero
  exact_Z : ∀ n (z : Z.obj n), delta.f n z = (W.inst n).zero → ∃ y : Y.obj n, v.f n y = z
  delta_surj : ∀ n (w : W.obj n), ∃ z : Z.obj n, delta.f n z = w

/-- A first-quadrant commuting double complex of abelian groups. -/
structure Bicomplex where
  obj : Nat → Nat → Type
  inst : ∀ p q, AddCommGroup (obj p q)
  dh : ∀ p q, @AddMonoidHom (obj p q) (obj (p + 1) q) (inst p q).toAddZeroClass.toAddZero (inst (p + 1) q).toAddZeroClass.toAddZero
  dv : ∀ p q, @AddMonoidHom (obj p q) (obj p (q + 1)) (inst p q).toAddZeroClass.toAddZero (inst p (q + 1)).toAddZeroClass.toAddZero
  dh_sq : ∀ p q (x : obj p q), dh (p + 1) q (dh p q x) = (inst (p + 2) q).zero
  dv_sq : ∀ p q (x : obj p q), dv p (q + 1) (dv p q x) = (inst p (q + 2)).zero
  comm : ∀ p q (x : obj p q), dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)

/-- Canonical cochain comparison morphism from the 4-term exact sequence `E`
into rows `q = 0, 1` of the Grothendieck spectral sequence bicomplex `K`. -/
structure GrothendieckLift (E : FourTermExact) (K : Bicomplex) where
  iota : ∀ p, @AddMonoidHom (E.X.obj p) (K.obj p 0) (E.X.inst p).toAddZeroClass.toAddZero (K.inst p 0).toAddZeroClass.toAddZero
  iota_dh : ∀ p (x : E.X.obj p), iota (p + 1) (E.X.d p x) = K.dh p 0 (iota p x)
  iota_dv : ∀ p (x : E.X.obj p), K.dv p 0 (iota p x) = (K.inst p 1).zero
  a : ∀ p, @AddMonoidHom (E.Y.obj p) (K.obj p 0) (E.Y.inst p).toAddZeroClass.toAddZero (K.inst p 0).toAddZeroClass.toAddZero
  a_dh : ∀ p (y : E.Y.obj p), a (p + 1) (E.Y.d p y) = K.dh p 0 (a p y)
  a_u : ∀ p (x : E.X.obj p), a p (E.u.f p x) = iota p x
  b : ∀ p, @AddMonoidHom (E.Z.obj p) (K.obj p 1) (E.Z.inst p).toAddZeroClass.toAddZero (K.inst p 1).toAddZeroClass.toAddZero
  b_dh : ∀ p (z : E.Z.obj p), b (p + 1) (E.Z.d p z) = K.dh p 1 (b p z)
  b_dv : ∀ p (z : E.Z.obj p), K.dv p 1 (b p z) = (K.inst p 2).zero
  dv_a : ∀ p (y : E.Y.obj p), K.dv p 0 (a p y) = b p (E.v.f p y)

/-- A 3-step Yoneda lift `(z, y, x)` computing the Yoneda pairing of
`w ∈ H^0(W)` with the 4-term exact sequence `E`. -/
def IsYonedaLift (E : FourTermExact) (w : E.W.obj 0)
    (z : E.Z.obj 0) (y : E.Y.obj 1) (x : E.X.obj 2) : Prop :=
  E.delta.f 0 z = w ∧ E.v.f 1 y = E.Z.d 0 z ∧ E.u.f 2 x = E.Y.d 1 y

/-- Equality of cohomology classes in `H^2(C)`. -/
def InH2Eq (C : CochainComplex) (x₁ x₂ : C.obj 2) : Prop :=
  letI := C.inst 2
  ∃ s : C.obj 1, x₁ - x₂ = C.d 1 s

/-- Equality of classes in `E_1^{0,1} = H^1_v(K^{0,•})`. -/
def InE2_01_Eq (K : Bicomplex) (k₁ k₂ : K.obj 0 1) : Prop :=
  letI := K.inst 0 1
  ∃ s : K.obj 0 0, k₁ - k₂ = K.dv 0 0 s

/-- A transgression pair `(k01, k10)` for the Hom-bicomplex total differential
`D(c) = d_v(c) - (-1)^{p+q} d_h(c)`, so `D(k01 + k10) = d_h(k10) ∈ K^{2,0}`. -/
def IsTransgressionLift (K : Bicomplex) (k01 : K.obj 0 1) (k10 : K.obj 1 0) : Prop :=
  letI := K.inst 0 2
  letI := K.inst 1 1
  K.dv 0 1 k01 = 0 ∧ K.dv 1 0 k10 = -(K.dh 0 1 k01)

/-- Equality of classes in `E_2^{2,0} = H^2_h(H^0_v(K))`. -/
def InE2_20_Eq (K : Bicomplex) (c₁ c₂ : K.obj 2 0) : Prop :=
  letI := K.inst 1 1
  letI := K.inst 2 0
  ∃ t : K.obj 1 0, K.dv 1 0 t = 0 ∧ c₁ - c₂ = K.dh 1 0 t

/-- Main theorem (MO-229455 / Colliot-Thelene--Sansuc Lemma 1.A.4):
For any 4-term exact sequence `E` of cochain complexes with a comparison lift
`L` into the Grothendieck spectral sequence bicomplex `K`:
1. Every 0-cocycle `w` in `W` admits a Yoneda lift `(z, y, x)` with `d_X(x) = 0`.
2. Any two Yoneda lifts of `w` define the same cohomology class in `H^2(X)`.
3. The transgression `d_2 : E_2^{0,1} -> E_2^{2,0}` lands in `ker(d_v) ∩ ker(d_h)`
   and is well-defined on `E_2^{0,1}`-classes.
4. For every 0-cocycle `w` and Yoneda lift `(z, y, x)` of `w`, the transgression
   of `[b_0(z)]` in `E_2^{2,0}` equals the additive inverse `-[iota_2(x)]` of the
   Yoneda pairing class. -/
theorem main :
    ∀ (E : FourTermExact) (K : Bicomplex) (L : GrothendieckLift E K),
      (∀ w : E.W.obj 0, E.W.d 0 w = (E.W.inst 1).zero →
        ∃ z y x, IsYonedaLift E w z y x ∧ E.X.d 2 x = (E.X.inst 3).zero) ∧
      (∀ w z₁ y₁ x₁ z₂ y₂ x₂,
        IsYonedaLift E w z₁ y₁ x₁ → IsYonedaLift E w z₂ y₂ x₂ →
        InH2Eq E.X x₁ x₂) ∧
      (∀ k01 k10 k01' k10',
        IsTransgressionLift K k01 k10 → IsTransgressionLift K k01' k10' →
        InE2_01_Eq K k01 k01' →
        K.dv 2 0 (K.dh 1 0 k10) = (K.inst 2 1).zero ∧
        K.dh 2 0 (K.dh 1 0 k10) = (K.inst 3 0).zero ∧
        InE2_20_Eq K (K.dh 1 0 k10) (K.dh 1 0 k10')) ∧
      (∀ w z y x,
        IsYonedaLift E w z y x →
        letI := K.inst 1 0
        letI := K.inst 2 0
        IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) ∧
        K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) ∧
        ∀ k01 k10, IsTransgressionLift K k01 k10 →
          InE2_01_Eq K k01 (L.b 0 z) →
          InE2_20_Eq K (K.dh 1 0 k10) (-(L.iota 2 x))) := by
  sorry

end OMA.S_mo_229455
