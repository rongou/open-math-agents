import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

namespace OMA.S_mo_373853

universe u

/-!
# Adjoint Lie Algebra Bundles and Underlying Vector Bundles (MathOverflow 373853)

Given a group sheaf `G` over a base `S` (either a field `k` with a Galois cover or a general base
scheme `S` with an étale/fppf trivializing cover `T -> S`) acting via the adjoint representation
`Ad : G -> Aut_Lie(g)` on a Lie algebra sheaf `g`, we formalize:
1. The cohomological triviality criterion `Ad_*([E]) = 1 in H^1(T/S, Aut_Lie(g))` and the resulting
   global Lie algebra isomorphism `g(S) ≅ ad(E)(S)`.
2. Exactness of the pointed-set sequence for `1 -> K -> G -> H -> 1` (`K = ker(Ad)`, `H = im(Ad)`):
   reduction of structure group to `K` is equivalent to `q_*([E]) = 1 in H^1(T/S, H)` and implies
   triviality of `ad(E)` as a Lie algebra bundle.
3. Exactness with the outer automorphism quotient `1 -> H -> Aut_Lie(g) -> Q -> 1`: triviality of
   `ad(E)` holds iff `q_*([E])` lies in the image of the connecting map `Q(S) -> H^1(T/S, H)`;
   when `Aut_Lie(g)(S) -> Q(S)` is surjective (e.g. split reductive/semisimple groups), this
   reduces exactly to reduction of structure group to `K = ker(Ad)`.
4. Comparison with the underlying vector bundle via `iota : Aut_Lie(g) -> GL(g)`: given a linear
   trivialization `phi` of `ad(E)`, triviality as a Lie algebra bundle holds iff there exists a
   global linear automorphism `psi in GL(g)(S)` such that `e(psi) * phi` preserves the Lie bracket.
5. An explicit Galois-descent witness over any formally real field `k` (`2 ≠ 0`): the `PGL_2`
   quaternion cocycle over `k(i)/k` produces an adjoint Lie algebra bundle `ad(E)` whose underlying
   vector bundle is trivial (`≅ k^3`), yet `ad(E)` is nontrivial as a Lie algebra bundle
   (`ad(E)(k) ≅ (k^3, ×) ≇ sl_2(k)`).
-/

/-- Group homomorphism between groups. -/
structure GrpHom (G : Type u) (H : Type u) [Group G] [Group H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (a * b) = toFun a * toFun b

/-- Cosimplicial group sheaf on a cover `T -> S`, unifying scheme-theoretic Čech covers
and Galois covers `Spec K -> Spec k`. -/
structure CosimpGrp where
  S0 : Type u
  T0 : Type u
  T1 : Type u
  T2 : Type u
  instS0 : Group S0
  instT0 : Group T0
  instT1 : Group T1
  instT2 : Group T2
  e : @GrpHom S0 T0 instS0 instT0
  d0 : @GrpHom T0 T1 instT0 instT1
  d1 : @GrpHom T0 T1 instT0 instT1
  d01 : @GrpHom T1 T2 instT1 instT2
  d12 : @GrpHom T1 T2 instT1 instT2
  d02 : @GrpHom T1 T2 instT1 instT2
  e_inj : ∀ x y : S0, e.toFun x = e.toFun y → x = y
  e_eq_iff : ∀ a : T0, (∃ x : S0, e.toFun x = a) ↔ d0.toFun a = d1.toFun a
  d01_d0 : ∀ a : T0, d01.toFun (d0.toFun a) = d02.toFun (d0.toFun a)
  d01_d1 : ∀ a : T0, d01.toFun (d1.toFun a) = d12.toFun (d0.toFun a)
  d12_d1 : ∀ a : T0, d12.toFun (d1.toFun a) = d02.toFun (d1.toFun a)

instance instCosimpGrpS0 (G : CosimpGrp) : Group G.S0 := G.instS0
instance instCosimpGrpT0 (G : CosimpGrp) : Group G.T0 := G.instT0
instance instCosimpGrpT1 (G : CosimpGrp) : Group G.T1 := G.instT1
instance instCosimpGrpT2 (G : CosimpGrp) : Group G.T2 := G.instT2

/-- Morphism of cosimplicial group sheaves. -/
structure CosimpGrpHom (G H : CosimpGrp) where
  fS : GrpHom G.S0 H.S0
  f0 : GrpHom G.T0 H.T0
  f1 : GrpHom G.T1 H.T1
  f2 : GrpHom G.T2 H.T2
  comm_e : ∀ x : G.S0, f0.toFun (G.e.toFun x) = H.e.toFun (fS.toFun x)
  comm_d0 : ∀ a : G.T0, f1.toFun (G.d0.toFun a) = H.d0.toFun (f0.toFun a)
  comm_d1 : ∀ a : G.T0, f1.toFun (G.d1.toFun a) = H.d1.toFun (f0.toFun a)
  comm_d01 : ∀ g : G.T1, f2.toFun (G.d01.toFun g) = H.d01.toFun (f1.toFun g)
  comm_d12 : ∀ g : G.T1, f2.toFun (G.d12.toFun g) = H.d12.toFun (f1.toFun g)
  comm_d02 : ∀ g : G.T1, f2.toFun (G.d02.toFun g) = H.d02.toFun (f1.toFun g)

/-- Identity morphism on a cosimplicial group sheaf. -/
def idCosimpGrpHom (G : CosimpGrp) : CosimpGrpHom G G where
  fS := ⟨fun x => x, fun _ _ => rfl⟩
  f0 := ⟨fun x => x, fun _ _ => rfl⟩
  f1 := ⟨fun x => x, fun _ _ => rfl⟩
  f2 := ⟨fun x => x, fun _ _ => rfl⟩
  comm_e := fun _ => rfl
  comm_d0 := fun _ => rfl
  comm_d1 := fun _ => rfl
  comm_d01 := fun _ => rfl
  comm_d12 := fun _ => rfl
  comm_d02 := fun _ => rfl

/-- Non-abelian 1-cocycle condition on `T ×_S T -> T ×_S T ×_S T`. -/
def IsCocycle (G : CosimpGrp) (g : G.T1) : Prop :=
  G.d01.toFun g * G.d12.toFun g = G.d02.toFun g

/-- Cohomologous relation in `Z^1(T/S, G)`. -/
def Cohomologous (G : CosimpGrp) (g1 g2 : G.T1) : Prop :=
  ∃ α : G.T0, g2 = (G.d0.toFun α)⁻¹ * g1 * G.d1.toFun α

/-- Triviality in the pointed set `H^1(T/S, G)`. -/
def IsTrivialH1 (G : CosimpGrp) (g : G.T1) : Prop :=
  ∃ α : G.T0, g = (G.d0.toFun α)⁻¹ * G.d1.toFun α

/-- Short exact sequence `1 -> K -> G -> H -> 1` of cosimplicial group sheaves on `T -> S`. -/
structure ShortExactCosimp (K G H : CosimpGrp)
    (i : CosimpGrpHom K G) (q : CosimpGrpHom G H) : Prop where
  i0_inj : ∀ x y : K.T0, i.f0.toFun x = i.f0.toFun y → x = y
  i1_inj : ∀ x y : K.T1, i.f1.toFun x = i.f1.toFun y → x = y
  i2_inj : ∀ x y : K.T2, i.f2.toFun x = i.f2.toFun y → x = y
  q0_surj : ∀ h : H.T0, ∃ g : G.T0, q.f0.toFun g = h
  exact0 : ∀ g : G.T0, q.f0.toFun g = 1 ↔ ∃ k : K.T0, i.f0.toFun k = g
  exact1 : ∀ g : G.T1, q.f1.toFun g = 1 ↔ ∃ k : K.T1, i.f1.toFun k = g

/-- Membership in the image of the connecting map `δ : Q(S) -> H^1(T/S, H)` associated to
`1 -> H -> A -> Q -> 1`. -/
def InConnectingImage (H A Q : CosimpGrp)
    (j : CosimpGrpHom H A) (pi : CosimpGrpHom A Q) (h : H.T1) : Prop :=
  ∃ (qS : Q.S0) (a : A.T0) (h0 : H.T1),
    pi.f0.toFun a = Q.e.toFun qS ∧
    j.f1.toFun h0 = (A.d0.toFun a)⁻¹ * A.d1.toFun a ∧
    Cohomologous H h0 h

/-- Lie algebra over a commutative ring `R`. -/
structure LieAlg (R : Type u) [CommRing R] where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  bracket : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : Carrier, add x y = add y x
  zero_add : ∀ x : Carrier, add zero x = x
  neg_add_cancel : ∀ x : Carrier, add (neg x) x = zero
  smul_add : ∀ (r : R) (x y : Carrier), smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ (r s : R) (x : Carrier), smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ (r s : R) (x : Carrier), smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x : Carrier, smul 1 x = x
  bracket_add_left : ∀ x y z : Carrier, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z : Carrier, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ (r : R) (x y : Carrier), bracket (smul r x) y = smul r (bracket x y)
  bracket_smul_right : ∀ (r : R) (x y : Carrier), bracket x (smul r y) = smul r (bracket x y)
  bracket_self : ∀ x : Carrier, bracket x x = zero
  jacobi : ∀ x y z : Carrier,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x))) (bracket z (bracket x y)) = zero

/-- Isomorphism of `R`-Lie algebras. -/
structure LieAlgEquiv {R : Type u} [CommRing R] (L1 L2 : LieAlg R) where
  toFun : L1.Carrier → L2.Carrier
  invFun : L2.Carrier → L1.Carrier
  left_inv : ∀ x : L1.Carrier, invFun (toFun x) = x
  right_inv : ∀ y : L2.Carrier, toFun (invFun y) = y
  map_add : ∀ x y : L1.Carrier, toFun (L1.add x y) = L2.add (toFun x) (toFun y)
  map_smul : ∀ (r : R) (x : L1.Carrier), toFun (L1.smul r x) = L2.smul r (toFun x)
  map_bracket : ∀ x y : L1.Carrier, toFun (L1.bracket x y) = L2.bracket (toFun x) (toFun y)

/-- Automorphism of an `R`-Lie algebra. -/
abbrev LieAlgAut {R : Type u} [CommRing R] (L : LieAlg R) := LieAlgEquiv L L

/-- `R`-linear automorphism of the underlying module of an `R`-Lie algebra (`GL(L)`). -/
structure LinAut {R : Type u} [CommRing R] (L : LieAlg R) where
  toFun : L.Carrier → L.Carrier
  invFun : L.Carrier → L.Carrier
  left_inv : ∀ x : L.Carrier, invFun (toFun x) = x
  right_inv : ∀ y : L.Carrier, toFun (invFun y) = y
  map_add : ∀ x y : L.Carrier, toFun (L.add x y) = L.add (toFun x) (toFun y)
  map_smul : ∀ (r : R) (x : L.Carrier), toFun (L.smul r x) = L.smul r (toFun x)

instance instGroupLieAlgAut {R : Type u} [CommRing R] (L : LieAlg R) : Group (LieAlgAut L) where
  mul f g :=
    { toFun := fun x => f.toFun (g.toFun x)
      invFun := fun y => g.invFun (f.invFun y)
      left_inv := fun x => by rw [f.left_inv, g.left_inv]
      right_inv := fun y => by rw [g.right_inv, f.right_inv]
      map_add := fun x y => by rw [g.map_add, f.map_add]
      map_smul := fun r x => by rw [g.map_smul, f.map_smul]
      map_bracket := fun x y => by rw [g.map_bracket, f.map_bracket] }
  mul_assoc _ _ _ := rfl
  one :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_bracket := fun _ _ => rfl }
  one_mul _ := rfl
  mul_one _ := rfl
  inv f :=
    { toFun := f.invFun
      invFun := f.toFun
      left_inv := f.right_inv
      right_inv := f.left_inv
      map_add := fun x y => by
        have h := f.map_add (f.invFun x) (f.invFun y)
        rw [f.right_inv, f.right_inv] at h
        calc f.invFun (L.add x y)
            = f.invFun (f.toFun (L.add (f.invFun x) (f.invFun y))) := by rw [← h]
          _ = L.add (f.invFun x) (f.invFun y) := f.left_inv _
      map_smul := fun r x => by
        have h := f.map_smul r (f.invFun x)
        rw [f.right_inv] at h
        calc f.invFun (L.smul r x)
            = f.invFun (f.toFun (L.smul r (f.invFun x))) := by rw [← h]
          _ = L.smul r (f.invFun x) := f.left_inv _
      map_bracket := fun x y => by
        have h := f.map_bracket (f.invFun x) (f.invFun y)
        rw [f.right_inv, f.right_inv] at h
        calc f.invFun (L.bracket x y)
            = f.invFun (f.toFun (L.bracket (f.invFun x) (f.invFun y))) := by rw [← h]
          _ = L.bracket (f.invFun x) (f.invFun y) := f.left_inv _ }
  inv_mul_cancel f := by
    have h1 : (fun x => f.invFun (f.toFun x)) = fun x => x := funext f.left_inv
    have h2 : (fun y => f.invFun (f.toFun y)) = fun y => y := funext f.left_inv
    change LieAlgEquiv.mk (fun x => f.invFun (f.toFun x)) (fun y => f.invFun (f.toFun y))
      _ _ _ _ _ = LieAlgEquiv.mk (fun x => x) (fun y => y) _ _ _ _ _
    congr 1

instance instGroupLinAut {R : Type u} [CommRing R] (L : LieAlg R) : Group (LinAut L) where
  mul f g :=
    { toFun := fun x => f.toFun (g.toFun x)
      invFun := fun y => g.invFun (f.invFun y)
      left_inv := fun x => by rw [f.left_inv, g.left_inv]
      right_inv := fun y => by rw [g.right_inv, f.right_inv]
      map_add := fun x y => by rw [g.map_add, f.map_add]
      map_smul := fun r x => by rw [g.map_smul, f.map_smul] }
  mul_assoc _ _ _ := rfl
  one :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  one_mul _ := rfl
  mul_one _ := rfl
  inv f :=
    { toFun := f.invFun
      invFun := f.toFun
      left_inv := f.right_inv
      right_inv := f.left_inv
      map_add := fun x y => by
        have h := f.map_add (f.invFun x) (f.invFun y)
        rw [f.right_inv, f.right_inv] at h
        calc f.invFun (L.add x y)
            = f.invFun (f.toFun (L.add (f.invFun x) (f.invFun y))) := by rw [← h]
          _ = L.add (f.invFun x) (f.invFun y) := f.left_inv _
      map_smul := fun r x => by
        have h := f.map_smul r (f.invFun x)
        rw [f.right_inv] at h
        calc f.invFun (L.smul r x)
            = f.invFun (f.toFun (L.smul r (f.invFun x))) := by rw [← h]
          _ = L.smul r (f.invFun x) := f.left_inv _ }
  inv_mul_cancel f := by
    have h1 : (fun x => f.invFun (f.toFun x)) = fun x => x := funext f.left_inv
    have h2 : (fun y => f.invFun (f.toFun y)) = fun y => y := funext f.left_inv
    change LinAut.mk (fun x => f.invFun (f.toFun x)) (fun y => f.invFun (f.toFun y))
      _ _ _ _ = LinAut.mk (fun x => x) (fun y => y) _ _ _ _
    congr 1

/-- Forgetful group homomorphism `Aut_Lie(L) -> GL(L)`. -/
def forgetBracketHom {R : Type u} [CommRing R] (L : LieAlg R) :
    GrpHom (LieAlgAut L) (LinAut L) where
  toFun f :=
    { toFun := f.toFun
      invFun := f.invFun
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add := f.map_add
      map_smul := f.map_smul }
  map_mul _ _ := rfl

/-- Cosimplicial Lie algebra sheaf `g` on a cover `T -> S` over a base ring `RS`, together with
its cosimplicial automorphism groups `Aut_Lie(g)` and `GL(g)`. -/
structure CosimpLieAlg (RS : Type u) [CommRing RS] where
  RT : Type u
  RT1 : Type u
  RT2 : Type u
  instRT : CommRing RT
  instRT1 : CommRing RT1
  instRT2 : CommRing RT2
  rE : RS → RT
  rD0 : RT → RT1
  rD1 : RT → RT1
  rE_one : rE 1 = 1
  rE_add : ∀ a b : RS, rE (a + b) = rE a + rE b
  rE_mul : ∀ a b : RS, rE (a * b) = rE a * rE b
  rD0_rE : ∀ a : RS, rD0 (rE a) = rD1 (rE a)
  gS : LieAlg RS
  g0 : @LieAlg RT instRT
  g1 : @LieAlg RT1 instRT1
  g2 : @LieAlg RT2 instRT2
  eL : gS.Carrier → g0.Carrier
  d0L : g0.Carrier → g1.Carrier
  d1L : g0.Carrier → g1.Carrier
  eL_add : ∀ x y, eL (gS.add x y) = g0.add (eL x) (eL y)
  eL_smul : ∀ r x, eL (gS.smul r x) = g0.smul (rE r) (eL x)
  eL_bracket : ∀ x y, eL (gS.bracket x y) = g0.bracket (eL x) (eL y)
  d0L_zero : d0L g0.zero = g1.zero
  d1L_zero : d1L g0.zero = g1.zero
  d0L_add : ∀ x y, d0L (g0.add x y) = g1.add (d0L x) (d0L y)
  d1L_add : ∀ x y, d1L (g0.add x y) = g1.add (d1L x) (d1L y)
  d0L_neg : ∀ x, d0L (g0.neg x) = g1.neg (d0L x)
  d1L_neg : ∀ x, d1L (g0.neg x) = g1.neg (d1L x)
  d0L_smul : ∀ r x, d0L (g0.smul r x) = g1.smul (rD0 r) (d0L x)
  d1L_smul : ∀ r x, d1L (g0.smul r x) = g1.smul (rD1 r) (d1L x)
  d0L_bracket : ∀ x y, d0L (g0.bracket x y) = g1.bracket (d0L x) (d0L y)
  d1L_bracket : ∀ x y, d1L (g0.bracket x y) = g1.bracket (d1L x) (d1L y)
  eL_inj : ∀ x y, eL x = eL y → x = y
  eL_eq_iff : ∀ v, (∃ x, eL x = v) ↔ d0L v = d1L v
  eA : @GrpHom (LieAlgAut gS) (@LieAlgAut RT instRT g0)
    (instGroupLieAlgAut gS) (@instGroupLieAlgAut RT instRT g0)
  d0A : @GrpHom (@LieAlgAut RT instRT g0) (@LieAlgAut RT1 instRT1 g1)
    (@instGroupLieAlgAut RT instRT g0) (@instGroupLieAlgAut RT1 instRT1 g1)
  d1A : @GrpHom (@LieAlgAut RT instRT g0) (@LieAlgAut RT1 instRT1 g1)
    (@instGroupLieAlgAut RT instRT g0) (@instGroupLieAlgAut RT1 instRT1 g1)
  d01A : @GrpHom (@LieAlgAut RT1 instRT1 g1) (@LieAlgAut RT2 instRT2 g2)
    (@instGroupLieAlgAut RT1 instRT1 g1) (@instGroupLieAlgAut RT2 instRT2 g2)
  d12A : @GrpHom (@LieAlgAut RT1 instRT1 g1) (@LieAlgAut RT2 instRT2 g2)
    (@instGroupLieAlgAut RT1 instRT1 g1) (@instGroupLieAlgAut RT2 instRT2 g2)
  d02A : @GrpHom (@LieAlgAut RT1 instRT1 g1) (@LieAlgAut RT2 instRT2 g2)
    (@instGroupLieAlgAut RT1 instRT1 g1) (@instGroupLieAlgAut RT2 instRT2 g2)
  eA_inj : ∀ x y, eA.toFun x = eA.toFun y → x = y
  eA_eq_iff : ∀ a, (∃ x, eA.toFun x = a) ↔ d0A.toFun a = d1A.toFun a
  d01A_d0A : ∀ a, d01A.toFun (d0A.toFun a) = d02A.toFun (d0A.toFun a)
  d01A_d1A : ∀ a, d01A.toFun (d1A.toFun a) = d12A.toFun (d0A.toFun a)
  d12A_d1A : ∀ a, d12A.toFun (d1A.toFun a) = d02A.toFun (d1A.toFun a)
  eG : @GrpHom (LinAut gS) (@LinAut RT instRT g0)
    (instGroupLinAut gS) (@instGroupLinAut RT instRT g0)
  d0G : @GrpHom (@LinAut RT instRT g0) (@LinAut RT1 instRT1 g1)
    (@instGroupLinAut RT instRT g0) (@instGroupLinAut RT1 instRT1 g1)
  d1G : @GrpHom (@LinAut RT instRT g0) (@LinAut RT1 instRT1 g1)
    (@instGroupLinAut RT instRT g0) (@instGroupLinAut RT1 instRT1 g1)
  d01G : @GrpHom (@LinAut RT1 instRT1 g1) (@LinAut RT2 instRT2 g2)
    (@instGroupLinAut RT1 instRT1 g1) (@instGroupLinAut RT2 instRT2 g2)
  d12G : @GrpHom (@LinAut RT1 instRT1 g1) (@LinAut RT2 instRT2 g2)
    (@instGroupLinAut RT1 instRT1 g1) (@instGroupLinAut RT2 instRT2 g2)
  d02G : @GrpHom (@LinAut RT1 instRT1 g1) (@LinAut RT2 instRT2 g2)
    (@instGroupLinAut RT1 instRT1 g1) (@instGroupLinAut RT2 instRT2 g2)
  eG_inj : ∀ x y, eG.toFun x = eG.toFun y → x = y
  eG_eq_iff : ∀ a, (∃ x, eG.toFun x = a) ↔ d0G.toFun a = d1G.toFun a
  d01G_d0G : ∀ a, d01G.toFun (d0G.toFun a) = d02G.toFun (d0G.toFun a)
  d01G_d1G : ∀ a, d01G.toFun (d1G.toFun a) = d12G.toFun (d0G.toFun a)
  d12G_d1G : ∀ a, d12G.toFun (d1G.toFun a) = d02G.toFun (d1G.toFun a)
  iota_e : ∀ x, (@forgetBracketHom RT instRT g0).toFun (eA.toFun x) =
    eG.toFun ((forgetBracketHom gS).toFun x)
  iota_d0 : ∀ a, (@forgetBracketHom RT1 instRT1 g1).toFun (d0A.toFun a) =
    d0G.toFun ((@forgetBracketHom RT instRT g0).toFun a)
  iota_d1 : ∀ a, (@forgetBracketHom RT1 instRT1 g1).toFun (d1A.toFun a) =
    d1G.toFun ((@forgetBracketHom RT instRT g0).toFun a)
  iota_d01 : ∀ g, (@forgetBracketHom RT2 instRT2 g2).toFun (d01A.toFun g) =
    d01G.toFun ((@forgetBracketHom RT1 instRT1 g1).toFun g)
  iota_d12 : ∀ g, (@forgetBracketHom RT2 instRT2 g2).toFun (d12A.toFun g) =
    d12G.toFun ((@forgetBracketHom RT1 instRT1 g1).toFun g)
  iota_d02 : ∀ g, (@forgetBracketHom RT2 instRT2 g2).toFun (d02A.toFun g) =
    d02G.toFun ((@forgetBracketHom RT1 instRT1 g1).toFun g)
  d0G_comm : ∀ (φ : @LinAut RT instRT g0) (v : g0.Carrier),
    (d0G.toFun φ).toFun (d0L v) = d0L (φ.toFun v)
  d1G_comm : ∀ (φ : @LinAut RT instRT g0) (v : g0.Carrier),
    (d1G.toFun φ).toFun (d1L v) = d1L (φ.toFun v)

instance instCosimpLieAlgRT {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) : CommRing L.RT :=
  L.instRT
instance instCosimpLieAlgRT1 {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) : CommRing L.RT1 :=
  L.instRT1
instance instCosimpLieAlgRT2 {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) : CommRing L.RT2 :=
  L.instRT2

/-- The cosimplicial group sheaf `Aut_Lie(g)` of a cosimplicial Lie algebra sheaf `L`. -/
def CosimpLieAlg.autLie {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) : CosimpGrp where
  S0 := LieAlgAut L.gS
  T0 := LieAlgAut L.g0
  T1 := LieAlgAut L.g1
  T2 := LieAlgAut L.g2
  instS0 := instGroupLieAlgAut L.gS
  instT0 := instGroupLieAlgAut L.g0
  instT1 := instGroupLieAlgAut L.g1
  instT2 := instGroupLieAlgAut L.g2
  e := L.eA
  d0 := L.d0A
  d1 := L.d1A
  d01 := L.d01A
  d12 := L.d12A
  d02 := L.d02A
  e_inj := L.eA_inj
  e_eq_iff := L.eA_eq_iff
  d01_d0 := L.d01A_d0A
  d01_d1 := L.d01A_d1A
  d12_d1 := L.d12A_d1A

/-- The cosimplicial group sheaf `GL(g)` of a cosimplicial Lie algebra sheaf `L`. -/
def CosimpLieAlg.gl {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) : CosimpGrp where
  S0 := LinAut L.gS
  T0 := LinAut L.g0
  T1 := LinAut L.g1
  T2 := LinAut L.g2
  instS0 := instGroupLinAut L.gS
  instT0 := instGroupLinAut L.g0
  instT1 := instGroupLinAut L.g1
  instT2 := instGroupLinAut L.g2
  e := L.eG
  d0 := L.d0G
  d1 := L.d1G
  d01 := L.d01G
  d12 := L.d12G
  d02 := L.d02G
  e_inj := L.eG_inj
  e_eq_iff := L.eG_eq_iff
  d01_d0 := L.d01G_d0G
  d01_d1 := L.d01G_d1G
  d12_d1 := L.d12G_d1G

/-- The canonical forgetful inclusion `iota : Aut_Lie(g) -> GL(g)`. -/
def CosimpLieAlg.iota {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) :
    CosimpGrpHom L.autLie L.gl where
  fS := forgetBracketHom L.gS
  f0 := forgetBracketHom L.g0
  f1 := forgetBracketHom L.g1
  f2 := forgetBracketHom L.g2
  comm_e := L.iota_e
  comm_d0 := L.iota_d0
  comm_d1 := L.iota_d1
  comm_d01 := L.iota_d01
  comm_d12 := L.iota_d12
  comm_d02 := L.iota_d02

/-- Underlying global sections of the adjoint Lie algebra bundle `ad(E)` associated to a
`G`-torsor cocycle `g ∈ Z^1(T/S, G)`. -/
def AdjointGlobalCarrier {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
    (Ad : CosimpGrpHom G L.autLie) (g : G.T1) : Type u :=
  { v : L.g0.Carrier // L.d0L v = (Ad.f1.toFun g).toFun (L.d1L v) }

/-- The `RS`-Lie algebra structure on the global sections of the adjoint bundle `ad(E)`. -/
def adjointGlobalLieAlg {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
    (Ad : CosimpGrpHom G L.autLie) (g : G.T1) : LieAlg RS where
  Carrier := AdjointGlobalCarrier L G Ad g
  zero := ⟨L.g0.zero, by
    have h0 := (Ad.f1.toFun g).map_add L.g1.zero L.g1.zero
    rw [L.g1.zero_add] at h0
    have hz : (Ad.f1.toFun g).toFun L.g1.zero = L.g1.zero := by
      have h1 := congrArg (L.g1.add (L.g1.neg ((Ad.f1.toFun g).toFun L.g1.zero))) h0
      rw [← L.g1.add_assoc, L.g1.neg_add_cancel, L.g1.zero_add] at h1
      exact h1.symm
    rw [L.d0L_zero, L.d1L_zero, hz]⟩
  add u v := ⟨L.g0.add u.1 v.1, by
    rw [L.d0L_add, L.d1L_add, (Ad.f1.toFun g).map_add, u.2, v.2]⟩
  neg u := ⟨L.g0.neg u.1, by
    rw [L.d0L_neg, L.d1L_neg]
    have hadd := (Ad.f1.toFun g).map_add (L.g1.neg (L.d1L u.1)) (L.d1L u.1)
    rw [L.g1.neg_add_cancel] at hadd
    have h0 := (Ad.f1.toFun g).map_add L.g1.zero L.g1.zero
    rw [L.g1.zero_add] at h0
    have hz : (Ad.f1.toFun g).toFun L.g1.zero = L.g1.zero := by
      have h1 := congrArg (L.g1.add (L.g1.neg ((Ad.f1.toFun g).toFun L.g1.zero))) h0
      rw [← L.g1.add_assoc, L.g1.neg_add_cancel, L.g1.zero_add] at h1
      exact h1.symm
    rw [hz] at hadd
    have hneg : ∀ a b : L.g1.Carrier, L.g1.add a b = L.g1.zero → a = L.g1.neg b := fun a b hab => by
      have h1 := congrArg (L.g1.add (L.g1.neg b)) hab
      rw [L.g1.add_comm a b, ← L.g1.add_assoc, L.g1.neg_add_cancel, L.g1.zero_add,
          L.g1.add_comm _ L.g1.zero, L.g1.zero_add] at h1
      exact h1
    rw [u.2]
    exact (hneg _ _ hadd.symm).symm⟩
  smul r u := ⟨L.g0.smul (L.rE r) u.1, by
    rw [L.d0L_smul, L.d1L_smul, (Ad.f1.toFun g).map_smul, L.rD0_rE, u.2]⟩
  bracket u v := ⟨L.g0.bracket u.1 v.1, by
    rw [L.d0L_bracket, L.d1L_bracket, (Ad.f1.toFun g).map_bracket, u.2, v.2]⟩
  add_assoc u v w := Subtype.ext (L.g0.add_assoc u.1 v.1 w.1)
  add_comm u v := Subtype.ext (L.g0.add_comm u.1 v.1)
  zero_add u := Subtype.ext (L.g0.zero_add u.1)
  neg_add_cancel u := Subtype.ext (L.g0.neg_add_cancel u.1)
  smul_add r u v := Subtype.ext (L.g0.smul_add (L.rE r) u.1 v.1)
  add_smul r s u := Subtype.ext (by dsimp only []; rw [L.rE_add, L.g0.add_smul])
  mul_smul r s u := Subtype.ext (by dsimp only []; rw [L.rE_mul, L.g0.mul_smul])
  one_smul u := Subtype.ext (by dsimp only []; rw [L.rE_one, L.g0.one_smul])
  bracket_add_left u v w := Subtype.ext (L.g0.bracket_add_left u.1 v.1 w.1)
  bracket_add_right u v w := Subtype.ext (L.g0.bracket_add_right u.1 v.1 w.1)
  bracket_smul_left r u v := Subtype.ext (L.g0.bracket_smul_left (L.rE r) u.1 v.1)
  bracket_smul_right r u v := Subtype.ext (L.g0.bracket_smul_right (L.rE r) u.1 v.1)
  bracket_self u := Subtype.ext (L.g0.bracket_self u.1)
  jacobi u v w := Subtype.ext (L.g0.jacobi u.1 v.1 w.1)

/-- Traceless `2 × 2` matrices `sl_2(R)` represented by `(h, e, f)` for `[[h, e], [f, -h]]`. -/
abbrev Sl2 (R : Type u) := R × R × R

/-- Explicit `R`-Lie algebra structure on `sl_2(R)`. -/
def sl2LieAlg (R : Type u) [CommRing R] : LieAlg R where
  Carrier := Sl2 R
  zero := (0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2)
  smul r x := (r * x.1, r * x.2.1, r * x.2.2)
  bracket x y :=
    (x.2.1 * y.2.2 - x.2.2 * y.2.1,
     (x.1 * y.2.1 - x.2.1 * y.1) + (x.1 * y.2.1 - x.2.1 * y.1),
     (x.2.2 * y.1 - x.1 * y.2.2) + (x.2.2 * y.1 - x.1 * y.2.2))
  add_assoc a b c := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  add_comm a b := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  zero_add a := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  neg_add_cancel a := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  smul_add r a b := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  add_smul r s a := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  mul_smul r s a := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  one_smul a := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  bracket_add_left a b c := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  bracket_add_right a b c := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  bracket_smul_left r a b := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  bracket_smul_right r a b := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  bracket_self a := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  jacobi a b c := Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Galois-descent witness over a field `k` for `sl_2(k)` showing that an adjoint Lie algebra
bundle `ad(E)` can have a trivial underlying vector bundle while remaining nontrivial as a
Lie algebra bundle. -/
structure Sl2GaloisWitness (k : Type u) [Field k] where
  L : CosimpLieAlg k
  gS_eq : L.gS = sl2LieAlg k
  c : L.autLie.T1
  c_cocycle : IsCocycle L.autLie c
  c_trivial_vec : IsTrivialH1 L.gl (L.iota.f1.toFun c)
  c_nontrivial_lie : ¬ IsTrivialH1 L.autLie c
  c_noniso_global :
    ¬ Nonempty (LieAlgEquiv L.gS (adjointGlobalLieAlg L L.autLie (idCosimpGrpHom L.autLie) c))

/-- Main theorem for MathOverflow 373853:
Complete cohomological, structure-group-reduction, outer-automorphism, and vector-bundle-orbit
criteria for when the adjoint Lie algebra bundle `ad(E)` of a `G`-torsor `E` over a field `k`
or base scheme `S` is trivial as a Lie algebra bundle, together with an explicit witness over
every formally real field `k` (`2 ≠ 0`) showing that triviality of the underlying vector bundle
does not imply triviality of `ad(E)` as a Lie algebra bundle. -/
theorem main :
    -- (1) Cohomological triviality criterion and global Lie algebra isomorphism
    (∀ (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
      (Ad : CosimpGrpHom G L.autLie) (g : G.T1),
      (IsTrivialH1 L.autLie (Ad.f1.toFun g) →
        Nonempty (LieAlgEquiv L.gS (adjointGlobalLieAlg L G Ad g))) ∧
      (Cohomologous L.autLie 1 (Ad.f1.toFun g) ↔ IsTrivialH1 L.autLie (Ad.f1.toFun g))) ∧
    -- (2) Reduction of structure group to K = ker(Ad)
    (∀ (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (K G H : CosimpGrp)
      (i : CosimpGrpHom K G) (q : CosimpGrpHom G H)
      (j : CosimpGrpHom H L.autLie) (Ad : CosimpGrpHom G L.autLie)
      (_hFactor : ∀ x : G.T1, Ad.f1.toFun x = j.f1.toFun (q.f1.toFun x))
      (_hExact : ShortExactCosimp K G H i q)
      (g : G.T1) (_hg : IsCocycle G g),
      (IsTrivialH1 H (q.f1.toFun g) ↔
        ∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) ∧
      ((∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) →
        IsTrivialH1 L.autLie (Ad.f1.toFun g))) ∧
    -- (3) Outer automorphism obstruction and split/surjective criterion
    (∀ (H A Q : CosimpGrp) (j : CosimpGrpHom H A) (pi : CosimpGrpHom A Q)
      (_hExact : ShortExactCosimp H A Q j pi)
      (h : H.T1),
      (IsTrivialH1 A (j.f1.toFun h) ↔ InConnectingImage H A Q j pi h) ∧
      ((∀ qS : Q.S0, ∃ aS : A.S0, pi.fS.toFun aS = qS) →
        (IsTrivialH1 A (j.f1.toFun h) ↔ IsTrivialH1 H h))) ∧
    -- (4) Underlying vector bundle triviality vs. Lie algebra bundle triviality (orbit criterion)
    (∀ (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
      (Ad : CosimpGrpHom G L.autLie) (g : G.T1),
      (IsTrivialH1 L.autLie (Ad.f1.toFun g) →
        IsTrivialH1 L.gl (L.iota.f1.toFun (Ad.f1.toFun g))) ∧
      (∀ (φ : LinAut L.g0),
        L.iota.f1.toFun (Ad.f1.toFun g) = (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ →
        (IsTrivialH1 L.autLie (Ad.f1.toFun g) ↔
          ∃ ψ : LinAut L.gS,
            ∀ u v : L.g0.Carrier,
              (L.eG.toFun ψ * φ).toFun (L.g0.bracket u v) =
                L.g0.bracket ((L.eG.toFun ψ * φ).toFun u) ((L.eG.toFun ψ * φ).toFun v)))) ∧
    -- (5) Concrete Galois-descent witness over every formally real field k (2 ≠ 0)
    (∀ (k : Type u) [Field k],
      (2 : k) ≠ 0 →
      (∀ a b c : k, a * a + b * b + c * c = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
      Nonempty (Sl2GaloisWitness k)) := by
  sorry

end OMA.S_mo_373853
