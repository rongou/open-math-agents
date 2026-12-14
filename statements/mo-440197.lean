import Mathlib.Data.Int.Basic

/-!
# Fundamental group of blow-ups (MO 440197)

MathOverflow question 440197 asks:
Let `M` be a simply-connected compact complex manifold of dimension three, and let `C` be a
smooth complex curve in `M`. Is the blow-up `M' = Bl_C(M)` of `M` along `C` also
simply-connected?

The answer is **yes**: more generally, for any complex manifold `M` and smooth complex
submanifold `C` of complex codimension `r >= 2` (in particular, a smooth complex curve in a
complex 3-fold has `r = 2`), the blow-up morphism `pi : M' -> M` induces an isomorphism
`pi_* : pi_1(M') -> pi_1(M)`, so `M'` is simply connected if and only if `M` is.

We formalize:
1. Group-theoretic pushout invariance along an isomorphism (the algebraic core of
   Seifert-van Kampen for both `M = (M \ C) U_{T \ C} T` and
   `M' = (M' \ E) U_{T' \ E} T'`).
2. Homotopy long exact sequence criteria for a fiber bundle `F -> E -> B`: whenever either
   `pi_1(F)` is trivial (as for `S^{2r-1}` and `CP^{r-1}` when `r >= 2`) or the connecting
   homomorphism `pi_2(B) -> pi_1(F)` is surjective (as for the Hopf circle bundle
   `S^1 -> S^3 -> CP^1`), the projection induces a `pi_1`-isomorphism.
3. The full blow-up fundamental group diagram (`BlowUpPi1Data`): combining the sphere bundle
   `S^{2r-1} -> T \ C -> C`, the exceptional projective bundle `CP^{r-1} -> E -> C`, the
   two Seifert-van Kampen pushouts, and the biholomorphism `M' \ E ~= M \ C`, we deduce
   that `pi_* : pi_1(M') -> pi_1(M)` is a group isomorphism and hence `M'` is simply
   connected iff `M` is.
4. Concrete instantiations: the Hopf circle bundle `S^1 -> S^3 -> CP^1` (showing meridian
   killing via `pi_2(CP^1) = Z ->> Z = pi_1(S^1)`) and the real blow-up contrast `Z/2Z`
   (showing why complex codimension `>= 2` with simply-connected fiber `CP^{r-1}` is
   essential, unlike `RP^{r-1}`).
-/

namespace OMA.S_mo_440197

/-- A group structure packaged on a type `G`. -/
structure Grp where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A group homomorphism `A -> B`. -/
structure GrpHom (A B : Grp) where
  toFun : A.G → B.G
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_one : toFun A.one = B.one

/-- A group isomorphism `A ~= B`. -/
structure GrpIso (A B : Grp) where
  toHom : GrpHom A B
  invHom : GrpHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- A group is trivial (models a simply-connected space `pi_1 = 1`). -/
def IsTrivialGrp (A : Grp) : Prop :=
  ∀ a : A.G, a = A.one

/-- Categorical pushout (Seifert-van Kampen amalgamated product) of a span
`G1 <- K -> G2` with cocone `G1 -> P <- G2`. -/
def IsGrpPushout {K G1 G2 P : Grp}
    (f : GrpHom K G1) (g : GrpHom K G2)
    (i1 : GrpHom G1 P) (i2 : GrpHom G2 P) : Prop :=
  (∀ k, i1.toFun (f.toFun k) = i2.toFun (g.toFun k)) ∧
  ∀ (H : Grp) (h1 : GrpHom G1 H) (h2 : GrpHom G2 H),
    (∀ k, h1.toFun (f.toFun k) = h2.toFun (g.toFun k)) →
    ∃ u : GrpHom P H,
      (∀ x, u.toFun (i1.toFun x) = h1.toFun x) ∧
      (∀ y, u.toFun (i2.toFun y) = h2.toFun y) ∧
      ∀ u' : GrpHom P H,
        (∀ x, u'.toFun (i1.toFun x) = h1.toFun x) →
        (∀ y, u'.toFun (i2.toFun y) = h2.toFun y) →
        ∀ p, u'.toFun p = u.toFun p

/-- The tail `pi_2(B) -> pi_1(F) -> pi_1(E) -> pi_1(B) -> 1` of the homotopy long exact
sequence of a fiber bundle `F -> E -> B` with path-connected fiber `F`, equipped with a
set-level loop-lifting map `proj_lift : pi1B.G -> pi1E.G` (not assumed to be a homomorphism). -/
structure FiberBundleLES where
  pi2B : Grp
  pi1F : Grp
  pi1E : Grp
  pi1B : Grp
  boundary : GrpHom pi2B pi1F
  incl : GrpHom pi1F pi1E
  proj : GrpHom pi1E pi1B
  exact_F : ∀ a : pi1F.G, incl.toFun a = pi1E.one ↔ ∃ b : pi2B.G, boundary.toFun b = a
  exact_E : ∀ e : pi1E.G, proj.toFun e = pi1B.one ↔ ∃ a : pi1F.G, incl.toFun a = e
  proj_lift : pi1B.G → pi1E.G
  proj_lift_spec : ∀ b : pi1B.G, proj.toFun (proj_lift b) = b

/-- Fundamental group diagram for the blow-up `pi : M' = Bl_C(M) -> M` of a complex manifold
`M` along a smooth complex submanifold `C` of complex codimension `r >= 2` (in particular, a
smooth complex curve in a complex 3-fold, where `r = 2`, fiber `CP^1`, normal sphere `S^3`). -/
structure BlowUpPi1Data where
  pi1M : Grp
  pi1M' : Grp
  pi1U : Grp
  pi1U' : Grp
  pi1C : Grp
  pi1E : Grp
  pi1S : Grp
  sphereBundle : FiberBundleLES
  sphere_E : sphereBundle.pi1E = pi1S
  sphere_B : sphereBundle.pi1B = pi1C
  sphere_fiber_trivial : IsTrivialGrp sphereBundle.pi1F
  projBundle : FiberBundleLES
  proj_E : projBundle.pi1E = pi1E
  proj_B : projBundle.pi1B = pi1C
  proj_fiber_trivial : IsTrivialGrp projBundle.pi1F
  fM : GrpHom pi1S pi1U
  pS : GrpHom pi1S pi1C
  pS_eq : ∀ s : pi1S.G, pS.toFun s = sphere_B ▸ sphereBundle.proj.toFun (sphere_E.symm ▸ s)
  iU : GrpHom pi1U pi1M
  iC : GrpHom pi1C pi1M
  svk_M : IsGrpPushout fM pS iU iC
  fM' : GrpHom pi1S pi1U'
  qE : GrpHom pi1S pi1E
  pE : GrpHom pi1E pi1C
  pE_eq : ∀ e : pi1E.G, pE.toFun e = proj_B ▸ projBundle.proj.toFun (proj_E.symm ▸ e)
  iU' : GrpHom pi1U' pi1M'
  iE : GrpHom pi1E pi1M'
  svk_M' : IsGrpPushout fM' qE iU' iE
  bundle_comm : ∀ s : pi1S.G, pE.toFun (qE.toFun s) = pS.toFun s
  psi : GrpIso pi1U' pi1U
  piStar : GrpHom pi1M' pi1M
  blowup_comm : ∀ u' : pi1U'.G, piStar.toFun (iU'.toFun u') = iU.toFun (psi.toHom.toFun u')

/-- Concrete trivial group `{()}`. -/
def unitGrp : Grp where
  G := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

/-- Concrete infinite cyclic group `(Z, +)` modeling `pi_1(S^1)` and `pi_2(CP^1)`. -/
def intGrp : Grp where
  G := Int
  one := 0
  mul := Int.add
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-- Concrete cyclic group `Z/2Z` (via `Bool` under `xor`) modeling `pi_1(RP^2) = pi_1(RP^3)`. -/
def z2Grp : Grp where
  G := Bool
  one := false
  mul := xor
  inv b := b
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Main theorem for MO 440197:
1. Seifert-van Kampen pushout along a group isomorphism yields a group isomorphism.
2. Homotopy LES of a fiber bundle: trivial `pi_1(F)` or surjective boundary `pi_2(B) -> pi_1(F)`
   implies `proj : pi_1(E) -> pi_1(B)` is bijective.
3. For any complex blow-up diagram `D` along a codimension `>= 2` smooth submanifold (in
   particular a smooth complex curve in a complex 3-fold): `pS`, `pE`, `qE`, `iU`, `iU'`, and
   `pi_* : pi_1(M') -> pi_1(M)` are all bijective, so `M'` is simply connected iff `M` is.
4. Concrete Hopf circle bundle `S^1 -> S^3 -> CP^1` (nontrivial `pi_1(S^1) = Z` killed by
   surjective `pi_2(CP^1) = Z -> Z`) and concrete real blow-up contrast (`Z/2Z` is nontrivial
   and admits no group isomorphism to the trivial group `1`). -/
theorem main :
    (∀ {K G1 G2 P : Grp} (f : GrpHom K G1) (g : GrpIso K G2)
      (i1 : GrpHom G1 P) (i2 : GrpHom G2 P),
      IsGrpPushout f g.toHom i1 i2 →
      Function.Bijective i1.toFun) ∧
    (∀ (L : FiberBundleLES),
      (IsTrivialGrp L.pi1F → Function.Bijective L.proj.toFun) ∧
      ((∀ a : L.pi1F.G, ∃ b : L.pi2B.G, L.boundary.toFun b = a) →
        Function.Bijective L.proj.toFun)) ∧
    (∀ (D : BlowUpPi1Data),
      Function.Bijective D.pS.toFun ∧
      Function.Bijective D.pE.toFun ∧
      Function.Bijective D.qE.toFun ∧
      Function.Bijective D.iU.toFun ∧
      Function.Bijective D.iU'.toFun ∧
      Function.Bijective D.piStar.toFun ∧
      (IsTrivialGrp D.pi1M ↔ IsTrivialGrp D.pi1M')) ∧
    ((∃ L : FiberBundleLES,
        L.pi2B = intGrp ∧ L.pi1F = intGrp ∧ L.pi1E = unitGrp ∧ L.pi1B = unitGrp ∧
        ¬ IsTrivialGrp L.pi1F ∧
        Function.Bijective L.proj.toFun) ∧
     (¬ IsTrivialGrp z2Grp ∧ IsEmpty (GrpIso z2Grp unitGrp))) := by
  sorry

end OMA.S_mo_440197
