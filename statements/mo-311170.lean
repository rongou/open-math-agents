import Mathlib

namespace OMA.S_mo_311170

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

universe u

/-- The identity section, viewed as a map over the base. -/
noncomputable def unitOver {S : Scheme.{u}} (G : CommGrp (Over S)) :
    Over.mk (𝟙 S) ⟶ G.X :=
  1

/-- Multiplication by m on a commutative group scheme. -/
noncomputable def multiplication {S : Scheme.{u}} (G : CommGrp (Over S)) (m : ℕ) :
    G.X ⟶ G.X :=
  (𝟙 G.X) ^ m

/-- The finite torsion levels of a Barsotti–Tate group over a scheme. -/
structure PDivisibleGroup (p : ℕ) (S : Scheme.{u}) where
  levels : ℕ ⥤ CommGrp (Over S)
  height : S → ℕ
  locallyConstantHeight : IsLocallyConstant height
  finite : ∀ n, IsFinite (levels.obj n).X.hom
  flat : ∀ n, Flat (levels.obj n).X.hom
  finitePresentation : ∀ n, LocallyOfFinitePresentation (levels.obj n).X.hom
  rank : ∀ n s, (levels.obj n).X.hom.finrank s = p ^ (n * height s)
  killed : ∀ n, multiplication (levels.obj n) (p ^ n) = 1
  kernel : ∀ n, IsPullback
    ((CommGrp.forget (Over S)).map (levels.map (homOfLE (Nat.le_succ n)))).left
    (levels.obj n).X.hom
    (multiplication (levels.obj (n + 1)) (p ^ n)).left
    (unitOver (levels.obj (n + 1))).left

/-- Each point has an affine open neighbourhood on which some power of p vanishes. -/
def LocallyNilpotentPrime (p : ℕ) (S : Scheme.{u}) : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧
    ∃ N : ℕ, (p : Γ(S, U)) ^ N = 0

variable {S V : Scheme.{u}}

/-- The identity section of the group after base change along u. -/
noncomputable def baseChangeUnit (u : V ⟶ S) (G : CommGrp (Over S)) :
    V ⟶ pullback G.X.hom u :=
  pullback.lift (u ≫ (unitOver G).left) (𝟙 V) (by
    rw [Category.assoc, Over.w (unitOver G)]
    simp)

/-- The augmentation ideal of the algebra of functions on the base-changed group. -/
noncomputable def augmentationIdeal (u : V ⟶ S) (G : CommGrp (Over S)) :
    Ideal Γ(pullback G.X.hom u, ⊤) :=
  RingHom.ker (baseChangeUnit u G).appTop.hom

/-- Restriction on the cotangent modules at the identity, computed as I/I². -/
noncomputable def cotangentMap (u : V ⟶ S) {G H : CommGrp (Over S)} (f : G ⟶ H) :
    letI := (pullback.snd H.X.hom u).appTop.hom.toAlgebra
    letI := (pullback.snd G.X.hom u).appTop.hom.toAlgebra
    (augmentationIdeal u H).Cotangent →ₗ[Γ(V, ⊤)] (augmentationIdeal u G).Cotangent := by
  let g : G.X ⟶ H.X := (CommGrp.forget (Over S)).map f
  let gV : pullback G.X.hom u ⟶ pullback H.X.hom u :=
    pullback.map G.X.hom u H.X.hom u g.left (𝟙 V) (𝟙 S)
      (by simp) (by simp)
  have overBase : gV ≫ pullback.snd H.X.hom u = pullback.snd G.X.hom u := by
    simp only [gV, pullback.map, pullback.lift_snd, Category.comp_id]
  have preservesUnit : baseChangeUnit u G ≫ gV = baseChangeUnit u H := by
    let _ : IsMonHom g := f.hom.hom.isMonHom_hom
    have h : (unitOver G).left ≫ g.left = (unitOver H).left :=
      congrArg (fun z : Over.mk (𝟙 S) ⟶ H.X => z.left)
        (MonObj.one_comp (X := Over.mk (𝟙 S)) g)
    apply pullback.hom_ext
    · simp only [Category.assoc, gV, pullback.map, pullback.lift_fst, baseChangeUnit,
        pullback.lift_fst_assoc, h]
    · simp only [Category.assoc, overBase, baseChangeUnit, pullback.lift_snd]
  letI := (pullback.snd H.X.hom u).appTop.hom.toAlgebra
  letI := (pullback.snd G.X.hom u).appTop.hom.toAlgebra
  let restrict : Γ(pullback H.X.hom u, ⊤) →ₐ[Γ(V, ⊤)] Γ(pullback G.X.hom u, ⊤) :=
    { gV.appTop.hom with
      commutes' := fun r => by
        change ((pullback.snd H.X.hom u).appTop ≫ gV.appTop) r =
          (pullback.snd G.X.hom u).appTop r
        rw [← Scheme.Hom.comp_appTop, overBase] }
  exact Ideal.mapCotangent (augmentationIdeal u H) (augmentationIdeal u G) restrict (by
    intro x hx
    change (baseChangeUnit u H).appTop x = 0 at hx
    change ((gV.appTop ≫ (baseChangeUnit u G).appTop) x) = 0
    rwa [← Scheme.Hom.comp_appTop, preservesUnit])

/--
MathOverflow 311170, Differential of p-divisible groups, asked by slinshady.
https://mathoverflow.net/questions/311170

For a prime p locally nilpotent on the base of a p-divisible group X, the pullbacks
of relative differentials to the identity stabilize under restriction from level
l to level k whenever l ≥ k ≥ N and p^N vanishes on the base in question.

The setting describes X[p^n] as the finite locally free kernel of multiplication
by p^n. The definition uses the standard equivalent presentation of X by these
torsion levels, with locally constant height and level zero the trivial group.
The question specifies the identity pullback and asks for independence of k.
This is expressed as bijectivity of the canonical restriction on I/I², the
conormal module of the identity and hence the affine module of that pullback.
The setting says locally nilpotent and the question gives k ≥ N. Accordingly,
N is any exponent valid on the affine open under consideration. Checking the
maps on affine opens expresses the sheaf isomorphism over the region with that
exponent and includes the case of a uniform exponent on S.

Numerical controls used the multiplicative p-divisible group over ℤ/p^Nℤ for
p = 2, 3 and N = 1, 2, 3. For levels 0 through N + 2, we computed the linear
term of (1 + t)^(p^k) modulo t² to determine the cyclic cotangent module at
each level. The inclusions preserve the coordinate t. We enumerated the images
of coefficient reduction for every pair k ≤ l in that range and found that
the restriction is bijective exactly when k ≥ N or k = l.

Fargues gives the torsion-level presentation in Lemma 6 and the quotient
formula yielding the threshold after Theorem 4 in
https://webusers.imj-prg.fr/~laurent.fargues/coursChine2.pdf#page=13
-/
theorem main :
    ∀ (p : ℕ) (hp : p.Prime) (S : Scheme.{u})
      (hnil : LocallyNilpotentPrime p S) (X : PDivisibleGroup p S)
      (U : S.Opens) (hU : IsAffineOpen U) (N : ℕ) (hN : (p : Γ(S, U)) ^ N = 0)
      (k l : ℕ) (hk : N ≤ k) (hkl : k ≤ l),
      Function.Bijective (cotangentMap U.ι (X.levels.map (homOfLE hkl))) := by
  sorry

end OMA.S_mo_311170
