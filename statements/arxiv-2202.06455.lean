import Mathlib

/-!
# On boundedness of singularities and minimal log discrepancies of Kollár components

Source: https://arxiv.org/abs/2202.06455
Credit: @TeranUpchurch

Formalizes Conjecture 1.6 (BDD for `mld^K`) of Ziquan Zhuang,
*On boundedness of singularities and minimal log discrepancies of Kollár components*
(arXiv:2202.06455): for every positive integer `n` and every DCC subset `I ⊆ [0, 1]`,
there exists a constant `A` depending only on `n` and `I` such that every klt pair
`(X, Δ)` over an algebraically closed field of characteristic `0` with `Coef(Δ) ⊆ I`
and every point `η ∈ X` of codimension `n` has minimal log discrepancy of Kollár
components `mld^K(η, X, Δ) ≤ A`.
-/

namespace OMA.S_arxiv_2202_06455

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped BigOperators Classical

universe u

noncomputable section

/-- The spectrum of a base field `k`. -/
abbrev FieldSpec (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- A normal algebraic variety over a field `k`: an integral, locally Noetherian,
separated scheme of finite type over `Spec k` whose local rings are integrally closed. -/
structure NormalVariety (k : Type u) [Field k] where
  X : Scheme.{u}
  struc : X ⟶ FieldSpec k
  [isIntegral : IsIntegral X]
  [isLocallyNoetherian : IsLocallyNoetherian X]
  [isSeparated : IsSeparated struc]
  [locallyOfFiniteType : LocallyOfFiniteType struc]
  [quasiCompact : QuasiCompact struc]
  normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

instance {k : Type u} [Field k] (V : NormalVariety k) : IsIntegral V.X :=
  V.isIntegral

instance {k : Type u} [Field k] (V : NormalVariety k) : IsLocallyNoetherian V.X :=
  V.isLocallyNoetherian

/-- The canonical ring homomorphism from the base field `k` into the stalk at `x`. -/
def stalkMapFromBase {k : Type u} [Field k] (V : NormalVariety k) (x : V.X) :
    k →+* V.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.struc.app ⊤ ≫
    V.X.presheaf.germ ⊤ x trivial).hom

/-- The `k`-algebra structure on the stalk at `x`. -/
abbrev stalkAlgebra {k : Type u} [Field k] (V : NormalVariety k) (x : V.X) :
    Algebra k (V.X.presheaf.stalk x) :=
  (stalkMapFromBase V x).toAlgebra

/-- The `k`-algebra structure on the function field of `V`. -/
abbrev funcFieldAlgebra {k : Type u} [Field k] (V : NormalVariety k) :
    Algebra k V.X.functionField :=
  stalkAlgebra V (genericPoint V.X)

/-- The canonical `IsScalarTower` relating `k`, the stalk at `x`, and the function field. -/
abbrev stalkFuncFieldScalarTower {k : Type u} [Field k] (V : NormalVariety k) (x : V.X) :
    @IsScalarTower k (V.X.presheaf.stalk x) V.X.functionField
      (stalkAlgebra V x).toSMul inferInstance (funcFieldAlgebra V).toSMul := by
  let : Algebra k (V.X.presheaf.stalk x) := stalkAlgebra V x
  let : Algebra k V.X.functionField := funcFieldAlgebra V
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  change (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial)
      ((V.struc.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) =
    algebraMap (V.X.presheaf.stalk x) V.X.functionField
      ((V.X.presheaf.germ ⊤ x trivial)
        ((V.struc.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)))
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  exact (Scheme.algebraMap_germ_eq_germToFunctionField V.X (U := ⊤) (x := x) trivial
    ((V.struc.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a))).symm

/-- A `k`-morphism between normal varieties that is proper and birational (restricts to an
isomorphism between nonempty open subschemes). -/
structure ProperBirationalHom {k : Type u} [Field k] (W V : NormalVariety k) where
  hom : W.X ⟶ V.X
  commBase : hom ≫ V.struc = W.struc
  [isProper : IsProper hom]
  U : W.X.Opens
  U' : V.X.Opens
  hU : Nonempty U
  hU' : Nonempty U'
  iso : U.toScheme ≅ U'.toScheme
  comm : U.ι ≫ hom = iso.hom ≫ U'.ι

/-- The induced `k`-algebra isomorphism `K(V) ≃ₐ[k] K(W)` on function fields of a proper
birational `k`-morphism `W → V`. -/
def IsFuncFieldIso {k : Type u} [Field k] {W V : NormalVariety k}
    (π : ProperBirationalHom W V)
    (φ : @AlgEquiv k V.X.functionField W.X.functionField _ _ _
      (funcFieldAlgebra V) (funcFieldAlgebra W)) : Prop :=
  ∀ (O : V.X.Opens) [Nonempty O] [Nonempty (π.hom ⁻¹ᵁ O)] (s : Γ(V.X, O)),
    φ (V.X.germToFunctionField O s) =
      W.X.germToFunctionField (π.hom ⁻¹ᵁ O) (π.hom.app O s)

/-- A Weil `ℝ`-divisor on a normal variety `V`: a function `V.X → ℝ` with finite support
contained in the codimension-`1` points of `V`. -/
def IsWeilDiv {k : Type u} [Field k] (V : NormalVariety k) (D : V.X → ℝ) : Prop :=
  (Function.support D).Finite ∧ ∀ z : V.X, D z ≠ 0 → Order.coheight z = 1

/-- A Weil divisor on a normal variety `V` is (integral) Cartier if it is locally the
principal divisor of a nonzero rational function. -/
def IsCartierDiv {k : Type u} [Field k] (V : NormalVariety k) (D : V.X → ℝ) : Prop :=
  IsWeilDiv V D ∧
  ∀ x : V.X, ∃ (O : V.X.Opens) (f : V.X.functionField),
    x ∈ O ∧ f ≠ 0 ∧
    ∀ z : V.X, z ∈ O → Order.coheight z = 1 → D z = (V.X.ord f z : ℝ)

/-- A Weil `ℝ`-divisor is `ℚ`-Cartier if some positive integer multiple is Cartier. -/
def IsQCartierDiv {k : Type u} [Field k] (V : NormalVariety k) (D : V.X → ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsCartierDiv V ((m : ℝ) • D)

/-- A Weil `ℝ`-divisor is `ℝ`-Cartier if it is a finite `ℝ`-linear combination of Cartier
divisors. -/
def IsRCartierDiv {k : Type u} [Field k] (V : NormalVariety k) (D : V.X → ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (C : Fin m → V.X → ℝ),
    (∀ i, IsCartierDiv V (C i)) ∧ D = ∑ i, c i • C i

/-- `D'` is the pullback of a Cartier divisor `D` along a proper birational morphism `π`
with induced function field map `φ`. -/
def IsCartierPullback {k : Type u} [Field k] {W V : NormalVariety k}
    (π : ProperBirationalHom W V) (φ : V.X.functionField →+* W.X.functionField)
    (D : V.X → ℝ) (D' : W.X → ℝ) : Prop :=
  IsCartierDiv V D ∧ IsCartierDiv W D' ∧
  ∀ (O : V.X.Opens) (f : V.X.functionField),
    f ≠ 0 →
    (∀ z : V.X, z ∈ O → Order.coheight z = 1 → D z = (V.X.ord f z : ℝ)) →
    ∀ w : W.X, π.hom.base w ∈ O → Order.coheight w = 1 →
      D' w = (W.X.ord (φ f) w : ℝ)

/-- `D'` is the pullback of an `ℝ`-Cartier divisor `D` along `π`. -/
def IsRCartierPullback {k : Type u} [Field k] {W V : NormalVariety k}
    (π : ProperBirationalHom W V) (φ : V.X.functionField →+* W.X.functionField)
    (D : V.X → ℝ) (D' : W.X → ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (C : Fin m → V.X → ℝ) (C' : Fin m → W.X → ℝ),
    (∀ i, IsCartierPullback π φ (C i) (C' i)) ∧
    D = ∑ i, c i • C i ∧
    D' = ∑ i, c i • C' i

/-- `K_V` is the canonical divisor on `V` associated to a `K(V)`-basis `b` of
`Ω^1_{K(V)/k}` (i.e. the divisor of the top rational form `b 0 ∧ ... ∧ b (d-1)`). -/
def IsCanonicalDiv {k : Type u} [Field k] (V : NormalVariety k) (d : ℕ)
    (b : letI := funcFieldAlgebra V
         Module.Basis (Fin d) V.X.functionField (KaehlerDifferential k V.X.functionField))
    (K_V : V.X → ℝ) : Prop :=
  letI := funcFieldAlgebra V
  IsWeilDiv V K_V ∧
  ∀ (z : V.X), Order.coheight z = 1 →
    letI := stalkAlgebra V z
    letI := stalkFuncFieldScalarTower V z
    ∀ (e : Module.Basis (Fin d) (V.X.presheaf.stalk z)
            (KaehlerDifferential k (V.X.presheaf.stalk z)))
      (eK : Module.Basis (Fin d) V.X.functionField
            (KaehlerDifferential k V.X.functionField)),
      (∀ i, eK i = KaehlerDifferential.map k k (V.X.presheaf.stalk z) V.X.functionField (e i)) →
      K_V z = (V.X.ord (Matrix.det (fun i j : Fin d => eK.repr (b j) i)) z : ℝ)

/-- Compatibility of bases of Kähler differentials along a birational `k`-algebra
isomorphism `φ : K(V) ≃ₐ[k] K(W)`. -/
def CompatibleDiffBasis {k : Type u} [Field k] {W V : NormalVariety k} (d : ℕ)
    (φ : @AlgEquiv k V.X.functionField W.X.functionField _ _ _
      (funcFieldAlgebra V) (funcFieldAlgebra W))
    (bV : letI := funcFieldAlgebra V
          Module.Basis (Fin d) V.X.functionField (KaehlerDifferential k V.X.functionField))
    (bW : letI := funcFieldAlgebra W
          Module.Basis (Fin d) W.X.functionField (KaehlerDifferential k W.X.functionField)) :
    Prop :=
  letI := funcFieldAlgebra V
  letI := funcFieldAlgebra W
  letI : Algebra V.X.functionField W.X.functionField := φ.toRingHom.toAlgebra
  letI : IsScalarTower k V.X.functionField W.X.functionField :=
    IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  ∀ j : Fin d, bW j = KaehlerDifferential.map k k V.X.functionField W.X.functionField (bV j)

/-- A pair `(V, Δ)` is Kawamata log terminal (klt) if `Δ` is an effective Weil `ℝ`-divisor,
`K_V + Δ` is `ℝ`-Cartier, and every divisor over `V` has strictly positive log discrepancy. -/
def IsKlt {k : Type u} [Field k] (V : NormalVariety k) (Δ : V.X → ℝ) : Prop :=
  letI := funcFieldAlgebra V
  IsWeilDiv V Δ ∧ (∀ z : V.X, 0 ≤ Δ z) ∧
  ∃ (d : ℕ)
    (bV : Module.Basis (Fin d) V.X.functionField (KaehlerDifferential k V.X.functionField))
    (K_V : V.X → ℝ),
    IsCanonicalDiv V d bV K_V ∧
    IsRCartierDiv V (K_V + Δ) ∧
    ∀ (W : NormalVariety k) (π : ProperBirationalHom W V)
      (φ : @AlgEquiv k V.X.functionField W.X.functionField _ _ _
        (funcFieldAlgebra V) (funcFieldAlgebra W)),
      IsFuncFieldIso π φ →
      letI := funcFieldAlgebra W
      ∀ (bW : Module.Basis (Fin d) W.X.functionField (KaehlerDifferential k W.X.functionField))
        (K_W : W.X → ℝ) (P : W.X → ℝ),
        CompatibleDiffBasis d φ bV bW →
        IsCanonicalDiv W d bW K_W →
        IsRCartierPullback π φ.toRingHom (K_V + Δ) P →
        ∀ e : W.X, Order.coheight e = 1 →
          0 < 1 + K_W e - P e

/-- A pair `(V, Γ)` is purely log terminal (plt) if `Γ` is a boundary (`0 ≤ Γ ≤ 1`),
`K_V + Γ` is `ℝ`-Cartier, and every exceptional divisor over `V` has strictly positive
log discrepancy. -/
def IsPlt {k : Type u} [Field k] (V : NormalVariety k) (Γ : V.X → ℝ) : Prop :=
  letI := funcFieldAlgebra V
  IsWeilDiv V Γ ∧ (∀ z : V.X, 0 ≤ Γ z ∧ Γ z ≤ 1) ∧
  ∃ (d : ℕ)
    (bV : Module.Basis (Fin d) V.X.functionField (KaehlerDifferential k V.X.functionField))
    (K_V : V.X → ℝ),
    IsCanonicalDiv V d bV K_V ∧
    IsRCartierDiv V (K_V + Γ) ∧
    ∀ (W : NormalVariety k) (π : ProperBirationalHom W V)
      (φ : @AlgEquiv k V.X.functionField W.X.functionField _ _ _
        (funcFieldAlgebra V) (funcFieldAlgebra W)),
      IsFuncFieldIso π φ →
      letI := funcFieldAlgebra W
      ∀ (bW : Module.Basis (Fin d) W.X.functionField (KaehlerDifferential k W.X.functionField))
        (K_W : W.X → ℝ) (P : W.X → ℝ),
        CompatibleDiffBasis d φ bV bW →
        IsCanonicalDiv W d bW K_W →
        IsRCartierPullback π φ.toRingHom (K_V + Γ) P →
        ∀ e : W.X, Order.coheight e = 1 → 2 ≤ Order.coheight (π.hom.base e) →
          0 < 1 + K_W e - P e

/-- Non-vanishing locus of a nonzero section `g ∈ H^0(V_U, O_W(m L))` of a Cartier divisor `L`
on an open `V_U ⊆ W.X`. -/
def nonVanishingSet {k : Type u} [Field k] (W : NormalVariety k)
    (L : W.X → ℝ) (m : ℕ) (g : W.X.functionField) (V_U : W.X.Opens) : Set W.X :=
  { y : W.X | y ∈ V_U ∧
    ∃ (O : W.X.Opens) (h : W.X.functionField),
      y ∈ O ∧ O ≤ V_U ∧ h ≠ 0 ∧
      (∀ w : W.X, w ∈ O → Order.coheight w = 1 → L w = (W.X.ord h w : ℝ)) ∧
      ∃ u : (W.X.presheaf.stalk y)ˣ,
        algebraMap (W.X.presheaf.stalk y) W.X.functionField u = g * h ^ m }

/-- A Cartier divisor `L` on `W` is `π`-ample if over every affine open `U ⊆ V`, the affine
non-vanishing loci of global sections of `O_W(m L)` over `π⁻¹(U)` (`m ≥ 1`) form a basis for
the topology of `π⁻¹(U)`. -/
def IsRelAmpleCartier {k : Type u} [Field k] {W V : NormalVariety k}
    (π : W.X ⟶ V.X) (L : W.X → ℝ) : Prop :=
  IsCartierDiv W L ∧
  ∀ (U : V.X.Opens), IsAffineOpen U →
    let V_U := π ⁻¹ᵁ U
    ∀ (y : W.X) (O : W.X.Opens), y ∈ O → O ≤ V_U →
      ∃ (m : ℕ) (g : W.X.functionField) (A : W.X.Opens),
        1 ≤ m ∧ g ≠ 0 ∧
        (∀ w : W.X, w ∈ V_U → Order.coheight w = 1 →
          (0 : ℝ) ≤ (W.X.ord g w : ℝ) + (m : ℝ) * L w) ∧
        IsAffineOpen A ∧
        (A : Set W.X) = nonVanishingSet W L m g V_U ∧
        y ∈ A ∧ A ≤ O

/-- A `ℚ`-Cartier divisor `D` on `W` is `π`-ample if some positive integer multiple is a
`π`-ample Cartier divisor. -/
def IsRelAmpleQCartier {k : Type u} [Field k] {W V : NormalVariety k}
    (π : W.X ⟶ V.X) (D : W.X → ℝ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ IsRelAmpleCartier π ((r : ℝ) • D)

/-- There exists a Kollár component `E` over `η ∈ (V, Δ)` with log discrepancy `a`. -/
def HasKollarComponentWithLogDiscrepancy {k : Type u} [Field k]
    (V : NormalVariety k) (Δ : V.X → ℝ) (η : V.X) (a : ℝ) : Prop :=
  ∃ (U : NormalVariety k) (j : U.X ⟶ V.X) (_ : IsOpenImmersion j) (_ : IsAffine U.X)
    (ηU : U.X),
    j ≫ V.struc = U.struc ∧ j.base ηU = η ∧
    let ΔU : U.X → ℝ := fun z => Δ (j.base z)
    ∃ (Y : NormalVariety k) (π : ProperBirationalHom Y U) (e : Y.X),
      Order.coheight e = 1 ∧ π.hom.base e = ηU ∧
      let F : Y.X → ℝ := fun w => if w = e then 1 else 0
      let ΔY : Y.X → ℝ := fun w =>
        if Order.coheight w = 1 ∧ w ≠ e ∧ Order.coheight (π.hom.base w) = 1
        then ΔU (π.hom.base w)
        else 0
      IsRelAmpleQCartier π.hom (-F) ∧
      (∃ (Y₀ : NormalVariety k) (j₀ : Y₀.X ⟶ Y.X) (_ : IsOpenImmersion j₀),
        j₀ ≫ Y.struc = Y₀.struc ∧
        (∀ y : Y.X, y ∈ closure ({e} : Set Y.X) → y ∈ Set.range j₀.base) ∧
        IsPlt Y₀ (fun w => (ΔY + F) (j₀.base w))) ∧
      ∃ (φ : @AlgEquiv k U.X.functionField Y.X.functionField _ _ _
          (funcFieldAlgebra U) (funcFieldAlgebra Y)),
        IsFuncFieldIso π φ ∧
        letI := funcFieldAlgebra U
        letI := funcFieldAlgebra Y
        ∃ (d : ℕ)
          (bU : Module.Basis (Fin d) U.X.functionField (KaehlerDifferential k U.X.functionField))
          (bY : Module.Basis (Fin d) Y.X.functionField (KaehlerDifferential k Y.X.functionField))
          (K_U : U.X → ℝ) (K_Y : Y.X → ℝ) (P : Y.X → ℝ),
          CompatibleDiffBasis d φ bU bY ∧
          IsCanonicalDiv U d bU K_U ∧
          IsCanonicalDiv Y d bY K_Y ∧
          IsRCartierPullback π φ.toRingHom (K_U + ΔU) P ∧
          a = 1 + K_Y e - P e

/-- Conjecture 1.6 (BDD for `mld^K`) of Ziquan Zhuang (arXiv:2202.06455):
for any `n ≥ 1` and any DCC set `I ⊆ [0, 1]`, there exists a constant `A` depending only on
`n` and `I` such that every klt pair `(X, Δ)` over an algebraically closed field of
characteristic `0` with `Coef(Δ) ⊆ I` and every point `η ∈ X` of codimension `n` admits a
Kollár component over `η ∈ (X, Δ)` of log discrepancy at most `A`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (I : Set ℝ), I ⊆ Set.Icc 0 1 → I.IsWF →
    ∃ A : ℝ,
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
        (V : NormalVariety k) (Δ : V.X → ℝ),
        IsKlt V Δ →
        (∀ z : V.X, Δ z ≠ 0 → Δ z ∈ I) →
        ∀ (η : V.X), Order.coheight η = (n : ℕ∞) →
        ∃ a : ℝ, HasKollarComponentWithLogDiscrepancy V Δ η a ∧ a ≤ A := by
  sorry

end

end OMA.S_arxiv_2202_06455
