import Mathlib

namespace OMA.S_mo_77800

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

def finiteEtale (X : Scheme.{u}) : ObjectProperty (Over X) :=
  fun T => IsFinite T.hom ∧ Etale T.hom

abbrev FiniteEtale (X : Scheme.{u}) := (finiteEtale X).FullSubcategory

def fiber {X : Scheme.{u}} (x : Over X) : FiniteEtale X ⥤ Type u :=
  (finiteEtale X).ι ⋙ coyoneda.obj (op x)

structure Level (R : Type u) [CommRing R] (X : Scheme.{u}) where
  cover : FiniteEtale X
  sections : (Over X)ᵒᵖ ⥤ ModuleCat.{u} R
  represent : sections ⋙ forget (ModuleCat R) ≅ yoneda.obj cover.obj

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

abbrev Level.atPoint (F : Level R X) (T : Over X) := F.sections.obj (op T)

def Level.act {x : Over X} (F : Level R X) (g : Aut (fiber x))
    (a : F.atPoint x) : F.atPoint x :=
  F.represent.inv.app (op x) (g.hom.app F.cover (F.represent.hom.app (op x) a))

def Level.act_restrict {x : Over X} (F : Level R X) (g : Aut (fiber x))
    (T : FiniteEtale X) (p : x ⟶ T.obj) (a : F.atPoint T.obj) :
    F.act g (F.sections.map p.op a) =
      F.sections.map (g.hom.app T p).op a := by
  let f : T ⟶ F.cover := ObjectProperty.homMk (F.represent.hom.app (op T.obj) a)
  have h (q : x ⟶ T.obj) :
      F.represent.hom.app (op x) (F.sections.map q.op a) = q ≫ f.hom :=
    ConcreteCategory.congr_hom (F.represent.hom.naturality q.op) a
  have hg := ConcreteCategory.congr_hom (g.hom.naturality f) p
  change g.hom.app F.cover (p ≫ f.hom) = g.hom.app T p ≫ f.hom at hg
  apply (F.represent.app (op x)).toEquiv.injective
  exact (((F.represent.app (op x)).toEquiv.apply_symm_apply _).trans
    (congrArg (fun q : x ⟶ F.cover.obj => g.hom.app F.cover q) (h p))).trans
      (hg.trans (h (g.hom.app T p)).symm)

def Level.universal (F : Level R X) : F.atPoint F.cover.obj :=
  F.represent.inv.app (op F.cover.obj) (𝟙 _)

def Level.restrict_universal (F : Level R X) {T : Over X} (p : T ⟶ F.cover.obj) :
    F.sections.map p.op F.universal = F.represent.inv.app (op T) p := by
  simpa [Level.universal] using
    (ConcreteCategory.congr_hom (F.represent.inv.naturality p.op) (𝟙 F.cover.obj)).symm

noncomputable def Level.action {x : Over X} (F : Level R X) (g : Aut (fiber x)) :
    F.atPoint x →ₗ[R] F.atPoint x where
  toFun := F.act g
  map_add' a b := by
    let Y := F.cover.obj
    let : IsFinite Y.hom := F.cover.property.1
    let : Etale Y.hom := F.cover.property.2
    let P : FiniteEtale X :=
      ⟨Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom),
        (show IsFinite (pullback.fst Y.hom Y.hom ≫ Y.hom) from inferInstance),
        (show Etale (pullback.fst Y.hom Y.hom ≫ Y.hom) from inferInstance)⟩
    let p₁ : P.obj ⟶ Y := Over.homMk (pullback.fst Y.hom Y.hom) rfl
    let p₂ : P.obj ⟶ Y := Over.homMk (pullback.snd Y.hom Y.hom) pullback.condition.symm
    let a' : x ⟶ Y := F.represent.hom.app (op x) a
    let b' : x ⟶ Y := F.represent.hom.app (op x) b
    let q : x ⟶ P.obj :=
      Over.homMk (pullback.lift a'.left b'.left (by rw [Over.w a', Over.w b']))
        (by
          change pullback.lift _ _ _ ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = _
          rw [← Category.assoc, pullback.lift_fst, Over.w])
    have ha : F.sections.map q.op (F.sections.map p₁.op F.universal) = a := by
      rw [← ModuleCat.comp_apply, ← F.sections.map_comp, ← op_comp]
      have he : q ≫ p₁ = a' := by
        apply Over.OverMorphism.ext
        exact pullback.lift_fst _ _ _
      rw [he, F.restrict_universal]
      exact (F.represent.app (op x)).toEquiv.symm_apply_apply a
    have hb : F.sections.map q.op (F.sections.map p₂.op F.universal) = b := by
      rw [← ModuleCat.comp_apply, ← F.sections.map_comp, ← op_comp]
      have he : q ≫ p₂ = b' := by
        apply Over.OverMorphism.ext
        exact pullback.lift_snd _ _ _
      rw [he, F.restrict_universal]
      exact (F.represent.app (op x)).toEquiv.symm_apply_apply b
    rw [← ha, ← hb, ← map_add, F.act_restrict g P, F.act_restrict g P, F.act_restrict g P, map_add]
  map_smul' r a := by
    let p : x ⟶ F.cover.obj := F.represent.hom.app (op x) a
    have ha : F.sections.map p.op F.universal = a :=
      (F.restrict_universal p).trans ((F.represent.app (op x)).toEquiv.symm_apply_apply a)
    change F.act g (r • a) = r • F.act g a
    rw [← ha, ← map_smul, F.act_restrict g F.cover, F.act_restrict g F.cover, map_smul]

def Level.action_natural {x : Over X} {F G : Level R X}
    (t : F.sections ⟶ G.sections) (g : Aut (fiber x)) (a : F.atPoint x) :
    t.app (op x) (F.action g a) = G.action g (t.app (op x) a) := by
  let p : x ⟶ F.cover.obj := F.represent.hom.app (op x) a
  have ha : F.sections.map p.op F.universal = a :=
    (F.restrict_universal p).trans ((F.represent.app (op x)).toEquiv.symm_apply_apply a)
  rw [← ha]
  change t.app (op x) (F.act g (F.sections.map p.op F.universal)) =
    G.act g (t.app (op x) (F.sections.map p.op F.universal))
  rw [F.act_restrict g F.cover]
  have ht (q : x ⟶ F.cover.obj) :
      t.app (op x) (F.sections.map q.op F.universal) =
        G.sections.map q.op (t.app (op F.cover.obj) F.universal) :=
    ConcreteCategory.congr_hom (t.naturality q.op) F.universal
  rw [ht p, ht (g.hom.app F.cover p), G.act_restrict g F.cover]

structure AdicSystem (R : Type u) [CommRing R] (X : Scheme.{u}) where
  level : ℕ → Level R X
  transition : (n : ℕ) → (level (n + 1)).sections ⟶ (level n).sections

def AdicSystem.IsLisse (F : AdicSystem R X) (x : Over X) (m : Ideal R) : Prop :=
  ∃ r : ℕ, ∃ b : ∀ n : ℕ, (F.level n).atPoint x ≃ₗ[R] (Fin r → R ⧸ m ^ (n + 1)),
    ∀ (n : ℕ) (v : (F.level (n + 1)).atPoint x) (i : Fin r),
      b n ((F.transition n).app (op x) v) i =
        Ideal.Quotient.factor (m.pow_le_pow_right (Nat.le_succ (n + 1))) (b (n + 1) v i)

def AdicSystem.compatible (F : AdicSystem R X) (T : Over X) :
    Submodule R (∀ n : ℕ, (F.level n).atPoint T) where
  carrier := {v | ∀ n, (F.transition n).app (op T) (v (n + 1)) = v n}
  zero_mem' n := map_zero ((F.transition n).app (op T)).hom
  add_mem' {a b} ha hb n := by
    change ((F.transition n).app (op T)).hom (a (n + 1) + b (n + 1)) = a n + b n
    rw [map_add, ha n, hb n]
  smul_mem' r v hv n := by
    change ((F.transition n).app (op T)).hom (r • v (n + 1)) = r • v n
    rw [map_smul, hv n]

def AdicSystem.restrict (F : AdicSystem R X) {T U : Over X} (f : T ⟶ U) :
    F.compatible U →ₗ[R] F.compatible T where
  toFun v := ⟨fun n => (F.level n).sections.map f.op (v.val n), fun n => by
    have h := ConcreteCategory.congr_hom ((F.transition n).naturality f.op) (v.val (n + 1))
    change (F.transition n).app (op T) ((F.level (n + 1)).sections.map f.op (v.val (n + 1))) =
      (F.level n).sections.map f.op ((F.transition n).app (op U) (v.val (n + 1))) at h
    exact h.trans (congrArg (fun a => (F.level n).sections.map f.op a) (v.property n))⟩
  map_add' a b := Subtype.ext (funext fun n =>
    map_add ((F.level n).sections.map f.op).hom (a.val n) (b.val n))
  map_smul' r a := Subtype.ext (funext fun n =>
    map_smul ((F.level n).sections.map f.op).hom r (a.val n))

noncomputable def AdicSystem.action (F : AdicSystem R X) {x : Over X} (g : Aut (fiber x)) :
    F.compatible x →ₗ[R] F.compatible x where
  toFun v := ⟨fun n => (F.level n).action g (v.val n), fun n =>
    (Level.action_natural (F.transition n) g (v.val (n + 1))).trans
      (congrArg ((F.level n).action g) (v.property n))⟩
  map_add' a b := Subtype.ext (funext fun n =>
    map_add ((F.level n).action g) (a.val n) (b.val n))
  map_smul' r a := Subtype.ext (funext fun n =>
    map_smul ((F.level n).action g) r (a.val n))

open scoped TensorProduct

noncomputable def integersSubring (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] : Subring E :=
  letI : Algebra ℤ_[l] E := ((algebraMap ℚ_[l] E).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra
  (integralClosure ℤ_[l] E).toSubring

abbrev Integers (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra ℚ_[l] E] :=
  ↥(integersSubring l E)

noncomputable def coefficientMaximalIdeal (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] : Ideal (Integers l E) :=
  (Ideal.span ({(l : Integers l E)} : Set (Integers l E))).radical

noncomputable instance integersAlgebraicClosure (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] : Algebra (Integers l E) (AlgebraicClosure E) :=
  ((algebraMap E (AlgebraicClosure E)).comp (integersSubring l E).subtype).toAlgebra

/--
Lars, https://mathoverflow.net/questions/77800

For a connected scheme of finite type over any field of characteristic p and
a prime l different from p, restriction to a geometric point identifies
global sections of a lisse algebraic-closure-of-Q_l sheaf with the vectors
fixed by the étale fundamental group of the scheme at that point.

The question asks whether the formula also holds when k is not algebraically
closed. Thus k is arbitrary and connectedness refers to X itself. The
geometric point x is a map from the spectrum of an algebraically closed field.
Following the description of the covers X_n and their geometric fibers, each
integral level is the module sheaf represented on the slice by a finite étale
X-scheme. The fundamental group is the automorphism group of the geometric
fiber functor on those covers.
This uses the conventions of https://stacks.math.columbia.edu/tag/0BND
and https://stacks.math.columbia.edu/tag/0DV4.

Following the projective system over O_E / m^n in the question, the levels
start at exponent one and have compatible finite free fibers, expressed
using a basis at x. The maximal ideal of O_E is the radical of (l).
The integral sections and stalk are the respective inverse limits. Scalar
extension from O_E to the algebraic closure of E, which is an algebraic closure
of Q_l, gives the requested characteristic-zero sections and stalk. The
conclusion states injectivity of the restriction and that its image consists
of precisely the fixed vectors.

Not stated here: the smooth-curve K(pi,1) observation concerns higher
cohomology and is separate from the degree-zero question.

For X = Spec F_3 and l = 5, a numerical check at exponents one through
three compared the degree-one components in the orbit decomposition of
the finite étale cover with the fixed vectors of Frobenius. The trivial,
sign and coordinate-swap actions on rank-two fibers agreed in each case,
including their reductions to the preceding level.
-/
theorem main : ∀ (k : Type u) [Field k] (p : ℕ) [CharP k p]
    (l : ℕ) [Fact l.Prime] (hl : l ≠ p)
    (X : Scheme.{u}) [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (F : AdicSystem (Integers l E) X)
    (hF : F.IsLisse (Over.mk x) (coefficientMaximalIdeal l E)),
    let restriction := (F.restrict (Over.homMk x (Category.comp_id x) :
      Over.mk x ⟶ Over.mk (𝟙 X))).baseChange (AlgebraicClosure E)
    Function.Injective restriction ∧
      ∀ v, v ∈ LinearMap.range restriction ↔
        ∀ g : Aut (fiber (Over.mk x)), ((F.action g).baseChange (AlgebraicClosure E)) v = v := by
  sorry

end OMA.S_mo_77800
