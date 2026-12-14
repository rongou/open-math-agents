import Mathlib

namespace OMA.S_mo_279517

universe u

variable {p : ℕ} [Fact p.Prime]

/-- The strict Tate algebra in n variables, inside the formal power series algebra.
Its coefficients tend to zero off finite sets. -/
noncomputable def TateAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subalgebra ℚ_[p] (MvPowerSeries (Fin n) ℚ_[p]) :=
  { MvPowerSeries.IsRestricted.subring (fun _ : Fin n => (1 : ℝ)) with
    algebraMap_mem' := fun a => MvPowerSeries.isRestricted_C _ a }

/-- An affinoid space is specified contravariantly by its algebra. -/
structure Affinoid (p : ℕ) [Fact p.Prime] where
  Ring : Type u
  [commRing : CommRing Ring]
  [algebra : Algebra ℚ_[p] Ring]
  quotient : ∃ (n : ℕ) (q : TateAlgebra p n →ₐ[ℚ_[p]] Ring), Function.Surjective q

instance (A : Affinoid p) : CommRing A.Ring := A.commRing
instance (A : Affinoid p) : Algebra ℚ_[p] A.Ring := A.algebra

/-- Residues of rigid points are finite extensions of the base field. -/
structure ResidueField (p : ℕ) [Fact p.Prime] where
  Ring : Type u
  [field : Field Ring]
  [algebra : Algebra ℚ_[p] Ring]
  finite : Module.Finite ℚ_[p] Ring

instance (L : ResidueField p) : Field L.Ring := L.field
instance (L : ResidueField p) : Algebra ℚ_[p] L.Ring := L.algebra

def Affinoid.Point (A : Affinoid.{u} p) : Type u :=
  {m : Ideal A.Ring // ∃ (L : ResidueField.{u} p) (x : A.Ring →ₐ[ℚ_[p]] L.Ring),
    RingHom.ker x.toRingHom = m}

def Affinoid.pointMap {A B : Affinoid.{u} p} (f : A.Ring →ₐ[ℚ_[p]] B.Ring)
    (x : B.Point) : A.Point :=
  ⟨Ideal.comap f.toRingHom x.1, by
    obtain ⟨L, y, hy⟩ := x.2
    exact ⟨L, y.comp f, by rw [← hy]; rfl⟩⟩

/-- On a finite extension of the p-adic field, this is the closed unit ball. -/
def InValuationRing (L : ResidueField.{u} p) (a : L.Ring) : Prop :=
  letI : Algebra ℤ_[p] L.Ring :=
    ((algebraMap ℚ_[p] L.Ring).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  IsIntegral ℤ_[p] a

def Affinoid.IsRational (A : Affinoid.{u} p) (U : Set A.Point) : Prop :=
  ∃ (n : ℕ) (f : Fin n → A.Ring) (g : A.Ring),
    Ideal.span (insert g (Set.range f)) = ⊤ ∧
    ∀ (L : ResidueField.{u} p) (x : A.Ring →ₐ[ℚ_[p]] L.Ring),
      (⟨RingHom.ker x.toRingHom, ⟨L, x, rfl⟩⟩ : A.Point) ∈ U ↔
        x g ≠ 0 ∧ ∀ i, InValuationRing L (x (f i) / x g)

/-- The strong Tate topology on an affinoid, expressed by rational refinements. -/
def Affinoid.IsAdmissibleOpen (A : Affinoid.{u} p) (U : Set A.Point) : Prop :=
  ∃ cover : Set (Set A.Point),
    (∀ V ∈ cover, A.IsRational V) ∧ ⋃₀ cover = U ∧
    ∀ (T : Affinoid.{u} p) (a : A.Ring →ₐ[ℚ_[p]] T.Ring),
      (∀ x : T.Point, Affinoid.pointMap a x ∈ U) →
      ∃ refinement : Finset (Set T.Point),
        (∀ W ∈ refinement, T.IsRational W ∧
          ∃ V ∈ cover, ∀ x ∈ W, Affinoid.pointMap a x ∈ V) ∧
        ∀ x : T.Point, ∃ W ∈ refinement, x ∈ W

/-- A rigid space presented by an admissible affinoid atlas. On each overlap the
transition is an isomorphism specified on maps from all affinoid test spaces. -/
structure RigidSpace (p : ℕ) [Fact p.Prime] where
  Point : Type u
  Index : Type u
  chart : Index → Affinoid.{u} p
  incl : ∀ i, (chart i).Point ↪ Point
  covers : ∀ z : Point, ∃ (i : Index) (x : (chart i).Point), incl i x = z
  overlapOpen : ∀ i j, (chart i).IsAdmissibleOpen (incl i ⁻¹' Set.range (incl j))
  agrees : ∀ {T : Affinoid.{u} p} {i j : Index},
    ((chart i).Ring →ₐ[ℚ_[p]] T.Ring) → ((chart j).Ring →ₐ[ℚ_[p]] T.Ring) → Prop
  agreesOnPoints : ∀ {T : Affinoid.{u} p} {i j : Index}
    {a : (chart i).Ring →ₐ[ℚ_[p]] T.Ring} {b : (chart j).Ring →ₐ[ℚ_[p]] T.Ring},
    agrees a b → ∀ x : T.Point, incl i (Affinoid.pointMap a x) = incl j (Affinoid.pointMap b x)
  transition : ∀ {T : Affinoid.{u} p} {i j : Index} (a : (chart i).Ring →ₐ[ℚ_[p]] T.Ring),
    (∀ x : T.Point, incl i (Affinoid.pointMap a x) ∈ Set.range (incl j)) →
    ∃! b : (chart j).Ring →ₐ[ℚ_[p]] T.Ring, agrees a b
  agreesRefl : ∀ {T : Affinoid.{u} p} {i : Index} (a : (chart i).Ring →ₐ[ℚ_[p]] T.Ring),
    agrees a a
  agreesSymm : ∀ {T : Affinoid.{u} p} {i j : Index}
    {a : (chart i).Ring →ₐ[ℚ_[p]] T.Ring} {b : (chart j).Ring →ₐ[ℚ_[p]] T.Ring},
    agrees a b → agrees b a
  agreesTrans : ∀ {T : Affinoid.{u} p} {i j k : Index}
    {a : (chart i).Ring →ₐ[ℚ_[p]] T.Ring} {b : (chart j).Ring →ₐ[ℚ_[p]] T.Ring}
    {c : (chart k).Ring →ₐ[ℚ_[p]] T.Ring},
    agrees a b → agrees b c → agrees a c
  agreesComp : ∀ {T S : Affinoid.{u} p} {i j : Index}
    {a : (chart i).Ring →ₐ[ℚ_[p]] T.Ring} {b : (chart j).Ring →ₐ[ℚ_[p]] T.Ring},
    agrees a b → ∀ c : T.Ring →ₐ[ℚ_[p]] S.Ring, agrees (c.comp a) (c.comp b)

structure RigidSpace.MapToAffinoid (Z : RigidSpace.{u} p) (B : Affinoid.{u} p) where
  pullback : ∀ i : Z.Index, B.Ring →ₐ[ℚ_[p]] (Z.chart i).Ring
  compatible : ∀ {T : Affinoid.{u} p} {i j : Z.Index}
    {a : (Z.chart i).Ring →ₐ[ℚ_[p]] T.Ring} {b : (Z.chart j).Ring →ₐ[ℚ_[p]] T.Ring},
    Z.agrees a b → a.comp (pullback i) = b.comp (pullback j)

structure RigidSpace.GlobalSection (Z : RigidSpace.{u} p) where
  onChart : ∀ i : Z.Index, (Z.chart i).Ring
  compatible : ∀ {T : Affinoid.{u} p} {i j : Z.Index}
    {a : (Z.chart i).Ring →ₐ[ℚ_[p]] T.Ring} {b : (Z.chart j).Ring →ₐ[ℚ_[p]] T.Ring},
    Z.agrees a b → a (onChart i) = b (onChart j)

/--
https://mathoverflow.net/questions/279517, asked by Joël.

For a flat surjective map from a Tate rigid space Z to a Q_p-affinoid B,
an admissible affinoid open Y which is finite and surjective over B
is the locus where some idempotent global analytic function equals one.

The opening sentence specifies rigid analytic geometry in the sense of Tate.
The strong admissible topology uses rational refinements after affinoid pullback.
Points are maximal ideals, expressed as kernels of maps to finite extension fields.
The Tate algebra uses Mathlib's restricted series with every radius equal to one.
Rational inequalities are expressed via integrality over Z_p. See Bosch,
Lectures on Formal and Rigid Geometry, §§ 1.5, 1.6 and 1.10.
https://www.uni-muenster.de/IVV5WS/WebHop/user/weckerm/heft378.pdf

The sentence specifying Z and the open affinoid subset Y determines the atlas
presentation. An admissible affinoid atlas can include any given admissible
affinoid open Y. An overlap isomorphism is specified by its natural action on
maps from affinoids, which determine maps on the overlap by admissible gluing.
The Tate convention here includes nonseparated spaces, as in BGR 9.3.1/4
and Bosch § 1.12. Both surjectivity conditions refer to rigid points.
Finiteness of Y over B means module finiteness on their affinoid algebras.
Flatness over B is equivalent to flatness of the ring maps from the base algebra
to the chart algebras. In the sentence asking for e, a global analytic function
is a family of compatible chart sections, its idempotence holds on each chart,
and e equals one at a point when its residue equals one there.

For the doubled closed unit disc, the overlap has radius p⁻² and both charts
map to the base disc by the identity. I checked at p = 2, 3, 5 that for T equal
to 0, p², p and 1, the radius condition and integrality of T / p² agree.
The first two values lie in the overlap and the last two lie outside. I checked
the four pairs of constant chart idempotents in {0, 1}² against agreement
on the overlap and the locus of the first chart. No pair meets both conditions.

Not stated here: the explanation of Buzzard's footnote in its spectral-variety
setting, since the question asks the general implication before discussing that setting.
-/
theorem main :
    ∀ (B : Affinoid.{u} p) (Z : RigidSpace.{u} p)
      (f : Z.MapToAffinoid B) (Y : Z.Index),
      (∀ i, (f.pullback i).toRingHom.Flat) →
      (∀ b : B.Point, ∃ (i : Z.Index) (x : (Z.chart i).Point),
        Affinoid.pointMap (f.pullback i) x = b) →
      (f.pullback Y).Finite →
      Function.Surjective (Affinoid.pointMap (f.pullback Y)) →
      ∃ e : Z.GlobalSection,
        (∀ i, e.onChart i ^ 2 = e.onChart i) ∧
        ∀ (i : Z.Index) (x : (Z.chart i).Point),
          Z.incl i x ∈ Set.range (Z.incl Y) ↔ e.onChart i - 1 ∈ x.1 := by
  sorry

end OMA.S_mo_279517
