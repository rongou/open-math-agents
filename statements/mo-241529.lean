import Mathlib

/-!
# The Borel construction of the permutation bundle over configurations

Source: https://mathoverflow.net/questions/241529

Here real projective space is the quotient of nonzero vectors by proportionality,
equivalently the space of one-dimensional subspaces. The result holds for every
configuration size, every compact group acting continuously on this projective
space, and every free Hausdorff space for that group. For the diagram in the post,
take the group to be the unit quaternions, acting through the rotation double
cover, and the free space to be its universal principal space.

Taking the permutation quotient after the rotation quotient is the order used
on the right of the diagram. On the left, the permutation quotient does not
act on the universal principal space. The two homeomorphisms in the statement
identify its product presentation on both the base and total space.
-/

open Function Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace OMA.S_mo_241529

abbrev Orb (H X : Type*) [Group H] [MulAction H X] :=
  Quotient (MulAction.orbitRel H X)

abbrev orbitMk (H : Type*) {X : Type*} [Group H] [MulAction H X] (x : X) :
    Orb H X := Quotient.mk _ x

def orbitMap {H X Y : Type*} [Group H] [MulAction H X] [MulAction H Y]
    (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x) : Orb H X → Orb H Y :=
  Quotient.map' f fun _ _ h => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    exact MulAction.mem_orbit_iff.mpr ⟨g, by rw [← hf, hg]⟩

def projection (H Z V : Type*) [Group H] [MulAction H Z] [MulAction H V] :
    Orb H (Z × V) → Orb H Z :=
  orbitMap Prod.fst fun _ _ => rfl

abbrev Pullback {A B T : Type*} (f : A → B) (p : T → B) :=
  { z : A × T // f z.1 = p z.2 }

/-- A map of orbit spaces induced by an equivariant map of the covering spaces. -/
def comparison {H Z Y V : Type*} [Group H] [MulAction H Z] [MulAction H Y]
    [MulAction H V] (r : Z → Y) (hr : ∀ (h : H) z, r (h • z) = h • r z)
    (t : Orb H (Z × V)) : Pullback (orbitMap r hr) (projection H Y V) :=
  ⟨(projection H Z V t, orbitMap (Prod.map r id) (fun h x => Prod.ext (hr h x.1) rfl) t),
    Quotient.inductionOn' t fun _ => rfl⟩

/-- Local product charts of an associated bundle, together with its fibre
coordinates. The last clause says that changes of these coordinates are linear.
In each chart the map to the base sends the coordinate `(z,v)` to the orbit of
`z`, so the two open embeddings give a bundle trivialization. -/
def Associated (H Z V : Type*) [Group H] [MulAction H Z] [MulAction H V]
    [TopologicalSpace Z] [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] : Prop :=
  Continuous (projection H Z V) ∧
  (∀ z : Z, Bijective (fun v : V =>
    (⟨orbitMk H (z,v), rfl⟩ : { t : Orb H (Z × V) // projection H Z V t = orbitMk H z }))) ∧
  (∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
    IsOpenEmbedding (fun u : U => orbitMk H u.val) ∧
    IsOpenEmbedding (fun uv : U × V => orbitMk H (uv.1.val, uv.2)) ∧
    range (fun uv : U × V => orbitMk H (uv.1.val, uv.2)) =
      projection H Z V ⁻¹' (orbitMk H '' U)) ∧
  (∀ z z' : Z, orbitMk H z = orbitMk H z' →
    ∃ L : V ≃ₗ[ℝ] V, ∀ v : V, orbitMk H (z,v) = orbitMk H (z',L v))

abbrev RealProjectivePlane := ℙ ℝ (Fin 3 → ℝ)

/-- Quotient topology of the space of lines. -/
instance : TopologicalSpace RealProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℝ :
    {v : Fin 3 → ℝ // v ≠ 0} → RealProjectivePlane) inferInstance

abbrev Config (P : Type*) (k : ℕ) := { x : Fin k → P // Injective x }
abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
abbrev Coord (k : ℕ) := Fin k → ℝ

instance configPermAction {P : Type*} {k : ℕ} : MulAction (Perm k) (Config P k) where
  smul σ x := ⟨x.val ∘ σ.symm, x.property.comp σ.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance coordPermAction {k : ℕ} : MulAction (Perm k) (Coord k) where
  smul σ v := v ∘ σ.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A configuration inherits the diagonal action on its points. -/
abbrev configAction (G P : Type*) (k : ℕ) [Group G] [MulAction G P] :
    MulAction G (Config P k) where
  smul g x := ⟨fun i => g • x.val i, (MulAction.injective g).comp x.property⟩
  one_smul _ := Subtype.ext (funext fun _ => one_smul _ _)
  mul_smul g h _ := Subtype.ext (funext fun _ => mul_smul g h _)

abbrev actOnSecond {H E X : Type*} [Group H] [MulAction H X] : MulAction H (E × X) where
  smul h x := (x.1, h • x.2)
  one_smul _ := Prod.ext rfl (one_smul _ _)
  mul_smul h h' _ := Prod.ext rfl (mul_smul h h' _)

abbrev quotientAction {G H X : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X]
    (comm : ∀ (g : G) (h : H) (x : X), g • (h • x) = h • (g • x)) :
    MulAction H (Orb G X) where
  smul h := Quotient.map' (h • ·) fun _ _ hab => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hab
    exact MulAction.mem_orbit_iff.mpr ⟨g, by rw [comm, hg]⟩
  one_smul z := Quotient.inductionOn' z fun x => congrArg (orbitMk G) (one_smul H x)
  mul_smul h j z := Quotient.inductionOn' z fun x => congrArg (orbitMk G) (mul_smul h j x)

/-- The base and total space on the left are the product presentations in the source.
The representative identities identify the fibre maps and the horizontal maps. -/
def Diagram (G E P : Type*) [Group G] [MulAction G E] [MulAction G P]
    [TopologicalSpace E] [TopologicalSpace P] (k : ℕ) : Prop :=
  let X := Config P k
  let H := Perm k
  let V := Coord k
  letI : MulAction G X := configAction G P k
  letI : MulAction H (E × X) := actOnSecond
  let Y := Orb G (E × X)
  letI : MulAction H Y := quotientAction
    (fun (_g : G) (_h : H) (_x : E × X) => rfl)
  let r : E × X → Y := orbitMk G
  let hr : ∀ (h : H) z, r (h • z) = h • r z := fun _ _ => rfl
  Associated H (E × X) V ∧ Associated H Y V ∧
    (∃ e : Orb H (E × X) ≃ₜ E × Orb H X,
      ∀ a x, e (orbitMk H (a,x)) = (a,orbitMk H x)) ∧
    (∃ e : Orb H ((E × X) × V) ≃ₜ E × Orb H (X × V),
      ∀ a x v, e (orbitMk H ((a,x),v)) = (a,orbitMk H (x,v))) ∧
    IsHomeomorph (comparison (V := V) r hr) ∧
    (∀ (z : E × X) (v : V),
      (comparison r hr (orbitMk H (z,v))).val =
        (orbitMk H z, orbitMk H (r z,v)))

theorem main :
    ∀ (G E : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E]
      [MulAction G RealProjectivePlane] [ContinuousSMul G RealProjectivePlane],
      (∀ (g : G) (e : E), g • e = e → g = 1) →
      ∀ k : ℕ, Diagram G E RealProjectivePlane k := by
  sorry

end OMA.S_mo_241529
