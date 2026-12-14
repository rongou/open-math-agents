import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.GroupTheory.ClassEquation

/-!
# MathOverflow 159358: On restriction to centralizers of all elements in group cohomology

For a finite group `G`, consider the natural restriction map in integral group cohomology
from `H^k(G, ℤ)` to the `G`-invariants of the direct sum (equivalently product) over all
`g ∈ G` of `H^k(Z_G(g), ℤ)`, where `Z_G(g) = Subgroup.centralizer {g}` and `G` acts by
conjugation.

We formalize the complete structural answer:
1. Inner automorphisms of any group `H` act trivially on `H^k(H, ℤ)`.
2. Consequently, the restriction map `Φ : H^k(G, ℤ) → (∏_{g ∈ G} H^k(Z_G(g), ℤ))^G` is well-defined
   and split injective (`ker Φ = 0`, retracted by evaluation at `g = 1` where `Z_G(1) = G`),
   fitting into a canonical split short exact sequence
   `0 → H^k(G, ℤ) → (∏_{g ∈ G} H^k(Z_G(g), ℤ))^G → (∏_{g ≠ 1} H^k(Z_G(g), ℤ))^G → 0`.
3. For any transversal `rep : ConjClasses G → G` of conjugacy classes with `rep [1] = 1`,
   evaluation at `rep` gives canonical abelian group isomorphisms
   `(∏_{g ∈ G} H^k(Z_G(g), ℤ))^G ≃ ∏_{c ∈ ConjClasses G} H^k(Z_G(rep c), ℤ)` and
   `coker Φ ≃ (∏_{g ≠ 1} H^k(Z_G(g), ℤ))^G ≃ ∏_{c ≠ [1]} H^k(Z_G(rep c), ℤ)`.
-/

namespace OMA.S_mo_159358

open CategoryTheory

/-- The trivial `ℤ`-module `ℤ` as a representation of a group `H`. -/
abbrev trivRep (H : Type) [Group H] : Rep ℤ H :=
  Rep.trivial ℤ H ℤ

/-- The identity intertwining map `Res(f)(ℤ) ⟶ ℤ` for trivial integer coefficients. -/
def trivResHom {H K : Type} [Group H] [Group K] (f : H →* K) :
    Rep.res f (trivRep K) ⟶ trivRep H :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- The induced cohomology map `H^k(K, ℤ) ⟶ H^k(H, ℤ)` for a group homomorphism `f : H →* K`. -/
noncomputable def trivCohomMap {H K : Type} [Group H] [Group K] (f : H →* K) (k : ℕ) :
    groupCohomology (trivRep K) k ⟶ groupCohomology (trivRep H) k :=
  groupCohomology.map f (trivResHom f) k

/-- Conjugation by `h⁻¹` restricts to a group homomorphism `Z_G(x) →* Z_G(h⁻¹ * x * h)`. -/
def conjCentralizerInv (G : Type) [Group G] (h x : G) :
    Subgroup.centralizer ({x} : Set G) →* Subgroup.centralizer ({h⁻¹ * x * h} : Set G) where
  toFun y := ⟨h⁻¹ * y.1 * h, by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hy : x * y.1 = y.1 * x := Subgroup.mem_centralizer_iff.mp y.2 x rfl
    calc h⁻¹ * x * h * (h⁻¹ * y.1 * h)
        = h⁻¹ * (x * y.1) * h := by group
      _ = h⁻¹ * (y.1 * x) * h := by rw [hy]
      _ = h⁻¹ * y.1 * h * (h⁻¹ * x * h) := by group⟩
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    change h⁻¹ * (a.1 * b.1) * h = (h⁻¹ * a.1 * h) * (h⁻¹ * b.1 * h)
    group

/-- The `G`-invariant subgroup `(∏_{g ∈ G} H^k(Z_G(g), ℤ))^G` under the conjugation action of `G`. -/
noncomputable def InvCentralizerCohom (G : Type) [Group G] (k : ℕ) :
    AddSubgroup (∀ g : G, groupCohomology (trivRep (Subgroup.centralizer ({g} : Set G))) k) where
  carrier := {α | ∀ h x : G,
    (trivCohomMap (conjCentralizerInv G h x) k) (α (h⁻¹ * x * h)) = α x}
  add_mem' {α β} hα hβ h x := by
    change (trivCohomMap (conjCentralizerInv G h x) k) (α (h⁻¹ * x * h) + β (h⁻¹ * x * h)) =
      α x + β x
    rw [map_add, hα h x, hβ h x]
  zero_mem' h x := by
    change (trivCohomMap (conjCentralizerInv G h x) k) 0 = 0
    exact map_zero _
  neg_mem' {α} hα h x := by
    change (trivCohomMap (conjCentralizerInv G h x) k) (-α (h⁻¹ * x * h)) = -α x
    rw [map_neg, hα h x]

/-- The `G`-invariant subgroup `(∏_{g ≠ 1} H^k(Z_G(g), ℤ))^G` on non-identity elements. -/
noncomputable def InvNonTrivCentralizerCohom (G : Type) [Group G] (k : ℕ) :
    AddSubgroup (∀ g : {g : G // g ≠ 1},
      groupCohomology (trivRep (Subgroup.centralizer ({g.1} : Set G))) k) where
  carrier := {α | ∀ (h : G) (x : {g : G // g ≠ 1}),
    (trivCohomMap (conjCentralizerInv G h x.1) k)
      (α ⟨h⁻¹ * x.1 * h, by
        intro hc
        apply x.2
        have h1 : h * (h⁻¹ * x.1 * h) * h⁻¹ = h * 1 * h⁻¹ := congrArg (fun t => h * t * h⁻¹) hc
        simpa [mul_assoc] using h1⟩) = α x}
  add_mem' {α β} hα hβ h x := by
    change (trivCohomMap (conjCentralizerInv G h x.1) k) (_ + _) = α x + β x
    rw [map_add, hα h x, hβ h x]
  zero_mem' h x := by
    change (trivCohomMap (conjCentralizerInv G h x.1) k) 0 = 0
    exact map_zero _
  neg_mem' {α} hα h x := by
    change (trivCohomMap (conjCentralizerInv G h x.1) k) (-_) = -α x
    rw [map_neg, hα h x]

/-- The natural restriction map `H^k(G, ℤ) →+ ∏_{g ∈ G} H^k(Z_G(g), ℤ)`. -/
noncomputable def resAll (G : Type) [Group G] (k : ℕ) :
    groupCohomology (trivRep G) k →+
      (∀ g : G, groupCohomology (trivRep (Subgroup.centralizer ({g} : Set G))) k) where
  toFun ξ g := (trivCohomMap (Subgroup.centralizer ({g} : Set G)).subtype k) ξ
  map_zero' := by
    funext g
    exact map_zero _
  map_add' ξ η := by
    funext g
    exact map_add _ ξ η

theorem main :
    -- Part 1: Inner automorphisms act trivially on integral group cohomology
    (∀ (H : Type) [Group H] (h : H) (k : ℕ),
      trivCohomMap (MulAut.conj h).toMonoidHom k = 𝟙 _) ∧
    -- Part 2: Equivariance, vanishing kernel, and canonical split short exact sequence
    (∀ (G : Type) [Group G] [Finite G] (k : ℕ),
      (∀ ξ : groupCohomology (trivRep G) k, resAll G k ξ ∈ InvCentralizerCohom G k) ∧
      ∃ (Φ : groupCohomology (trivRep G) k →+ InvCentralizerCohom G k)
        (π₁ : InvCentralizerCohom G k →+ groupCohomology (trivRep G) k)
        (Ψ : InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k)
        (σ : InvNonTrivCentralizerCohom G k →+ InvCentralizerCohom G k),
        (∀ ξ, (Φ ξ).1 = resAll G k ξ) ∧
        π₁.comp Φ = AddMonoidHom.id _ ∧
        Φ.ker = ⊥ ∧
        Ψ.comp σ = AddMonoidHom.id _ ∧
        Function.Surjective Ψ ∧
        Ψ.ker = Φ.range) ∧
    -- Part 3: Conjugacy-class decomposition of both target and cokernel
    (∀ (G : Type) [Group G] [Finite G] (k : ℕ) (rep : ConjClasses G → G)
      (_ : ∀ c, ConjClasses.mk (rep c) = c) (_ : rep (ConjClasses.mk 1) = 1),
      Function.Bijective
        (fun (α : InvCentralizerCohom G k) (c : ConjClasses G) => α.1 (rep c)) ∧
      Function.Bijective
        (fun (α : InvNonTrivCentralizerCohom G k)
          (c : {c : ConjClasses G // c ≠ ConjClasses.mk 1}) =>
          α.1 ⟨rep c.1, fun h1 => c.2 (by
            have hmk := congrArg ConjClasses.mk h1
            simpa [‹∀ c, ConjClasses.mk (rep c) = c› c.1] using hmk)⟩)) := by
  sorry

end OMA.S_mo_159358
