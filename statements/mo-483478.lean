import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Injective
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OMA.S_mo_483478

/-- The norm element `∑_{g ∈ G} g` in the group ring `R[G]`. -/
noncomputable def normElement (R G : Type*) [CommRing R] [Group G] [Fintype G] :
    MonoidAlgebra R G :=
  ∑ g : G, MonoidAlgebra.single g (1 : R)

/-- The `G`-invariants `M^G` of an `R[G]`-module `M`, as an additive subgroup of `M`. -/
def invariants (R G M : Type*) [CommRing R] [Group G] [AddCommGroup M]
    [Module (MonoidAlgebra R G) M] : AddSubgroup M where
  carrier := { m : M | ∀ g : G, MonoidAlgebra.single g (1 : R) • m = m }
  zero_mem' _ := smul_zero _
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  neg_mem' ha g := by rw [smul_neg, ha g]

/-- The image of the norm map `N(M) = { (∑_{g ∈ G} g) • y | y ∈ M }`, as an additive subgroup. -/
noncomputable def normRange (R G M : Type*) [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] : AddSubgroup M where
  carrier := { m : M | ∃ y : M, normElement R G • y = m }
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, smul_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨-y, smul_neg _ _⟩

/-- The Tate functor `T(M) = M^G / N(M)` (the co-fibre of the norm map `M_G → M^G`). -/
noncomputable def tateZero (R G M : Type*) [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] : Type _ :=
  invariants R G M ⧸ (normRange R G M).comap (invariants R G M).subtype

noncomputable instance (R G M : Type*) [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] : AddCommGroup (tateZero R G M) :=
  inferInstanceAs (AddCommGroup (invariants R G M ⧸ (normRange R G M).comap (invariants R G M).subtype))

/-- Functoriality of `T`: an `R[G]`-linear map `f : M →ₗ[R[G]] N` induces a group homomorphism
`T(M) →+ T(N)`. -/
noncomputable def tateZeroMap {R G M N : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    [AddCommGroup N] [Module (MonoidAlgebra R G) N]
    (f : M →ₗ[MonoidAlgebra R G] N) : tateZero R G M →+ tateZero R G N :=
  QuotientAddGroup.map
    ((normRange R G M).comap (invariants R G M).subtype)
    ((normRange R G N).comap (invariants R G N).subtype)
    { toFun := fun m => ⟨f m.1, fun g => by rw [← map_smul, m.2 g]⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1) }
    (by
      rintro ⟨m, hm⟩ ⟨y, hy⟩
      exact ⟨f y, by simp [← map_smul, hy]⟩)

/-- Tate cohomology cannot be realized as the classical left or right derived functors of the
Tate functor `T(M) = M^G / N(M)`:
1. `T(P) = 0` for every projective `R[G]`-module `P`.
2. `T(Q) = 0` for every injective `R[G]`-module `Q`.
3. `T` is non-trivial on some `R[G]`-module `M`.
4. `T` is neither left exact nor right exact on short exact sequences of `R[G]`-modules. -/
theorem main :
    (∀ (R G P : Type) [CommRing R] [Group G] [Fintype G]
        [AddCommGroup P] [Module (MonoidAlgebra R G) P]
        [Module.Projective (MonoidAlgebra R G) P],
        Subsingleton (tateZero R G P)) ∧
    (∀ (R G Q : Type) [CommRing R] [Group G] [Fintype G]
        [AddCommGroup Q] [Module (MonoidAlgebra R G) Q]
        [Module.Injective (MonoidAlgebra R G) Q],
        Subsingleton (tateZero R G Q)) ∧
    (∃ (R G M : Type) (_ : CommRing R) (_ : Group G) (_ : Fintype G)
        (_ : AddCommGroup M) (_ : Module (MonoidAlgebra R G) M),
        Nontrivial (tateZero R G M)) ∧
    (∃ (R G A B C : Type) (_ : CommRing R) (_ : Group G) (_ : Fintype G)
        (_ : AddCommGroup A) (_ : Module (MonoidAlgebra R G) A)
        (_ : AddCommGroup B) (_ : Module (MonoidAlgebra R G) B)
        (_ : AddCommGroup C) (_ : Module (MonoidAlgebra R G) C)
        (f : A →ₗ[MonoidAlgebra R G] B) (g : B →ₗ[MonoidAlgebra R G] C),
        Function.Injective f ∧ Function.Surjective g ∧
        LinearMap.ker g = LinearMap.range f ∧
        ¬ Function.Injective (tateZeroMap f)) ∧
    (∃ (R G A B C : Type) (_ : CommRing R) (_ : Group G) (_ : Fintype G)
        (_ : AddCommGroup A) (_ : Module (MonoidAlgebra R G) A)
        (_ : AddCommGroup B) (_ : Module (MonoidAlgebra R G) B)
        (_ : AddCommGroup C) (_ : Module (MonoidAlgebra R G) C)
        (f : A →ₗ[MonoidAlgebra R G] B) (g : B →ₗ[MonoidAlgebra R G] C),
        Function.Injective f ∧ Function.Surjective g ∧
        LinearMap.ker g = LinearMap.range f ∧
        ¬ Function.Surjective (tateZeroMap g)) := by
  sorry

end OMA.S_mo_483478
