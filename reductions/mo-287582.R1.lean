import OMAStatements.S_mo_287582
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

-- Credit: @bigdegenenergy

namespace OMA.R_mo_287582_R1

open OMA.S_mo_287582 (FiniteFreeRes2 TrivialZMod augmentation)

/-- In the commutative-domain case the fraction-field rank of the augmentation
module is zero: a nonzero element `g - 1` kills the entire module. -/
private theorem rank_trivial_eq_zero (G : Type) [CommGroup G] [Nontrivial G] :
    Module.rank (MonoidAlgebra ℤ G) (TrivialZMod G) = 0 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let a : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G g - 1
  have ha : a ≠ 0 := by
    intro hz
    apply hg
    apply MonoidAlgebra.of_injective (R := ℤ)
    rw [map_one]
    exact sub_eq_zero.mp hz
  apply rank_eq_zero_iff.mpr
  intro x
  refine ⟨a, ha, ?_⟩
  have haug : augmentation G a = 0 := by
    simp [a, augmentation]
  let z : ℤ := x
  change augmentation G a * z = (0 : ℤ)
  rw [haug, zero_mul]

/-- Rank-nullity over the group ring is rank-nullity after passing to its
fraction field. Exactness identifies the two complementary ranks at degree one. -/
private theorem euler_eq_zero_of_domain (G : Type) [CommGroup G] [Nontrivial G]
    [IsDomain (MonoidAlgebra ℤ G)] (res : FiniteFreeRes2 G) :
    (res.c₀ : ℤ) - (res.c₁ : ℤ) + (res.c₂ : ℤ) = 0 := by
  have h₀ := res.d₀.rank_range_add_rank_ker
  rw [rank_range_of_surjective _ res.surj_d₀, rank_trivial_eq_zero,
    zero_add, ← res.exact_10, rank_fin_fun] at h₀
  have h₁ := res.d₁.rank_range_add_rank_ker
  rw [h₀, ← res.exact_21, rank_range_of_injective _ res.inj_d₂] at h₁
  simp only [rank_fin_fun] at h₁
  have h : res.c₀ + res.c₂ = res.c₁ := by
    have he := congrArg Cardinal.toNat h₁
    simpa only [← Nat.cast_add, Cardinal.toNat_natCast] using he
  omega

private theorem two_le_of_surjection (G : Type) [Group G] (hG : ¬ IsCyclic G)
    (n : ℕ) (π : FreeGroup (Fin n) →* G) (hπ : Function.Surjective π) : 2 ≤ n := by
  by_contra hn
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · exact hG (isCyclic_of_surjective π hπ)
  · exact hG (isCyclic_of_surjective π hπ)

/-- For a torus group, every supplied resolution has Euler characteristic zero,
and any surjection from a finite-rank free group requires at least two generators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (_ : G ≃* (Multiplicative ℤ × Multiplicative ℤ))
    (n : ℕ) (π : FreeGroup (Fin n) →* G), Function.Surjective π →
    ∀ (res : FiniteFreeRes2 G),
      ((res.c₀ : ℤ) - (res.c₁ : ℤ) + (res.c₂ : ℤ) = 0) ∧ 2 ≤ n

/-- Open remainder: outside the torus case, a generating map at or below the
Euler characteristic threshold must have trivial kernel. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Nonempty (G ≃* (Multiplicative ℤ × Multiplicative ℤ)) →
    ∀ (n : ℕ) (π : FreeGroup (Fin n) →* G), Function.Surjective π →
    ∀ (res : FiniteFreeRes2 G),
      (res.c₀ : ℤ) - (res.c₁ : ℤ) + (res.c₂ : ℤ) ≤ 1 - (n : ℤ) →
      Function.Injective π

/-- The resolved special case; no assumption on the choice of the torus resolution. -/
theorem torus_case : H1 := by
  intro G _ e n π hπ res
  have hG : ¬ IsCyclic G := fun h ↦
    not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
      (e.isCyclic.mp h)
  refine ⟨?_, two_le_of_surjection G hG n π hπ⟩
  let : CommGroup G :=
    { ‹Group G› with
      mul_comm := fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm (e x)]) }
  let : Nontrivial G := Nontrivial.of_not_isCyclic hG
  let : UniqueProds G := e.uniqueProds_iff.mpr inferInstance
  let : IsDomain (MonoidAlgebra ℤ G) := NoZeroDivisors.to_isDomain _
  exact euler_eq_zero_of_domain G res

/-- The torus computation gives the strict bound directly. In the complementary
case, failure of the bound would make the given epimorphism an isomorphism. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_287582.main := by
  intro h1 h2 G _ n π hπ res hNotFree
  by_cases hT : Nonempty (G ≃* (Multiplicative ℤ × Multiplicative ℤ))
  · obtain ⟨e⟩ := hT
    obtain ⟨hχ, hn⟩ := h1 G e n π hπ res
    rw [hχ]
    omega
  · by_contra h
    have hinj := h2 G hT n π hπ res (le_of_not_gt h)
    exact hNotFree.false (MulEquiv.ofBijective π ⟨hinj, hπ⟩)

end OMA.R_mo_287582_R1
