import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

namespace OMA.S_mo_404515

/-- The ambient two-variable polynomial ring Q[X, Y]. -/
abbrev S2 : Type := MvPolynomial (Fin 2) ℚ

/-- First indeterminate X in Q[X, Y]. -/
noncomputable abbrev polyX : S2 := MvPolynomial.X 0

/-- Second indeterminate Y in Q[X, Y]. -/
noncomputable abbrev polyY : S2 := MvPolynomial.X 1

/-- The Noether normalization subring A = Q[X^3, Y^3] inside Q[X, Y]. -/
def veroneseBase : Subalgebra ℚ S2 where
  carrier := { f : S2 | ∀ m ∈ f.support, 3 ∣ m 0 ∧ 3 ∣ m 1 }
  mul_mem' {a b} ha hb m hm := by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul a b hm) with ⟨m1, hm1, m2, hm2, rfl⟩
    exact ⟨dvd_add (ha m1 hm1).1 (hb m2 hm2).1, dvd_add (ha m1 hm1).2 (hb m2 hm2).2⟩
  one_mem' m hm := by
    have h0 : m = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, if_neg (Ne.symm hne)] at hm
      exact hm rfl
    subst h0
    exact ⟨dvd_zero 3, dvd_zero 3⟩
  add_mem' {a b} ha hb m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact ha m h
    · exact hb m h
  zero_mem' m hm := by
    simp at hm
  algebraMap_mem' r m hm := by
    have h0 : m = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hm
      exact hm rfl
    subst h0
    exact ⟨dvd_zero 3, dvd_zero 3⟩

/-- The 3rd Veronese subring R = Q[X^3, X^2 Y, X Y^2, Y^3] = Q[X, Y]^{mu_3}. -/
def veroneseRing : Subalgebra ℚ S2 where
  carrier := { f : S2 | ∀ m ∈ f.support, (m 0 + m 1) % 3 = 0 }
  mul_mem' {a b} ha hb m hm := by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul a b hm) with ⟨m1, hm1, m2, hm2, rfl⟩
    have h1 := ha m1 hm1
    have h2 := hb m2 hm2
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  one_mem' m hm := by
    have h0 : m = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, if_neg (Ne.symm hne)] at hm
      exact hm rfl
    subst h0
    simp
  add_mem' {a b} ha hb m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact ha m h
    · exact hb m h
  zero_mem' m hm := by
    simp at hm
  algebraMap_mem' r m hm := by
    have h0 : m = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hm
      exact hm rfl
    subst h0
    simp

/-- Algebra structure on R over A = Q[X^3, Y^3]. -/
noncomputable instance veroneseAlgebra : Algebra veroneseBase veroneseRing :=
  (Subalgebra.inclusion (show veroneseBase ≤ veroneseRing from fun f hf m hm => by
    rcases hf m hm with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    omega)).toAlgebra

/-- The canonical module omega_R = M_1 (monomials of total degree = 1 mod 3) as an R-submodule of Q[X, Y]. -/
def canonicalMod : Submodule veroneseRing S2 where
  carrier := { f : S2 | ∀ m ∈ f.support, (m 0 + m 1) % 3 = 1 }
  add_mem' {a b} ha hb m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact ha m h
    · exact hb m h
  zero_mem' m hm := by
    simp at hm
  smul_mem' r {f} hf m hm := by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul r.1 f hm) with ⟨m1, hm1, m2, hm2, rfl⟩
    have h1 := r.2 m1 hm1
    have h2 := hf m2 hm2
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

/-- Restrict the R-module structure on canonicalMod to an A-module structure. -/
noncomputable instance canonicalModBaseModule : Module veroneseBase canonicalMod :=
  Module.compHom canonicalMod (algebraMap veroneseBase veroneseRing)

/-- The irrelevant maximal ideal m = (X^3, X^2 Y, X Y^2, Y^3) of R. -/
noncomputable def maxIdeal : Ideal veroneseRing :=
  RingHom.ker (MvPolynomial.constantCoeff.comp veroneseRing.val.toRingHom)

/-- The element X in the canonical module M_1. -/
noncomputable def elemX : canonicalMod :=
  ⟨polyX, by
    intro m hm
    rw [MvPolynomial.support_X] at hm
    rw [Finset.mem_singleton.mp hm]
    simp⟩

/-- The element Y in the canonical module M_1. -/
noncomputable def elemY : canonicalMod :=
  ⟨polyY, by
    intro m hm
    rw [MvPolynomial.support_X] at hm
    rw [Finset.mem_singleton.mp hm]
    simp⟩

/-- The element X^3 in R. -/
noncomputable def veroneseX3 : veroneseRing :=
  ⟨polyX ^ 3, by
    intro m hm
    have hsub : (polyX ^ 3).support ⊆ {Finsupp.single 0 3} := by
      have : polyX ^ 3 = MvPolynomial.monomial (Finsupp.single 0 3) (1 : ℚ) := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [this]
      exact MvPolynomial.support_monomial_subset
    rw [Finset.mem_singleton.mp (hsub hm)]
    simp⟩

/-- The element Y^3 in R. -/
noncomputable def veroneseY3 : veroneseRing :=
  ⟨polyY ^ 3, by
    intro m hm
    have hsub : (polyY ^ 3).support ⊆ {Finsupp.single 1 3} := by
      have : polyY ^ 3 = MvPolynomial.monomial (Finsupp.single 1 3) (1 : ℚ) := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [this]
      exact MvPolynomial.support_monomial_subset
    rw [Finset.mem_singleton.mp (hsub hm)]
    simp⟩

/-- Counterexample to MO-404515:
For the 2-dimensional normal, Cohen-Macaulay, Q-Gorenstein (index 3) Veronese ring
R = Q[X^3, X^2 Y, X Y^2, Y^3] with isolated singularity at m and maximal Cohen-Macaulay
canonical module omega_R = M_1 (isomorphic as an R-module to Hom_A(R, A)),
the tensor product omega_R (x)_R omega_R has the nonzero m-torsion element
t = X (x) Y - Y (x) X, so depth_m(omega_R (x)_R omega_R) = 0 while its support is
2-dimensional; hence omega_R (x)_R omega_R is not Cohen-Macaulay. -/
theorem main :
    -- (1) A = Q[X^3, Y^3] is a 2-variable polynomial ring, and R is a normal,
    --     2-dimensional Cohen-Macaulay ring (free of rank 3 over A) with isolated singularity at m.
    (∃ e : S2 ≃ₐ[ℚ] veroneseBase, (e polyX).1 = polyX ^ 3 ∧ (e polyY).1 = polyY ^ 3) ∧
    IsIntegrallyClosed veroneseRing ∧
    (∃ b : Module.Basis (Fin 3) veroneseBase veroneseRing,
      (b 0).1 = 1 ∧ (b 1).1 = polyX ^ 2 * polyY ∧ (b 2).1 = polyX * polyY ^ 2) ∧
    (∀ r ∈ maxIdeal, r ^ 2 ∈ Ideal.span ({veroneseX3, veroneseY3} : Set veroneseRing)) ∧
    -- (2) M_1 is the canonical module Hom_A(R, A), is maximal Cohen-Macaulay (free of rank 3 over A),
    --     and R is Q-Gorenstein of index 3 (not Gorenstein: M_1 is not isomorphic to R).
    (∃ phi : canonicalMod ≃ₗ[veroneseBase] (veroneseRing →ₗ[veroneseBase] veroneseBase),
      ∀ (r : veroneseRing) (m : canonicalMod) (x : veroneseRing),
        phi (r • m) x = phi m (r * x)) ∧
    (∃ b : Module.Basis (Fin 3) veroneseBase canonicalMod,
      (b 0).1 = polyX ∧ (b 1).1 = polyY ∧ (b 2).1 = polyX ^ 2 * polyY ^ 2) ∧
    (¬ Nonempty (canonicalMod ≃ₗ[veroneseRing] veroneseRing)) ∧
    (∀ f g h : canonicalMod, f.1 * g.1 * h.1 ∈ veroneseRing) ∧
    -- (3) Taking F = omega_R = M_1, the tensor product M_1 (x)_R M_1 is NOT Cohen-Macaulay:
    --     t = X (x) Y - Y (x) X is nonzero and annihilated by all of m (depth 0),
    --     while M_1 (x)_R M_1 is not m-torsion (X^3 and Y^3 act nontrivially to all powers).
    (let t : TensorProduct veroneseRing canonicalMod canonicalMod :=
        TensorProduct.tmul veroneseRing elemX elemY +
        TensorProduct.tmul veroneseRing (-elemY) elemX;
      t ≠ 0 ∧
      (∀ r ∈ maxIdeal, r • t = 0) ∧
      (∀ k : ℕ, veroneseX3 ^ k • TensorProduct.tmul veroneseRing elemX elemX ≠ 0) ∧
      (∀ k : ℕ, veroneseY3 ^ k • TensorProduct.tmul veroneseRing elemY elemY ≠ 0)) := by
  sorry

end OMA.S_mo_404515
