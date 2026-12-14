import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

namespace OMA.S_mo_420572

open scoped Pointwise

/-- The subgroup of principal fractional ideals inside the group `(Submodule A K)ˣ`
of invertible `A`-submodules of a field `K`. -/
def prinFrac {K : Type*} [Field K] (A : Subring K) : Subgroup (Submodule A K)ˣ where
  carrier := {J | ∃ x : Kˣ, (J : Submodule A K) = Submodule.span A {(x : K)}}
  one_mem' := ⟨1, by
    change (1 : Submodule A K) = Submodule.span A {(1 : K)}
    rw [Submodule.one_eq_span]⟩
  mul_mem' := by
    rintro J₁ J₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    refine ⟨x₁ * x₂, ?_⟩
    change (J₁ : Submodule A K) * (J₂ : Submodule A K) =
      Submodule.span A {((x₁ * x₂ : Kˣ) : K)}
    rw [hx₁, hx₂, Submodule.span_mul_span]
    congr 1
    ext z
    simp
  inv_mem' := by
    rintro J ⟨x, hx⟩
    refine ⟨x⁻¹, ?_⟩
    have hmul : J.inv * Submodule.span A {(x : K)} = 1 := by
      rw [← hx]
      exact J.inv_val
    have hspan : Submodule.span A {((x⁻¹ : Kˣ) : K)} * Submodule.span A {(x : K)} = 1 := by
      rw [Submodule.span_mul_span, Submodule.one_eq_span]
      congr 1
      ext z
      simp
    have hmul2 := congrArg (· * Submodule.span A {((x⁻¹ : Kˣ) : K)}) hmul
    simp only [mul_assoc, one_mul] at hmul2
    have hcomm : Submodule.span A {(x : K)} * Submodule.span A {((x⁻¹ : Kˣ) : K)} = 1 := by
      rw [mul_comm]
      exact hspan
    rw [hcomm, mul_one] at hmul2
    exact hmul2

/-- The Picard group `Pic(A)` of a subring `A` of a field `K`, defined as the group of
invertible fractional ideals of `A` in `K` modulo principal fractional ideals. -/
abbrev Pic {K : Type*} [Field K] (A : Subring K) : Type _ :=
  (Submodule A K)ˣ ⧸ prinFrac A

/-- Extension of an invertible fractional ideal from `A` to an overring `B` (`A ≤ B`). -/
def extUnit {K : Type*} [Field K] {A B : Subring K} (hAB : A ≤ B) :
    (Submodule A K)ˣ →* (Submodule B K)ˣ where
  toFun J :=
    { val := Submodule.span B (J : Set K)
      inv := Submodule.span B (J.inv : Set K)
      val_inv := by
        rw [Submodule.span_mul_span]
        have h1 : (1 : Submodule A K) = J.val * J.inv := J.val_inv.symm
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro z ⟨x, hx, y, hy, rfl⟩
          have hxy : x * y ∈ (1 : Submodule A K) := by
            rw [h1]
            exact Submodule.mul_mem_mul hx hy
          rw [Submodule.mem_one] at hxy
          rw [SetLike.mem_coe, Submodule.mem_one]
          rcases hxy with ⟨a, ha⟩
          exact ⟨⟨a.1, hAB a.2⟩, ha⟩
        · rw [Submodule.one_eq_span, Submodule.span_le]
          rintro _ rfl
          have h1mem : (1 : K) ∈ J.val * J.inv := by
            rw [← h1]
            exact (Submodule.mem_one).mpr ⟨1, rfl⟩
          refine Submodule.mul_induction_on h1mem (fun x hx y hy => ?_) (fun u v hu hv => ?_)
          · exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
          · exact Submodule.add_mem _ hu hv
      inv_val := by
        rw [mul_comm, Submodule.span_mul_span]
        have h1 : (1 : Submodule A K) = J.val * J.inv := J.val_inv.symm
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro z ⟨x, hx, y, hy, rfl⟩
          have hxy : x * y ∈ (1 : Submodule A K) := by
            rw [h1]
            exact Submodule.mul_mem_mul hx hy
          rw [Submodule.mem_one] at hxy
          rw [SetLike.mem_coe, Submodule.mem_one]
          rcases hxy with ⟨a, ha⟩
          exact ⟨⟨a.1, hAB a.2⟩, ha⟩
        · rw [Submodule.one_eq_span, Submodule.span_le]
          rintro _ rfl
          have h1mem : (1 : K) ∈ J.val * J.inv := by
            rw [← h1]
            exact (Submodule.mem_one).mpr ⟨1, rfl⟩
          refine Submodule.mul_induction_on h1mem (fun x hx y hy => ?_) (fun u v hu hv => ?_)
          · exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
          · exact Submodule.add_mem _ hu hv }
  map_one' := by
    apply Units.ext
    change Submodule.span B ((1 : Submodule A K) : Set K) = 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro z hz
      rw [SetLike.mem_coe, Submodule.mem_one] at hz
      rw [SetLike.mem_coe, Submodule.mem_one]
      rcases hz with ⟨a, rfl⟩
      exact ⟨⟨a.1, hAB a.2⟩, rfl⟩
    · rw [Submodule.one_eq_span, Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span ((Submodule.mem_one).mpr ⟨1, rfl⟩)
  map_mul' J₁ J₂ := by
    apply Units.ext
    change Submodule.span B (((J₁ : Submodule A K) * (J₂ : Submodule A K) : Submodule A K) : Set K) =
      Submodule.span B (J₁ : Set K) * Submodule.span B (J₂ : Set K)
    rw [Submodule.span_mul_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro z hz
      refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun u v hu hv => ?_)
      · exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
      · exact Submodule.add_mem _ hu hv
    · rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact Submodule.subset_span (Submodule.mul_mem_mul hx hy)

/-- The pullback homomorphism `π* : Pic(A) →* Pic(B)` induced by an inclusion `A ≤ B`
of subrings of a field `K`. -/
def picPullback {K : Type*} [Field K] {A B : Subring K} (hAB : A ≤ B) :
    Pic A →* Pic B :=
  QuotientGroup.map (prinFrac A) (prinFrac B) (extUnit hAB) (by
    intro J hJ
    rcases hJ with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change Submodule.span B (J.val : Set K) = Submodule.span B {(x : K)}
    rw [hx]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro z hz
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨a, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨⟨a.1, hAB a.2⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span (Submodule.mem_span_singleton_self (x : K)))

/-- For a conductor ideal `I` of `B` contained in `A` (`A ≤ B`), the subgroup of `(B ⧸ I)ˣ`
generated by the images of `Bˣ` and `(A ⧸ (I ∩ A))ˣ`. -/
def conductorSubgroup {K : Type*} [Field K] {A B : Subring K} (hAB : A ≤ B)
    (I : Ideal B) : Subgroup (B ⧸ I)ˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).range ⊔
    (Units.map
      (Ideal.Quotient.lift (I.comap (Subring.inclusion hAB))
        ((Ideal.Quotient.mk I).comp (Subring.inclusion hAB))
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)).toMonoidHom).range

/-- The polynomial ring `k[X]` embedded as a subring of its fraction field `FractionRing k[X]`. -/
noncomputable def polySubring (k : Type*) [Field k] : Subring (FractionRing (Polynomial k)) :=
  (algebraMap (Polynomial k) (FractionRing (Polynomial k))).range

/-- The coordinate ring of the affine nodal rational curve `{f ∈ k[X] | f(0) = f(1)}`
embedded in `FractionRing k[X]`. -/
noncomputable def nodalSubring (k : Type*) [Field k] : Subring (FractionRing (Polynomial k)) :=
  Subring.map (algebraMap (Polynomial k) (FractionRing (Polynomial k)))
    { carrier := {f : Polynomial k | f.eval 0 = f.eval 1}
      mul_mem' := fun ha hb => by
        change _ = _ at ha hb ⊢; simp [ha, hb]
      one_mem' := by simp
      add_mem' := fun ha hb => by
        change _ = _ at ha hb ⊢; simp [ha, hb]
      zero_mem' := by simp
      neg_mem' := fun ha => by
        change _ = _ at ha ⊢; simp [ha] }

/-- The coordinate ring of the affine cuspidal rational curve `{f ∈ k[X] | f'(0) = 0}`
embedded in `FractionRing k[X]`. -/
noncomputable def cuspidalSubring (k : Type*) [Field k] : Subring (FractionRing (Polynomial k)) :=
  Subring.map (algebraMap (Polynomial k) (FractionRing (Polynomial k)))
    { carrier := {f : Polynomial k | f.derivative.eval 0 = 0}
      mul_mem' := fun ha hb => by
        change _ = _ at ha hb ⊢; simp [Polynomial.derivative_mul, ha, hb]
      one_mem' := by simp
      add_mem' := fun ha hb => by
        change _ = _ at ha hb ⊢; simp [ha, hb]
      zero_mem' := by simp
      neg_mem' := fun ha => by
        change _ = _ at ha ⊢; simp [ha] }



/-- MathOverflow 420572: Torsionness of the kernel of the pullback map of Picard groups
of a normalization map.

1. (Conductor exact isomorphism) For any subrings `A ≤ B` of a field `K` and conductor ideal
   `I` of `B` contained in `A` such that `A ⧸ (I ∩ A)` is a local ring,
   `ker(π* : Pic(A) → Pic(B)) ≅ (B ⧸ I)ˣ / (im(Bˣ) · im((A ⧸ (I ∩ A))ˣ))`.
2. (Sufficient conditions for torsionness)
   (a) In the normal case `A = B`, `ker(π*)` is trivial.
   (b) Under the hypotheses of (1), if `(B ⧸ I)ˣ` is torsion (e.g. `B ⧸ I` finite),
       then `ker(π*)` is torsion.
3. (Nodal rational curve counterexample) For any field `k`, the normalization
   `A_node = {f ∈ k[X] | f(0) = f(1)} ↪ k[X]` has `ker(π*) ≅ kˣ`; in particular over `ℚ`,
   `ker(π*)` is not torsion.
4. (Cuspidal rational curve dichotomy) For any field `k`, the normalization
   `A_cusp = {f ∈ k[X] | f'(0) = 0} ↪ k[X]` has `ker(π*) ≅ (k, +)`. Hence `ker(π*)` is
   not torsion when `CharZero k`, whereas every element of `ker(π*)` is `p`-torsion
   (hence `ker(π*)` is torsion) when `CharP k p` with `p > 0`. -/
theorem main :
    (∀ {K : Type*} [Field K] {A B : Subring K} (hAB : A ≤ B) (I : Ideal B),
      (∀ b ∈ I, b.1 ∈ A) →
      IsLocalRing (A ⧸ I.comap (Subring.inclusion hAB)) →
      ∃ f : (B ⧸ I)ˣ →* (picPullback hAB).ker, Function.Surjective f ∧ f.ker = conductorSubgroup hAB I) ∧
    (∀ {K : Type*} [Field K] (A : Subring K) (g : (picPullback (le_refl A)).ker), g = 1) ∧
    (∀ {K : Type*} [Field K] {A B : Subring K} (hAB : A ≤ B) (I : Ideal B),
      (∀ b ∈ I, b.1 ∈ A) →
      IsLocalRing (A ⧸ I.comap (Subring.inclusion hAB)) →
      IsMulTorsion (B ⧸ I)ˣ →
      IsMulTorsion (picPullback hAB).ker) ∧
    (∀ (k : Type*) [Field k],
      Nonempty (kˣ ≃* (picPullback (show nodalSubring k ≤ polySubring k from fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker)) ∧
    (¬ IsMulTorsion (picPullback (show nodalSubring ℚ ≤ polySubring ℚ from fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker) ∧
    (∀ (k : Type*) [Field k],
      Nonempty (Multiplicative k ≃* (picPullback (show cuspidalSubring k ≤ polySubring k from fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker)) ∧
    (∀ (k : Type*) [Field k] [CharZero k],
      ¬ IsMulTorsion (picPullback (show cuspidalSubring k ≤ polySubring k from fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker) ∧
    (∀ (k : Type*) [Field k] (p : ℕ) [CharP k p], 0 < p →
      (∀ g : (picPullback (show cuspidalSubring k ≤ polySubring k from fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker, g ^ p = 1) ∧
      IsMulTorsion (picPullback (show cuspidalSubring k ≤ polySubring k from fun _ ⟨f, _, h⟩ => ⟨f, h⟩)).ker) := by
  sorry

end OMA.S_mo_420572
