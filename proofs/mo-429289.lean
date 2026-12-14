import OMAStatements.S_mo_429289

open scoped Matrix
open Polynomial

theorem OMA.S_mo_429289.dvd_iff_adjugate {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] (b : Module.Basis ι R S) (p q : S)
    (hp : (Algebra.leftMulMatrix b p).det ≠ 0) :
    p ∣ q ↔ ∀ i, (Algebra.leftMulMatrix b p).det ∣
      ((Algebra.leftMulMatrix b p).adjugate *ᵥ b.repr q) i := by
  let A := Algebra.leftMulMatrix b p
  change p ∣ q ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ b.repr q) i
  constructor
  · rintro ⟨u, rfl⟩ i
    rw [← Algebra.leftMulMatrix_mulVec_repr b p u, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact ⟨b.repr u i, rfl⟩
  · intro h
    choose w hw using h
    have hw' : A.adjugate *ᵥ b.repr q = A.det • w := funext hw
    have hscaled : A.det • (A *ᵥ w) = A.det • (b.repr q : ι → R) := by
      rw [← Matrix.mulVec_smul, ← hw', Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    let u := b.equivFun.symm w
    have hu : (b.repr u : ι → R) = w := by
      rw [← b.equivFun_apply]
      exact b.equivFun.apply_symm_apply w
    refine ⟨u, b.equivFun.injective ?_⟩
    rw [b.equivFun_apply, b.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr b p u, hu]
    exact funext fun i => (mul_left_cancel₀ hp (congrFun hscaled i)).symm

open OMA.S_mo_429289

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp b
  have : IsDomain (CycloInt n) :=
    AdjoinRoot.isDomain_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (cyclotomic.irreducible hn))
  have hpNorm : Algebra.norm ℤ p ≠ 0 := (Algebra.norm_ne_zero_iff_of_basis b).2 hp
  have hP : (Algebra.leftMulMatrix b p).det ≠ 0 := by
    rwa [← Algebra.norm_eq_matrix_det b]
  dsimp only
  rw [← dvd_iff_adjugate b p q hP]
  simp only [← Algebra.norm_eq_matrix_det b]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u, rfl⟩, ?_⟩
    have hu : IsUnit (Algebra.norm ℤ (u : CycloInt n)) :=
      u.isUnit.map (Algebra.norm ℤ)
    rw [map_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp hu, mul_one]
  · rintro ⟨⟨u, rfl⟩, heq⟩
    have hpAbs : (Algebra.norm ℤ p).natAbs ≠ 0 :=
      fun h => hpNorm (Int.natAbs_eq_zero.mp h)
    rw [map_mul, Int.natAbs_mul] at heq
    have huAbs : (Algebra.norm ℤ u).natAbs = 1 :=
      mul_left_cancel₀ hpAbs (heq.trans (mul_one _).symm)
    have huDet : IsUnit (Algebra.leftMulMatrix b u).det := by
      rw [← Algebra.norm_eq_matrix_det b]
      exact Int.isUnit_iff_natAbs_eq.mpr huAbs
    have hu : IsUnit u := isUnit_iff_dvd_one.mpr <|
      (dvd_iff_adjugate b u 1 huDet.ne_zero).mpr fun _ => huDet.dvd
    exact associated_mul_unit_right p u hu
