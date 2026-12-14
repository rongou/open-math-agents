import OMAStatements.S_mo_452348

-- Credit: @bigdegenenergy
namespace OMA.R_mo_452348_R1

open AlgebraicGeometry CategoryTheory Order OMA.S_mo_452348
open scoped BigOperators

/-- The pullback of a finitely generated Cox grading along a nonnegative ray is
finitely generated. The zero ray keeps the degree-zero algebra in every degree. -/
def H1 : Prop :=
  ∀ {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of ℂ))
    (k : ℕ) (basis : Fin k → WeilDivisor X) (b : Fin k → ℕ),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    Algebra.FiniteType ℂ (sectionAlgebra s (coxDegrees basis)) →
    Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees (coxDegrees basis b)))

/-- Finite generation descends from a positive Veronese of a section algebra. -/
def H2 : Prop :=
  ∀ {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (D : WeilDivisor X) (n : ℕ),
    0 < n → Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees (n • D))) →
    Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees D))

/-- Changing a divisor by a principal divisor preserves its graded section algebra. -/
def H3 : Prop :=
  ∀ {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (A B : WeilDivisor X) (u : X.functionFieldˣ),
    (∀ z : PrimeDivisor X, A z = B z + X.ord (u : X.functionField) z) →
    Nonempty (sectionAlgebra s (sectionDegrees A) ≃ₐ[ℂ]
      sectionAlgebra s (sectionDegrees B))

section

variable {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]

private lemma ord_unit_pow (u : X.functionFieldˣ) (z : PrimeDivisor X) (n : ℕ) :
    X.ord ((↑(u ^ n) : X.functionField)) z = (n : ℤ) * X.ord (u : X.functionField) z := by
  have hone : X.ord (1 : X.functionField) z = 0 := by
    have h := X.ord_mul (x := (z : X)) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  induction n with
  | zero => simpa using hone
  | succ n ih =>
    rw [pow_succ, Units.val_mul, X.ord_mul (Units.ne_zero _) (Units.ne_zero _), ih]
    push_cast
    ring

private lemma cartier_multiple (D : WeilDivisor X) (hD : IsCartier D) (m : ℕ) :
    IsCartier (m • D) := by
  intro x
  obtain ⟨U, u, hx, hu⟩ := hD x
  refine ⟨U, u ^ m, hx, fun z hz => ?_⟩
  rw [ord_unit_pow, Finsupp.nsmul_apply, hu z hz, nsmul_eq_mul]

private lemma coordinate_multiple {k : ℕ} (basis : Fin k → WeilDivisor X)
    (D : WeilDivisor X) (n : ℕ) (a : Fin k → ℤ)
    (h : Coordinates basis D n a) (m : ℕ) :
    Coordinates basis (m • D) n (fun i => (m : ℤ) * a i) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u ^ m, fun z => ?_⟩
  rw [Finsupp.nsmul_apply, nsmul_eq_mul, ord_unit_pow]
  calc
    _ = (m : ℤ) * ((n : ℤ) * D z) := by ring
    _ = _ := by rw [hu, mul_add, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intros; ring

private lemma finiteType_no_positive (s : X ⟶ Spec (CommRingCat.of ℂ)) (D : WeilDivisor X)
    (h : ∀ m : ℕ, 0 < m → ¬ HasNonzeroSection (m • D))
    (hz : Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees (0 : WeilDivisor X)))) :
    Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees D)) := by
  letI := functionFieldAlgebra s
  let φ := AddMonoidAlgebra.mapDomainAlgHom ℂ X.functionField (0 : ℕ →+ ℕ)
  have heq : (sectionAlgebra s (sectionDegrees (0 : WeilDivisor X))).map φ =
      sectionAlgebra s (sectionDegrees D) := by
    unfold sectionAlgebra
    rw [AlgHom.map_adjoin]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨m, u, hu, rfl⟩, rfl⟩
      refine ⟨0, u, ?_, ?_⟩
      · simpa [sectionDegrees] using hu
      · simp [φ]
    · rintro ⟨m, u, hu, rfl⟩
      have hm : m = 0 := by
        by_contra hn
        exact h m (Nat.pos_of_ne_zero hn) ⟨u, hu⟩
      subst m
      refine ⟨AddMonoidAlgebra.single 0 (u : X.functionField), ⟨0, u, ?_, rfl⟩, ?_⟩
      · simpa [sectionDegrees] using hu
      · simp [φ]
  rw [← heq, ← Subalgebra.fg_iff_finiteType]
  exact ((Subalgebra.fg_iff_finiteType _).mpr hz).map φ

end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_452348.main := by
  intro ray veronese twist X iX nX s hX D hD
  obtain ⟨_, normal, _, k, basis, _, _, span, nonneg, finite⟩ := hX
  by_cases he : ∃ m : ℕ, 0 < m ∧ HasNonzeroSection (m • D)
  · obtain ⟨m, hm, hsec⟩ := he
    obtain ⟨n, a, hn, ha⟩ := span D hD
    have hma := coordinate_multiple basis D n a ha m
    have hnon := nonneg (m • D) n (fun i => (m : ℤ) * a i)
      (cartier_multiple D hD m) hn hma hsec
    have ha0 (i : Fin k) : 0 ≤ a i :=
      nonneg_of_mul_nonneg_right (hnon i) (by exact_mod_cast hm)
    let b : Fin k → ℕ := fun i => (a i).toNat
    obtain ⟨u, hu⟩ := ha
    have hshift (z : PrimeDivisor X) : (n • D) z =
        (coxDegrees basis b) z + X.ord (u : X.functionField) z := by
      have hzb (i : Fin k) : (b i : ℤ) = a i := Int.toNat_of_nonneg (ha0 i)
      simpa only [coxDegrees, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.finsetSum_apply,
        Finsupp.nsmul_apply, nsmul_eq_mul, hzb] using hu z
    obtain ⟨e⟩ := twist s (n • D) (coxDegrees basis b) u hshift
    exact veronese s D n hn ((ray s k basis b normal finite).equiv e.symm)
  · apply finiteType_no_positive s D (fun m hm h => he ⟨m, hm, h⟩)
    have hzero := ray s k basis (0 : Fin k → ℕ) normal finite
    exact (congrArg (fun E : WeilDivisor X =>
      Algebra.FiniteType ℂ (sectionAlgebra s (sectionDegrees E)))
      (map_zero (coxDegrees basis))).mp hzero

end OMA.R_mo_452348_R1
