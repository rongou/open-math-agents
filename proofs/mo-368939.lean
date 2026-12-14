import OMAStatements.S_mo_368939

namespace AffineDerivationCounterexample

open OMA.S_mo_368939 MvPolynomial

noncomputable section

abbrev q0 := Fin 5
abbrev q1 := Poly ℚ 5
abbrev q2 := affinePart ℚ 5
abbrev q3 := Derivation ℚ q1 q1

/-- A change of coordinates on the free polynomial module. Only the last
three coordinates change, by multiples of the first two. -/
def q4 : (q0 → q1) ≃ₗ[q1] (q0 → q1) where
  toFun c := ![c 0, c 1, c 2 + c 1 * X 3,
    c 3 + c 0 * X 2 - c 1 * X 4, c 4 + c 0 * X 3]
  invFun c := ![c 0, c 1, c 2 - c 1 * X 3,
    c 3 - c 0 * X 2 + c 1 * X 4, c 4 - c 0 * X 3]
  left_inv c := by funext i; fin_cases i <;> simp; ring
  right_inv c := by funext i; fin_cases i <;> simp; ring
  map_add' c d := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a c := by funext i; fin_cases i <;> simp <;> ring

/-- Prescribing the derivatives of the five variables is a polynomial-linear equivalence. -/
def q5 : (q0 → q1) ≃ₗ[q1] q3 where
  toFun := mkDerivation ℚ
  invFun d i := d (X i)
  left_inv c := funext (mkDerivation_X ℚ c)
  right_inv d := derivation_ext (mkDerivation_X ℚ _)
  map_add' c d := by apply derivation_ext; intro i; simp
  map_smul' a c := by apply derivation_ext; intro i; simp

def q6 : Module.Basis q0 q1 q3 :=
  (Pi.basisFun q1 q0).map (q4.trans q5)

def q7 : q2 := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
def q8 (i : q0) : q2 :=
  ⟨X i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

/-- The entry in row i, column j is the derivative of variable j by q6 vector i. -/
def q9 : q0 → q0 → q2 :=
  ![![q7, 0, 0, q8 2, q8 3],
    ![0, q7, q8 3, -q8 4, 0],
    ![0, 0, q7, 0, 0],
    ![0, 0, 0, q7, 0],
    ![0, 0, 0, 0, q7]]

lemma q10 (i j : q0) : q6 i (X j) = (q9 i j : q1) := by
  rw [q6, Module.Basis.map_apply, Pi.basisFun_apply]
  change mkDerivation ℚ (q4 (Pi.single i 1)) (X j) = _
  rw [mkDerivation_X]
  fin_cases i <;> fin_cases j <;> norm_num [q4, q9, q7, q8, Pi.single_apply] <;> decide

lemma q11 (i : q0) : ∀ p ∈ q2, q6 i p ∈ q2 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with rfl | ⟨j, rfl⟩
    · simp
    · rw [q10]
      exact (q9 i j).property
  | zero => simp
  | add p q _ _ hp hq => simpa using q2.add_mem hp hq
  | smul a p _ hp => simpa using q2.smul_mem a hp

def q12 (i : q0) : Module.End ℚ q2 := (q6 i).toLinearMap.restrict (q11 i)

lemma q13 (i : q0) : q12 i q7 = 0 := by
  apply Subtype.ext
  change q6 i 1 = 0
  simp

lemma q14 (i j : q0) : q12 i (q8 j) = q9 i j := Subtype.ext (q10 i j)

def q15 (c : q0 → ℚ) : Module.End ℚ q2 := ∑ i, c i • q12 i

lemma q16 (c : q0 → ℚ) : q15 c q7 = 0 := by
  simp [q15, LinearMap.sum_apply, q13]

lemma q17 (c : q0 → ℚ) (j : q0) : q15 c (q8 j) =
    ![c 0 • q7, c 1 • q7, c 2 • q7 + c 1 • q8 3,
      c 3 • q7 + c 0 • q8 2 - c 1 • q8 4, c 4 • q7 + c 0 • q8 3] j := by
  fin_cases j <;>
    simp [q15, Fin.sum_univ_succ, q14, q9] <;> module

lemma q18 (F : Module.End ℚ q2) (he : F q7 = 0)
    (hx : ∀ j, F (q8 j) = 0) : F = 0 := by
  apply LinearMap.ext
  rintro ⟨p, hp⟩
  change F ⟨p, hp⟩ = 0
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with rfl | ⟨j, rfl⟩
    · exact he
    · exact hx j
  | zero => exact F.map_zero
  | add p q hp hq ihp ihq =>
    change F (⟨p, hp⟩ + ⟨q, hq⟩) = 0
    rw [map_add, ihp, ihq, add_zero]
  | smul a p hp ih =>
    change F (a • ⟨p, hp⟩) = 0
    rw [map_smul, ih, smul_zero]

lemma q19 (c : q0 → ℚ) : q15 c ^ 4 = 0 := by
  apply q18
  · simp [pow_succ, Module.End.mul_apply, q16]
  · intro j
    fin_cases j <;>
      simp [pow_succ, Module.End.mul_apply, q17, q16,
        map_smul, map_sub, map_add, -smul_eq_zero] <;> module

lemma q20 : ∀ T ∈ restrictedSpan q6 q11, IsNilpotent T := by
  intro T h
  change T ∈ Submodule.span ℚ (Set.range q12) at h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  exact ⟨4, q19 c⟩

/-- The product of the first two restrictions fixes the third variable. -/
lemma q21 (m : ℕ) : ((q12 0 * q12 1) ^ m) (q8 2) = q8 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : (q12 0 * q12 1) (q8 2) = q8 2 := by
      simp [Module.End.mul_apply, q14, q9]
    rw [pow_succ, Module.End.mul_apply, h, ih]

lemma q22 (m : ℕ) : (restrictedSpan q6 q11) ^ m ≠ ⊥ := by
  let S := restrictedSpan q6 q11
  have hM (i : q0) : q12 i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hpair : q12 0 * q12 1 ∈ S ^ 2 := by
    rw [pow_two]
    exact Submodule.mul_mem_mul (hM 0) (hM 1)
  intro hm
  have hmem := Submodule.pow_mem_pow (S ^ 2) hpair m
  rw [← pow_mul, Nat.mul_comm 2 m, pow_mul, show S ^ m = ⊥ from hm] at hmem
  have hzero : (q12 0 * q12 1) ^ m = 0 := by simpa [pow_two] using hmem
  have h := q21 m
  rw [hzero, LinearMap.zero_apply] at h
  exact X_ne_zero (R := ℚ) (2 : q0) (congrArg Subtype.val h.symm)

end

end AffineDerivationCounterexample

open AffineDerivationCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368939.main) := by
  intro claim
  obtain ⟨m, _, hm⟩ := claim ℚ 5 q6 q11 q20
  exact q22 m hm
