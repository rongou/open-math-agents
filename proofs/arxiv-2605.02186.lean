import OMAStatements.S_arxiv_2605_02186

namespace OMA.S_arxiv_2605_02186.Counterexample

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

abbrev q1 (I : Type) := lp (fun _ : I => ℂ) 2
abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

/- Relabeling an orthonormal family gives an isometry of sequence spaces. -/
private def q2 {I : Type} [DecidableEq I] (i : I) : ℂ →ₗᵢ[ℂ] q1 I where
  __ := (lp.singleContinuousLinearMap ℂ (fun _ : I => ℂ) 2 i).toLinearMap
  norm_map' := fun a => lp.norm_single (E := fun _ : I => ℂ) (p := 2) (by norm_num) i a

private theorem q3 {I J : Type} [DecidableEq J] (f : I ↪ J) :
    OrthogonalFamily ℂ (fun _ : I => ℂ) (fun i => q2 (f i)) := by
  intro i j hij a b
  change inner ℂ (lp.single 2 (f i) a : q1 J) (lp.single 2 (f j) b) = 0
  simp [lp.inner_single_left, Pi.single_eq_of_ne (f.injective.ne hij)]

private def q4 {I J : Type} [DecidableEq J] (f : I ↪ J) : q1 I →ₗᵢ[ℂ] q1 J :=
  (q3 f).linearIsometry

private theorem q5 {I J : Type} [DecidableEq I] [DecidableEq J] (f : I ↪ J)
    (i : I) (a : ℂ) : q4 f (lp.single 2 i a) = lp.single 2 (f i) a := by
  exact (q3 f).linearIsometry_apply_single a

private theorem q6 {I J : Type} [DecidableEq I] [DecidableEq J]
    (f : I ↪ J) (v : q1 J) (i : I) :
    ((q4 f).toContinuousLinearMap.adjoint v) i = v (f i) := by
  have h := adjoint_inner_right (q4 f).toContinuousLinearMap (lp.single 2 i 1) v
  simpa [q5, lp.inner_single_left] using h

private theorem q7 {I : Type} [DecidableEq I] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {A B : q1 I →L[ℂ] F}
    (h : ∀ (i : I) (a : ℂ), A (lp.single 2 i a) = B (lp.single 2 i a)) : A = B := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  exact ContinuousLinearMap.ext (h i)

private def q8 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
private def q9 : ℤ ↪ ℤ := ⟨fun z => z + 1, fun _ _ h => add_right_cancel h⟩
private def q10 : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩

private abbrev S := (q4 q8).toContinuousLinearMap
private abbrev U := (q4 q9).toContinuousLinearMap
private abbrev J := (q4 q10).toContinuousLinearMap

private theorem q11 {I K : Type} [DecidableEq K] (f : I ↪ K) (x : q1 I) :
    (q4 f).toContinuousLinearMap.adjoint (q4 f x) = x :=
  DFunLike.congr_fun (q4 f).adjoint_comp_self x

private theorem q12 (x : q1 ℕ) : U (J x) = J (S x) := by
  have h : U.comp J = J.comp S := by
    apply q7
    intro i a
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap, q5]
    rfl
  exact DFunLike.congr_fun h x

private theorem q13 (x : q1 ℤ) : U (U.adjoint x) = x := by
  have h : U.comp U.adjoint = 1 := by
    apply q7
    intro i a
    have hi : q9 (i - 1) = i := by change i - 1 + 1 = i; omega
    rw [← hi, ← q5 q9]
    exact congrArg (q4 q9) (q11 q9 _)
  exact DFunLike.congr_fun h x

abbrev q14 (E : Type) := PiLp 2 (fun _ : Fin 2 => E)

section Blocks
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def q15 (A : Fin 2 → (E →L[ℂ] F)) : q14 E →L[ℂ] q14 F :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (A i).comp (PiLp.proj 2 _ i))

omit [CompleteSpace E] [CompleteSpace F] in
private theorem q16 (A : Fin 2 → (E →L[ℂ] F)) (x : q14 E) (i : Fin 2) :
    q15 A x i = A i (x i) := rfl

private theorem q17 (A : Fin 2 → (E →L[ℂ] F)) :
    (q15 A).adjoint = q15 (fun i => (A i).adjoint) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  simp only [PiLp.inner_apply, q16, adjoint_inner_right]

end Blocks

private abbrev A : Op (q1 ℕ) := S + S.adjoint
private abbrev B : Op (q1 ℤ) := (J.comp A).comp J.adjoint
private def T : Op (Hardy 2) := q15 ![A, S]
private def N : Op (q14 (q1 ℤ)) := q15 ![B, U]

private theorem q18 : A.adjoint = A := by simp [A, add_comm]
private theorem q19 : B.adjoint = B := by
  simp only [B, adjoint_comp, adjoint_adjoint, q18, comp_assoc]

private theorem q20 : IsStarNormal N := by
  constructor
  change N.adjoint * N = N * N.adjoint
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [N, q17, q16, mul_apply_eq_comp, q11, q13]
  abel

private def q21 : Hardy 2 →ₗᵢ[ℂ] q14 (q1 ℤ) :=
  (q15 (fun _ => J)).toLinearMap.isometryOfInner (by
    intro x y
    simp only [coe_coe, PiLp.inner_apply, q16, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.inner_map_map])

private theorem q22 : Subnormal T := by
  refine ⟨q14 (q1 ℤ), inferInstance, inferInstance, inferInstance, q21, N, q20, ?_⟩
  intro x
  change N (q15 (fun _ => J) x) = q15 (fun _ => J) (T x)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [N, T, q16, B, q11]
  exact q12 _

private theorem q23 : ¬IsStarNormal T := by
  intro h
  let x : Hardy 2 := PiLp.single 2 1 (lp.single 2 0 1)
  have eq := congrArg (fun (M : Op (Hardy 2)) => M x 1 0) h.star_comm_self.eq
  have hzero : S.adjoint (lp.single 2 0 1) = 0 := by
    apply lp.ext
    funext i
    simp [q6, q8]
  change (T.adjoint (T x)) 1 0 = (T (T.adjoint x)) 1 0 at eq
  simp [T, q17, q16, x, q11, hzero] at eq

private def q24 : Symbol 2 := fun x =>
  !![fourier 1 x + fourier (-1) x, 0; 0, fourier 1 x]

private def P : Mat 2 := !![0, 0; 0, 1]

private theorem q25 : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

private theorem q26 : Pᴴ = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.conjTranspose_apply]

private def Q : Symbol 2 := fun x =>
  ((1 : Mat 2) * potapovFactor 0 P x) * potapovFactor 0 P x

private theorem q27 : FiniteBP Q :=
  ((FiniteBP.unitary (1 : Mat 2) (one_mem _)).append 0 (by norm_num) P q25 q26).append
    0 (by norm_num) P q25 q26

private theorem q28 (x : Torus) :
    potapovFactor 0 P x = !![1, 0; 0, fourier 1 x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potapovFactor, P]

private theorem q29 (x : Torus) : q24 x = Q x * (q24 x)ᴴ := by
  have h : fourier 1 x * conj (fourier 1 x) = 1 := by
    rw [← fourier_neg, ← fourier_add]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, q28, q24, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      -fourier_apply, fourier_neg, mul_assoc, h, add_comm]

private theorem q30 : BoundedSymbol q24 := by
  intro i j
  apply Continuous.memLp_top_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _) _
  fin_cases i <;> fin_cases j <;> simp only [q24] <;> fun_prop

private theorem q31 (k : ℤ) :
    fourierCoeff (fun x : Torus => fourier 1 x + fourier (-1) x) k =
      Pi.single (M := fun _ : ℤ => ℂ) 1 1 k + Pi.single (M := fun _ : ℤ => ℂ) (-1) 1 k := by
  have h (m : ℤ) : Integrable (fourier (T := (1 : ℝ)) m) AddCircle.haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change fourierCoeff ((⇑(fourier (T := (1 : ℝ)) 1) : Torus → ℂ) + ⇑(fourier (-1))) k = _
  rw [fourierCoeff.add (h 1) (h (-1)), Pi.add_apply, fourierCoeff_fourier, fourierCoeff_fourier]

private theorem q32 (k : ℤ) : fourierCoeff (fun _ : Torus => (0 : ℂ)) k = 0 := by
  simp [fourierCoeff]

private theorem q33 : ¬AnalyticSymbol q24 := by
  intro h
  have bad := h 0 0 (-1) (by decide)
  change fourierCoeff (fun x : Torus => fourier 1 x + fourier (-1) x) (-1) = 0 at bad
  simp [q31, -fourier_apply] at bad

private theorem q34 : IsToeplitz q24 T := by
  intro i j r s
  have plus : (r : ℤ) - s = 1 ↔ r = s + 1 := by omega
  have minus : (r : ℤ) - s = -1 ↔ r + 1 = s := by omega
  fin_cases i <;> fin_cases j <;>
    simp [T, q16, q24, -fourier_apply, q5, q6,
      q31, q32, fourierCoeff_fourier, Pi.single_apply, q8, plus, minus]

end

end OMA.S_arxiv_2605_02186.Counterexample

open OMA.S_arxiv_2605_02186.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_02186.main) := by
  intro h
  exact (h 2 q24 Q T q30 q27 (Filter.Eventually.of_forall q29)
    q34 q22).elim q23 q33
