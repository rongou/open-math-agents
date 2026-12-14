import OMAStatements.S_mo_68329

/-
Crux. For every universe u, every p in the product of the unit spheres in
EuclideanSpace ℝ (ULift (Fin 3)) and EuclideanSpace ℝ (ULift (Fin 4)),
every x : Coordinates 5, and every i j : Fin 5, the metric obtained by
scaling the two round metrics by 8 / 45 and 32 / 45 has the following
coefficients in the product stereographic chart at p, in the order
of the two coordinates from the first sphere and three from the second.
For i ≠ j the coefficient is zero. For i = j it is
16 / ((45 / 8) * (4 + x 0 ^ 2 + x 1 ^ 2) ^ 2) when i.val < 2 and
16 / ((45 / 32) * (4 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) ^ 2) otherwise.
-/

open scoped BigOperators Manifold ContDiff InnerProductSpace
open OMA.S_mo_68329
open Set Metric

namespace Counterexample

universe u

noncomputable section

private def block (i : Fin 5) : Bool := decide (i.val < 2)

private def curvature (i : Fin 5) : ℝ := if block i then 45 / 8 else 45 / 32

private def eigenvalue (i : Fin 5) : ℝ := if block i then 45 / 8 else 45 / 16

private def coord (i : Fin 5) : Coordinates 5 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

private theorem coord_two (x : Coordinates 5) : coord ⟨2, by decide⟩ x = coord 2 x := rfl
private theorem coord_three (x : Coordinates 5) : coord ⟨3, by decide⟩ x = coord 3 x := rfl
private theorem coord_four (x : Coordinates 5) : coord ⟨4, by decide⟩ x = coord 4 x := rfl

private def delta (i j : Fin 5) : ℝ := if i = j then 1 else 0

private def denom (i : Fin 5) (x : Coordinates 5) : ℝ :=
  if block i then 4 + coord 0 x ^ 2 + coord 1 x ^ 2
  else 4 + coord 2 x ^ 2 + coord 3 x ^ 2 + coord 4 x ^ 2

private def diag (i : Fin 5) (x : Coordinates 5) : ℝ :=
  16 / (curvature i * denom i x ^ 2)

private def coeff (x : Coordinates 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i => diag i x

private theorem sum5 (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  abel

private theorem diag_block (i : Fin 5) (x : Coordinates 5) :
    diag i x = if block i then diag 0 x else diag 2 x := by
  fin_cases i <;> rfl

private theorem denom_pos (i : Fin 5) (x : Coordinates 5) : 0 < denom i x := by
  unfold denom
  split <;> positivity

private theorem curvature_pos (i : Fin 5) : 0 < curvature i := by
  unfold curvature
  split <;> norm_num

private theorem diag_pos (i : Fin 5) (x : Coordinates 5) : 0 < diag i x := by
  unfold diag
  exact div_pos (by norm_num) (mul_pos (curvature_pos i) (pow_pos (denom_pos i x) _))

private def lin (a i j : Fin 5) (x : Coordinates 5) : ℝ :=
  delta a j * coord i x + delta a i * coord j x - delta i j * coord a x

private def deltaLin (k a i j : Fin 5) : ℝ :=
  delta a j * delta i k + delta a i * delta j k - delta i j * delta a k

private def gamma (a i j : Fin 5) (x : Coordinates 5) : ℝ :=
  if block a = block i ∧ block a = block j
  then (-2 / denom a x) * lin a i j x
  else 0

private def dGamma (k a i j : Fin 5) (x : Coordinates 5) : ℝ :=
  if block a = block i ∧ block a = block j then
    (if block k = block a then 4 * coord k x / denom a x ^ 2 else 0) * lin a i j x
      + (-2 / denom a x) * deltaLin k a i j
  else 0

private def curvatureUpper (a b c d : Fin 5) (x : Coordinates 5) : ℝ :=
  if block a = block b ∧ block a = block c ∧ block a = block d then
    16 / denom a x ^ 2 * (delta a c * delta b d - delta a d * delta b c)
  else 0

private theorem hasCoord (i : Fin 5) (x : Coordinates 5) :
    HasFDerivAt (𝕜 := ℝ) (coord i) (EuclideanSpace.proj i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem diffCoord (i : Fin 5) :
    Differentiable ℝ (coord i) :=
  fun x => (hasCoord i x).differentiableAt

private theorem proj_single (i k : Fin 5) :
    EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single k 1) = delta i k := by
  exact EuclideanSpace.single_apply .. 

private theorem pdCoord (i k : Fin 5) (x : Coordinates 5) :
    partialDerivative k (coord i) x = delta i k := by
  rw [partialDerivative, (hasCoord i x).fderiv, proj_single]

private theorem pdAdd (f h : Coordinates 5 → ℝ) (x : Coordinates 5) (k : Fin 5)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    partialDerivative k (fun y => f y + h y) x =
      partialDerivative k f x + partialDerivative k h x := by
  simp only [partialDerivative, fderiv_fun_add hf hh, ContinuousLinearMap.add_apply]

private theorem pdSub (f h : Coordinates 5 → ℝ) (x : Coordinates 5) (k : Fin 5)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    partialDerivative k (fun y => f y - h y) x =
      partialDerivative k f x - partialDerivative k h x := by
  simp only [partialDerivative, fderiv_fun_sub hf hh, ContinuousLinearMap.sub_apply]

private theorem pdMul (f h : Coordinates 5 → ℝ) (x : Coordinates 5) (k : Fin 5)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    partialDerivative k (fun y => f y * h y) x =
      f x * partialDerivative k h x + h x * partialDerivative k f x := by
  simp only [partialDerivative, fderiv_fun_mul hf hh, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem pdPow (f : Coordinates 5 → ℝ) (x : Coordinates 5) (k : Fin 5)
    (hf : DifferentiableAt ℝ f x) :
    partialDerivative k (fun y => f y ^ 2) x = 2 * f x * partialDerivative k f x := by
  simp [partialDerivative, fderiv_fun_pow 2 hf, mul_assoc]

private theorem pdConst (c : ℝ) (x : Coordinates 5) (k : Fin 5) :
    partialDerivative k (fun _ => c) x = 0 := by
  simp [partialDerivative]

private theorem pdScale (c : ℝ) (f : Coordinates 5 → ℝ) (x : Coordinates 5) (k : Fin 5)
    (hf : DifferentiableAt ℝ f x) :
    partialDerivative k (fun y => c * f y) x = c * partialDerivative k f x := by
  simp [partialDerivative, fderiv_const_mul hf]

private theorem pdDiv (c : ℝ) (f : Coordinates 5 → ℝ) (x : Coordinates 5) (k : Fin 5)
    (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    partialDerivative k (fun y => c / f y) x = -c * partialDerivative k f x / f x ^ 2 := by
  have hi := ((hasDerivAt_inv hn).hasFDerivAt.comp x hf.hasFDerivAt).const_mul c
  change HasFDerivAt (fun y => c * (f y)⁻¹) _ x at hi
  simp only [div_eq_mul_inv, partialDerivative, hi.fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private theorem diffDiv (c : ℝ) (f : Coordinates 5 → ℝ) (x : Coordinates 5)
    (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => c / f y) x := by
  have hi := ((hasDerivAt_inv hn).hasFDerivAt.comp x hf.hasFDerivAt).const_mul c
  simpa only [Function.comp_apply, div_eq_mul_inv] using hi.differentiableAt

private theorem diffDenom (i : Fin 5) :
    Differentiable ℝ (denom i) := by
  have hc := diffCoord
  unfold denom
  split <;> fun_prop

private theorem pdDenom (i k : Fin 5) (x : Coordinates 5) :
    partialDerivative k (denom i) x =
      if block k = block i then 2 * coord k x else 0 := by
  have hc (i : Fin 5) := diffCoord i x
  unfold denom
  split
  all_goals
    simp (disch := fun_prop) only [pdAdd, pdPow, pdConst, pdCoord]
    fin_cases k <;> simp_all [block, delta]

private theorem pdDiag (i k : Fin 5) (x : Coordinates 5) :
    partialDerivative k (diag i) x =
      if block k = block i then (-4 * coord k x / denom i x) * diag i x else 0 := by
  have hd := diffDenom i x
  change partialDerivative k (fun y => 16 / (curvature i * denom i y ^ 2)) x = _
  rw [pdDiv _ _ _ _ (by fun_prop) (by positivity [denom_pos i x, curvature_pos i])]
  rw [pdScale _ _ _ _ (by fun_prop), pdPow _ _ _ (by fun_prop), pdDenom]
  split
  · unfold diag
    field_simp [ne_of_gt (denom_pos i x), ne_of_gt (curvature_pos i)]
    <;> ring
  · simp

private theorem diffLin (a i j : Fin 5) :
    Differentiable ℝ (lin a i j) := by
  have hc := diffCoord
  unfold lin
  fun_prop

private theorem pdLin (k a i j : Fin 5) (x : Coordinates 5) :
    partialDerivative k (lin a i j) x = deltaLin k a i j := by
  have hc (i : Fin 5) := diffCoord i x
  change partialDerivative k
    (fun y => delta a j * coord i y + delta a i * coord j y - delta i j * coord a y) x = _
  simp (disch := fun_prop) only [deltaLin, pdSub, pdAdd, pdScale, pdCoord]

private theorem pdGamma (k a i j : Fin 5) (x : Coordinates 5) :
    partialDerivative k (gamma a i j) x = dGamma k a i j x := by
  have hd := diffDenom a x
  have hl := diffLin a i j x
  change partialDerivative k
    (fun y => if block a = block i ∧ block a = block j
      then (-2 / denom a y) * lin a i j y else 0) x = _
  by_cases h : block a = block i ∧ block a = block j
  · simp only [gamma, dGamma, if_pos h]
    rw [pdMul (fun y => -2 / denom a y) (lin a i j) x k
      (diffDiv (-2) _ _ hd (ne_of_gt (denom_pos a x))) hl, pdLin,
      pdDiv _ _ _ _ (by fun_prop) (ne_of_gt (denom_pos a x)), pdDenom]
    split <;> ring
  · simp [gamma, dGamma, h, pdConst]

private theorem coeff_apply (x : Coordinates 5) (i j : Fin 5) :
    coeff x i j = if i = j then diag i x else 0 :=
  Matrix.diagonal_apply _ _ _

private theorem coeff_inv (x : Coordinates 5) (i j : Fin 5) :
    (coeff x)⁻¹ i j = if i = j then (diag i x)⁻¹ else 0 := by
  let u : (Fin 5 → ℝ)ˣ :=
    ⟨fun i => diag i x, fun i => (diag i x)⁻¹,
      funext fun i => mul_inv_cancel₀ (ne_of_gt (diag_pos i x)),
      funext fun i => inv_mul_cancel₀ (ne_of_gt (diag_pos i x))⟩
  rw [coeff, Matrix.inv_diagonal, Matrix.diagonal_apply]
  change (if i = j then Ring.inverse (u : Fin 5 → ℝ) i else 0) = _
  rw [Ring.inverse_unit] <;> rfl

private theorem pdCoeff (k i j : Fin 5) (x : Coordinates 5) :
    partialDerivative k (fun y => coeff y i j) x =
      if i = j ∧ block k = block i then (-4 * coord k x / denom i x) * diag i x else 0 := by
  simp_rw [coeff_apply]
  by_cases h : i = j <;> simp [h, pdDiag, pdConst]

set_option maxHeartbeats 0 in
private theorem christoffel_eq (a i j : Fin 5) (x : Coordinates 5) :
    christoffel coeff x a i j = gamma a i j x := by
  simp only [christoffel, coeff_inv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, pdCoeff]
  generalize h0 : diag 0 x = A
  generalize h2 : diag 2 x = B
  have hd (t : Fin 5) : diag t x = if block t then A else B := by rw [diag_block, h0, h2]
  have ha : A ≠ 0 := h0 ▸ ne_of_gt (diag_pos 0 x)
  have hb : B ≠ 0 := h2 ▸ ne_of_gt (diag_pos 2 x)
  have h0' : 4 + coord 0 x ^ 2 + coord 1 x ^ 2 ≠ 0 := by positivity
  have h1' : 4 + coord 2 x ^ 2 + coord 3 x ^ 2 + coord 4 x ^ 2 ≠ 0 := by positivity
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [gamma, lin, delta, block, denom, Fin.ext_iff, Fin.val_succ, hd] <;>
    field_simp [ha, hb, h0', h1'] <;> ring

set_option maxHeartbeats 0 in
private theorem riemannUpper_eq (a b c d : Fin 5) (x : Coordinates 5) :
    riemannUpper coeff x a b c d = curvatureUpper a b c d x := by
  by_cases hcd : c = d
  · subst d
    simp [riemannUpper, curvatureUpper]
  simp_rw [riemannUpper, christoffel_eq, pdGamma]
  rw [sum5]
  have h0 : 4 + coord 0 x ^ 2 + coord 1 x ^ 2 ≠ 0 := by positivity
  have h1 : 4 + coord 2 x ^ 2 + coord 3 x ^ 2 + coord 4 x ^ 2 ≠ 0 := by positivity
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | contradiction
    | (norm_num [curvatureUpper, dGamma, gamma, lin, deltaLin, block, delta, denom,
          Fin.ext_iff, Fin.val_succ] <;>
        (try simp only [coord_two, coord_three, coord_four]) <;>
        field_simp [h0, h1] <;> ring)

private theorem ricci_eq (i j : Fin 5) (x : Coordinates 5) :
    ricci coeff x i j = if i = j then eigenvalue i * diag i x else 0 := by
  simp_rw [ricci, riemannUpper_eq]
  rw [sum5]
  have h0 : 4 + coord 0 x ^ 2 + coord 1 x ^ 2 ≠ 0 := by positivity
  have h1 : 4 + coord 2 x ^ 2 + coord 3 x ^ 2 + coord 4 x ^ 2 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    norm_num [curvatureUpper, delta, block, denom, diag, eigenvalue, curvature,
      Fin.ext_iff, Fin.val_succ] <;>
    field_simp [h0, h1] <;> ring

set_option maxHeartbeats 0 in
private theorem covDerivRicci_eq (k i j : Fin 5) (x : Coordinates 5) :
    covDerivRicci coeff x k i j = 0 := by
  simp_rw [covDerivRicci, ricci_eq, christoffel_eq]
  rw [sum5]
  have hdiag (a : Fin 5) : DifferentiableAt ℝ (diag a) x := by
    have hd := diffDenom a x
    change DifferentiableAt ℝ (fun y => 16 / (curvature a * denom a y ^ 2)) x
    exact diffDiv _ _ _ (by fun_prop)
      (by positivity [curvature_pos a, denom_pos a x])
  have h (a : Fin 5) := pdScale (eigenvalue a) (diag a) x k (hdiag a)
  by_cases heq : i = j
  · subst j
    simp only [if_true, h, pdDiag]
    generalize h0 : diag 0 x = A
    generalize h2 : diag 2 x = B
    have hd (t : Fin 5) : diag t x = if block t then A else B := by rw [diag_block, h0, h2]
    fin_cases k <;> fin_cases i <;>
      norm_num [gamma, lin, delta, block, denom, eigenvalue, Fin.ext_iff,
        Fin.val_succ, hd] <;>
      (try simp only [coord_two, coord_three, coord_four]) <;>
      ring
  · simp only [heq, if_false, pdConst]
    generalize h0 : diag 0 x = A
    generalize h2 : diag 2 x = B
    have hd (t : Fin 5) : diag t x = if block t then A else B := by rw [diag_block, h0, h2]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first
      | contradiction
      | (norm_num [gamma, lin, delta, eigenvalue, Fin.ext_iff, Fin.val_succ, hd,
          block, denom] <;> (try simp only [coord_two, coord_three, coord_four]) <;> ring)

private theorem rough_eq (i j : Fin 5) (x : Coordinates 5) :
    roughLaplacianRicci coeff x i j = 0 := by
  simp only [roughLaplacianRicci, covDerivRicci_eq, pdConst, mul_zero, add_zero,
    Finset.sum_const_zero, sub_zero]

private theorem raised_eq (i j : Fin 5) (x : Coordinates 5) :
    ricciRaised coeff x i j = if i = j then eigenvalue i * (diag i x)⁻¹ else 0 := by
  simp only [ricciRaised, coeff_inv, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ricci_eq]
  split
  · next he =>
    subst j
    calc
      (diag i x)⁻¹ * (diag i x)⁻¹ * (eigenvalue i * diag i x) =
          eigenvalue i * (diag i x)⁻¹ * ((diag i x)⁻¹ * diag i x) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt (diag_pos i x)), mul_one]
  · next he => simp [he]

private theorem scalar_eq (x : Coordinates 5) :
    scalarCurvature coeff x = 315 / 16 := by
  have h (i : Fin 5) : (diag i x)⁻¹ * (eigenvalue i * diag i x) = eigenvalue i := by
    rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt (diag_pos i x)), mul_one]
  simp only [scalarCurvature, coeff_inv, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ricci_eq, h]
  rw [sum5]
  norm_num [eigenvalue, block]

private theorem norm_eq (x : Coordinates 5) :
    ricciNormSq coeff x = 22275 / 256 := by
  simp only [ricciNormSq, raised_eq, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ricci_eq]
  have h (i : Fin 5) : eigenvalue i * (diag i x)⁻¹ * (eigenvalue i * diag i x) =
      eigenvalue i ^ 2 := by
    calc
      _ = eigenvalue i ^ 2 * ((diag i x)⁻¹ * diag i x) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt (diag_pos i x)), mul_one]
  simp_rw [h]
  rw [sum5]
  norm_num [eigenvalue, block]

private theorem riemann_eq (a b c d : Fin 5) (x : Coordinates 5) :
    riemann coeff x a b c d = diag a x * curvatureUpper a b c d x := by
  simp only [riemann, coeff_apply, riemannUpper_eq, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem curvatureUpper_diag (a b c d : Fin 5) (x : Coordinates 5) :
    curvatureUpper a b c d x =
      if block a = block b ∧ block a = block c ∧ block a = block d then
        curvature a * diag a x * (delta a c * delta b d - delta a d * delta b c)
      else 0 := by
  unfold curvatureUpper
  split
  · congr 1
    unfold diag
    field_simp [ne_of_gt (curvature_pos a), ne_of_gt (denom_pos a x)]
  · rfl

set_option maxHeartbeats 0 in
private theorem equation_eq (i j : Fin 5) (x : Coordinates 5) :
    equationLhs coeff x i j = (-12825 / 1024) * coeff x i j := by
  simp_rw [equationLhs, rough_eq, mul_zero, zero_add, raised_eq, weyl, riemann_eq,
    curvatureUpper_diag, scalar_eq, coeff_apply, ricci_eq, coeff_inv]
  simp only [sum5]
  generalize h0 : diag 0 x = a
  generalize h2 : diag 2 x = b
  have hd (t : Fin 5) : diag t x = if block t then a else b := by rw [diag_block, h0, h2]
  have ha : a ≠ 0 := h0 ▸ ne_of_gt (diag_pos 0 x)
  have hb : b ≠ 0 := h2 ▸ ne_of_gt (diag_pos 2 x)
  fin_cases i <;> fin_cases j <;>
    norm_num [hd, eigenvalue, curvature, delta, block, Fin.ext_iff, Fin.val_succ, ha, hb] <;>
    field_simp [ha, hb] <;> ring


private abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))
private abbrev Sphere (n : ℕ) := Metric.sphere (0 : Ambient.{u} n) 1
private abbrev ExampleManifold := Sphere.{u} 2 × Sphere.{u} 3
private abbrev ProductModel := ModelProd (Coordinates 2) (Coordinates 3)

private instance ambientDimension (n : ℕ) :
    Fact (Module.finrank ℝ (Ambient.{u} n) = n + 1) :=
  ⟨by simp [Ambient, finrank_euclideanSpace]⟩

private instance sphereChartedSpace (n : ℕ) :
    ChartedSpace (Coordinates n) (Sphere.{u} n) :=
  @EuclideanSpace.instChartedSpaceSphere (Ambient.{u} n) _ _ n (ambientDimension n)

private instance sphereIsManifold (n : ℕ) :
    IsManifold (𝓘(ℝ, Coordinates n)) ∞ (Sphere.{u} n) := by
  letI : IsManifold (𝓘(ℝ, Coordinates n)) ω (Sphere.{u} n) :=
    @EuclideanSpace.instIsManifoldSphere (Ambient.{u} n) _ _ n (ambientDimension n)
  exact IsManifold.of_le le_top

private def splitCoords : Coordinates 5 ≃L[ℝ] (Coordinates 2 × Coordinates 3) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (@finSumFinEquiv 2 3).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ => ℝ))).toContinuousLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Coordinates 2) (Coordinates 3))

private abbrev exampleChartedSpace : ChartedSpace (Coordinates 5) ExampleManifold.{u} where
  atlas := (fun e : OpenPartialHomeomorph ExampleManifold ProductModel =>
    e.transHomeomorph splitCoords.symm.toHomeomorph) '' atlas ProductModel ExampleManifold
  chartAt p := (chartAt ProductModel p).transHomeomorph splitCoords.symm.toHomeomorph
  mem_chart_source p := mem_chart_source ProductModel p
  chart_mem_atlas p := ⟨chartAt ProductModel p, chart_mem_atlas _ _, rfl⟩

private instance exampleChartedSpaceInstance : ChartedSpace (Coordinates 5) ExampleManifold.{u} :=
  exampleChartedSpace

private instance exampleIsManifold :
    IsManifold (𝓘(ℝ, Coordinates 5)) ∞ ExampleManifold.{u} := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  have ha' : a ∈ (fun e : OpenPartialHomeomorph ExampleManifold ProductModel =>
    e.transHomeomorph splitCoords.symm.toHomeomorph) '' atlas ProductModel ExampleManifold := ha
  have hb' : b ∈ (fun e : OpenPartialHomeomorph ExampleManifold ProductModel =>
    e.transHomeomorph splitCoords.symm.toHomeomorph) '' atlas ProductModel ExampleManifold := hb
  obtain ⟨e, he, rfl⟩ := ha'
  obtain ⟨e', he', rfl⟩ := hb'
  let I := (𝓘(ℝ, Coordinates 2)).prod (𝓘(ℝ, Coordinates 3))
  have hc := ((contDiffGroupoid ∞ I).compatible he he').1
  refine splitCoords.symm.contDiff.comp_contDiffOn (hc.comp splitCoords.contDiff.contDiffOn ?_)
  intro x hx
  exact ⟨hx.1, by rw [ModelWithCorners.range_eq_univ]; exact Set.mem_univ _⟩

private theorem example_ext_symm (p : ExampleManifold.{u}) (x : Coordinates 5) :
    (extChartAt (𝓘(ℝ, Coordinates 5)) p).symm x =
      ((stereographic' 2 (-p.1)).symm (splitCoords x).1,
        (stereographic' 3 (-p.2)).symm (splitCoords x).2) := rfl

private theorem example_ext_target (p : ExampleManifold.{u}) :
    (extChartAt (𝓘(ℝ, Coordinates 5)) p).target = Set.univ := by
  have h : (chartAt (Coordinates 5) p).target =
      splitCoords ⁻¹' ((stereographic' 2 (-p.1)).target ×ˢ
        (stereographic' 3 (-p.2)).target) := rfl
  rw [extChartAt_target, h]
  simp [modelWithCornersSelf_coe]

private def stereoAmbient {n : ℕ} (v : Sphere.{u} n) (x : Coordinates n) : Ambient.{u} n :=
  ((stereographic' n v).symm x : Ambient.{u} n)

private def stereoU {n : ℕ} (v : Sphere.{u} n) :
    (ℝ ∙ (v : Ambient.{u} n))ᗮ ≃ₗᵢ[ℝ] Coordinates n :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr

private def stereoJ {n : ℕ} (v : Sphere.{u} n) : Coordinates n →L[ℝ] Ambient.{u} n :=
  (ℝ ∙ (v : Ambient.{u} n))ᗮ.subtypeL.comp
    (stereoU v).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def stereoD {n : ℕ} (y : Coordinates n) : ℝ := ‖y‖ ^ 2 + 4

private theorem stereoD_pos {n : ℕ} (y : Coordinates n) : 0 < stereoD y := by
  unfold stereoD
  positivity

private theorem stereoFormula {n : ℕ} (v : Sphere.{u} n) :
    stereoAmbient v = fun y =>
      (stereoD y)⁻¹ • ((4 : ℝ) • stereoJ v y) + (1 - 8 * (stereoD y)⁻¹ : ℝ) • v.val := by
  funext y
  rw [stereoAmbient, stereographic'_symm_apply]
  have hn : ‖((stereoU v).symm y : Ambient.{u} n)‖ = ‖y‖ := (stereoU v).symm.norm_map y
  have hj : stereoJ v y = ((stereoU v).symm y : Ambient.{u} n) := rfl
  dsimp only
  rw [hj]
  have hU : (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr =
      stereoU v := rfl
  rw [hU]
  rw [hn]
  have heq : (stereoD y)⁻¹ * (‖y‖ ^ 2 - 4) = 1 - 8 * (stereoD y)⁻¹ := by
    field_simp [ne_of_gt (stereoD_pos y)]
    unfold stereoD
    ring
  rw [smul_smul (‖y‖ ^ 2 + 4)⁻¹ (‖y‖ ^ 2 - 4 : ℝ)]
  exact congrArg (fun t : ℝ => (stereoD y)⁻¹ • ((4 : ℝ) •
    ((stereoU v).symm y : Ambient.{u} n)) + t • v.val) heq

private theorem stereoContDiff {n : ℕ} (v : Sphere.{u} n) :
    ContDiff ℝ ∞ (stereoAmbient v) := by
  have hd : ContDiff ℝ ∞ (stereoD (n := n)) := by
    change ContDiff ℝ ∞ (fun y : Coordinates n => ‖y‖ ^ 2 + 4)
    exact (contDiff_id.norm_sq ℝ).add contDiff_const
  have hi : ContDiff ℝ ∞ (fun y : Coordinates n => (stereoD y)⁻¹) :=
    hd.inv (fun y => ne_of_gt (stereoD_pos y))
  rw [stereoFormula]
  exact (hi.smul ((stereoJ v).contDiff.const_smul (4 : ℝ))).add
    ((contDiff_const.sub (contDiff_const.mul hi)).smul contDiff_const)

private theorem stereoDerivative {n : ℕ} (v : Sphere.{u} n) (x h k : Coordinates n) :
    ⟪fderiv ℝ (stereoAmbient v) x h, fderiv ℝ (stereoAmbient v) x k⟫_ℝ =
      (16 / (‖x‖ ^ 2 + 4) ^ 2) * ⟪h, k⟫_ℝ := by
  let J := stereoJ v
  let D := stereoD (n := n)
  have dpos (y : Coordinates n) : 0 < D y := stereoD_pos y
  have hJ (y z : Coordinates n) : ⟪J y, J z⟫_ℝ = ⟪y, z⟫_ℝ :=
    (stereoU v).symm.inner_map_map y z
  have horth (y : Coordinates n) : ⟪v.val, J y⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) ((stereoU v).symm y).2
  have horth' (y : Coordinates n) : ⟪J y, v.val⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  have hv : ⟪v.val, v.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
  have hd : HasFDerivAt D (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const 4
  have hi := (hasDerivAt_inv (ne_of_gt (dpos x))).hasFDerivAt.comp x hd
  change HasFDerivAt (fun y => (D y)⁻¹) _ x at hi
  have hj := J.hasFDerivAt (x := x)
  have hpart1 := hi.smul (hj.const_smul (4 : ℝ))
  have hpart2 := ((hi.const_mul (8 : ℝ)).const_sub 1).smul_const v.val
  have hder := hpart1.add hpart2
  have hf (y : Coordinates n) :
      fderiv ℝ (stereoAmbient v) x y =
      (4 / D x) • J y +
        (-8 * ⟪x, y⟫_ℝ / D x ^ 2) • J x +
        (16 * ⟪x, y⟫_ℝ / D x ^ 2) • v.val := by
    rw [stereoFormula]
    change fderiv ℝ
      (fun y => (D y)⁻¹ • ((4 : ℝ) • J y) + (1 - 8 * (D y)⁻¹ : ℝ) • v.val) x y = _
    have hder' : HasFDerivAt
        (fun y => (D y)⁻¹ • ((4 : ℝ) • J y) + (1 - 8 * (D y)⁻¹ : ℝ) • v.val)
        _ x := hder
    rw [hder'.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.neg_apply, Pi.smul_apply,
      innerSL_apply_apply, smul_smul, smul_eq_mul, div_eq_mul_inv]
    congr 1
    · congr 1 <;> congr 1 <;> ring
    · congr 1 <;> ring
  rw [hf, hf]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hJ, horth, horth', hv, mul_zero, add_zero, zero_mul, zero_add,
    real_inner_self_eq_norm_sq, real_inner_comm h x, real_inner_comm k x]
  change _ = (16 / D x ^ 2) * _
  have hd' : D x = ‖x‖ ^ 2 + 4 := rfl
  field_simp [ne_of_gt (dpos x)]
  rw [hd']
  ring

private def proj₁ : Coordinates 5 →L[ℝ] Coordinates 2 :=
  (ContinuousLinearMap.fst ℝ _ _).comp splitCoords.toContinuousLinearMap

private def proj₂ : Coordinates 5 →L[ℝ] Coordinates 3 :=
  (ContinuousLinearMap.snd ℝ _ _).comp splitCoords.toContinuousLinearMap

private def inclusion₁ (p : ExampleManifold.{u}) : Ambient.{u} 2 := p.1.val
private def inclusion₂ (p : ExampleManifold.{u}) : Ambient.{u} 3 := p.2.val

private abbrev model := 𝓘(ℝ, Coordinates 5)

private theorem inclusion₁_chart (p : ExampleManifold.{u}) :
    inclusion₁ ∘ (extChartAt model p).symm = stereoAmbient (-p.1) ∘ proj₁ := by
  funext x
  simp only [Function.comp_apply, example_ext_symm]
  rfl

private theorem inclusion₂_chart (p : ExampleManifold.{u}) :
    inclusion₂ ∘ (extChartAt model p).symm = stereoAmbient (-p.2) ∘ proj₂ := by
  funext x
  simp only [Function.comp_apply, example_ext_symm]
  rfl

private theorem inclusion₁_smooth : ContMDiff model 𝓘(ℝ, Ambient.{u} 2) ∞ inclusion₁ := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_subtype_val.comp continuous_fst).continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (inclusion₁ ∘ (extChartAt model p).symm) _ _
  rw [inclusion₁_chart]
  exact ((stereoContDiff (-p.1)).comp proj₁.contDiff).contDiffAt.contDiffWithinAt

private theorem inclusion₂_smooth : ContMDiff model 𝓘(ℝ, Ambient.{u} 3) ∞ inclusion₂ := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_subtype_val.comp continuous_snd).continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (inclusion₂ ∘ (extChartAt model p).symm) _ _
  rw [inclusion₂_chart]
  exact ((stereoContDiff (-p.2)).comp proj₂.contDiff).contDiffAt.contDiffWithinAt

private def chartDeriv (p : ExampleManifold.{u}) (x : Coordinates 5) :
    Coordinates 5 →L[ℝ] Coordinates 5 :=
  mfderiv model model (extChartAt model p).symm x

private theorem chartDeriv_mdifferentiable (p : ExampleManifold.{u}) (x : Coordinates 5) :
    MDifferentiableAt model model (extChartAt model p).symm x := by
  rw [← mdifferentiableWithinAt_univ, ← example_ext_target p]
  have hx : x ∈ (extChartAt model p).target := by rw [example_ext_target]; exact Set.mem_univ _
  exact (mdifferentiableOn_extChartAt_symm (I := model) (x := p)) x hx

private def exampleInner (p : ExampleManifold.{u}) :
    Coordinates 5 →L[ℝ] Coordinates 5 →L[ℝ] ℝ :=
  let a : Coordinates 5 →L[ℝ] Ambient.{u} 2 :=
    mfderiv model 𝓘(ℝ, Ambient.{u} 2) inclusion₁ p
  let b : Coordinates 5 →L[ℝ] Ambient.{u} 3 :=
    mfderiv model 𝓘(ℝ, Ambient.{u} 3) inclusion₂ p
  (8 / 45 : ℝ) • (innerSL ℝ (E := Ambient.{u} 2)).bilinearComp a a +
    (32 / 45 : ℝ) • (innerSL ℝ (E := Ambient.{u} 3)).bilinearComp b b

private def modelInner (x : Coordinates 5) :
    Coordinates 5 →L[ℝ] Coordinates 5 →L[ℝ] ℝ :=
  ((8 / 45 : ℝ) * (16 / stereoD (proj₁ x) ^ 2)) • (innerSL ℝ).bilinearComp proj₁ proj₁ +
    ((32 / 45 : ℝ) * (16 / stereoD (proj₂ x) ^ 2)) • (innerSL ℝ).bilinearComp proj₂ proj₂

private theorem exampleInner_chart (p : ExampleManifold.{u}) (x h k : Coordinates 5) :
    exampleInner ((extChartAt model p).symm x) (chartDeriv p x h) (chartDeriv p x k) =
      modelInner x h k := by
  have h₁ : (mfderiv model 𝓘(ℝ, Ambient.{u} 2) inclusion₁ ((extChartAt model p).symm x)).comp
      (chartDeriv p x) = (fderiv ℝ (stereoAmbient (-p.1)) (proj₁ x)).comp proj₁ := by
    have hc := mfderiv_comp x (inclusion₁_smooth.mdifferentiableAt (by simp))
      (chartDeriv_mdifferentiable p x)
    refine hc.symm.trans ?_
    rw [mfderiv_eq_fderiv, inclusion₁_chart]
    rw [fderiv_comp x ((stereoContDiff (-p.1)).contDiffAt.differentiableAt (by simp))
      proj₁.differentiableAt, proj₁.fderiv]
  have h₂ : (mfderiv model 𝓘(ℝ, Ambient.{u} 3) inclusion₂ ((extChartAt model p).symm x)).comp
      (chartDeriv p x) = (fderiv ℝ (stereoAmbient (-p.2)) (proj₂ x)).comp proj₂ := by
    have hc := mfderiv_comp x (inclusion₂_smooth.mdifferentiableAt (by simp))
      (chartDeriv_mdifferentiable p x)
    refine hc.symm.trans ?_
    rw [mfderiv_eq_fderiv, inclusion₂_chart]
    rw [fderiv_comp x ((stereoContDiff (-p.2)).contDiffAt.differentiableAt (by simp))
      proj₂.differentiableAt, proj₂.fderiv]
  let a : Coordinates 5 →L[ℝ] Ambient.{u} 2 :=
    mfderiv model 𝓘(ℝ, Ambient.{u} 2) inclusion₁ ((extChartAt model p).symm x)
  let b : Coordinates 5 →L[ℝ] Ambient.{u} 3 :=
    mfderiv model 𝓘(ℝ, Ambient.{u} 3) inclusion₂ ((extChartAt model p).symm x)
  have ha (v : Coordinates 5) :
      a (chartDeriv p x v) = fderiv ℝ (stereoAmbient (-p.1)) (proj₁ x) (proj₁ v) :=
    DFunLike.congr_fun h₁ v
  have hb (v : Coordinates 5) :
      b (chartDeriv p x v) = fderiv ℝ (stereoAmbient (-p.2)) (proj₂ x) (proj₂ v) :=
    DFunLike.congr_fun h₂ v
  simp only [exampleInner, modelInner, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    stereoD, smul_eq_mul, mul_assoc]
  change (8 / 45 : ℝ) * ⟪a (chartDeriv p x h), a (chartDeriv p x k)⟫_ℝ +
    (32 / 45 : ℝ) * ⟪b (chartDeriv p x h), b (chartDeriv p x k)⟫_ℝ = _
  rw [ha h, ha k, hb h, hb k, stereoDerivative, stereoDerivative]

private theorem model_range : Set.range (model : Coordinates 5 → Coordinates 5) = Set.univ := by
  exact Set.range_id

private theorem chartDeriv_self (p : ExampleManifold.{u}) :
    chartDeriv p (extChartAt model p p) = ContinuousLinearMap.id ℝ _ := by
  have h := mfderivWithin_range_extChartAt_symm (I := model) (x := p)
  rwa [model_range, mfderivWithin_univ] at h

private theorem exampleInner_self (p : ExampleManifold.{u}) (v w : Coordinates 5) :
    exampleInner p v w = modelInner (extChartAt model p p) v w := by
  simpa only [extChartAt_to_inv, chartDeriv_self, ContinuousLinearMap.id_apply]
    using exampleInner_chart p (extChartAt model p p) v w

private theorem modelInner_self (x v : Coordinates 5) :
    modelInner x v v =
      ((8 / 45 : ℝ) * (16 / stereoD (proj₁ x) ^ 2)) * ‖proj₁ v‖ ^ 2 +
      ((32 / 45 : ℝ) * (16 / stereoD (proj₂ x) ^ 2)) * ‖proj₂ v‖ ^ 2 := by
  simp only [modelInner, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul]

private theorem modelInner_lower (x : Coordinates 5) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Coordinates 5, c * ‖splitCoords v‖ ^ 2 ≤ modelInner x v v := by
  let a := (8 / 45 : ℝ) * (16 / stereoD (proj₁ x) ^ 2)
  let b := (32 / 45 : ℝ) * (16 / stereoD (proj₂ x) ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity [stereoD_pos (proj₁ x)]
  have hb : 0 < b := by dsimp [b]; positivity [stereoD_pos (proj₂ x)]
  refine ⟨min a b, lt_min ha hb, fun v => ?_⟩
  rw [modelInner_self, Prod.norm_def]
  change min a b * (max ‖proj₁ v‖ ‖proj₂ v‖) ^ 2 ≤ a * ‖proj₁ v‖ ^ 2 + b * ‖proj₂ v‖ ^ 2
  rcases le_total ‖proj₁ v‖ ‖proj₂ v‖ with h | h
  · rw [max_eq_right h]
    have hh := mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg ‖proj₂ v‖)
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _)))
  · rw [max_eq_left h]
    have hh := mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg ‖proj₁ v‖)
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _)))

private theorem modelInner_smooth : ContDiff ℝ ∞ modelInner := by
  have smoothD (n : ℕ) : ContDiff ℝ ∞ (stereoD (n := n)) := by
    exact (contDiff_id.norm_sq ℝ).add contDiff_const
  have smoothC (n : ℕ) : ContDiff ℝ ∞ (fun x : Coordinates n => 16 / stereoD x ^ 2) :=
    contDiff_const.div ((smoothD n).pow 2) (fun x => pow_ne_zero _ (ne_of_gt (stereoD_pos x)))
  let P : Coordinates 5 →L[ℝ] Coordinates 5 →L[ℝ] ℝ := (innerSL ℝ).bilinearComp proj₁ proj₁
  let Q : Coordinates 5 →L[ℝ] Coordinates 5 →L[ℝ] ℝ := (innerSL ℝ).bilinearComp proj₂ proj₂
  have hP : ContDiff ℝ ∞ (fun x : ℝ => x • P) :=
    ContinuousLinearMap.contDiff (ContinuousLinearMap.toSpanSingleton ℝ P)
  have hQ : ContDiff ℝ ∞ (fun x : ℝ => x • Q) :=
    ContinuousLinearMap.contDiff (ContinuousLinearMap.toSpanSingleton ℝ Q)
  exact (hP.comp ((contDiff_const (c := (8 / 45 : ℝ))).mul
    ((smoothC 2).comp proj₁.contDiff))).add
      (hQ.comp ((contDiff_const (c := (32 / 45 : ℝ))).mul
        ((smoothC 3).comp proj₂.contDiff)))

open Bundle in
private theorem exampleInner_smooth :
    let F := Coordinates 5 →L[ℝ] Coordinates 5 →L[ℝ] ℝ
    ContMDiff model (model.prod 𝓘(ℝ, F)) ∞ (fun p : ExampleManifold.{u} =>
      TotalSpace.mk' F p (E := fun p => TangentSpace model p →L[ℝ] TangentSpace model p →L[ℝ] ℝ)
        (exampleInner p)) := by
  dsimp only
  intro p
  refine (contMDiffAt_section p).2 ?_
  have hs : ContMDiffAt model 𝓘(ℝ, Coordinates 5 →L[ℝ] Coordinates 5 →L[ℝ] ℝ) ∞
      (modelInner ∘ extChartAt model p) p :=
    modelInner_smooth.contDiffAt.contMDiffAt.comp p contMDiffAt_extChartAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [chart_source_mem_nhds (Coordinates 5) p] with q hq
  have hmem : q ∈ (trivializationAt (Coordinates 5) (TangentSpace model) p).baseSet := hq
  have hinv : (extChartAt model p).symm (extChartAt model p q) = q :=
    (extChartAt model p).left_inv (by rwa [extChartAt_source])
  have hder := TangentBundle.symmL_trivializationAt (I := model) hq
  rw [model_range, mfderivWithin_univ] at hder
  ext v w
  simp only [Function.comp_apply, hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ) (E₃ := Bundle.Trivial ExampleManifold ℝ)
    (ϕ := exampleInner q) (v := v) (w := w) hmem hmem (Set.mem_univ q)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hmem,
    ← Trivialization.symmL_apply (R := ℝ) _ hmem, hder]
  change exampleInner q (chartDeriv p (extChartAt model p q) v)
    (chartDeriv p (extChartAt model p q) w) = modelInner (extChartAt model p q) v w
  have h := exampleInner_chart p (extChartAt model p q) v w
  rwa [hinv] at h

private def exampleMetric : SmoothMetric 5 ExampleManifold.{u} where
  inner := exampleInner
  symm p v w := by
    change Coordinates 5 at v w
    change exampleInner p v w = exampleInner p w v
    simp only [exampleInner_self, modelInner, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    rw [real_inner_comm (proj₁ v), real_inner_comm (proj₂ v)]
  pos p v hv := by
    change Coordinates 5 at v
    change 0 < exampleInner p v v
    rw [exampleInner_self]
    obtain ⟨c, hc, hl⟩ := modelInner_lower (extChartAt model p p)
    have hne : splitCoords v ≠ 0 := fun h => hv (splitCoords.injective (h.trans splitCoords.map_zero.symm))
    exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hne) _)).trans_le (hl v)
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : Coordinates 5 | exampleInner p v v < 1}
    obtain ⟨c, hc, hl⟩ := modelInner_lower (extChartAt model p p)
    have hb := NormedSpace.isVonNBounded_ball ℝ (Coordinates 2 × Coordinates 3) (√(1 / c))
    refine Bornology.IsVonNBounded.subset ?_
      (Bornology.IsVonNBounded.image hb splitCoords.symm.toContinuousLinearMap)
    intro v hv
    refine ⟨splitCoords v, ?_, splitCoords.symm_apply_apply v⟩
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
    apply (lt_div_iff₀ hc).2
    rw [mul_comm]
    exact (hl v).trans_lt (by simpa only [mem_setOf_eq, exampleInner_self] using hv)
  contMDiff := exampleInner_smooth

private theorem proj₁_coord (x : Coordinates 5) (i : Fin 2) :
    proj₁ x i = coord (Fin.castAdd 3 i) x := rfl

private theorem proj₂_coord (x : Coordinates 5) (i : Fin 3) :
    proj₂ x i = coord (Fin.natAdd 2 i) x := rfl

private theorem inner_proj₁ (v w : Coordinates 5) :
    ⟪proj₁ v, proj₁ w⟫_ℝ = coord 0 v * coord 0 w + coord 1 v * coord 1 w := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, proj₁_coord]
  change coord 0 w * coord 0 v + coord 1 w * coord 1 v = _
  ring

private theorem inner_proj₂ (v w : Coordinates 5) :
    ⟪proj₂ v, proj₂ w⟫_ℝ =
      coord 2 v * coord 2 w + coord 3 v * coord 3 w + coord 4 v * coord 4 w := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, proj₂_coord]
  change coord 2 w * coord 2 v + (coord 3 w * coord 3 v + coord 4 w * coord 4 v) = _
  ring

private theorem denom_proj₁ (x : Coordinates 5) :
    stereoD (proj₁ x) = denom 0 x := by
  rw [stereoD, ← real_inner_self_eq_norm_sq, inner_proj₁]
  change coord 0 x * coord 0 x + coord 1 x * coord 1 x + 4 = 4 + coord 0 x ^ 2 + coord 1 x ^ 2
  ring

private theorem denom_proj₂ (x : Coordinates 5) :
    stereoD (proj₂ x) = denom 2 x := by
  rw [stereoD, ← real_inner_self_eq_norm_sq, inner_proj₂]
  change coord 2 x * coord 2 x + coord 3 x * coord 3 x + coord 4 x * coord 4 x + 4 =
    4 + coord 2 x ^ 2 + coord 3 x ^ 2 + coord 4 x ^ 2
  ring

private theorem exampleCoefficients (p : ExampleManifold.{u}) :
    metricCoefficients exampleMetric p = coeff := by
  funext x i j
  change exampleInner ((extChartAt model p).symm x)
    (chartDeriv p x (EuclideanSpace.single i 1)) (chartDeriv p x (EuclideanSpace.single j 1)) =
    coeff x i j
  rw [exampleInner_chart]
  simp only [modelInner, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, inner_proj₁, inner_proj₂,
    show ∀ k l : Fin 5, coord k (EuclideanSpace.single l 1) = delta k l from proj_single,
    denom_proj₁, denom_proj₂, smul_eq_mul, coeff_apply]
  rw [diag_block i]
  have h0 : denom 0 x ≠ 0 := ne_of_gt (denom_pos 0 x)
  have h2 : denom 2 x ≠ 0 := ne_of_gt (denom_pos 2 x)
  fin_cases i <;> fin_cases j <;>
    norm_num [delta, Fin.ext_iff, block, diag, curvature] <;>
    field_simp [h0, h2] <;> ring

private def spherePoint (n : ℕ) : Sphere.{u} n :=
  ⟨EuclideanSpace.single (ULift.up 0) 1, by
    simp [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]⟩

private instance exampleCompact : CompactSpace ExampleManifold.{u} := by
  haveI (n : ℕ) : CompactSpace (Sphere.{u} n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  infer_instance

end

end Counterexample

open Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68329.main) := by
  intro h
  obtain ⟨κ, hκ⟩ := h (n := 5) (by decide) ExampleManifold exampleMetric
    ⟨315 / 16, fun p x _ => by rw [exampleCoefficients, scalar_eq]⟩
    ⟨22275 / 256, fun p x _ => by rw [exampleCoefficients, norm_eq]⟩
    ⟨-12825 / 1024, fun p x _ i j => by rw [exampleCoefficients, equation_eq]⟩
  let p : ExampleManifold := (spherePoint 2, spherePoint 3)
  have hmem : (0 : Coordinates 5) ∈ (extChartAt model p).target := by
    rw [example_ext_target]
    exact Set.mem_univ _
  have heig (i : Fin 5) : eigenvalue i = κ := by
    have hi := hκ p 0 hmem i i
    rw [exampleCoefficients, ricci_eq, coeff_apply, if_pos rfl, if_pos rfl] at hi
    exact mul_right_cancel₀ (ne_of_gt (diag_pos i 0)) hi
  have h0 := heig 0
  have h2 := heig 2
  norm_num [eigenvalue, block] at h0 h2
  linarith
