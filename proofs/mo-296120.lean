import OMAStatements.S_mo_296120

/-
Crux. For every universe u and every K : Type u with RCLike K, let Eᵢⱼ denote
the 5 by 5 matrix unit. For each a : K and y : Coordinates 7, define the
seven entries of the connection matrix Aₐ(y) by
  (a E₀₁, a E₁₂ - y₀ a E₀₂, a E₂₃ - y₁ a E₁₃,
   0, y₃ E₃₄, 0, y₅ E₄₀),
where the real coordinates act via ℝ → K. At y = 0 and
S = Finset.univ : Finset (Fin 7), the two values are
  ordinaryTransgression A₁ A₀ 0 S = RCLike.ofReal (-1 / 18),
  superTransgression A₁ A₀ 0 S = RCLike.ofReal (-1 / 24).
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff Interval Matrix.Norms.Elementwise
open OMA.S_mo_296120

noncomputable section

universe u v w z

private abbrev Form (K : Type u) [RCLike K] := Forms 7 K
private abbrev M (K : Type u) [RCLike K] := MatrixForms 7 5 K

variable {K : Type u} [RCLike K]

private abbrev d (i : Fin 7) : Form K := dx i

-- The matrix has at most one nonzero entry in each row.
private def route {I R : Type*} [DecidableEq I] [Zero R]
    (next : I → I) (weight : I → R) : Matrix I I R :=
  fun i j => if j = next i then weight i else 0

private theorem route_mul_entry {I R : Type*} [Fintype I] [DecidableEq I] [NonUnitalNonAssocSemiring R]
    (next : I → I) (weight : I → R) (A : Matrix I I R) (i j : I) :
    (route next weight * A) i j = weight i * A (next i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (next i)]
  · simp [route]
  · intro k _ hk
    simp [route, hk]
  · simp

private def destination {I : Type*} (next : I → I) : ℕ → I → I
  | 0, i => i
  | k + 1, i => destination next k (next i)

private def pathWeight {I R : Type*} [One R] [Mul R] (next : I → I)
    (weight : I → R) : ℕ → I → R
  | 0, _ => 1
  | k + 1, i => weight i * pathWeight next weight k (next i)

-- Every power follows the same successor map, multiplying weights in path order.
private theorem route_pow_entry {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (next : I → I) (weight : I → R) (k : ℕ) (i j : I) :
    (route next weight ^ k) i j =
      if j = destination next k i then pathWeight next weight k i else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, destination, pathWeight]
    by_cases h : j = i <;> simp [h, eq_comm]
  | succ k ih =>
    rw [pow_succ', route_mul_entry, ih, destination, pathWeight]
    split <;> simp_all

private def cycle : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]
private def jump : Fin 5 → Fin 5 := ![2, 3, 2, 4, 0]

private def deltaWeight : Fin 5 → Form K := ![d 0, d 1, d 2, 0, 0]
private def delta : M K := route cycle deltaWeight
private def curvWeight : Fin 5 → Form K := ![0, 0, 0, d 3 * d 4, d 5 * d 6]
private def curv : M K := route cycle curvWeight

private def ordWeight (p : K) : Fin 5 → Form K :=
  ![p • (d 0 * d 1), p • (d 1 * d 2), 0, d 3 * d 4, d 5 * d 6]
private def ordCurv (p : K) : M K := route jump (ordWeight p)

private def volumeForm : Form K :=
  d 0 * (d 1 * (d 2 * (d 3 * (d 4 * (d 5 * d 6)))))

private theorem dx_swap_last (i j : Fin 7) (_ : j < i) :
    d (K := K) i * d j = -(d j * d i) := by
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private theorem dx_swap_next (i j : Fin 7) (x : Form K) (h : j < i) :
    d i * (d j * x) = -(d j * (d i * x)) := by
  rw [← mul_assoc, dx_swap_last i j h, neg_mul, mul_assoc]

private theorem ord_trace_formula (p : K) (k : ℕ) (hk : k < 8) :
    Matrix.trace (delta * ordCurv p ^ k) = if k = 3 then (2 * p) • volumeForm else 0 := by
  interval_cases k <;>
    simp +decide (disch := decide) only [delta, ordCurv, Matrix.trace, Matrix.diag, Fin.sum_univ_succ,
      Fin.sum_univ_zero, route_mul_entry, route_pow_entry, destination, pathWeight,
      cycle, jump, deltaWeight, ordWeight, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.zero_eta, if_pos, if_neg, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, mul_one,
      smul_mul_assoc, mul_smul_comm, mul_assoc, dx_swap_next, dx_swap_last, mul_neg, neg_mul, neg_neg,
      volumeForm, ← add_smul, two_mul] <;>
    try rfl

private abbrev Blocks (K : Type u) [RCLike K] := Matrix (Fin 2) (Fin 2) (M K)
private abbrev Index := Fin 2 × Fin 5

private def block (q : K) : Blocks K := !![curv, q • delta; q • delta, curv]

private def superNext (i : Index) : Index :=
  (if i.2 < 3 then 1 - i.1 else i.1, cycle i.2)

private def superWeight (q : K) : Fin 5 → Form K :=
  ![q • d 0, q • d 1, q • d 2, d 3 * d 4, d 5 * d 6]

private theorem flatten_block (q : K) :
    Matrix.compRingEquiv (Fin 2) (Fin 5) (Form K) (block q) =
      route superNext (fun i => superWeight q i.2) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change block q i j a b = route superNext (fun i => superWeight q i.2) (i, a) (j, b)
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    first | rfl | simp +decide only [block, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, route, superNext, superWeight,
      delta, curv, deltaWeight, curvWeight, cycle, Prod.mk.injEq, smul_zero,
      Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.reduceFinMk, if_pos, if_neg]

private theorem block_pow_entry (q : K) (k : ℕ) (i j : Fin 2) (a b : Fin 5) :
    (block q ^ k) i j a b =
      if (j,b) = destination superNext k (i,a) then pathWeight superNext (fun i => superWeight q i.2) k (i,a)
      else 0 := by
  have h := map_pow (Matrix.compRingEquiv (Fin 2) (Fin 5) (Form K)) (block q) k
  rw [flatten_block] at h
  have h' := congrArg (fun m : Matrix Index Index (Form K) => m (i,a) (j,b)) h
  change (block q ^ k) i j a b = (route superNext (fun i => superWeight q i.2) ^ k) (i,a) (j,b) at h'
  rw [h', route_pow_entry]

private theorem super_pathWeight (q : K) (k : ℕ) (i : Index) :
    pathWeight superNext (fun x => superWeight q x.2) k i =
      pathWeight cycle (superWeight q) k i.2 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [pathWeight, ih, superNext]

private theorem super_destinations :
    (∀ (k : Fin 8) (a : Fin 5), ((1,a) = destination superNext k (0,a)) ↔ k.val = 5) ∧
    (∀ (k : Fin 8) (a : Fin 5), ((0,a) = destination superNext k (1,a)) ↔ k.val = 5) := by
  decide

private theorem cyclic_product (q : K) (i : Fin 5) :
    pathWeight cycle (superWeight q) 5 i = q ^ 3 • volumeForm := by
  fin_cases i <;>
    simp +decide (disch := decide) only [pathWeight, superWeight, cycle,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.reduceFinMk, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
      dx_swap_next, dx_swap_last, mul_neg, neg_mul, neg_neg, smul_neg, volumeForm, smul_smul]
  all_goals
    first | rfl | apply congrArg (fun x : K => x • volumeForm); ring

private theorem super_trace_formula (q : K) (k : ℕ) (hk : k < 8) :
    Matrix.trace ((block q ^ k) 0 1 + (block q ^ k) 1 0) =
      if k = 5 then (10 * q ^ 3) • volumeForm else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, block_pow_entry, super_pathWeight,
    super_destinations.1 ⟨k, hk⟩, super_destinations.2 ⟨k, hk⟩]
  split_ifs with h
  · subst k
    simp only [cyclic_product, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_smul]
    apply congrArg (fun x : K => x • volumeForm)
    ring
  · simp

private def topCoeff : Form K →ₗ[K] K :=
  (Finsupp.lapply Finset.univ).comp (Pi.basisFun K (Fin 7)).ExteriorAlgebra.repr.toLinearMap

private theorem topCoeff_eq (x : Form K) : topCoeff x = coefficient Finset.univ x := rfl

private theorem topCoeff_volume : topCoeff (volumeForm (K := K)) = 1 := by
  have hc : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  have h : (Pi.basisFun K (Fin 7)).ExteriorAlgebra Finset.univ = volumeForm := by
    rw [ExteriorAlgebra.basis_apply_ofCard _ hc, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    have he (i : Fin 7) : (Finset.univ : Finset (Fin 7)).orderEmbOfFin hc i = i := by
      have he := Finset.orderEmbOfFin_unique' hc
        (f := (OrderIso.refl (Fin 7)).toOrderEmbedding) (fun j => Finset.mem_univ j)
      exact (congrArg (fun f : Fin 7 ↪o Fin 7 => f i) he).symm
    simp only [Function.comp_apply, Set.powersetCard.ofCard, he, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, d, dx, volumeForm]
    rfl
  rw [← h, topCoeff_eq, coefficient, Module.Basis.repr_self, Finsupp.single_eq_same]

private abbrev V := Coordinates 7
private abbrev CoeffM (K : Type u) := Matrix (Fin 5) (Fin 5) K

private def unitMatrix (i j : Fin 5) : CoeffM K := Matrix.single i j 1

private def constData (a : K) : Fin 7 → CoeffM K :=
  ![a • unitMatrix 0 1, a • unitMatrix 1 2, a • unitMatrix 2 3, 0, 0, 0, 0]

private def linearData (a : K) : Fin 7 → CoeffM K :=
  ![0, (-a) • unitMatrix 0 2, (-a) • unitMatrix 1 3, 0, unitMatrix 3 4, 0, unitMatrix 4 0]

private def coord : Fin 7 → Fin 7 := ![0, 0, 1, 0, 3, 0, 5]

private def localMatrix (a : K) : ConnectionMatrix 7 5 K :=
  fun y j => constData a j + y (coord j) • linearData a j

private theorem localMatrix_mix (s : ℝ) :
    (fun y => (1 - s) • localMatrix (1 : K) y + s • localMatrix 0 y) = localMatrix ((1 - s : ℝ) : K) := by
  funext y j
  apply Matrix.ext
  intro b c
  change (1 - s) • localMatrix (1 : K) y j b c + s • localMatrix (0 : K) y j b c =
    localMatrix ((1 - s : ℝ) : K) y j b c
  fin_cases j <;>
    simp [localMatrix, constData, linearData, RCLike.real_smul_eq_coe_mul] <;> ring

private theorem oneForm_origin (a : K) : oneForm (localMatrix a) 0 = a • delta := by
  apply Matrix.ext
  intro b c
  fin_cases b <;> fin_cases c <;>
    simp +decide only [oneForm, localMatrix, Pi.zero_apply, zero_smul, add_zero, constData,
      delta, route, cycle, deltaWeight, Fin.sum_univ_succ, Fin.sum_univ_zero, unitMatrix,
      Matrix.single_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.zero_apply, Fin.reduceFinMk,
      if_pos, if_neg, smul_eq_mul, mul_zero, mul_one, zero_smul, smul_zero, zero_add, add_zero] <;> rfl

private theorem local_derivative (a : K) (i j : Fin 7) (b c : Fin 5) :
    fderiv ℝ (fun x => localMatrix a x j b c) 0 (evec i) =
      if i = coord j then linearData a j b c else 0 := by
  simp only [localMatrix, Matrix.add_apply, Matrix.smul_apply]
  rw [fderiv_const_add, ((hasFDerivAt_apply (𝕜 := ℝ) (coord j) (0 : V)).smul_const _).fderiv]
  by_cases h : i = coord j <;>
    simp [evec, Pi.single_apply, h]

private theorem ordCurv_split (p : K) : ordCurv p = curv + p • delta ^ 2 := by
  apply Matrix.ext
  intro b c
  fin_cases b <;> fin_cases c <;>
    simp +decide only [Matrix.add_apply, Matrix.smul_apply, ordCurv, curv, ordWeight,
      curvWeight, route_pow_entry, destination, pathWeight, route, jump, cycle, delta,
      deltaWeight, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Fin.reduceFinMk, if_pos, if_neg, zero_smul, smul_zero, zero_mul, mul_zero,
      mul_one, add_zero, zero_add]

private theorem derivative_origin (a : K) :
    (Matrix.of fun b c ↦ ∑ i : Fin 7, ∑ j : Fin 7,
      fderiv ℝ (fun x ↦ localMatrix a x j b c) 0 (evec i) • (d i * d j)) = ordCurv (-a) := by
  apply Matrix.ext
  intro b c
  simp only [Matrix.of_apply, local_derivative, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  fin_cases b <;> fin_cases c <;>
    simp +decide only [linearData, coord, ordCurv, route, jump, ordWeight, Matrix.single_apply,
      unitMatrix, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Fin.reduceFinMk,
      if_pos, if_neg, smul_eq_mul, mul_zero, mul_one, zero_smul, smul_zero, one_smul, zero_add, add_zero] <;> rfl

private theorem curvature_origin (a : K) : curvature (localMatrix a) 0 = ordCurv (a*a-a) := by
  unfold curvature
  rw [oneForm_origin, derivative_origin, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [ordCurv_split (-a), ordCurv_split (a*a-a), pow_two, add_assoc, ← add_smul, sub_eq_add_neg, add_comm (-a)]

private theorem ordCurv_zero : ordCurv (0 : K) = curv := by simp [ordCurv_split]


private theorem signed_pow {R : Type*} [Ring R] [Algebra K R] (F : R) (j : ℕ) :
    (-F) ^ j = (-1 : K) ^ j • F ^ j := by
  rw [← smul_pow]
  simp

private theorem expNeg_eq {R : Type*} [Ring R] [Algebra K R] (n : ℕ) (F : R) :
    expNeg (K := K) n F = ∑ j ∈ Finset.range (n + 1), (((j.factorial : K)⁻¹) * (-1 : K) ^ j) • F ^ j := by
  unfold expNeg
  apply Finset.sum_congr rfl
  intro j _
  rw [signed_pow (K := K) F, smul_smul]

private theorem ord_trace_exp (p : K) :
    Matrix.trace (delta * expNeg (K := K) 7 (ordCurv p)) = (-p / 3) • volumeForm := by
  rw [expNeg_eq (K := K) 7 (ordCurv p), Finset.mul_sum, Matrix.trace_sum]
  simp_rw [mul_smul_comm, Matrix.trace_smul]
  rw [Finset.sum_eq_single 3]
  · rw [ord_trace_formula p 3 (by decide), if_pos rfl, smul_smul]
    apply congrArg (fun x : K => x • volumeForm)
    norm_num
    <;> ring
  · intro j hj hn
    rw [ord_trace_formula p j (Finset.mem_range.mp hj), if_neg hn, smul_zero]
  · norm_num

private theorem super_trace_exp (q : K) :
    Matrix.trace ((expNeg (K := K) 7 (block q)) 0 1 +
        (expNeg (K := K) 7 (block q)) 1 0) = (-q ^ 3 / 12) • volumeForm := by
  rw [expNeg_eq (K := K) 7 (block q)]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  rw [← Finset.sum_add_distrib, Matrix.trace_sum]
  simp_rw [← smul_add, Matrix.trace_smul]
  rw [Finset.sum_eq_single 5]
  · rw [super_trace_formula q 5 (by decide), if_pos rfl, smul_smul]
    apply congrArg (fun x : K => x • volumeForm)
    norm_num
    <;> ring
  · intro j hj hn
    rw [super_trace_formula q j (Finset.mem_range.mp hj), if_neg hn, smul_zero]
  · norm_num

private theorem ordinary_value :
    ordinaryTransgression (localMatrix (1 : K)) (localMatrix 0) 0 Finset.univ =
      ((-(1 / 18) : ℝ) : K) := by
  calc
    _ = ∫ s : ℝ in (0 : ℝ)..1, (((-1 / 3 : ℝ) * (s ^ 1 - s ^ 2) : ℝ) : K) := by
      unfold ordinaryTransgression
      apply intervalIntegral.integral_congr
      intro s _
      simp only [localMatrix_mix, oneForm_origin, zero_smul, one_smul, zero_sub,
        curvature_origin, neg_mul, Matrix.trace_neg, ord_trace_exp, ← topCoeff_eq, map_neg,
        map_smul, topCoeff_volume, smul_eq_mul, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one,
        RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_div, RCLike.ofReal_neg,
        RCLike.ofReal_natCast, RCLike.ofReal_ofNat]
      ring
    _ = _ := by
      rw [RCLike.intervalIntegral_ofReal]
      congr 1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((show Continuous (fun x : ℝ => x ^ 1) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _),
        integral_pow, integral_pow]
      norm_num

private theorem exp_moment :
    ∫ t : ℝ in Set.Ioi 0, t * Real.exp (-t) = 1 := by
  have hg : Real.Gamma 2 = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)] at hg
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm] using hg

private theorem super_value :
    superTransgression (localMatrix (1 : K)) (localMatrix 0) 0 Finset.univ =
      ((-(1 / 24) : ℝ) : K) := by
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, (((-1 / 24 : ℝ) * (t * Real.exp (-t)) : ℝ) : K) := by
      unfold superTransgression
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hpos : 0 < t := ht
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hra : (Real.exp (-t) / (2 * Real.sqrt t)) * (-Real.sqrt t ^ 3 / 12) =
          (-1 / 24) * (t * Real.exp (-t)) := by
        rw [pow_succ, Real.sq_sqrt hpos.le]
        field_simp
        <;> norm_num
      simp only [curvature_origin, mul_zero, mul_one, sub_self, ordCurv_zero, oneForm_origin,
        one_smul, zero_smul, sub_zero]
      change (Real.exp (-t) / (2 * Real.sqrt t)) •
        coefficient Finset.univ
          (Matrix.trace ((expNeg (K := K) 7 (block (Real.sqrt t : K))) 0 1 +
            (expNeg (K := K) 7 (block (Real.sqrt t : K))) 1 0)) = _
      rw [super_trace_exp, ← topCoeff_eq, map_smul, topCoeff_volume, smul_eq_mul, mul_one,
        RCLike.real_smul_eq_coe_mul]
      simpa only [RCLike.ofReal_mul, RCLike.ofReal_div, RCLike.ofReal_pow, RCLike.ofReal_neg,
        RCLike.ofReal_natCast, RCLike.ofReal_ofNat] using congrArg (RCLike.ofReal (K := K)) hra
    _ = _ := by
      rw [integral_ofReal]
      congr 1
      rw [integral_const_mul, exp_moment, mul_one]
      ring

-- Lift the scalar, base, and fiber independently to match the quantified universes.
private abbrev Scalar := ULift.{u} ℝ
private abbrev Base := ULift.{v} (Coordinates 7)
private abbrev SmallFiber := ULift.{w} (Fin 5 → ℝ)
private abbrev LiftFiber := Bundle.Trivial Base.{v} SmallFiber.{w}
private abbrev ModelFiber := Fin 5 → Scalar.{u}

private instance scalarNormed : NormedField Scalar.{u} where
  dist_eq x y := show dist x.down y.down = ‖-x.down + y.down‖ from dist_eq_norm_neg_add _ _
  norm_mul x y := show ‖x.down * y.down‖ = ‖x.down‖ * ‖y.down‖ from norm_mul _ _

private instance scalarDense : DenselyNormedField Scalar.{u} where
  lt_norm_lt x y hx hy := by
    obtain ⟨a, ha, hb⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hy
    exact ⟨ULift.up a, ha, hb⟩

private instance scalarRCLike : RCLike Scalar.{u} where
  toStarRing := starRingOfComm
  re := (ULift.ringEquiv : Scalar.{u} ≃+* ℝ).toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    apply ULift.ext
    change z.down + 0 * 0 = z.down
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by
    change z.down * w.down = z.down * w.down - 0 * 0
    simp
  mul_im_ax z w := by
    change (0 : ℝ) = z.down * 0 + 0 * w.down
    simp
  conj_re_ax _ := rfl
  conj_im_ax _ := neg_zero.symm
  conj_I_ax := neg_zero.symm
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    simp only [sq, Real.norm_eq_abs, ← abs_mul, abs_mul_self, mul_zero, add_zero]
  mul_im_I_ax _ := mul_zero _
  le_iff_re_im := (and_iff_left rfl).symm

private def liftBaseChart : OpenPartialHomeomorph Base.{v} (Coordinates 7) :=
  Homeomorph.ulift.toOpenPartialHomeomorph

private instance liftBaseCharted : ChartedSpace (Coordinates 7) Base.{v} :=
  liftBaseChart.singletonChartedSpace (by simp [liftBaseChart])

private instance liftBaseManifold : IsManifold (𝓘(ℝ, Coordinates 7)) ∞ Base.{v} :=
  liftBaseChart.isManifold_singleton (by simp [liftBaseChart])

private instance liftBaseSecondCountable : SecondCountableTopology Base.{v} :=
  (Homeomorph.ulift : Base.{v} ≃ₜ Coordinates 7).secondCountableTopology

private instance liftModule (x : Base.{v}) : Module Scalar.{u} (LiftFiber.{v,w} x) :=
  Module.compHom (SmallFiber.{w}) (ULift.ringEquiv : Scalar.{u} ≃+* ℝ).toRingHom

private def fiberHomeo : SmallFiber.{w} ≃ₜ ModelFiber.{u} :=
  Homeomorph.ulift.trans (Homeomorph.piCongrRight (fun _ => Homeomorph.ulift.symm))

private def totalEquiv :
    TotalSpace ModelFiber.{u} LiftFiber.{v,w} ≃ Base.{v} × ModelFiber.{u} where
  toFun p := (p.proj, fiberHomeo.{u,w} p.2)
  invFun p := ⟨p.1, fiberHomeo.{u,w}.symm p.2⟩
  left_inv := by rintro ⟨x, y⟩; change (⟨x, fiberHomeo.{u,w}.symm (fiberHomeo.{u,w} y)⟩ : TotalSpace ModelFiber.{u} LiftFiber.{v,w}) = ⟨x, y⟩; simp
  right_inv := by rintro ⟨x, y⟩; change (x, fiberHomeo.{u,w} (fiberHomeo.{u,w}.symm y)) = _; simp

private instance liftTotalTopology :
    TopologicalSpace (TotalSpace ModelFiber.{u} LiftFiber.{v,w}) :=
  TopologicalSpace.induced totalEquiv inferInstance

private def totalHomeo :
    TotalSpace ModelFiber.{u} LiftFiber.{v,w} ≃ₜ Base.{v} × ModelFiber.{u} :=
  totalEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

private def liftFrame : Trivialization ModelFiber.{u} (π ModelFiber.{u} LiftFiber.{v,w}) where
  toOpenPartialHomeomorph := totalHomeo.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

private instance liftBundle : FiberBundle ModelFiber.{u} LiftFiber.{v,w} where
  trivializationAtlas' := {liftFrame}
  trivializationAt' _ := liftFrame
  mem_baseSet_trivializationAt' := Set.mem_univ
  trivialization_mem_atlas' _ := Set.mem_singleton _
  totalSpaceMk_isInducing' x := totalHomeo.symm.isInducing.comp
    ((Topology.isInducing_const_prod (x := x)).2 fiberHomeo.{u,w}.isInducing)

private instance liftFrameLinear : (liftFrame.{u,v,w}).IsLinear Scalar.{u} where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem liftCoordChange (x : Base.{v}) (p : ModelFiber.{u}) :
    (liftFrame.{u,v,w}).coordChangeL Scalar.{u} liftFrame x p = p := by
  rw [Trivialization.coordChangeL_apply' liftFrame liftFrame (by exact ⟨Set.mem_univ _, Set.mem_univ _⟩)]
  rfl

private instance liftVectorBundle : VectorBundle Scalar.{u} ModelFiber.{u} LiftFiber.{v,w} where
  trivialization_linear' e he := by
    have h : e = liftFrame := he.out
    subst e
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    have h : e = liftFrame := he.out
    have h' : e' = liftFrame := he'.out
    subst e
    subst e'
    have heq : (fun b : Base.{v} => ((liftFrame.{u,v,w}).coordChangeL Scalar.{u} liftFrame b :
        ModelFiber.{u} →L[Scalar.{u}] ModelFiber.{u})) = fun _ => ContinuousLinearMap.id _ _ := by
      funext b
      exact ContinuousLinearMap.ext (liftCoordChange b)
    rw [heq]
    exact continuousOn_const

private def liftChart : BundleChart 7 5 Scalar.{u} Base.{v} LiftFiber.{v,w} where
  base := liftBaseChart
  base_mem := Set.mem_singleton _
  frame := liftFrame
  frame_mem := ⟨Set.mem_singleton _⟩

private def liftCharts : PUnit.{z+1} → BundleChart 7 5 Scalar.{u} Base.{v} LiftFiber.{v,w} :=
  fun _ => liftChart

private theorem liftCover (x : Base.{v}) :
    ∃ i, x ∈ (liftCharts.{u,v,w,z} i).base.source ∩ (liftCharts.{u,v,w,z} i).frame.baseSet :=
  ⟨PUnit.unit, Set.mem_univ _, Set.mem_univ _⟩

private theorem liftDomain (i : PUnit.{z+1}) (x : Coordinates 7) :
    x ∈ (liftCharts.{u,v,w,z} i).domain :=
  ⟨Set.mem_univ _, Set.mem_univ _⟩

private theorem liftChange (i j : PUnit.{z+1}) :
    (liftCharts.{u,v,w,z} i).frameChange (liftCharts.{u,v,w,z} j) = fun _ => 1 := by
  funext y
  unfold BundleChart.frameChange
  rw [← LinearMap.toMatrix_id (Pi.basisFun Scalar.{u} (Fin 5))]
  congr 1
  apply LinearMap.ext
  intro p
  exact liftCoordChange (ULift.up y) p

private theorem liftSmooth (i j : PUnit.{z+1}) :
    ContDiffOn ℝ ∞ ((liftCharts.{u,v,w,z} i).frameChange (liftCharts.{u,v,w,z} j))
      ((liftCharts.{u,v,w,z} i).domain ∩
        (liftCharts.{u,v,w,z} i).base.symm ⁻¹' ((liftCharts.{u,v,w,z} j).base.source ∩ (liftCharts.{u,v,w,z} j).frame.baseSet)) := by
  rw [liftChange]
  exact contDiffOn_const

private def liftConnection (a : Scalar.{u}) : Connection liftCharts.{u,v,w,z} where
  matrix := fun _ => localMatrix a
  smooth := by
    intro i j
    apply ContDiff.contDiffOn
    unfold localMatrix
    fun_prop
  compatible := by
    intro i j y _ _ p
    change (localMatrix a).eval (id y) (fderiv ℝ id y p) *
        (liftCharts.{u,v,w,z} i).frameChange (liftCharts j) y +
      fderiv ℝ ((liftCharts.{u,v,w,z} i).frameChange (liftCharts j)) y p =
        (liftCharts.{u,v,w,z} i).frameChange (liftCharts j) y * (localMatrix a).eval y p
    simp [liftChange, fderiv_id]

private theorem liftDifferent :
    ∃ i y, y ∈ (liftCharts.{u,v,w,z} i).domain ∧
      (liftConnection.{u,v,w,z} 1).matrix i y ≠ (liftConnection.{u,v,w,z} 0).matrix i y := by
  refine ⟨PUnit.unit, 0, liftDomain.{u,v,w,z} PUnit.unit 0, ?_⟩
  intro h
  have hh := congrArg (fun f : Fin 7 → CoeffM Scalar.{u} => f 0 0 1) h
  norm_num [liftConnection, localMatrix, constData, unitMatrix] at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296120.main) := by
  intro h
  have e := h (K := Scalar) _ _ liftCharts liftCover liftSmooth
    (liftConnection 1) (liftConnection 0) liftDifferent PUnit.unit 0 (liftDomain PUnit.unit 0) Finset.univ
  change ordinaryTransgression (localMatrix (1 : Scalar)) (localMatrix 0) 0 Finset.univ =
    superTransgression (localMatrix (1 : Scalar)) (localMatrix 0) 0 Finset.univ at e
  rw [ordinary_value, super_value] at e
  have he := (RCLike.ofReal_injective (K := Scalar)) e
  norm_num at he
