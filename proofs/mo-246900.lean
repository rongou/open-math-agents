import OMAStatements.S_mo_246900
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/- Crux.
∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ),
  AlgebraicIndependent ℝ p →
    ∃ u : Fin n → ℝ,
      (Matrix.of (fun j i => MvPolynomial.eval u (MvPolynomial.pderiv i (p j)))).rank = m.
-/

open scoped BigOperators Topology NNReal ENNReal
open Filter

namespace OMA.S_mo_246900

variable {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

private noncomputable def extendSeries
    (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) :
    FormalMultilinearSeries ℝ (Fin n → A) A :=
  fun k => ∑ j : Fin k → Fin n,
    (p k (fun i => Pi.single (j i) 1)) •
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A).compContinuousLinearMap
        (fun i => (ContinuousLinearMap.proj (R := ℝ) (j i) : (Fin n → A) →L[ℝ] A))

private theorem extendSeries_apply (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ)
    (k : ℕ) (v : Fin k → Fin n → A) :
    extendSeries p k v =
      ∑ j : Fin k → Fin n, (p k (fun i => Pi.single (j i) 1)) •
        (List.ofFn fun i => v i (j i)).prod := by
  simp [extendSeries, ContinuousMultilinearMap.mkPiAlgebraFin_apply]

private theorem norm_extendSeries_le (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ)
    (k : ℕ) : ‖(extendSeries (A := A) p) k‖ ≤ ‖p k‖ * (n : ℝ) ^ k := by
  let term (j : Fin k → Fin n) : (Fin n → A) [×k]→L[ℝ] A :=
    (p k (fun i => Pi.single (j i) 1)) •
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A).compContinuousLinearMap
        (fun i => ContinuousLinearMap.proj (R := ℝ) (j i))
  change ‖∑ j, term j‖ ≤ _
  refine (norm_sum_le Finset.univ term).trans ?_
  calc
    _ ≤ ∑ _j : Fin k → Fin n, ‖p k‖ := by
      apply Finset.sum_le_sum
      intro j _
      simp only [term]
      have hc : ‖p k (fun i => Pi.single (j i) 1)‖ ≤ ‖p k‖ := by
        simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
          (p k).le_opNorm (fun i => Pi.single (j i) 1)
      let b : (Fin n → A) [×k]→L[ℝ] A :=
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A).compContinuousLinearMap
          (fun i => ContinuousLinearMap.proj (R := ℝ) (j i))
      change ‖(p k (fun i => Pi.single (j i) 1)) • b‖ ≤ ‖p k‖
      refine (norm_smul_le (p k (fun i => Pi.single (j i) 1)) b).trans
        ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hc)
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A)
        (fun i => (ContinuousLinearMap.proj (R := ℝ) (j i) : (Fin n → A) →L[ℝ] A))).trans ?_
      have hproj : ∏ i, ‖(ContinuousLinearMap.proj (R := ℝ)
          (j i) : (Fin n → A) →L[ℝ] A)‖ ≤ 1 :=
        Finset.prod_le_one (by intros; positivity) fun i _ =>
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            change ‖v (j i)‖ ≤ 1 * ‖v‖
            simpa only [one_mul] using norm_le_pi_norm v (j i)
      exact (mul_le_mul (ContinuousMultilinearMap.norm_mkPiAlgebraFin (𝕜 := ℝ)
        (A := A) (n := k)).le hproj (by positivity) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [Fintype.card_fun, mul_comm]

private theorem extendSeries_radius_pos (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ)
    (hp : 0 < p.radius) : 0 < (extendSeries (A := A) p).radius := by
  obtain ⟨C, r, hC, hr, h⟩ := p.le_mul_pow_of_radius_pos hp
  let a : ℝ≥0 := ⟨(r * (n + 1 : ℝ))⁻¹, inv_nonneg.mpr (by positivity)⟩
  have ha : 0 < a := by change 0 < (r * (n + 1 : ℝ))⁻¹; positivity
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr ha)
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro k
  calc
    _ ≤ (‖p k‖ * (n : ℝ) ^ k) * (a : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (norm_extendSeries_le p k) (by positivity)
    _ ≤ (C * r ^ k * (n : ℝ) ^ k) * (a : ℝ) ^ k := by gcongr; exact h k
    _ = C * (r * (n : ℝ) * a) ^ k := by simp only [mul_pow]; ring
    _ ≤ C * 1 ^ k := by
      gcongr
      change r * (n : ℝ) * (r * (n + 1 : ℝ))⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = C := by simp

private theorem extendSeries_real (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ)
    (k : ℕ) (v : Fin k → Fin n → ℝ) :
    extendSeries p k v = p k v := by
  rw [extendSeries_apply]
  have hv : v = fun i => ∑ j, v i j • Pi.single j (1 : ℝ) := by
    funext i
    rw [← Finset.univ_sum_single (v i)]
    congr 1
    ext j l
    by_cases hjl : l = j <;> simp [Pi.single_apply, hjl]
  conv_rhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simpa only [smul_eq_mul, List.prod_ofFn] using
    mul_comm (p k (fun i => Pi.single (j i) 1)) (∏ i, v i (j i))

private theorem extendSeries_intertwine {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ)
    (L : A →L[ℝ] B) (a : Fin n → A) (T : Fin n → B →L[ℝ] B)
    (h : ∀ i b, L (a i * b) = T i (L b)) (k : ℕ) :
    L (extendSeries p k (fun _ => a)) =
      ∑ j : Fin k → Fin n, (p k (fun i => Pi.single (j i) 1)) •
        (List.ofFn fun i => T (j i)).prod (L 1) := by
  rw [extendSeries_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  change L (List.ofFn (a ∘ j)).prod = (List.ofFn (T ∘ j)).prod (L 1)
  rw [← List.map_ofFn, ← List.map_ofFn]
  generalize (List.ofFn j) = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, h, ih]

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private abbrev DivisionParameters (n d : ℕ) :=
  Coordinates n × (Coordinates (d + 1) × ℝ)

private noncomputable def shift (d : ℕ) :
    Coordinates (d + 1) →L[ℝ] Coordinates (d + 1) :=
  (LinearMap.pi (Fin.cons (0 : Coordinates (d + 1) →ₗ[ℝ] ℝ)
    (fun i => LinearMap.proj i.castSucc))).toContinuousLinearMap

@[simp] private theorem shift_zero (d : ℕ) (v : Coordinates (d + 1)) :
    shift d v 0 = 0 := by simp [shift]

@[simp] private theorem shift_succ (d : ℕ) (v : Coordinates (d + 1)) (i : Fin d) :
    shift d v i.succ = v i.castSucc := by simp [shift]

private theorem norm_shift_le (d : ℕ) : ‖shift d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using norm_le_pi_norm v j.castSucc

private noncomputable def dropLast (d : ℕ) : Coordinates (d + 1) →L[ℝ] Coordinates d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

private noncomputable def appendZero (d : ℕ) : Coordinates d →L[ℝ] Coordinates (d + 1) :=
  ContinuousLinearMap.pi (Fin.snoc (fun i => ContinuousLinearMap.proj i) 0)

@[simp] private theorem dropLast_apply {d : ℕ} (v : Coordinates (d + 1)) (i : Fin d) :
    dropLast d v i = v i.castSucc := rfl

@[simp] private theorem appendZero_apply_castSucc {d : ℕ} (v : Coordinates d) (i : Fin d) :
    appendZero d v i.castSucc = v i := by simp [appendZero]

@[simp] private theorem appendZero_apply_last {d : ℕ} (v : Coordinates d) :
    appendZero d v (Fin.last d) = 0 := by simp [appendZero]

private noncomputable def companionTop (d : ℕ) (c : ℝ) (a : Coordinates (d + 1)) :
    Coordinates (d + 1) →L[ℝ] Coordinates (d + 1) :=
  c • shift d + (ContinuousLinearMap.proj (Fin.last d)).smulRight (c • a)

private noncomputable def companion (d : ℕ) (c : ℝ) (a : Coordinates (d + 1)) (z : ℝ) :
    Coordinates (d + 2) →L[ℝ] Coordinates (d + 2) :=
  c • shift (d + 1) +
    (ContinuousLinearMap.proj (Fin.last d).castSucc).smulRight (c • appendZero (d + 1) a) +
    z • (ContinuousLinearMap.proj (Fin.last (d + 1))).smulRight
      (Pi.single (Fin.last (d + 1)) (1 : ℝ) : Coordinates (d + 2))

private theorem dropLast_companion (d : ℕ) (c z : ℝ) (a : Coordinates (d + 1))
    (v : Coordinates (d + 2)) :
    dropLast (d + 1) (companion d c a z v) = companionTop d c a (dropLast (d + 1) v) := by
  ext i
  have hsingle : (Pi.single (Fin.last (d + 1)) (1 : ℝ) : Coordinates (d + 2)) i.castSucc = 0 := by
    simp [Pi.single_apply, Fin.castSucc_ne_last]
  have hshift : shift (d + 1) v i.castSucc = shift d (dropLast (d + 1) v) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.castSucc_succ, shift_succ, dropLast_apply]
  simp [companion, companionTop, hsingle, hshift, smul_eq_mul]

private noncomputable def divisor (d : ℕ) (c : ℝ) (a : Coordinates (d + 1)) (z : ℝ) : ℝ :=
  (z / c) ^ (d + 1) - ∑ i : Fin (d + 1), a i * (z / c) ^ (i : ℕ)

private noncomputable def weighted (d : ℕ) (c : ℝ) (a : Coordinates (d + 1)) (z : ℝ) :
    Coordinates (d + 2) →L[ℝ] ℝ :=
  (∑ i : Fin (d + 1), (z / c) ^ (i : ℕ) • ContinuousLinearMap.proj i.castSucc) +
    divisor d c a z • ContinuousLinearMap.proj (Fin.last (d + 1))

private theorem weighted_apply (d : ℕ) (c z : ℝ) (a : Coordinates (d + 1))
    (v : Coordinates (d + 2)) :
    weighted d c a z v = (∑ i : Fin (d + 1), v i.castSucc * (z / c) ^ (i : ℕ)) +
      v (Fin.last (d + 1)) * divisor d c a z := by
  simp [weighted, mul_comm, smul_eq_mul, ContinuousLinearMap.sum_apply]

private theorem weighted_shift (d : ℕ) (c z : ℝ) (a : Coordinates (d + 1))
    (v : Coordinates (d + 2)) :
    weighted d c a z (shift (d + 1) v) =
      (z / c) * (∑ i : Fin d, v i.castSucc.castSucc * (z / c) ^ (i : ℕ)) +
      v (Fin.last d).castSucc * divisor d c a z := by
  rw [weighted_apply, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.castSucc_zero, shift_zero, Fin.val_zero, pow_zero, mul_one, zero_add,
    Fin.castSucc_succ, shift_succ, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem weighted_companion (d : ℕ) {c : ℝ} (hc : c ≠ 0) (z : ℝ)
    (a : Coordinates (d + 1)) (v : Coordinates (d + 2)) :
    weighted d c a z (companion d c a z v) = z * weighted d c a z v := by
  have ha : weighted d c a z (appendZero (d + 1) a) =
      ∑ i : Fin (d + 1), a i * (z / c) ^ (i : ℕ) := by
    simp [weighted_apply]
  have hlast : weighted d c a z (Pi.single (Fin.last (d + 1)) 1) =
      divisor d c a z := by
    simp [weighted_apply, Pi.single_apply, Fin.castSucc_ne_last]
  rw [show companion d c a z v = c • shift (d + 1) v +
      v (Fin.last d).castSucc • (c • appendZero (d + 1) a) +
      z • (v (Fin.last (d + 1)) • Pi.single (Fin.last (d + 1)) 1) by rfl]
  simp only [map_add, map_smul, smul_eq_mul, weighted_shift, ha, hlast]
  rw [weighted_apply, Fin.sum_univ_castSucc
    (fun i : Fin (d + 1) => v i.castSucc * (z / c) ^ (i : ℕ))]
  simp only [Fin.val_last, Fin.val_castSucc, divisor]
  rw [pow_succ' (z / c) d]
  have he : c * (z / c) = z := by field_simp
  linear_combination
    (∑ i : Fin d, v i.castSucc.castSucc * (z / c) ^ (i : ℕ)) * he +
      v (Fin.last d).castSucc * (z / c) ^ d * he

private theorem weighted_first (d : ℕ) (c z : ℝ) (a : Coordinates (d + 1)) :
    weighted d c a z (Pi.single 0 1) = 1 := by
  rw [weighted_apply, Fin.sum_univ_succ]
  simp [Pi.single_apply, Fin.castSucc_succ]

private noncomputable def divisionArgs (n d : ℕ) (c : ℝ)
    (w : Coordinates n × (Coordinates (d + 1) × ℝ)) :
    Fin (n + 1) → (Coordinates (d + 2) →L[ℝ] Coordinates (d + 2)) :=
  Fin.snoc (fun i => w.1 i • 1) (companion d c w.2.1 w.2.2)

private theorem analyticAt_divisionArgs (n d : ℕ) (c : ℝ)
    (w : Coordinates n × (Coordinates (d + 1) × ℝ)) :
    AnalyticAt ℝ (divisionArgs n d c) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [divisionArgs, Fin.snoc_last, companion]
    let inner := ContinuousLinearMap.snd ℝ (Coordinates n) (Coordinates (d + 1) × ℝ)
    let coeffs := ContinuousLinearMap.fst ℝ (Coordinates (d + 1)) ℝ ∘L inner
    let z := ContinuousLinearMap.snd ℝ (Coordinates (d + 1)) ℝ ∘L inner
    let op := ContinuousLinearMap.smulRightL ℝ (Coordinates (d + 2))
      (Coordinates (d + 2)) (ContinuousLinearMap.proj (Fin.last d).castSucc)
    let M := op ∘L (c • (appendZero (d + 1) ∘L coeffs))
    let L : Coordinates (d + 2) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last (d + 1))
    let N := z.smulRight (L.smulRight
      (Pi.single (Fin.last (d + 1)) (1 : ℝ) : Coordinates (d + 2)))
    exact (analyticAt_const.add (M.analyticAt w)).add (N.analyticAt w)
  · simp only [divisionArgs, Fin.snoc_castSucc]
    exact (((ContinuousLinearMap.proj (R := ℝ) j) ∘L
      ContinuousLinearMap.fst ℝ (Coordinates n) (Coordinates (d + 1) × ℝ)).analyticAt w).smul
        analyticAt_const

private theorem norm_divisionArgs_zero (n d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ‖divisionArgs n d c 0‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [divisionArgs, Fin.snoc_last, Prod.snd_zero, Prod.fst_zero, companion,
      map_zero, smul_zero, ContinuousLinearMap.smulRight_zero, add_zero, zero_smul, norm_smul,
      Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc (norm_shift_le (d + 1))
  · simp [divisionArgs, hc]

private theorem divisionArgs_intertwine {n d : ℕ} {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {c z : ℝ} {u : Coordinates n} {a : Coordinates (d + 1)}
    {L : Coordinates (d + 2) →L[ℝ] B} {S : B →L[ℝ] B}
    (h : ∀ v, L (companion d c a z v) = S (L v)) (e : Coordinates (d + 2))
    (i : Fin (n + 1)) (b : Coordinates (d + 2) →L[ℝ] Coordinates (d + 2)) :
    (L ∘L ContinuousLinearMap.apply ℝ (Coordinates (d + 2)) e)
        (divisionArgs n d c (u, a, z) i * b) =
      (Fin.snoc (fun j => u j • (1 : B →L[ℝ] B)) S : Fin (n + 1) → B →L[ℝ] B) i
        ((L ∘L ContinuousLinearMap.apply ℝ (Coordinates (d + 2)) e) b) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [divisionArgs, ContinuousLinearMap.mul_apply] using h (b e)
  · simp [divisionArgs, ContinuousLinearMap.mul_apply]

private theorem divideByUniversalMonic {n : ℕ} (d : ℕ) {g : Coordinates (n + 1) → ℝ}
    (hg : AnalyticAt ℝ g 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 0 < c → c < ε →
      ∃ R : Coordinates n × Coordinates (d + 1) → Coordinates (d + 1),
        ∃ Q : Coordinates n × (Coordinates (d + 1) × ℝ) → ℝ,
          AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ Q 0 ∧
            ∀ᶠ w in 𝓝 0, g (Fin.snoc w.1 w.2.2) =
              (∑ i : Fin (d + 1), R (w.1, w.2.1) i * (w.2.2 / c) ^ (i : ℕ)) +
                Q w * divisor d c w.2.1 w.2.2 := by
  obtain ⟨p, r, hpg⟩ := hg
  let A := Coordinates (d + 2) →L[ℝ] Coordinates (d + 2)
  let P : FormalMultilinearSeries ℝ (Fin (n + 1) → A) A := extendSeries p
  have hP : 0 < P.radius := extendSeries_radius_pos p (hpg.r_pos.trans_le hpg.r_le)
  obtain ⟨ε, _, hε0, hεP⟩ := ENNReal.lt_iff_exists_real_btwn.mp hP
  refine ⟨ε, ENNReal.ofReal_pos.mp hε0, ?_⟩
  intro c hc' hcε
  let arg := divisionArgs n d c
  let e : Coordinates (d + 2) := Pi.single 0 1
  let output : DivisionParameters n d → Coordinates (d + 2) := fun w => P.sum (arg w) e
  have harg0 : arg 0 ∈ Metric.eball 0 P.radius := by
    simpa [Metric.mem_eball, edist_dist, dist_zero_right] using
      (ENNReal.ofReal_le_ofReal (norm_divisionArgs_zero n d hc'.le)).trans_lt
        ((ENNReal.ofReal_le_ofReal hcε.le).trans_lt hεP)
  have ho : AnalyticAt ℝ output 0 :=
    ((ContinuousLinearMap.apply ℝ (Coordinates (d + 2)) e).analyticAt _).comp
      (((P.hasFPowerSeriesOnBall hP).analyticOnNhd _ harg0).comp
        (analyticAt_divisionArgs n d c 0))
  let insert : Coordinates n × Coordinates (d + 1) →L[ℝ] DivisionParameters n d :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
  let truncate : DivisionParameters n d →L[ℝ] Coordinates n × Coordinates (d + 1) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
  let reset := insert ∘L truncate
  let scalar (w : DivisionParameters n d) : Coordinates (n + 1) := Fin.snoc w.1 w.2.2
  have hscalar : Continuous scalar := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [scalar] using (show Continuous (fun w : DivisionParameters n d => w.2.2) by fun_prop)
    · simpa [scalar] using (show Continuous (fun w : DivisionParameters n d => w.1 j) by fun_prop)
  let R : Coordinates n × Coordinates (d + 1) → Coordinates (d + 1) :=
    fun w => dropLast (d + 1) (output (w.1, w.2, 0))
  let Q : DivisionParameters n d → ℝ := fun w => output w (Fin.last (d + 1))
  refine ⟨R, Q, ?_, ?_, ?_⟩
  · have ho' : AnalyticAt ℝ output (insert 0) := by simpa using ho
    exact ((dropLast (d + 1)).analyticAt _).comp (ho'.comp (insert.analyticAt 0))
  · exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.last (d + 1))).analyticAt _).comp ho
  have harg : ∀ᶠ w in 𝓝 (0 : DivisionParameters n d), arg w ∈ Metric.eball 0 P.radius :=
    (analyticAt_divisionArgs n d c 0).continuousAt (Metric.isOpen_eball.mem_nhds harg0)
  have hreset0 : Tendsto reset (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using
      (show ContinuousAt reset 0 from reset.continuous.continuousAt).tendsto
  have hreset : ∀ᶠ w in 𝓝 (0 : DivisionParameters n d), arg (reset w) ∈ Metric.eball 0 P.radius :=
    hreset0.eventually harg
  have hsmall : ∀ᶠ w in 𝓝 (0 : DivisionParameters n d), scalar w ∈ Metric.eball 0 r :=
    hscalar.continuousAt.tendsto.eventually (by
      have h0 : scalar 0 = 0 := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [scalar]
      rw [h0]
      exact Metric.eball_mem_nhds _ hpg.r_pos)
  filter_upwards [harg, hreset, hsmall] with w hw hw' hs
  have top : dropLast (d + 1) (output w) = R (w.1, w.2.1) := by
    let D := dropLast (d + 1) ∘L ContinuousLinearMap.apply ℝ (Coordinates (d + 2)) e
    let T : Fin (n + 1) → Coordinates (d + 1) →L[ℝ] Coordinates (d + 1) :=
      Fin.snoc (fun i => w.1 i • 1) (companionTop d c w.2.1)
    change D (P.sum (arg w)) = D (P.sum (arg (reset w)))
    rw [FormalMultilinearSeries.sum, FormalMultilinearSeries.sum,
      D.map_tsum (P.summable hw), D.map_tsum (P.summable hw')]
    congr 1
    funext k
    have h₁ := extendSeries_intertwine p D (arg w) T
      (divisionArgs_intertwine (dropLast_companion d c w.2.2 w.2.1) e) k
    have h₂ := extendSeries_intertwine p D (arg (reset w)) T
      (divisionArgs_intertwine (dropLast_companion d c 0 w.2.1) e) k
    exact h₁.trans h₂.symm
  have value : g (scalar w) = weighted d c w.2.1 w.2.2 (output w) := by
    let L := weighted d c w.2.1 w.2.2 ∘L ContinuousLinearMap.apply ℝ (Coordinates (d + 2)) e
    let T : Fin (n + 1) → ℝ →L[ℝ] ℝ :=
      Fin.snoc (fun i => w.1 i • 1) (w.2.2 • 1)
    change g (scalar w) = L (P.sum (arg w))
    have hscalarSum := hpg.hasSum hs
    rw [zero_add] at hscalarSum
    rw [← hscalarSum.tsum_eq, FormalMultilinearSeries.sum, L.map_tsum (P.summable hw)]
    congr 1
    funext k
    have h₁ := extendSeries_intertwine p L (arg w) T
      (divisionArgs_intertwine (u := w.1) (S := w.2.2 • (1 : ℝ →L[ℝ] ℝ))
        (by simpa [smul_eq_mul] using weighted_companion d hc'.ne' w.2.2 w.2.1) e) k
    have h₂ := extendSeries_intertwine p (ContinuousLinearMap.id ℝ ℝ) (scalar w) T
      (fun i b => Fin.lastCases (by simp [T, scalar, smul_eq_mul])
        (fun j => by simp [T, scalar, smul_eq_mul]) i) k
    have hL : L 1 = 1 := weighted_first d c w.2.2 w.2.1
    rw [hL] at h₁
    rw [extendSeries_real] at h₂
    exact h₂.trans h₁.symm
  rw [value, weighted_apply]
  change (∑ i, (dropLast (d + 1) (output w)) i * _) + _ = _
  rw [top]

private theorem coefficients_eq_zero {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {b : Coordinates d} {h : ℝ → ℝ} (hh : ContinuousAt h 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℝ),
      (∑ i : Fin d, b i * (z / c) ^ (i : ℕ)) = (z / c) ^ d * h z) : b = 0 := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    have hl : ContinuousAt (fun z : ℝ => ∑ i : Fin (d + 1), b i * (z / c) ^ (i : ℕ)) 0 :=
      by fun_prop
    have hr : ContinuousAt (fun z => (z / c) ^ (d + 1) * h z) 0 := by fun_prop
    have hb : b 0 = 0 := by
      have h := tendsto_nhds_unique_of_eventuallyEq
        (hl.tendsto.mono_left nhdsWithin_le_nhds) (hr.tendsto.mono_left nhdsWithin_le_nhds) he
      simpa [Fin.sum_univ_succ, pow_succ] using h
    have hs : (fun i : Fin d => b i.succ) = 0 := by
      apply ih
      filter_upwards [he, self_mem_nhdsWithin] with z hz hn
      have hz0 : z / c ≠ 0 := div_ne_zero hn hc
      apply mul_left_cancel₀ hz0
      simpa [Fin.sum_univ_succ, hb, pow_succ, Finset.mul_sum, mul_comm, mul_assoc,
        mul_left_comm] using hz
    ext i
    exact Fin.cases hb (fun j => congrFun hs j) i

private theorem analyticImplicitZero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {R : E × F → F} (hR : AnalyticAt ℝ R 0) (h0 : R 0 = 0)
    (h : Function.Injective (fderiv ℝ (fun v : F => R (0, v)) 0)) :
    ∃ a : E → F, a 0 = 0 ∧ AnalyticAt ℝ a 0 ∧ ∀ᶠ u in 𝓝 0, R (u, a u) = 0 := by
  let H := fun w : E × F => (w.1, R w)
  let D := ContinuousLinearMap.fst ℝ E F |>.prod (fderiv ℝ R 0)
  have hH : AnalyticAt ℝ H 0 := ((ContinuousLinearMap.fst ℝ E F).analyticAt 0).prod hR
  have hHd : HasStrictFDerivAt H D 0 :=
    ((ContinuousLinearMap.fst ℝ E F).hasStrictFDerivAt).prodMk hR.hasStrictFDerivAt
  have hD (v : F) : fderiv ℝ (fun a : F => R (0, a)) 0 v = fderiv ℝ R 0 (0, v) := by
    let incl : F →L[ℝ] E × F := (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)
    have hr : HasFDerivAt R (fderiv ℝ R 0) (incl 0) := by
      simpa using hR.hasStrictFDerivAt.hasFDerivAt
    exact congrArg (fun L : F →L[ℝ] F => L v) (hr.comp 0 incl.hasFDerivAt).fderiv
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).2
    intro w hw
    have hx : w.1 = 0 := congrArg Prod.fst hw
    have hy : fderiv ℝ R 0 w = 0 := congrArg Prod.snd hw
    have hz : fderiv ℝ (fun a : F => R (0, a)) 0 w.2 = 0 := by
      rw [hD, ← hx, Prod.mk.eta, hy]
    exact Prod.ext hx (h (by simpa using hz))
  let B := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hB : HasStrictFDerivAt H B.toContinuousLinearMap 0 := hHd
  let e := hB.toOpenPartialHomeomorph H
  have he : e 0 = 0 := by
    change H 0 = 0
    exact Prod.ext rfl h0
  have hs : (0 : E × F) ∈ e.source := hB.mem_toOpenPartialHomeomorph_source
  have ht : (0 : E × F) ∈ e.target := he ▸ e.map_source hs
  have he' : e.symm 0 = 0 := by simpa only [he] using e.left_inv hs
  have hA : AnalyticAt ℝ e.symm 0 := e.analyticAt_symm ht
    (by rw [he']; exact hH) (by rw [he']; exact hB.hasFDerivAt.fderiv)
  let inp : E →L[ℝ] E × F := (ContinuousLinearMap.id ℝ E).prod 0
  let a : E → F := fun u => (e.symm (inp u)).2
  refine ⟨a, by simp [a, he'], ?_, ?_⟩
  · have ha' : AnalyticAt ℝ e.symm (inp 0) := by simpa using hA
    exact ((ContinuousLinearMap.snd ℝ E F).analyticAt _).comp (ha'.comp (inp.analyticAt 0))
  have : ∀ᶠ u in 𝓝 (0 : E), inp u ∈ e.target :=
    inp.continuous.continuousAt.tendsto.eventually (by
      simpa using e.open_target.mem_nhds ht)
  filter_upwards [this] with u hu
  have hr : H (e.symm (inp u)) = (u, 0) := e.right_inv hu
  have hr₁ : (e.symm (inp u)).1 = u := congrArg Prod.fst hr
  have hr' : e.symm (inp u) = (u, a u) := Prod.ext hr₁ rfl
  simpa only [H, hr'] using congrArg Prod.snd hr

private noncomputable def evaluateCoeffs (d : ℕ) (c z : ℝ) :
    Coordinates (d + 1) →L[ℝ] ℝ :=
  ∑ i : Fin (d + 1), (z / c) ^ (i : ℕ) • ContinuousLinearMap.proj i

private theorem evaluateCoeffs_apply (d : ℕ) (c z : ℝ) (b : Coordinates (d + 1)) :
    evaluateCoeffs d c z b = ∑ i : Fin (d + 1), b i * (z / c) ^ (i : ℕ) := by
  simp [evaluateCoeffs, ContinuousLinearMap.sum_apply, smul_eq_mul, mul_comm]

private theorem prepareFromDivision {n d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : Coordinates (n + 1) → ℝ} {h : ℝ → ℝ} (hh : ContinuousAt h 0) (h0 : h 0 ≠ 0)
    (hf : ∀ᶠ z in 𝓝 0, f (Fin.snoc 0 z) = z ^ (d + 1) * h z)
    {R : Coordinates n × Coordinates (d + 1) → Coordinates (d + 1)}
    {Q : DivisionParameters n d → ℝ}
    (hR : AnalyticAt ℝ R 0) (hQ : AnalyticAt ℝ Q 0)
    (he : ∀ᶠ w in 𝓝 0, f (Fin.snoc w.1 w.2.2) =
      evaluateCoeffs d c w.2.2 (R (w.1, w.2.1)) + Q w * divisor d c w.2.1 w.2.2) :
    ∃ a : Coordinates n → Coordinates (d + 1), a 0 = 0 ∧ AnalyticAt ℝ a 0 ∧
      (∀ᶠ u in 𝓝 0, R (u, a u) = 0) ∧ Q 0 ≠ 0 := by
  let axis : ℝ →L[ℝ] DivisionParameters n d :=
    (0 : ℝ →L[ℝ] Coordinates n).prod
      ((0 : ℝ →L[ℝ] Coordinates (d + 1)).prod (ContinuousLinearMap.id ℝ ℝ))
  let vert : Coordinates (d + 1) →L[ℝ] DivisionParameters n d :=
    (0 : Coordinates (d + 1) →L[ℝ] Coordinates n).prod
      ((ContinuousLinearMap.id ℝ _).prod (0 : Coordinates (d + 1) →L[ℝ] ℝ))
  have haxis : Tendsto axis (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (axis.continuous.continuousAt (x := 0)).tendsto
  have hQcont : ContinuousAt (fun z => Q (axis z)) 0 := by
    have hQ' : ContinuousAt Q (axis 0) := by simpa using hQ.continuousAt
    exact hQ'.comp (axis.continuous.continuousAt (x := (0 : ℝ)))
  have hpow (z : ℝ) : (z / c) ^ (d + 1) * c ^ (d + 1) = z ^ (d + 1) := by
    rw [← mul_pow, div_mul_cancel₀ _ hc]
  have haxisEq : ∀ᶠ z in 𝓝 0,
      evaluateCoeffs d c z (R 0) = (z / c) ^ (d + 1) * (c ^ (d + 1) * h z - Q (axis z)) := by
    filter_upwards [hf, haxis.eventually he] with z hz hE
    change f (Fin.snoc 0 z) = evaluateCoeffs d c z (R 0) + Q (axis z) * divisor d c 0 z at hE
    rw [hz, ← hpow z] at hE
    simp [divisor] at hE
    linear_combination -hE
  have hR0 : R 0 = 0 := by
    have hC : ContinuousAt (fun z => c ^ (d + 1) * h z - Q (axis z)) 0 :=
      (continuousAt_const.mul hh).sub hQcont
    apply coefficients_eq_zero hc hC
    exact (haxisEq.mono fun z hz => by simpa only [evaluateCoeffs_apply] using hz).filter_mono
      nhdsWithin_le_nhds
  have hQeq : ∀ᶠ z in 𝓝[≠] (0 : ℝ), Q (axis z) = c ^ (d + 1) * h z := by
    filter_upwards [haxisEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
    have hnz : (z / c) ^ (d + 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hz0 hc)
    rw [hR0, map_zero, eq_comm, mul_eq_zero, or_iff_right hnz, sub_eq_zero] at hz
    exact hz.symm
  have hQ0 : Q 0 ≠ 0 := by
    have hv := tendsto_nhds_unique_of_eventuallyEq
      (hQcont.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuousAt_const.mul hh).tendsto.mono_left nhdsWithin_le_nhds) hQeq
    rw [← axis.map_zero] 
    exact hv.trans_ne (mul_ne_zero (pow_ne_zero _ hc) h0)
  have hRpartial : AnalyticAt ℝ (fun a : Coordinates (d + 1) => R (0, a)) 0 := by
    let incl : Coordinates (d + 1) →L[ℝ] Coordinates n × Coordinates (d + 1) :=
      (0 : Coordinates (d + 1) →L[ℝ] Coordinates n).prod (ContinuousLinearMap.id ℝ _)
    exact (show AnalyticAt ℝ R (incl 0) from hR).comp (incl.analyticAt 0)
  let DR := fderiv ℝ (fun a : Coordinates (d + 1) => R (0, a)) 0
  have hDR : Function.Injective DR := by
    apply (injective_iff_map_eq_zero DR).2
    intro v hv
    let dh (z : ℝ) := fderiv ℝ Q (axis z) (vert v)
    have hdh : ContinuousAt dh 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (vert v)).continuous.continuousAt.comp
        ((show AnalyticAt ℝ (fderiv ℝ Q) (axis 0) from hQ.fderiv).continuousAt.comp
          axis.continuous.continuousAt)
    have hC : ContinuousAt (fun z => dh z / Q (axis z)) 0 := hdh.div hQcont hQ0
    apply coefficients_eq_zero hc hC
    suffices ∀ᶠ z : ℝ in 𝓝 0,
        (∑ i : Fin (d + 1), v i * (z / c) ^ (i : ℕ)) =
          (z / c) ^ (d + 1) * (dh z / Q (axis z)) from this.filter_mono nhdsWithin_le_nhds
    have hNZ : ∀ᶠ z in 𝓝 0, Q (axis z) ≠ 0 := hQcont.eventually_ne hQ0
    filter_upwards [haxis.eventually (eventually_eventually_nhds.2 he),
      haxis.eventually hQ.eventually_analyticAt, hNZ] with z hz hq hnz
    let shiftZ := fun a : Coordinates (d + 1) => vert a + axis z
    have hshift0 : shiftZ 0 = axis z := by simp [shiftZ]
    have hshift : HasFDerivAt shiftZ vert 0 := vert.hasFDerivAt.add_const (axis z)
    have hz' : ∀ᶠ a in 𝓝 (0 : Coordinates (d + 1)), f (Fin.snoc 0 z) =
        evaluateCoeffs d c z (R (0, a)) + Q (shiftZ a) * divisor d c a z := by
      rw [← hshift0] at hz
      simpa [shiftZ, vert, axis] using hshift.continuousAt.tendsto.eventually hz
    have hQz := (show AnalyticAt ℝ Q (shiftZ 0) by rw [hshift0]; exact hq).hasStrictFDerivAt
      |>.hasFDerivAt.comp 0 hshift
    have hRz := (evaluateCoeffs d c z).hasFDerivAt.comp 0 hRpartial.hasStrictFDerivAt.hasFDerivAt
    have hPz : HasFDerivAt (fun a => divisor d c a z) (-evaluateCoeffs d c z) 0 := by
      have hfun : (fun a => divisor d c a z) =
          (fun _ : Coordinates (d + 1) => (z / c) ^ (d + 1)) - ⇑(evaluateCoeffs d c z) := by
        funext a
        simp [divisor, evaluateCoeffs_apply]
      rw [hfun]
      simpa only [zero_sub] using
        (hasFDerivAt_const ((z / c) ^ (d + 1)) (0 : Coordinates (d + 1))).sub
          (evaluateCoeffs d c z).hasFDerivAt
    have HD := (hRz.add (hQz.mul hPz)).congr_of_eventuallyEq hz'
    have hv' := congrArg (fun L : Coordinates (d + 1) →L[ℝ] ℝ => L v) HD.fderiv
    change fderiv ℝ (fun a : Coordinates (d + 1) => R (0, a)) 0 v = 0 at hv
    simp [hv, divisor, hshift0, dh, smul_eq_mul] at hv'
    rw [evaluateCoeffs_apply] at hv'
    rw [← mul_div_assoc]
    apply (eq_div_iff hnz).2
    first | linear_combination hv' | linear_combination -hv'
  obtain ⟨a, ha0, ha, hae⟩ := analyticImplicitZero hR hR0 hDR
  exact ⟨a, ha0, ha, hae, hQ0⟩

private theorem analyticWeierstrassDivision (n d : ℕ)
    (f g : Coordinates (n + 1) → ℝ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, f (Fin.snoc 0 z) = z ^ d * h z) :
    ∃ q : Coordinates (n + 1) → ℝ, AnalyticAt ℝ q 0 ∧
      ∃ r : Fin d → Coordinates n → ℝ, (∀ i, AnalyticAt ℝ (r i) 0) ∧
        ∀ᶠ y in 𝓝 0, g y = f y * q y +
          ∑ i : Fin d, r i (y ∘ Fin.castSucc) * y (Fin.last n) ^ (i : ℕ) := by
  have snoc0 : (Fin.snoc 0 0 : Coordinates (n + 1)) = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  obtain ⟨h, hh, hh0, hEq⟩ := h
  cases d with
  | zero =>
    have hf0 : f 0 ≠ 0 := by
      have he : f 0 = h 0 := by simpa [snoc0] using hEq.self_of_nhds
      exact he.trans_ne hh0
    refine ⟨fun y => g y / f y, hg.div hf hf0, Fin.elim0, fun i => i.elim0, ?_⟩
    filter_upwards [hf.continuousAt.eventually_ne hf0] with y hy
    simp only [Fin.sum_univ_zero, add_zero]
    rw [mul_comm, div_mul_cancel₀ _ hy]
  | succ d =>
    obtain ⟨εf, hεf, hfDiv⟩ := divideByUniversalMonic d hf
    obtain ⟨εg, hεg, hgDiv⟩ := divideByUniversalMonic d hg
    let c := min εf εg / 2
    have hmin : 0 < min εf εg := lt_min hεf hεg
    have hc : 0 < c := by dsimp [c]; positivity
    have hcmin : c < min εf εg := by dsimp [c]; linarith
    obtain ⟨Rf, Qf, hRf, hQf, hfe⟩ := hfDiv c hc (hcmin.trans_le (min_le_left _ _))
    obtain ⟨Rg, Qg, hRg, hQg, hge⟩ := hgDiv c hc (hcmin.trans_le (min_le_right _ _))
    obtain ⟨a, ha0, ha, hae, hQf0⟩ := prepareFromDivision hc.ne' hh.continuousAt hh0 hEq
      hRf hQf (by simpa only [evaluateCoeffs_apply] using hfe)
    let W (y : Coordinates (n + 1)) : DivisionParameters n d :=
      (dropLast n y, a (dropLast n y), y (Fin.last n))
    have hW0 : W 0 = 0 := by simp [W, ha0]
    have hWa : AnalyticAt ℝ W 0 := by
      have hD := (dropLast n).analyticAt 0
      have ha' : AnalyticAt ℝ a (dropLast n 0) := by simpa using ha
      have hz : AnalyticAt ℝ (fun y : Coordinates (n + 1) => y (Fin.last n)) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
          (Fin.last n)).analyticAt 0
      exact hD.prod ((ha'.comp hD).prod hz)
    have hW : Tendsto W (𝓝 0) (𝓝 0) := hW0 ▸ hWa.continuousAt.tendsto
    have hQfa : AnalyticAt ℝ (Qf ∘ W) 0 :=
      (show AnalyticAt ℝ Qf (W 0) by simpa only [hW0] using hQf).comp hWa
    have hQga : AnalyticAt ℝ (Qg ∘ W) 0 :=
      (show AnalyticAt ℝ Qg (W 0) by simpa only [hW0] using hQg).comp hWa
    let r (i : Fin (d + 1)) (u : Coordinates n) := Rg (u, a u) i / c ^ (i : ℕ)
    have hPair : AnalyticAt ℝ (fun u : Coordinates n => (u, a u)) 0 := analyticAt_id.prod ha
    have hRg' : AnalyticAt ℝ Rg ((fun u : Coordinates n => (u, a u)) 0) := by
      change AnalyticAt ℝ Rg (0, a 0)
      rw [ha0]
      exact hRg
    have hrr : AnalyticAt ℝ (fun u => Rg (u, a u)) 0 :=
      AnalyticAt.comp (f := fun u : Coordinates n => (u, a u)) hRg' hPair
    refine ⟨fun y => Qg (W y) / Qf (W y), hQga.div hQfa (by simpa [hW0] using hQf0), r, ?_, ?_⟩
    · intro i
      exact (((ContinuousLinearMap.proj (R := ℝ) i).analyticAt _).comp hrr).div
        analyticAt_const (pow_ne_zero _ hc.ne')
    have hD : Tendsto (dropLast n) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using ((dropLast n).continuous.continuousAt (x := 0)).tendsto
    filter_upwards [hW.eventually hfe, hW.eventually hge, hD.eventually hae,
      hQfa.continuousAt.eventually_ne (by simpa [hW0] using hQf0)] with y hyf hyg hyR hyQ
    have he : Fin.snoc (W y).1 (W y).2.2 = y := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [W]
    rw [he] at hyf hyg
    change Rf ((W y).1, (W y).2.1) = 0 at hyR
    rw [hyR] at hyf
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hyf
    rw [hyg]
    have hm : f y * (Qg (W y) / Qf (W y)) = Qg (W y) * divisor d c (W y).2.1 (W y).2.2 := by
      rw [hyf]
      change Qf (W y) ≠ 0 at hyQ
      field_simp
    rw [hm, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [W, r, div_pow]
    have hdrop : y ∘ Fin.castSucc = dropLast n y := rfl
    rw [hdrop]
    ring


private abbrev Coord (n : ℕ) := Fin n → ℝ

private def germOf {n : ℕ} {x : Coord n} {f : Coord n → ℝ}
    (hf : AnalyticAt ℝ f x) : analyticGermSubring x :=
  ⟨(f : Germ (𝓝 x) ℝ), ⟨f, hf, rfl⟩⟩

private theorem germOf_eq {n : ℕ} {x : Coord n} {f g : Coord n → ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (h : f =ᶠ[𝓝 x] g) :
    germOf hf = germOf hg :=
  Subtype.ext (Germ.coe_eq.mpr h)

private theorem pullback_germOf {n m : ℕ} {x : Coord n} {f : Coord n → Coord m}
    (hf : AnalyticAt ℝ f x) {g : Coord m → ℝ} (hg : AnalyticAt ℝ g (f x)) :
    analyticPullback hf (germOf hg) = germOf (hg.comp hf) :=
  Subtype.ext (Germ.coe_compTendsto g hf.continuousAt.tendsto)

private theorem pullback_comp {n m k : ℕ} {x : Coord n}
    {f : Coord n → Coord m} {g : Coord m → Coord k}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x)) :
    (analyticPullback hf).comp (analyticPullback hg) = analyticPullback (hg.comp hf) := by
  ext a : 1
  obtain ⟨u, hu, he⟩ := a.property
  have h : a = germOf hu := Subtype.ext he.symm
  subst a
  simp only [RingHom.comp_apply, pullback_germOf]

private noncomputable def initial (n : ℕ) : Coord (n + 1) →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

private noncomputable def finalCoord (n : ℕ) : Coord (n + 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.last n)

private theorem integralDim_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hi : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro P Q hpq
    have hp : P.asIdeal < Q.asIdeal := hpq
    obtain ⟨s, hsq, hsp⟩ := SetLike.exists_of_lt hp
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hp.le ⟨hsq, hsp⟩
      (Algebra.IsIntegral.isIntegral s)
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    rw [Order.krullDim]
    apply sSup_le
    rintro _ ⟨p, rfl⟩
    have hbot : (⊥ : Ideal S).comap (algebraMap R S) ≤ p.head.asIdeal := by
      intro r hr
      have hz : algebraMap R S r = 0 := Ideal.mem_bot.mp hr
      rw [hi (hz.trans (map_zero _).symm)]
      exact p.head.asIdeal.zero_mem
    obtain ⟨Q, _, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.head.asIdeal
      (⊥ : Ideal S) hbot
    letI : Q.IsPrime := hQ
    letI : Q.LiesOver p.head.asIdeal := ⟨hQc.symm⟩
    obtain ⟨q, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp p Q
    simpa only [hlen] using Order.LTSeries.length_le_krullDim q

private theorem quotientDim_eq_of_span
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) {d : ℕ} (s : Fin d → S)
    (hs : ∀ b : S, ∃ a : Fin d → R, g b = ∑ i, g (f (a i) * s i)) :
    ringKrullDim (S ⧸ RingHom.ker g) = ringKrullDim (R ⧸ RingHom.ker (g.comp f)) := by
  let iq := RingHom.ker (g.comp f)
  let jq := RingHom.ker g
  let φ : (R ⧸ iq) →+* (S ⧸ jq) := Ideal.quotientMap _ f (by
    intro r hr
    exact hr)
  have hφ : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).2
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk jq (f r) = 0 at hx
    have hm : f r ∈ jq := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show r ∈ iq from hm)
  letI := φ.toAlgebra
  have hfin : Module.Finite (R ⧸ iq) (S ⧸ jq) := by
    classical
    apply Module.finite_def.mpr
    refine ⟨Finset.univ.image fun i => Ideal.Quotient.mk jq (s i), ?_⟩
    apply top_unique
    intro y _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hs b
    have hb : Ideal.Quotient.mk jq b = ∑ i, Ideal.Quotient.mk iq (a i) •
        Ideal.Quotient.mk jq (s i) := by
      apply eq_of_sub_eq_zero
      change Ideal.Quotient.mk jq b - ∑ i, Ideal.Quotient.mk jq (f (a i) * s i) = 0
      rw [← map_sum, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker,
        map_sub, map_sum, ha, sub_self]
    rw [hb]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  exact integralDim_eq hφ

private theorem analyticAt_eqZero_of_ball {n : ℕ} {x z : Coord n} {r : ℝ}
    {f : Coord n → ℝ} (hf : AnalyticOnNhd ℝ f (Metric.ball x r))
    (hr : 0 < r) (hz : z ∈ Metric.ball x r)
    (h : ∀ᶠ u in 𝓝 z, f u = 0) : ∀ᶠ u in 𝓝 x, f u = 0 :=
  (show ∀ᶠ u in 𝓝 x, u ∈ Metric.ball x r from Metric.ball_mem_nhds x hr).mono <|
    hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball x r).isPreconnected hz h

private theorem germ_mul_eq_zero {n : ℕ} {x : Coord n}
    (a b : analyticGermSubring x) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  obtain ⟨f, hf, hfe⟩ := a.property
  obtain ⟨g, hg, hge⟩ := b.property
  change (f : Germ (𝓝 x) ℝ) = a.val at hfe
  change (g : Germ (𝓝 x) ℝ) = b.val at hge
  have hh := congrArg Subtype.val h
  change a.val * b.val = (0 : Germ (𝓝 x) ℝ) at hh
  rw [← hfe, ← hge, ← Germ.coe_mul] at hh
  have he : ∀ᶠ u in 𝓝 x, f u * g u = 0 := Germ.coe_eq.mp hh
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (he.and (hf.eventually_analyticAt.and
    hg.eventually_analyticAt))
  by_contra hb
  have hzn : ∃ z ∈ Metric.ball x r, f z ≠ 0 := by
    by_contra! hc
    apply ha
    have hb : ∀ᶠ u in 𝓝 x, u ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
    exact Subtype.ext (hfe.symm.trans (Germ.coe_eq.mpr (hb.mono hc)))
  obtain ⟨z, hz, hzf⟩ := hzn
  have hgz : ∀ᶠ u in 𝓝 z, g u = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz,
      (hball hz).2.1.continuousAt.eventually_ne hzf] with u hu huf
    exact (mul_eq_zero.mp (hball hu).1).resolve_left huf
  apply hb
  exact Subtype.ext (hge.symm.trans (Germ.coe_eq.mpr (analyticAt_eqZero_of_ball
    (fun _ hu => (hball hu).2.2) hr hz hgz)))

private def constGerm (n : ℕ) (x : Coord n) : ℝ →+* analyticGermSubring x where
  toFun c := germOf (analyticAt_const (x := x) (v := c))
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private theorem constGerm_injective (n : ℕ) (x : Coord n) : Function.Injective (constGerm n x) := by
  intro a b h
  have e : (fun _ : Coord n => a) =ᶠ[𝓝 x] fun _ => b :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  exact e.self_of_nhds

private theorem empty_germ_dim (x : Coord 0) : ringKrullDim (analyticGermSubring x) = 0 := by
  have hs : Function.Surjective (constGerm 0 x) := by
    intro a
    obtain ⟨f, hf, he⟩ := a.property
    refine ⟨f x, Subtype.ext ?_⟩
    exact (Germ.coe_eq.mpr (Eventually.of_forall (fun y =>
      congrArg f (Subsingleton.elim x y)))).trans he
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ ⟨constGerm_injective 0 x, hs⟩)]
  exact ringKrullDim_eq_zero_of_isField (Field.toIsField ℝ)

private theorem pullback_bijective {n m : ℕ} {x : Coord n}
    {f : Coord n → Coord m} {g : Coord m → Coord n}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x))
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    Function.Bijective (analyticPullback hf) := by
  have he : g (f x) = x := hgf x
  constructor
  · intro a b hab
    obtain ⟨u, hu, hU⟩ := a.property
    obtain ⟨v, hv, hV⟩ := b.property
    have hau : a = germOf hu := Subtype.ext hU.symm
    have hbv : b = germOf hv := Subtype.ext hV.symm
    subst a
    subst b
    simp only [pullback_germOf] at hab
    have H : u ∘ f =ᶠ[𝓝 x] v ∘ f := Germ.coe_eq.mp (congrArg Subtype.val hab)
    apply germOf_eq
    have H' := hg.continuousAt.tendsto
    rw [show 𝓝 (g (f x)) = 𝓝 x from congrArg nhds he] at H'
    filter_upwards [H'.eventually H] with y hy
    simpa only [Function.comp_apply, hfg y] using hy
  · intro a
    obtain ⟨u, hu, hU⟩ := a.property
    have hau : a = germOf hu := Subtype.ext hU.symm
    subst a
    have hu' : AnalyticAt ℝ u (g (f x)) := he.symm ▸ hu
    refine ⟨germOf (hu'.comp hg), ?_⟩
    rw [pullback_germOf]
    exact germOf_eq _ _ (Eventually.of_forall fun y => congrArg u (hgf y))

private theorem regularDirection {n : ℕ} {y : Coord (n + 1)} {f : Coord (n + 1) → ℝ}
    (hf : AnalyticAt ℝ f y) (hn : ¬ ∀ᶠ u in 𝓝 y, f u = 0) :
    ∃ E : Coord (n + 1) ≃L[ℝ] Coord (n + 1), ∃ d : ℕ, ∃ h : ℝ → ℝ,
      AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        ∀ᶠ z in 𝓝 0, f (E (Fin.snoc 0 z) + y) = z ^ d * h z := by
  let e : Coord (n + 1) := Pi.single (Fin.last n) 1
  have he : e ≠ 0 := by
    intro h
    have hs := congrFun h (Fin.last n)
    simpa [e] using hs
  by_cases hf0 : f y = 0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
    have hz : ∃ z ∈ Metric.ball y r, f z ≠ 0 := by
      by_contra! h
      have hb : ∀ᶠ u in 𝓝 y, u ∈ Metric.ball y r := Metric.ball_mem_nhds y hr
      exact hn (hb.mono h)
    obtain ⟨z, hz, hfz⟩ := hz
    have hv : z - y ≠ 0 := sub_ne_zero.mpr (fun h => hfz (h.symm ▸ hf0))
    obtain ⟨E, hE⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) he hv
    let L : ℝ →L[ℝ] Coord (n + 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight (z - y)
    let A : ℝ → Coord (n + 1) := fun t => L t + y
    have hA (t : ℝ) : AnalyticAt ℝ A t := (L.analyticAt t).add analyticAt_const
    have hA0 : A 0 = y := by simp [A]
    have hA1 : A 1 = z := by simp [A, L]
    have hslice (t : ℝ) : E (Fin.snoc 0 t) + y = A t := by
      have ht : (Fin.snoc 0 t : Coord (n + 1)) = t • e := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e, Pi.single_apply, Fin.castSucc_ne_last]
      rw [ht, map_smul, hE]
      rfl
    have ha : AnalyticAt ℝ (f ∘ A) 0 :=
      (show AnalyticAt ℝ f (A 0) by rwa [hA0]).comp (hA 0)
    have han : ¬ ∀ᶠ u in 𝓝 0, (f ∘ A) u = 0 := by
      intro hh
      let U := A ⁻¹' Metric.ball y r
      have hU : IsPreconnected U :=
        ((convex_ball y r).affine_preimage (L.toLinearMap.toAffineMap + AffineMap.const ℝ ℝ y)).isPreconnected
      have hz0 : (0 : ℝ) ∈ U := by simpa only [U, Set.mem_preimage, hA0] using Metric.mem_ball_self hr
      have hz1 : (1 : ℝ) ∈ U := by simpa only [U, Set.mem_preimage, hA1] using hz
      have hOn : AnalyticOnNhd ℝ (f ∘ A) U := fun w hw => (hball hw).comp (hA w)
      exact hfz (by simpa only [Function.comp_apply, hA1] using
        hOn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU hz0 hh hz1)
    obtain ⟨d, h, hh, hh0, hEq⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr han
    refine ⟨E, d, h, hh, hh0, ?_⟩
    simpa only [hslice, Function.comp_apply, sub_zero, smul_eq_mul] using hEq
  · refine ⟨ContinuousLinearEquiv.refl ℝ _, 0, fun t => f (t • e + y), ?_, ?_, ?_⟩
    · let L : ℝ →L[ℝ] Coord (n + 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e
      have hL : AnalyticAt ℝ (fun t : ℝ => L t + y) 0 := (L.analyticAt 0).add analyticAt_const
      exact AnalyticAt.comp (f := fun t : ℝ => L t + y)
        (show AnalyticAt ℝ f (L 0 + y) by simpa using hf) hL
    · simpa using hf0
    · apply Eventually.of_forall
      intro t
      have ht : (Fin.snoc 0 t : Coord (n + 1)) = t • e := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e, Pi.single_apply, Fin.castSucc_ne_last]
      simp [ht]

private theorem dimension_drop {n d : ℕ} {T : Type*} [CommRing T]
    (g : analyticGermSubring (0 : Coord (n + 1)) →+* T)
    {f : Coord (n + 1) → ℝ} (hf : AnalyticAt ℝ f 0)
    (hzero : g (germOf hf) = 0)
    (h : ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, f (Fin.snoc 0 z) = z ^ d * h z) :
    ringKrullDim (analyticGermSubring (0 : Coord (n + 1)) ⧸ RingHom.ker g) =
      ringKrullDim (analyticGermSubring (0 : Coord n) ⧸
        RingHom.ker (g.comp (analyticPullback ((initial n).analyticAt 0)))) := by
  let P := analyticPullback ((initial n).analyticAt 0)
  let z := germOf ((finalCoord n).analyticAt 0)
  apply quotientDim_eq_of_span P g (fun i : Fin d => z ^ (i : ℕ))
  intro b
  obtain ⟨u, hu, hU⟩ := b.property
  obtain ⟨q, hq, r, hr, hqeq⟩ := analyticWeierstrassDivision n d f u hf hu h
  refine ⟨fun i => germOf (hr i), ?_⟩
  have hb : b = germOf hf * germOf hq +
      ∑ i : Fin d, P (germOf (hr i)) * z ^ (i : ℕ) := by
    apply Subtype.ext
    rw [← hU]
    have hG := Germ.coe_eq.mpr hqeq
    have hp (i : Fin d) : (P (germOf (hr i))).val =
        (r i ∘ initial n : Coord (n + 1) → ℝ) := by
      rw [pullback_germOf ((initial n).analyticAt 0) (hr i)]
      rfl
    have hsv : (∑ i : Fin d, P (germOf (hr i)) * z ^ (i : ℕ)).val =
        ∑ i : Fin d, ((fun y : Coord (n + 1) => r i (initial n y) * (finalCoord n y) ^ (i : ℕ)) :
          Germ (𝓝 (0 : Coord (n + 1))) ℝ) := by
      change (analyticGermSubring (0 : Coord (n + 1))).subtype
        (∑ i : Fin d, P (germOf (hr i)) * z ^ (i : ℕ)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (P (germOf (hr i))).val * (z.val ^ (i : ℕ)) = _
      rw [hp]
      rfl
    change (u : Germ (𝓝 (0 : Coord (n + 1))) ℝ) =
      (germOf hf).val * (germOf hq).val + (∑ i : Fin d, P (germOf (hr i)) * z ^ (i : ℕ)).val
    rw [hsv, ← Germ.coe_sum]
    change (u : Germ (𝓝 (0 : Coord (n + 1))) ℝ) =
      (f : Germ (𝓝 (0 : Coord (n + 1))) ℝ) * (q : Germ (𝓝 (0 : Coord (n + 1))) ℝ) + _
    rw [← Germ.coe_mul, ← Germ.coe_add]
    convert hG using 2
    funext y
    simp [initial, finalCoord, Function.comp_def, Finset.sum_apply]
  rw [hb, map_add, map_mul, hzero, zero_mul, zero_add, map_sum]





private theorem poly_analytic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Coord n) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (analyticAt_const (x := x) (v := c))
  | add p q hp hq =>
    simp only [MvPolynomial.eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℝ (fun y : Coord n => y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul hi

private theorem map_analytic {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) (x : Coord n) :
    AnalyticAt ℝ (polynomialMap p) x :=
  AnalyticAt.pi fun j => poly_analytic (p j) x

private noncomputable def polyDerivative {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Coord n) :
    Coord n →L[ℝ] ℝ :=
  ∑ i, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) • ContinuousLinearMap.proj i

private theorem polyDerivative_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x v : Coord n) :
    polyDerivative p x v = ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) * v i := by
  simp [polyDerivative, ContinuousLinearMap.sum_apply]

private theorem poly_hasFDerivAt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Coord n) :
    HasFDerivAt (fun y => MvPolynomial.eval y p) (polyDerivative p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [polyDerivative] using hasFDerivAt_const c x
  | add p q hp hq =>
    simp only [MvPolynomial.eval_add]
    have h : polyDerivative (p + q) x = polyDerivative p x + polyDerivative q x := by
      ext v : 1
      simp only [polyDerivative_apply, ContinuousLinearMap.add_apply, map_add, add_mul,
        Finset.sum_add_distrib]
    rw [h]
    exact hp.add hq
  | mul_X p j hp =>
    let J : Coord n →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hx : HasFDerivAt (fun v : Coord n => v j) J x := J.hasFDerivAt
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    have h : polyDerivative (p * MvPolynomial.X j) x =
        MvPolynomial.eval x p • J + x j • polyDerivative p x := by
      ext v : 1
      simp only [polyDerivative_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, add_mul, Finset.sum_add_distrib]
      simp [J, MvPolynomial.pderiv_X, Pi.single_apply, mul_assoc, mul_left_comm, mul_comm,
        Finset.mul_sum, Finset.sum_mul]
    rw [h]
    exact hp.mul hx

private noncomputable def mapDerivative {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Coord n) : Coord n →L[ℝ] Coord m :=
  ContinuousLinearMap.pi (fun j => polyDerivative (p j) x)

private theorem map_hasFDerivAt {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) (x : Coord n) :
    HasFDerivAt (polynomialMap p) (mapDerivative p x) x :=
  hasFDerivAt_pi.2 fun j => poly_hasFDerivAt (p j) x

private theorem rank_eq_finrank_range {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Coord n) :
    (Matrix.of (fun j i => MvPolynomial.eval x (MvPolynomial.pderiv i (p j)))).rank =
      Module.finrank ℝ (LinearMap.range (mapDerivative p x).toLinearMap) := by
  unfold Matrix.rank
  have h : (Matrix.of (fun j i => MvPolynomial.eval x (MvPolynomial.pderiv i (p j)))).mulVecLin =
      (mapDerivative p x).toLinearMap := by
    ext v j
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mapDerivative, polyDerivative_apply]
  rw [h]

private theorem poly_frequently_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ≠ 0) (x : Coord n) :
    ∃ᶠ y in 𝓝 x, MvPolynomial.eval y p ≠ 0 := by
  change ¬ (∀ᶠ y in 𝓝 x, ¬ MvPolynomial.eval y p ≠ 0)
  intro he
  apply hp
  have hz : (fun y : Coord n => MvPolynomial.eval y p) =ᶠ[𝓝 x] fun _ => 0 :=
    he.mono fun _ h => not_not.mp h
  have eq : Set.EqOn (fun y : Coord n => MvPolynomial.eval y p) (fun _ => 0) Set.univ :=
    (show AnalyticOnNhd ℝ (fun y : Coord n => MvPolynomial.eval y p) Set.univ from
      fun y _ => poly_analytic p y).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (Set.mem_univ x) hz
  apply MvPolynomial.funext
  intro y
  simpa only [map_zero] using eq (Set.mem_univ y)

private theorem quotientDim_comp_surjective
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (a : R →+* S) (b : S →+* T) (ha : Function.Surjective a) :
    ringKrullDim (R ⧸ RingHom.ker (b.comp a)) = ringKrullDim (S ⧸ RingHom.ker b) := by
  let φ : (R ⧸ RingHom.ker (b.comp a)) →+* (S ⧸ RingHom.ker b) :=
    Ideal.quotientMap _ a (fun _ h => h)
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).2
    intro u hu
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    change Ideal.Quotient.mk (RingHom.ker b) (a r) = 0 at hu
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show a r ∈ RingHom.ker b from Ideal.Quotient.eq_zero_iff_mem.mp hu)
  have hs : Function.Surjective φ := by
    intro u
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨r, rfl⟩ := ha s
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective φ ⟨hi, hs⟩)

private theorem pullback_injective_of_frequently_surjective {n m : ℕ}
    {p : Coord n → Coord m} {x : Coord n} (hp : ∀ u, AnalyticAt ℝ p u)
    (hs : ∃ᶠ u in 𝓝 x, Function.Surjective (fderiv ℝ p u)) :
    Function.Injective (analyticPullback (hp x)) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨f, hf, hU⟩ := a.property
  have hfa : a = germOf hf := Subtype.ext hU.symm
  subst a
  rw [pullback_germOf] at ha
  have he : ∀ᶠ u in 𝓝 x, f (p u) = 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val ha)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hpn : ∀ᶠ u in 𝓝 x, p u ∈ Metric.ball (p x) r :=
    (hp x).continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨s, hr', hball⟩ := Metric.mem_nhds_iff.mp (he.and hpn)
  have hsurj : ∃ u ∈ Metric.ball x s, Function.Surjective (fderiv ℝ p u) :=
    (hs.and_eventually (Metric.ball_mem_nhds x hr')).exists.imp fun _ h => ⟨h.2, h.1⟩
  obtain ⟨u, hu, hsu⟩ := hsurj
  have hmap := (hp u).hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hsu)
  have hzero : ∀ᶠ v in 𝓝 (p u), f v = 0 := by
    rw [← hmap]
    exact (show ∀ᶠ v in 𝓝 u, v ∈ Metric.ball x s from Metric.isOpen_ball.mem_nhds hu).mono
      fun v hv => (hball hv).1
  apply Subtype.ext
  exact Germ.coe_eq.mpr (analyticAt_eqZero_of_ball (fun _ hv => hb hv) hr (hball hu).2 hzero)

private noncomputable def affineChange {n : ℕ} (y : Coord n)
    (E : Coord n ≃L[ℝ] Coord n) : Coord n → Coord n :=
  fun u => E u + y

private theorem affineChange_analytic {n : ℕ} (y : Coord n)
    (E : Coord n ≃L[ℝ] Coord n) (u : Coord n) : AnalyticAt ℝ (affineChange y E) u :=
  (E.toContinuousLinearMap.analyticAt u).add analyticAt_const

private theorem affineChange_bijective {n : ℕ} (y : Coord n)
    (E : Coord n ≃L[ℝ] Coord n) (u : Coord n) :
    Function.Bijective (analyticPullback (affineChange_analytic y E u)) := by
  let B : Coord n → Coord n := fun v => E.symm (v - y)
  have hB (v : Coord n) : AnalyticAt ℝ B v := by
    have h : AnalyticAt ℝ (fun w : Coord n => w - y) v := analyticAt_id.sub analyticAt_const
    exact (E.symm.toContinuousLinearMap.analyticAt _).comp h
  apply pullback_bijective (affineChange_analytic y E u) (hB _)
  · intro v
    simp [B, affineChange]
  · intro v
    simp [B, affineChange]

private def pullbackAt {n m : ℕ} {x : Coord n} {y : Coord m}
    {f : Coord n → Coord m} (hf : AnalyticAt ℝ f x) (he : f x = y) :
    analyticGermSubring y →+* analyticGermSubring x :=
  he ▸ analyticPullback hf

private theorem pullbackAt_bijective {n m : ℕ} {x : Coord n} {y : Coord m}
    {f : Coord n → Coord m} (hf : AnalyticAt ℝ f x) (he : f x = y)
    (hb : Function.Bijective (analyticPullback hf)) : Function.Bijective (pullbackAt hf he) := by
  subst y
  exact hb

private theorem pullbackAt_germOf {n m : ℕ} {x : Coord n} {y : Coord m}
    {f : Coord n → Coord m} (hf : AnalyticAt ℝ f x) (he : f x = y)
    {g : Coord m → ℝ} (hg : AnalyticAt ℝ g y) :
    ∃ hu : AnalyticAt ℝ (g ∘ f) x, pullbackAt hf he (germOf hg) = germOf hu := by
  subst y
  exact ⟨hg.comp hf, pullback_germOf hf hg⟩

private noncomputable def translateGerms {n : ℕ} (y : Coord n)
    (E : Coord n ≃L[ℝ] Coord n) :
    analyticGermSubring y →+* analyticGermSubring (0 : Coord n) :=
  pullbackAt (affineChange_analytic y E 0) (by simp [affineChange])

private theorem translateGerms_bijective {n : ℕ} (y : Coord n)
    (E : Coord n ≃L[ℝ] Coord n) : Function.Bijective (translateGerms y E) := by
  exact pullbackAt_bijective _ _ (affineChange_bijective y E 0)

private theorem translateGerms_germOf {n : ℕ} (y : Coord n)
    (E : Coord n ≃L[ℝ] Coord n) {f : Coord n → ℝ} (hf : AnalyticAt ℝ f y) :
    ∃ hu : AnalyticAt ℝ (f ∘ affineChange y E) 0,
      translateGerms y E (germOf hf) = germOf hu := by
  exact pullbackAt_germOf _ _ hf

private theorem quotient_principal_dim_le {n : ℕ} {y : Coord (n + 1)}
    {a : analyticGermSubring y} (ha : a ≠ 0) :
    ringKrullDim (analyticGermSubring y ⧸ Ideal.span {a}) ≤
      ringKrullDim (analyticGermSubring (0 : Coord n)) := by
  obtain ⟨f, hf, hfe⟩ := a.property
  have ha' : a = germOf hf := Subtype.ext hfe.symm
  have hn : ¬ ∀ᶠ u in 𝓝 y, f u = 0 := by
    intro h
    apply ha
    exact Subtype.ext (hfe.symm.trans (Germ.coe_eq.mpr h))
  obtain ⟨E, d, h, hh, hh0, hEq⟩ := regularDirection hf hn
  let t := translateGerms y E
  let b := (RingEquiv.ofBijective t (translateGerms_bijective y E)).symm.toRingHom
  let c := Ideal.Quotient.mk (Ideal.span {a})
  obtain ⟨hf', ht⟩ := translateGerms_germOf y E hf
  have hzero : (c.comp b) (germOf hf') = 0 := by
    rw [← ht, ← ha']
    change c ((RingEquiv.ofBijective t (translateGerms_bijective y E)).symm
      ((RingEquiv.ofBijective t (translateGerms_bijective y E)) a)) = 0
    rw [RingEquiv.symm_apply_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hb : Function.Surjective b :=
    (RingEquiv.ofBijective t (translateGerms_bijective y E)).symm.surjective
  have hc : RingHom.ker c = Ideal.span {a} := Ideal.mk_ker
  rw [← hc, ← quotientDim_comp_surjective b c hb, dimension_drop (d := d) (c.comp b) hf' hzero
    ⟨h, hh, hh0, hEq⟩]
  exact ringKrullDim_quotient_le _

private theorem germ_dim_upper_step (n : ℕ) (y : Coord (n + 1))
    (h : ringKrullDim (analyticGermSubring (0 : Coord n)) ≤ (n : WithBot ℕ∞)) :
    ringKrullDim (analyticGermSubring y) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  change Order.krullDim (PrimeSpectrum (analyticGermSubring y)) ≤ _
  rw [Order.krullDim]
  apply sSup_le
  rintro _ ⟨p, rfl⟩
  change (p.length : WithBot ℕ∞) ≤ _
  by_cases hp : p.length = 0
  · rw [hp]
    exact_mod_cast Nat.zero_le (n + 1)
  let i : Fin p.length := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hstep := p.step i
  obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt
    (show (p i.castSucc).asIdeal < (p i.succ).asIdeal from hstep)
  have hne : a ≠ 0 := fun e => ha' (e ▸ (p i.castSucc).asIdeal.zero_mem)
  let I : Ideal (analyticGermSubring y) := Ideal.span {a}
  let q := p.tail hp
  have hq (j : Fin (q.length + 1)) : q j ∈ PrimeSpectrum.zeroLocus (I : Set _) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (show (p i.succ).asIdeal ≤ (q j).asIdeal from ?_) ha
    change p i.succ ≤ p ((Fin.cast _ j).succ)
    apply (Fin.monotone_iff_le_succ.mpr fun k => le_of_lt (p.step k))
    exact Fin.le_iff_val_le_val.mpr (by simp [i])
  let Q : LTSeries (PrimeSpectrum.zeroLocus (I : Set _)) :=
    { length := q.length
      toFun := fun j => ⟨q j, hq j⟩
      step := fun j => q.step j }
  have hd := Order.LTSeries.length_le_krullDim Q
  rw [← ringKrullDim_quotient] at hd
  have hle := hd.trans ((quotient_principal_dim_le hne).trans h)
  have hlen : q.length ≤ n := by exact_mod_cast hle
  have hs := p.tail_length hp
  have : p.length ≤ n + 1 := by change q.length = p.length - 1 at hs; omega
  exact_mod_cast this

private theorem germ_dim_lower_step (n : ℕ)
    (h : (n : WithBot ℕ∞) ≤ ringKrullDim (analyticGermSubring (0 : Coord n))) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (analyticGermSubring (0 : Coord (n + 1))) := by
  let S : Coord n → Coord (n + 1) := fun u => Fin.snoc u 0
  have hS : AnalyticAt ℝ S 0 := by
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [S] using (analyticAt_const (x := (0 : Coord n)) (v := (0 : ℝ)))
    · let D : Coord n →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have H : AnalyticAt ℝ (fun u : Coord n => u j) 0 := D.analyticAt 0
      simpa [S] using H
  have he : S 0 = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [S]
  let f := pullbackAt hS he
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨k, hk, hkA⟩ := a.property
    have hk' : AnalyticAt ℝ k ((initial n) 0) := hk
    have hki := hk'.comp ((initial n).analyticAt 0)
    obtain ⟨_, hkS⟩ := pullbackAt_germOf hS he hki
    refine ⟨germOf hki, ?_⟩
    change pullbackAt hS he _ = a
    rw [hkS]
    apply Subtype.ext
    rw [← hkA, germOf]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun u => congrArg k (by ext j; simp [S, initial])
  let z := germOf ((finalCoord n).analyticAt 0)
  have hzne : z ≠ 0 := by
    intro H
    have hz : ∀ᶠ u in 𝓝 (0 : Coord (n + 1)), finalCoord n u = 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val H)
    have hOn : AnalyticOnNhd ℝ (finalCoord n) Set.univ := fun u _ => (finalCoord n).analyticAt u
    have hEq := hOn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ 0) hz
    have HF := hEq (Set.mem_univ (Fin.snoc 0 (1 : ℝ)))
    simpa [finalCoord] using HF
  have hzker : f z = 0 := by
    change pullbackAt hS he (germOf ((finalCoord n).analyticAt 0)) = 0
    obtain ⟨_, hzS⟩ := pullbackAt_germOf hS he ((finalCoord n).analyticAt 0)
    rw [hzS]
    exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x => by simp [S, finalCoord]))
  letI : NoZeroDivisors (analyticGermSubring (0 : Coord (n + 1))) :=
    ⟨fun {a b} h => germ_mul_eq_zero a b h⟩
  have hznz := mem_nonZeroDivisors_iff_ne_zero.mpr hzne
  have hd := ringKrullDim_succ_le_of_surjective f hsurj hznz hzker
  have hh := add_le_add_left h (1 : WithBot ℕ∞)
  simpa only [Nat.cast_add, Nat.cast_one, WithBot.coe_add] using hh.trans hd

private theorem germ_dim (n : ℕ) (y : Coord n) :
    ringKrullDim (analyticGermSubring y) = (n : WithBot ℕ∞) := by
  induction n with
  | zero => simpa using empty_germ_dim y
  | succ n ih =>
    apply le_antisymm
    · exact germ_dim_upper_step n y (ih 0).le
    · let t := translateGerms y (ContinuousLinearEquiv.refl ℝ _)
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective t (translateGerms_bijective y _))]
      exact germ_dim_lower_step n (ih 0).ge

private noncomputable def jacobian {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Coord n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of (fun j i => MvPolynomial.eval x (MvPolynomial.pderiv i (p j)))

private theorem frequently_rank_ge {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (u x : Coord n) : ∃ᶠ y in 𝓝 x, (jacobian p u).rank ≤ (jacobian p y).rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ (jacobian p u).row
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Coord n := WithLp.linearEquiv 2 ℝ _
  let v (y : Coord n) (j : κ) : EuclideanSpace ℝ (Fin n) := L.symm ((jacobian p y).row (a j))
  let G : Matrix κ κ (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun i j =>
      ∑ k, MvPolynomial.pderiv k (p (a j)) * MvPolynomial.pderiv k (p (a i))
  have hG (y : Coord n) : MvPolynomial.eval y G.det = (Matrix.gram ℝ (v y)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [G, v, L, Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      jacobian, Matrix.row]
  have hu : LinearIndependent ℝ (v u) :=
    hli.map' L.symm.toLinearMap (LinearMap.ker_eq_bot.mpr L.symm.injective)
  have hn : G.det ≠ 0 := by
    intro hz
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hu
      ((hG u).symm.trans (by rw [hz, map_zero]))
  apply (poly_frequently_ne_zero hn x).mono
  intro y hy
  rw [hG] at hy
  have hv := Matrix.det_gram_ne_zero_iff_linearIndependent.mp hy
  have hly : LinearIndependent ℝ ((jacobian p y).row ∘ a) := by
    have := hv.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
    simpa [v, Function.comp_def] using this
  have hr : (jacobian p u).rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row, ← hspan]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  have hry : ((jacobian p y).submatrix a id).rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hly).symm
  rw [hr, ← hry]
  exact Matrix.rank_submatrix_le _ _ _

private theorem generic_rank_eq_max {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Coord n) (u : Coord n) (hu : ∀ y, (jacobian p y).rank ≤ (jacobian p u).rank) :
    genericJacobianRank p x = (jacobian p u).rank := by
  apply le_antisymm
  · exact limsup_le_of_le
      (IsCoboundedUnder.of_frequently_ge (Frequently.of_forall fun _ => Nat.zero_le _))
      (Eventually.of_forall hu)
  · exact le_limsup_of_frequently_le (frequently_rank_ge p u x)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall hu))

private theorem exists_max_rank {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ u : Coord n, ∀ y, (jacobian p y).rank ≤ (jacobian p u).rank := by
  classical
  let s := (Finset.range (m + 1)).filter fun r => ∃ u : Coord n, (jacobian p u).rank = r
  have hs (u : Coord n) : (jacobian p u).rank ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u, rfl⟩
    exact Nat.lt_succ_of_le (by simpa using Matrix.rank_le_card_height (jacobian p u))
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image s id ⟨_, hs 0⟩
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hr).2
  exact ⟨u, fun y => hu.symm ▸ hmax _ (hs y)⟩

private theorem polynomialPullback_injective_of_full_rank {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (x u : Coord n)
    (hu : (jacobian p u).rank = m) : Function.Injective (polynomialPullback p x) := by
  apply pullback_injective_of_frequently_surjective (map_analytic p)
  apply (frequently_rank_ge p u x).mono
  intro y hy
  rw [hu] at hy
  rw [(map_hasFDerivAt p y).fderiv]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← rank_eq_finrank_range, Module.finrank_pi]
  simp only [Fintype.card_fin]
  change (jacobian p y).rank = m
  exact Nat.le_antisymm (by simpa using Matrix.rank_le_card_height (jacobian p y)) hy

private noncomputable def gradient {n : ℕ} (y : Coord n) (q : MvPolynomial (Fin n) ℝ) : Coord n :=
  fun i => MvPolynomial.eval y (MvPolynomial.pderiv i q)

private theorem gradient_add {n : ℕ} (y : Coord n) (p q : MvPolynomial (Fin n) ℝ) :
    gradient y (p + q) = gradient y p + gradient y q := by
  ext i
  simp [gradient]

private theorem gradient_mul {n : ℕ} (y : Coord n) (p q : MvPolynomial (Fin n) ℝ) :
    gradient y (p * q) = MvPolynomial.eval y p • gradient y q +
      MvPolynomial.eval y q • gradient y p := by
  ext i
  simp [gradient, Derivation.leibniz, smul_eq_mul]

private theorem gradient_pow {n : ℕ} (y : Coord n) (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    gradient y (p ^ k) =
      ((k : ℝ) * MvPolynomial.eval y p ^ (k - 1)) • gradient y p := by
  ext i
  simp [gradient, MvPolynomial.pderiv_pow, mul_assoc]

private theorem gradient_adjoin {n : ℕ} (y : Coord n) (s : Set (MvPolynomial (Fin n) ℝ))
    (p : Algebra.adjoin ℝ s) :
    gradient y p.val ∈ Submodule.span ℝ (gradient y '' s) := by
  refine Algebra.adjoin_induction (p := fun q _ =>
    gradient y q ∈ Submodule.span ℝ (gradient y '' s)) ?_ ?_ ?_ ?_ p.property
  · intro q hq
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  · intro r
    have hz : gradient y (MvPolynomial.C r) = 0 := by ext i; simp [gradient]
    change gradient y (MvPolynomial.C r) ∈ _
    rw [hz]
    exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [gradient_add]
    exact Submodule.add_mem _ hp hq
  · intro p q _ _ hp hq
    rw [gradient_mul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hq) (Submodule.smul_mem _ _ hp)

private theorem gradient_relation {n : ℕ} (y : Coord n) (s : Set (MvPolynomial (Fin n) ℝ))
    (x : MvPolynomial (Fin n) ℝ) (P : Polynomial (Algebra.adjoin ℝ s)) :
    gradient y (Polynomial.aeval x P) -
      MvPolynomial.eval y (Polynomial.aeval x P.derivative) • gradient y x ∈
      Submodule.span ℝ (gradient y '' s) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, gradient_add, add_smul]
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ hP hQ
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    change gradient y (a.val * x ^ k) -
      MvPolynomial.eval y (((a * (k : Algebra.adjoin ℝ s)).val) * x ^ (k - 1)) •
        gradient y x ∈ _
    rw [gradient_mul, gradient_pow, smul_smul]
    have he : MvPolynomial.eval y ((a * (k : Algebra.adjoin ℝ s)).val * x ^ (k - 1)) =
        MvPolynomial.eval y a.val * ((k : ℝ) * MvPolynomial.eval y x ^ (k - 1)) := by
      simp [mul_assoc]
    rw [he, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (gradient_adjoin y s a)

private theorem exists_separable_relation {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsAddTorsionFree A]
    (hi : Function.Injective (algebraMap A B)) (x : B) (hx : IsAlgebraic A x) :
    ∃ P : Polynomial A, Polynomial.aeval x P = 0 ∧ Polynomial.aeval x P.derivative ≠ 0 := by
  classical
  let F (k : ℕ) : Prop :=
    ∃ P : Polynomial A, P ≠ 0 ∧ Polynomial.aeval x P = 0 ∧ P.natDegree = k
  obtain ⟨Q, hQ, hQx⟩ := hx
  have hF : ∃ k, F k := ⟨Q.natDegree, Q, hQ, hQx, rfl⟩
  obtain ⟨P, hP, hPx, hd⟩ := Nat.find_spec hF
  refine ⟨P, hPx, fun hD => ?_⟩
  have hD' : P.derivative ≠ 0 := by
    intro hz
    have hC := Polynomial.eq_C_of_derivative_eq_zero hz
    have hzero : algebraMap A B (P.coeff 0) = 0 := by
      have he : Polynomial.aeval x (Polynomial.C (P.coeff 0)) = 0 := hC ▸ hPx
      simpa using he
    exact hP (hC.trans (by rw [hi (hzero.trans (map_zero _).symm), map_zero]))
  have hdeg : P.natDegree ≠ 0 := by
    intro H
    exact hD' (by rw [Polynomial.eq_C_of_natDegree_eq_zero H, Polynomial.derivative_C])
  exact (Nat.not_le_of_lt ((Polynomial.natDegree_derivative_lt hdeg).trans_eq hd))
    (Nat.find_min' hF ⟨P.derivative, hD', hD, rfl⟩)

private theorem extend_poly_basis {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (hp : AlgebraicIndependent ℝ p) :
    ∃ s : Set (MvPolynomial (Fin n) ℝ), Set.range p ⊆ s ∧
      IsTranscendenceBasis ℝ (Subtype.val : s → MvPolynomial (Fin n) ℝ) := by
  classical
  let R := MvPolynomial (Fin n) ℝ
  letI : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.univ : Set R)) R := by
    constructor
    intro a
    let b : Algebra.adjoin ℝ (Set.univ : Set R) :=
      ⟨a, Algebra.subset_adjoin (Set.mem_univ _)⟩
    exact isAlgebraic_algebraMap b
  obtain ⟨s, hps, _, hs⟩ := exists_isTranscendenceBasis_between (R := ℝ)
    (Set.range p) (Set.univ : Set R) (Set.subset_univ _) hp.to_subtype_range
  exact ⟨s, hps, hs⟩

private theorem poly_basis_card {n : ℕ} {s : Set (MvPolynomial (Fin n) ℝ)}
    (hs : IsTranscendenceBasis ℝ (Subtype.val : s → MvPolynomial (Fin n) ℝ)) :
    Nonempty (s ≃ Fin n) := by
  have h : Cardinal.mk s = Cardinal.mk (Fin n) := by
    rw [hs.cardinalMk_eq_trdeg, MvPolynomial.trdeg_of_isDomain]
    simp
  exact Quotient.exact h

private theorem poly_basis_separable {n : ℕ} {s : Set (MvPolynomial (Fin n) ℝ)}
    (hs : IsTranscendenceBasis ℝ (Subtype.val : s → MvPolynomial (Fin n) ℝ)) (i : Fin n) :
    ∃ P : Polynomial (Algebra.adjoin ℝ s),
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) P = 0 ∧
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) P.derivative ≠ 0 := by
  have hs_alg := (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hs).2
  have hR : Set.range (Subtype.val : s → MvPolynomial (Fin n) ℝ) = s := by simp
  rw [hR] at hs_alg
  letI := hs_alg
  exact exists_separable_relation
    (A := Algebra.adjoin ℝ s) (B := MvPolynomial (Fin n) ℝ)
    Subtype.val_injective _ (Algebra.IsAlgebraic.isAlgebraic _)

private theorem exists_full_rank_of_algIndependent {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (hp : AlgebraicIndependent ℝ p) :
    ∃ u : Coord n, (jacobian p u).rank = m := by
  classical
  let R := MvPolynomial (Fin n) ℝ
  obtain ⟨s, hps, hs⟩ := extend_poly_basis p hp
  obtain ⟨es⟩ := poly_basis_card hs
  letI : Fintype s := Fintype.ofEquiv (Fin n) es.symm
  have hcard : Fintype.card s = n := (Fintype.card_congr es).trans (Fintype.card_fin n)
  choose P hP hP' using poly_basis_separable hs
  let H : R := ∏ i, Polynomial.aeval (MvPolynomial.X i : R) (P i).derivative
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP' i
  obtain ⟨u, hu⟩ := (poly_frequently_ne_zero hH (0 : Coord n)).exists
  have hu' (i : Fin n) :
      MvPolynomial.eval u (Polynomial.aeval (MvPolynomial.X i : R) (P i).derivative) ≠ 0 := by
    rw [show MvPolynomial.eval u H = ∏ i,
      MvPolynomial.eval u (Polynomial.aeval (MvPolynomial.X i : R) (P i).derivative) from
        map_prod (MvPolynomial.eval u) _ _] at hu
    exact Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ _)
  -- Differentiating the coordinate relations puts the coordinate gradients in the span.
  have hgradX (i : Fin n) : gradient u (MvPolynomial.X i) ∈
      Submodule.span ℝ (gradient u '' s) := by
    have hh := gradient_relation u s (MvPolynomial.X i) (P i)
    have hg0 : gradient u (0 : R) = 0 := by ext j; simp [gradient]
    rw [hP, hg0, zero_sub] at hh
    have hh' := Submodule.smul_mem _ (MvPolynomial.eval u
      (Polynomial.aeval (MvPolynomial.X i : R) (P i).derivative))⁻¹
      (Submodule.neg_mem _ hh)
    simpa only [neg_neg, smul_smul, inv_mul_cancel₀ (hu' i), one_smul] using hh'
  let v : s → Coord n := fun q => gradient u q.val
  have hv_range : Set.range v = gradient u '' s := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.val, q.property, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hv_range]
    have he : (Pi.basisFun ℝ (Fin n)) i = gradient u (MvPolynomial.X i) := by
      ext j
      simp [gradient, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
    rw [he]
    exact hgradX i
  have hv : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp
      (by simpa [Module.finrank_pi] using hcard)
  let a : Fin m → s := fun i => ⟨p i, hps ⟨i, rfl⟩⟩
  have ha : Function.Injective a := fun _ _ h => hp.injective (congrArg Subtype.val h)
  have hr : LinearIndependent ℝ (jacobian p u).row := hv.comp a ha
  exact ⟨u, hr.rank_matrix.trans (Fintype.card_fin m)⟩

private theorem exists_polynomial_relation {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (hp : ∀ u : Coord n, (jacobian p u).rank ≠ m) :
    ∃ Q : MvPolynomial (Fin m) ℝ, Q ≠ 0 ∧
      ∀ u : Coord n, MvPolynomial.eval (polynomialMap p u) Q = 0 := by
  let a : MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := MvPolynomial.aeval p
  have hni : ¬ Function.Injective a := by
    intro hi
    obtain ⟨u, hu⟩ := exists_full_rank_of_algIndependent p hi
    exact hp u hu
  rw [injective_iff_map_eq_zero a] at hni
  push_neg at hni
  obtain ⟨Q, hq, hn⟩ := hni
  refine ⟨Q, hn, fun u => ?_⟩
  have hcomp (P : MvPolynomial (Fin m) ℝ) : MvPolynomial.eval (polynomialMap p u) P =
      MvPolynomial.eval u (a P) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [a]
    | add A B hA hB => simp [hA, hB]
    | mul_X A i hA =>
      have haX : a (MvPolynomial.X i) = p i := MvPolynomial.aeval_X p i
      simp only [map_mul, hA, haX, MvPolynomial.eval_X, polynomialMap]
  rw [hcomp Q, hq, map_zero]

private theorem pullbackAt_comp {n m k : ℕ} {x : Coord n} {y : Coord m} {z : Coord k}
    {f : Coord n → Coord m} {g : Coord m → Coord k}
    (hf : AnalyticAt ℝ f x) (ef : f x = y) (hg : AnalyticAt ℝ g y) (eg : g y = z) :
    ∃ h : AnalyticAt ℝ (g ∘ f) x, ∃ e : (g ∘ f) x = z,
      (pullbackAt hf ef).comp (pullbackAt hg eg) = pullbackAt h e := by
  subst y
  subst z
  exact ⟨hg.comp hf, rfl, pullback_comp hf hg⟩

private theorem quotientDim_pullbackAt {n m : ℕ} {x : Coord n} {y : Coord m}
    {f : Coord n → Coord m} (hf : AnalyticAt ℝ f x) (ef : f x = y) :
    ringKrullDim (analyticGermSubring y ⧸ RingHom.ker (pullbackAt hf ef)) =
      ringKrullDim (analyticGermSubring (f x) ⧸ RingHom.ker (analyticPullback hf)) := by
  subst y
  rfl

private theorem quotientDim_pullback_congr {n m : ℕ} {x : Coord n}
    {f g : Coord n → Coord m} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (h : f = g) :
    ringKrullDim (analyticGermSubring (f x) ⧸ RingHom.ker (analyticPullback hf)) =
      ringKrullDim (analyticGermSubring (g x) ⧸ RingHom.ker (analyticPullback hg)) := by
  subst g
  rfl

private noncomputable def affineProjectionPoly {n m k : ℕ}
    (L : Coord m →L[ℝ] Coord k) (y : Coord m) (p : Fin m → MvPolynomial (Fin n) ℝ) :
    Fin k → MvPolynomial (Fin n) ℝ :=
  fun j => (∑ i, MvPolynomial.C (L (Pi.single i 1) j) * p i) - MvPolynomial.C (L y j)

private theorem affineProjectionPoly_eval {n m k : ℕ}
    (L : Coord m →L[ℝ] Coord k) (y : Coord m) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (u : Coord n) : polynomialMap (affineProjectionPoly L y p) u = L (polynomialMap p u - y) := by
  classical
  have hsum (v : Coord m) : (∑ i : Fin m, v i • Pi.single i (1 : ℝ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have he := congrArg L (hsum (polynomialMap p u))
  rw [map_sum] at he
  ext j
  simp only [polynomialMap, affineProjectionPoly, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
    Pi.sub_apply]
  congr 1
  have hj := congrFun he j
  simpa [Finset.sum_apply, mul_comm, polynomialMap] using hj

private theorem affineProjectionPoly_derivative {n m k : ℕ}
    (L : Coord m →L[ℝ] Coord k) (y : Coord m) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (u : Coord n) : mapDerivative (affineProjectionPoly L y p) u = L.comp (mapDerivative p u) := by
  have h := L.hasFDerivAt.comp u ((map_hasFDerivAt p u).sub_const y)
  rw [← (map_hasFDerivAt (affineProjectionPoly L y p) u).fderiv]
  have he : (fun v => L (polynomialMap p v - y)) = polynomialMap (affineProjectionPoly L y p) :=
    funext fun v => (affineProjectionPoly_eval L y p v).symm
  exact he ▸ h.fderiv

private def mapOnSubmodule {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (L : V →ₗ[ℝ] W) (S : Submodule ℝ V) :
    S →ₗ[ℝ] S.map L :=
  (L.comp S.subtype).codRestrict (S.map L) fun a => ⟨a, a.property, rfl⟩

private theorem mapOnSubmodule_surjective {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (L : V →ₗ[ℝ] W) (S : Submodule ℝ V) :
    Function.Surjective (mapOnSubmodule L S) := by
  intro b
  obtain ⟨a, ha, e⟩ := Submodule.mem_map.mp b.property
  exact ⟨⟨a, ha⟩, Subtype.ext e⟩

private theorem projection_rank_le {n m k : ℕ}
    (L : Coord m →L[ℝ] Coord k) (y : Coord m) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (u : Coord n) :
    (jacobian (affineProjectionPoly L y p) u).rank ≤ (jacobian p u).rank := by
  simp only [jacobian, rank_eq_finrank_range]
  rw [affineProjectionPoly_derivative L y p u]
  change Module.finrank ℝ (LinearMap.range (L.toLinearMap.comp (mapDerivative p u).toLinearMap)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

private theorem projection_rank_eq {n m k : ℕ}
    (L : Coord m →L[ℝ] Coord k) (y : Coord m) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (u : Coord n)
    (h : ∀ v ∈ LinearMap.range (mapDerivative p u).toLinearMap, L v = 0 → v = 0) :
    (jacobian (affineProjectionPoly L y p) u).rank = (jacobian p u).rank := by
  simp only [jacobian, rank_eq_finrank_range]
  rw [affineProjectionPoly_derivative L y p u]
  change Module.finrank ℝ (LinearMap.range (L.toLinearMap.comp (mapDerivative p u).toLinearMap)) = _
  rw [LinearMap.range_comp]
  let S := LinearMap.range (mapDerivative p u).toLinearMap
  let F := mapOnSubmodule L.toLinearMap S
  have hi : Function.Injective F := by
    intro a b hab
    have he : L a = L b := congrArg Subtype.val hab
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact h (a - b) (Submodule.sub_mem _ a.property b.property) (by simp [he])
  exact (LinearEquiv.ofBijective F ⟨hi, mapOnSubmodule_surjective _ _⟩).finrank_eq.symm

private theorem regular_slice_of_nonzero_at_one {m : ℕ} {y : Coord (m + 1)}
    (E : Coord (m + 1) ≃L[ℝ] Coord (m + 1)) {f : Coord (m + 1) → ℝ}
    (hf : ∀ u, AnalyticAt ℝ f u)
    (hn : f (E (Fin.snoc 0 (1 : ℝ)) + y) ≠ 0) :
    ∃ d : ℕ, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, (f ∘ affineChange y E) (Fin.snoc 0 z) = z ^ d * h z := by
  let L : ℝ →L[ℝ] Coord (m + 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (E (Fin.snoc 0 (1 : ℝ)))
  have hslice (z : ℝ) : affineChange y E (Fin.snoc 0 z) = L z + y := by
    have hz : (Fin.snoc 0 z : Coord (m + 1)) = z • Fin.snoc 0 (1 : ℝ) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    simp [affineChange, hz, L]
  let F : ℝ → ℝ := fun t => f (L t + y)
  have hF (t : ℝ) : AnalyticAt ℝ F t :=
    AnalyticAt.comp (f := fun z : ℝ => L z + y) (hf _) ((L.analyticAt t).add analyticAt_const)
  have hF1 : F 1 ≠ 0 := by simpa [F, L] using hn
  have hFn : ¬ ∀ᶠ t in 𝓝 0, F t = 0 := by
    intro he
    have hOn : AnalyticOnNhd ℝ F Set.univ := fun t _ => hF t
    exact hF1 (hOn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ 0) he (Set.mem_univ 1))
  obtain ⟨d, h, hh, hh0, he⟩ := (hF 0).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hFn
  refine ⟨d, h, hh, hh0, ?_⟩
  simpa only [Function.comp_apply, hslice, F, sub_zero, smul_eq_mul] using he

private theorem complement_direction {m : ℕ} (Q : MvPolynomial (Fin (m + 1)) ℝ)
    (hQ : Q ≠ 0) (y : Coord (m + 1)) (R : Submodule ℝ (Coord (m + 1))) (hR : R ≠ ⊤) :
    ∃ z : Coord (m + 1), z - y ∉ R ∧ MvPolynomial.eval z Q ≠ 0 := by
  have hw : ∃ w : Coord (m + 1), w ∉ R := by
    by_contra! hw
    exact hR (eq_top_iff.mpr fun w _ => hw w)
  obtain ⟨w, hw⟩ := hw
  have H : IsOpen {z : Coord (m + 1) | z - y ∉ R} :=
    (Submodule.closed_of_finiteDimensional R).isOpen_compl.preimage
      (continuous_id.sub continuous_const)
  have hy : y + w ∈ {z : Coord (m + 1) | z - y ∉ R} := by
    simpa [add_comm y] using hw
  obtain ⟨z, hz, hq⟩ := ((poly_frequently_ne_zero hQ (y + w)).and_eventually
    (H.mem_nhds hy)).exists
  exact ⟨z, hq, hz⟩

private theorem dimension_full_rank {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (x u : Coord n)
    (hu : (jacobian p u).rank = m) :
    (genericJacobianRank p x : WithBot ℕ∞) =
      ringKrullDim (analyticGermSubring (polynomialMap p x) ⧸
        RingHom.ker (polynomialPullback p x)) := by
  have hmax (v : Coord n) : (jacobian p v).rank ≤ (jacobian p u).rank :=
    hu.symm ▸ (by simpa using Matrix.rank_le_card_height (jacobian p v))
  rw [generic_rank_eq_max p x u hmax, hu]
  have hker := (RingHom.injective_iff_ker_eq_bot _).mp
    (polynomialPullback_injective_of_full_rank p x u hu)
  rw [hker, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), germ_dim]

private theorem rank_dimension_step {n m : ℕ}
    (p : Fin (m + 1) → MvPolynomial (Fin n) ℝ) (x : Coord n)
    (hn : ∀ u : Coord n, (jacobian p u).rank ≠ m + 1) :
    ∃ q : Fin m → MvPolynomial (Fin n) ℝ,
      genericJacobianRank q x = genericJacobianRank p x ∧
      ringKrullDim (analyticGermSubring (polynomialMap q x) ⧸ RingHom.ker (polynomialPullback q x)) =
      ringKrullDim (analyticGermSubring (polynomialMap p x) ⧸ RingHom.ker (polynomialPullback p x)) := by
  obtain ⟨u, hu⟩ := exists_max_rank p
  obtain ⟨Q, hQ, hQp⟩ := exists_polynomial_relation p hn
  let y := polynomialMap p x
  let R := LinearMap.range (mapDerivative p u).toLinearMap
  have hR : R ≠ ⊤ := by
    intro he
    apply hn u
    change (Matrix.of _).rank = _
    rw [rank_eq_finrank_range]
    change Module.finrank ℝ R = _
    rw [he, finrank_top]
    simp [Module.finrank_pi]
  obtain ⟨z, hzR, hzQ⟩ := complement_direction Q hQ y R hR
  let e : Coord (m + 1) := Fin.snoc 0 1
  have he : e ≠ 0 := by
    intro H
    simpa [e] using congrFun H (Fin.last m)
  have hz : z - y ≠ 0 := fun H => hzR (H.symm ▸ R.zero_mem)
  obtain ⟨E, hE⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) he hz
  let L := (initial m).comp E.symm.toContinuousLinearMap
  let q := affineProjectionPoly L y p
  refine ⟨q, ?_, ?_⟩
  · have hinj (v : Coord (m + 1)) (hv : v ∈ R) (hLv : L v = 0) : v = 0 := by
      let a := E.symm v (Fin.last m)
      have Hv : E.symm v = a • e := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [a, e]
        · have hj := congrFun hLv j
          simpa [L, initial, e] using hj
      have hv' : v = a • (z - y) := by
        have H := congrArg E Hv
        simpa only [ContinuousLinearEquiv.apply_symm_apply, map_smul, hE] using H
      have ha : a = 0 := by
        by_contra ha
        apply hzR
        have H := R.smul_mem a⁻¹ hv
        rwa [hv', smul_smul, inv_mul_cancel₀ ha, one_smul] at H
      simp [hv', ha]
    have hru : (jacobian q u).rank = (jacobian p u).rank := projection_rank_eq L y p u hinj
    have hqu (v : Coord n) : (jacobian q v).rank ≤ (jacobian q u).rank := by
      rw [hru]
      exact (projection_rank_le L y p v).trans (hu v)
    rw [generic_rank_eq_max q x u hqu, generic_rank_eq_max p x u hu, hru]
  · let B : Coord (m + 1) → Coord (m + 1) := fun v => E.symm (v - y)
    have hB (v : Coord (m + 1)) : AnalyticAt ℝ B v := by
      have h : AnalyticAt ℝ (fun w : Coord (m + 1) => w - y) v := analyticAt_id.sub analyticAt_const
      exact (E.symm.toContinuousLinearMap.analyticAt _).comp h
    have hB0 : B y = 0 := by simp [B]
    have hA0 : affineChange y E 0 = y := by simp [affineChange]
    have hBA : Function.LeftInverse B (affineChange y E) := by
      intro v
      simp [B, affineChange]
    have hAB : Function.RightInverse B (affineChange y E) := by
      intro v
      simp [B, affineChange]
    let t := pullbackAt (hB y) hB0
    have ht : Function.Bijective t := by
      apply pullbackAt_bijective
      exact pullback_bijective (hB y)
        (affineChange_analytic y E (B y)) hAB hBA
    let g := (polynomialPullback p x).comp t
    let f : Coord (m + 1) → ℝ := fun v => MvPolynomial.eval v Q
    have hf : AnalyticAt ℝ (f ∘ affineChange y E) 0 :=
      (poly_analytic Q _).comp (affineChange_analytic y E 0)
    have hzero : g (germOf hf) = 0 := by
      obtain ⟨_, htg⟩ := pullbackAt_germOf (hB y) hB0 hf
      change polynomialPullback p x (t (germOf hf)) = 0
      change polynomialPullback p x (pullbackAt (hB y) hB0 (germOf hf)) = 0
      rw [htg]
      change analyticPullback (map_analytic p x) _ = 0
      rw [pullback_germOf]
      apply Subtype.ext
      exact Germ.coe_eq.mpr (Eventually.of_forall fun v => by
        change f (affineChange y E (B (polynomialMap p v))) = 0
        rw [hAB (polynomialMap p v)]
        exact hQp v)
    have hreg : f (E (Fin.snoc 0 (1 : ℝ)) + y) ≠ 0 := by
      change f (E e + y) ≠ 0
      rwa [hE, sub_add_cancel]
    obtain ⟨d, h, hh, hh0, hEq⟩ := regular_slice_of_nonzero_at_one E (poly_analytic Q) hreg
    have hd := dimension_drop (d := d) g hf hzero ⟨h, hh, hh0, hEq⟩
    have hg := quotientDim_comp_surjective t (polynomialPullback p x) ht.2
    rw [show (polynomialPullback p x).comp t = g from rfl] at hg
    rw [← hg, hd]
    let A := initial m
    obtain ⟨hBA', eBA', h₁⟩ := pullbackAt_comp (hB y) hB0 (A.analyticAt 0)
      (show A 0 = 0 from rfl)
    obtain ⟨hcomp, ecomp, h₂⟩ := pullbackAt_comp (map_analytic p x) rfl hBA' eBA'
    have heq : (A ∘ B) ∘ polynomialMap p = polynomialMap q := by
      funext v
      exact (affineProjectionPoly_eval L y p v).symm
    have hfcomp : g.comp (analyticPullback (A.analyticAt 0)) = pullbackAt hcomp ecomp := by
      change ((analyticPullback (map_analytic p x)).comp (pullbackAt (hB y) hB0)).comp
        (pullbackAt (A.analyticAt 0) (show A 0 = 0 from rfl)) = _
      rw [RingHom.comp_assoc, h₁]
      exact h₂
    rw [hfcomp]
    exact ((quotientDim_pullbackAt hcomp ecomp).trans
      (quotientDim_pullback_congr hcomp (map_analytic q x) heq)).symm

private theorem polynomial_rank_dimension :
    ∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ) (x : Coord n),
      (genericJacobianRank p x : WithBot ℕ∞) =
        ringKrullDim (analyticGermSubring (polynomialMap p x) ⧸
          RingHom.ker (polynomialPullback p x)) := by
  intro n m
  induction m with
  | zero =>
    intro p x
    exact dimension_full_rank p x x
      (Nat.eq_zero_of_le_zero (by simpa using Matrix.rank_le_card_height (jacobian p x)))
  | succ m ih =>
    intro p x
    by_cases h : ∃ u : Coord n, (jacobian p u).rank = m + 1
    · obtain ⟨u, hu⟩ := h
      exact dimension_full_rank p x u hu
    · push_neg at h
      obtain ⟨q, hqr, hqd⟩ := rank_dimension_step p x h
      rw [← hqr, ← hqd]
      exact ih q x

end OMA.S_mo_246900

theorem OMA.solution : type_of% @OMA.S_mo_246900.main := by
  exact OMA.S_mo_246900.polynomial_rank_dimension
