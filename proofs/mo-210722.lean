import OMAStatements.S_mo_210722

open OMA.S_mo_210722
open MeasureTheory Set Filter Topology

namespace OMA.P_mo_210722

noncomputable abbrev toInf (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  EuclideanSpace.equiv (Fin d) ℝ

def cube {d : ℕ} (c : Fin d → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (toInf d) ⁻¹' Metric.closedBall c r

lemma volume_closedBall_pi {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [closedBall_pi c hr]
  simp_rw [Real.closedBall_eq_Icc]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (univ.pi fun b => Icc (c b - r) (c b + r)) = _
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]
  have hsub : ∀ b : Fin d, c b + r - (c b - r) = 2 * r := fun b => by ring
  simp_rw [hsub]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]

lemma isConvexPolytope_empty {d : ℕ} :
    IsConvexPolytope (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨∅, ?_⟩
  simp

lemma isConvexPolytope_cube {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsConvexPolytope (cube c r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · refine ⟨{(toInf d).symm c}, ?_⟩
    simp only [Finset.coe_singleton, convexHull_singleton, cube, Metric.closedBall_zero]
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact (toInf d).apply_eq_iff_eq_symm_apply
  · let corner : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun σ =>
      (toInf d).symm (fun j => if σ j then c j + r else c j - r)
    refine ⟨Finset.univ.image corner, ?_⟩
    apply Subset.antisymm
    · intro y hy
      have hy' : ∀ j : Fin d, c j - r ≤ (toInf d y) j ∧ (toInf d y) j ≤ c j + r := by
        intro j
        have hmem : toInf d y ∈ Metric.closedBall c r := hy
        rw [closedBall_pi c hr_pos.le] at hmem
        have hj := hmem j (mem_univ j)
        dsimp only at hj
        rwa [Real.closedBall_eq_Icc] at hj
      let t : Fin d → ℝ := fun j => ((toInf d y) j - (c j - r)) / (2 * r)
      have ht0 : ∀ j, 0 ≤ t j := fun j => div_nonneg (by linarith [(hy' j).1]) (by linarith)
      have ht1 : ∀ j, t j ≤ 1 := fun j =>
        (div_le_one (by linarith)).2 (by linarith [(hy' j).2])
      let w : (Fin d → Bool) → ℝ := fun σ => ∏ j : Fin d, if σ j then t j else 1 - t j
      have hw_nonneg : ∀ σ ∈ (Finset.univ : Finset (Fin d → Bool)), 0 ≤ w σ := fun σ _ =>
        Finset.prod_nonneg fun j _ => by split_ifs <;> linarith [ht0 j, ht1 j]
      have hw_sum : ∑ σ : Fin d → Bool, w σ = 1 := by
        have h := Fintype.prod_sum (fun (j : Fin d) (b : Bool) => if b then t j else 1 - t j)
        have hsum : ∀ j : Fin d, (∑ b : Bool, if b then t j else 1 - t j) = 1 := by
          intro j; simp
        simp only [hsum, Finset.prod_const_one] at h
        exact h.symm
      have hy_eq : Finset.univ.centerMass w corner = y := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        apply (toInf d).injective
        ext k
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hcorner : ∀ σ : Fin d → Bool,
            toInf d (corner σ) k = if σ k then c k + r else c k - r := by
          intro σ; simp [corner]
        simp_rw [hcorner]
        have hfactor :
            ∑ σ : Fin d → Bool, w σ * (if σ k then c k + r else c k - r) =
            ∑ σ : Fin d → Bool, ∏ j : Fin d,
              (if σ j then t j else 1 - t j) *
                (if j = k then (if σ j then c k + r else c k - r) else 1) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp [w]
        rw [hfactor]
        have hprod := Fintype.prod_sum (fun (j : Fin d) (b : Bool) =>
          (if b then t j else 1 - t j) *
            (if j = k then (if b then c k + r else c k - r) else 1))
        rw [← hprod]
        have hterm : ∀ j : Fin d,
            (∑ b : Bool, (if b then t j else 1 - t j) *
              (if j = k then (if b then c k + r else c k - r) else 1)) =
            if j = k then (toInf d y) k else 1 := by
          intro j
          by_cases hjk : j = k
          · subst hjk
            simp only [ite_true, Fintype.sum_bool]
            dsimp [t]
            field_simp [hr_pos.ne']
            ring
          · simp [hjk]
        simp_rw [hterm]
        rw [Finset.prod_ite_eq']
        simp
      rw [← hy_eq, Finset.coe_image, Finset.coe_univ, image_univ]
      exact Finset.centerMass_mem_convexHull Finset.univ hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
        (fun σ _ => mem_range_self σ)
    · refine convexHull_min ?_ ?_
      · intro y hy
        simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hy
        rcases hy with ⟨σ, rfl⟩
        change toInf d (corner σ) ∈ Metric.closedBall c r
        rw [closedBall_pi c hr_pos.le]
        intro j _
        dsimp only
        rw [Real.closedBall_eq_Icc]
        simp only [corner, ContinuousLinearEquiv.apply_symm_apply, mem_Icc]
        split_ifs <;> constructor <;> linarith
      · exact (convex_closedBall c r).linear_preimage (toInf d).toLinearMap

lemma surface_empty {d : ℕ} :
    surface (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [surface]

lemma surface_cube_le {n : ℕ} (c : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    surface (cube c r) ≤
      ENNReal.ofReal ((2 * (n + 1 : ℝ)) * (Real.sqrt (n + 1)) ^ n * (2 * r) ^ n) := by
  let φ : Fin (n + 1) → Bool → (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k b v => (toInf (n + 1)).symm
      (k.insertNth (if b then c k + r else c k - r) (fun j => c (k.succAbove j) + v j))
  have hfront : frontier (cube c r) ⊆
      ⋃ k : Fin (n + 1), ⋃ b : Bool, φ k b '' Metric.closedBall (0 : Fin n → ℝ) r := by
    intro y hy
    have hclosed : IsClosed (cube c r) :=
      Metric.isClosed_closedBall.preimage (toInf (n + 1)).continuous
    have hy_in : y ∈ cube c r := by
      rw [frontier_eq_closure_inter_closure, hclosed.closure_eq] at hy
      exact hy.1
    have hy_not_open : y ∉ (toInf (n + 1)) ⁻¹' Metric.ball c r := by
      intro hy_ball
      have hopen : IsOpen ((toInf (n + 1)) ⁻¹' Metric.ball c r) :=
        Metric.isOpen_ball.preimage (toInf (n + 1)).continuous
      have hsub : (toInf (n + 1)) ⁻¹' Metric.ball c r ⊆ cube c r :=
        preimage_mono Metric.ball_subset_closedBall
      have hy_int : y ∈ interior (cube c r) :=
        interior_maximal hsub hopen hy_ball
      exact hy.2 hy_int
    have hy_coords : ∀ j : Fin (n + 1), |(toInf (n + 1) y) j - c j| ≤ r := by
      intro j
      have hmem : toInf (n + 1) y ∈ Metric.closedBall c r := hy_in
      rw [closedBall_pi c hr] at hmem
      have hj := hmem j (mem_univ j)
      dsimp only at hj
      rw [Real.closedBall_eq_Icc] at hj
      rw [abs_le]
      constructor <;> linarith [hj.1, hj.2]
    have hex : ∃ k : Fin (n + 1), |(toInf (n + 1) y) k - c k| = r := by
      by_contra hall
      push Not at hall
      apply hy_not_open
      change toInf (n + 1) y ∈ Metric.ball c r
      have hr_pos : 0 < r := by
        have h0 := hall 0
        have hle := hy_coords 0
        have hnonneg : 0 ≤ |(toInf (n + 1) y) 0 - c 0| := abs_nonneg _
        linarith [lt_of_le_of_ne hle h0]
      rw [ball_pi c hr_pos]
      intro j _
      dsimp only
      rw [Real.ball_eq_Ioo]
      have hj := lt_of_le_of_ne (hy_coords j) (hall j)
      rw [abs_lt] at hj
      constructor <;> linarith [hj.1, hj.2]
    rcases hex with ⟨k, hk⟩
    rw [mem_iUnion]
    refine ⟨k, ?_⟩
    rw [mem_iUnion]
    rcases eq_or_eq_neg_of_abs_eq hk with hpos | hneg
    · refine ⟨true, fun j => (toInf (n + 1) y) (k.succAbove j) - c (k.succAbove j), ?_, ?_⟩
      · rw [closedBall_pi 0 hr]
        intro j _
        dsimp only
        rw [Real.closedBall_eq_Icc]
        have hj := hy_coords (k.succAbove j)
        rw [abs_le] at hj
        simp only [Pi.zero_apply, zero_sub, zero_add, mem_Icc]
        exact hj
      · apply (toInf (n + 1)).injective
        simp only [φ, ContinuousLinearEquiv.apply_symm_apply, ite_true]
        ext j
        by_cases hjk : j = k
        · subst hjk; simp only [Fin.insertNth_apply_same]; linarith
        · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
          simp only [Fin.insertNth_apply_succAbove]; ring
    · refine ⟨false, fun j => (toInf (n + 1) y) (k.succAbove j) - c (k.succAbove j), ?_, ?_⟩
      · rw [closedBall_pi 0 hr]
        intro j _
        dsimp only
        rw [Real.closedBall_eq_Icc]
        have hj := hy_coords (k.succAbove j)
        rw [abs_le] at hj
        simp only [Pi.zero_apply, zero_sub, zero_add, mem_Icc]
        exact hj
      · apply (toInf (n + 1)).injective
        simp only [φ, ContinuousLinearEquiv.apply_symm_apply, Bool.false_eq_true, ite_false]
        ext j
        by_cases hjk : j = k
        · subst hjk; simp only [Fin.insertNth_apply_same]; linarith
        · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
          simp only [Fin.insertNth_apply_succAbove]; ring
  have hlip : ∀ k b, LipschitzWith (Real.sqrt (n + 1)).toNNReal (φ k b) := by
    intro k b
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ j : Fin (n + 1), ‖(φ k b u - φ k b v).ofLp j‖ ^ 2 ≤
        (n + 1 : ℝ) * (dist u v) ^ 2 := by
      have hcoord : ∀ j : Fin (n + 1),
          ‖(φ k b u - φ k b v).ofLp j‖ ^ 2 ≤ (dist u v) ^ 2 := by
        intro j
        have hsub : (φ k b u - φ k b v).ofLp j =
            k.insertNth (α := fun _ => ℝ) (if b then c k + r else c k - r) (fun i => c (k.succAbove i) + u i) j -
            k.insertNth (α := fun _ => ℝ) (if b then c k + r else c k - r) (fun i => c (k.succAbove i) + v i) j := by
          simp [φ]
        rw [hsub]
        by_cases hjk : j = k
        · subst hjk
          simp only [Fin.insertNth_apply_same, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          positivity
        · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
          simp only [Fin.insertNth_apply_succAbove]
          have hdiff : c (k.succAbove i) + u i - (c (k.succAbove i) + v i) = u i - v i := by ring
          rw [hdiff, ← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist u v i) 2
      calc ∑ j : Fin (n + 1), ‖(φ k b u - φ k b v).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin (n + 1), (dist u v) ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
        _ = (n + 1 : ℝ) * (dist u v) ^ 2 := by simp
    calc √(∑ j : Fin (n + 1), ‖(φ k b u - φ k b v).ofLp j‖ ^ 2)
        ≤ √((n + 1 : ℝ) * (dist u v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (n + 1) * dist u v := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  unfold surface
  rw [hcast]
  calc Measure.hausdorffMeasure (n : ℝ) (frontier (cube c r))
      ≤ Measure.hausdorffMeasure (n : ℝ)
          (⋃ k : Fin (n + 1), ⋃ b : Bool, φ k b '' Metric.closedBall (0 : Fin n → ℝ) r) :=
        measure_mono hfront
    _ ≤ ∑ k : Fin (n + 1), ∑ b : Bool,
          Measure.hausdorffMeasure (n : ℝ) (φ k b '' Metric.closedBall (0 : Fin n → ℝ) r) := by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun k _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin (n + 1), ∑ _b : Bool,
          ((Real.sqrt (n + 1)).toNNReal : ENNReal) ^ (n : ℝ) *
            Measure.hausdorffMeasure (n : ℝ) (Metric.closedBall (0 : Fin n → ℝ) r) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => ?_
        exact (hlip k b).hausdorffMeasure_image_le (Nat.cast_nonneg n) _
    _ = ENNReal.ofReal ((2 * (n + 1 : ℝ)) * (Real.sqrt (n + 1)) ^ n * (2 * r) ^ n) := by
        have hvol : Measure.hausdorffMeasure (n : ℝ) (Metric.closedBall (0 : Fin n → ℝ) r) =
            ENNReal.ofReal ((2 * r) ^ n) := by
          have hpi : (Measure.hausdorffMeasure (Fintype.card (Fin n) : ℝ) :
              Measure (Fin n → ℝ)) = volume := MeasureTheory.hausdorffMeasure_pi_real
          simp only [Fintype.card_fin] at hpi
          rw [hpi, volume_closedBall_pi 0 hr]
        rw [hvol, ENNReal.rpow_natCast]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hn1 : ((n : ENNReal) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        have h2 : ((2 : ℕ) : ENNReal) = ENNReal.ofReal (2 : ℝ) := by simp
        have hsq_eq : ((Real.sqrt (n + 1)).toNNReal : ENNReal) = ENNReal.ofReal (Real.sqrt (n + 1)) := rfl
        rw [hsq_eq, hn1, h2,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

lemma lipschitz_removeNth_toInf {n : ℕ} (k : Fin (n + 1)) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) => k.removeNth (toInf (n + 1) x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  change dist ((toInf (n + 1) x) (k.succAbove j)) ((toInf (n + 1) y) (k.succAbove j)) ≤ dist x y
  rw [Real.dist_eq, dist_eq_norm]
  have h := PiLp.norm_apply_le (x - y) (k.succAbove j)
  simpa [Real.norm_eq_abs] using h

lemma measurePreserving_swapPrefix {n : ℕ} (k : Fin (n + 1)) :
    MeasurePreserving
      (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        ((fun j : Fin (n + 1) => if (j : ℕ) < (k : ℕ) then p.2 j else p.1 j),
         (fun j : Fin (n + 1) => if (j : ℕ) < (k : ℕ) then p.1 j else p.2 j)))
      (volume.prod volume) (volume.prod volume) := by
  let e1 : (Fin (n + 1) ⊕ Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let σ : (Fin (n + 1) ⊕ Fin (n + 1)) ≃ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    { toFun := fun s => match s with
        | Sum.inl j => if (j : ℕ) < (k : ℕ) then Sum.inr j else Sum.inl j
        | Sum.inr j => if (j : ℕ) < (k : ℕ) then Sum.inl j else Sum.inr j
      invFun := fun s => match s with
        | Sum.inl j => if (j : ℕ) < (k : ℕ) then Sum.inr j else Sum.inl j
        | Sum.inr j => if (j : ℕ) < (k : ℕ) then Sum.inl j else Sum.inr j
      left_inv := fun s => by cases s <;> dsimp <;> split_ifs <;> simp [*]
      right_inv := fun s => by cases s <;> dsimp <;> split_ifs <;> simp [*] }
  let e2 : (Fin (n + 1) ⊕ Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) ⊕ Fin (n + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have h1 : MeasurePreserving e1 volume (volume.prod volume) :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  have h2 : MeasurePreserving e2 volume volume :=
    measurePreserving_piCongrLeft (fun _ => volume) σ
  have h3 : MeasurePreserving e1.symm (volume.prod volume) volume :=
    h1.symm
  have hcomp := h1.comp (h2.comp h3)
  have heq : (e1 ∘ e2 ∘ e1.symm : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → _) =
      fun p => ((fun j : Fin (n + 1) => if (j : ℕ) < (k : ℕ) then p.2 j else p.1 j),
        (fun j : Fin (n + 1) => if (j : ℕ) < (k : ℕ) then p.1 j else p.2 j)) := by
    funext ⟨x, y⟩
    ext j
    · change (Equiv.sumPiEquivProdPi (fun _ => ℝ)
        (Equiv.piCongrLeft (fun _ => ℝ) σ
          ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm (x, y)))).1 j = _
      simp only [Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft',
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      dsimp [σ]
      split_ifs <;> simp
    · change (Equiv.sumPiEquivProdPi (fun _ => ℝ)
        (Equiv.piCongrLeft (fun _ => ℝ) σ
          ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm (x, y)))).2 j = _
      simp only [Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft',
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      dsimp [σ]
      split_ifs <;> simp
  rwa [heq] at hcomp

lemma rel_isoperimetric_cube {n : ℕ} (V : Set (Fin (n + 1) → ℝ)) (hV : IsOpen V)
    (c : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 < r)
    (hvol : volume (V ∩ Metric.closedBall c r) = (1 / 2 : ENNReal) * volume (Metric.closedBall c r)) :
    ENNReal.ofReal ((1 / 4 : ℝ) * (2 * r) ^ n) ≤
      (n + 1 : ENNReal) *
        Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall c r)) := by
  set Q : Set (Fin (n + 1) → ℝ) := Metric.closedBall c r
  set S : Set (Fin (n + 1) → ℝ) := frontier V ∩ Q
  have hQ_vol : volume Q = ENNReal.ofReal ((2 * r) ^ (n + 1)) := volume_closedBall_pi c hr.le
  have hQ_fin : volume Q ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
  have hQ_pos : 0 < volume Q := by
    rw [hQ_vol, ENNReal.ofReal_pos]
    positivity
  have hcompl_vol : volume (Q \ V) = (1 / 2 : ENNReal) * volume Q := by
    have hunion : (V ∩ Q) ∪ (Q \ V) = Q := by
      ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (V ∩ Q) (Q \ V) :=
      disjoint_left.2 fun x hx1 hx2 => hx2.2 hx1.1
    have hadd : volume (V ∩ Q) + volume (Q \ V) = volume Q := by
      rw [← measure_union hdisj (Metric.isClosed_closedBall.measurableSet.diff hV.measurableSet),
        hunion]
    rw [hvol] at hadd
    have hhalf : (1 / 2 : ENNReal) * volume Q + (1 / 2 : ENNReal) * volume Q = volume Q := by
      rw [← add_mul, ENNReal.add_halves, one_mul]
    have hfin : (1 / 2 : ENNReal) * volume Q ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hQ_fin
    exact (ENNReal.add_right_inj hfin).1 (hadd.trans hhalf.symm)
  let p : Fin (n + 2) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun m x y j => if (j : ℕ) < (m : ℕ) then y j else x j
  let E : Fin (n + 1) → Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    fun k => {q ∈ Q ×ˢ Q | k.removeNth (p k.castSucc q.1 q.2) ∈ k.removeNth '' S}
  have hcover : (V ∩ Q) ×ˢ (Q \ V) ⊆ ⋃ k : Fin (n + 1), E k := by
    intro ⟨x, y⟩ ⟨⟨hxV, hxQ⟩, ⟨hyQ, hyV⟩⟩
    have hp0 : p 0 x y ∈ V := by
      have : p 0 x y = x := by ext j; simp [p]
      rwa [this]
    have hplast : p (Fin.last (n + 1)) x y ∉ V := by
      have : p (Fin.last (n + 1)) x y = y := by
        ext j; simp [p, j.isLt]
      rwa [this]
    have hex_k : ∃ k : Fin (n + 1), p k.castSucc x y ∈ V ∧ p k.succ x y ∉ V := by
      by_contra hall
      push Not at hall
      have hind : ∀ m : ℕ, (hm : m ≤ n + 1) → p ⟨m, Nat.lt_succ_of_le hm⟩ x y ∈ V := by
        intro m
        induction m with
        | zero => intro _; exact hp0
        | succ m ih =>
          intro hm
          exact hall ⟨m, hm⟩ (ih (Nat.le_of_succ_le hm))
      exact hplast (hind (n + 1) le_rfl)
    rcases hex_k with ⟨k, hk_in, hk_out⟩
    rw [mem_iUnion]
    refine ⟨k, ⟨hxQ, hyQ⟩, ?_⟩
    let γ : ℝ → (Fin (n + 1) → ℝ) := fun t =>
      Function.update (p k.castSucc x y) k ((1 - t) * x k + t * y k)
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun j => ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [γ, Function.update_self]
        fun_prop
      · simp only [γ, Function.update_of_ne hjk]
        exact continuous_const
    have hγ0 : γ 0 = p k.castSucc x y := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [γ, p]
      · simp [γ, Function.update_of_ne hjk]
    have hγ1 : γ 1 = p k.succ x y := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [γ, p]
      · simp only [γ, Function.update_of_ne hjk, p, Fin.val_castSucc, Fin.val_succ]
        have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
        by_cases hlt : (j : ℕ) < (k : ℕ)
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        · have hgt : ¬ (j : ℕ) < (k : ℕ) + 1 := by omega
          rw [if_neg hlt, if_neg hgt]
    have hγQ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Q := by
      intro t ht
      dsimp only [Q] at hxQ hyQ ⊢
      rw [closedBall_pi c hr.le] at hxQ hyQ ⊢
      intro j _
      dsimp only
      rw [Real.closedBall_eq_Icc]
      by_cases hjk : j = k
      · subst hjk
        simp only [γ, Function.update_self, mem_Icc]
        have hx := hxQ j (mem_univ j)
        have hy := hyQ j (mem_univ j)
        dsimp only at hx hy
        rw [Real.closedBall_eq_Icc] at hx hy
        constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2, hy.1, hy.2]
      · simp only [γ, Function.update_of_ne hjk, p]
        split_ifs
        · have hy := hyQ j (mem_univ j); dsimp only at hy; rwa [Real.closedBall_eq_Icc] at hy
        · have hx := hxQ j (mem_univ j); dsimp only at hx; rwa [Real.closedBall_eq_Icc] at hx
    have hfront_hit : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ frontier V := by
      by_contra hno
      push Not at hno
      have hsub : Icc (0 : ℝ) 1 ⊆ (γ ⁻¹' V) ∪ (γ ⁻¹' (closure V)ᶜ) := by
        intro t ht
        by_cases htV : γ t ∈ V
        · exact Or.inl htV
        · right
          intro hcl
          exact hno t ht ⟨hcl, by rwa [hV.interior_eq]⟩
      have hne1 : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' V).Nonempty :=
        ⟨0, left_mem_Icc.2 zero_le_one, by rwa [mem_preimage, hγ0]⟩
      have hne2 : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (closure V)ᶜ).Nonempty := by
        refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
        rw [mem_preimage, mem_compl_iff]
        intro hcl
        exact hno 1 (right_mem_Icc.2 zero_le_one) ⟨hcl, by rw [hV.interior_eq, hγ1]; exact hk_out⟩
      have hconn := isPreconnected_Icc (γ ⁻¹' V) (γ ⁻¹' (closure V)ᶜ)
        (hV.preimage hγ_cont) (isClosed_closure.isOpen_compl.preimage hγ_cont) hsub hne1 hne2
      rcases hconn with ⟨t, _, ht1, ht2⟩
      exact ht2 (subset_closure ht1)
    rcases hfront_hit with ⟨t, ht, hγt_front⟩
    refine ⟨γ t, ⟨hγt_front, hγQ t ht⟩, ?_⟩
    ext i
    simp only [Fin.removeNth, γ, Function.update_of_ne (Fin.succAbove_ne k i)]
  have hS_compact : IsCompact S := (isCompact_closedBall c r).inter_left isClosed_frontier
  have hE_bound : ∀ k : Fin (n + 1),
      (volume.prod volume) (E k) ≤
        ENNReal.ofReal (2 * r) * volume (k.removeNth '' S) * volume Q := by
    intro k
    have hrem_cont : Continuous (k.removeNth : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
      continuous_pi fun j => continuous_apply (k.succAbove j)
    have hremS_meas : MeasurableSet (k.removeNth '' S) :=
      (hS_compact.image hrem_cont).isClosed.measurableSet
    let Ψ : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
      fun q => ((fun j => if (j : ℕ) < (k : ℕ) then q.2 j else q.1 j),
        (fun j => if (j : ℕ) < (k : ℕ) then q.1 j else q.2 j))
    have hΨ_mp := measurePreserving_swapPrefix k
    let A : Set (Fin (n + 1) → ℝ) := Q ∩ k.removeNth ⁻¹' (k.removeNth '' S)
    have hA_meas : MeasurableSet A :=
      Metric.isClosed_closedBall.measurableSet.inter (hremS_meas.preimage hrem_cont.measurable)
    have hE_pre : E k = Ψ ⁻¹' (A ×ˢ Q) := by
      ext ⟨x, y⟩
      simp only [E, A, Ψ, p, mem_ofPred_eq, mem_preimage, mem_prod, mem_inter_iff, Fin.val_castSucc]
      constructor
      · rintro ⟨⟨hxQ, hyQ⟩, hrem⟩
        refine ⟨⟨?_, hrem⟩, ?_⟩
        · dsimp only [Q] at hxQ hyQ ⊢
          rw [closedBall_pi c hr.le] at hxQ hyQ ⊢
          intro j _; dsimp only; split_ifs
          · exact hyQ j (mem_univ j)
          · exact hxQ j (mem_univ j)
        · dsimp only [Q] at hxQ hyQ ⊢
          rw [closedBall_pi c hr.le] at hxQ hyQ ⊢
          intro j _; dsimp only; split_ifs
          · exact hxQ j (mem_univ j)
          · exact hyQ j (mem_univ j)
      · rintro ⟨⟨huQ, hrem⟩, hvQ⟩
        refine ⟨⟨?_, ?_⟩, hrem⟩
        · dsimp only [Q] at huQ hvQ ⊢
          rw [closedBall_pi c hr.le] at huQ hvQ ⊢
          intro j _
          by_cases hlt : (j : ℕ) < (k : ℕ)
          · have hv := hvQ j (mem_univ j); dsimp only at hv; rwa [if_pos hlt] at hv
          · have hu := huQ j (mem_univ j); dsimp only at hu; rwa [if_neg hlt] at hu
        · dsimp only [Q] at huQ hvQ ⊢
          rw [closedBall_pi c hr.le] at huQ hvQ ⊢
          intro j _
          by_cases hlt : (j : ℕ) < (k : ℕ)
          · have hu := huQ j (mem_univ j); dsimp only at hu; rwa [if_pos hlt] at hu
          · have hv := hvQ j (mem_univ j); dsimp only at hv; rwa [if_neg hlt] at hv
    have hΨ_eq : (volume.prod volume) (E k) = volume A * volume Q := by
      rw [hE_pre, hΨ_mp.measure_preimage (hA_meas.prod Metric.isClosed_closedBall.measurableSet).nullMeasurableSet,
        Measure.prod_prod]
    rw [hΨ_eq]
    gcongr
    have hA_sub : A ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k) ⁻¹'
        (Icc (c k - r) (c k + r) ×ˢ (k.removeNth '' S)) := by
      intro u ⟨huQ, hrem⟩
      rw [mem_preimage, MeasurableEquiv.piFinSuccAbove_apply, mem_prod]
      refine ⟨?_, hrem⟩
      dsimp only [Q] at huQ
      rw [closedBall_pi c hr.le] at huQ
      have hk := huQ k (mem_univ k)
      dsimp only at hk
      rwa [Real.closedBall_eq_Icc] at hk
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    calc volume A
        ≤ volume ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k) ⁻¹'
            (Icc (c k - r) (c k + r) ×ˢ (k.removeNth '' S))) := measure_mono hA_sub
      _ = (volume.prod volume) (Icc (c k - r) (c k + r) ×ˢ (k.removeNth '' S)) :=
            hmp.measure_preimage (measurableSet_Icc.prod hremS_meas).nullMeasurableSet
      _ = volume (Icc (c k - r) (c k + r)) * volume (k.removeNth '' S) := Measure.prod_prod _ _
      _ = ENNReal.ofReal (2 * r) * volume (k.removeNth '' S) := by
            rw [Real.volume_Icc]; congr 2; ring
  have hproj_le : ∀ k : Fin (n + 1),
      volume (k.removeNth '' S) ≤
        Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' S) := by
    intro k
    have hpi : (Measure.hausdorffMeasure (Fintype.card (Fin n) : ℝ) :
        Measure (Fin n → ℝ)) = volume := MeasureTheory.hausdorffMeasure_pi_real
    simp only [Fintype.card_fin] at hpi
    rw [← hpi]
    have himg : k.removeNth '' S =
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) => k.removeNth (toInf (n + 1) x)) ''
          ((toInf (n + 1)).symm '' S) := by
      rw [← image_comp]
      congr 1
    rw [himg]
    have hle := (lipschitz_removeNth_toInf k).hausdorffMeasure_image_le (Nat.cast_nonneg n)
      ((toInf (n + 1)).symm '' S)
    simpa using hle
  have hmain : (1 / 4 : ENNReal) * volume Q * volume Q ≤
      (n + 1 : ENNReal) * Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' S) *
        ENNReal.ofReal (2 * r) * volume Q := by
    have h14 : (1 / 4 : ENNReal) = (1 / 2 : ENNReal) * (1 / 2 : ENNReal) := by
      rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    calc (1 / 4 : ENNReal) * volume Q * volume Q
        = ((1 / 2 : ENNReal) * volume Q) * ((1 / 2 : ENNReal) * volume Q) := by
            rw [h14]; ring
      _ = volume (V ∩ Q) * volume (Q \ V) := by rw [hvol, hcompl_vol]
      _ = (volume.prod volume) ((V ∩ Q) ×ˢ (Q \ V)) := (Measure.prod_prod _ _).symm
      _ ≤ (volume.prod volume) (⋃ k : Fin (n + 1), E k) := measure_mono hcover
      _ ≤ ∑ k : Fin (n + 1), (volume.prod volume) (E k) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ k : Fin (n + 1), ENNReal.ofReal (2 * r) * volume (k.removeNth '' S) * volume Q :=
            Finset.sum_le_sum fun k _ => hE_bound k
      _ ≤ ∑ _k : Fin (n + 1),
            ENNReal.ofReal (2 * r) *
              Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' S) * volume Q :=
            Finset.sum_le_sum fun k _ => by gcongr; exact hproj_le k
      _ = (n + 1 : ENNReal) * Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' S) *
            ENNReal.ofReal (2 * r) * volume Q := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            ring
  have hfactor : (1 / 4 : ENNReal) * volume Q * volume Q =
      ENNReal.ofReal ((1 / 4 : ℝ) * (2 * r) ^ n) * (ENNReal.ofReal (2 * r) * volume Q) := by
    rw [hQ_vol]
    have h14 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h14, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hrhs_eq :
      (n + 1 : ENNReal) * Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' S) *
        ENNReal.ofReal (2 * r) * volume Q =
      ((n + 1 : ENNReal) * Measure.hausdorffMeasure (n : ℝ) ((toInf (n + 1)).symm '' S)) *
        (ENNReal.ofReal (2 * r) * volume Q) := by ring
  rw [hfactor, hrhs_eq] at hmain
  have hpos_fac : ENNReal.ofReal (2 * r) * volume Q ≠ 0 := by
    refine mul_ne_zero ?_ hQ_pos.ne'
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hfin_fac : ENNReal.ofReal (2 * r) * volume Q ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_fin
  exact (ENNReal.mul_le_mul_iff_left hpos_fac hfin_fac).1 hmain

lemma exists_half_vol_radius {n : ℕ} (V : Set (Fin (n + 1) → ℝ)) (hV : IsOpen V)
    (hV_sub : V ⊆ Metric.closedBall 0 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2 ∧
      volume (V ∩ Metric.closedBall x r) = (1 / 2 : ENNReal) * volume (Metric.closedBall x r) := by
  rcases Metric.isOpen_iff.1 hV x hx with ⟨ε, hε_pos, hε_sub⟩
  let r₀ : ℝ := min (ε / 2) 1
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hε_pos) zero_lt_one
  have hr₀_le2 : r₀ ≤ 2 := (min_le_right _ _).trans (by norm_num)
  have hr₀_sub : Metric.closedBall x r₀ ⊆ V :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos))).trans hε_sub
  let f : ℝ → ℝ := fun r => (volume (V ∩ Metric.closedBall x r)).toReal
  let g : ℝ → ℝ := fun r => f r / (2 * r) ^ (n + 1)
  have hf_cont : ContinuousOn f (Icc r₀ 2) := by
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    have hpow_cont : Continuous (fun r : ℝ => (2 * r) ^ (n + 1)) := by fun_prop
    rcases Metric.continuousAt_iff.1 hpow_cont.continuousAt δ hδ with ⟨η, hη_pos, hη⟩
    refine ⟨η, hη_pos, fun b hb hba => ?_⟩
    have hdiff_le : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ →
        |f r₂ - f r₁| ≤ (2 * r₂) ^ (n + 1) - (2 * r₁) ^ (n + 1) := by
      intro r₁ r₂ hr₁ h12
      have hsub : V ∩ Metric.closedBall x r₁ ⊆ V ∩ Metric.closedBall x r₂ :=
        inter_subset_inter_right V (Metric.closedBall_subset_closedBall h12)
      have hfin₂ : volume (V ∩ Metric.closedBall x r₂) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [volume_closedBall_pi x (hr₁.trans h12)]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_right)
      have hfin₁ : volume (V ∩ Metric.closedBall x r₁) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin₂ (measure_mono hsub)
      have hle : f r₁ ≤ f r₂ := ENNReal.toReal_mono hfin₂ (measure_mono hsub)
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      have hsub_diff : (V ∩ Metric.closedBall x r₂) \ (V ∩ Metric.closedBall x r₁) ⊆
          Metric.closedBall x r₂ \ Metric.closedBall x r₁ := by
        intro y ⟨⟨hyV, hy2⟩, hy1⟩
        exact ⟨hy2, fun h => hy1 ⟨hyV, h⟩⟩
      have hmeas1 : MeasurableSet (V ∩ Metric.closedBall x r₁) :=
        hV.measurableSet.inter Metric.isClosed_closedBall.measurableSet
      have hdiff_eq : volume (V ∩ Metric.closedBall x r₂) - volume (V ∩ Metric.closedBall x r₁) =
          volume ((V ∩ Metric.closedBall x r₂) \ (V ∩ Metric.closedBall x r₁)) :=
        (measure_sdiff hsub hmeas1.nullMeasurableSet hfin₁).symm
      have hball_diff : volume (Metric.closedBall x r₂ \ Metric.closedBall x r₁) =
          volume (Metric.closedBall x r₂) - volume (Metric.closedBall x r₁) :=
        measure_sdiff (Metric.closedBall_subset_closedBall h12)
          Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
          (by rw [volume_closedBall_pi x hr₁]; exact ENNReal.ofReal_ne_top)
      have h1 : f r₂ - f r₁ = (volume (V ∩ Metric.closedBall x r₂) - volume (V ∩ Metric.closedBall x r₁)).toReal :=
        (ENNReal.toReal_sub_of_le (measure_mono hsub) hfin₂).symm
      rw [h1, hdiff_eq]
      have hfin_ball : volume (Metric.closedBall x r₂ \ Metric.closedBall x r₁) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [volume_closedBall_pi x (hr₁.trans h12)]; exact ENNReal.ofReal_ne_top)
          (measure_mono sdiff_subset)
      calc (volume ((V ∩ Metric.closedBall x r₂) \ (V ∩ Metric.closedBall x r₁))).toReal
          ≤ (volume (Metric.closedBall x r₂ \ Metric.closedBall x r₁)).toReal :=
            ENNReal.toReal_mono hfin_ball (measure_mono hsub_diff)
        _ = (volume (Metric.closedBall x r₂) - volume (Metric.closedBall x r₁)).toReal := by
            rw [hball_diff]
        _ = (volume (Metric.closedBall x r₂)).toReal - (volume (Metric.closedBall x r₁)).toReal :=
            ENNReal.toReal_sub_of_le (measure_mono (Metric.closedBall_subset_closedBall h12))
              (by rw [volume_closedBall_pi x (hr₁.trans h12)]; exact ENNReal.ofReal_ne_top)
        _ = (2 * r₂) ^ (n + 1) - (2 * r₁) ^ (n + 1) := by
            have hr₂ : 0 ≤ r₂ := hr₁.trans h12
            rw [volume_closedBall_pi x hr₂, volume_closedBall_pi x hr₁,
              ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have ha_pos : 0 ≤ a := hr₀_pos.le.trans ha.1
    have hb_pos : 0 ≤ b := hr₀_pos.le.trans hb.1
    have hpow_dist := hη hba
    rw [Real.dist_eq] at hpow_dist ⊢
    rcases le_total a b with hab | hba'
    · calc |f b - f a| ≤ (2 * b) ^ (n + 1) - (2 * a) ^ (n + 1) := hdiff_le ha_pos hab
        _ ≤ |(2 * b) ^ (n + 1) - (2 * a) ^ (n + 1)| := le_abs_self _
        _ < δ := hpow_dist
    · rw [abs_sub_comm]
      calc |f a - f b| ≤ (2 * a) ^ (n + 1) - (2 * b) ^ (n + 1) := hdiff_le hb_pos hba'
        _ ≤ |(2 * a) ^ (n + 1) - (2 * b) ^ (n + 1)| := le_abs_self _
        _ = |(2 * b) ^ (n + 1) - (2 * a) ^ (n + 1)| := abs_sub_comm _ _
        _ < δ := hpow_dist
  have hg_cont : ContinuousOn g (Icc r₀ 2) := by
    refine hf_cont.div (by fun_prop) fun r hr => ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr.1
    positivity
  have hg_r₀ : g r₀ = 1 := by
    dsimp [g, f]
    rw [inter_eq_right.2 hr₀_sub, volume_closedBall_pi x hr₀_pos.le,
      ENNReal.toReal_ofReal (by positivity)]
    have : (2 * r₀) ^ (n + 1) ≠ 0 := by positivity
    exact div_self this
  have hg_2 : g 2 ≤ 1 / 2 := by
    dsimp [g, f]
    have hV_le : volume (V ∩ Metric.closedBall x 2) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
      calc volume (V ∩ Metric.closedBall x 2)
          ≤ volume V := measure_mono inter_subset_left
        _ ≤ volume (Metric.closedBall (0 : Fin (n + 1) → ℝ) 1) := measure_mono hV_sub
        _ = ENNReal.ofReal ((2 * 1) ^ (n + 1)) := volume_closedBall_pi 0 zero_le_one
        _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by norm_num
    have hf2 : (volume (V ∩ Metric.closedBall x 2)).toReal ≤ (2 : ℝ) ^ (n + 1) := by
      calc (volume (V ∩ Metric.closedBall x 2)).toReal
          ≤ (ENNReal.ofReal ((2 : ℝ) ^ (n + 1))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hV_le
        _ = (2 : ℝ) ^ (n + 1) := ENNReal.toReal_ofReal (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (2 : ℝ) ^ (n + 1) * 2 ≤ (2 * 2 : ℝ) ^ (n + 1) := by
      have h4 : (2 * 2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by
        rw [← mul_pow]
      rw [h4]
      gcongr
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 n)
    linarith
  have hmem : (1 / 2 : ℝ) ∈ Icc (g 2) (g r₀) := ⟨hg_2, by rw [hg_r₀]; norm_num⟩
  rcases intermediate_value_Icc' hr₀_le2 hg_cont hmem with ⟨r, hr_mem, hgr⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr_mem.1
  refine ⟨r, hr_pos, hr_mem.2, ?_⟩
  have hfr : f r = (1 / 2 : ℝ) * (2 * r) ^ (n + 1) := by
    dsimp [g] at hgr
    have hne : (2 * r) ^ (n + 1) ≠ 0 := by positivity
    rw [div_eq_iff hne] at hgr
    exact hgr
  have hfin : volume (V ∩ Metric.closedBall x r) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_closedBall_pi x hr_pos.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  rw [← ENNReal.ofReal_toReal hfin]
  change ENNReal.ofReal (f r) = (1 / 2 : ENNReal) * volume (Metric.closedBall x r)
  rw [hfr, volume_closedBall_pi x hr_pos.le, ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

lemma tsum_interleave {f g : ℕ → ENNReal} :
    (∑' i : ℕ, if Even i then f (i / 2) else g (i / 2)) = (∑' i, f i) + (∑' i, g i) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := fun s => match s with
        | Sum.inl k => 2 * k
        | Sum.inr k => 2 * k + 1
      invFun := fun n => if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun s => by
        cases s with
        | inl k => simp
        | inr k =>
          have hodd : ¬ Even (2 * k + 1) := by
            rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
          simp only [hodd, ite_false]
          congr 1; omega
      right_inv := fun n => by
        by_cases hn : Even n
        · simp only [hn, ite_true]
          rcases hn with ⟨k, rfl⟩
          omega
        · simp only [hn, ite_false]
          rw [Nat.not_even_iff_odd] at hn
          rcases hn with ⟨k, rfl⟩
          omega }
  rw [← e.tsum_eq]
  rw [(ENNReal.summable (f := (fun s => if Even (e s) then f (e s / 2) else g (e s / 2)) ∘ Sum.inl)).tsum_sum
    ENNReal.summable]
  congr 1
  · congr 1; funext k; simp [e]
  · congr 1; funext k
    have hodd : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [e, hodd, hdiv]

end OMA.P_mo_210722

open OMA.P_mo_210722

theorem OMA.solution : type_of% @OMA.S_mo_210722.main := by
  intro d
  cases d with
  | zero =>
    refine ⟨1, zero_lt_one, fun K _ _ => ?_⟩
    by_cases hK : K = ∅
    · subst hK
      refine ⟨fun _ => ∅, fun _ => isConvexPolytope_empty, by simp, ?_⟩
      simp [surface]
    · have hKu : K = univ := eq_univ_iff_forall.2 fun x => by
        rcases nonempty_iff_ne_empty.2 hK with ⟨y, hy⟩
        rwa [Subsingleton.elim x y]
      subst hKu
      refine ⟨fun _ => univ, fun _ => ⟨{0}, by
        ext x; simp [Subsingleton.elim x 0]⟩, by simp [iUnion_const], ?_⟩
      simp [surface]
  | succ n =>
    let M_cube : ℝ := (2 * (n + 1 : ℝ)) * (Real.sqrt (n + 1)) ^ n * (2 : ℝ) ^ n
    let C : ℝ := 2 * M_cube + 4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n
    have hM_pos : 0 < M_cube := by positivity
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun K hK_poly hK_ball => ?_⟩
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    have hK_inf : toInf (n + 1) '' K ⊆ Metric.closedBall 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := by
        have := hK_ball hx
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      exact (PiLp.norm_apply_le x j).trans hx1
    by_cases hS_top : surface K = ⊤
    · refine ⟨fun i => if i = 0 then cube 0 1 else ∅, ?_, ?_, ?_⟩
      · intro i; dsimp; split_ifs
        · exact isConvexPolytope_cube 0 zero_le_one
        · exact isConvexPolytope_empty
      · intro x hx
        rw [mem_iUnion]
        refine ⟨0, ?_⟩
        simp only [ite_true, cube, mem_preimage]
        exact hK_inf ⟨x, hx, rfl⟩
      · rw [hS_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']
        exact le_top
    · by_cases hS_zero : surface K = 0
      · have hint_empty : interior K = ∅ := by
          by_contra hne
          rcases nonempty_iff_ne_empty.2 hne with ⟨x₀, hx₀⟩
          let V : Set (Fin (n + 1) → ℝ) := toInf (n + 1) '' interior K
          have hV_open : IsOpen V := (toInf (n + 1)).toHomeomorph.isOpenMap _ isOpen_interior
          have hV_sub : V ⊆ Metric.closedBall 0 1 :=
            (image_mono interior_subset).trans hK_inf
          rcases exists_half_vol_radius V hV_open hV_sub ⟨x₀, hx₀, rfl⟩ with ⟨r, hr_pos, _, hvol⟩
          have hiso := rel_isoperimetric_cube V hV_open (toInf (n + 1) x₀) hr_pos hvol
          have hfront_eq : (toInf (n + 1)).symm '' frontier V = frontier (interior K) := by
            have h1 := (toInf (n + 1)).toHomeomorph.symm.image_frontier (s := V)
            change (toInf (n + 1)).toHomeomorph.symm '' frontier V = frontier (interior K)
            rw [h1]
            congr 1
            ext y
            simp [V]
          have hsub_front : (toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall (toInf (n + 1) x₀) r) ⊆
              frontier K := by
            calc (toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall (toInf (n + 1) x₀) r)
                ⊆ (toInf (n + 1)).symm '' frontier V := image_mono inter_subset_left
              _ = frontier (interior K) := hfront_eq
              _ ⊆ frontier K := by
                  intro y hy
                  exact ⟨closure_mono interior_subset hy.1, by have h2 := hy.2; rwa [interior_interior] at h2⟩
          have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 / 4 : ℝ) * (2 * r) ^ n) := by
            rw [ENNReal.ofReal_pos]; positivity
          have hzero : Measure.hausdorffMeasure (n : ℝ)
              ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall (toInf (n + 1) x₀) r)) = 0 := by
            have hle : Measure.hausdorffMeasure (n : ℝ)
                ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall (toInf (n + 1) x₀) r)) ≤
                surface K := by
              unfold surface; rw [hcast]; exact measure_mono hsub_front
            rw [hS_zero] at hle
            exact le_antisymm hle bot_le
          rw [hzero, mul_zero] at hiso
          exact not_lt_of_ge hiso hpos
        have hK_sub_front : K ⊆ frontier K := by
          intro x hx
          exact ⟨subset_closure hx, by simp [hint_empty]⟩
        rcases hK_poly with ⟨F, hKF⟩
        let L := F.toList
        let P : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i =>
          if h : i < L.length then convexHull ℝ ((L.get ⟨i, h⟩ : Finset _) : Set _) else ∅
        refine ⟨P, ?_, ?_, ?_⟩
        · intro i; dsimp [P]; split_ifs with h
          · exact ⟨L.get ⟨i, h⟩, rfl⟩
          · exact isConvexPolytope_empty
        · intro x hx
          rw [hKF, mem_iUnion₂] at hx
          rcases hx with ⟨s, hsF, hxs⟩
          have hsL : s ∈ L := Finset.mem_toList.2 hsF
          rcases List.mem_iff_get.1 hsL with ⟨idx, rfl⟩
          rw [mem_iUnion]
          refine ⟨idx.1, ?_⟩
          simp only [P, idx.2, dite_true]
          exact hxs
        · have hPi_zero : ∀ i, surface (P i) = 0 := by
            intro i; dsimp [P]; split_ifs with h
            · let s : Finset (EuclideanSpace ℝ (Fin (n + 1))) := L.get ⟨i, h⟩
              have hclosed : IsClosed (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
                (s.finite_toSet.isCompact_convexHull ℝ).isClosed
              have hsub : frontier (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (n + 1))))) ⊆ frontier K := by
                intro y hy
                have hy_in : y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
                  rw [frontier_eq_closure_inter_closure, hclosed.closure_eq] at hy
                  exact hy.1
                apply hK_sub_front
                rw [hKF, mem_iUnion₂]
                exact ⟨s, Finset.mem_toList.1 (List.get_mem L ⟨i, h⟩), hy_in⟩
              have hle : surface (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤ surface K :=
                measure_mono hsub
              rw [hS_zero] at hle
              exact le_antisymm hle bot_le
            · exact surface_empty
          simp [hPi_zero]
      · -- Main case: 0 < surface K ∧ surface K < ⊤
        have hS_lt_2S : surface K < 2 * surface K := by
          have h := ENNReal.mul_lt_mul_right hS_zero hS_top (by norm_num : (1 : ENNReal) < 2)
          simpa [mul_comm] using h
        -- Part 1: Cover frontier K using hausdorffMeasure_apply with r = 1
        have hinf_lt :
            (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))) (_ : frontier K ⊆ ⋃ i, t i)
              (_ : ∀ i, Metric.ediam (t i) ≤ 1),
              ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ)) < 2 * surface K := by
          have hle : (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))) (_ : frontier K ⊆ ⋃ i, t i)
              (_ : ∀ i, Metric.ediam (t i) ≤ 1),
              ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ)) ≤ surface K := by
            unfold surface
            rw [hcast, Measure.hausdorffMeasure_apply]
            exact le_iSup₂_of_le (1 : ENNReal) one_pos le_rfl
          exact lt_of_le_of_lt hle hS_lt_2S
        rw [iInf_lt_iff] at hinf_lt
        rcases hinf_lt with ⟨t, hinf_lt⟩
        rw [iInf_lt_iff] at hinf_lt
        rcases hinf_lt with ⟨ht_cov, hinf_lt⟩
        rw [iInf_lt_iff] at hinf_lt
        rcases hinf_lt with ⟨ht_diam, ht_sum⟩
        classical
        let P₁ : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i =>
          if h : (t i).Nonempty then cube (toInf (n + 1) h.some) (Metric.ediam (t i)).toReal else ∅
        have hP₁_poly : ∀ i, IsConvexPolytope (P₁ i) := by
          intro i; dsimp [P₁]; split_ifs with h
          · exact isConvexPolytope_cube _ ENNReal.toReal_nonneg
          · exact isConvexPolytope_empty
        have hP₁_cov : frontier K ⊆ ⋃ i, P₁ i := by
          intro x hx
          rcases mem_iUnion.1 (ht_cov hx) with ⟨i, hxi⟩
          rw [mem_iUnion]
          refine ⟨i, ?_⟩
          have hne : (t i).Nonempty := ⟨x, hxi⟩
          simp only [P₁, hne, dite_true, cube, mem_preimage, Metric.mem_closedBall]
          rw [dist_pi_le_iff ENNReal.toReal_nonneg]
          intro j
          have h1 : dist (toInf (n + 1) x j) (toInf (n + 1) hne.some j) ≤ dist x hne.some := by
            rw [Real.dist_eq, dist_eq_norm]
            have := PiLp.norm_apply_le (x - hne.some) j
            simpa [Real.norm_eq_abs] using this
          have h2 : dist x hne.some ≤ (Metric.ediam (t i)).toReal := by
            rw [dist_edist]
            exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ht_diam i))
              (Metric.edist_le_ediam_of_mem hxi hne.some_mem)
          exact h1.trans h2
        have hP₁_sum : ∑' i, surface (P₁ i) ≤ ENNReal.ofReal (2 * M_cube) * surface K := by
          have hterm : ∀ i, surface (P₁ i) ≤
              ENNReal.ofReal M_cube * ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ) := by
            intro i; dsimp [P₁]; split_ifs with h
            · rw [ciSup_pos h]
              calc surface (cube (toInf (n + 1) h.some) (Metric.ediam (t i)).toReal)
                  ≤ ENNReal.ofReal ((2 * (n + 1 : ℝ)) * (Real.sqrt (n + 1)) ^ n *
                      (2 * (Metric.ediam (t i)).toReal) ^ n) :=
                    surface_cube_le _ ENNReal.toReal_nonneg
                _ = ENNReal.ofReal M_cube * ENNReal.ofReal ((Metric.ediam (t i)).toReal ^ n) := by
                    rw [← ENNReal.ofReal_mul hM_pos.le]
                    congr 1; dsimp [M_cube]; rw [mul_pow]; ring
                _ = ENNReal.ofReal M_cube * Metric.ediam (t i) ^ (n : ℝ) := by
                    congr 1
                    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (ht_diam i))]
            · rw [surface_empty]; exact bot_le
          calc ∑' i, surface (P₁ i)
              ≤ ∑' i, ENNReal.ofReal M_cube * ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ) :=
                ENNReal.tsum_le_tsum hterm
            _ = ENNReal.ofReal M_cube * ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ) :=
                ENNReal.tsum_mul_left
            _ ≤ ENNReal.ofReal M_cube * (2 * surface K) := by gcongr
            _ = ENNReal.ofReal (2 * M_cube) * surface K := by
                rw [← mul_assoc, mul_comm (ENNReal.ofReal M_cube) 2,
                  ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        -- Part 2: Cover interior K using Vitali covering + relative isoperimetric inequality
        let V : Set (Fin (n + 1) → ℝ) := toInf (n + 1) '' interior K
        have hV_open : IsOpen V := (toInf (n + 1)).toHomeomorph.isOpenMap _ isOpen_interior
        have hV_sub : V ⊆ Metric.closedBall 0 1 := (image_mono interior_subset).trans hK_inf
        have hrad : ∀ x : Fin (n + 1) → ℝ, ∃ r : ℝ, x ∈ V →
            0 < r ∧ r ≤ 2 ∧
              volume (V ∩ Metric.closedBall x r) = (1 / 2 : ENNReal) * volume (Metric.closedBall x r) := by
          intro x
          by_cases hx : x ∈ V
          · rcases exists_half_vol_radius V hV_open hV_sub hx with ⟨r, h1, h2, h3⟩
            exact ⟨r, fun _ => ⟨h1, h2, h3⟩⟩
          · exact ⟨0, fun h => (hx h).elim⟩
        choose r hr using hrad
        rcases Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
            V id r 2 (fun x hx => (hr x hx).2.1) 4 (by norm_num) with
          ⟨u, huV, hu_disj, hu_cov⟩
        have hu_count : u.Countable := by
          have hball_disj : u.PairwiseDisjoint (fun x => Metric.ball x (r x)) :=
            hu_disj.mono fun x => Metric.ball_subset_closedBall
          exact hball_disj.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
            (fun x hx => Metric.nonempty_ball.2 (hr x (huV hx)).1)
        have hP₂_exists : ∃ Q₂ : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))),
            (∀ i, IsConvexPolytope (Q₂ i)) ∧
            interior K ⊆ ⋃ i, Q₂ i ∧
            ∑' i, surface (Q₂ i) ≤
              ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                surface K := by
          have : Countable u := hu_count.to_subtype
          let _ : Encodable u := Encodable.ofCountable u
          let Q₂ : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i =>
            match Encodable.decode₂ u i with
            | some y => cube y.1 (4 * r y.1)
            | none => ∅
          refine ⟨Q₂, ?_, ?_, ?_⟩
          · intro i; dsimp [Q₂]
            cases hdec : Encodable.decode₂ u i with
            | none => exact isConvexPolytope_empty
            | some y => exact isConvexPolytope_cube y.1 (by linarith [(hr y.1 (huV y.2)).1])
          · intro x hx
            have hxV : toInf (n + 1) x ∈ V := ⟨x, hx, rfl⟩
            rcases hu_cov (toInf (n + 1) x) hxV with ⟨y, hyu, hsub⟩
            rw [mem_iUnion]
            refine ⟨Encodable.encode (⟨y, hyu⟩ : u), ?_⟩
            simp only [Q₂, Encodable.encodek₂, cube, mem_preimage]
            exact hsub (Metric.mem_closedBall_self (hr _ hxV).1.le)
          · have htsum_eq : ∑' i : ℕ, surface (Q₂ i) = ∑' y : u, surface (cube y.1 (4 * r y.1)) := by
              refine tsum_eq_tsum_of_ne_zero_bij (fun y => Encodable.encode y.1) ?_ ?_ ?_
              · intro a b hab; exact Subtype.ext (Encodable.encode_injective hab)
              · intro i hi
                simp only [Function.mem_support, ne_eq] at hi
                cases hdec : Encodable.decode₂ u i with
                | none =>
                  exfalso; apply hi; simp [Q₂, hdec, surface_empty]
                | some y =>
                  refine ⟨⟨y, ?_⟩, ?_⟩
                  · simp only [Function.mem_support, ne_eq]
                    simpa [Q₂, hdec] using hi
                  · exact Encodable.decode₂_eq_some.1 hdec
              · intro y; simp [Q₂]
            rw [htsum_eq]
            have hterm : ∀ y : u, surface (cube y.1 (4 * r y.1)) ≤
                ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                  Measure.hausdorffMeasure (n : ℝ)
                    ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) := by
              intro y
              have hyV : y.1 ∈ V := huV y.2
              have hry_pos : 0 < r y.1 := (hr y.1 hyV).1
              have hiso := rel_isoperimetric_cube V hV_open y.1 hry_pos (hr y.1 hyV).2.2
              let K_const : ℝ := 4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (Real.sqrt (n + 1)) ^ n
              have hK_const_nn : 0 ≤ K_const := by positivity
              calc surface (cube y.1 (4 * r y.1))
                  ≤ ENNReal.ofReal ((2 * (n + 1 : ℝ)) * (Real.sqrt (n + 1)) ^ n *
                      (2 * (4 * r y.1)) ^ n) :=
                    surface_cube_le y.1 (by linarith)
                _ = ENNReal.ofReal K_const * ENNReal.ofReal ((1 / 4 : ℝ) * (2 * r y.1) ^ n) := by
                    rw [← ENNReal.ofReal_mul hK_const_nn]
                    congr 1
                    dsimp [K_const]
                    have hmul : (2 * (4 * r y.1)) ^ n = 4 ^ n * (2 * r y.1) ^ n := by
                      rw [← mul_pow]; congr 1; ring
                    rw [hmul, pow_succ]
                    ring
                _ ≤ ENNReal.ofReal K_const *
                      ((n + 1 : ENNReal) * Measure.hausdorffMeasure (n : ℝ)
                        ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1)))) := by
                    gcongr
                _ = ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                      Measure.hausdorffMeasure (n : ℝ)
                        ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) := by
                    rw [← mul_assoc]
                    congr 1
                    have hn1 : (n + 1 : ENNReal) = ENNReal.ofReal (n + 1 : ℝ) := by
                      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
                        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
                    rw [hn1, ← ENNReal.ofReal_mul hK_const_nn]
                    congr 1; dsimp [K_const]; ring
            have hdisj_img : Pairwise (Function.onFun Disjoint fun y : u =>
                (toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) := by
              intro a b hab
              have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
              have hdb := hu_disj a.2 b.2 hne
              refine disjoint_left.2 ?_
              rintro z ⟨w1, ⟨_, hw1⟩, rfl⟩ ⟨w2, ⟨_, hw2⟩, heq⟩
              have hw : w1 = w2 := (toInf (n + 1)).symm.injective heq.symm
              subst hw
              exact disjoint_left.1 hdb hw1 hw2
            have hmeas_img : ∀ y : u, MeasurableSet
                ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) := by
              intro y
              have hcl : IsClosed (frontier V ∩ Metric.closedBall y.1 (r y.1)) :=
                isClosed_frontier.inter Metric.isClosed_closedBall
              exact ((toInf (n + 1)).toHomeomorph.symm.isClosedMap _ hcl).measurableSet
            have hsub_union : (⋃ y : u,
                (toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) ⊆ frontier K := by
              refine iUnion_subset fun y => ?_
              have hfront_eq : (toInf (n + 1)).symm '' frontier V = frontier (interior K) := by
                have h1 := (toInf (n + 1)).toHomeomorph.symm.image_frontier (s := V)
                change (toInf (n + 1)).toHomeomorph.symm '' frontier V = frontier (interior K)
                rw [h1]
                congr 1; ext z; simp [V]
              calc (toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))
                  ⊆ (toInf (n + 1)).symm '' frontier V := image_mono inter_subset_left
                _ = frontier (interior K) := hfront_eq
                _ ⊆ frontier K := fun z hz =>
                    ⟨closure_mono interior_subset hz.1, by have h2 := hz.2; rwa [interior_interior] at h2⟩
            calc ∑' y : u, surface (cube y.1 (4 * r y.1))
                ≤ ∑' y : u,
                    ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                      Measure.hausdorffMeasure (n : ℝ)
                        ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) :=
                  ENNReal.tsum_le_tsum hterm
              _ = ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                    ∑' y : u, Measure.hausdorffMeasure (n : ℝ)
                      ((toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) :=
                  ENNReal.tsum_mul_left
              _ = ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                    Measure.hausdorffMeasure (n : ℝ)
                      (⋃ y : u, (toInf (n + 1)).symm '' (frontier V ∩ Metric.closedBall y.1 (r y.1))) := by
                  rw [measure_iUnion hdisj_img hmeas_img]
              _ ≤ ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                    surface K := by
                  gcongr; unfold surface; rw [hcast]; exact measure_mono hsub_union
        rcases hP₂_exists with ⟨Q₂, hQ₂_poly, hQ₂_cov, hQ₂_sum⟩
        let P : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i =>
          if Even i then P₁ (i / 2) else Q₂ (i / 2)
        refine ⟨P, ?_, ?_, ?_⟩
        · intro i; dsimp [P]; split_ifs
          · exact hP₁_poly _
          · exact hQ₂_poly _
        · intro x hx
          by_cases hx_int : x ∈ interior K
          · rcases mem_iUnion.1 (hQ₂_cov hx_int) with ⟨k, hxk⟩
            rw [mem_iUnion]
            refine ⟨2 * k + 1, ?_⟩
            have hodd : ¬ Even (2 * k + 1) := by
              rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
            have hdiv : (2 * k + 1) / 2 = k := by omega
            simpa [P, hodd, hdiv] using hxk
          · have hx_front : x ∈ frontier K := ⟨subset_closure hx, hx_int⟩
            rcases mem_iUnion.1 (hP₁_cov hx_front) with ⟨k, hxk⟩
            rw [mem_iUnion]
            refine ⟨2 * k, ?_⟩
            simpa [P] using hxk
        · have hsum_eq : ∑' i, surface (P i) = (∑' i, surface (P₁ i)) + (∑' i, surface (Q₂ i)) := by
            have : (fun i => surface (P i)) =
                fun i => if Even i then surface (P₁ (i / 2)) else surface (Q₂ (i / 2)) := by
              funext i; dsimp [P]; split_ifs <;> rfl
            rw [this]
            exact tsum_interleave (f := fun i => surface (P₁ i)) (g := fun i => surface (Q₂ i))
          rw [hsum_eq]
          calc (∑' i, surface (P₁ i)) + (∑' i, surface (Q₂ i))
              ≤ ENNReal.ofReal (2 * M_cube) * surface K +
                  ENNReal.ofReal (4 ^ (n + 1) * (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) * (Real.sqrt (n + 1)) ^ n) *
                    surface K := add_le_add hP₁_sum hQ₂_sum
            _ = ENNReal.ofReal C * surface K := by
                rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

