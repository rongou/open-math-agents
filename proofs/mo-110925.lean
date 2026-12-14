import OMAStatements.S_mo_110925

-- Credit: @samuelkahessay

namespace OMA.Mo110925Proof

open CategoryTheory Limits AlgebraicTopology

/-! ## Part 1: Affine chains and barycentric subdivision -/

abbrev Δ (m : ℕ) := stdSimplex ℝ (Fin (m + 1))

abbrev AffSimplex (m k : ℕ) := Fin (k + 1) → Δ m

abbrev AffChain (m k : ℕ) := AffSimplex m k →₀ ℤ

noncomputable def affFace {m k : ℕ} (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    AffSimplex m k :=
  v ∘ i.succAbove

noncomputable def affBd (m k : ℕ) : AffChain m (k + 1) →ₗ[ℤ] AffChain m k :=
  Finsupp.lsum ℤ fun v =>
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • (Finsupp.lsingle (affFace i v))

@[simp]
lemma affBd_single {m k : ℕ} (v : AffSimplex m (k + 1)) (r : ℤ) :
    affBd m k (Finsupp.single v r) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (affFace i v) r := by
  simp [affBd]

lemma affFace_affFace {m k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 3))
    (h : i.castSucc < j) (v : AffSimplex m (k + 2)) :
    affFace i (affFace j v) = affFace (j.pred (Fin.ne_zero_of_lt h)) (affFace i.castSucc v) := by
  funext x
  simp only [affFace, Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
  have hlt : i.val < j.val := h
  split_ifs with h1 h2 h3 h4 <;>
    simp_all [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

lemma affBd_comp_affBd (m k : ℕ) : (affBd m k).comp (affBd m (k + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, affBd_single,
    map_sum, map_zsmul]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  let s : Fin (k + 3) × Fin (k + 2) → AffChain m k := fun p =>
    ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) • Finsupp.single (affFace p.2 (affFace p.1 v)) 1
  have hsum : (∑ i : Fin (k + 2), ∑ j : Fin (k + 3),
      ((-1 : ℤ) ^ j.val) • ((-1 : ℤ) ^ i.val) • Finsupp.single (affFace i (affFace j v)) 1) =
      ∑ p : Fin (k + 3) × Fin (k + 2), s p := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [s, mul_smul]
  rw [hsum]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (k + 3) × Fin (k + 2) => p.2.castSucc < p.1)]
  have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.2.castSucc < p.1), s p =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.2.castSucc < p.1), s p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp =>
        (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      have : p.1.pred (Fin.ne_zero_of_lt hp) ≥ p.2 := (Fin.le_pred_iff _).mpr hp
      change p.2.val ≤ (p.1.pred (Fin.ne_zero_of_lt hp)).val
      exact this
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Prod.mk.injEq] at h
      ext
      · have h1 := congr_arg Fin.val h.2
        simp only [Fin.val_pred] at h1
        have hp₁' := (Finset.mem_filter.mp hp₁).2
        have hp₂' := (Finset.mem_filter.mp hp₂).2
        have : 0 < p₁.1.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₁'
        have : 0 < p₂.1.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp₂'
        omega
      · have h1 := congr_arg Fin.val h.1
        simpa [Fin.val_castSucc] using h1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      refine ⟨(q.2.succ, q.1.castPred ?_), ?_, ?_⟩
      · intro hlast
        have hq' : q.1.val ≤ q.2.val := hq
        have : q.1.val = k + 2 := by simpa [Fin.ext_iff] using hlast
        omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change q.1.val < q.2.val + 1
        have : q.1.val ≤ q.2.val := hq
        omega
      · ext <;> simp
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      simp only [s, affFace_affFace p.2 p.1 hlt v, ← neg_smul]
      congr 1
      have hpos : 0 < p.1.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hpred : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
      rw [Fin.val_castSucc, hpred]
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨a, ha⟩
      rw [ha]
      simp [pow_succ]
      ring
  rw [hbij, neg_add_cancel]

noncomputable def affCone {m : ℕ} (b : Δ m) (k : ℕ) : AffChain m k →ₗ[ℤ] AffChain m (k + 1) :=
  Finsupp.lsum ℤ fun v => Finsupp.lsingle (Fin.cons b v)

@[simp]
lemma affCone_single {m : ℕ} (b : Δ m) {k : ℕ} (v : AffSimplex m k) (r : ℤ) :
    affCone b k (Finsupp.single v r) = Finsupp.single (Fin.cons b v) r := by
  simp [affCone]

lemma affFace_zero_cons {m k : ℕ} (b : Δ m) (v : AffSimplex m k) :
    affFace 0 (Fin.cons b v) = v := by
  funext x
  simp [affFace]

lemma affFace_succ_cons {m k : ℕ} (b : Δ m) (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    affFace i.succ (Fin.cons b v) = Fin.cons b (affFace i v) := by
  funext x
  refine Fin.cases ?_ ?_ x
  · simp [affFace]
  · intro y
    simp [affFace, Fin.succ_succAbove_succ]

lemma affBd_affCone_zero {m : ℕ} (b : Δ m) (v : AffSimplex m 0) :
    affBd m 0 (affCone b 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
  rw [affCone_single, affBd_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, affFace_zero_cons]
  rw [sub_eq_add_neg]
  congr 1
  congr 1
  congr 1
  funext x
  fin_cases x
  simp [affFace]

lemma affBd_affCone_succ {m : ℕ} (b : Δ m) (k : ℕ) (c : AffChain m (k + 1)) :
    affBd m (k + 1) (affCone b (k + 1) c) = c - affCone b k (affBd m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
    congr 1
    rw [affCone_single, affBd_single, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, affFace_zero_cons, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, affFace_succ_cons, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 1
    simp [affBd_single, map_sum]

noncomputable def bary {m k : ℕ} (v : AffSimplex m k) : Δ m :=
  ⟨fun j => ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).1 j,
    ⟨fun j => mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun i _ => (v i).2.1 j),
     by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ i : Fin (k + 1), ∑ j : Fin (m + 1), (v i).1 j = (k + 1 : ℝ) := by
        have hv : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), (v i).1 j = 1 := fun i => (v i).2.2
        simp [hv]
      rw [h1, inv_mul_cancel₀ (by positivity)]⟩⟩

noncomputable def affSd (m : ℕ) : ∀ k, AffChain m k →ₗ[ℤ] AffChain m k
  | 0 => LinearMap.id
  | k + 1 =>
      Finsupp.lsum ℤ fun v =>
        LinearMap.toSpanSingleton ℤ _ (affCone (bary v) k (affSd m k (affBd m k (Finsupp.single v 1))))

@[simp]
lemma affSd_zero {m : ℕ} (c : AffChain m 0) : affSd m 0 c = c := rfl

lemma affSd_succ_single {m k : ℕ} (v : AffSimplex m (k + 1)) :
    affSd m (k + 1) (Finsupp.single v 1) =
      affCone (bary v) k (affSd m k (affBd m k (Finsupp.single v 1))) := by
  simp [affSd]

lemma affBd_affSd (m : ℕ) : ∀ k (c : AffChain m (k + 1)),
    affBd m k (affSd m (k + 1) c) = affSd m k (affBd m k c) := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affSd_zero, affBd_single, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        map_add, map_neg, affBd_affCone_zero]
      abel
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affBd_affCone_succ, ih]
      have h0 : affBd m k (affBd m (k + 1) (Finsupp.single v 1)) = 0 :=
        LinearMap.congr_fun (affBd_comp_affBd m k) (Finsupp.single v 1)
      rw [h0, map_zero, map_zero, sub_zero]

noncomputable def affH (m : ℕ) : ∀ k, AffChain m k →ₗ[ℤ] AffChain m (k + 1)
  | 0 => 0
  | k + 1 =>
      Finsupp.lsum ℤ fun v =>
        LinearMap.toSpanSingleton ℤ _
          (affCone (bary v) (k + 1)
            (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
              affH m k (affBd m k (Finsupp.single v 1))))

@[simp]
lemma affH_zero {m : ℕ} (c : AffChain m 0) : affH m 0 c = 0 := rfl

lemma affH_succ_single {m k : ℕ} (v : AffSimplex m (k + 1)) :
    affH m (k + 1) (Finsupp.single v 1) =
      affCone (bary v) (k + 1)
        (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
          affH m k (affBd m k (Finsupp.single v 1))) := by
  simp [affH]

lemma affBd_affH_succ (m : ℕ) : ∀ k (c : AffChain m (k + 1)),
    affBd m (k + 1) (affH m (k + 1) c) + affH m k (affBd m k c) =
      c - affSd m (k + 1) c := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc (affBd m 1 (affH m 1 x) + affBd m 1 (affH m 1 y)) +
            (affH m 0 (affBd m 0 x) + affH m 0 (affBd m 0 y))
          = (affBd m 1 (affH m 1 x) + affH m 0 (affBd m 0 x)) +
            (affBd m 1 (affH m 1 y) + affH m 0 (affBd m 0 y)) := by abel
        _ = (x - affSd m 1 x) + (y - affSd m 1 y) := by rw [hx, hy]
        _ = (x + y) - (affSd m 1 x + affSd m 1 y) := by abel
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      rw [affH_succ_single, affH_zero, sub_zero, add_zero, affBd_affCone_succ,
        map_sub, affBd_affSd, affSd_zero, sub_self, map_zero, sub_zero]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc (affBd m (k + 2) (affH m (k + 2) x) + affBd m (k + 2) (affH m (k + 2) y)) +
            (affH m (k + 1) (affBd m (k + 1) x) + affH m (k + 1) (affBd m (k + 1) y))
          = (affBd m (k + 2) (affH m (k + 2) x) + affH m (k + 1) (affBd m (k + 1) x)) +
            (affBd m (k + 2) (affH m (k + 2) y) + affH m (k + 1) (affBd m (k + 1) y)) := by abel
        _ = (x - affSd m (k + 2) x) + (y - affSd m (k + 2) y) := by rw [hx, hy]
        _ = (x + y) - (affSd m (k + 2) x + affSd m (k + 2) y) := by abel
    | single v r =>
      have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
      rw [h1]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      rw [affH_succ_single, affBd_affCone_succ]
      have hbd0 : affBd m k (affBd m (k + 1) (Finsupp.single v 1)) = 0 :=
        LinearMap.congr_fun (affBd_comp_affBd m k) (Finsupp.single v 1)
      have hih := ih (affBd m (k + 1) (Finsupp.single v 1))
      rw [hbd0, map_zero, add_zero] at hih
      have hinner : affBd m (k + 1)
          (Finsupp.single v 1 - affSd m (k + 2) (Finsupp.single v 1) -
            affH m (k + 1) (affBd m (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBd_affSd, hih]
        abel
      rw [hinner, map_zero, sub_zero]
      abel

/-! ### Affine evaluation and naturality -/

noncomputable def affEval {m k : ℕ} (v : AffSimplex m k) (t : Δ k) : Δ m :=
  ⟨fun j => ∑ i : Fin (k + 1), t.1 i * (v i).1 j,
    ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j),
     by
      rw [Finset.sum_comm]
      have : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), t.1 i * (v i).1 j = t.1 i := fun i => by
        rw [← Finset.mul_sum, (v i).2.2, mul_one]
      simp [this, t.2.2]⟩⟩

lemma continuous_affEval {m k : ℕ} (v : AffSimplex m k) : Continuous (affEval v) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

noncomputable def affEvalHom {m k : ℕ} (v : AffSimplex m k) : C(Δ k, Δ m) :=
  ⟨affEval v, continuous_affEval v⟩

lemma affEval_comp {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l) (t : Δ l) :
    affEval v (affEval w t) = affEval (fun r => affEval v (w r)) t := by
  apply Subtype.ext
  funext j
  change ∑ i : Fin (k + 1), (∑ r : Fin (l + 1), t.1 r * (w r).1 i) * (v i).1 j =
      ∑ r : Fin (l + 1), t.1 r * (∑ i : Fin (k + 1), (w r).1 i * (v i).1 j)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

lemma affEval_bary {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l) :
    affEval v (bary w) = bary (fun r => affEval v (w r)) := by
  apply Subtype.ext
  funext j
  change ∑ i : Fin (k + 1), (((l + 1 : ℝ)⁻¹) * ∑ r : Fin (l + 1), (w r).1 i) * (v i).1 j =
      ((l + 1 : ℝ)⁻¹) * ∑ r : Fin (l + 1), ∑ i : Fin (k + 1), (w r).1 i * (v i).1 j
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

noncomputable def affMapChain {m k : ℕ} (v : AffSimplex m k) (l : ℕ) :
    AffChain k l →ₗ[ℤ] AffChain m l :=
  Finsupp.lmapDomain ℤ ℤ (fun w : AffSimplex k l => fun r => affEval v (w r))

@[simp]
lemma affMapChain_single {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l) (r : ℤ) :
    affMapChain v l (Finsupp.single w r) = Finsupp.single (fun x => affEval v (w x)) r := by
  simp [affMapChain]

lemma affMapChain_affBd {m k l : ℕ} (v : AffSimplex m k) (c : AffChain k (l + 1)) :
    affMapChain v l (affBd k l c) = affBd m l (affMapChain v (l + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
    rw [h1]
    simp only [map_zsmul]
    congr 1
    simp [affBd_single, map_sum, affFace, Function.comp_def]

lemma affMapChain_affCone {m k l : ℕ} (v : AffSimplex m k) (b : Δ k) (c : AffChain k l) :
    affMapChain v (l + 1) (affCone b l c) = affCone (affEval v b) l (affMapChain v l c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
    rw [h1]
    simp only [map_zsmul]
    congr 1
    rw [affCone_single, affMapChain_single, affMapChain_single, affCone_single]
    congr 1
    funext x
    refine Fin.cases ?_ ?_ x <;> simp

lemma affMapChain_affSd {m k : ℕ} (v : AffSimplex m k) :
    ∀ l (c : AffChain k l), affMapChain v l (affSd k l c) = affSd m l (affMapChain v l c) := by
  intro l
  induction l with
  | zero => intro c; simp
  | succ l ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single w r =>
      have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
      rw [h1]
      simp only [map_zsmul]
      congr 1
      rw [affSd_succ_single, affMapChain_single, affSd_succ_single,
        affMapChain_affCone, ih, affMapChain_affBd, affMapChain_single, affEval_bary]

lemma affMapChain_affH {m k : ℕ} (v : AffSimplex m k) :
    ∀ l (c : AffChain k l), affMapChain v (l + 1) (affH k l c) = affH m l (affMapChain v l c) := by
  intro l
  induction l with
  | zero => intro c; simp
  | succ l ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single w r =>
      have h1 : Finsupp.single w r = r • Finsupp.single w 1 := by simp
      rw [h1]
      simp only [map_zsmul]
      congr 1
      rw [affH_succ_single, affMapChain_single, affH_succ_single, affMapChain_affCone,
        affEval_bary]
      congr 1
      rw [map_sub, map_sub, affMapChain_single, affMapChain_affSd, ih, affMapChain_affBd,
        affMapChain_single]

/-! ### Mesh shrinking for barycentric subdivision -/

def affDiam {m k : ℕ} (v : AffSimplex m k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2)

lemma dist_le_affDiam {m k : ℕ} (v : AffSimplex m k) (i j : Fin (k + 1)) :
    dist (v i) (v j) ≤ affDiam v :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

lemma affDiam_nonneg {m k : ℕ} (v : AffSimplex m k) : 0 ≤ affDiam v :=
  le_trans dist_nonneg (dist_le_affDiam v 0 0)

lemma affDiam_le_iff {m k : ℕ} (v : AffSimplex m k) {r : ℝ} :
    affDiam v ≤ r ↔ ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ r := by
  simp [affDiam, Finset.sup'_le_iff]

lemma affDiam_affFace_le {m k : ℕ} (i : Fin (k + 2)) (v : AffSimplex m (k + 1)) :
    affDiam (affFace i v) ≤ affDiam v := by
  rw [affDiam_le_iff]
  intro a b
  exact dist_le_affDiam v _ _

lemma dist_bary_vertex_le {m k : ℕ} (v : AffSimplex m (k + 1)) (s : Fin (k + 2)) :
    dist (bary v) (v s) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v := by
  have hnonneg : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
    mul_nonneg (by positivity) (affDiam_nonneg v)
  rw [Subtype.dist_eq, dist_pi_le_iff hnonneg]
  intro a
  rw [Real.dist_eq]
  have hdiff : (bary v).1 a - (v s).1 a =
      ((k + 2 : ℝ)⁻¹) * ∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a) := by
    simp only [bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hpos : (k + 2 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hsum_le : |∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a)| ≤ (k + 1 : ℝ) * affDiam v := by
    calc |∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a)|
        = |∑ t ∈ Finset.univ.erase s, ((v t).1 a - (v s).1 a)| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), sub_self, zero_add]
      _ ≤ ∑ t ∈ Finset.univ.erase s, |(v t).1 a - (v s).1 a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.univ.erase s, affDiam v := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hd := dist_le_affDiam v t s
          rw [Subtype.dist_eq, dist_pi_le_iff (affDiam_nonneg v)] at hd
          simpa [Real.dist_eq] using hd a
      _ = (k + 1 : ℝ) * affDiam v := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ s)]
  calc ((k + 2 : ℝ)⁻¹) * |∑ t : Fin (k + 2), ((v t).1 a - (v s).1 a)|
      ≤ ((k + 2 : ℝ)⁻¹) * ((k + 1 : ℝ) * affDiam v) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity))
    _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v := by ring

lemma dist_le_of_mem_convexHull {m k : ℕ} (v : AffSimplex m k) (x : Δ m) {r : ℝ}
    (hvert : ∀ i : Fin (k + 1), dist x (v i) ≤ r) {y : Δ m}
    (hy : y.1 ∈ convexHull ℝ (Set.range fun i => (v i).1)) :
    dist x y ≤ r := by
  have hball : convexHull ℝ (Set.range fun i => (v i).1) ⊆ Metric.closedBall x.1 r := by
    refine convexHull_min ?_ (convex_closedBall x.1 r)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    simpa [Subtype.dist_eq] using hvert i
  rw [Subtype.dist_eq, dist_comm]
  exact Metric.mem_closedBall.mp (hball hy)

lemma bary_mem_convexHull {m k : ℕ} (v : AffSimplex m k) :
    (bary v).1 ∈ convexHull ℝ (Set.range fun i => (v i).1) := by
  have hpos : (0 : ℝ) < ∑ _i : Fin (k + 1), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    positivity
  have hcm := Finset.univ.centerMass_mem_convexHull (R := ℝ)
    (w := fun _ : Fin (k + 1) => (1 : ℝ)) (z := fun i => (v i).1)
    (fun _ _ => zero_le_one) hpos (fun i _ => Set.mem_range_self i)
  convert hcm using 1
  funext a
  simp [bary, Finset.centerMass, Finset.sum_apply]

lemma support_finset_sum_subset {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) [DecidableEq α] :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union_right ih)

lemma affSd_support_mesh (m : ℕ) :
    ∀ k (v : AffSimplex m k) (w : AffSimplex m k),
      w ∈ (affSd m k (Finsupp.single v 1)).support →
        (∀ i : Fin (k + 1), (w i).1 ∈ convexHull ℝ (Set.range fun j => (v j).1)) ∧
        affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam v := by
  classical
  intro k
  induction k with
  | zero =>
    intro v w hw
    rw [affSd_zero, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw
    refine ⟨fun i => subset_convexHull _ _ (Set.mem_range_self i), ?_⟩
    rw [affDiam_le_iff]
    intro i j
    fin_cases i; fin_cases j
    simp
  | succ k ih =>
    intro v w hw
    rw [affSd_succ_single, affBd_single, map_sum, map_sum] at hw
    have hmem := Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hw)
    rcases hmem with ⟨r, _, hwr⟩
    simp only [map_zsmul] at hwr
    have hwr' := Finsupp.support_smul hwr
    have hcone_supp : ∀ c : AffChain m k, w ∈ (affCone (bary v) k c).support →
        ∃ w' ∈ c.support, w = Fin.cons (bary v) w' := by
      intro c hc
      have hc' : c = ∑ x ∈ c.support, Finsupp.single x (c x) := (Finsupp.sum_single c).symm
      rw [hc', map_sum] at hc
      rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hc) with ⟨w', hw', hww'⟩
      rw [affCone_single] at hww'
      have hcw' : c w' ≠ 0 := Finsupp.mem_support_iff.mp hw'
      rw [Finsupp.support_single_ne_zero _ hcw', Finset.mem_singleton] at hww'
      exact ⟨w', hw', hww'⟩
    rcases hcone_supp _ hwr' with ⟨w', hw', rfl⟩
    rcases ih (affFace r v) w' hw' with ⟨hconv', hdiam'⟩
    have hsub : convexHull ℝ (Set.range fun j => (affFace r v j).1) ⊆
        convexHull ℝ (Set.range fun j => (v j).1) :=
      convexHull_mono (by rintro _ ⟨j, rfl⟩; exact Set.mem_range_self (r.succAbove j))
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ i
      · exact bary_mem_convexHull v
      · intro i'
        exact hsub (hconv' i')
    · rw [affDiam_le_iff]
      intro i j
      have hnonneg : 0 ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
        mul_nonneg (by positivity) (affDiam_nonneg v)
      have hratio : ((k : ℝ) / (k + 1 : ℝ)) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hcast : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = (k + 1 : ℝ) / (k + 2 : ℝ) := by
        push_cast; ring
      rw [hcast]
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simpa using hnonneg
      · intro j'
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact dist_le_of_mem_convexHull v (bary v)
          (fun s => dist_bary_vertex_le v s) (hsub (hconv' j'))
      · intro i'
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm]
        exact dist_le_of_mem_convexHull v (bary v)
          (fun s => dist_bary_vertex_le v s) (hsub (hconv' i'))
      · intro i' j'
        simp only [Fin.cons_succ]
        calc dist (w' j') (w' i') ≤ affDiam w' := dist_le_affDiam w' j' i'
          _ ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam (affFace r v) := hdiam'
          _ ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
            mul_le_mul hratio (affDiam_affFace_le r v) (affDiam_nonneg _) (by positivity)

lemma affSd_iter_diam (m k : ℕ) :
    ∀ M (v : AffSimplex m k) (w : AffSimplex m k),
      w ∈ ((affSd m k)^[M] (Finsupp.single v 1)).support →
        affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ M * affDiam v := by
  classical
  intro M
  induction M with
  | zero =>
    intro v w hw
    simp only [Function.iterate_zero, id_eq, Finsupp.support_single_ne_zero _ one_ne_zero,
      Finset.mem_singleton] at hw
    subst hw
    simp
  | succ M ih =>
    intro v w hw
    rw [Function.iterate_succ_apply'] at hw
    set c := (affSd m k)^[M] (Finsupp.single v 1)
    have hc : c = ∑ u ∈ c.support, (c u) • Finsupp.single u 1 := by
      conv_lhs => rw [← Finsupp.sum_single c]
      refine Finset.sum_congr rfl fun u _ => by simp
    rw [hc, map_sum] at hw
    rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hw) with ⟨u, hu, hwu⟩
    rw [map_zsmul] at hwu
    have hwu' := Finsupp.support_smul hwu
    have hstep := (affSd_support_mesh m k u w hwu').2
    have hprev := ih v u hu
    calc affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam u := hstep
      _ ≤ ((k : ℝ) / (k + 1 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ M * affDiam v) :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = ((k : ℝ) / (k + 1 : ℝ)) ^ (M + 1) * affDiam v := by ring

lemma affEval_dist_le_affDiam {m k : ℕ} (v : AffSimplex m k) (t₁ t₂ : Δ k) :
    dist (affEval v t₁) (affEval v t₂) ≤ affDiam v := by
  have h1 : (affEval v t₁).1 ∈ convexHull ℝ (Set.range fun i => (v i).1) := by
    have hcm := Finset.univ.centerMass_mem_convexHull (R := ℝ)
      (w := fun i : Fin (k + 1) => t₁.1 i) (z := fun i => (v i).1)
      (fun i _ => t₁.2.1 i) (by rw [t₁.2.2]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    convert hcm using 1
    funext a
    simp [affEval, Finset.centerMass, t₁.2.2, Finset.sum_apply]
  have h2 : (affEval v t₂).1 ∈ convexHull ℝ (Set.range fun i => (v i).1) := by
    have hcm := Finset.univ.centerMass_mem_convexHull (R := ℝ)
      (w := fun i : Fin (k + 1) => t₂.1 i) (z := fun i => (v i).1)
      (fun i _ => t₂.2.1 i) (by rw [t₂.2.2]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    convert hcm using 1
    funext a
    simp [affEval, Finset.centerMass, t₂.2.2, Finset.sum_apply]
  refine dist_le_of_mem_convexHull v (affEval v t₁) (fun j => ?_) h2
  rw [dist_comm]
  exact dist_le_of_mem_convexHull v (v j) (fun i => dist_le_affDiam v j i) h1

/-! ## Part 2: Singular chain subdivision and open-cover splitting -/

abbrev ZModCat : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

noncomputable abbrev singC (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex ZModCat

noncomputable abbrev singCMap {X Y : TopCat.{0}} (f : X ⟶ Y) : singC X ⟶ singC Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) ZModCat

noncomputable abbrev singH (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj ZModCat

noncomputable def simpEquiv (X : TopCat.{0}) (k : ℕ) :
    (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk k)) ≃ C(Δ k, X) :=
  TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk k))

noncomputable def iotaAff (k : ℕ) : AffSimplex k k :=
  fun i => stdSimplex.vertex i

lemma affEval_iotaAff {k : ℕ} (t : Δ k) : affEval (iotaAff k) t = t := by
  apply Subtype.ext
  funext j
  change ∑ i : Fin (k + 1), t.1 i * ((Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) j) = t.1 j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

lemma affEval_affFace_iotaAff {k : ℕ} (i : Fin (k + 2)) (t : Δ k) :
    affEval (affFace i (iotaAff (k + 1))) t = stdSimplex.map i.succAbove t := by
  apply Subtype.ext
  funext a
  change ∑ j : Fin (k + 1), t.1 j * ((Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 2) → ℝ) a) =
      (FunOnFinite.linearMap ℝ ℝ i.succAbove t.1) a
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.succAbove j = a
  · simp [h]
  · simp [Pi.single_eq_of_ne (Ne.symm h), h]

lemma simpEquiv_delta (X : TopCat.{0}) (k : ℕ) (i : Fin (k + 2))
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk (k + 1)))) :
    simpEquiv X k ((TopCat.toSSet.obj X).δ i σ) =
      (simpEquiv X (k + 1) σ).comp (affEvalHom (affFace i (iotaAff (k + 1)))) := by
  ext t
  let f : SimplexCategory.toTop.{0}.obj (SimplexCategory.mk (k + 1)) ⟶ X := σ.down
  change (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) ≫ f) (ULift.up t) =
      f (ULift.up (affEval (affFace i (iotaAff (k + 1))) t))
  change f (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (ULift.up t)) = _
  congr 1
  apply ULift.ext
  rw [affEval_affFace_iotaAff]
  rfl

lemma simpEquiv_map {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk k))) :
    simpEquiv Y k ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk k)) σ) =
      f.hom.comp (simpEquiv X k σ) := by
  ext t
  rfl

/-- Concrete Finsupp representation of the singular k-chains of X. -/
noncomputable def chainIso (X : TopCat.{0}) (k : ℕ) :
    (singC X).X k ≅ ModuleCat.of ℤ (C(Δ k, X) →₀ ℤ) where
  hom := ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).desc
    (Cofan.mk (ModuleCat.of ℤ (C(Δ k, X) →₀ ℤ)) fun σ =>
      ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k σ)))
  inv := ModuleCat.ofHom (Finsupp.linearCombination ℤ fun σ : C(Δ k, X) =>
    ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm σ)) (1 : ℤ))
  hom_inv_id := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hfac : (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫
        ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).desc
          (Cofan.mk (ModuleCat.of ℤ (C(Δ k, X) →₀ ℤ)) fun τ =>
            ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k τ))) =
        ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k σ)) :=
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).fac _ ⟨σ⟩
    have happ := ConcreteCategory.congr_hom hfac (1 : ℤ)
    change (Finsupp.linearCombination ℤ fun τ : C(Δ k, X) =>
        ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm τ)) (1 : ℤ))
      ((((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ) ≫
        ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).desc
          (Cofan.mk (ModuleCat.of ℤ (C(Δ k, X) →₀ ℤ)) fun τ =>
            ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k τ)))) (1 : ℤ)) =
      ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ) (1 : ℤ)
    rw [happ]
    change (Finsupp.linearCombination ℤ fun τ : C(Δ k, X) =>
        ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm τ)) (1 : ℤ))
      (Finsupp.single (simpEquiv X k σ) (1 : ℤ)) = _
    rw [Finsupp.linearCombination_single]
    exact (@one_smul ℤ _ _ (((TopCat.toSSet.obj X).chainComplex ZModCat).X k).isModule.toMulAction _).trans
      (by simp)
  inv_hom_id := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    let descHom : (singC X).X k ⟶ ModuleCat.of ℤ (C(Δ k, X) →₀ ℤ) :=
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).desc
        (Cofan.mk (ModuleCat.of ℤ (C(Δ k, X) →₀ ℤ)) fun τ =>
          ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k τ)))
    change descHom
      ((Finsupp.linearCombination ℤ fun τ : C(Δ k, X) =>
        ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm τ)) (1 : ℤ))
        (Finsupp.single σ (1 : ℤ))) = Finsupp.single σ (1 : ℤ)
    rw [Finsupp.linearCombination_single]
    have hfac : (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm σ) ≫
        descHom = ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k ((simpEquiv X k).symm σ))) :=
      ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).fac _ ⟨(simpEquiv X k).symm σ⟩
    have happ := ConcreteCategory.congr_hom hfac (1 : ℤ)
    exact (congr_arg descHom
      (@one_smul ℤ _ _ (((TopCat.toSSet.obj X).chainComplex ZModCat).X k).isModule.toMulAction _)).trans
      (by simpa using happ)

lemma chainIso_hom_ι (X : TopCat.{0}) (k : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk k))) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (chainIso X k).hom =
      ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k σ)) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan ZModCat k).fac _ ⟨σ⟩

lemma chainIso_inv_single (X : TopCat.{0}) (k : ℕ) (σ : C(Δ k, X)) :
    (chainIso X k).inv (Finsupp.single σ 1) =
      ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm σ)) 1 := by
  change (Finsupp.linearCombination ℤ fun τ : C(Δ k, X) =>
      ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((simpEquiv X k).symm τ)) (1 : ℤ))
    (Finsupp.single σ (1 : ℤ)) = _
  rw [Finsupp.linearCombination_single]
  exact @one_smul ℤ _ _ (((TopCat.toSSet.obj X).chainComplex ZModCat).X k).isModule.toMulAction _

noncomputable def singBdF (X : TopCat.{0}) (k : ℕ) :
    (C(Δ (k + 1), X) →₀ ℤ) →ₗ[ℤ] (C(Δ k, X) →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ =>
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) •
      Finsupp.lsingle (σ.comp (affEvalHom (affFace i (iotaAff (k + 1)))))

lemma singBdF_lmapDomain {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (c : C(Δ (k + 1), X) →₀ ℤ) :
    singBdF Y k (Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (k + 1), X) => f.hom.comp τ) c) =
      Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ k, X) => f.hom.comp τ) (singBdF X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single τ r =>
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, singBdF, Finsupp.lsum_single,
      LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lsingle_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ContinuousMap.comp_assoc]

lemma chainIso_d (X : TopCat.{0}) (k : ℕ) :
    (singC X).d (k + 1) k ≫ (chainIso X k).hom =
      (chainIso X (k + 1)).hom ≫ ModuleCat.ofHom (singBdF X k) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hd : (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (singC X).d (k + 1) k =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val •
        (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((TopCat.toSSet.obj X).δ i σ) :=
    SSet.ιChainComplex_d (X := TopCat.toSSet.obj X) (R := ZModCat) σ
  calc (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫
        ((singC X).d (k + 1) k ≫ (chainIso X k).hom)
      = ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (singC X).d (k + 1) k) ≫
          (chainIso X k).hom := (Category.assoc _ _ _).symm
    _ = (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val •
          (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) ((TopCat.toSSet.obj X).δ i σ)) ≫
          (chainIso X k).hom := by rw [hd]
    _ = ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) •
          ModuleCat.ofHom (Finsupp.lsingle ((simpEquiv X (k + 1) σ).comp
            (affEvalHom (affFace i (iotaAff (k + 1)))))) := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Preadditive.zsmul_comp, chainIso_hom_ι, simpEquiv_delta]
    _ = ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X (k + 1) σ)) ≫ ModuleCat.ofHom (singBdF X k) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp [singBdF]
    _ = ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (chainIso X (k + 1)).hom) ≫
          ModuleCat.ofHom (singBdF X k) := by rw [chainIso_hom_ι]
    _ = (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫
          ((chainIso X (k + 1)).hom ≫ ModuleCat.ofHom (singBdF X k)) := Category.assoc _ _ _

lemma chainIso_map {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    (singCMap f).f k ≫ (chainIso Y k).hom =
      (chainIso X k).hom ≫ ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ k, X) => f.hom.comp σ)) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hm : (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (singCMap f).f k =
      (TopCat.toSSet.obj Y).ιChainComplex (R := ZModCat)
        ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk k)) σ) :=
    SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
      (f := TopCat.toSSet.map f) (R := ZModCat) (n := k) σ
  calc (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫
        ((singCMap f).f k ≫ (chainIso Y k).hom)
      = ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (singCMap f).f k) ≫
          (chainIso Y k).hom := (Category.assoc _ _ _).symm
    _ = (TopCat.toSSet.obj Y).ιChainComplex (R := ZModCat)
          ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk k)) σ) ≫
          (chainIso Y k).hom := by rw [hm]
    _ = ModuleCat.ofHom (Finsupp.lsingle (f.hom.comp (simpEquiv X k σ))) := by
        rw [chainIso_hom_ι, simpEquiv_map]
    _ = ModuleCat.ofHom (Finsupp.lsingle (simpEquiv X k σ)) ≫
          ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ k, X) => f.hom.comp σ)) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp
    _ = ((TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫ (chainIso X k).hom) ≫
          ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ k, X) => f.hom.comp σ)) := by
        rw [chainIso_hom_ι]
    _ = (TopCat.toSSet.obj X).ιChainComplex (R := ZModCat) σ ≫
          ((chainIso X k).hom ≫ ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ k, X) => f.hom.comp σ))) :=
        Category.assoc _ _ _

/-- Push forward an affine chain in Δ m along a singular m-simplex σ : Δ m → X. -/
noncomputable def pushAff {X : TopCat.{0}} {m k : ℕ} (σ : C(Δ m, X)) :
    AffChain m k →ₗ[ℤ] (C(Δ k, X) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun v : AffSimplex m k => σ.comp (affEvalHom v))

@[simp]
lemma pushAff_single {X : TopCat.{0}} {m k : ℕ} (σ : C(Δ m, X)) (v : AffSimplex m k) (r : ℤ) :
    pushAff σ (Finsupp.single v r) = Finsupp.single (σ.comp (affEvalHom v)) r := by
  simp [pushAff]

lemma pushAff_affMapChain {X : TopCat.{0}} {m k l : ℕ} (σ : C(Δ m, X))
    (v : AffSimplex m k) (c : AffChain k l) :
    pushAff (σ.comp (affEvalHom v)) c = pushAff σ (affMapChain v l c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    simp only [pushAff_single, affMapChain_single]
    congr 1
    ext t
    simp [affEvalHom, affEval_comp]

lemma pushAff_affBd {X : TopCat.{0}} {m k : ℕ} (σ : C(Δ m, X)) (c : AffChain m (k + 1)) :
    pushAff σ (affBd m k c) = singBdF X k (pushAff σ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1]
    simp only [map_zsmul]
    congr 1
    rw [affBd_single, map_sum, pushAff_single]
    simp only [singBdF, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lsingle_apply, map_zsmul, pushAff_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext t
    change σ (affEval (affFace i v) t) =
      σ (affEval v (affEval (affFace i (iotaAff (k + 1))) t))
    congr 1
    rw [affEval_comp]
    congr 1
    funext j
    simp [affFace, affEval_iotaAff, iotaAff, affEval]
    apply Subtype.ext
    funext a
    change (v (i.succAbove j)).1 a =
      ∑ r : Fin (k + 2), ((Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 2) → ℝ) r) * (v r).1 a
    rw [Finset.sum_eq_single (i.succAbove j)]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Barycentric subdivision on Finsupp singular chains. -/
noncomputable def sdF (X : TopCat.{0}) (k : ℕ) :
    (C(Δ k, X) →₀ ℤ) →ₗ[ℤ] (C(Δ k, X) →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ =>
    LinearMap.toSpanSingleton ℤ _ (pushAff σ (affSd k k (Finsupp.single (iotaAff k) 1)))

@[simp]
lemma sdF_single (X : TopCat.{0}) (k : ℕ) (σ : C(Δ k, X)) :
    sdF X k (Finsupp.single σ 1) = pushAff σ (affSd k k (Finsupp.single (iotaAff k) 1)) := by
  simp [sdF]

lemma sdF_pushAff {X : TopCat.{0}} {m k : ℕ} (σ : C(Δ m, X)) (c : AffChain m k) :
    sdF X k (pushAff σ c) = pushAff σ (affSd m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1]
    simp only [map_zsmul]
    congr 1
    rw [pushAff_single, sdF_single, pushAff_affMapChain, affMapChain_affSd, affMapChain_single]
    congr 1
    congr 1
    congr 1
    funext j
    apply Subtype.ext
    funext a
    change ∑ i : Fin (k + 1), ((Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i) * (v i).1 a = (v j).1 a
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma sdF_iter_single (X : TopCat.{0}) (k : ℕ) :
    ∀ M (σ : C(Δ k, X)),
      (sdF X k)^[M] (Finsupp.single σ 1) =
        pushAff σ ((affSd k k)^[M] (Finsupp.single (iotaAff k) 1)) := by
  intro M
  induction M with
  | zero =>
    intro σ
    simp only [Function.iterate_zero, id_eq, pushAff_single]
    congr 1
    ext t
    simp [affEvalHom, affEval_iotaAff]
  | succ M ih =>
    intro σ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sdF_pushAff]

lemma singBdF_sdF (X : TopCat.{0}) (k : ℕ) (c : C(Δ (k + 1), X) →₀ ℤ) :
    singBdF X k (sdF X (k + 1) c) = sdF X k (singBdF X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [h1]
    simp only [map_zsmul]
    congr 1
    have hσ : Finsupp.single σ 1 = pushAff σ (Finsupp.single (iotaAff (k + 1)) 1) := by
      rw [pushAff_single]
      congr 1
      ext t
      simp [affEvalHom, affEval_iotaAff]
    conv_lhs => rw [hσ]
    conv_rhs => rw [hσ]
    rw [sdF_pushAff, ← pushAff_affBd, affBd_affSd, ← pushAff_affBd, sdF_pushAff]

/-- Chain homotopy operator T on Finsupp singular chains. -/
noncomputable def hF (X : TopCat.{0}) (k : ℕ) :
    (C(Δ k, X) →₀ ℤ) →ₗ[ℤ] (C(Δ (k + 1), X) →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ =>
    LinearMap.toSpanSingleton ℤ _ (pushAff σ (affH k k (Finsupp.single (iotaAff k) 1)))

@[simp]
lemma hF_single (X : TopCat.{0}) (k : ℕ) (σ : C(Δ k, X)) :
    hF X k (Finsupp.single σ 1) = pushAff σ (affH k k (Finsupp.single (iotaAff k) 1)) := by
  simp [hF]

lemma hF_pushAff {X : TopCat.{0}} {m k : ℕ} (σ : C(Δ m, X)) (c : AffChain m k) :
    hF X k (pushAff σ c) = pushAff σ (affH m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    have h1 : Finsupp.single v r = r • Finsupp.single v 1 := by simp
    rw [h1]
    simp only [map_zsmul]
    congr 1
    rw [pushAff_single, hF_single, pushAff_affMapChain, affMapChain_affH, affMapChain_single]
    congr 1
    congr 1
    congr 1
    funext j
    apply Subtype.ext
    funext a
    change ∑ i : Fin (k + 1), ((Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i) * (v i).1 a = (v j).1 a
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma singBdF_hF_succ (X : TopCat.{0}) (k : ℕ) (c : C(Δ (k + 1), X) →₀ ℤ) :
    singBdF X (k + 1) (hF X (k + 1) c) + hF X k (singBdF X k c) = c - sdF X (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    calc (singBdF X (k + 1) (hF X (k + 1) x) + singBdF X (k + 1) (hF X (k + 1) y)) +
          (hF X k (singBdF X k x) + hF X k (singBdF X k y))
        = (singBdF X (k + 1) (hF X (k + 1) x) + hF X k (singBdF X k x)) +
          (singBdF X (k + 1) (hF X (k + 1) y) + hF X k (singBdF X k y)) := by abel
      _ = (x - sdF X (k + 1) x) + (y - sdF X (k + 1) y) := by rw [hx, hy]
      _ = (x + y) - (sdF X (k + 1) x + sdF X (k + 1) y) := by abel
  | single σ r =>
    have h1 : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [h1]
    simp only [map_zsmul, ← smul_add, ← smul_sub]
    congr 1
    have hσ : Finsupp.single σ 1 = pushAff σ (Finsupp.single (iotaAff (k + 1)) 1) := by
      rw [pushAff_single]
      congr 1
      ext t
      simp [affEvalHom, affEval_iotaAff]
    conv_lhs => rw [hσ]
    conv_rhs => rw [hσ]
    rw [hF_pushAff, ← pushAff_affBd, ← pushAff_affBd, hF_pushAff, sdF_pushAff,
      ← map_add, affBd_affH_succ, map_sub]

/-- Barycentric subdivision as a chain map on singC X. -/
noncomputable def sdChainMap (X : TopCat.{0}) : singC X ⟶ singC X where
  f k := (chainIso X k).hom ≫ ModuleCat.ofHom (sdF X k) ≫ (chainIso X k).inv
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    simp only [Category.assoc]
    apply (cancel_mono (chainIso X j).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [chainIso_d, ← Category.assoc (chainIso X (j + 1)).inv, Iso.inv_hom_id, Category.id_comp]
    rw [← Category.assoc ((singC X).d (j + 1) j), chainIso_d]
    simp only [Category.assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact singBdF_sdF X j c

/-- Chain homotopy from 𝟙 (singC X) to sdChainMap X. -/
noncomputable def sdHomotopy (X : TopCat.{0}) : Homotopy (𝟙 (singC X)) (sdChainMap X) where
  hom i j :=
    if h : i + 1 = j then
      (chainIso X i).hom ≫ ModuleCat.ofHom (hF X i) ≫ (chainIso X (i + 1)).inv ≫ eqToHom (by rw [h])
    else 0
  zero i j hij := by
    have h : ¬ (i + 1 = j) := by
      intro heq
      exact hij (by change i + 1 = j; exact heq)
    simp [h]
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (j' := 1) (by simp)]
      have h0 : hF X 0 = 0 := by
        refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
        simp [hF]
      simp only [HomologicalComplex.id_f, sdChainMap, zero_add, ↓reduceDIte, eqToHom_refl,
        Category.comp_id, h0, ModuleCat.ofHom_zero, comp_zero, zero_comp]
      have hsd0 : sdF X 0 = LinearMap.id := by
        refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdF, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, one_smul, affSd_zero, pushAff_single,
          LinearMap.id_apply]
        congr 1
        ext t
        simp [affEvalHom, affEval_iotaAff]
      rw [hsd0]
      change 𝟙 ((singC X).X 0) = (chainIso X 0).hom ≫ 𝟙 _ ≫ (chainIso X 0).inv
      simp
    | succ k =>
      rw [dNext_eq _ (i' := k) (by simp), prevD_eq _ (j' := k + 2) (by simp)]
      simp only [HomologicalComplex.id_f, sdChainMap, ↓reduceDIte, eqToHom_refl, Category.comp_id]
      apply (cancel_mono (chainIso X (k + 1)).hom).mp
      apply (cancel_epi (chainIso X (k + 1)).inv).mp
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Iso.inv_hom_id_assoc]
      have h1 : (chainIso X (k + 1)).inv ≫ (singC X).d (k + 1) k ≫ (chainIso X k).hom =
          ModuleCat.ofHom (singBdF X k) := by
        rw [chainIso_d, Iso.inv_hom_id_assoc]
      have h2 : (chainIso X (k + 1 + 1)).inv ≫ (singC X).d (k + 2) (k + 1) ≫ (chainIso X (k + 1)).hom =
          ModuleCat.ofHom (singBdF X (k + 1)) := by
        rw [chainIso_d, Iso.inv_hom_id_assoc]
      have h1' : (chainIso X (k + 1)).inv ≫ (singC X).d (k + 1) k ≫ (chainIso X k).hom ≫
          ModuleCat.ofHom (hF X k) = ModuleCat.ofHom (singBdF X k) ≫ ModuleCat.ofHom (hF X k) := by
        rw [← Category.assoc, ← Category.assoc, Category.assoc (chainIso X (k + 1)).inv, h1]
      rw [h1', h2, Category.id_comp, Iso.inv_hom_id]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_ofHom, ModuleCat.hom_id,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
      have h := singBdF_hF_succ X k c
      have h' : c = hF X k (singBdF X k c) + singBdF X (k + 1) (hF X (k + 1) c) + sdF X (k + 1) c := by
        rw [add_comm (hF X k _), h]; abel
      exact h'

def iterEnd {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | M + 1 => f ≫ iterEnd f M

lemma homologyMap_sdChainMap (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (sdChainMap X) n = 𝟙 _ :=
  ((sdHomotopy X).homologyMap_eq n).symm.trans (HomologicalComplex.homologyMap_id _ _)

lemma homologyMap_sdChainMap_pow (X : TopCat.{0}) (n : ℕ) :
    ∀ M : ℕ, HomologicalComplex.homologyMap (iterEnd (sdChainMap X) M) n = 𝟙 _ := by
  intro M
  induction M with
  | zero =>
    exact HomologicalComplex.homologyMap_id (singC X) n
  | succ M ih =>
    change HomologicalComplex.homologyMap (sdChainMap X ≫ iterEnd (sdChainMap X) M) n = 𝟙 _
    rw [HomologicalComplex.homologyMap_comp, homologyMap_sdChainMap, ih, Category.id_comp]

lemma chainIso_sdChainMap_pow (X : TopCat.{0}) (k : ℕ) :
    ∀ M (c : C(Δ k, X) →₀ ℤ),
      (chainIso X k).hom ((iterEnd (sdChainMap X) M).f k ((chainIso X k).inv c)) =
        (sdF X k)^[M] c := by
  intro M
  induction M with
  | zero =>
    intro c
    change (chainIso X k).hom ((chainIso X k).inv c) = c
    exact ConcreteCategory.congr_hom (chainIso X k).inv_hom_id c
  | succ M ih =>
    intro c
    change (chainIso X k).hom
      ((iterEnd (sdChainMap X) M).f k ((sdChainMap X).f k ((chainIso X k).inv c))) =
      (sdF X k)^[M + 1] c
    rw [Function.iterate_succ_apply]
    have h1 : (sdChainMap X).f k ((chainIso X k).inv c) = (chainIso X k).inv (sdF X k c) := by
      have h := ConcreteCategory.congr_hom (chainIso X k).inv_hom_id c
      simp [sdChainMap, h]
    rw [h1, ih]

/-- Open-cover smallness: for any finite linear combination of simplices in X covered by open U, V,
sufficiently many barycentric subdivisions land every simplex in U or in V. -/
lemma exists_iter_sdF_small {X : TopCat.{0}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (k : ℕ) (c : C(Δ k, X) →₀ ℤ) :
    ∃ M : ℕ, ∀ τ ∈ ((sdF X k)^[M] c).support,
      Set.range τ ⊆ U ∨ Set.range τ ⊆ V := by
  classical
  -- For each σ in c.support, get a Lebesgue number δ_σ > 0
  have hleb : ∀ σ : C(Δ k, X), ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set (Δ k), (∀ x ∈ s, ∀ y ∈ s, dist x y < δ) →
        σ '' s ⊆ U ∨ σ '' s ⊆ V := by
    intro σ
    let cov : Bool → Set (Δ k) := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
    have hopen : ∀ b : Bool, IsOpen (cov b) := fun b => by
      cases b
      · exact hV.preimage σ.continuous
      · exact hU.preimage σ.continuous
    have hcover : (Set.univ : Set (Δ k)) ⊆ ⋃ b : Bool, cov b := by
      intro x _
      have hx : σ x ∈ U ∪ V := by rw [hUV]; trivial
      rcases hx with hxU | hxV
      · exact Set.mem_iUnion.mpr ⟨true, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨false, hxV⟩
    rcases lebesgue_number_lemma_of_metric isCompact_univ hopen hcover with ⟨δ, hδpos, hδ⟩
    refine ⟨δ, hδpos, fun s hs => ?_⟩
    by_cases hne : s.Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      rcases hδ x₀ (Set.mem_univ x₀) with ⟨b, hb⟩
      have hsball : s ⊆ Metric.ball x₀ δ := fun y hy => by
        rw [Metric.mem_ball, dist_comm]
        exact hs x₀ hx₀ y hy
      cases b
      · right
        rintro _ ⟨y, hy, rfl⟩
        exact hb (hsball hy)
      · left
        rintro _ ⟨y, hy, rfl⟩
        exact hb (hsball hy)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      left
      simp [hne]
  choose δ hδpos hδ using hleb
  have hM_each : ∀ σ : C(Δ k, X), ∃ M : ℕ, ∀ m ≥ M,
      ((k : ℝ) / (k + 1 : ℝ)) ^ m < δ σ := by
    intro σ
    have hlt1 : (k : ℝ) / (k + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hnn : 0 ≤ (k : ℝ) / (k + 1 : ℝ) := by positivity
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1
    rw [Metric.tendsto_atTop] at htend
    rcases htend (δ σ) (hδpos σ) with ⟨M, hM⟩
    refine ⟨M, fun m hm => ?_⟩
    have := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hnn m)] at this
    exact this
  choose Mσ hMσ using hM_each
  let M : ℕ := c.support.sup Mσ
  refine ⟨M, fun τ hτ => ?_⟩
  have hc : c = ∑ σ ∈ c.support, (c σ) • Finsupp.single σ 1 := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun σ _ => by simp
  have hlin : (sdF X k)^[M] c = ∑ σ ∈ c.support, (c σ) • (sdF X k)^[M] (Finsupp.single σ 1) := by
    have hiter_map : ∀ N (a b : C(Δ k, X) →₀ ℤ), (sdF X k)^[N] (a + b) = (sdF X k)^[N] a + (sdF X k)^[N] b := by
      intro N; induction N with
      | zero => intro a b; rfl
      | succ N ih => intro a b; simp [Function.iterate_succ_apply', ih]
    have hiter_smul : ∀ N (r : ℤ) (a : C(Δ k, X) →₀ ℤ), (sdF X k)^[N] (r • a) = r • (sdF X k)^[N] a := by
      intro N; induction N with
      | zero => intro r a; rfl
      | succ N ih => intro r a; simp [Function.iterate_succ_apply', ih]
    have hiter_zero : ∀ N, (sdF X k)^[N] (0 : C(Δ k, X) →₀ ℤ) = 0 := by
      intro N; induction N with
      | zero => rfl
      | succ N ih => simp [Function.iterate_succ_apply', ih]
    conv_lhs => rw [hc]
    induction c.support using Finset.induction with
    | empty => simp [hiter_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hiter_map, hiter_smul, ih]
  rw [hlin] at hτ
  rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hτ) with ⟨σ, hσ, hτσ⟩
  have hτσ' := Finsupp.support_smul hτσ
  rw [sdF_iter_single] at hτσ'
  -- τ is in support of pushAff σ ((affSd k k)^[M] (single (iotaAff k) 1))
  set a := (affSd k k)^[M] (Finsupp.single (iotaAff k) 1)
  have ha_eq : a = ∑ w ∈ a.support, (a w) • Finsupp.single w 1 := by
    conv_lhs => rw [← Finsupp.sum_single a]
    refine Finset.sum_congr rfl fun w _ => by simp
  rw [ha_eq, map_sum] at hτσ'
  rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hτσ') with ⟨w, hw, hτw⟩
  rw [map_zsmul, pushAff_single] at hτw
  have hτw' := Finsupp.support_smul hτw
  rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hτw'
  subst hτw'
  have hdiam_iota : affDiam (iotaAff k) ≤ 1 := by
    rw [affDiam_le_iff]
    intro i j
    have hi : (iotaAff k i).1 ∈ stdSimplex ℝ (Fin (k + 1)) := (iotaAff k i).2
    have hj : (iotaAff k j).1 ∈ stdSimplex ℝ (Fin (k + 1)) := (iotaAff k j).2
    calc dist (iotaAff k i) (iotaAff k j)
        ≤ Metric.diam (stdSimplex ℝ (Fin (k + 1))) :=
          Metric.dist_le_diam_of_mem (bounded_stdSimplex _) hi hj
      _ ≤ 1 := diam_stdSimplex_le
  have hdiam_w : affDiam w < δ σ := by
    calc affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ M * affDiam (iotaAff k) :=
          affSd_iter_diam k k M (iotaAff k) w hw
      _ ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ M * 1 :=
          mul_le_mul_of_nonneg_left hdiam_iota (by positivity)
      _ = ((k : ℝ) / (k + 1 : ℝ)) ^ M := mul_one _
      _ < δ σ := hMσ σ M (Finset.le_sup (f := Mσ) hσ)
  have hrange : Set.range (σ.comp (affEvalHom w)) = σ '' (Set.range (affEval w)) := by
    ext y
    simp only [Set.mem_range, ContinuousMap.comp_apply, affEvalHom, ContinuousMap.coe_mk,
      Set.mem_image]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨affEval w t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  rw [hrange]
  refine hδ σ (Set.range (affEval w)) ?_
  rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
  exact lt_of_le_of_lt (affEval_dist_le_affDiam w t₁ t₂) hdiam_w

/-- Any constant map induces zero on H_n for n > 0. -/
lemma singH_map_const_eq_zero {X Y : TopCat.{0}} {n : ℕ} (hn : 0 < n) (y₀ : Y) :
    (singH n).map (TopCat.ofHom (ContinuousMap.const X y₀)) = 0 := by
  let p : TopCat.{0} := TopCat.of PUnit.{1}
  let f₁ : X ⟶ p := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let f₂ : p ⟶ Y := TopCat.ofHom (ContinuousMap.const p y₀)
  have hfac : TopCat.ofHom (ContinuousMap.const X y₀) = f₁ ≫ f₂ := by
    ext x; rfl
  rw [hfac, Functor.map_comp]
  have hzero : IsZero ((singH n).obj p) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n ZModCat p
      (Nat.ne_of_gt hn)
  rw [hzero.eq_of_tgt ((singH n).map f₁) 0, zero_comp]

lemma singH_map_eq_of_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y} (n : ℕ)
    (H : TopCat.Homotopy f g) :
    (singH n).map f = (singH n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor ZModCat n

lemma singH_map_eq_zero_of_nullhomotopic {X Y : TopCat.{0}} {f : X ⟶ Y} {n : ℕ} (hn : 0 < n)
    (y₀ : Y) (H : TopCat.Homotopy f (TopCat.ofHom (ContinuousMap.const X y₀))) :
    (singH n).map f = 0 := by
  rw [singH_map_eq_of_homotopy n H, singH_map_const_eq_zero hn y₀]

def IsAugCycle (Z : TopCat.{0}) : (m : ℕ) → (C(Δ m, Z) →₀ ℤ) → Prop
  | 0, b => b.sum (fun _ r => r) = 0
  | k + 1, b => singBdF Z k b = 0

/-- For a contractible space Z, every m-cycle (with augmentation 0 when m = 0) is a boundary. -/
lemma exists_boundary_of_contractible {Z : TopCat.{0}} (z₀ : Z)
    (H : TopCat.Homotopy (𝟙 Z) (TopCat.ofHom (ContinuousMap.const Z z₀)))
    (m : ℕ) (b : C(Δ m, Z) →₀ ℤ) (hcyc : IsAugCycle Z m b) :
    ∃ w : C(Δ (m + 1), Z) →₀ ℤ, singBdF Z m w = b := by
  let c₀ : Z ⟶ Z := TopCat.ofHom (ContinuousMap.const Z z₀)
  cases m with
  | zero =>
    -- Use the chain homotopy K : Homotopy (singCMap (𝟙 Z)) (singCMap c₀)
    let K : Homotopy (singCMap (𝟙 Z)) (singCMap c₀) := H.singularChainComplexFunctorObjMap ZModCat
    have hcomm := K.comm 0
    rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (j' := 1) (by simp), zero_add] at hcomm
    have hid_f : (singCMap (𝟙 Z)).f 0 = 𝟙 ((singC Z).X 0) := by
      simp [singCMap]
    rw [hid_f] at hcomm
    have happ := ConcreteCategory.congr_hom hcomm ((chainIso Z 0).inv b)
    have hconst0 : (chainIso Z 0).hom ((singCMap c₀).f 0 ((chainIso Z 0).inv b)) = 0 := by
      have hm := ConcreteCategory.congr_hom (chainIso_map c₀ 0) ((chainIso Z 0).inv b)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hm
      rw [hm]
      have hinv : (chainIso Z 0).hom ((chainIso Z 0).inv b) = b :=
        ConcreteCategory.congr_hom (chainIso Z 0).inv_hom_id b
      rw [hinv]
      let σ₀ : C(Δ 0, Z) := ContinuousMap.const (Δ 0) z₀
      have hmap : ∀ c : C(Δ 0, Z) →₀ ℤ,
          Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ 0, Z) => c₀.hom.comp σ) c =
            Finsupp.single σ₀ (c.sum fun _ r => r) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [map_add, hx, hy, Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.single_add]
        | single σ r =>
          simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            Finsupp.sum_single_index]
          congr 1
      rw [hmap b, hcyc, Finsupp.single_zero]
    let w : C(Δ 1, Z) →₀ ℤ := (chainIso Z 1).hom (K.hom 0 1 ((chainIso Z 0).inv b))
    refine ⟨w, ?_⟩
    have hd := ConcreteCategory.congr_hom (chainIso_d Z 0) (K.hom 0 1 ((chainIso Z 0).inv b))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hd
    rw [← hd]
    have h2 : (chainIso Z 0).hom ((chainIso Z 0).inv b) =
        (chainIso Z 0).hom ((singC Z).d 1 0 (K.hom 0 1 ((chainIso Z 0).inv b))) +
        (chainIso Z 0).hom ((singCMap c₀).f 0 ((chainIso Z 0).inv b)) := by
      have h1 := congr_arg (chainIso Z 0).hom happ
      simpa [map_add] using h1
    rw [hconst0, add_zero] at h2
    have hinv : (chainIso Z 0).hom ((chainIso Z 0).inv b) = b :=
      ConcreteCategory.congr_hom (chainIso Z 0).inv_hom_id b
    rw [hinv] at h2
    exact h2.symm
  | succ k =>
    have hH_zero : IsZero ((singH (k + 1)).obj Z) := by
      rw [IsZero.iff_id_eq_zero]
      have h1 : 𝟙 ((singH (k + 1)).obj Z) = (singH (k + 1)).map (𝟙 Z) := by simp
      rw [h1, singH_map_eq_zero_of_nullhomotopic (Nat.succ_pos k) z₀ H]
    let S := (singC Z).sc' (k + 2) (k + 1) k
    have hS_iso : (singH (k + 1)).obj Z ≅ S.homology :=
      (singC Z).homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)
    have hS_zero : IsZero S.homology := IsZero.of_iso hH_zero hS_iso.symm
    have hS_exact : S.Exact := (ShortComplex.exact_iff_isZero_homology S).mpr hS_zero
    have hsurj := (ShortComplex.exact_iff_surjective_moduleCatToCycles S).mp hS_exact
    let bz : (singC Z).X (k + 1) := (chainIso Z (k + 1)).inv b
    have hker : S.g bz = 0 := by
      change (singC Z).d (k + 1) k bz = 0
      apply (ModuleCat.mono_iff_injective (chainIso Z k).hom).mp inferInstance
      rw [map_zero]
      have hd := ConcreteCategory.congr_hom (chainIso_d Z k) bz
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hd
      rw [hd]
      have hinv : (chainIso Z (k + 1)).hom bz = b :=
        ConcreteCategory.congr_hom (chainIso Z (k + 1)).inv_hom_id b
      rw [hinv, hcyc]
    rcases hsurj ⟨bz, hker⟩ with ⟨wz, hwz⟩
    refine ⟨(chainIso Z (k + 2)).hom wz, ?_⟩
    have hwz' : (singC Z).d (k + 2) (k + 1) wz = bz := congr_arg Subtype.val hwz
    have hd := ConcreteCategory.congr_hom (chainIso_d Z (k + 1)) wz
    change (chainIso Z (k + 1)).hom ((singC Z).d (k + 2) (k + 1) wz) =
      singBdF Z (k + 1) ((chainIso Z (k + 2)).hom wz) at hd
    rw [← hd, hwz']
    exact ConcreteCategory.congr_hom (chainIso Z (k + 1)).inv_hom_id b

/-- Helper: lifting a Finsupp of simplices whose ranges lie in a subtype S. -/
lemma exists_lift_finsupp {X : TopCat.{0}} {S : Set X} (k : ℕ)
    (c : C(Δ k, X) →₀ ℤ) (hc : ∀ σ ∈ c.support, Set.range σ ⊆ S) :
    ∃ cS : C(Δ k, TopCat.of S) →₀ ℤ,
      Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ k, TopCat.of S) => (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩).hom.comp σ) cS = c := by
  classical
  let ι : C(Δ k, TopCat.of S) → C(Δ k, X) :=
    fun σ => (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩).hom.comp σ
  have hinj : Function.Injective ι := by
    intro σ₁ σ₂ h
    ext t
    exact congr_fun (congr_arg DFunLike.coe h) t
  have hlift : ∀ σ : C(Δ k, X), Set.range σ ⊆ S → ∃ σS : C(Δ k, TopCat.of S), ι σS = σ := by
    intro σ hσ
    refine ⟨⟨fun t => ⟨σ t, hσ (Set.mem_range_self t)⟩,
      Continuous.subtype_mk σ.continuous _⟩, ?_⟩
    ext t; rfl
  induction c using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add σ r c hσ hr ih =>
    have hsupp_eq : (Finsupp.single σ r + c).support = insert σ c.support := by
      ext x
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases hx : x = σ
      · subst hx
        have hzero : c x = 0 := Finsupp.notMem_support_iff.mp hσ
        simp [hzero, hr]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hx), hx]
    have hσS : Set.range σ ⊆ S := hc σ (by rw [hsupp_eq]; exact Finset.mem_insert_self _ _)
    have hcS : ∀ τ ∈ c.support, Set.range τ ⊆ S := fun τ hτ =>
      hc τ (by rw [hsupp_eq]; exact Finset.mem_insert_of_mem hτ)
    rcases hlift σ hσS with ⟨σS, hσS_eq⟩
    rcases ih hcS with ⟨cS, hcS_eq⟩
    refine ⟨Finsupp.single σS r + cS, ?_⟩
    rw [map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    change Finsupp.single (ι σS) r + _ = _
    rw [hσS_eq, hcS_eq]

/-- Pushing along an injective map preserves support ranges. -/
lemma support_mapDomain_subtype_range {X : TopCat.{0}} {S : Set X} (k : ℕ)
    (cS : C(Δ k, TopCat.of S) →₀ ℤ) :
    ∀ σ ∈ (Finsupp.lmapDomain ℤ ℤ
      (fun τ : C(Δ k, TopCat.of S) => (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩).hom.comp τ) cS).support,
      Set.range σ ⊆ S := by
  classical
  intro σ hσ
  have hmem := Finsupp.mapDomain_support hσ
  rcases Finset.mem_image.mp hmem with ⟨τ, _, rfl⟩
  rintro _ ⟨t, rfl⟩
  exact (τ t).2

lemma mapDomain_subtype_injective {X : TopCat.{0}} {S : Set X} (k : ℕ) :
    Function.Injective (Finsupp.lmapDomain ℤ ℤ
      (fun τ : C(Δ k, TopCat.of S) => (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩).hom.comp τ)) := by
  refine Finsupp.mapDomain_injective ?_
  intro τ₁ τ₂ h
  ext t
  exact congr_fun (congr_arg DFunLike.coe h) t

lemma singBdF_zero_sum {X : TopCat.{0}} (c : C(Δ 1, X) →₀ ℤ) :
    (singBdF X 0 c).sum (fun _ r => r) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (by simp) (by intros; rfl), hx, hy, add_zero]
  | single σ r =>
    simp only [singBdF, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lsingle_apply]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_neg_index (by simp)]
    simp

lemma singBdF_comp_singBdF (X : TopCat.{0}) (k : ℕ) (c : C(Δ (k + 2), X) →₀ ℤ) :
    singBdF X k (singBdF X (k + 1) c) = 0 := by
  have h4 : (chainIso X (k + 2)).hom ≫ ModuleCat.ofHom (singBdF X (k + 1)) ≫
      ModuleCat.ofHom (singBdF X k) = 0 := by
    rw [← Category.assoc, ← chainIso_d X (k + 1), Category.assoc, ← chainIso_d X k,
      ← Category.assoc, (singC X).d_comp_d (k + 2) (k + 1) k, zero_comp]
  have hdd := ConcreteCategory.congr_hom h4 ((chainIso X (k + 2)).inv c)
  have hinv := ConcreteCategory.congr_hom (chainIso X (k + 2)).inv_hom_id c
  simpa [hinv] using hdd

lemma lmapDomain_sum_eq {X Y : TopCat.{0}} (f : X ⟶ Y) (c : C(Δ 0, X) →₀ ℤ) :
    (Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ 0, X) => f.hom.comp τ) c).sum (fun _ r => r) =
      c.sum (fun _ r => r) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (by simp) (by intros; rfl),
      Finsupp.sum_add_index' (by simp) (by intros; rfl), hx, hy]
  | single τ r => simp

lemma lifted_boundary_is_cycle {X : TopCat.{0}} {S : Set X} (m : ℕ)
    (zU : C(Δ (m + 1), X) →₀ ℤ) (b : C(Δ m, TopCat.of S) →₀ ℤ)
    (hb : Finsupp.lmapDomain ℤ ℤ
      (fun τ : C(Δ m, TopCat.of S) =>
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of S ⟶ X).hom.comp τ) b =
      singBdF X m zU) :
    IsAugCycle (TopCat.of S) m b := by
  let iS : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  cases m with
  | zero =>
    change b.sum (fun _ r => r) = 0
    rw [← lmapDomain_sum_eq iS b, hb]
    exact singBdF_zero_sum zU
  | succ k =>
    change singBdF (TopCat.of S) k b = 0
    apply mapDomain_subtype_injective (S := S) k
    rw [map_zero, ← singBdF_lmapDomain iS k b, hb]
    exact singBdF_comp_singBdF X k zU

/-- Open-cover homology splitting theorem: if X = U ∪ V with U, V open, U ∩ V contractible,
and e₁, e₂ : X ⟶ X act as (id, const) on U and (const, id) on V up to homotopy,
then H_n(e₁) + H_n(e₂) = 𝟙 on H_n(X; ℤ) for every n > 0. -/
theorem singH_split_of_open_cover {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (hn : 0 < n)
    (x₀ : TopCat.of (U ∩ V : Set X))
    (hUV_contr : TopCat.Homotopy (𝟙 (TopCat.of (U ∩ V : Set X)))
      (TopCat.ofHom (ContinuousMap.const _ x₀)))
    (e₁ e₂ : X ⟶ X)
    (iU : TopCat.of U ⟶ X) (hiU : iU = TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (iV : TopCat.of V ⟶ X) (hiV : iV = TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (hU1 : TopCat.Homotopy (iU ≫ e₁) iU)
    (y₁ : X) (hU2 : TopCat.Homotopy (iU ≫ e₂) (TopCat.ofHom (ContinuousMap.const _ y₁)))
    (y₂ : X) (hV1 : TopCat.Homotopy (iV ≫ e₁) (TopCat.ofHom (ContinuousMap.const _ y₂)))
    (hV2 : TopCat.Homotopy (iV ≫ e₂) iV) :
    (singH n).map e₁ + (singH n).map e₂ = 𝟙 ((singH n).obj X) := by
  classical
  subst hiU; subst hiV
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  let UTop : TopCat.{0} := TopCat.of U
  let VTop : TopCat.{0} := TopCat.of V
  let UVTop : TopCat.{0} := TopCat.of (U ∩ V : Set X)
  let iU : UTop ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iV : VTop ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let jU : UVTop ⟶ UTop := TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
  let jV : UVTop ⟶ VTop := TopCat.ofHom ⟨fun x => ⟨x.1, x.2.2⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
  let iUV : UVTop ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hjUiU : jU ≫ iU = iUV := by ext x; rfl
  have hjViV : jV ≫ iV = iUV := by ext x; rfl
  -- To prove equality of morphisms out of homology, test after homologyπ
  apply (cancel_epi ((singC X).homologyπ (m + 1))).mp
  ext c
  -- c : (singC X).cycles (m + 1)
  let zC : (singC X).X (m + 1) := (singC X).iCycles (m + 1) c
  let zF : C(Δ (m + 1), X) →₀ ℤ := (chainIso X (m + 1)).hom zC
  -- Subdivide zF until every simplex maps into U or V
  rcases exists_iter_sdF_small hU hV hUV (m + 1) zF with ⟨M, hM⟩
  let sdM : singC X ⟶ singC X := iterEnd (sdChainMap X) M
  let c' : (singC X).cycles (m + 1) := HomologicalComplex.cyclesMap sdM (m + 1) c
  have hpi_eq : (singC X).homologyπ (m + 1) c' = (singC X).homologyπ (m + 1) c := by
    have hnat := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality sdM (m + 1)).symm c
    change (singC X).homologyπ (m + 1) c' =
      (HomologicalComplex.homologyMap sdM (m + 1)) ((singC X).homologyπ (m + 1) c) at hnat
    rw [hnat, homologyMap_sdChainMap_pow X (m + 1) M]
    rfl
  let z'C : (singC X).X (m + 1) := (singC X).iCycles (m + 1) c'
  let z'F : C(Δ (m + 1), X) →₀ ℤ := (chainIso X (m + 1)).hom z'C
  have hz'F_eq : z'F = (sdF X (m + 1))^[M] zF := by
    have hi : z'C = sdM.f (m + 1) zC :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i sdM (m + 1)) c
    have hzC_eq : (chainIso X (m + 1)).inv zF = zC :=
      ConcreteCategory.congr_hom (chainIso X (m + 1)).hom_inv_id zC
    rw [show z'F = (chainIso X (m + 1)).hom (sdM.f (m + 1) ((chainIso X (m + 1)).inv zF)) by
      rw [hzC_eq, ← hi]]
    exact chainIso_sdChainMap_pow X (m + 1) M zF
  have hz'F_cyc : singBdF X m z'F = 0 := by
    have hd := ConcreteCategory.congr_hom (chainIso_d X m) z'C
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hd
    rw [← hd]
    have h0 : (singC X).d (m + 1) m z'C = 0 :=
      ConcreteCategory.congr_hom ((singC X).iCycles_d (m + 1) m) c'
    rw [h0, map_zero]
  -- Split z'F into simplices inside U and the rest (inside V)
  let pU : C(Δ (m + 1), X) → Prop := fun τ => Set.range τ ⊆ U
  let zUF_X : C(Δ (m + 1), X) →₀ ℤ := z'F.filter pU
  let zVF_X : C(Δ (m + 1), X) →₀ ℤ := z'F.filter (fun τ => ¬ pU τ)
  have hsplit : zUF_X + zVF_X = z'F := Finsupp.filter_pos_add_filter_neg z'F pU
  have hzUF_supp : ∀ τ ∈ zUF_X.support, Set.range τ ⊆ U := fun τ hτ => by
    have hne : zUF_X τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
    rw [Finsupp.filter_apply] at hne
    by_cases h : pU τ
    · exact h
    · rw [if_neg h] at hne; exact (hne rfl).elim
  have hzVF_supp : ∀ τ ∈ zVF_X.support, Set.range τ ⊆ V := fun τ hτ => by
    have hne : zVF_X τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
    rw [Finsupp.filter_apply] at hne
    by_cases h : ¬ pU τ
    · rw [if_pos h] at hne
      have hsmall := hM τ (hz'F_eq ▸ Finsupp.mem_support_iff.mpr hne)
      exact hsmall.resolve_left h
    · rw [if_neg h] at hne; exact (hne rfl).elim
  rcases exists_lift_finsupp (S := U) (m + 1) zUF_X hzUF_supp with ⟨zUF, hzUF_eq⟩
  rcases exists_lift_finsupp (S := V) (m + 1) zVF_X hzVF_supp with ⟨zVF, hzVF_eq⟩
  -- Compute boundary in U ∩ V
  have hbd_eq : singBdF X m zUF_X = - singBdF X m zVF_X := by
    have h0 : singBdF X m zUF_X + singBdF X m zVF_X = 0 := by
      rw [← map_add, hsplit, hz'F_cyc]
    exact eq_neg_of_add_eq_zero_left h0
  have hbd_mapU : singBdF X m zUF_X =
      Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ m, UTop) => iU.hom.comp τ) (singBdF UTop m zUF) := by
    rw [← hzUF_eq]
    exact singBdF_lmapDomain iU m zUF
  have hbd_mapV : singBdF X m zVF_X =
      Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ m, VTop) => iV.hom.comp τ) (singBdF VTop m zVF) := by
    rw [← hzVF_eq]
    exact singBdF_lmapDomain iV m zVF
  have hbd_UV_supp : ∀ ρ ∈ (singBdF X m zUF_X).support, Set.range ρ ⊆ U ∩ V := by
    intro ρ hρ
    have hU' : Set.range ρ ⊆ U := by
      rw [hbd_mapU] at hρ
      exact support_mapDomain_subtype_range m (singBdF UTop m zUF) ρ hρ
    have hV' : Set.range ρ ⊆ V := by
      rw [hbd_eq, Finsupp.support_neg, hbd_mapV] at hρ
      exact support_mapDomain_subtype_range m (singBdF VTop m zVF) ρ hρ
    exact Set.subset_inter hU' hV'
  rcases exists_lift_finsupp (S := U ∩ V) m (singBdF X m zUF_X) hbd_UV_supp with ⟨bUV, hbUV_eq⟩
  have hbUV_cyc := lifted_boundary_is_cycle (S := U ∩ V) m zUF_X bUV hbUV_eq
  -- Get w in UVTop with ∂w = bUV
  rcases exists_boundary_of_contractible x₀ hUV_contr m bUV hbUV_cyc with ⟨wF, hwF⟩
  -- Form cycles in UTop and VTop
  let wC : (singC UVTop).X (m + 1) := (chainIso UVTop (m + 1)).inv wF
  let uC : (singC UTop).X (m + 1) := (chainIso UTop (m + 1)).inv zUF - (singCMap jU).f (m + 1) wC
  let vC : (singC VTop).X (m + 1) := (chainIso VTop (m + 1)).inv zVF + (singCMap jV).f (m + 1) wC
  have huC_cyc : (singC UTop).d (m + 1) m uC = 0 := by
    apply (ModuleCat.mono_iff_injective (chainIso UTop m).hom).mp inferInstance
    rw [map_zero]
    apply mapDomain_subtype_injective (S := U) m
    rw [map_zero]
    have hdU := ConcreteCategory.congr_hom (chainIso_d UTop m) uC
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hdU
    rw [hdU]
    have hmap_jU : (chainIso UTop (m + 1)).hom ((singCMap jU).f (m + 1) wC) =
        Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (m + 1), UVTop) => jU.hom.comp τ) wF := by
      have hm := ConcreteCategory.congr_hom (chainIso_map jU (m + 1)) wC
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hm
      rw [hm]
      congr 1
      exact ConcreteCategory.congr_hom (chainIso UVTop (m + 1)).inv_hom_id wF
    have huF : (chainIso UTop (m + 1)).hom uC =
        zUF - Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (m + 1), UVTop) => jU.hom.comp τ) wF := by
      rw [map_sub, hmap_jU]
      congr 1
      exact ConcreteCategory.congr_hom (chainIso UTop (m + 1)).inv_hom_id zUF
    rw [huF, map_sub, map_sub, ← hbd_mapU]
    have hpush_w : Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ m, UTop) => iU.hom.comp τ)
        (singBdF UTop m (Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (m + 1), UVTop) => jU.hom.comp τ) wF)) =
        Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ m, UVTop) => iUV.hom.comp τ) (singBdF UVTop m wF) := by
      rw [singBdF_lmapDomain jU m wF]
      change (Finsupp.lmapDomain ℤ ℤ (fun τ => iU.hom.comp τ)).comp
          (Finsupp.lmapDomain ℤ ℤ (fun τ => jU.hom.comp τ)) (singBdF UVTop m wF) = _
      rw [← Finsupp.lmapDomain_comp]
      rfl
    rw [hpush_w, hwF, hbUV_eq, sub_self]
  have hvC_cyc : (singC VTop).d (m + 1) m vC = 0 := by
    apply (ModuleCat.mono_iff_injective (chainIso VTop m).hom).mp inferInstance
    rw [map_zero]
    apply mapDomain_subtype_injective (S := V) m
    rw [map_zero]
    have hdV := ConcreteCategory.congr_hom (chainIso_d VTop m) vC
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hdV
    rw [hdV]
    have hmap_jV : (chainIso VTop (m + 1)).hom ((singCMap jV).f (m + 1) wC) =
        Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (m + 1), UVTop) => jV.hom.comp τ) wF := by
      have hm := ConcreteCategory.congr_hom (chainIso_map jV (m + 1)) wC
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hm
      rw [hm]
      congr 1
      exact ConcreteCategory.congr_hom (chainIso UVTop (m + 1)).inv_hom_id wF
    have hvF : (chainIso VTop (m + 1)).hom vC =
        zVF + Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (m + 1), UVTop) => jV.hom.comp τ) wF := by
      rw [map_add, hmap_jV]
      congr 1
      exact ConcreteCategory.congr_hom (chainIso VTop (m + 1)).inv_hom_id zVF
    rw [hvF, map_add, map_add, ← hbd_mapV]
    have hpush_w : Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ m, VTop) => iV.hom.comp τ)
        (singBdF VTop m (Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ (m + 1), UVTop) => jV.hom.comp τ) wF)) =
        Finsupp.lmapDomain ℤ ℤ (fun τ : C(Δ m, UVTop) => iUV.hom.comp τ) (singBdF UVTop m wF) := by
      rw [singBdF_lmapDomain jV m wF]
      change (Finsupp.lmapDomain ℤ ℤ (fun τ => iV.hom.comp τ)).comp
          (Finsupp.lmapDomain ℤ ℤ (fun τ => jV.hom.comp τ)) (singBdF UVTop m wF) = _
      rw [← Finsupp.lmapDomain_comp]
      rfl
    rw [hpush_w, hwF, hbUV_eq, hbd_eq, add_neg_cancel]
  -- Lift uC and vC to cycles via sc' (m + 2) (m + 1) m
  let SU := (singC UTop).sc' (m + 2) (m + 1) m
  let SV := (singC VTop).sc' (m + 2) (m + 1) m
  let cu : (singC UTop).cycles (m + 1) :=
    ((singC UTop).cyclesIsoSc' (m + 2) (m + 1) m (by simp) (by simp)).inv
      (SU.moduleCatCyclesIso.inv ⟨uC, huC_cyc⟩)
  let cv : (singC VTop).cycles (m + 1) :=
    ((singC VTop).cyclesIsoSc' (m + 2) (m + 1) m (by simp) (by simp)).inv
      (SV.moduleCatCyclesIso.inv ⟨vC, hvC_cyc⟩)
  have hicu : (singC UTop).iCycles (m + 1) cu = uC := by
    have h1 := ConcreteCategory.congr_hom
      ((singC UTop).cyclesIsoSc'_inv_iCycles (m + 2) (m + 1) m (by simp) (by simp))
      (SU.moduleCatCyclesIso.inv ⟨uC, huC_cyc⟩)
    have h2 := ConcreteCategory.congr_hom SU.moduleCatCyclesIso_inv_iCycles
      (⟨uC, huC_cyc⟩ : SU.moduleCatLeftHomologyData.K)
    exact h1.trans h2
  have hicv : (singC VTop).iCycles (m + 1) cv = vC := by
    have h1 := ConcreteCategory.congr_hom
      ((singC VTop).cyclesIsoSc'_inv_iCycles (m + 2) (m + 1) m (by simp) (by simp))
      (SV.moduleCatCyclesIso.inv ⟨vC, hvC_cyc⟩)
    have h2 := ConcreteCategory.congr_hom SV.moduleCatCyclesIso_inv_iCycles
      (⟨vC, hvC_cyc⟩ : SV.moduleCatLeftHomologyData.K)
    exact h1.trans h2
  -- Check that cyclesMap iU cu + cyclesMap iV cv = c'
  have hc'_eq : HomologicalComplex.cyclesMap (singCMap iU) (m + 1) cu +
      HomologicalComplex.cyclesMap (singCMap iV) (m + 1) cv = c' := by
    apply (ModuleCat.mono_iff_injective ((singC X).iCycles (m + 1))).mp inferInstance
    rw [map_add]
    have h1 : (singC X).iCycles (m + 1) (HomologicalComplex.cyclesMap (singCMap iU) (m + 1) cu) =
        (singCMap iU).f (m + 1) ((singC UTop).iCycles (m + 1) cu) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (singCMap iU) (m + 1)) cu
    have h2 : (singC X).iCycles (m + 1) (HomologicalComplex.cyclesMap (singCMap iV) (m + 1) cv) =
        (singCMap iV).f (m + 1) ((singC VTop).iCycles (m + 1) cv) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (singCMap iV) (m + 1)) cv
    rw [h1, h2, hicu, hicv]
    apply (ModuleCat.mono_iff_injective (chainIso X (m + 1)).hom).mp inferInstance
    rw [map_add]
    change (chainIso X (m + 1)).hom ((singCMap iU).f (m + 1) uC) +
        (chainIso X (m + 1)).hom ((singCMap iV).f (m + 1) vC) = z'F
    have hcompU : (singCMap iU).f (m + 1) ((singCMap jU).f (m + 1) wC) =
        (singCMap iUV).f (m + 1) wC := by
      have h := congr_arg (fun g : UVTop ⟶ X => ((singCMap g).f (m + 1)) wC) hjUiU
      simpa [singCMap] using h
    have hcompV : (singCMap iV).f (m + 1) ((singCMap jV).f (m + 1) wC) =
        (singCMap iUV).f (m + 1) wC := by
      have h := congr_arg (fun g : UVTop ⟶ X => ((singCMap g).f (m + 1)) wC) hjViV
      simpa [singCMap] using h
    have hmapU : (chainIso X (m + 1)).hom ((singCMap iU).f (m + 1) ((chainIso UTop (m + 1)).inv zUF)) =
        zUF_X := by
      have hm := ConcreteCategory.congr_hom (chainIso_map iU (m + 1)) ((chainIso UTop (m + 1)).inv zUF)
      change (chainIso X (m + 1)).hom ((singCMap iU).f (m + 1) ((chainIso UTop (m + 1)).inv zUF)) =
        Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ (m + 1), UTop) => iU.hom.comp σ)
          ((chainIso UTop (m + 1)).hom ((chainIso UTop (m + 1)).inv zUF)) at hm
      rw [hm]
      have hinv : (chainIso UTop (m + 1)).hom ((chainIso UTop (m + 1)).inv zUF) = zUF :=
        ConcreteCategory.congr_hom (chainIso UTop (m + 1)).inv_hom_id zUF
      rw [hinv, hzUF_eq]
    have hmapV : (chainIso X (m + 1)).hom ((singCMap iV).f (m + 1) ((chainIso VTop (m + 1)).inv zVF)) =
        zVF_X := by
      have hm := ConcreteCategory.congr_hom (chainIso_map iV (m + 1)) ((chainIso VTop (m + 1)).inv zVF)
      change (chainIso X (m + 1)).hom ((singCMap iV).f (m + 1) ((chainIso VTop (m + 1)).inv zVF)) =
        Finsupp.lmapDomain ℤ ℤ (fun σ : C(Δ (m + 1), VTop) => iV.hom.comp σ)
          ((chainIso VTop (m + 1)).hom ((chainIso VTop (m + 1)).inv zVF)) at hm
      rw [hm]
      have hinv : (chainIso VTop (m + 1)).hom ((chainIso VTop (m + 1)).inv zVF) = zVF :=
        ConcreteCategory.congr_hom (chainIso VTop (m + 1)).inv_hom_id zVF
      rw [hinv, hzVF_eq]
    simp only [uC, vC, map_sub, map_add, hcompU, hcompV, hmapU, hmapV]
    rw [← hsplit]
    abel
  -- Therefore homology class decomposes!
  let α : (singH (m + 1)).obj UTop := (singC UTop).homologyπ (m + 1) cu
  let β : (singH (m + 1)).obj VTop := (singC VTop).homologyπ (m + 1) cv
  have hclass : (singC X).homologyπ (m + 1) c =
      (singH (m + 1)).map iU α + (singH (m + 1)).map iV β := by
    rw [← hpi_eq, ← hc'_eq, map_add]
    have hnatU : (singC X).homologyπ (m + 1) (HomologicalComplex.cyclesMap (singCMap iU) (m + 1) cu) =
        (singH (m + 1)).map iU α :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (singCMap iU) (m + 1)).symm cu
    have hnatV : (singC X).homologyπ (m + 1) (HomologicalComplex.cyclesMap (singCMap iV) (m + 1) cv) =
        (singH (m + 1)).map iV β :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (singCMap iV) (m + 1)).symm cv
    rw [hnatU, hnatV]
    rfl
  -- Now evaluate (singH (m+1)).map e₁ + (singH (m+1)).map e₂ on homologyπ c
  change ((singH (m + 1)).map e₁ + (singH (m + 1)).map e₂) ((singC X).homologyπ (m + 1) c) =
      (singC X).homologyπ (m + 1) c
  rw [hclass]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add]
  have he1U : (singH (m + 1)).map e₁ ((singH (m + 1)).map iU α) = (singH (m + 1)).map iU α := by
    have h : (singH (m + 1)).map iU ≫ (singH (m + 1)).map e₁ = (singH (m + 1)).map iU := by
      rw [← Functor.map_comp]
      exact singH_map_eq_of_homotopy (m + 1) hU1
    exact ConcreteCategory.congr_hom h α
  have he2U : (singH (m + 1)).map e₂ ((singH (m + 1)).map iU α) = 0 := by
    have h : (singH (m + 1)).map iU ≫ (singH (m + 1)).map e₂ = 0 := by
      rw [← Functor.map_comp]
      exact singH_map_eq_zero_of_nullhomotopic (Nat.succ_pos m) y₁ hU2
    exact ConcreteCategory.congr_hom h α
  have he1V : (singH (m + 1)).map e₁ ((singH (m + 1)).map iV β) = 0 := by
    have h : (singH (m + 1)).map iV ≫ (singH (m + 1)).map e₁ = 0 := by
      rw [← Functor.map_comp]
      exact singH_map_eq_zero_of_nullhomotopic (Nat.succ_pos m) y₂ hV1
    exact ConcreteCategory.congr_hom h β
  have he2V : (singH (m + 1)).map e₂ ((singH (m + 1)).map iV β) = (singH (m + 1)).map iV β := by
    have h : (singH (m + 1)).map iV ≫ (singH (m + 1)).map e₂ = (singH (m + 1)).map iV := by
      rw [← Functor.map_comp]
      exact singH_map_eq_of_homotopy (m + 1) hV2
    exact ConcreteCategory.congr_hom h β
  rw [he1U, he2U, he1V, he2V]
  abel

/-! ## Part 3: Euclidean spheres, slide maps, and pearl necklaces -/

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev Sph (n : ℕ) : TopCat.{0} := TopCat.of (Metric.sphere (0 : Euc n) 1)

noncomputable def eLast (n : ℕ) : Euc n := EuclideanSpace.single (Fin.last n) 1

noncomputable def eZero (n : ℕ) : Euc n := EuclideanSpace.single (0 : Fin (n + 1)) 1

lemma norm_eLast (n : ℕ) : ‖eLast n‖ = 1 := by
  simp [eLast]

lemma norm_eZero (n : ℕ) : ‖eZero n‖ = 1 := by
  simp [eZero]

lemma eLast_apply (n : ℕ) (i : Fin (n + 1)) :
    eLast n i = if i = Fin.last n then 1 else 0 := by
  simp [eLast, EuclideanSpace.single_apply, eq_comm]

lemma eZero_apply (n : ℕ) (i : Fin (n + 1)) :
    eZero n i = if i = 0 then 1 else 0 := by
  simp [eZero, EuclideanSpace.single_apply, eq_comm]

lemma euc_norm_sq {n : ℕ} (x : Euc n) : ‖x‖ ^ 2 = ∑ i : Fin (n + 1), (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

lemma mem_sphere_iff_sum_sq {n : ℕ} (x : Euc n) :
    x ∈ Metric.sphere (0 : Euc n) 1 ↔ ∑ i : Fin (n + 1), (x i) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    rw [← euc_norm_sq, h, one_pow]
  · intro h
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [euc_norm_sq, h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq

lemma last_sq_le_one {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1) :
    (x (Fin.last n)) ^ 2 ≤ 1 := by
  rw [mem_sphere_iff_sum_sq] at hx
  rw [← hx]
  exact Finset.single_le_sum (f := fun i : Fin (n + 1) => (x i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (Fin.last n))

lemma last_mem_Icc {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1) :
    -1 ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ 1 := by
  have h := last_sq_le_one hx
  have habs : |x (Fin.last n)| ≤ 1 := by
    have : |x (Fin.last n)| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using h
    nlinarith [abs_nonneg (x (Fin.last n))]
  exact abs_le.mp habs

noncomputable def horiz (n : ℕ) (x : Euc n) : Euc n :=
  x - (x (Fin.last n)) • eLast n

lemma horiz_apply {n : ℕ} (x : Euc n) (i : Fin (n + 1)) :
    horiz n x i = if i = Fin.last n then 0 else x i := by
  simp only [horiz, PiLp.sub_apply, PiLp.smul_apply, eLast_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]; ring
  · ring

lemma horiz_norm_sq {n : ℕ} (x : Euc n) :
    ‖horiz n x‖ ^ 2 = ‖x‖ ^ 2 - (x (Fin.last n)) ^ 2 := by
  rw [euc_norm_sq, euc_norm_sq]
  have h1 : ∑ i : Fin (n + 1), (horiz n x i) ^ 2 =
      ∑ i ∈ Finset.univ.erase (Fin.last n), (x i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
    simp only [horiz_apply, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [h1]
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin (n + 1) => (x i) ^ 2)
    (Finset.mem_univ (Fin.last n))
  linarith

lemma horiz_norm_eq_sqrt {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1) :
    ‖horiz n x‖ = Real.sqrt (1 - (x (Fin.last n)) ^ 2) := by
  have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hsq : ‖horiz n x‖ ^ 2 = 1 - (x (Fin.last n)) ^ 2 := by
    rw [horiz_norm_sq, hnorm, one_pow]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma horiz_eq_zero_of_abs_last_eq_one {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1)
    (h1 : |x (Fin.last n)| = 1) : horiz n x = 0 := by
  rw [← norm_eq_zero, horiz_norm_eq_sqrt hx]
  have hsq : (x (Fin.last n)) ^ 2 = 1 := by
    rw [← sq_abs, h1, one_pow]
  rw [hsq, sub_self, Real.sqrt_zero]

lemma eq_smul_eLast_of_last_eq {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1)
    {c : ℝ} (hc : |c| = 1) (hlast : x (Fin.last n) = c) :
    x = c • eLast n := by
  have h0 : horiz n x = 0 := horiz_eq_zero_of_abs_last_eq_one hx (by rw [hlast, hc])
  unfold horiz at h0
  rw [hlast] at h0
  exact sub_eq_zero.mp h0

/-- General scaling vector: scales horizontal part of x by a / √(1 - x_last²) and sets height to b. -/
noncomputable def scaleVec (n : ℕ) (x : Euc n) (a b : ℝ) : Euc n :=
  (a / Real.sqrt (1 - (x (Fin.last n)) ^ 2)) • horiz n x + b • eLast n

lemma scaleVec_apply {n : ℕ} (x : Euc n) (a b : ℝ) (i : Fin (n + 1)) :
    scaleVec n x a b i =
      if i = Fin.last n then b else (a / Real.sqrt (1 - (x (Fin.last n)) ^ 2)) * x i := by
  simp only [scaleVec, PiLp.add_apply, PiLp.smul_apply, horiz_apply, eLast_apply, smul_eq_mul]
  split_ifs <;> ring

lemma scaleVec_last {n : ℕ} (x : Euc n) (a b : ℝ) :
    scaleVec n x a b (Fin.last n) = b := by
  simp [scaleVec_apply]

lemma scaleVec_sub_vert_norm_le {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ‖scaleVec n x a b - b • eLast n‖ ≤ a := by
  have hsub : scaleVec n x a b - b • eLast n =
      (a / Real.sqrt (1 - (x (Fin.last n)) ^ 2)) • horiz n x := by
    simp [scaleVec]
  rw [hsub, norm_smul, Real.norm_eq_abs, horiz_norm_eq_sqrt hx]
  by_cases hs : Real.sqrt (1 - (x (Fin.last n)) ^ 2) = 0
  · simp [hs, ha]
  · have hpos : 0 < Real.sqrt (1 - (x (Fin.last n)) ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    rw [abs_of_nonneg (div_nonneg ha hpos.le), div_mul_cancel₀ _ hs]

lemma scaleVec_mem_sphere {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1)
    {u : ℝ} (hu : u ^ 2 ≤ 1) (hpole : |x (Fin.last n)| = 1 → |u| = 1) :
    scaleVec n x (Real.sqrt (1 - u ^ 2)) u ∈ Metric.sphere (0 : Euc n) 1 := by
  rw [mem_sphere_iff_sum_sq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
  have hrest : ∑ i ∈ Finset.univ.erase (Fin.last n), (scaleVec n x (Real.sqrt (1 - u ^ 2)) u i) ^ 2 =
      (Real.sqrt (1 - u ^ 2) / Real.sqrt (1 - (x (Fin.last n)) ^ 2)) ^ 2 *
        (1 - (x (Fin.last n)) ^ 2) := by
    have hsum : ∑ i ∈ Finset.univ.erase (Fin.last n), (x i) ^ 2 = 1 - (x (Fin.last n)) ^ 2 := by
      have htot := (mem_sphere_iff_sum_sq x).mp hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))] at htot
      linarith
    have hmul : (Real.sqrt (1 - u ^ 2) / Real.sqrt (1 - (x (Fin.last n)) ^ 2)) ^ 2 *
        (1 - (x (Fin.last n)) ^ 2) =
        (Real.sqrt (1 - u ^ 2) / Real.sqrt (1 - (x (Fin.last n)) ^ 2)) ^ 2 *
        ∑ i ∈ Finset.univ.erase (Fin.last n), (x i) ^ 2 := by rw [hsum]
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [scaleVec_apply, (Finset.mem_erase.mp hi).1, ↓reduceIte, mul_pow]
  rw [hrest, scaleVec_last]
  by_cases h1 : (x (Fin.last n)) ^ 2 = 1
  · have habs : |x (Fin.last n)| = 1 := by
      have : |x (Fin.last n)| ^ 2 = 1 ^ 2 := by simpa [sq_abs] using h1
      nlinarith [abs_nonneg (x (Fin.last n))]
    have hu1 : u ^ 2 = 1 := by rw [← sq_abs, hpole habs, one_pow]
    simp [h1, hu1]
  · have hlt : (x (Fin.last n)) ^ 2 < 1 := lt_of_le_of_ne (last_sq_le_one hx) h1
    have hpos : 0 < 1 - (x (Fin.last n)) ^ 2 := sub_pos.mpr hlt
    rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hu), Real.sq_sqrt hpos.le,
      div_mul_cancel₀ _ hpos.ne']
    ring

/-- Universal continuity lemma for scaleVec when a vanishes at poles. -/
lemma continuous_scaleVec {n : ℕ} {P : Type*} [TopologicalSpace P]
    (x : P → Euc n) (hx_cont : Continuous x) (hx_sph : ∀ p, x p ∈ Metric.sphere (0 : Euc n) 1)
    (a b : P → ℝ) (ha_cont : Continuous a) (hb_cont : Continuous b)
    (ha_nn : ∀ p, 0 ≤ a p) (ha_pole : ∀ p, |x p (Fin.last n)| = 1 → a p = 0) :
    Continuous (fun p => scaleVec n (x p) (a p) (b p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : |x p (Fin.last n)| = 1
  · have hap : a p = 0 := ha_pole p hp
    have hval : scaleVec n (x p) (a p) (b p) = b p • eLast n := by
      simp [scaleVec, hap]
    have htend_a : Filter.Tendsto a (nhds p) (nhds 0) := by
      rw [← hap]; exact ha_cont.continuousAt
    have htend_b : Filter.Tendsto b (nhds p) (nhds (b p)) := hb_cont.continuousAt
    change Filter.Tendsto (fun q => scaleVec n (x q) (a q) (b q)) (nhds p)
      (nhds (scaleVec n (x p) (a p) (b p)))
    rw [hval, Metric.tendsto_nhds]
    intro δ hδ
    have h1 : ∀ᶠ q in nhds p, a q < δ / 2 := by
      have := (Metric.tendsto_nhds.mp htend_a) (δ / 2) (half_pos hδ)
      filter_upwards [this] with q hq
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn q)] at hq
      exact hq
    have h2 : ∀ᶠ q in nhds p, |b q - b p| < δ / 2 := by
      have := (Metric.tendsto_nhds.mp htend_b) (δ / 2) (half_pos hδ)
      filter_upwards [this] with q hq
      simpa [Real.dist_eq] using hq
    filter_upwards [h1, h2] with q hq1 hq2
    rw [dist_eq_norm]
    calc ‖scaleVec n (x q) (a q) (b q) - b p • eLast n‖
        = ‖(scaleVec n (x q) (a q) (b q) - b q • eLast n) + (b q - b p) • eLast n‖ := by
          congr 1; rw [sub_smul]; abel
      _ ≤ ‖scaleVec n (x q) (a q) (b q) - b q • eLast n‖ + ‖(b q - b p) • eLast n‖ :=
          norm_add_le _ _
      _ ≤ a q + |b q - b p| := by
          have hle := scaleVec_sub_vert_norm_le (hx_sph q) (ha_nn q) (b q)
          rw [norm_smul, Real.norm_eq_abs, norm_eLast, mul_one]
          linarith
      _ < δ / 2 + δ / 2 := add_lt_add hq1 hq2
      _ = δ := add_halves δ
  · -- Away from poles, √(1 - (x p last)²) ≠ 0
    have hlt : (x p (Fin.last n)) ^ 2 < 1 := by
      have hle := last_sq_le_one (hx_sph p)
      refine lt_of_le_of_ne hle fun heq => hp ?_
      have : |x p (Fin.last n)| ^ 2 = 1 ^ 2 := by simpa [sq_abs] using heq
      nlinarith [abs_nonneg (x p (Fin.last n))]
    have hdenom : Real.sqrt (1 - (x p (Fin.last n)) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    have hx_last : Continuous (fun q => x q (Fin.last n)) :=
      (EuclideanSpace.proj (Fin.last n)).continuous.comp hx_cont
    have hhoriz : Continuous (fun q => horiz n (x q)) :=
      hx_cont.sub (hx_last.smul continuous_const)
    have hsqrt : Continuous (fun q => Real.sqrt (1 - (x q (Fin.last n)) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hx_last.pow 2))
    exact ((ha_cont.continuousAt.div hsqrt.continuousAt hdenom).smul hhoriz.continuousAt).add
      (hb_cont.continuousAt.smul continuousAt_const)

lemma scaleVec_id {n : ℕ} {x : Euc n} (hx : x ∈ Metric.sphere (0 : Euc n) 1) :
    scaleVec n x (Real.sqrt (1 - (x (Fin.last n)) ^ 2)) (x (Fin.last n)) = x := by
  by_cases h1 : (x (Fin.last n)) ^ 2 = 1
  · have habs : |x (Fin.last n)| = 1 := by
      have : |x (Fin.last n)| ^ 2 = 1 ^ 2 := by simpa [sq_abs] using h1
      nlinarith [abs_nonneg (x (Fin.last n))]
    have hxeq := eq_smul_eLast_of_last_eq hx habs rfl
    simp [scaleVec, h1, ← hxeq]
  · have hpos : 0 < 1 - (x (Fin.last n)) ^ 2 := sub_pos.mpr (lt_of_le_of_ne (last_sq_le_one hx) h1)
    have hne : Real.sqrt (1 - (x (Fin.last n)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp [scaleVec, div_self hne, horiz]

/-- Suspension self-map of S^n induced by α : ℝ → ℝ fixing ±1 and mapping [-1, 1] → [-1, 1]. -/
noncomputable def suspMap (n : ℕ) (α : ℝ → ℝ) (hcont : Continuous α)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, α t ∈ Set.Icc (-1 : ℝ) 1)
    (hpole : α (-1) = -1 ∧ α 1 = 1) : Sph n ⟶ Sph n :=
  TopCat.ofHom
    { toFun := fun x =>
        ⟨scaleVec n x.1 (Real.sqrt (1 - (α (x.1 (Fin.last n))) ^ 2)) (α (x.1 (Fin.last n))),
          scaleVec_mem_sphere x.2
            (by
              have hb := hbound _ (last_mem_Icc x.2)
              nlinarith [hb.1, hb.2])
            (fun h => by
              rcases abs_eq zero_le_one |>.mp h with h1 | hm1
              · rw [h1, hpole.2]; simp
              · rw [hm1, hpole.1]; simp)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hx_last : Continuous (fun x : Sph n => x.1 (Fin.last n)) :=
          (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
        refine continuous_scaleVec Subtype.val continuous_subtype_val (fun x => x.2)
          (fun x => Real.sqrt (1 - (α (x.1 (Fin.last n))) ^ 2))
          (fun x => α (x.1 (Fin.last n)))
          (Real.continuous_sqrt.comp (continuous_const.sub ((hcont.comp hx_last).pow 2)))
          (hcont.comp hx_last) (fun _ => Real.sqrt_nonneg _) ?_
        intro x h
        rcases abs_eq zero_le_one |>.mp h with h1 | hm1
        · rw [h1, hpole.2]; simp
        · rw [hm1, hpole.1]; simp }

/-- Any suspension map fixing ±1 is homotopic to 𝟙 (Sph n). -/
noncomputable def suspMapHomotopyId (n : ℕ) (α : ℝ → ℝ) (hcont : Continuous α)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, α t ∈ Set.Icc (-1 : ℝ) 1)
    (hpole : α (-1) = -1 ∧ α 1 = 1) :
    TopCat.Homotopy (suspMap n α hcont hbound hpole) (𝟙 (Sph n)) where
  toFun := fun p =>
    let s : ℝ := p.1.1
    let x := p.2
    let t := x.1 (Fin.last n)
    let u := (1 - s) * α t + s * t
    ⟨scaleVec n x.1 (Real.sqrt (1 - u ^ 2)) u,
      scaleVec_mem_sphere x.2
        (by
          have ht := last_mem_Icc x.2
          have ha := hbound t ht
          have hs0 : 0 ≤ s := p.1.2.1
          have hs1 : s ≤ 1 := p.1.2.2
          have hu1 : -1 ≤ u := by nlinarith [ht.1, ha.1]
          have hu2 : u ≤ 1 := by nlinarith [ht.2, ha.2]
          nlinarith)
        (fun h => by
          rcases abs_eq zero_le_one |>.mp h with h1 | hm1
          · have : u = 1 := by simp only [u, t, h1, hpole.2]; ring
            rw [this]; simp
          · have : u = -1 := by simp only [u, t, hm1, hpole.1]; ring
            rw [this]; simp)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hx_cont : Continuous (fun p : unitInterval × Sph n => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hs_cont : Continuous (fun p : unitInterval × Sph n => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have ht_cont : Continuous (fun p : unitInterval × Sph n => p.2.1 (Fin.last n)) :=
      (EuclideanSpace.proj (Fin.last n)).continuous.comp hx_cont
    have hu_cont : Continuous (fun p : unitInterval × Sph n =>
        (1 - p.1.1) * α (p.2.1 (Fin.last n)) + p.1.1 * p.2.1 (Fin.last n)) :=
      ((continuous_const.sub hs_cont).mul (hcont.comp ht_cont)).add (hs_cont.mul ht_cont)
    refine continuous_scaleVec _ hx_cont (fun p => p.2.2)
      (fun p => Real.sqrt (1 - ((1 - p.1.1) * α (p.2.1 (Fin.last n)) + p.1.1 * p.2.1 (Fin.last n)) ^ 2))
      _ (Real.continuous_sqrt.comp (continuous_const.sub (hu_cont.pow 2))) hu_cont
      (fun _ => Real.sqrt_nonneg _) ?_
    intro p h
    rcases abs_eq zero_le_one |>.mp h with h1 | hm1
    · have : (1 - p.1.1) * α (p.2.1 (Fin.last n)) + p.1.1 * p.2.1 (Fin.last n) = 1 := by
        rw [h1, hpole.2]; ring
      rw [this]; simp
    · have : (1 - p.1.1) * α (p.2.1 (Fin.last n)) + p.1.1 * p.2.1 (Fin.last n) = -1 := by
        rw [hm1, hpole.1]; ring
      rw [this]; simp
  map_zero_left := fun x => by
    apply Subtype.ext
    simp [suspMap]
  map_one_left := fun x => by
    apply Subtype.ext
    simpa using scaleVec_id x.2

/-- Rotation by θ in the (0, last) plane (for n > 0). -/
noncomputable def rotVec (n : ℕ) (θ : ℝ) (x : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin (n + 1) =>
    if i = 0 then Real.cos θ * x 0 - Real.sin θ * x (Fin.last n)
    else if i = Fin.last n then Real.sin θ * x 0 + Real.cos θ * x (Fin.last n)
    else x i

lemma rotVec_apply (n : ℕ) (θ : ℝ) (x : Euc n) (i : Fin (n + 1)) :
    rotVec n θ x i =
      if i = 0 then Real.cos θ * x 0 - Real.sin θ * x (Fin.last n)
      else if i = Fin.last n then Real.sin θ * x 0 + Real.cos θ * x (Fin.last n)
      else x i := rfl

lemma rotVec_mem_sphere {n : ℕ} (hn : 0 < n) (θ : ℝ) {x : Euc n}
    (hx : x ∈ Metric.sphere (0 : Euc n) 1) :
    rotVec n θ x ∈ Metric.sphere (0 : Euc n) 1 := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congr_arg Fin.val h
    simp at this
    omega
  rw [mem_sphere_iff_sum_sq] at hx ⊢
  rw [← hx]
  have hsplit : ∀ f : Fin (n + 1) → ℝ,
      ∑ i : Fin (n + 1), f i =
        f 0 + f (Fin.last n) + ∑ i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n), f i := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (n + 1)))]
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    ring
  rw [hsplit, hsplit]
  have h0 : rotVec n θ x 0 = Real.cos θ * x 0 - Real.sin θ * x (Fin.last n) := by
    simp [rotVec]
  have hlast : rotVec n θ x (Fin.last n) = Real.sin θ * x 0 + Real.cos θ * x (Fin.last n) := by
    simp [rotVec, hne.symm]
  have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n), (rotVec n θ x i) ^ 2 =
      ∑ i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n), (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : i ≠ Fin.last n := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [rotVec, hi1, hi2]
  rw [h0, hlast, hrest]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma continuous_rotVec (n : ℕ) : Continuous (fun p : ℝ × Euc n => rotVec n p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × Euc n => fun i : Fin (n + 1) =>
      if i = 0 then Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 (Fin.last n)
      else if i = Fin.last n then Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 (Fin.last n)
      else p.2 i) := by
    refine continuous_pi fun i => ?_
    split_ifs
    · exact ((Real.continuous_cos.comp continuous_fst).mul
        ((EuclideanSpace.proj 0).continuous.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul
        ((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_snd))
    · exact ((Real.continuous_sin.comp continuous_fst).mul
        ((EuclideanSpace.proj 0).continuous.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul
        ((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_snd))
    · exact (EuclideanSpace.proj i).continuous.comp continuous_snd
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp h1

lemma continuous_rotVec_comp {P : Type} [TopologicalSpace P] (n : ℕ)
    {θ : P → ℝ} {x : P → Euc n} (hθ : Continuous θ) (hx : Continuous x) :
    Continuous (fun p => rotVec n (θ p) (x p)) := by
  have h1 : Continuous (fun p : P => fun i : Fin (n + 1) =>
      if i = 0 then Real.cos (θ p) * x p 0 - Real.sin (θ p) * x p (Fin.last n)
      else if i = Fin.last n then Real.sin (θ p) * x p 0 + Real.cos (θ p) * x p (Fin.last n)
      else x p i) := by
    refine continuous_pi fun i => ?_
    split_ifs
    · exact ((Real.continuous_cos.comp hθ).mul ((EuclideanSpace.proj 0).continuous.comp hx)).sub
        ((Real.continuous_sin.comp hθ).mul ((EuclideanSpace.proj (Fin.last n)).continuous.comp hx))
    · exact ((Real.continuous_sin.comp hθ).mul ((EuclideanSpace.proj 0).continuous.comp hx)).add
        ((Real.continuous_cos.comp hθ).mul ((EuclideanSpace.proj (Fin.last n)).continuous.comp hx))
    · exact (EuclideanSpace.proj i).continuous.comp hx
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp h1

noncomputable def rotPiHom {n : ℕ} (hn : 0 < n) : Sph n ⟶ Sph n :=
  TopCat.ofHom
    { toFun := fun x => ⟨rotVec n Real.pi x.1, rotVec_mem_sphere hn Real.pi x.2⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_rotVec_comp n continuous_const continuous_subtype_val) _ }

noncomputable def rotPiHomotopyId {n : ℕ} (hn : 0 < n) :
    TopCat.Homotopy (rotPiHom hn) (𝟙 (Sph n)) where
  toFun := fun p =>
    ⟨rotVec n ((1 - p.1.1) * Real.pi) p.2.1, rotVec_mem_sphere hn _ p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_rotVec_comp n
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
      (continuous_subtype_val.comp continuous_snd)
  map_zero_left := fun x => by
    apply Subtype.ext
    ext i
    have h0 : (1 - (0 : unitInterval).1) * Real.pi = Real.pi := by simp
    change rotVec n ((1 - (0 : unitInterval).1) * Real.pi) x.1 i = rotVec n Real.pi x.1 i
    rw [h0]
  map_one_left := fun x => by
    apply Subtype.ext
    ext i
    have h0 : (1 - (1 : unitInterval).1) * Real.pi = 0 := by simp
    change rotVec n ((1 - (1 : unitInterval).1) * Real.pi) x.1 i = x.1 i
    rw [h0, rotVec_apply, Real.cos_zero, Real.sin_zero]
    split_ifs with h0' hl
    · rw [h0']; ring
    · rw [hl]; ring
    · rfl

lemma rotVec_pi_eLast {n : ℕ} (hn : 0 < n) :
    rotVec n Real.pi (eLast n) = - eLast n := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congr_arg Fin.val h; simp at this; omega
  ext i
  rw [rotVec_apply, PiLp.neg_apply, Real.cos_pi, Real.sin_pi]
  by_cases h0 : i = 0
  · subst h0; simp [eLast_apply, hne]
  · by_cases hl : i = Fin.last n
    · subst hl; simp [eLast_apply, hne.symm]
    · simp [eLast_apply, h0, hl]

lemma rotVec_pi_neg_eLast {n : ℕ} (hn : 0 < n) :
    rotVec n Real.pi (- eLast n) = eLast n := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congr_arg Fin.val h; simp at this; omega
  ext i
  rw [rotVec_apply, Real.cos_pi, Real.sin_pi]
  by_cases h0 : i = 0
  · subst h0; simp [eLast_apply, hne]
  · by_cases hl : i = Fin.last n
    · subst hl; simp [eLast_apply, hne.symm]
    · simp [eLast_apply, h0, hl]

/-! ### Pearl necklace of Euclidean n-spheres -/

noncomputable def pearlCenter (n k : ℕ) : Euc n := (2 * (k : ℝ)) • eLast n

def PearlSet (n m : ℕ) : Set (Euc n) :=
  {v | ∃ k < m, v - pearlCenter n k ∈ Metric.sphere (0 : Euc n) 1}

abbrev Pearl (n m : ℕ) : TopCat.{0} := TopCat.of (PearlSet n m)

lemma pearl_last_bounds {n k : ℕ} {v : Euc n}
    (hv : v - pearlCenter n k ∈ Metric.sphere (0 : Euc n) 1) :
    2 * (k : ℝ) - 1 ≤ v (Fin.last n) ∧ v (Fin.last n) ≤ 2 * (k : ℝ) + 1 := by
  have h := last_mem_Icc hv
  simp only [PiLp.sub_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
    smul_eq_mul, mul_one] at h
  constructor <;> linarith

lemma pearl_eq_pole_of_last {n k : ℕ} {v : Euc n}
    (hv : v - pearlCenter n k ∈ Metric.sphere (0 : Euc n) 1)
    {s : ℝ} (hs : |s| = 1) (hlast : v (Fin.last n) = 2 * (k : ℝ) + s) :
    v = (2 * (k : ℝ) + s) • eLast n := by
  have h1 : (v - pearlCenter n k) (Fin.last n) = s := by
    simp only [PiLp.sub_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
      smul_eq_mul, mul_one, hlast]
    ring
  have h2 := eq_smul_eLast_of_last_eq hv hs h1
  have h3 : v = pearlCenter n k + s • eLast n := eq_add_of_sub_eq' h2
  rw [h3, pearlCenter, ← add_smul]

lemma pearl_unique_sphere {n m k : ℕ} {v : Euc n} (hv : v ∈ PearlSet n m)
    (hlo : 2 * (k : ℝ) - 1 < v (Fin.last n)) (hhi : v (Fin.last n) < 2 * (k : ℝ) + 1) :
    v - pearlCenter n k ∈ Metric.sphere (0 : Euc n) 1 := by
  rcases hv with ⟨j, _, hj⟩
  have hb := pearl_last_bounds hj
  have hjk : j = k := by
    have h1 : (j : ℝ) < (k : ℝ) + 1 := by linarith
    have h2 : (k : ℝ) < (j : ℝ) + 1 := by linarith
    have h1' : j < k + 1 := by exact_mod_cast h1
    have h2' : k < j + 1 := by exact_mod_cast h2
    omega
  rwa [hjk] at hj

lemma pole_mem_pearl {n m k : ℕ} (hk : k < m) {s : ℝ} (hs : |s| = 1) :
    (2 * (k : ℝ) + s) • eLast n ∈ PearlSet n m := by
  refine ⟨k, hk, ?_⟩
  have hsub : (2 * (k : ℝ) + s) • eLast n - pearlCenter n k = s • eLast n := by
    rw [pearlCenter, add_smul, add_sub_cancel_left]
  rw [hsub, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, hs, norm_eLast, mul_one]

/-- Inclusion of the k-th sphere into Pearl n m. -/
noncomputable def ιPearl (n m k : ℕ) (hk : k < m) : Sph n ⟶ Pearl n m :=
  TopCat.ofHom
    { toFun := fun x => ⟨x.1 + pearlCenter n k, ⟨k, hk, by simpa using x.2⟩⟩
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _ }

/-- Projection of Pearl n m onto the k-th sphere (collapsing earlier pearls to -eLast, later to +eLast). -/
noncomputable def pPearl (n m k : ℕ) : Pearl n m ⟶ Sph n :=
  TopCat.ofHom
    { toFun := fun v =>
        if hlo : v.1 (Fin.last n) ≤ 2 * (k : ℝ) - 1 then
          ⟨- eLast n, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_eLast]⟩
        else if hhi : 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n) then
          ⟨eLast n, by rw [Metric.mem_sphere, dist_zero_right, norm_eLast]⟩
        else
          ⟨v.1 - pearlCenter n k, pearl_unique_sphere v.2 (lt_of_not_ge hlo) (lt_of_not_ge hhi)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hlast : Continuous (fun v : Pearl n m => v.1 (Fin.last n)) :=
          (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
        have hmid : Continuous (fun v : Pearl n m =>
            if 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n) then eLast n else v.1 - pearlCenter n k) := by
          refine Continuous.if_le continuous_const (continuous_subtype_val.sub continuous_const)
            continuous_const hlast ?_
          intro v hv
          -- hv : 2 * k + 1 = v.1 (Fin.last n)
          by_cases hmem : v.1 - pearlCenter n k ∈ Metric.sphere (0 : Euc n) 1
          · have hveq := pearl_eq_pole_of_last hmem (s := 1) (by simp) hv.symm
            rw [hveq, pearlCenter, add_smul, one_smul, add_sub_cancel_left]
          · rcases v.2 with ⟨j, _, hj⟩
            have hb := pearl_last_bounds hj
            have hcases : j = k ∨ j = k + 1 := by
              have h1 : (j : ℝ) ≤ (k : ℝ) + 1 := by linarith
              have h2 : (k : ℝ) ≤ (j : ℝ) := by linarith
              have h1' : j ≤ k + 1 := by exact_mod_cast h1
              have h2' : k ≤ j := by exact_mod_cast h2
              omega
            rcases hcases with rfl | rfl
            · exact (hmem hj).elim
            · have hveq := pearl_eq_pole_of_last hj (s := -1) (by simp) (by push_cast; linarith)
              have hveq' : v.1 = (2 * (k : ℝ) + 1) • eLast n := by
                convert hveq using 2; push_cast; ring
              rw [hveq', pearlCenter, add_smul, one_smul, add_sub_cancel_left]
        have hcont_if : Continuous (fun v : Pearl n m =>
            if v.1 (Fin.last n) ≤ 2 * (k : ℝ) - 1 then - eLast n
            else if 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n) then eLast n
            else v.1 - pearlCenter n k) := by
          refine Continuous.if_le continuous_const hmid hlast continuous_const ?_
          intro v hv
          have hnot : ¬ (2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n)) := by linarith
          rw [if_neg hnot]
          rcases v.2 with ⟨j, _, hj⟩
          have hb := pearl_last_bounds hj
          have hcases : j = k ∨ j + 1 = k := by
            have h1 : (j : ℝ) ≤ (k : ℝ) := by linarith
            have h2 : (k : ℝ) ≤ (j : ℝ) + 1 := by linarith
            have h1' : j ≤ k := by exact_mod_cast h1
            have h2' : k ≤ j + 1 := by exact_mod_cast h2
            omega
          rcases hcases with rfl | hjk
          · have hveq := pearl_eq_pole_of_last hj (s := -1) (by simp) (by linarith)
            rw [hveq, pearlCenter, add_smul, neg_one_smul, add_sub_cancel_left]
          · subst hjk
            have hveq := pearl_eq_pole_of_last hj (s := 1) (by simp) (by push_cast at hv ⊢; linarith)
            have hveq' : v.1 = (2 * ((j + 1 : ℕ) : ℝ) + (-1)) • eLast n := by
              convert hveq using 2; push_cast; ring
            rw [hveq', pearlCenter, add_smul, neg_one_smul, add_sub_cancel_left]
        refine hcont_if.congr fun v => ?_
        dsimp only
        cases Real.decidableLE (v.1 (Fin.last n)) (2 * (k : ℝ) - 1) with
        | isTrue h1 => simp [h1]
        | isFalse h1 =>
          cases Real.decidableLE (2 * (k : ℝ) + 1) (v.1 (Fin.last n)) with
          | isTrue h2 => simp [h1, h2]
          | isFalse h2 => simp [h1, h2] }

lemma pPearl_val (n m k : ℕ) (v : Pearl n m) :
    (pPearl n m k v).1 =
      if v.1 (Fin.last n) ≤ 2 * (k : ℝ) - 1 then - eLast n
      else if 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n) then eLast n
      else v.1 - pearlCenter n k := by
  change (if hlo : v.1 (Fin.last n) ≤ 2 * (k : ℝ) - 1 then
      (⟨- eLast n, _⟩ : Sph n)
    else if hhi : 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n) then
      ⟨eLast n, _⟩
    else ⟨v.1 - pearlCenter n k, _⟩).1 = _
  by_cases h1 : v.1 (Fin.last n) ≤ 2 * (k : ℝ) - 1
  · simp [h1]
  · by_cases h2 : 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n)
    · simp [h1, h2]
    · simp [h1, h2]

/-- Inclusion Pearl n m ⟶ Pearl n (m + 1). -/
noncomputable def jLeft (n m : ℕ) : Pearl n m ⟶ Pearl n (m + 1) :=
  TopCat.ofHom
    { toFun := fun v => ⟨v.1, by rcases v.2 with ⟨k, hk, h⟩; exact ⟨k, Nat.lt_succ_of_lt hk, h⟩⟩
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _ }

/-- Retraction Pearl n (m + 1) ⟶ Pearl n m collapsing the last pearl C m to P_m (for m > 0). -/
noncomputable def rLeft (n m : ℕ) (hm : 0 < m) : Pearl n (m + 1) ⟶ Pearl n m :=
  TopCat.ofHom
    { toFun := fun v =>
        if h : v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
          ⟨v.1, by
            rcases v.2 with ⟨k, hk, hkv⟩
            by_cases hkm : k < m
            · exact ⟨k, hkm, hkv⟩
            · have hk_eq : k = m := by omega
              rw [hk_eq] at hkv
              have hb := pearl_last_bounds hkv
              have hlast : v.1 (Fin.last n) = 2 * (m : ℝ) + (-1) := by linarith
              have hveq := pearl_eq_pole_of_last hkv (s := -1) (by simp) hlast
              have hveq' : v.1 = (2 * ((m - 1 : ℕ) : ℝ) + 1) • eLast n := by
                rw [hveq]; congr 1
                have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; simp
                rw [hm1]; ring
              rw [hveq']
              exact pole_mem_pearl (Nat.sub_lt hm Nat.zero_lt_one) (by simp)⟩
        else
          ⟨(2 * ((m - 1 : ℕ) : ℝ) + 1) • eLast n,
            pole_mem_pearl (Nat.sub_lt hm Nat.zero_lt_one) (by simp)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hlast : Continuous (fun v : Pearl n (m + 1) => v.1 (Fin.last n)) :=
          (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
        have hcont_if : Continuous (fun v : Pearl n (m + 1) =>
            if v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then v.1
            else (2 * ((m - 1 : ℕ) : ℝ) + 1) • eLast n) := by
          refine Continuous.if_le continuous_subtype_val continuous_const hlast continuous_const ?_
          intro v hv
          rcases v.2 with ⟨k, hk, hkv⟩
          have hb := pearl_last_bounds hkv
          have hcases : k = m ∨ k = m - 1 := by
            have h1 : (m : ℝ) - 1 ≤ (k : ℝ) := by linarith
            have h2 : (k : ℝ) ≤ (m : ℝ) := by linarith
            have h1' : m - 1 ≤ k := by
              have : m ≤ k + 1 := by exact_mod_cast (show (m : ℝ) ≤ (k : ℝ) + 1 by linarith)
              omega
            have h2' : k ≤ m := by exact_mod_cast h2
            omega
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; simp
          rcases hcases with hk_eq | hk_eq
          · rw [hk_eq] at hkv
            have hveq := pearl_eq_pole_of_last hkv (s := -1) (by simp) (by linarith)
            rw [hveq, hm1]; congr 1; ring
          · rw [hk_eq] at hkv
            have hveq := pearl_eq_pole_of_last hkv (s := 1) (by simp) (by rw [hm1]; linarith)
            exact hveq
        refine hcont_if.congr fun v => ?_
        dsimp only
        cases Real.decidableLE (v.1 (Fin.last n)) (2 * (m : ℝ) - 1) with
        | isTrue h1 => simp [h1]
        | isFalse h1 => simp [h1] }

lemma rLeft_val (n m : ℕ) (hm : 0 < m) (v : Pearl n (m + 1)) :
    (rLeft n m hm v).1 =
      if v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then v.1
      else (2 * ((m - 1 : ℕ) : ℝ) + 1) • eLast n := by
  change (if h : v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then (⟨v.1, _⟩ : Pearl n m)
    else ⟨(2 * ((m - 1 : ℕ) : ℝ) + 1) • eLast n, _⟩).1 = _
  by_cases h1 : v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 <;> simp [h1]

lemma ιPearl_comp_jLeft (n m k : ℕ) (hk : k < m) :
    ιPearl n m k hk ≫ jLeft n m = ιPearl n (m + 1) k (Nat.lt_succ_of_lt hk) := by
  ext x; rfl

lemma rLeft_comp_pPearl (n m k : ℕ) (hm : 0 < m) (hk : k < m) :
    rLeft n m hm ≫ pPearl n m k = pPearl n (m + 1) k := by
  apply TopCat.hom_ext
  ext1 v
  apply Subtype.ext
  change (pPearl n m k (rLeft n m hm v)).1 = (pPearl n (m + 1) k v).1
  simp only [rLeft, pPearl, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]
  by_cases h : v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; simp
    have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
    have hP_last : ((2 * ((m - 1 : ℕ) : ℝ) + 1) • eLast n) (Fin.last n) = 2 * (m : ℝ) - 1 := by
      simp [eLast_apply, hm1]; ring
    have h1 : ¬ (2 * (m : ℝ) - 1 ≤ 2 * (k : ℝ) - 1) := by linarith
    have h2 : 2 * (k : ℝ) + 1 ≤ 2 * (m : ℝ) - 1 := by linarith
    have h3 : ¬ (v.1 (Fin.last n) ≤ 2 * (k : ℝ) - 1) := by linarith
    have h4 : 2 * (k : ℝ) + 1 ≤ v.1 (Fin.last n) := by linarith
    simp [hP_last, h1, h2, h3, h4]

/-- Slide a point on C m with height < 2m down to P_m (s ∈ [0, 1]). -/
noncomputable def slideDownPearl (n m : ℕ) (s : ℝ) (v : Euc n) : Euc n :=
  let x := v - pearlCenter n m
  let t := x (Fin.last n)
  let u := (1 - s) * t + s * (-1)
  pearlCenter n m + scaleVec n x (Real.sqrt (1 - u ^ 2)) u

/-- Slide a point on C (m - 1) with height > 2m - 2 up to P_m (s ∈ [0, 1]). -/
noncomputable def slideUpPearl (n m : ℕ) (s : ℝ) (v : Euc n) : Euc n :=
  let x := v - pearlCenter n (m - 1)
  let t := x (Fin.last n)
  let u := (1 - s) * t + s * 1
  pearlCenter n (m - 1) + scaleVec n x (Real.sqrt (1 - u ^ 2)) u

/-- Restrict slideDownPearl to v last < 2m (so t ∈ [-1, 0), hence t = -1 if |t| = 1). -/
lemma slideDownPearl_mem_of_lt {n m : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {v : Euc n}
    (hv : v - pearlCenter n m ∈ Metric.sphere (0 : Euc n) 1)
    (hlt : v (Fin.last n) < 2 * (m : ℝ)) :
    slideDownPearl n m s v - pearlCenter n m ∈ Metric.sphere (0 : Euc n) 1 ∧
      slideDownPearl n m s v (Fin.last n) < 2 * (m : ℝ) := by
  have ht := last_mem_Icc hv
  have htneg : (v - pearlCenter n m) (Fin.last n) < 0 := by
    simp only [PiLp.sub_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    linarith
  set u := (1 - s) * (v - pearlCenter n m) (Fin.last n) + s * (-1)
  have hu1 : -1 ≤ u := by nlinarith [ht.1]
  have hu2 : u < 0 := by nlinarith
  constructor
  · simp only [slideDownPearl, add_sub_cancel_left]
    refine scaleVec_mem_sphere hv (by nlinarith) ?_
    intro h
    rcases abs_eq zero_le_one |>.mp h with h1 | hm1
    · linarith
    · change |u| = 1
      have : u = -1 := by simp only [u, hm1]; ring
      rw [this]; simp
  · have hu_eq : (1 - s) * (v - pearlCenter n m) (Fin.last n) + s * (-1) = u := rfl
    change (pearlCenter n m + scaleVec n (v - pearlCenter n m) (Real.sqrt (1 - u ^ 2)) u) (Fin.last n) <
      2 * (m : ℝ)
    simp only [PiLp.add_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
      smul_eq_mul, mul_one, scaleVec_last]
    linarith

lemma slideUpPearl_mem_of_gt {n m : ℕ} (hm : 0 < m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {v : Euc n}
    (hv : v - pearlCenter n (m - 1) ∈ Metric.sphere (0 : Euc n) 1)
    (hgt : 2 * (m : ℝ) - 2 < v (Fin.last n)) :
    slideUpPearl n m s v - pearlCenter n (m - 1) ∈ Metric.sphere (0 : Euc n) 1 ∧
      2 * (m : ℝ) - 2 < slideUpPearl n m s v (Fin.last n) := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; simp
  have ht := last_mem_Icc hv
  have htpos : 0 < (v - pearlCenter n (m - 1)) (Fin.last n) := by
    simp only [PiLp.sub_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
      smul_eq_mul, mul_one, hm1]
    linarith
  set u := (1 - s) * (v - pearlCenter n (m - 1)) (Fin.last n) + s * 1
  have hu1 : 0 < u := by nlinarith
  have hu2 : u ≤ 1 := by nlinarith [ht.2]
  constructor
  · simp only [slideUpPearl, add_sub_cancel_left]
    refine scaleVec_mem_sphere hv (by nlinarith) ?_
    intro h
    rcases abs_eq zero_le_one |>.mp h with h1 | hm1'
    · change |u| = 1
      have : u = 1 := by simp only [u, h1]; ring
      rw [this]; simp
    · linarith
  · change 2 * (m : ℝ) - 2 <
      (pearlCenter n (m - 1) + scaleVec n (v - pearlCenter n (m - 1)) (Real.sqrt (1 - u ^ 2)) u) (Fin.last n)
    simp only [PiLp.add_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
      smul_eq_mul, mul_one, scaleVec_last, hm1]
    linarith

lemma slideDownPearl_at_pole {n m : ℕ} (s : ℝ) :
    slideDownPearl n m s ((2 * (m : ℝ) - 1) • eLast n) = (2 * (m : ℝ) - 1) • eLast n := by
  have hsub : (2 * (m : ℝ) - 1) • eLast n - pearlCenter n m = (-1 : ℝ) • eLast n := by
    rw [pearlCenter]; module
  have hlast : ((-1 : ℝ) • eLast n) (Fin.last n) = -1 := by simp [eLast_apply]
  have hu : (1 - s) * (-1 : ℝ) + s * (-1) = -1 := by ring
  unfold slideDownPearl
  dsimp only
  rw [hsub, hlast, hu]
  simp only [neg_sq, one_pow, sub_self, Real.sqrt_zero, zero_div, zero_smul, zero_add, scaleVec,
    pearlCenter]
  module

lemma slideUpPearl_at_pole {n m : ℕ} (hm : 0 < m) (s : ℝ) :
    slideUpPearl n m s ((2 * (m : ℝ) - 1) • eLast n) = (2 * (m : ℝ) - 1) • eLast n := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; simp
  have hsub : (2 * (m : ℝ) - 1) • eLast n - pearlCenter n (m - 1) = (1 : ℝ) • eLast n := by
    rw [pearlCenter, hm1]; module
  have hlast : ((1 : ℝ) • eLast n) (Fin.last n) = 1 := by simp [eLast_apply]
  have hu : (1 - s) * (1 : ℝ) + s * 1 = 1 := by ring
  unfold slideUpPearl
  dsimp only
  rw [hsub, hlast, hu]
  simp only [one_pow, sub_self, Real.sqrt_zero, zero_div, zero_smul, zero_add, scaleVec,
    pearlCenter, hm1]
  module

lemma slideDownPearl_zero {n m : ℕ} {v : Euc n}
    (hv : v - pearlCenter n m ∈ Metric.sphere (0 : Euc n) 1) :
    slideDownPearl n m 0 v = v := by
  simp only [slideDownPearl, sub_zero, one_mul, zero_mul, add_zero, scaleVec_id hv,
    add_sub_cancel]

lemma slideDownPearl_one {n m : ℕ} (v : Euc n) :
    slideDownPearl n m 1 v = (2 * (m : ℝ) - 1) • eLast n := by
  simp only [slideDownPearl, sub_self, zero_mul, one_mul, zero_add, neg_sq, one_pow, sub_self,
    Real.sqrt_zero, zero_div, zero_smul, zero_add, scaleVec, pearlCenter]
  module

lemma slideUpPearl_zero {n m : ℕ} {v : Euc n}
    (hv : v - pearlCenter n (m - 1) ∈ Metric.sphere (0 : Euc n) 1) :
    slideUpPearl n m 0 v = v := by
  simp only [slideUpPearl, sub_zero, one_mul, zero_mul, add_zero, scaleVec_id hv,
    add_sub_cancel]

lemma slideUpPearl_one {n m : ℕ} (hm : 0 < m) (v : Euc n) :
    slideUpPearl n m 1 v = (2 * (m : ℝ) - 1) • eLast n := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; simp
  simp only [slideUpPearl, sub_self, zero_mul, one_mul, zero_add, one_pow, sub_self,
    Real.sqrt_zero, zero_div, zero_smul, zero_add, scaleVec, pearlCenter, hm1]
  module

/-- Key homology splitting on Pearl n m: ∑_{k < m} H_n(p_k ≫ ι_k) = 𝟙. -/
theorem singH_pearl_split {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, 0 < m →
      ∑ k : Fin m, (singH n).map (pPearl n m k.val ≫ ιPearl n m k.val k.isLt) =
        𝟙 ((singH n).obj (Pearl n m)) := by
  intro m hm
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m ih =>
    cases m with
    | zero =>
      rw [Fin.sum_univ_one]
      have hid : pPearl n 1 0 ≫ ιPearl n 1 0 (by omega) = 𝟙 (Pearl n 1) := by
        apply TopCat.hom_ext
        ext1 v
        apply Subtype.ext
        change (pPearl n 1 0 v).1 + pearlCenter n 0 = v.1
        rcases v.2 with ⟨k, hk, hkv⟩
        have rfl_k : k = 0 := by omega
        subst rfl_k
        have hb := pearl_last_bounds hkv
        simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add] at hb
        have h0 : pearlCenter n 0 = 0 := by simp [pearlCenter]
        rw [h0, add_zero]
        simp only [pPearl, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
          Nat.cast_zero, mul_zero, zero_sub, zero_add]
        split_ifs with hlo hhi
        · have hveq := pearl_eq_pole_of_last hkv (s := -1) (by simp) (by simp; linarith)
          rw [hveq]; simp
        · have hveq := pearl_eq_pole_of_last hkv (s := 1) (by simp) (by simp; linarith)
          rw [hveq]; simp
        · change v.1 - pearlCenter n 0 = v.1
          rw [h0, sub_zero]
      change (singH n).map (pPearl n 1 0 ≫ ιPearl n 1 0 (by omega)) = 𝟙 ((singH n).obj (Pearl n 1))
      rw [hid, CategoryTheory.Functor.map_id]
    | succ m' =>
      set m := m' + 1
      have hm_pos : 0 < m := Nat.succ_pos m'
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos)]; simp
      let X : TopCat.{0} := Pearl n (m + 1)
      let U : Set X := {v | v.1 (Fin.last n) < 2 * (m : ℝ)}
      let V : Set X := {v | 2 * (m : ℝ) - 2 < v.1 (Fin.last n)}
      have hlast_cont : Continuous (fun v : X => v.1 (Fin.last n)) :=
        (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
      have hU : IsOpen U := isOpen_lt hlast_cont continuous_const
      have hV : IsOpen V := isOpen_lt continuous_const hlast_cont
      have hUV : U ∪ V = Set.univ := by
        ext v
        simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, U, V]
        by_cases h : v.1 (Fin.last n) < 2 * (m : ℝ)
        · left; exact h
        · right; linarith
      let Pm_vec : Euc n := (2 * (m : ℝ) - 1) • eLast n
      have hPm_mem : Pm_vec ∈ PearlSet n (m + 1) := by
        have h : Pm_vec = (2 * (m : ℝ) + (-1)) • eLast n := by simp [Pm_vec, sub_eq_add_neg]
        rw [h]
        exact pole_mem_pearl (Nat.lt_succ_self m) (by simp)
      let Pm : X := ⟨Pm_vec, hPm_mem⟩
      have hPm_last : Pm.1 (Fin.last n) = 2 * (m : ℝ) - 1 := by
        simp [Pm, Pm_vec, eLast_apply]
      have hPm_UV : Pm ∈ U ∩ V := ⟨by simp [U, hPm_last], by simp [V, hPm_last]⟩
      let x₀ : TopCat.of (U ∩ V : Set X) := ⟨Pm, hPm_UV⟩
      -- Helper: any v ∈ X with 2m - 2 < v last ≤ 2m - 1 lies in C (m - 1)
      have hmem_Cm1 : ∀ v : X, 2 * (m : ℝ) - 2 < v.1 (Fin.last n) →
          v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 →
          v.1 - pearlCenter n (m - 1) ∈ Metric.sphere (0 : Euc n) 1 := by
        intro v hgt hle
        rcases v.2 with ⟨k, hk, hkv⟩
        have hb := pearl_last_bounds hkv
        by_cases hkm : k = m - 1
        · rwa [hkm] at hkv
        · by_cases hkm' : k = m
          · subst hkm'
            have hlast : v.1 (Fin.last n) = 2 * (m : ℝ) + (-1) := by linarith
            have hveq := pearl_eq_pole_of_last hkv (s := -1) (by simp) hlast
            have hsub : v.1 - pearlCenter n (m - 1) = eLast n := by
              rw [hveq, pearlCenter, hm1, ← sub_smul]
              convert one_smul ℝ (eLast n) using 2; ring
            rw [hsub, Metric.mem_sphere, dist_zero_right, norm_eLast]
          · have hklt : k + 1 ≤ m - 1 := by omega
            have hkr : (k : ℝ) + 1 ≤ (m : ℝ) - 1 := by rw [← hm1]; exact_mod_cast hklt
            linarith
      -- Helper: any v ∈ X with 2m - 1 ≤ v last < 2m lies in C m
      have hmem_Cm : ∀ v : X, 2 * (m : ℝ) - 1 ≤ v.1 (Fin.last n) →
          v.1 (Fin.last n) < 2 * (m : ℝ) →
          v.1 - pearlCenter n m ∈ Metric.sphere (0 : Euc n) 1 := by
        intro v hge hlt
        rcases v.2 with ⟨k, hk, hkv⟩
        have hb := pearl_last_bounds hkv
        by_cases hkm : k = m
        · rwa [hkm] at hkv
        · have hklt : k ≤ m - 1 := by omega
          have hkr : (k : ℝ) ≤ (m : ℝ) - 1 := by rw [← hm1]; exact_mod_cast hklt
          have hlast : v.1 (Fin.last n) = 2 * (k : ℝ) + 1 := by linarith
          have hkeq : (k : ℝ) = (m : ℝ) - 1 := by linarith
          have hveq := pearl_eq_pole_of_last hkv (s := 1) (by simp) hlast
          have hsub : v.1 - pearlCenter n m = - eLast n := by
            rw [hveq, hkeq, pearlCenter, ← sub_smul]
            convert neg_one_smul ℝ (eLast n) using 2; ring
          rw [hsub, Metric.mem_sphere, dist_zero_right, norm_neg, norm_eLast]
      -- Helper: any v ∈ X with v last = 2m - 1 equals Pm_vec
      have heq_Pm_of_last : ∀ v : X, v.1 (Fin.last n) = 2 * (m : ℝ) - 1 → v.1 = Pm_vec := by
        intro v hv
        have hcm := hmem_Cm v (le_of_eq hv.symm) (by linarith)
        have hveq := pearl_eq_pole_of_last hcm (s := -1) (by simp) (by linarith)
        simpa [Pm_vec, sub_eq_add_neg] using hveq
      -- Continuity of slideDownPearl on {p | p.2.1 last ≥ 2m - 1 ∧ p.2.1 last < 2m}
      have hcont_down_on : ∀ {P : Type} [TopologicalSpace P] (s : P → ℝ) (v : P → X)
          (hs : Continuous s) (hv : Continuous v)
          (hs0 : ∀ p, 0 ≤ s p) (hs1 : ∀ p, s p ≤ 1)
          (hge : ∀ p, 2 * (m : ℝ) - 1 ≤ (v p).1 (Fin.last n))
          (hlt : ∀ p, (v p).1 (Fin.last n) < 2 * (m : ℝ)),
          Continuous (fun p => slideDownPearl n m (s p) (v p).1) := by
        intro P _ s v hs hv _ _ hge hlt
        have hx_cont : Continuous (fun p => (v p).1 - pearlCenter n m) :=
          (continuous_subtype_val.comp hv).sub continuous_const
        have ht_cont : Continuous (fun p => ((v p).1 - pearlCenter n m) (Fin.last n)) :=
          (EuclideanSpace.proj (Fin.last n)).continuous.comp hx_cont
        have hu_cont : Continuous (fun p =>
            (1 - s p) * ((v p).1 - pearlCenter n m) (Fin.last n) + s p * (-1)) :=
          ((continuous_const.sub hs).mul ht_cont).add (hs.mul continuous_const)
        refine continuous_const.add (continuous_scaleVec _ hx_cont
          (fun p => hmem_Cm (v p) (hge p) (hlt p))
          (fun p => Real.sqrt (1 - ((1 - s p) * ((v p).1 - pearlCenter n m) (Fin.last n) + s p * (-1)) ^ 2))
          _ (Real.continuous_sqrt.comp (continuous_const.sub (hu_cont.pow 2))) hu_cont
          (fun _ => Real.sqrt_nonneg _) ?_)
        intro p hp
        have htneg : ((v p).1 - pearlCenter n m) (Fin.last n) < 0 := by
          simp only [PiLp.sub_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
            smul_eq_mul, mul_one]
          linarith [hlt p]
        rcases abs_eq zero_le_one |>.mp hp with h1 | hm1'
        · linarith
        · have : (1 - s p) * ((v p).1 - pearlCenter n m) (Fin.last n) + s p * (-1) = -1 := by
            rw [hm1']; ring
          rw [this]; simp
      -- Continuity of slideUpPearl on {p | 2m - 2 < p.2.1 last ∧ p.2.1 last ≤ 2m - 1}
      have hcont_up_on : ∀ {P : Type} [TopologicalSpace P] (s : P → ℝ) (v : P → X)
          (hs : Continuous s) (hv : Continuous v)
          (hs0 : ∀ p, 0 ≤ s p) (hs1 : ∀ p, s p ≤ 1)
          (hgt : ∀ p, 2 * (m : ℝ) - 2 < (v p).1 (Fin.last n))
          (hle : ∀ p, (v p).1 (Fin.last n) ≤ 2 * (m : ℝ) - 1),
          Continuous (fun p => slideUpPearl n m (s p) (v p).1) := by
        intro P _ s v hs hv _ _ hgt hle
        have hx_cont : Continuous (fun p => (v p).1 - pearlCenter n (m - 1)) :=
          (continuous_subtype_val.comp hv).sub continuous_const
        have ht_cont : Continuous (fun p => ((v p).1 - pearlCenter n (m - 1)) (Fin.last n)) :=
          (EuclideanSpace.proj (Fin.last n)).continuous.comp hx_cont
        have hu_cont : Continuous (fun p =>
            (1 - s p) * ((v p).1 - pearlCenter n (m - 1)) (Fin.last n) + s p * 1) :=
          ((continuous_const.sub hs).mul ht_cont).add (hs.mul continuous_const)
        refine continuous_const.add (continuous_scaleVec _ hx_cont
          (fun p => hmem_Cm1 (v p) (hgt p) (hle p))
          (fun p => Real.sqrt (1 - ((1 - s p) * ((v p).1 - pearlCenter n (m - 1)) (Fin.last n) + s p * 1) ^ 2))
          _ (Real.continuous_sqrt.comp (continuous_const.sub (hu_cont.pow 2))) hu_cont
          (fun _ => Real.sqrt_nonneg _) ?_)
        intro p hp
        have htpos : 0 < ((v p).1 - pearlCenter n (m - 1)) (Fin.last n) := by
          simp only [PiLp.sub_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
            smul_eq_mul, mul_one, hm1]
          linarith [hgt p]
        rcases abs_eq zero_le_one |>.mp hp with h1 | hm1'
        · have : (1 - s p) * ((v p).1 - pearlCenter n (m - 1)) (Fin.last n) + s p * 1 = 1 := by
            rw [h1]; ring
          rw [this]; simp
        · linarith
      -- Helper to clamp a point in U to the closed region {v last ≥ 2m - 1}
      let clampUpU : (TopCat.of U) → X := fun u =>
        if u.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then Pm else u.1
      have hclampUpU_cont : Continuous clampUpU := by
        refine Continuous.if_le continuous_const continuous_subtype_val
          (hlast_cont.comp continuous_subtype_val) continuous_const ?_
        intro u hu
        apply Subtype.ext
        exact (heq_Pm_of_last u.1 hu).symm
      -- Helper to clamp a point in V to the closed region {v last ≤ 2m - 1}
      let clampDownV : (TopCat.of V) → X := fun v =>
        if v.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then v.1 else Pm
      have hclampDownV_cont : Continuous clampDownV := by
        refine Continuous.if_le continuous_subtype_val continuous_const
          (hlast_cont.comp continuous_subtype_val) continuous_const ?_
        intro v hv
        apply Subtype.ext
        exact heq_Pm_of_last v.1 hv
      -- 1. Contraction of U ∩ V to x₀
      have hUV_contr : TopCat.Homotopy (𝟙 (TopCat.of (U ∩ V : Set X)))
          (TopCat.ofHom (ContinuousMap.const _ x₀)) :=
        { toFun := fun p =>
            let s := p.1.1
            let v := p.2.1
            if h : v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
              have hup := slideUpPearl_mem_of_gt hm_pos p.1.2.1 p.1.2.2
                (hmem_Cm1 v p.2.2.2 h) p.2.2.2
              have hle_Pm : slideUpPearl n m s v.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 := by
                have hb := pearl_last_bounds hup.1
                rw [hm1] at hb; linarith
              ⟨⟨slideUpPearl n m s v.1, ⟨m - 1, by omega, hup.1⟩⟩,
                ⟨by change slideUpPearl n m s v.1 (Fin.last n) < 2 * (m : ℝ); linarith, hup.2⟩⟩
            else
              have hdn := slideDownPearl_mem_of_lt p.1.2.1 p.1.2.2
                (hmem_Cm v (le_of_not_ge h) p.2.2.1) p.2.2.1
              have hge_Pm : 2 * (m : ℝ) - 1 ≤ slideDownPearl n m s v.1 (Fin.last n) := by
                have hb := pearl_last_bounds hdn.1; linarith
              ⟨⟨slideDownPearl n m s v.1, ⟨m, Nat.lt_succ_self m, hdn.1⟩⟩,
                ⟨hdn.2, by change 2 * (m : ℝ) - 2 < slideDownPearl n m s v.1 (Fin.last n); linarith⟩⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            have hf1 : Continuous (fun p : unitInterval × TopCat.of (U ∩ V : Set X) =>
                slideUpPearl n m p.1.1 (clampDownV ⟨p.2.1, p.2.2.2⟩).1) :=
              hcont_up_on (P := unitInterval × TopCat.of (U ∩ V : Set X))
                (fun p => p.1.1) (fun p => clampDownV ⟨p.2.1, p.2.2.2⟩)
                (continuous_subtype_val.comp continuous_fst)
                (hclampDownV_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))
                (fun p => p.1.2.1) (fun p => p.1.2.2)
                (fun p => by
                  dsimp only [clampDownV]
                  split_ifs
                  · exact p.2.2.2
                  · simp [hPm_last])
                (fun p => by
                  dsimp only [clampDownV]
                  split_ifs with h
                  · exact h
                  · simp [hPm_last])
            have hf2 : Continuous (fun p : unitInterval × TopCat.of (U ∩ V : Set X) =>
                slideDownPearl n m p.1.1 (clampUpU ⟨p.2.1, p.2.2.1⟩).1) :=
              hcont_down_on (P := unitInterval × TopCat.of (U ∩ V : Set X))
                (fun p => p.1.1) (fun p => clampUpU ⟨p.2.1, p.2.2.1⟩)
                (continuous_subtype_val.comp continuous_fst)
                (hclampUpU_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))
                (fun p => p.1.2.1) (fun p => p.1.2.2)
                (fun p => by
                  dsimp only [clampUpU]
                  split_ifs with h
                  · simp [hPm_last]
                  · exact le_of_not_ge h)
                (fun p => by
                  dsimp only [clampUpU]
                  split_ifs
                  · simp [hPm_last]
                  · exact p.2.2.1)
            have heq : (fun p : unitInterval × TopCat.of (U ∩ V : Set X) =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
                  slideUpPearl n m p.1.1 p.2.1.1
                else slideDownPearl n m p.1.1 p.2.1.1) =
                (fun p : unitInterval × TopCat.of (U ∩ V : Set X) =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
                  slideUpPearl n m p.1.1 (clampDownV ⟨p.2.1, p.2.2.2⟩).1
                else slideDownPearl n m p.1.1 (clampUpU ⟨p.2.1, p.2.2.1⟩).1) := by
              funext p
              dsimp only [clampDownV, clampUpU]
              split_ifs <;> rfl
            have hcont_if : Continuous (fun p : unitInterval × TopCat.of (U ∩ V : Set X) =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
                  slideUpPearl n m p.1.1 p.2.1.1
                else slideDownPearl n m p.1.1 p.2.1.1) := by
              rw [heq]
              refine Continuous.if_le hf1 hf2
                (hlast_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
              intro p hp
              have hpm := heq_Pm_of_last p.2.1 hp
              dsimp only [clampDownV, clampUpU]
              rw [if_pos hp.le, if_pos hp.le, hpm, slideUpPearl_at_pole hm_pos, slideDownPearl_at_pole]
            refine hcont_if.congr fun p => ?_
            dsimp only
            cases Real.decidableLE (p.2.1.1 (Fin.last n)) (2 * (m : ℝ) - 1) with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
          map_zero_left := fun v => by
            apply Subtype.ext; apply Subtype.ext
            dsimp only
            split_ifs with h
            · exact slideUpPearl_zero (hmem_Cm1 v.1 v.2.2 h)
            · exact slideDownPearl_zero (hmem_Cm v.1 (le_of_not_ge h) v.2.1)
          map_one_left := fun v => by
            apply Subtype.ext; apply Subtype.ext
            dsimp only
            split_ifs with h
            · exact slideUpPearl_one hm_pos v.1.1
            · exact slideDownPearl_one v.1.1 }
      -- Endomorphisms e₁ = rLeft ≫ jLeft, e₂ = pPearl m ≫ ιPearl m
      let e₁ : X ⟶ X := rLeft n m hm_pos ≫ jLeft n m
      let e₂ : X ⟶ X := pPearl n (m + 1) m ≫ ιPearl n (m + 1) m (Nat.lt_succ_self m)
      let iU : TopCat.of U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let iV : TopCat.of V ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      -- 2. Homotopy iU ≫ e₁ ≃ iU
      have hU1 : TopCat.Homotopy (iU ≫ e₁) iU :=
        { toFun := fun p =>
            if h : p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then p.2.1
            else
              have hdn := slideDownPearl_mem_of_lt (s := 1 - p.1.1)
                (sub_nonneg.mpr p.1.2.2) (by linarith [p.1.2.1])
                (hmem_Cm p.2.1 (le_of_not_ge h) p.2.2) p.2.2
              ⟨slideDownPearl n m (1 - p.1.1) p.2.1.1, ⟨m, Nat.lt_succ_self m, hdn.1⟩⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hf2 : Continuous (fun p : unitInterval × TopCat.of U =>
                slideDownPearl n m (1 - p.1.1) (clampUpU p.2).1) :=
              hcont_down_on (P := unitInterval × TopCat.of U)
                (fun p => 1 - p.1.1) (fun p => clampUpU p.2)
                (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
                (hclampUpU_cont.comp continuous_snd)
                (fun p => sub_nonneg.mpr p.1.2.2) (fun p => by linarith [p.1.2.1])
                (fun p => by dsimp only [clampUpU]; split_ifs with h; simp [hPm_last]; exact le_of_not_ge h)
                (fun p => by dsimp only [clampUpU]; split_ifs; simp [hPm_last]; exact p.2.2)
            have heq : (fun p : unitInterval × TopCat.of U =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then p.2.1.1
                else slideDownPearl n m (1 - p.1.1) p.2.1.1) =
                (fun p : unitInterval × TopCat.of U =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then p.2.1.1
                else slideDownPearl n m (1 - p.1.1) (clampUpU p.2).1) := by
              funext p; dsimp only [clampUpU]; split_ifs <;> rfl
            have hcont_if : Continuous (fun p : unitInterval × TopCat.of U =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then p.2.1.1
                else slideDownPearl n m (1 - p.1.1) p.2.1.1) := by
              rw [heq]
              refine Continuous.if_le
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)) hf2
                (hlast_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
              intro p hp
              have hpm := heq_Pm_of_last p.2.1 hp
              dsimp only [clampUpU]
              rw [if_pos hp.le, hpm]
              exact (slideDownPearl_at_pole (1 - p.1.1)).symm
            refine hcont_if.congr fun p => ?_
            dsimp only
            cases Real.decidableLE (p.2.1.1 (Fin.last n)) (2 * (m : ℝ) - 1) with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
          map_zero_left := fun u => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · change u.1.1 = (rLeft n m hm_pos u.1).1
              simp [rLeft, h]
            · simp only [Set.Icc.coe_zero, sub_zero, slideDownPearl_one]
              change (2 * (m : ℝ) - 1) • eLast n = (rLeft n m hm_pos u.1).1
              simp only [rLeft, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                h, ↓reduceDIte, hm1]
              module
          map_one_left := fun u => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · rfl
            · simp only [Set.Icc.coe_one, sub_self]
              exact slideDownPearl_zero (hmem_Cm u.1 (le_of_not_ge h) u.2) }
      -- 3. Homotopy iU ≫ e₂ ≃ const Pm
      have hU2 : TopCat.Homotopy (iU ≫ e₂) (TopCat.ofHom (ContinuousMap.const _ Pm)) :=
        { toFun := fun p =>
            if h : p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then Pm
            else
              have hdn := slideDownPearl_mem_of_lt p.1.2.1 p.1.2.2
                (hmem_Cm p.2.1 (le_of_not_ge h) p.2.2) p.2.2
              ⟨slideDownPearl n m p.1.1 p.2.1.1, ⟨m, Nat.lt_succ_self m, hdn.1⟩⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hf2 : Continuous (fun p : unitInterval × TopCat.of U =>
                slideDownPearl n m p.1.1 (clampUpU p.2).1) :=
              hcont_down_on (P := unitInterval × TopCat.of U)
                (fun p => p.1.1) (fun p => clampUpU p.2)
                (continuous_subtype_val.comp continuous_fst)
                (hclampUpU_cont.comp continuous_snd)
                (fun p => p.1.2.1) (fun p => p.1.2.2)
                (fun p => by dsimp only [clampUpU]; split_ifs with h; simp [hPm_last]; exact le_of_not_ge h)
                (fun p => by dsimp only [clampUpU]; split_ifs; simp [hPm_last]; exact p.2.2)
            have heq : (fun p : unitInterval × TopCat.of U =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then Pm.1
                else slideDownPearl n m p.1.1 p.2.1.1) =
                (fun p : unitInterval × TopCat.of U =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then Pm.1
                else slideDownPearl n m p.1.1 (clampUpU p.2).1) := by
              funext p; dsimp only [clampUpU]; split_ifs <;> rfl
            have hcont_if : Continuous (fun p : unitInterval × TopCat.of U =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then Pm.1
                else slideDownPearl n m p.1.1 p.2.1.1) := by
              rw [heq]
              refine Continuous.if_le continuous_const hf2
                (hlast_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
              intro p hp
              dsimp only [clampUpU]
              rw [if_pos hp.le]
              exact (slideDownPearl_at_pole p.1.1).symm
            refine hcont_if.congr fun p => ?_
            dsimp only
            cases Real.decidableLE (p.2.1.1 (Fin.last n)) (2 * (m : ℝ) - 1) with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
          map_zero_left := fun u => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · change Pm.1 = (pPearl n (m + 1) m u.1).1 + pearlCenter n m
              simp only [pPearl, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                h, ↓reduceDIte, Pm, Pm_vec, pearlCenter]
              module
            · change slideDownPearl n m 0 u.1.1 = (pPearl n (m + 1) m u.1).1 + pearlCenter n m
              rw [slideDownPearl_zero (hmem_Cm u.1 (le_of_not_ge h) u.2)]
              have hu_lt : u.1.1 (Fin.last n) < 2 * (m : ℝ) := u.2
              have hlt1 : ¬ (2 * (m : ℝ) + 1 ≤ u.1.1 (Fin.last n)) := by linarith
              simp [pPearl, h, hlt1]
          map_one_left := fun u => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · rfl
            · exact slideDownPearl_one u.1.1 }
      -- 4. Homotopy iV ≫ e₁ ≃ const Pm
      have hV1 : TopCat.Homotopy (iV ≫ e₁) (TopCat.ofHom (ContinuousMap.const _ Pm)) :=
        { toFun := fun p =>
            if h : p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
              have hup := slideUpPearl_mem_of_gt hm_pos p.1.2.1 p.1.2.2
                (hmem_Cm1 p.2.1 p.2.2 h) p.2.2
              ⟨slideUpPearl n m p.1.1 p.2.1.1, ⟨m - 1, by omega, hup.1⟩⟩
            else Pm
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hf1 : Continuous (fun p : unitInterval × TopCat.of V =>
                slideUpPearl n m p.1.1 (clampDownV p.2).1) :=
              hcont_up_on (P := unitInterval × TopCat.of V)
                (fun p => p.1.1) (fun p => clampDownV p.2)
                (continuous_subtype_val.comp continuous_fst)
                (hclampDownV_cont.comp continuous_snd)
                (fun p => p.1.2.1) (fun p => p.1.2.2)
                (fun p => by dsimp only [clampDownV]; split_ifs; exact p.2.2; simp [hPm_last])
                (fun p => by dsimp only [clampDownV]; split_ifs with h; exact h; simp [hPm_last])
            have heq : (fun p : unitInterval × TopCat.of V =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then slideUpPearl n m p.1.1 p.2.1.1
                else Pm.1) =
                (fun p : unitInterval × TopCat.of V =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then slideUpPearl n m p.1.1 (clampDownV p.2).1
                else Pm.1) := by
              funext p; dsimp only [clampDownV]; split_ifs <;> rfl
            have hcont_if : Continuous (fun p : unitInterval × TopCat.of V =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then slideUpPearl n m p.1.1 p.2.1.1
                else Pm.1) := by
              rw [heq]
              refine Continuous.if_le hf1 continuous_const
                (hlast_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
              intro p hp
              have hpm := heq_Pm_of_last p.2.1 hp
              dsimp only [clampDownV]
              rw [if_pos hp.le, hpm]
              exact slideUpPearl_at_pole hm_pos p.1.1
            refine hcont_if.congr fun p => ?_
            dsimp only
            cases Real.decidableLE (p.2.1.1 (Fin.last n)) (2 * (m : ℝ) - 1) with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
          map_zero_left := fun v => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · change slideUpPearl n m 0 v.1.1 = (rLeft n m hm_pos v.1).1
              rw [slideUpPearl_zero (hmem_Cm1 v.1 v.2 h)]
              simp [rLeft, h]
            · change Pm.1 = (rLeft n m hm_pos v.1).1
              simp only [rLeft, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                h, ↓reduceDIte, Pm, Pm_vec, hm1]
              module
          map_one_left := fun v => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · exact slideUpPearl_one hm_pos v.1.1
            · rfl }
      -- 5. Homotopy iV ≫ e₂ ≃ iV
      have hV2 : TopCat.Homotopy (iV ≫ e₂) iV :=
        { toFun := fun p =>
            if h : p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then
              have hup := slideUpPearl_mem_of_gt hm_pos (s := 1 - p.1.1)
                (sub_nonneg.mpr p.1.2.2) (by linarith [p.1.2.1])
                (hmem_Cm1 p.2.1 p.2.2 h) p.2.2
              ⟨slideUpPearl n m (1 - p.1.1) p.2.1.1, ⟨m - 1, by omega, hup.1⟩⟩
            else p.2.1
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have hf1 : Continuous (fun p : unitInterval × TopCat.of V =>
                slideUpPearl n m (1 - p.1.1) (clampDownV p.2).1) :=
              hcont_up_on (P := unitInterval × TopCat.of V)
                (fun p => 1 - p.1.1) (fun p => clampDownV p.2)
                (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
                (hclampDownV_cont.comp continuous_snd)
                (fun p => sub_nonneg.mpr p.1.2.2) (fun p => by linarith [p.1.2.1])
                (fun p => by dsimp only [clampDownV]; split_ifs; exact p.2.2; simp [hPm_last])
                (fun p => by dsimp only [clampDownV]; split_ifs with h; exact h; simp [hPm_last])
            have heq : (fun p : unitInterval × TopCat.of V =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then slideUpPearl n m (1 - p.1.1) p.2.1.1
                else p.2.1.1) =
                (fun p : unitInterval × TopCat.of V =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then slideUpPearl n m (1 - p.1.1) (clampDownV p.2).1
                else p.2.1.1) := by
              funext p; dsimp only [clampDownV]; split_ifs <;> rfl
            have hcont_if : Continuous (fun p : unitInterval × TopCat.of V =>
                if p.2.1.1 (Fin.last n) ≤ 2 * (m : ℝ) - 1 then slideUpPearl n m (1 - p.1.1) p.2.1.1
                else p.2.1.1) := by
              rw [heq]
              refine Continuous.if_le hf1
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
                (hlast_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const ?_
              intro p hp
              have hpm := heq_Pm_of_last p.2.1 hp
              dsimp only [clampDownV]
              rw [if_pos hp.le, hpm]
              exact slideUpPearl_at_pole hm_pos (1 - p.1.1)
            refine hcont_if.congr fun p => ?_
            dsimp only
            cases Real.decidableLE (p.2.1.1 (Fin.last n)) (2 * (m : ℝ) - 1) with
            | isTrue h => simp [h]
            | isFalse h => simp [h]
          map_zero_left := fun v => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · simp only [Set.Icc.coe_zero, sub_zero, slideUpPearl_one hm_pos]
              change (2 * (m : ℝ) - 1) • eLast n = (pPearl n (m + 1) m v.1).1 + pearlCenter n m
              simp only [pPearl, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                h, ↓reduceDIte, pearlCenter]
              module
            · change v.1.1 = (pPearl n (m + 1) m v.1).1 + pearlCenter n m
              simp only [pPearl, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                h, ↓reduceDIte]
              split_ifs with hhi
              · rcases v.1.2 with ⟨k, hk, hkv⟩
                have hb := pearl_last_bounds hkv
                have rfl_k : k = m := by
                  have h1 : (m : ℝ) ≤ (k : ℝ) := by linarith
                  have h1' : m ≤ k := by exact_mod_cast h1
                  omega
                subst rfl_k
                have hveq := pearl_eq_pole_of_last hkv (s := 1) (by simp) (by linarith)
                rw [hveq, pearlCenter]
                module
              · simp
          map_one_left := fun v => by
            apply Subtype.ext
            dsimp only
            split_ifs with h
            · simp only [Set.Icc.coe_one, sub_self]
              exact slideUpPearl_zero (hmem_Cm1 v.1 v.2 h)
            · rfl }
      -- Apply open-cover splitting theorem!
      have hsplit := singH_split_of_open_cover hU hV hUV n hn x₀ hUV_contr e₁ e₂ iU rfl iV rfl
        hU1 Pm hU2 Pm hV1 hV2
      -- Substitute IH into H_n(e₁) = H_n(rLeft) ≫ 𝟙 ≫ H_n(jLeft)
      rw [Fin.sum_univ_castSucc]
      rw [← hsplit]
      congr 1
      have hIH := ih hm_pos
      calc ∑ k : Fin m, (singH n).map (pPearl n (m + 1) k.val ≫ ιPearl n (m + 1) k.val (Nat.lt_succ_of_lt k.isLt))
          = ∑ k : Fin m, (singH n).map ((rLeft n m hm_pos ≫ pPearl n m k.val) ≫
              (ιPearl n m k.val k.isLt ≫ jLeft n m)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [rLeft_comp_pPearl n m k.val hm_pos k.isLt, ιPearl_comp_jLeft n m k.val k.isLt]
        _ = ∑ k : Fin m, (singH n).map (rLeft n m hm_pos) ≫
              (singH n).map (pPearl n m k.val ≫ ιPearl n m k.val k.isLt) ≫
              (singH n).map (jLeft n m) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Category.assoc, Functor.map_comp]
        _ = (singH n).map (rLeft n m hm_pos) ≫
              (∑ k : Fin m, (singH n).map (pPearl n m k.val ≫ ιPearl n m k.val k.isLt)) ≫
              (singH n).map (jLeft n m) := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = (singH n).map (rLeft n m hm_pos) ≫ 𝟙 _ ≫ (singH n).map (jLeft n m) := by rw [hIH]
        _ = (singH n).map e₁ := by simp [e₁]

/-! ### Pinch map q_d : S^n ⟶ W_d and fold map F_d : W_d ⟶ S^n -/

noncomputable def clampUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampUnit_eq_self {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right h2, max_eq_right h1]

lemma clampUnit_eq_neg_one {t : ℝ} (h : t ≤ -1) : clampUnit t = -1 := by
  have h1 : min 1 t = t := min_eq_right (by linarith)
  simp [clampUnit, h1, h]

lemma clampUnit_eq_one {t : ℝ} (h : 1 ≤ t) : clampUnit t = 1 := by
  have h1 : min 1 t = 1 := min_eq_left h
  simp [clampUnit, h1]

noncomputable def pinchRadius (d : ℕ) (t : ℝ) : ℝ :=
  ∑ k : Fin d, Real.sqrt (1 - (clampUnit ((d : ℝ) * (t + 1) - 1 - 2 * (k : ℝ))) ^ 2)

lemma continuous_pinchRadius (d : ℕ) : Continuous (pinchRadius d) := by
  unfold pinchRadius clampUnit
  exact continuous_finsetSum _ fun k _ =>
    Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_const.max (continuous_const.min
        (((continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const).sub
          continuous_const))).pow 2))

lemma pinchRadius_nonneg (d : ℕ) (t : ℝ) : 0 ≤ pinchRadius d t :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma pinchRadius_eq_at_slice {d k : ℕ} (hk : k < d) {t : ℝ}
    (hlo : 2 * (k : ℝ) - 1 ≤ (d : ℝ) * (t + 1) - 1)
    (hhi : (d : ℝ) * (t + 1) - 1 ≤ 2 * (k : ℝ) + 1) :
    pinchRadius d t = Real.sqrt (1 - ((d : ℝ) * (t + 1) - 1 - 2 * (k : ℝ)) ^ 2) := by
  unfold pinchRadius
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · rw [clampUnit_eq_self (by linarith) (by linarith)]
  · intro j _ hjk
    have hjne : j.val ≠ k := fun h => hjk (Fin.ext h)
    by_cases hlt : j.val < k
    · have hjr : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [clampUnit_eq_one (by linarith)]; simp
    · have hgt : k < j.val := by omega
      have hkr : (k : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
      rw [clampUnit_eq_neg_one (by linarith)]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma exists_pearl_slice {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ k < d, 2 * (k : ℝ) - 1 ≤ (d : ℝ) * (t + 1) - 1 ∧
      (d : ℝ) * (t + 1) - 1 ≤ 2 * (k : ℝ) + 1 := by
  set y := (d : ℝ) * (t + 1) / 2
  have hy0 : 0 ≤ y := by
    have : 0 ≤ (d : ℝ) := by positivity
    have : 0 ≤ t + 1 := by linarith [ht.1]
    positivity
  have hyd : y ≤ (d : ℝ) := by
    have : t + 1 ≤ 2 := by linarith [ht.2]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    simp only [y]
    nlinarith
  let k := min (d - 1) (Nat.floor y)
  refine ⟨k, by omega, ?_, ?_⟩
  · have hkf : (k : ℝ) ≤ y := by
      calc (k : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        _ ≤ y := Nat.floor_le hy0
    simp only [y] at hkf
    linarith
  · by_cases hfl : Nat.floor y ≤ d - 1
    · have hkeq : k = Nat.floor y := min_eq_right hfl
      rw [hkeq]
      have hlt := Nat.lt_floor_add_one y
      simp only [y] at hlt
      linarith
    · have hkeq : k = d - 1 := min_eq_left (by omega)
      rw [hkeq]
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hd)]; simp
      rw [hd1]
      simp only [y] at hyd
      linarith

/-- Pinch map q_d : Sph n ⟶ Pearl n d (for d > 0). -/
noncomputable def pinchMap (n d : ℕ) (hd : 0 < d) : Sph n ⟶ Pearl n d :=
  TopCat.ofHom
    { toFun := fun x =>
        ⟨scaleVec n x.1 (pinchRadius d (x.1 (Fin.last n)))
            ((d : ℝ) * (x.1 (Fin.last n) + 1) - 1),
          by
            rcases exists_pearl_slice hd (last_mem_Icc x.2) with ⟨k, hk, hlo, hhi⟩
            refine ⟨k, hk, ?_⟩
            set u := (d : ℝ) * (x.1 (Fin.last n) + 1) - 1 - 2 * (k : ℝ)
            have hpr := pinchRadius_eq_at_slice hk hlo hhi
            have hsub : scaleVec n x.1 (pinchRadius d (x.1 (Fin.last n)))
                ((d : ℝ) * (x.1 (Fin.last n) + 1) - 1) - pearlCenter n k =
                scaleVec n x.1 (Real.sqrt (1 - u ^ 2)) u := by
              rw [hpr]
              simp only [scaleVec, pearlCenter, u]
              module
            rw [hsub]
            refine scaleVec_mem_sphere x.2 (by nlinarith) ?_
            intro h
            rcases abs_eq zero_le_one |>.mp h with h1 | hm1
            · have hk1 : (k : ℝ) = (d : ℝ) - 1 := by
                have hk_le : (k : ℝ) ≤ (d : ℝ) - 1 := by
                  have : k + 1 ≤ d := hk
                  have : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
                  linarith
                rw [h1] at hhi
                linarith
              have hu1 : u = 1 := by simp only [u, h1, hk1]; ring
              rw [hu1]; simp
            · have hk0 : (k : ℝ) = 0 := by
                have hk_ge : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                rw [hm1] at hlo
                linarith
              have hum1 : u = -1 := by simp only [u, hm1, hk0]; ring
              rw [hum1]; simp⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hx_last : Continuous (fun x : Sph n => x.1 (Fin.last n)) :=
          (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
        refine continuous_scaleVec Subtype.val continuous_subtype_val (fun x => x.2)
          (fun x => pinchRadius d (x.1 (Fin.last n)))
          (fun x => (d : ℝ) * (x.1 (Fin.last n) + 1) - 1)
          ((continuous_pinchRadius d).comp hx_last)
          ((continuous_const.mul (hx_last.add continuous_const)).sub continuous_const)
          (fun x => pinchRadius_nonneg d _) ?_
        intro x h
        rcases abs_eq zero_le_one |>.mp h with h1 | hm1
        · rw [h1]
          have hpr := pinchRadius_eq_at_slice (d := d) (k := d - 1) (Nat.sub_lt hd Nat.zero_lt_one)
            (t := 1) (by rw [Nat.cast_sub (Nat.succ_le_of_lt hd)]; simp; linarith)
            (by rw [Nat.cast_sub (Nat.succ_le_of_lt hd)]; simp; linarith)
          rw [hpr, Nat.cast_sub (Nat.succ_le_of_lt hd)]
          have : (d : ℝ) * (1 + 1) - 1 - 2 * ((d : ℝ) - (1 : ℕ)) = 1 := by simp; ring
          rw [this]; simp
        · rw [hm1]
          have hpr := pinchRadius_eq_at_slice (d := d) (k := 0) hd (t := -1) (by simp) (by simp)
          rw [hpr]; simp }

lemma pinchMap_comp_pPearl {n d k : ℕ} (hd : 0 < d) (hk : k < d) :
    pinchMap n d hd ≫ pPearl n d k =
      suspMap n (fun t => clampUnit ((d : ℝ) * (t + 1) - 1 - 2 * (k : ℝ)))
        (continuous_const.max (continuous_const.min
          (((continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const).sub
            continuous_const)))
        (fun t _ => clampUnit_mem_Icc _)
        ⟨clampUnit_eq_neg_one (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith),
         clampUnit_eq_one (by
           have : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hk
           linarith)⟩ := by
  apply TopCat.hom_ext
  ext1 x
  apply Subtype.ext
  change (pPearl n d k (pinchMap n d hd x)).1 = _
  simp only [pinchMap, pPearl, suspMap, TopCat.ofHom, ConcreteCategory.hom_ofHom,
    ContinuousMap.coe_mk, scaleVec_last]
  set y := (d : ℝ) * (x.1 (Fin.last n) + 1) - 1
  by_cases hlo : y ≤ 2 * (k : ℝ) - 1
  · rw [dif_pos hlo, clampUnit_eq_neg_one (by linarith)]
    simp [scaleVec]
  · rw [dif_neg hlo]
    by_cases hhi : 2 * (k : ℝ) + 1 ≤ y
    · rw [dif_pos hhi, clampUnit_eq_one (by linarith)]
      simp [scaleVec]
    · rw [dif_neg hhi]
      change scaleVec n x.1 (pinchRadius d (x.1 (Fin.last n)))
          ((d : ℝ) * (x.1 (Fin.last n) + 1) - 1) - pearlCenter n k = _
      have hpr := pinchRadius_eq_at_slice hk (le_of_not_ge hlo) (le_of_not_ge hhi)
      rw [hpr, clampUnit_eq_self (by linarith) (by linarith)]
      simp only [scaleVec, pearlCenter]
      module

/-- Bundled fold map F_m : Pearl n m ⟶ Sph n together with its restriction to each pearl. -/
structure FoldBundle {n : ℕ} (hn : 0 < n) (m : ℕ) where
  map : Pearl n m ⟶ Sph n
  comp_iota : ∀ k (hk : k < m), ιPearl n m k hk ≫ map = if Even k then 𝟙 (Sph n) else rotPiHom hn

noncomputable def mkFoldBundleAux {n : ℕ} (hn : 0 < n) : (m : ℕ) → FoldBundle hn (m + 1)
  | 0 =>
      { map := pPearl n 1 0
        comp_iota := fun k hk => by
          have rfl_k : k = 0 := by omega
          subst rfl_k
          have hev0 : Even (0 : ℕ) := Nat.even_iff.mpr rfl
          rw [if_pos hev0]
          apply TopCat.hom_ext
          ext1 x
          apply Subtype.ext
          change (pPearl n 1 0 (ιPearl n 1 0 (by omega) x)).1 = x.1
          rw [pPearl_val]
          have hb := last_mem_Icc x.2
          simp only [ιPearl, pearlCenter, Nat.cast_zero, mul_zero, zero_smul, add_zero,
            sub_zero, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, zero_sub,
            zero_add]
          split_ifs with hlo hhi
          · rw [eq_smul_eLast_of_last_eq x.2 (c := -1) (by simp) (by linarith)]; simp
          · rw [eq_smul_eLast_of_last_eq x.2 (c := 1) (by simp) (by linarith)]; simp
          · rfl }
  | m + 1 =>
      let prev := mkFoldBundleAux hn m
      let topMap : Sph n ⟶ Sph n := if Even (m + 1) then 𝟙 (Sph n) else rotPiHom hn
      let f : Pearl n (m + 2) ⟶ Sph n :=
        TopCat.ofHom
          { toFun := fun v =>
              if v.1 (Fin.last n) ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 then
                prev.map (rLeft n (m + 1) (Nat.succ_pos m) v)
              else
                topMap (pPearl n (m + 2) (m + 1) v)
            continuous_toFun := by
              have hlast : Continuous (fun v : Pearl n (m + 2) => v.1 (Fin.last n)) :=
                (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
              refine Continuous.if_le
                (prev.map.hom.continuous.comp (rLeft n (m + 1) (Nat.succ_pos m)).hom.continuous)
                (topMap.hom.continuous.comp (pPearl n (m + 2) (m + 1)).hom.continuous)
                hlast continuous_const ?_
              intro v hv
              have hveq : v.1 = (2 * (m : ℝ) + 1) • eLast n := by
                rcases v.2 with ⟨j, hj, hjv⟩
                have hb := pearl_last_bounds hjv
                have hcases : j = m ∨ j = m + 1 := by
                  have h1 : (m : ℝ) ≤ (j : ℝ) := by push_cast at hv; linarith
                  have h2 : (j : ℝ) ≤ (m : ℝ) + 1 := by push_cast at hv; linarith
                  have h1' : m ≤ j := by exact_mod_cast h1
                  have h2' : j ≤ m + 1 := by exact_mod_cast h2
                  omega
                rcases hcases with hj_eq | hj_eq
                · rw [hj_eq] at hjv
                  exact pearl_eq_pole_of_last hjv (s := 1) (by simp) (by push_cast at hv; linarith)
                · rw [hj_eq] at hjv
                  have hlast' : v.1 (Fin.last n) = 2 * ((m + 1 : ℕ) : ℝ) + (-1) := by
                    push_cast at hv ⊢; linarith
                  have := pearl_eq_pole_of_last hjv (s := -1) (by simp) hlast'
                  rw [this]; congr 1; push_cast; ring
              let north : Sph n := ⟨eLast n, by rw [Metric.mem_sphere, dist_zero_right, norm_eLast]⟩
              let south : Sph n := ⟨- eLast n, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_eLast]⟩
              have hr : rLeft n (m + 1) (Nat.succ_pos m) v = ιPearl n (m + 1) m (Nat.lt_succ_self m) north := by
                apply Subtype.ext
                rw [rLeft_val, if_pos hv.le, hveq]
                change (2 * (m : ℝ) + 1) • eLast n = eLast n + pearlCenter n m
                rw [pearlCenter]; module
              have hp : pPearl n (m + 2) (m + 1) v = south := by
                apply Subtype.ext
                rw [pPearl_val, if_pos hv.le]
              rw [hr, hp]
              have hprev := ConcreteCategory.congr_hom (prev.comp_iota m (Nat.lt_succ_self m)) north
              change prev.map (ιPearl n (m + 1) m (Nat.lt_succ_self m) north) =
                (if Even m then 𝟙 (Sph n) else rotPiHom hn) north at hprev
              rw [hprev]
              apply Subtype.ext
              by_cases hev : Even m
              · have hodd : ¬ Even (m + 1) := by
                  rw [Nat.even_add_one]; exact not_not.mpr hev
                simp only [hev, ↓reduceIte, hodd, topMap, TopCat.hom_id, ContinuousMap.id_apply,
                  rotPiHom, TopCat.ofHom, ConcreteCategory.hom_ofHom, north, south]
                exact (rotVec_pi_neg_eLast hn).symm
              · have hev1 : Even (m + 1) := by
                  rw [Nat.even_add_one]; exact hev
                simp only [hev, ↓reduceIte, hev1, topMap, TopCat.hom_id, ContinuousMap.id_apply,
                  rotPiHom, TopCat.ofHom, ConcreteCategory.hom_ofHom, north, south]
                exact rotVec_pi_eLast hn }
      { map := f
        comp_iota := fun k hk => by
          apply TopCat.hom_ext
          ext1 x
          apply Subtype.ext
          change (f (ιPearl n (m + 2) k hk x)).1 =
            ((if Even k then 𝟙 (Sph n) else rotPiHom hn) x).1
          by_cases hkm : k < m + 1
          · have hlast : (ιPearl n (m + 2) k hk x).1 (Fin.last n) ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
              have hb := last_mem_Icc x.2
              have hkr : (k : ℝ) + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast hkm
              simp only [ιPearl, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                PiLp.add_apply, pearlCenter, PiLp.smul_apply, eLast_apply, ↓reduceIte,
                smul_eq_mul, mul_one]
              linarith
            have hr : rLeft n (m + 1) (Nat.succ_pos m) (ιPearl n (m + 2) k hk x) =
                ιPearl n (m + 1) k hkm x := by
              apply Subtype.ext
              rw [rLeft_val, if_pos hlast]; rfl
            simp only [f, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
              hlast, ↓reduceIte, hr]
            have hprev := ConcreteCategory.congr_hom (prev.comp_iota k hkm) x
            exact congr_arg Subtype.val hprev
          · have rfl_k : k = m + 1 := by omega
            subst rfl_k
            have hb := last_mem_Icc x.2
            have hlast_eq : (ιPearl n (m + 2) (m + 1) hk x).1 (Fin.last n) =
                x.1 (Fin.last n) + 2 * ((m + 1 : ℕ) : ℝ) := by
              simp [ιPearl, pearlCenter, eLast_apply]
            by_cases hle : (ιPearl n (m + 2) (m + 1) hk x).1 (Fin.last n) ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1
            · have hxlast : x.1 (Fin.last n) = -1 := by linarith
              have hxeq := eq_smul_eLast_of_last_eq x.2 (c := -1) (by simp) hxlast
              let north : Sph n := ⟨eLast n, by rw [Metric.mem_sphere, dist_zero_right, norm_eLast]⟩
              have hr : rLeft n (m + 1) (Nat.succ_pos m) (ιPearl n (m + 2) (m + 1) hk x) =
                  ιPearl n (m + 1) m (Nat.lt_succ_self m) north := by
                apply Subtype.ext
                rw [rLeft_val, if_pos hle]
                change x.1 + pearlCenter n (m + 1) = eLast n + pearlCenter n m
                rw [hxeq, pearlCenter, pearlCenter]
                push_cast; module
              simp only [f, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                hle, ↓reduceIte, hr]
              have hprev := ConcreteCategory.congr_hom (prev.comp_iota m (Nat.lt_succ_self m)) north
              change prev.map (ιPearl n (m + 1) m (Nat.lt_succ_self m) north) =
                (if Even m then 𝟙 (Sph n) else rotPiHom hn) north at hprev
              rw [hprev]
              by_cases hev : Even m
              · have hodd : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
                rw [if_pos hev, if_neg hodd]
                change eLast n = rotVec n Real.pi x.1
                rw [hxeq, neg_one_smul]
                exact (rotVec_pi_neg_eLast hn).symm
              · have hev1 : Even (m + 1) := by rw [Nat.even_add_one]; exact hev
                rw [if_neg hev, if_pos hev1]
                change rotVec n Real.pi (eLast n) = x.1
                rw [hxeq, neg_one_smul]
                exact rotVec_pi_eLast hn
            · simp only [f, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
                hle, ↓reduceIte]
              have hp : pPearl n (m + 2) (m + 1) (ιPearl n (m + 2) (m + 1) hk x) = x := by
                apply Subtype.ext
                rw [pPearl_val, if_neg hle]
                split_ifs with hhi
                · have hxlast : x.1 (Fin.last n) = 1 := by linarith
                  have hxeq := eq_smul_eLast_of_last_eq x.2 (c := 1) (by simp) hxlast
                  simpa using hxeq.symm
                · simp [ιPearl]
              rw [hp] }

noncomputable def mkFoldBundle {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : 0 < d) : FoldBundle hn d :=
  match d, hd with
  | m + 1, _ => mkFoldBundleAux hn m

/-- Degree-d map on Sph n: pinchMap ≫ foldMap has H_n = d • 𝟙! -/
noncomputable def degMap {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : 0 < d) : Sph n ⟶ Sph n :=
  pinchMap n d hd ≫ (mkFoldBundle hn d hd).map

theorem singH_degMap {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : 0 < d) :
    (singH n).map (degMap hn d hd) = d • 𝟙 ((singH n).obj (Sph n)) := by
  let F := (mkFoldBundle hn d hd).map
  calc (singH n).map (degMap hn d hd)
      = (singH n).map (pinchMap n d hd) ≫ 𝟙 _ ≫ (singH n).map F := by
        simp [degMap, F]
    _ = (singH n).map (pinchMap n d hd) ≫
          (∑ k : Fin d, (singH n).map (pPearl n d k.val ≫ ιPearl n d k.val k.isLt)) ≫
          (singH n).map F := by rw [singH_pearl_split hn d hd]
    _ = ∑ k : Fin d, (singH n).map (pinchMap n d hd ≫ pPearl n d k.val) ≫
          (singH n).map (ιPearl n d k.val k.isLt ≫ F) := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = ∑ _k : Fin d, 𝟙 ((singH n).obj (Sph n)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (singH n).map (pinchMap n d hd ≫ pPearl n d k.val) = 𝟙 _ := by
          rw [pinchMap_comp_pPearl hd k.isLt]
          exact (singH_map_eq_of_homotopy n (suspMapHomotopyId n _ _ _ _)).trans
            (CategoryTheory.Functor.map_id _ _)
        have h2 : (singH n).map (ιPearl n d k.val k.isLt ≫ F) = 𝟙 _ := by
          rw [(mkFoldBundle hn d hd).comp_iota k.val k.isLt]
          split_ifs
          · exact CategoryTheory.Functor.map_id _ _
          · exact (singH_map_eq_of_homotopy n (rotPiHomotopyId hn)).trans
              (CategoryTheory.Functor.map_id _ _)
        rw [h1, h2, Category.id_comp]
    _ = d • 𝟙 ((singH n).obj (Sph n)) := by
        simp

/-- On the open slice -1 < x last < -1 + 2/d, degMap acts on the 0-th pearl (where F is id). -/
lemma degMap_on_first_slice {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : 0 < d) {z : Sph n}
    (hlo : -1 < z.1 (Fin.last n)) (hhi : (d : ℝ) * (z.1 (Fin.last n) + 1) - 1 < 1) :
    (degMap hn d hd z).1 =
      scaleVec n z.1 (Real.sqrt (1 - ((d : ℝ) * (z.1 (Fin.last n) + 1) - 1) ^ 2))
        ((d : ℝ) * (z.1 (Fin.last n) + 1) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : -1 < (d : ℝ) * (z.1 (Fin.last n) + 1) - 1 := by nlinarith
  have hpr := pinchRadius_eq_at_slice (d := d) (k := 0) hd (t := z.1 (Fin.last n))
    (by simp; linarith) (by simp; linarith)
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hpr
  let u := (d : ℝ) * (z.1 (Fin.last n) + 1) - 1
  have hu_mem : scaleVec n z.1 (Real.sqrt (1 - u ^ 2)) u ∈ Metric.sphere (0 : Euc n) 1 := by
    refine scaleVec_mem_sphere z.2 (by nlinarith) ?_
    intro h
    rcases abs_eq zero_le_one |>.mp h with h1' | hm1'
    · have : (d : ℝ) ≥ 1 := by exact_mod_cast hd
      nlinarith
    · linarith
  let y : Sph n := ⟨scaleVec n z.1 (Real.sqrt (1 - u ^ 2)) u, hu_mem⟩
  have hpinch : pinchMap n d hd z = ιPearl n d 0 hd y := by
    apply Subtype.ext
    simp only [pinchMap, ιPearl, pearlCenter, Nat.cast_zero, mul_zero, zero_smul, add_zero,
      TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, y, u, hpr]
  change ((mkFoldBundle hn d hd).map (pinchMap n d hd z)).1 = _
  rw [hpinch]
  have hcomp := ConcreteCategory.congr_hom ((mkFoldBundle hn d hd).comp_iota 0 hd) y
  have hev0 : Even (0 : ℕ) := Nat.even_iff.mpr rfl
  rw [if_pos hev0] at hcomp
  exact congr_arg Subtype.val hcomp

/-! ## Part 4: Schoenberg's 1938 space-filling curve and infinite fibers -/

noncomputable def trap (x : ℝ) : ℝ := max 0 (min 1 ((1 / 2 : ℝ) - Real.cos (Real.pi * x)))

lemma continuous_trap : Continuous trap := by
  unfold trap
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))))

lemma trap_nonneg (x : ℝ) : 0 ≤ trap x := le_max_left _ _

lemma trap_le_one (x : ℝ) : trap x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma trap_add_two_mul_nat (x : ℝ) (N : ℕ) : trap (x + 2 * (N : ℝ)) = trap x := by
  unfold trap
  congr 2
  congr 1
  have h : Real.pi * (x + 2 * (N : ℝ)) = Real.pi * x + (N : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi]

lemma trap_eq_zero_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) : trap x = 0 := by
  unfold trap
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * x) := by
    rw [← Real.cos_pi_div_three]
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
    · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    · nlinarith [Real.pi_pos]
  have hle : (1 / 2 : ℝ) - Real.cos (Real.pi * x) ≤ 0 := by linarith
  have hmin : min 1 ((1 / 2 : ℝ) - Real.cos (Real.pi * x)) ≤ 0 := le_trans (min_le_right _ _) hle
  exact max_eq_left hmin

lemma trap_eq_one_of_mem {x : ℝ} (h0 : 2 / 3 ≤ x) (h1 : x ≤ 1) : trap x = 1 := by
  unfold trap
  have hcos : Real.cos (Real.pi * x) ≤ -(1 / 2 : ℝ) := by
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← h2pi3]
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
    · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    · nlinarith [Real.pi_pos]
  have hge : 1 ≤ (1 / 2 : ℝ) - Real.cos (Real.pi * x) := by linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

lemma trap_zero : trap 0 = 0 := trap_eq_zero_of_mem le_rfl (by norm_num)

lemma trap_odd_nat (k : ℕ) : trap ((2 * k + 1 : ℕ) : ℝ) = 1 := by
  have h : ((2 * k + 1 : ℕ) : ℝ) = 1 + 2 * (k : ℝ) := by push_cast; ring
  rw [h, trap_add_two_mul_nat]
  exact trap_eq_one_of_mem (by norm_num) le_rfl

noncomputable def schoen₁ (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) * trap ((3 : ℝ) ^ (2 * k) * t)

noncomputable def schoen₂ (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) * trap ((3 : ℝ) ^ (2 * k + 1) * t)

lemma summable_half_pow : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  simpa [pow_succ'] using h.mul_left (1 / 2 : ℝ)

lemma tsum_half_pow : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [h1, h]
  norm_num

lemma continuous_schoen₁ : Continuous schoen₁ := by
  refine continuous_tsum (fun k => continuous_const.mul
    (continuous_trap.comp (continuous_const.mul continuous_id))) summable_half_pow ?_
  intro k t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (trap_nonneg _))]
  exact mul_le_of_le_one_right (by positivity) (trap_le_one _)

lemma schoen₁_mem_Icc (t : ℝ) : schoen₁ t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun k => mul_nonneg (by positivity) (trap_nonneg _)
  · rw [← tsum_half_pow]
    refine Summable.tsum_le_tsum (fun k => mul_le_of_le_one_right (by positivity) (trap_le_one _))
      ?_ summable_half_pow
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (trap_nonneg _))
      (fun k => mul_le_of_le_one_right (by positivity) (trap_le_one _)) summable_half_pow

lemma schoen₁_zero : schoen₁ 0 = 0 := by
  simp [schoen₁, trap_zero]

lemma schoen₁_one : schoen₁ 1 = 1 := by
  have hodd : ∀ k : ℕ, trap ((3 : ℝ) ^ (2 * k) * 1) = 1 := by
    intro k
    rw [mul_one]
    have h : Odd (3 ^ (2 * k)) := Odd.pow (by decide : Odd 3)
    rcases h with ⟨m, hm⟩
    have hr : (3 : ℝ) ^ (2 * k) = ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    rw [hr]
    exact trap_odd_nat m
  unfold schoen₁
  simp_rw [hodd, mul_one]
  exact tsum_half_pow

/-- Greedy binary expansion of x ∈ [0, 1]. -/
noncomputable def binRem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => if (1 / 2 : ℝ) ^ (k + 1) ≤ binRem x k then binRem x k - (1 / 2 : ℝ) ^ (k + 1) else binRem x k

noncomputable def binBit (x : ℝ) (k : ℕ) : Bool :=
  decide ((1 / 2 : ℝ) ^ (k + 1) ≤ binRem x k)

lemma binRem_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 0 ≤ binRem x k ∧ binRem x k ≤ (1 / 2 : ℝ) ^ k ∧
      x - ∑ j ∈ Finset.range k, (if binBit x j then (1 / 2 : ℝ) ^ (j + 1) else 0) = binRem x k := by
  intro k
  induction k with
  | zero => simp [binRem, hx0, hx1]
  | succ k ih =>
    rcases ih with ⟨h0, h1, hsum⟩
    rw [Finset.sum_range_succ]
    by_cases h : (1 / 2 : ℝ) ^ (k + 1) ≤ binRem x k
    · have hrem : binRem x (k + 1) = binRem x k - (1 / 2 : ℝ) ^ (k + 1) := by
        simp only [binRem, if_pos h]
      have hbit : binBit x k = true := by simp only [binBit, decide_eq_true_eq]; exact h
      rw [hrem, hbit]
      simp only [↓reduceIte]
      refine ⟨by linarith, ?_, by linarith⟩
      have hp : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith
    · have hrem : binRem x (k + 1) = binRem x k := by simp only [binRem, if_neg h]
      have hbit : binBit x k = false := by simp only [binBit, decide_eq_false_iff_not]; exact h
      rw [hrem, hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨h0, (not_le.mp h).le, hsum⟩

lemma exists_binary_expansion {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ a : ℕ → Bool, ∑' k : ℕ, (if a k then (1 / 2 : ℝ) ^ (k + 1) else 0) = x := by
  refine ⟨binBit x, ?_⟩
  have hsum : HasSum (fun k : ℕ => if binBit x k then (1 / 2 : ℝ) ^ (k + 1) else 0) x := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by split_ifs <;> positivity)]
    have hrem : (fun n => ∑ j ∈ Finset.range n, if binBit x j then (1 / 2 : ℝ) ^ (j + 1) else 0) =
        fun n => x - binRem x n := by
      funext n
      linarith [(binRem_bounds hx0 hx1 n).2.2]
    rw [hrem]
    have ht0 : Filter.Tendsto (binRem x) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => (binRem_bounds hx0 hx1 k).1)
        (fun k => (binRem_bounds hx0 hx1 k).2.1) ?_
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub ht0
  exact hsum.tsum_eq

/-- Evaluation of trap (3^m * t) for a Cantor-set point t = ∑ 2 * b_j / 3^(j+1). -/
lemma trap_three_pow_mul_cantor (b : ℕ → Bool) (m : ℕ) :
    trap ((3 : ℝ) ^ m * ∑' j : ℕ, (if b j then (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) else 0)) =
      if b m then 1 else 0 := by
  have hsumm : Summable (fun j : ℕ => if b j then (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) else 0) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left (2 / 3 : ℝ)
    refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => ?_) hg
    split_ifs
    · rw [pow_succ']; ring_nf; rfl
    · positivity
  let f : ℕ → ℝ := fun j => if b j then (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) else 0
  have hsplit := hsumm.sum_add_tsum_nat_add (m + 1)
  rw [← hsplit, Finset.sum_range_succ, mul_add, mul_add]
  -- First part: (3^m) * ∑_{j < m} f j = 2 * N for a natural N
  let N : ℕ := ∑ j ∈ Finset.range m, if b j then 3 ^ (m - 1 - j) else 0
  have hhead : (3 : ℝ) ^ m * ∑ j ∈ Finset.range m, f j = 2 * (N : ℝ) := by
    rw [Finset.mul_sum]
    simp only [N, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    simp only [f]
    split_ifs
    · have hexp : m = (m - 1 - j) + (j + 1) := by omega
      conv_lhs => rw [hexp, pow_add]
      have hinv : (3 : ℝ) ^ (j + 1) * (1 / 3 : ℝ) ^ (j + 1) = 1 := by
        rw [← mul_pow]; norm_num
      push_cast
      calc (3 : ℝ) ^ (m - 1 - j) * (3 : ℝ) ^ (j + 1) * (2 * (1 / 3 : ℝ) ^ (j + 1))
          = 2 * (3 : ℝ) ^ (m - 1 - j) * ((3 : ℝ) ^ (j + 1) * (1 / 3 : ℝ) ^ (j + 1)) := by ring
        _ = 2 * (3 : ℝ) ^ (m - 1 - j) := by rw [hinv, mul_one]
    · simp
  -- Middle part: 3^m * f m = if b m then 2/3 else 0
  have hmid : (3 : ℝ) ^ m * f m = if b m then (2 / 3 : ℝ) else 0 := by
    simp only [f]
    split_ifs
    · rw [pow_succ']
      have hinv : (3 : ℝ) ^ m * (1 / 3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc (3 : ℝ) ^ m * (2 * (1 / 3 * (1 / 3 : ℝ) ^ m))
          = (2 / 3 : ℝ) * ((3 : ℝ) ^ m * (1 / 3 : ℝ) ^ m) := by ring
        _ = 2 / 3 := by rw [hinv, mul_one]
    · ring
  -- Tail part: 0 ≤ 3^m * ∑' j, f (j + m + 1) ≤ 1/3
  set tail := (3 : ℝ) ^ m * ∑' j : ℕ, f (j + (m + 1))
  have htail0 : 0 ≤ tail := mul_nonneg (by positivity) (tsum_nonneg fun j => by
    simp only [f]; split_ifs <;> positivity)
  have htail1 : tail ≤ 1 / 3 := by
    have hg3 : Summable (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) := by
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left (2 / 3 : ℝ)
      exact h.congr fun j => by rw [pow_succ']; ring
    have hsum_g3 : ∑' j : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) = 1 := by
      have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      have h1 : (∑' j : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) =
          (2 / 3 : ℝ) * ∑' j : ℕ, (1 / 3 : ℝ) ^ j := by
        rw [← tsum_mul_left]
        congr 1; funext j; rw [pow_succ']; ring
      rw [h1, h]; norm_num
    have hle : ∑' j : ℕ, f (j + (m + 1)) ≤ (1 / 3 : ℝ) ^ (m + 1) * ∑' j : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff (m + 1)).mpr hsumm)
        (hg3.mul_left _)
      simp only [f]
      split_ifs
      · have : j + (m + 1) + 1 = (m + 1) + (j + 1) := by omega
        rw [this, pow_add]; ring_nf; rfl
      · positivity
    rw [hsum_g3, mul_one] at hle
    have hinv : (3 : ℝ) ^ m * (1 / 3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc tail ≤ (3 : ℝ) ^ m * (1 / 3 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / 3 : ℝ) * ((3 : ℝ) ^ m * (1 / 3 : ℝ) ^ m) := by rw [pow_succ']; ring
      _ = 1 / 3 := by rw [hinv, mul_one]
  rw [hhead, hmid, add_assoc, add_comm (2 * (N : ℝ)), trap_add_two_mul_nat]
  by_cases hbm : b m
  · simp only [hbm, ↓reduceIte]
    exact trap_eq_one_of_mem (by linarith) (by linarith)
  · have hbm' : b m = false := Bool.eq_false_iff.mpr hbm
    simp only [hbm', Bool.false_eq_true, ↓reduceIte, zero_add]
    exact trap_eq_zero_of_mem htail0 htail1

/-- Every x ∈ (0, 1) has infinitely many preimages in (0, 1) under schoen₁! -/
theorem schoen₁_infinite_fibers {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Set.Infinite {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ schoen₁ t = x} := by
  rcases exists_binary_expansion hx0.le hx1.le with ⟨a, ha⟩
  let b : ℕ → ℕ → Bool := fun r j =>
    if j % 2 = 0 then a (j / 2) else decide (j / 2 = r)
  let t : ℕ → ℝ := fun r => ∑' j : ℕ, (if b r j then (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) else 0)
  have ht1 : ∀ r, schoen₁ (t r) = x := fun r => by
    unfold schoen₁
    have hterm : ∀ k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) * trap ((3 : ℝ) ^ (2 * k) * t r) =
        if a k then (1 / 2 : ℝ) ^ (k + 1) else 0 := fun k => by
      rw [trap_three_pow_mul_cantor (b r) (2 * k)]
      simp only [b, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      split_ifs <;> ring
    simp_rw [hterm]
    exact ha
  have ht2 : ∀ r, schoen₂ (t r) = (1 / 2 : ℝ) ^ (r + 1) := fun r => by
    unfold schoen₂
    have hterm : ∀ k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) * trap ((3 : ℝ) ^ (2 * k + 1) * t r) =
        if k = r then (1 / 2 : ℝ) ^ (k + 1) else 0 := fun k => by
      rw [trap_three_pow_mul_cantor (b r) (2 * k + 1)]
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [b, hmod, ↓reduceIte, hdiv]
      by_cases hkr : k = r
      · simp [hkr]
      · simp [hkr]
    simp_rw [hterm]
    exact tsum_ite_eq r _
  have ht_Icc : ∀ r, t r ∈ Set.Icc (0 : ℝ) 1 := fun r => by
    constructor
    · exact tsum_nonneg fun j => by split_ifs <;> positivity
    · have hg3 : Summable (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) := by
        have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left (2 / 3 : ℝ)
        exact h.congr fun j => by rw [pow_succ']; ring
      have hsum_g3 : ∑' j : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1) = 1 := by
        have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
        have h1 : (∑' j : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) =
            (2 / 3 : ℝ) * ∑' j : ℕ, (1 / 3 : ℝ) ^ j := by
          rw [← tsum_mul_left]; congr 1; funext j; rw [pow_succ']; ring
        rw [h1, h]; norm_num
      rw [← hsum_g3]
      refine Summable.tsum_le_tsum (fun j => by split_ifs; exact le_rfl; positivity) ?_ hg3
      refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by split_ifs; exact le_rfl; positivity) hg3
  have ht_mem : ∀ r, t r ∈ {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ schoen₁ s = x} := fun r => by
    refine ⟨⟨?_, ?_⟩, ht1 r⟩
    · refine lt_of_le_of_ne (ht_Icc r).1 fun h0 => ?_
      have := ht1 r
      rw [← h0, schoen₁_zero] at this
      linarith
    · refine lt_of_le_of_ne (ht_Icc r).2 fun h1 => ?_
      have := ht1 r
      rw [h1, schoen₁_one] at this
      linarith
  have ht_inj : Function.Injective t := fun r₁ r₂ h => by
    have h2 : schoen₂ (t r₁) = schoen₂ (t r₂) := congr_arg schoen₂ h
    rw [ht2 r₁, ht2 r₂] at h2
    have hinj : StrictAnti (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) := fun a b hab =>
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ hab)
    exact hinj.injective h2
  exact Set.infinite_of_injective_forall_mem ht_inj ht_mem

/-- Rescaled Schoenberg function ψ : ℝ → ℝ on [-1, 1] fixing ±1 with infinite fibers on (-1, 1). -/
noncomputable def psi (s : ℝ) : ℝ := 2 * schoen₁ ((s + 1) / 2) - 1

lemma continuous_psi : Continuous psi :=
  (continuous_const.mul (continuous_schoen₁.comp ((continuous_id.add continuous_const).div_const 2))).sub
    continuous_const

lemma psi_mem_Icc (s : ℝ) : psi s ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := schoen₁_mem_Icc ((s + 1) / 2)
  unfold psi
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma psi_poles : psi (-1) = -1 ∧ psi 1 = 1 := by
  constructor
  · simp [psi, schoen₁_zero]
  · simp only [psi, show (1 + 1 : ℝ) / 2 = 1 by norm_num, schoen₁_one]
    norm_num

lemma psi_infinite_fibers {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
    Set.Infinite {s : ℝ | s ∈ Set.Ioo (-1 : ℝ) 1 ∧ psi s = y} := by
  have hx := schoen₁_infinite_fibers (x := (y + 1) / 2) (by linarith) (by linarith)
  have himg := hx.image (f := fun t : ℝ => 2 * t - 1)
    (fun a _ b _ h => by linarith)
  refine himg.mono ?_
  rintro _ ⟨t, ⟨⟨ht0, ht1⟩, hst⟩, rfl⟩
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  simp only [psi, show (2 * t - 1 + 1) / 2 = t by ring, hst]
  ring

/-- Canonical isomorphism TopCat.sphere.{0} n ≅ Sph n (unwrapping ULift). -/
noncomputable def sphereIso (n : ℕ) : TopCat.sphere.{0} n ≅ Sph n where
  hom := TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩
  inv := TopCat.ofHom ⟨ULift.up, continuous_uliftUp⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

/-- Open equatorial belt {x : Sph n | |x last| < 1} is dense in Sph n for n > 0. -/
lemma dense_open_belt {n : ℕ} (hn : 0 < n) :
    Dense {x : Sph n | -1 < x.1 (Fin.last n) ∧ x.1 (Fin.last n) < 1} := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congr_arg Fin.val h; simp at this; omega
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hbelt : -1 < x.1 (Fin.last n) ∧ x.1 (Fin.last n) < 1
  · exact ⟨x, Metric.mem_ball_self hr, hbelt⟩
  · -- x is a pole (± eLast), perturb slightly by rotating in the (0, last) plane
    have hlast_abs : |x.1 (Fin.last n)| = 1 := by
      have hb := last_mem_Icc x.2
      by_cases h1 : x.1 (Fin.last n) = 1
      · simp [h1]
      · by_cases hm1 : x.1 (Fin.last n) = -1
        · simp [hm1]
        · exact (hbelt ⟨lt_of_le_of_ne hb.1 (Ne.symm hm1), lt_of_le_of_ne hb.2 h1⟩).elim
    have hxeq := eq_smul_eLast_of_last_eq x.2 hlast_abs rfl
    set c := x.1 (Fin.last n)
    -- Pick θ > 0 small enough: θ = min (r / 4) (1 / 2)
    let θ : ℝ := min (r / 4) (1 / 2)
    have hθ0 : 0 < θ := lt_min (by linarith) (by norm_num)
    have hθ1 : θ ≤ 1 / 2 := min_le_right _ _
    have hθr : θ ≤ r / 4 := min_le_left _ _
    let y : Sph n := ⟨rotVec n θ x.1, rotVec_mem_sphere hn θ x.2⟩
    refine ⟨y, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hx0 : x.1 0 = 0 := by rw [hxeq]; simp [eLast_apply, hne]
      have hy_eq : y.1 = (- Real.sin θ * c) • eZero n + (Real.cos θ * c) • eLast n := by
        ext i
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        change rotVec n θ x.1 i = _
        rw [rotVec_apply, hx0, eZero_apply, eLast_apply]
        by_cases h0 : i = 0
        · subst h0; simp [hne, c]
        · by_cases hl : i = Fin.last n
          · subst hl; simp [hne.symm, c]
          · simp [h0, hl, hxeq, eLast_apply]
      have hdiff : y.1 - x.1 = (- Real.sin θ * c) • eZero n + ((Real.cos θ - 1) * c) • eLast n := by
        rw [hy_eq, hxeq]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdiff]
      have hsin_le : |Real.sin θ| ≤ θ := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hθ0])
      have hcos_le : |Real.cos θ - 1| ≤ θ := by
        have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
        have h2 : 1 - Real.cos θ ≤ θ := by
          have := Real.one_sub_sq_div_two_le_cos (x := θ)
          nlinarith
        rw [abs_sub_comm, abs_of_nonneg h1]
        exact h2
      calc ‖(- Real.sin θ * c) • eZero n + ((Real.cos θ - 1) * c) • eLast n‖
          ≤ ‖(- Real.sin θ * c) • eZero n‖ + ‖((Real.cos θ - 1) * c) • eLast n‖ := norm_add_le _ _
        _ = |Real.sin θ| + |Real.cos θ - 1| := by
            simp only [norm_smul, Real.norm_eq_abs, norm_eZero, norm_eLast, mul_one,
              abs_mul, abs_neg, hlast_abs]
        _ ≤ θ + θ := add_le_add hsin_le hcos_le
        _ < r := by linarith
    · have hx0 : x.1 0 = 0 := by rw [hxeq]; simp [eLast_apply, hne]
      have hylast : y.1 (Fin.last n) = Real.cos θ * c := by
        change rotVec n θ x.1 (Fin.last n) = Real.cos θ * c
        rw [rotVec_apply, if_neg hne.symm, if_pos rfl, hx0]
        ring
      have hcos_lt : Real.cos θ < 1 := by
        have hlt : 0 < θ := hθ0
        have hpi : θ < Real.pi := lt_of_le_of_lt hθ1 (by linarith [Real.pi_gt_three])
        have := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
          ⟨hlt.le, hpi.le⟩ hlt
        simpa using this
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      change -1 < y.1 (Fin.last n) ∧ y.1 (Fin.last n) < 1
      rw [hylast]
      rcases abs_eq zero_le_one |>.mp hlast_abs with h1 | hm1
      · rw [h1, mul_one]; exact ⟨by linarith, hcos_lt⟩
      · rw [hm1, mul_neg_one]; exact ⟨by linarith, by linarith⟩

/-- Main theorem on Sph n: construct f with H_n(f) = d • 𝟙 and infinite fibers on a dense set. -/
theorem main_on_Sph {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : 2 ≤ d) :
    ∃ f : Sph n ⟶ Sph n,
      (singH n).map f = d • 𝟙 ((singH n).obj (Sph n)) ∧
      ∃ X : Set (Sph n), Dense X ∧ ∀ x ∈ X, Set.Infinite {y : Sph n | f y = x} := by
  have hd_pos : 0 < d := by omega
  let hpsi : Sph n ⟶ Sph n := suspMap n psi continuous_psi (fun s _ => psi_mem_Icc s) psi_poles
  let f : Sph n ⟶ Sph n := hpsi ≫ degMap hn d hd_pos
  refine ⟨f, ?_, {x : Sph n | -1 < x.1 (Fin.last n) ∧ x.1 (Fin.last n) < 1},
    dense_open_belt hn, ?_⟩
  · rw [CategoryTheory.Functor.map_comp]
    have h1 : (singH n).map hpsi = 𝟙 _ :=
      (singH_map_eq_of_homotopy n (suspMapHomotopyId n psi continuous_psi
        (fun s _ => psi_mem_Icc s) psi_poles)).trans (CategoryTheory.Functor.map_id _ _)
    rw [h1, Category.id_comp, singH_degMap hn d hd_pos]
  · intro x ⟨hxlo, hxhi⟩
    set t := x.1 (Fin.last n)
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    -- Invert degMap on the first pearl slice
    set s₀ := (t + 1) / (d : ℝ) - 1
    have hs₀_lo : -1 < s₀ := by
      have : 0 < (t + 1) / (d : ℝ) := div_pos (by linarith) hd_pos_r
      linarith
    have hs₀_hi : s₀ < 1 := by
      have : (t + 1) / (d : ℝ) < 2 / (d : ℝ) := div_lt_div_of_pos_right (by linarith) hd_pos_r
      have : 2 / (d : ℝ) ≤ 1 := (div_le_one hd_pos_r).mpr hd_ge2
      linarith
    have hds₀ : (d : ℝ) * (s₀ + 1) - 1 = t := by
      simp only [s₀]
      field_simp
      ring
    -- Construct preimage z of x under degMap with height s₀
    have hz_mem : scaleVec n x.1 (Real.sqrt (1 - s₀ ^ 2)) s₀ ∈ Metric.sphere (0 : Euc n) 1 := by
      refine scaleVec_mem_sphere x.2 (by nlinarith) ?_
      intro h
      rcases abs_eq zero_le_one |>.mp h with h1 | hm1 <;> linarith
    let z : Sph n := ⟨scaleVec n x.1 (Real.sqrt (1 - s₀ ^ 2)) s₀, hz_mem⟩
    have hz_last : z.1 (Fin.last n) = s₀ := scaleVec_last _ _ _
    have hdeg_z : degMap hn d hd_pos z = x := by
      apply Subtype.ext
      rw [degMap_on_first_slice hn hd_pos (by rw [hz_last]; exact hs₀_lo)
        (by rw [hz_last, hds₀]; exact hxhi)]
      rw [hz_last, hds₀]
      have h1s₀ : 0 < 1 - s₀ ^ 2 := by nlinarith
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      ext i
      simp only [scaleVec_apply]
      split_ifs with hi
      · rw [hi]
      · simp only [z, scaleVec_apply, hi, ↓reduceIte]
        have hxlast : x.1 (Fin.last n) = t := rfl
        rw [hxlast]
        have hs1 : Real.sqrt (1 - s₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s₀).ne'
        have ht1 : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
        field_simp
    -- Now lift every r ∈ (-1, 1) with psi r = s₀ to y_r ∈ Sph n with hpsi y_r = z!
    have hinf := psi_infinite_fibers hs₀_lo hs₀_hi
    let mkY : {r : ℝ // r ∈ Set.Ioo (-1 : ℝ) 1 ∧ psi r = s₀} → Sph n := fun r =>
      ⟨scaleVec n z.1 (Real.sqrt (1 - r.1 ^ 2)) r.1,
        scaleVec_mem_sphere z.2 (by nlinarith [r.2.1.1, r.2.1.2]) (fun h => by
          rw [hz_last] at h
          rcases abs_eq zero_le_one |>.mp h with h1 | hm1 <;> linarith)⟩
    have hmkY_inj : Function.Injective mkY := fun r₁ r₂ h => by
      apply Subtype.ext
      have := congr_arg (fun p : Sph n => p.1 (Fin.last n)) h
      simpa [mkY, scaleVec_last] using this
    have hmkY_mem : ∀ r, mkY r ∈ {y : Sph n | f y = x} := fun r => by
      change degMap hn d hd_pos (hpsi (mkY r)) = x
      suffices h : hpsi (mkY r) = z by rw [h, hdeg_z]
      apply Subtype.ext
      simp only [hpsi, suspMap, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
        mkY, scaleVec_last, r.2.2]
      have h1r : 0 < 1 - r.1 ^ 2 := by nlinarith [r.2.1.1, r.2.1.2]
      have h1s₀ : 0 < 1 - s₀ ^ 2 := by nlinarith
      ext i
      simp only [scaleVec_apply, hz_last]
      split_ifs with hi
      · rw [hi, hz_last]
      · have hr1 : Real.sqrt (1 - r.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
        have hs1 : Real.sqrt (1 - s₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1s₀).ne'
        field_simp
    have : Infinite {r : ℝ // r ∈ Set.Ioo (-1 : ℝ) 1 ∧ psi r = s₀} := hinf.to_subtype
    exact Set.infinite_of_injective_forall_mem hmkY_inj hmkY_mem

theorem main_solution : type_of% @OMA.S_mo_110925.main := by
  intro n hn d hd
  rcases main_on_Sph hn hd with ⟨f, hfH, X, hXdense, hXinf⟩
  let e := sphereIso n
  let f' : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n := e.hom ≫ f ≫ e.inv
  refine ⟨f', ?_, (e.hom : TopCat.sphere.{0} n → Sph n) ⁻¹' X, ?_, ?_⟩
  · change (singH n).map (e.hom ≫ f ≫ e.inv) = d • 𝟙 ((singH n).obj (TopCat.sphere.{0} n))
    calc (singH n).map (e.hom ≫ f ≫ e.inv)
        = (singH n).map e.hom ≫ (singH n).map f ≫ (singH n).map e.inv := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      _ = (singH n).map e.hom ≫ (d • 𝟙 _) ≫ (singH n).map e.inv := by rw [hfH]
      _ = d • ((singH n).map e.hom ≫ (singH n).map e.inv) := by
          rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
      _ = d • 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · let hhomeo : TopCat.sphere.{0} n ≃ₜ Sph n := TopCat.homeoOfIso e
    have hpre : (e.hom : TopCat.sphere.{0} n → Sph n) ⁻¹' X = hhomeo.symm '' X := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨e.hom x, hx, ConcreteCategory.congr_hom e.hom_inv_id x⟩
      · rintro ⟨y, hy, rfl⟩
        have h : e.hom (e.inv y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
        simpa [hhomeo, TopCat.homeoOfIso, h] using hy
    rw [hpre]
    exact hhomeo.symm.surjective.denseRange.dense_image hhomeo.symm.continuous hXdense
  · intro x hx
    have hinf := hXinf (e.hom x) hx
    have himg := hinf.image (f := (e.inv : Sph n → TopCat.sphere.{0} n))
      (fun a _ b _ hab => by
        have := congr_arg e.hom hab
        have ha : e.hom (e.inv a) = a := ConcreteCategory.congr_hom e.inv_hom_id a
        have hb : e.hom (e.inv b) = b := ConcreteCategory.congr_hom e.inv_hom_id b
        rwa [ha, hb] at this)
    refine himg.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    change e.inv (f (e.hom (e.inv y))) = x
    have hy' : e.hom (e.inv y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
    rw [hy', hy]
    exact ConcreteCategory.congr_hom e.hom_inv_id x

end OMA.Mo110925Proof



theorem OMA.solution : type_of% @OMA.S_mo_110925.main :=
  OMA.Mo110925Proof.main_solution
