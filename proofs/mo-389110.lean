import OMAStatements.S_mo_389110

open OMA.S_mo_389110 Filter Topology

private noncomputable def coord (j : ℕ) : Seminorm ℝ (ℕ → ℝ) :=
  (normSeminorm ℝ ℝ).comp (LinearMap.proj j)

private noncomputable def prefixSeminorm (k : ℕ) : Seminorm ℝ (ℕ → ℝ) :=
  (Finset.range k).sup coord

private theorem gradeMono : Monotone prefixSeminorm := by
  intro i j hij
  exact Finset.sup_mono (Finset.range_mono hij)

private theorem gradeTopology : WithSeminorms prefixSeminorm := by
  have h := withSeminorms_pi (ι := ℕ) (E := fun _ => ℝ) (fun _ => norm_withSeminorms ℝ ℝ)
  apply h.congr
  · intro k
    refine ⟨(Finset.range k).image (fun j => (⟨j, 0⟩ : Σ _ : ℕ, Fin 1)), 1, ?_⟩
    rw [one_smul, Seminorm.comp_id]
    unfold prefixSeminorm
    apply Finset.sup_le
    intro j hj
    exact Finset.le_sup (f := fun t : Σ _ : ℕ, Fin 1 => coord t.1) (b := ⟨j, 0⟩)
      (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  · intro i
    refine ⟨{i.1 + 1}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_id]
    change coord i.1 ≤ (Finset.range (i.1+1)).sup coord
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i.1))

private theorem coordBound {j k : ℕ} (hj : j < k) (x : ℕ → ℝ) :
    |x j| ≤ prefixSeminorm k x :=
  Seminorm.le_finset_sup_apply (p := coord) (Finset.mem_range.mpr hj)

private theorem productStandard : standardOn prefixSeminorm Set.univ := by
  intro x _
  let u (n j : ℕ) := if j < n then x j else 0
  let c (n : ℕ) := max 1 (prefixSeminorm n x)
  refine ⟨u, 1, c, fun _ => Set.mem_univ _, ?_, one_pos, fun n => lt_of_lt_of_le one_pos (le_max_left ..), ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [u, hn]
  · intro k n
    rw [one_mul]
    constructor
    · apply Seminorm.finset_sup_apply_le (apply_nonneg ..)
      intro j hj
      change |if j < n then x j else 0| ≤ prefixSeminorm k x
      split_ifs with hjn
      · exact coordBound (Finset.mem_range.mp hj) x
      · simp
    · cases k with
      | zero => simp [prefixSeminorm]
      | succ k =>
        apply le_trans _ (le_self_pow₀ (le_max_left 1 (prefixSeminorm n x)) (Nat.succ_ne_zero k))
        apply Seminorm.finset_sup_apply_le (le_trans zero_le_one (le_max_left ..))
        intro j _
        change |if j < n then x j else 0| ≤ max 1 (prefixSeminorm n x)
        split_ifs with hjn
        · exact (coordBound hjn x).trans (le_max_right ..)
        · simp only [abs_zero]
          exact zero_le_one.trans (le_max_left ..)

private def vector (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ (j+1)

private def lineSpace : Submodule ℝ (ℕ → ℝ) where
  carrier := {x | ∀ j, x j = x 0 * vector j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    change x j + y j = (x 0 + y 0) * vector j
    rw [hx j, hy j, add_mul]
  smul_mem' := by
    intro a x hx j
    change a * x j = (a * x 0) * vector j
    rw [hx j, mul_assoc]

private theorem closedLine : IsClosed (lineSpace : Set (ℕ → ℝ)) := by
  change IsClosed {x : ℕ → ℝ | ∀ j, x j = x 0 * vector j}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  exact isClosed_eq (continuous_apply j) ((continuous_apply 0).mul continuous_const)

theorem OMA.solution : type_of% @OMA.S_mo_389110.main := by
  intro h
  have hs := h ℝ (ℕ → ℝ) prefixSeminorm gradeMono gradeTopology productStandard lineSpace closedLine
  have hv : vector ∈ lineSpace := by
    intro j
    simp [vector]
  obtain ⟨u, C, c, hu, hlim, _, hc, hb⟩ := hs vector hv
  have hz := tendsto_pi_nhds.mp hlim 0
  have he : ∀ᶠ n in atTop, (1/2 : ℝ) < u n 0 :=
    hz.eventually (lt_mem_nhds (by norm_num [vector] : (1/2 : ℝ) < vector 0))
  obtain ⟨n, hn⟩ := he.exists
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * c n)
  have hbase : 2 * c n < (j : ℝ) + 1 := by linarith
  have hp := pow_lt_pow_left₀ hbase (mul_nonneg (by norm_num) (hc n).le) (Nat.succ_ne_zero j)
  rw [mul_pow] at hp
  have htwo : (2 : ℝ) ≤ 2^(j+1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero j)
  have hlow := mul_le_mul_of_nonneg_right htwo (pow_nonneg (hc n).le (j+1))
  have hvpos : 0 < vector j := by unfold vector; positivity
  have ha := mul_lt_mul_of_pos_right hn hvpos
  have htop := (coordBound (Nat.lt_succ_self j) (u n)).trans (hb (j+1) n).2
  have hline : u n j = u n 0 * vector j := hu n j
  rw [hline, abs_of_pos (mul_pos (by linarith) hvpos)] at htop
  change 2^(j+1) * c n^(j+1) < vector j at hp
  linarith
